"""Complete check of the Lean proof of the main theorem (EFX for three types of goods).

    python3 scripts/check_lean.py [--out FILE]

Needs Python 3 (standard library only), the Lean toolchain named in formal/lean-toolchain, and the compiled
Mathlib (in the folder formal: `lake exe cache get`). Nothing is downloaded by this script itself.

Steps (at most 3 processes at a time; about 2.5 minutes after the first build):
  1. import closure of Formal.ThreeTypes inside the project, read from the import lines; every other import must be
     Mathlib. Source scan of these files: no sorry / admit / axiom / native_decide / unsafe code ... (comments are
     removed by a small lexer that knows strings and nested comments; the scan is a convenience, steps 2, 4, 5 decide);
  2. `lake build Formal.ThreeTypes`; then Lean itself reports the project modules in the environment (must be the list
     of step 1) and the axioms of the two final theorems (only the standard ones);
  3. `leanchecker`: replays every module of the closure in Lean's own kernel;
  4. `leanexport`: the two final theorems with everything they depend on (Mathlib included), as one text file. The file
     is read here: it must contain both theorems, and its axioms must be exactly the standard ones;
  5. `nanoda_bin` (kernel written in Rust, only the three standard axioms permitted) and `con-leche --verified`
     (a second independent checker) on that file: both must accept, and the number of declarations each of them reports
     must be the number counted in step 4, so nothing was skipped; nanoda prints back the statements;
  6. negative controls, each must be REJECTED by both checkers: for each of the two theorems a copy of the file with a
     damaged proof; and the same statement "proved" with `sorry` and from a foreign axiom (compiled by Lean, exported in
     the same way). A small true theorem exported in this way must be accepted (positive control).
The checkers ship with the Lean toolchain. What is not checked by a program: that the printed statement says what the
paper theorem says (read it at the end of the output).
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
WORK = ROOT / ".build" / "export"
STD = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = ["EFX.Clock.three_types_goods", "EFX.Clock.three_types"]
SHOW = THEOREMS + ["EFX.IsEFX0", "EFX.val", "EFX.bundle", "EFX.Goods"]
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|sorryAx|ofReduceBool|"
                       r"skipKernelTC|debug)\b")
KINDS = ("thm", "def", "opaque", "axiom", "quot", "inductive")
PROBE = """import Formal.ThreeTypes
#print axioms EFX.Clock.three_types_goods
#print axioms EFX.Clock.three_types
open Lean Elab Command in
run_cmd do
  for m in (← getEnv).header.moduleNames do IO.println s!"module {m}"
"""
CONTROL = """import Formal.ThreeTypes
namespace Control
theorem fine : ∀ a b : ℝ, a + b = b + a := add_comm
theorem bySorry : type_of% @EFX.Clock.three_types := by sorry
axiom cheat : type_of% @EFX.Clock.three_types
theorem byAxiom : type_of% @EFX.Clock.three_types := cheat
end Control
"""

lines = []


def say(s=""):
    print(s, flush=True)
    lines.append(s)


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def run(cmd, cwd=FORMAL, env=None, out=None, timeout=1500):
    t = time.time()
    e = dict(os.environ, **(env or {}))
    if out:
        with open(out, "wb") as f:
            r = subprocess.run(cmd, cwd=cwd, env=e, stdout=f, stderr=subprocess.PIPE, timeout=timeout)
        return r.returncode, r.stderr.decode(errors="replace"), time.time() - t
    r = subprocess.run(cmd, cwd=cwd, env=e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    return r.returncode, r.stdout.decode(errors="replace"), time.time() - t


RAW = re.compile(r'r(#*)"')
CHAR = re.compile(r"'(\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'])'", re.S)


def strip_comments(s):
    """Lean source without comments (line comments, nested block comments). String and character literals are copied,
    so a comment sign inside a literal hides nothing."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        word = i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'!?")
        if depth:
            two = s[i:i + 2]
            depth += (two == "/-") - (two == "-/")
            if s[i] == "\n":
                out.append("\n")
            i += 2 if two in ("/-", "-/") else 1
        elif s.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif not word and (m := RAW.match(s, i)):
            j = s.find('"' + m[1], m.end())
            j = n if j < 0 else j + 1 + len(m[1])
            out.append(s[i:j])
            i = j
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1])
            i = j + 1
        elif not word and (m := CHAR.match(s, i)):
            out.append(m[0])
            i = m.end()
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def path(mod):
    return FORMAL / (mod.replace(".", "/") + ".lean")


def imports(text):
    """The modules named in the import lines at the top of a Lean source."""
    t = strip_comments(text).split()
    i, names = 0, []
    while i < len(t) and t[i] in ("module", "prelude"):
        i += 1
    while True:
        while i < len(t) and t[i] in ("public", "meta"):
            i += 1
        if i >= len(t) or t[i] != "import":
            return names
        i += 2 if t[i + 1:i + 2] == ["all"] else 1
        names += t[i:i + 1]
        i += 1


def closure(mod):
    """Modules of the project reached from `mod`, and the imports that are not files of the project."""
    seen, outside, todo = set(), set(), [mod]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        for x in imports(path(m).read_text()):
            if path(x).exists():
                todo.append(x)
            else:
                outside.add(x)
    return sorted(seen), sorted(outside)


def read_export(p, targets):
    """Counts of the declarations by kind, the names of the axioms, and for each target theorem (offset, line, number of
    the proof term of the nearest earlier theorem without universe parameters)."""
    names, count, axioms, found, pos, other = {0: ""}, Counter(), [], {}, 0, None
    with open(p, "rb") as f:
        for line in f:
            kind = line[2:line.index(b'"', 2)].decode()
            if kind == "in":
                d = json.loads(line)
                pre, last = (d["str"]["pre"], d["str"]["str"]) if "str" in d else (d["num"]["pre"], str(d["num"]["i"]))
                names[d["in"]] = names[pre] + "." + last if names[pre] else last
            elif kind in KINDS:
                count[kind] += 1
                if kind == "inductive":
                    d = json.loads(line)["inductive"]
                    count["parts"] += sum(len(d[x]) for x in ("types", "ctors", "recs"))
                elif kind == "axiom":
                    axioms.append(names[json.loads(line)["axiom"]["name"]])
                elif kind == "thm":
                    d = json.loads(line)["thm"]
                    if names[d["name"]] in targets:
                        found[names[d["name"]]] = (pos, line, other)
                    elif not d["levelParams"]:
                        other = d["value"]
            pos += len(line)
    return count, axioms, found


def self_test():
    """The lexer and the import reader on inputs that defeat a search for `/-` and `import X`."""
    s = 'a "/-" sorry "-/" b /- x /- y -/ admit -/ c -- axiom\nd \'"\' axiom r#"/-"# e h\' "\\"/-" native_decide'
    ok = FORBIDDEN.findall(strip_comments(s)) == ["sorry", "axiom", "native_decide"]
    t = "/- import No -/\nmodule\nimport A.B -- x\npublic import C /- y -/ public meta import D\nimport all E\n\nopen F\nimport G"
    return ok and imports(t) == ["A.B", "C", "D", "E"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", help="also write the report to this file")
    a = ap.parse_args()
    ok = True

    def check(name, good, info=""):
        nonlocal ok
        ok &= bool(good)
        say(f"[{'PASS' if good else 'FAIL'}] {name}{'  ' + info if info else ''}")
        return bool(good)

    def finish(statements=None):
        say()
        say("RESULT: " + ("all checks passed" if ok else "SOME CHECK FAILED"))
        if statements:
            say()
            say("Statements and definitions as printed by nanoda from the checked file:")
            say(statements)
        if a.out:
            Path(a.out).write_text("\n".join(lines) + "\n")
        return 0 if ok else 1

    WORK.mkdir(parents=True, exist_ok=True)
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"]
    tc = Path(run(["lake", "env", "printenv", "LEAN_SYSROOT"])[1].strip().split("\n")[-1]) / "bin"
    lean_path = run(["lake", "env", "printenv", "LEAN_PATH"])[1].strip().split("\n")[-1]
    say("Check of the Lean proof of the main theorem (scripts/check_lean.py)")
    say("toolchain: " + (FORMAL / "lean-toolchain").read_text().strip())
    mods, outside = closure("Formal.ThreeTypes")
    say(f"import closure of Formal.ThreeTypes inside the project: {len(mods)} modules, "
        f"{sum(len(path(m).read_text().splitlines()) for m in mods)} lines")
    for m in mods:
        say(f"  {sha(path(m))[:16]}  {m}")
    say(f"  {sha(FORMAL / 'lake-manifest.json')[:16]}  lake-manifest.json (Mathlib version)")

    # 1. imports and source scan
    check("self-test of the lexer and of the import reader", self_test())
    check(f"imports from outside the project are Mathlib only: {outside}",
          all(x == "Mathlib" or x.startswith("Mathlib.") for x in outside))
    bad = [(m, w) for m in mods for w in FORBIDDEN.findall(strip_comments(path(m).read_text()))]
    check("source scan: no sorry, admit, axiom, native_decide, unsafe, ...", not bad, str(bad) if bad else "")

    # 2. build; Lean's own report on modules and axioms
    rc, out, dt = run(["lake", "build", "Formal.ThreeTypes"])
    if not check("lake build Formal.ThreeTypes", rc == 0 and "sorry" not in out, f"[{dt:.0f} s]"):
        say(out[-2000:])
        return finish()
    probe = WORK / "Probe.lean"
    probe.write_text(PROBE)
    rc, out, dt = run(["lake", "env", "lean", str(probe)])
    env = re.findall(r"^module (\S+)$", out, re.M)
    local = sorted(m for m in env if path(m).exists())
    check(f"environment of Formal.ThreeTypes: {len(env)} modules, {len(local)} of the project, the same list as above",
          rc == 0 and local == mods, "" if local == mods else str(sorted(set(local) ^ set(mods))))
    ax = {n: x.split(", ") for n, x in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.sub(r"\s+", " ", out))}
    check(f"axioms of {' and '.join(THEOREMS)}: {', '.join(STD)}", rc == 0 and sorted(ax) == sorted(THEOREMS) and
          all(sorted(x) == sorted(STD) for x in ax.values()), "" if ax else out[-500:])

    # 3. replay in Lean's kernel, 3 processes
    parts = [mods[i::3] for i in range(3)]
    with ThreadPoolExecutor(3) as ex:
        res = list(ex.map(lambda ms: run(["lake", "env", str(tc / "leanchecker"), *ms], env={"LEAN_NUM_THREADS": "1"}), parts))
    check(f"leanchecker: {len(mods)} modules replayed in Lean's kernel", all(r[0] == 0 for r in res),
          f"[{max(r[2] for r in res):.0f} s] " + " ".join(r[1].strip() for r in res))

    # 4. export
    exp = WORK / "three_types.ndjson"
    rc, err, dt = run(["lake", "env", str(tc / "leanexport"), "Formal.ThreeTypes", "--", *THEOREMS], out=exp)
    if not check("export of the two theorems with all dependencies", rc == 0,
                 f"{exp.stat().st_size} bytes, sha256 {sha(exp)}  [{dt:.0f} s] {err.strip()}"):
        return finish()
    count, axioms, found = read_export(exp, THEOREMS)
    decls = sum(count[k] for k in KINDS)
    if not check(f"the file contains {' and '.join(THEOREMS)}", sorted(found) == sorted(THEOREMS), str(dict(count))):
        return finish()
    check(f"axioms in the file: {', '.join(axioms)}", sorted(axioms) == sorted(STD))

    # 5. two independent checkers
    def nanoda(p, show=False):
        cfg = {"export_file_path": str(p), "use_stdin": False, "num_threads": 2, "stack_size_bytes": 1 << 28,
               "permitted_axioms": STD, "unpermitted_axiom_hard_error": True, "nat_extension": True,
               "string_extension": True, "pp_declars": SHOW if show else [], "pp_to_stdout": True,
               "pp_options": {"proofs": False, "indent": 2, "width": 110}, "print_success_message": True}
        c = p.with_suffix(".nanoda.json")
        c.write_text(json.dumps(cfg))
        r = run([str(tc / "nanoda_bin"), str(c)])
        c.unlink()
        return r

    def leche(p):
        return run([str(tc / "con-leche"), "--verified", "--jobs=1", str(p)])

    def both(p, show=False):
        with ThreadPoolExecutor(2) as ex:
            x, y = ex.submit(nanoda, p, show), ex.submit(leche, p)
            return x.result(), y.result()

    def verdict(x, y):
        """Number of declarations accepted by the two checkers (None: rejected)."""
        mx = re.search(r"Checked (\d+) declarations with no errors", x[1])
        my = re.search(r"accepted (\d+) declarations", y[1])
        return int(mx[1]) if x[0] == 0 and mx else None, int(my[1]) if y[0] == 0 and my else None

    x, y = both(exp, show=True)
    vx, vy = verdict(x, y)
    # nanoda counts the types, constructors and recursors of an inductive declaration one by one
    check("nanoda (Rust kernel) accepts the file", vx == decls - count["inductive"] + count["parts"],
          f"{vx} declarations, all of the file [{x[2]:.0f} s]" if vx else x[1][-500:])
    check("con-leche (second independent checker) accepts the file", vy == decls,
          f"{vy} declarations, all of the file [{y[2]:.0f} s]" if vy else y[1][-500:])
    shown = re.sub(r"Checked \d+ declarations with no errors", "", x[1]).strip()
    check("nanoda prints both theorems", all(re.search(rf"^theorem {re.escape(t)}[ .:]", shown, re.M) for t in THEOREMS))

    # 6a. negative controls: damaged proofs, the statement stays
    def rejected(label, p):
        x, y = both(p)
        vx, vy = verdict(x, y)
        for who, v, r in (("nanoda", vx, x), ("con-leche", vy, y)):
            why = [s for s in r[1].strip().split("\n") if s.strip() and not s.startswith(("note:", "run with"))]
            check(f"negative control ({label}) rejected by {who}", v is None and r[0] != 0,
                  f"exit {r[0]}: {(why[-1] if why else '')[:150]}")

    text = exp.read_bytes()
    broken = WORK / "damaged.ndjson"
    for name, label in ((THEOREMS[0], "first lambda removed from the proof"),
                        (THEOREMS[1], "proof replaced by the proof of another theorem")):
        pos, line, other = found[name]
        d = json.loads(line)
        d["thm"]["value"] = d["thm"]["value"] - 1 if label.startswith("first") else other
        broken.write_bytes(text[:pos] + json.dumps(d, separators=(",", ":")).encode() + b"\n" + text[pos + len(line):])
        rejected(f"{name}: {label}", broken)
        broken.unlink()

    # 6b. negative controls: the same statement from `sorry` and from a foreign axiom; positive control
    src = WORK / "Control.lean"
    src.write_text(CONTROL)
    rc, out, dt = run([str(tc / "lean"), f"--root={WORK}", "-o", str(WORK / "Control.olean"), str(src)],
                      env={"LEAN_PATH": lean_path})
    if check("the control module compiles", rc == 0, "" if rc == 0 else out[-500:]):
        small = WORK / "control.ndjson"
        for name, label in (("fine", ""), ("bySorry", "statement of three_types proved by sorry"),
                            ("byAxiom", "statement of three_types from a foreign axiom")):
            rc, err, dt = run([str(tc / "leanexport"), "Control", "--", "Control." + name], out=small,
                              env={"LEAN_PATH": f"{lean_path}:{WORK}"})
            _, ax, has = read_export(small, ["Control." + name])
            if not check(f"export of Control.{name}", rc == 0 and has, f"axioms {', '.join(ax)} {err.strip()}"):
                continue
            if label:
                rejected(label, small)
            else:
                vx, vy = verdict(*both(small))
                check("positive control (commutativity of addition) accepted by both", vx and vy, f"{vx}, {vy} declarations")
        small.unlink()
    for p in (exp, probe, src, WORK / "Control.olean"):
        p.unlink(missing_ok=True)
    return finish(shown)


if __name__ == "__main__":
    sys.exit(main())
