# EFX for three types of goods

This repository contains a paper and a formal proof in Lean 4 of the following theorem.

> For any number `n ≥ 1` of agents with nonnegative additive valuations and any finite set of goods of at most three types
> (goods of the same type have the same value for every agent), there is a complete allocation that is EFX₀: nobody
> prefers the bundle of another agent after the removal of any single good from it.

| folder | content |
|---|---|
| `paper/` | LaTeX sources of the paper (`main.tex`) |
| `formal/` | the formal proof: 27 Lean modules and the files that fix the versions of Lean and Mathlib |
| `scripts/check_lean.py` | complete check of the formal proof |
| `scripts/check_examples.py` | recomputes the numerical examples of the paper |

## The formal proof

The main theorem is `EFX.Clock.three_types` in `formal/Formal/ThreeTypes.lean`; `EFX.Clock.three_types_goods` states it
for an arbitrary finite set of goods. The definition of EFX₀ is `EFX.IsEFX0` in `formal/Formal/EFX.lean`. The appendix
of the paper explains the statement.

With the Lean version manager [elan](https://github.com/leanprover/elan) installed:

```bash
cd formal
lake exe cache get
lake build
```

The first command after `cd` downloads the compiled version of Mathlib. Then, in the main folder,

```bash
python3 scripts/check_lean.py
```

runs all checks described in the appendix of the paper: dependencies, axioms, replay with `leanchecker`, export and two
further proof checkers (`nanoda`, `con-leche`), and tests with proofs that must be rejected. All these programs belong
to the Lean toolchain. The script uses at most three processes at a time and takes a few minutes.

In our run all checks were passed. The two theorems with everything they depend on were exported as a file of
237,383,268 bytes with the SHA-256 hash

```
054d57ecff8af503e4213d0b15c5b4632d72603ce7c27b177f472d1066c54653
```

The script prints the size and the hash of the exported file. They do not depend on comments in the sources.

### Names in the Lean files

Agents are numbered from 0, and the types `a`, `b`, `c` are `0`, `1`, `2`. The comments use some words that differ from
the paper:

| Lean files | paper |
|---|---|
| content | bundle |
| pile | stack |
| window `K1`, `K2b`, `M2` | windows 1, 2, 3 |
| case `WL2` | the last case |
| `Bad false`, `Bad true` | conditions (P), (Q) |
| `cnt`, count matrix | numbers of goods of each type in the bundles |

A table in the section on the formal proof lists the Lean names of the main steps.

## The paper

`main.tex` can be compiled with any recent LaTeX distribution, for example with `tectonic main.tex` in the folder
`paper`.
