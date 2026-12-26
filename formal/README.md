# The formal proof

Lean `v4.37.0-rc2` and Mathlib `v4.37.0-rc2`; `lake-manifest.json` fixes the versions of all dependencies.

| file | content |
|---|---|
| [`Challenge.lean`](Challenge.lean) | the definitions and the two theorems, with `sorry` in place of the proofs |
| [`Formal/ThreeTypes.lean`](Formal/ThreeTypes.lean) | the final part of the proof, with the theorems `EFX.Clock.three_types` and `EFX.Clock.three_types_goods` |
| [`Formal/EFX.lean`](Formal/EFX.lean) | the definition of EFX₀ (`EFX.IsEFX0`) and basic lemmas |
| [`comparator.json`](comparator.json) | tells `lake comparator` to compare `Challenge.lean` with `Formal/ThreeTypes.lean` |

`EFX.Clock.three_types` is the theorem for given numbers of goods of the three types; `EFX.Clock.three_types_goods` states
it for an arbitrary finite set of goods. `lake build` builds the proof only. The `sorry` in `Challenge.lean` are intended;
no file of the proof imports `Challenge.lean`.

## The complete check

`python3 scripts/check_lean.py`, in the main folder, runs the checks described in Appendix D of the paper: dependencies,
axioms, replay with `leanchecker`, export and two further proof checkers (`nanoda`, `con-leche`), and tests with proofs that
must be rejected. All these programs belong to the Lean toolchain. The script uses at most three processes at a time.

In our run all checks were passed. The two theorems with everything they depend on were exported as a file of 237,383,268
bytes with the SHA-256 hash

```
054d57ecff8af503e4213d0b15c5b4632d72603ce7c27b177f472d1066c54653
```

The script prints the size and the hash of the exported file. They do not depend on comments in the sources. A run on the
servers of GitHub, which built the proof from scratch, gave the same file.

## Names in the Lean files

Agents are numbered from 0, and the types `a`, `b`, `c` are `0`, `1`, `2`. The comments use some words that differ from the
paper:

| Lean files | paper |
|---|---|
| content | bundle |
| pile | stack |
| window `K1`, `K2b`, `M2` | windows 1, 2, 3 |
| case `WL2` | the last case |
| `Bad false`, `Bad true` | conditions (P), (Q) |
| `cnt`, count matrix | numbers of goods of each type in the bundles |

A table in Section 11 of the paper lists the Lean names of the main steps of the proof.
