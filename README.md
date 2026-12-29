# EFX allocations exist for three types of goods

[![Lean proof](https://github.com/Weittgenstein/efx-three-types-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Weittgenstein/efx-three-types-lean/actions/workflows/lean.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2612.43424-b31b1b.svg)](https://arxiv.org/abs/2612.43424)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25682466.svg)](https://doi.org/10.5281/zenodo.25682466)

**[Paper (arXiv)](https://arxiv.org/abs/2612.43424)** · **[PDF](https://github.com/Weittgenstein/efx-three-types-lean/releases/latest/download/efx-three-types.pdf)** · **[Formal statement](formal/Challenge.lean)** · **[Lean proof](formal/)** · **[Check it yourself](#check-it-yourself)** · **[Cite](#citation)**

Some indivisible goods are to be divided among several people who value them differently. An allocation is *envy-free up to
any good* (EFX) if nobody prefers the bundle of another person after the removal of any single good from it. For additive
valuations, where the values of the goods in a bundle are added up, it is not known whether such an allocation of all the
goods always exists; the question is open already for four agents.

This repository contains a paper and a complete proof in Lean 4 for the case in which the goods are of three types, such as
any number of apples, pears and plums:

> **Theorem.** Let `n ≥ 1` agents have additive nonnegative valuations on a finite set of goods of three types, with any
> number of goods of each type. Then there is an allocation of all the goods that is EFX₀: for all agents `i ≠ j` and
> every good `g` in the bundle `A_j`, we have `v_i(A_j \ {g}) ≤ v_i(A_i)`.

EFX₀ is the strong form of the definition: `g` may be any good of the bundle, also one that is worth nothing to agent `i`.

## What was known

Additive valuations, any number of agents, any number of goods of each type:

| types | complete EFX allocations | source |
|---|---|---|
| goods, at most 2 types | always exist | Gorantla, Marwaha, Velusamy, [SODA 2023](https://doi.org/10.1137/1.9781611977554.ch13) |
| **goods, 3 types** | **always exist (EFX₀)** | **this work, [arXiv:2612.43424](https://arxiv.org/abs/2612.43424)** |
| goods, 4 or more types | open, as far as we know | |
| chores, 3 types | can fail to exist for every `n ≥ 4` | He, Tao, [arXiv:2606.08872](https://arxiv.org/abs/2606.08872) |

The theorem answers a question of Gorantla, Marwaha and Velusamy for three types. To the best of our knowledge (December
2026) it is the first existence result for three types of goods with arbitrarily many agents and goods. The introduction of
the paper discusses related work.

## The idea

![A timetable for four agents: agent 1 holds the scarce good a and pauses, agents 2 and 4 buy goods b, agent 3 buys goods c. After the purchases at time 3 all goods are handed out.](docs/timetable.svg)

One type, `a`, is scarce and acts as a token. The other two types get prices, and a common clock tells everybody when to buy
the next good of the type that gives more value for money. Then all agents have spent about the same amount at any time,
and in the relevant price range **every state of this process is EFX₀**. What remains is to use up all the goods: we look
for a price at which both priced types run out together. If there is none, there is a critical price at which one agent
switches type or two agents exchange the token. These cases are repaired by handing out the last goods one at a time, with
envy-cycle elimination and a covering lemma.

Sections 2 to 5 of the paper are a short introduction to the method: they contain a complete proof for two types.

## Check it yourself

You do not have to trust the author, the text of the paper or an AI system. It is enough to read the statement and to let
Lean check the proof.

**1. Read the statement.** [`formal/Challenge.lean`](formal/Challenge.lean) contains the definitions and the theorem
without the proof, in about 60 lines that depend only on Mathlib. No program can decide for you whether they say what they
should.

**2. Build the proof.** With the Lean version manager [elan](https://github.com/leanprover/elan) installed (the compiled
Mathlib needs about 8 GB of disk space):

```bash
cd formal
lake exe cache get
lake build
```

**3. Compare statement and proof.** In the folder `formal`, on Linux with
[bubblewrap](https://github.com/containers/bubblewrap) installed:

```bash
lake comparator
```

This program is part of Lean. It checks that the theorems that were proved are exactly those in `Challenge.lean`, that
the proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and that Lean's kernel
accepts it. It builds the proof itself in a sandbox. (Some versions of Ubuntu restrict such sandboxes; the
[workflow](.github/workflows/lean.yml) that we run on GitHub shows the setting that is needed there.) For the strongest
guarantee run it in a fresh copy of this repository, after `lake exe cache get` and before step 2.

**4. Run all checks.** In the main folder, with Python 3 and no further packages:

```bash
python3 scripts/check_lean.py
```

This takes a few minutes. The compiled proof is replayed, exported with everything it depends on, and checked by two
more programs, `nanoda` (written in Rust) and `con-leche`. Damaged proofs, a proof with `sorry` and a proof from an
additional axiom must be rejected. The output should contain `RESULT: all checks passed`. This script does not compare
the theorem with `Challenge.lean`: that the statement itself has not been changed is checked in step 3.
[`formal/README.md`](formal/README.md) has the details and the hash of the exported proof.

| this is checked by programs | this is not |
|---|---|
| the theorem for all `n ≥ 1`, all numbers of goods and all nonnegative real values | that the formal statement means what we say: read it |
| no `sorry`, no additional axioms, no `native_decide` | the text of the paper, which follows the same argument with some deviations (listed in Section 11) |
| the comparison of `Challenge.lean` with the proof | anything about algorithms, running time or efficiency: we make no such claim |

## Contents

| path | content |
|---|---|
| [`paper/`](paper/) | LaTeX sources of the paper; `main.tex` compiles with any recent LaTeX distribution, for example with `tectonic main.tex` in this folder |
| [`formal/Challenge.lean`](formal/Challenge.lean) | the statement without the proof |
| [`formal/Formal/`](formal/Formal/) | the proof: 27 modules, about 10,500 lines; the final theorems are in [`ThreeTypes.lean`](formal/Formal/ThreeTypes.lean) |
| [`scripts/check_lean.py`](scripts/check_lean.py) | all checks of the formal proof |
| [`scripts/check_examples.py`](scripts/check_examples.py) | recomputes the numerical examples of the paper with exact fractions |
| [`formalization.yaml`](formalization.yaml) | machine-readable description of the formalization |

Section 11 of the paper lists, step by step, where each part of the written proof is found in the Lean files.

## The role of AI

The proof, its formalization, the scripts and the text of the paper were produced by an AI system (Claude, Anthropic).
The human author set the goal and the rules, arranged for critical reviews by an AI model of another company, decided what
to formalize and publish, and takes responsibility for the publication, but did not check the proof line by line. The
paper has not been peer reviewed. This is why the formal proof and the ways to check it have so much weight here.
Section 12 of the paper gives the full account, including the errors that were found on the way.

## Citation

```bibtex
@misc{Song2026EFX,
  author        = {Song, Linwei},
  title         = {{EFX} Allocations Exist for Three Types of Goods},
  year          = {2026},
  eprint        = {2612.43424},
  archivePrefix = {arXiv},
  primaryClass  = {cs.GT},
  doi           = {10.48550/arXiv.2612.43424}
}
```

If you use the formal proof, please cite the archived version as well:

```bibtex
@misc{Song2026EFXLean,
  author       = {Song, Linwei},
  title        = {{EFX} Allocations Exist for Three Types of Goods},
  year         = {2026},
  howpublished = {Zenodo, \url{https://doi.org/10.5281/zenodo.25682467}},
  note         = {Paper and formal proof in Lean 4, version 1.0.0, \url{https://github.com/Weittgenstein/efx-three-types-lean}}
}
```

Please give the version that you used; the [releases](https://github.com/Weittgenstein/efx-three-types-lean/releases) list
all versions. Each version is archived on Zenodo with a DOI of its own; the DOI
[10.5281/zenodo.25682466](https://doi.org/10.5281/zenodo.25682466) always leads to the latest one. GitHub offers citation data
under "Cite this repository".

## Questions and errors

Reports of errors and of unclear passages are welcome, in the paper as well as in the Lean files. Please open an
[issue](https://github.com/Weittgenstein/efx-three-types-lean/issues) and name the section or the Lean declaration.

## License

The paper, that is, everything in the folder [`paper/`](paper/), is licensed under [CC BY 4.0](paper/LICENSE). Everything else
in this repository, in particular the Lean files and the scripts, is licensed under the [Apache License 2.0](LICENSE).

Copyright 2026 Linwei Song.
