import Mathlib

/-!
# The statement of the main theorem, without the proof

This file contains everything that has to be read in order to know *what* has been proved: four definitions and two
theorems. It imports only Mathlib. The two proofs are replaced by `sorry` on purpose; the real proofs are in
`Formal/ThreeTypes.lean`, under the same names. The command `lake comparator` (configuration: `comparator.json`) checks
that the theorems proved there have exactly the statements given here and depend only on the standard axioms.

The setting: finitely many agents and finitely many indivisible goods; `v i g` is the value of good `g` for agent `i`, and
values are added over the goods of a bundle. An allocation is a function `owner : G → N` from goods to agents, so every
good is given to exactly one agent and nothing is left over.
-/

open Finset

namespace EFX

section Definitions

variable {N G : Type*} [Fintype N] [DecidableEq N] [Fintype G] [DecidableEq G]

/-- The bundle of agent `j`: the set of goods owned by `j`. -/
def bundle (owner : G → N) (j : N) : Finset G := univ.filter (fun g => owner g = j)

/-- The value of the bundle of agent `j` for agent `i`: the sum of the values `v i g` of the goods in it. -/
def val (v : N → G → ℝ) (owner : G → N) (i j : N) : ℝ := ∑ g ∈ bundle owner j, v i g

/-- EFX₀, envy-freeness up to any good in the strong form: for all agents `i ≠ j` and *every* good `g` in the bundle of
`j`, agent `i` values the bundle of `j` without `g` at most as much as the own bundle. The good `g` may have the value
zero for `i`. -/
def IsEFX0 (v : N → G → ℝ) (owner : G → N) : Prop :=
  ∀ i j, i ≠ j → ∀ g, owner g = j → val v owner i j - v i g ≤ val v owner i i

/-- Goods of `k` types, `sizes c` of them of type `c`. A good is a pair `g`; its first component `g.1` is its type. -/
abbrev Goods {k : ℕ} (sizes : Fin k → ℕ) := Σ c : Fin k, Fin (sizes c)

end Definitions

namespace Clock

/-- **Main theorem.** Let `n ≥ 1` agents have additive nonnegative values for goods of three types, `sizes t` goods of
type `t`, where `w i t` is the value of one good of type `t` for agent `i`. Then there is an allocation of all the goods
that is EFX₀. -/
theorem three_types {n : ℕ} (hn : 0 < n) (sizes : Fin 3 → ℕ) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 ≤ w i t) :
    ∃ owner : EFX.Goods sizes → Fin n, EFX.IsEFX0 (fun i g => w i g.1) owner := by
  sorry

/-- **Main theorem**, for an arbitrary finite set `G` of goods. The function `τ` gives the type of each good, and goods of
the same type have the same value for every agent. -/
theorem three_types_goods {n : ℕ} (hn : 0 < n) {G : Type*} [Fintype G] (v : Fin n → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (τ : G → Fin 3) (hτ : ∀ g g', τ g = τ g' → ∀ i, v i g = v i g') : ∃ owner : G → Fin n, IsEFX0 v owner := by
  sorry

end Clock

end EFX
