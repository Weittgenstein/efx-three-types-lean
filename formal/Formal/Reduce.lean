import Formal.Rounds
import Formal.TwoTypes

/-!
# Reduction by top rounds to a scarce favourite type

`τ i` is a top type of agent `i` (per item); `favCount τ t` is the number of agents whose top type is `t`.
A top round (`Rounds.top_round`) gives every agent one good of its top type and keeps EFX0, so
EFX0 at sizes `s` gives EFX0 at `s + favCount τ` (`goodAt_round`), and at `s + p • favCount τ`.

* `goodAt_of_scarce` (any number of types, any `n ≥ 1`): if EFX0 count matrices exist at
  every size in which some type `t` is *scarce* (`s t < favCount τ t`), they exist at every size. Proof:
  subtract `p = min_t ⌊sizes t / favCount τ t⌋` rounds; the type attaining the minimum is left scarce.
* `goodAt_of_contested` (three types, NONNEGATIVE values): scarce types with zero copies are two-type
  instances, settled by the theorem for two types (`TwoTypes.two_types_efx0`, turned into a count matrix by
  `typedEFX'_of_efx0` and `count_col`). So for three types EFX0 at all sizes follows from EFX0 at the *contested* sizes: some type `t`
  with `1 ≤ s t < favCount τ t` (at most `n - 1` copies of a type that is the favourite of more agents than it
  has copies).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Reduce

open EFX.Cheapest EFX.Rounds

variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- An EFX0 count matrix with column sums `s`. -/
def GoodAt (w : Fin n → K → ℝ) (s : K → ℕ) : Prop :=
  ∃ B : Fin n → K → ℕ, (∀ t, ∑ j, B j t = s t) ∧ TypedEFX' w B

/-- Number of agents whose top type is `t`. -/
def favCount (τ : Fin n → K) (t : K) : ℕ := (univ.filter (fun j => τ j = t)).card

theorem goodAt_round (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (τ : Fin n → K)
    (hτ : ∀ i t, w i t ≤ w i (τ i)) (s : K → ℕ) (h : GoodAt w s) :
    GoodAt w (fun t => s t + favCount τ t) := by
  obtain ⟨B, hcol, hB⟩ := h
  exact ⟨round B τ, fun t => by rw [round_sum, hcol t]; rfl, top_round w hw B hB τ hτ⟩

theorem goodAt_rounds (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (τ : Fin n → K)
    (hτ : ∀ i t, w i t ≤ w i (τ i)) (s : K → ℕ) (h : GoodAt w s) (p : ℕ) :
    GoodAt w (fun t => s t + p * favCount τ t) := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    have := goodAt_round w hw τ hτ _ ih
    convert this using 2 with t
    ring

/-- **Reduction to a scarce type.** EFX0 at every size where some type is scarce gives EFX0 at every size. -/
theorem goodAt_of_scarce (hn : 0 < n) (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (τ : Fin n → K)
    (hτ : ∀ i t, w i t ≤ w i (τ i)) (h : ∀ s : K → ℕ, (∃ t, s t < favCount τ t) → GoodAt w s)
    (sizes : K → ℕ) : GoodAt w sizes := by
  classical
  let T := univ.filter (fun t => 0 < favCount τ t)
  have hT : T.Nonempty := by
    refine ⟨τ ⟨0, hn⟩, ?_⟩
    have : 0 < favCount τ (τ ⟨0, hn⟩) := Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp⟩
    simpa [T] using this
  let f : K → ℕ := fun t => sizes t / favCount τ t
  let p := T.inf' hT f
  obtain ⟨t0, ht0T, ht0⟩ := Finset.exists_mem_eq_inf' hT f
  have hd0 : 0 < favCount τ t0 := by simpa [T] using ht0T
  have hle : ∀ t, p * favCount τ t ≤ sizes t := by
    intro t
    by_cases ht : 0 < favCount τ t
    · have hpt : p ≤ f t := Finset.inf'_le f (by simp [T, ht])
      calc p * favCount τ t ≤ f t * favCount τ t := Nat.mul_le_mul_right _ hpt
        _ ≤ sizes t := Nat.div_mul_le_self _ _
    · simp [Nat.eq_zero_of_not_pos ht]
  let s' : K → ℕ := fun t => sizes t - p * favCount τ t
  have hscarce : s' t0 < favCount τ t0 := by
    show sizes t0 - p * favCount τ t0 < favCount τ t0
    have hp : p = sizes t0 / favCount τ t0 := ht0
    rw [hp]
    have := Nat.mod_lt (sizes t0) hd0
    rw [Nat.mod_def] at this
    rwa [Nat.mul_comm] at this
  obtain ⟨B, hcol, hB⟩ := goodAt_rounds w hw τ hτ s' (h s' ⟨t0, hscarce⟩) p
  refine ⟨B, fun t => ?_, hB⟩
  rw [hcol t]
  have := hle t
  show sizes t - p * favCount τ t + p * favCount τ t = sizes t
  omega

end EFX.Reduce

namespace EFX.Reduce

open EFX.Cheapest

variable {n : ℕ}

/-- The count matrix of an EFX0 typed allocation satisfies the unguarded count condition. -/
theorem typedEFX'_of_efx0 {G K' : Type*} [Fintype G] [DecidableEq G] [Fintype K'] [DecidableEq K']
    (w : Fin n → K' → ℝ) (τ : G → K') (owner : G → Fin n)
    (h : IsEFX0 (fun i g => w i (τ g)) owner) : TypedEFX' w (count τ owner) := by
  intro i j hij c hc
  unfold count at hc
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
  have := h i j hij g hg.1
  simpa [val_typed, hg.2] using this

/-- Column sums of the count matrix of a complete allocation of `Goods sizes`. -/
theorem count_col {k : ℕ} (sizes : Fin k → ℕ) (owner : Goods sizes → Fin n) (c : Fin k) :
    ∑ j, count Sigma.fst owner j c = sizes c := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ g : Goods sizes, (∑ j : Fin n, if owner g = j ∧ g.1 = c then 1 else 0) =
      if g.1 = c then 1 else 0 := by
    intro g
    by_cases hg : g.1 = c
    · simp [hg]
    · simp [hg]
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A three-type size with a zero count is a two-type instance (nonnegative values). -/
theorem goodAt_two (hn : 0 < n) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 ≤ w i t) (s : Fin 3 → ℕ)
    (z : Fin 3) (hz : s z = 0) : GoodAt w s := by
  classical
  let a : Fin 3 := z + 1
  let b : Fin 3 := z + 2
  have hab : a ≠ b := by fin_cases z <;> decide
  have hza : z ≠ a := by fin_cases z <;> decide
  have hzb : z ≠ b := by fin_cases z <;> decide
  have hcover : ∀ t : Fin 3, t = z ∨ t = a ∨ t = b := by
    intro t; fin_cases z <;> fin_cases t <;> simp [a, b]
  obtain ⟨owner, hown⟩ := TwoTypes.two_types_efx0 hn ![s a, s b] (fun i => ![w i a, w i b])
    (fun i c => by fin_cases c <;> simp [hw])
  let cnt2 := count Sigma.fst owner
  have hcol2 : ∀ c, ∑ j, cnt2 j c = ![s a, s b] c := count_col _ owner
  have hT2 : TypedEFX' (fun i => ![w i a, w i b]) cnt2 := typedEFX'_of_efx0 _ _ owner hown
  let B0 : Fin n → Fin 3 → ℕ := fun j t => (if t = a then cnt2 j 0 else 0) + (if t = b then cnt2 j 1 else 0)
  have hval : ∀ i x, ∑ c, w i c * (B0 x c : ℝ) = w i a * cnt2 x 0 + w i b * cnt2 x 1 := by
    intro i x
    simp only [B0, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  refine ⟨B0, fun t => ?_, ?_⟩
  · rcases hcover t with h | h | h
    · subst h
      simp [B0, hza, hzb, hz]
    · subst h
      simpa [B0, hab, Finset.sum_add_distrib] using hcol2 0
    · subst h
      simpa [B0, hab.symm, Finset.sum_add_distrib] using hcol2 1
  · intro i j hij c hc
    rw [hval, hval]
    have h0 := hT2 i j hij 0
    have h1 := hT2 i j hij 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    by_cases hca : c = a
    · subst hca
      have : 0 < cnt2 j 0 := by simpa [B0, hab] using hc
      linarith [h0 this]
    · by_cases hcb : c = b
      · subst hcb
        have : 0 < cnt2 j 1 := by simpa [B0, hca] using hc
        linarith [h1 this]
      · simp [B0, hca, hcb] at hc

/-- **Three types: reduction to the contested sizes.** Nonnegative values, `τ i` a top type of `i`. If EFX0
count matrices exist at every size with a type `t` such that `1 ≤ s t < favCount τ t`, they exist at every
size. -/
theorem goodAt_of_contested (hn : 0 < n) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 ≤ w i t) (τ : Fin n → Fin 3)
    (hτ : ∀ i t, w i t ≤ w i (τ i))
    (h : ∀ s : Fin 3 → ℕ, (∃ t, 1 ≤ s t ∧ s t < favCount τ t) → GoodAt w s) (sizes : Fin 3 → ℕ) :
    GoodAt w sizes := by
  refine goodAt_of_scarce hn w hw τ hτ (fun s ⟨t, ht⟩ => ?_) sizes
  by_cases h0 : s t = 0
  · exact goodAt_two hn w hw s t h0
  · exact h s ⟨t, by omega, ht⟩

/-- Non-vacuity, part 1: contested sizes exist. Two agents with top type `0` make `favCount τ 0 = 2`, so the
size `![1, 0, 0]` is contested. -/
example : ∃ s : Fin 3 → ℕ, ∃ t, 1 ≤ s t ∧ s t < favCount (fun _ : Fin 2 => (0 : Fin 3)) t :=
  ⟨![1, 0, 0], 0, by decide, by decide⟩

/-- Non-vacuity, part 2: `goodAt_of_contested` applies to an instance with contested sizes, where the
hypothesis `h` is discharged at every contested size by an independent theorem (`good_t3c`: type `2` is
cheapest for both agents). Values `![3, 2, 1]` for both agents, top type `0`. -/
example (sizes : Fin 3 → ℕ) : GoodAt (n := 2) (fun _ => ![(3 : ℝ), 2, 1]) sizes := by
  have hpos : ∀ (i : Fin 2) (t : Fin 3), 0 < (fun _ : Fin 2 => ![(3 : ℝ), 2, 1]) i t := by
    intro i t; fin_cases t <;> norm_num
  refine goodAt_of_contested (by norm_num) _ (fun i t => (hpos i t).le) (fun _ => 0)
    (fun i t => by fin_cases t <;> norm_num) (fun s _ => ?_) sizes
  exact good_t3c (by norm_num) s _ hpos 2 (fun i t => by fin_cases t <;> norm_num)

end EFX.Reduce
