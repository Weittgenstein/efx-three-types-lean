import Formal.Cheapest

/-!
# Rounds on EFX0 count matrices

The main theorem uses `round_efx0` and `top_round`; the lemmas on `U`-rounds and `c`-readiness are not needed for it.

A *round* `ρ : Fin n → K` gives every agent `j` one more good of type `ρ j`.

* `round_efx0` (general round lemma): the round keeps EFX0 if
  (a) every viewer `i` likes its own new type at least as much as anybody else's (`w i (ρ j) ≤ w i (ρ i)`), and
  (b) whenever `j` had no good of type `ρ j`, viewer `i`'s envy towards `j` is at most `w i (ρ i)`.
  Column sums grow by the number of agents receiving each type (`round_sum`).
* `top_round` : `ρ i` a top type of `i` — always valid on an EFX0 matrix.
* `subset_round` (U-round): `ρ i` a favourite type of `i` inside a set `U` — valid on a `U`-ready matrix
  (bundles meeting no type of `U` are envied by at most `w i (ρ i)`); `ρ = const c` is a `c`-round.
* `cready_round`: `c`-readiness (bundles without `c` envied by at most `w i c`) survives every round with (a).
* `cready_iterate`: from a `c`-ready EFX0 matrix, any number of top rounds, `U`-rounds (`c ∈ U`) and
  `c`-rounds, in any order, give `c`-ready EFX0 matrices.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Rounds

open EFX.Cheapest

variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- The matrix after the round `ρ`. -/
def round (B : Fin n → K → ℕ) (ρ : Fin n → K) : Fin n → K → ℕ :=
  fun j t => B j t + if t = ρ j then 1 else 0

theorem V_round (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (ρ : Fin n → K) (i j : Fin n) :
    V w i (round B ρ j) = V w i (B j) + w i (ρ j) := by
  unfold V round
  push_cast
  simp [mul_add, Finset.sum_add_distrib]

theorem round_sum (B : Fin n → K → ℕ) (ρ : Fin n → K) (t : K) :
    ∑ j, round B ρ j t = ∑ j, B j t + (univ.filter (fun j => ρ j = t)).card := by
  unfold round
  rw [Finset.sum_add_distrib, Finset.card_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : t = ρ j <;> simp [h, eq_comm])

/-- EFX0 gives: if `j` holds some good, `i`'s envy towards `j` is at most `w i t` for each held type `t`. -/
theorem envy_le (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (hB : TypedEFX' w B) {i j : Fin n} (hij : i ≠ j)
    {t : K} (ht : 0 < B j t) : V w i (B j) - V w i (B i) ≤ w i t := by
  have := hB i j hij t ht
  change V w i (B j) - w i t ≤ V w i (B i) at this
  linarith

/-- **General round lemma.** -/
theorem round_efx0 (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (hB : TypedEFX' w B) (ρ : Fin n → K)
    (ha : ∀ i j, i ≠ j → w i (ρ j) ≤ w i (ρ i))
    (hb : ∀ i j, i ≠ j → B j (ρ j) = 0 → V w i (B j) - V w i (B i) ≤ w i (ρ i)) :
    TypedEFX' w (round B ρ) := by
  intro i j hij c hc
  show V w i (round B ρ j) - w i c ≤ V w i (round B ρ i)
  rw [V_round, V_round]
  by_cases hold : 0 < B j c
  · have := envy_le w B hB hij hold
    linarith [ha i j hij]
  · -- the only new type of `j` is `ρ j`
    have hcρ : c = ρ j := by
      by_contra h
      apply hold
      simpa [round, h] using hc
    subst hcρ
    have hz : B j (ρ j) = 0 := by omega
    linarith [hb i j hij hz]

/-- **Top round.** -/
theorem top_round (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (B : Fin n → K → ℕ) (hB : TypedEFX' w B)
    (τ : Fin n → K) (hτ : ∀ i t, w i t ≤ w i (τ i)) : TypedEFX' w (round B τ) := by
  refine round_efx0 w B hB τ (fun i j _ => hτ i (τ j)) ?_
  intro i j hij _
  by_cases hne : ∃ t, 0 < B j t
  · obtain ⟨t, ht⟩ := hne
    linarith [envy_le w B hB hij ht, hτ i t]
  · push Not at hne
    have h0 : V w i (B j) = 0 := by
      unfold V
      exact Finset.sum_eq_zero (fun t _ => by simp [Nat.le_zero.mp (hne t)])
    have hi : 0 ≤ V w i (B i) := Finset.sum_nonneg (fun t _ => mul_nonneg (hw i t) (Nat.cast_nonneg _))
    linarith [hw i (τ i)]

/-- `U`-readiness: a bundle that meets no type of `U` is envied by at most `w i (σ i)`. -/
def Ready (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (U : Finset K) (σ : Fin n → K) : Prop :=
  ∀ i j, i ≠ j → (∀ u ∈ U, B j u = 0) → V w i (B j) - V w i (B i) ≤ w i (σ i)

/-- **`U`-round** (each agent gets one good of a favourite type inside `U`). For `U = {c}`: a `c`-round. -/
theorem subset_round (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (hB : TypedEFX' w B) (U : Finset K)
    (σ : Fin n → K) (hσU : ∀ i, σ i ∈ U) (hσ : ∀ i, ∀ u ∈ U, w i u ≤ w i (σ i))
    (hR : Ready w B U σ) : TypedEFX' w (round B σ) := by
  refine round_efx0 w B hB σ (fun i j _ => hσ i (σ j) (hσU j)) ?_
  intro i j hij _
  by_cases hm : ∃ u ∈ U, 0 < B j u
  · obtain ⟨u, hu, hpos⟩ := hm
    linarith [envy_le w B hB hij hpos, hσ i u hu]
  · push Not at hm
    exact hR i j hij (fun u hu => Nat.le_zero.mp (hm u hu))

/-- `c`-readiness: a bundle without `c` is envied by at most `w i c`. -/
def CReady (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (c : K) : Prop :=
  ∀ i j, i ≠ j → B j c = 0 → V w i (B j) - V w i (B i) ≤ w i c

theorem ready_of_cready (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (c : K) (hc : CReady w B c)
    (U : Finset K) (hcU : c ∈ U) (σ : Fin n → K) (hσ : ∀ i, ∀ u ∈ U, w i u ≤ w i (σ i)) :
    Ready w B U σ :=
  fun i j hij hU => (hc i j hij (hU c hcU)).trans (hσ i c hcU)

/-- `c`-readiness survives every round in which each viewer likes its own new type best. -/
theorem cready_round (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (c : K) (hc : CReady w B c)
    (ρ : Fin n → K) (ha : ∀ i j, i ≠ j → w i (ρ j) ≤ w i (ρ i)) : CReady w (round B ρ) c := by
  intro i j hij hj
  rw [V_round, V_round]
  have hBj : B j c = 0 := by
    have : B j c ≤ round B ρ j c := Nat.le_add_right _ _
    omega
  linarith [hc i j hij hBj, ha i j hij]

/-- The kinds of rounds that keep `c`-readiness: a top-type round, or a favourite-in-`U` round with `c ∈ U`
(`U = {c}` is the `c`-round). -/
def Step (w : Fin n → K → ℝ) (c : K) (ρ : Fin n → K) : Prop :=
  (∀ i t, w i t ≤ w i (ρ i)) ∨
    ∃ U : Finset K, c ∈ U ∧ (∀ i, ρ i ∈ U) ∧ ∀ i, ∀ u ∈ U, w i u ≤ w i (ρ i)

theorem step_mono {w : Fin n → K → ℝ} {c : K} {ρ : Fin n → K} (h : Step w c ρ) :
    ∀ i j, i ≠ j → w i (ρ j) ≤ w i (ρ i) := by
  rcases h with hτ | ⟨U, _, hU, hσ⟩
  · exact fun i j _ => hτ i (ρ j)
  · exact fun i j _ => hσ i (ρ j) (hU j)

/-- One step from a `c`-ready EFX0 matrix gives a `c`-ready EFX0 matrix. -/
theorem cready_step (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (c : K) (B : Fin n → K → ℕ)
    (hB : TypedEFX' w B) (hc : CReady w B c) (ρ : Fin n → K) (h : Step w c ρ) :
    TypedEFX' w (round B ρ) ∧ CReady w (round B ρ) c := by
  refine ⟨?_, cready_round w B c hc ρ (step_mono h)⟩
  rcases h with hτ | ⟨U, hcU, hU, hσ⟩
  · exact top_round w hw B hB ρ hτ
  · exact subset_round w B hB U ρ hU hσ (ready_of_cready w B c hc U hcU ρ hσ)

/-- **Iteration.** Any finite list of steps keeps EFX0 and `c`-readiness. -/
theorem cready_iterate (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (c : K) :
    ∀ (L : List (Fin n → K)), (∀ ρ ∈ L, Step w c ρ) →
      ∀ B : Fin n → K → ℕ, TypedEFX' w B → CReady w B c →
        TypedEFX' w (L.foldl round B) ∧ CReady w (L.foldl round B) c := by
  intro L
  induction L with
  | nil => intro _ B hB hc; exact ⟨hB, hc⟩
  | cons ρ L ih =>
    intro hL B hB hc
    obtain ⟨h1, h2⟩ := cready_step w hw c B hB hc ρ (hL ρ (List.mem_cons_self ..))
    exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) _ h1 h2

/-- Non-vacuity: a `c`-ready EFX0 matrix and a genuine top round on it (two agents, two types). -/
example : ∃ (w : Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Fin 2 → ℕ) (τ : Fin 2 → Fin 2),
    (∀ i c, 0 ≤ w i c) ∧ TypedEFX' w B ∧ CReady w B 1 ∧ (∀ i t, w i t ≤ w i (τ i)) :=
  ⟨fun _ t => if t = 0 then 2 else 1, fun _ _ => 1, fun _ => 0,
    fun _ t => by dsimp only; split_ifs <;> norm_num, fun i j _ c _ => by simp; split_ifs <;> norm_num,
    fun i j _ h => by simp at h, fun _ t => by fin_cases t <;> simp⟩

end EFX.Rounds
