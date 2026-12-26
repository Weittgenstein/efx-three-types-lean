import Formal.TwoTypes

/-!
# Adding a commonly cheapest good, and three types with a common cheapest type

The main theorem uses only the definition `V` of this file. The theorems treat a special case separately.

* `add_cheapest` (in the style of Plaut and Roughgarden, for count matrices): if `B` is an EFX0 count matrix
  and the type `g` is, for every agent, per item no more valuable than any type, then some EFX0 count
  matrix has the same column sums plus one good of type `g`.
  Proof: among the reassignments `j ↦ B (σ j)` of the bundles that are EFX0, take one of maximal
  utilitarian welfare (`exists_source`). If every agent were envied, choose an envier `f p` of each `p`;
  on the periodic points of `f` the map `f` is a bijection, and handing each periodic bundle to its
  envier weakly improves everybody (`efx_of_improve`: EFX0 is kept) and strictly improves the periodic
  agents — contradicting maximality. So some agent `p` is envied by nobody; give it the new good.
* `t3c_efx0`: three types, any `n ≥ 1`, any sizes, nonnegative values, and a type `c` with
  `w i c ≤ w i t` for all `i, t`: a complete EFX0 allocation exists. The other two types are handled by
  `TwoTypes.good_two`, the `c`-goods are added one by one by `add_cheapest`; nonnegative values by the
  perturbation limit `efx0_of_seq` (a uniform shift keeps `c` cheapest).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Cheapest

variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- Agent `i`'s value for a count vector. -/
def V (w : Fin n → K → ℝ) (i : Fin n) (x : K → ℕ) : ℝ := ∑ c, w i c * (x c : ℝ)

/-- If every agent weakly prefers its new bundle, a reassignment of the bundles keeps EFX0. -/
theorem efx_of_improve (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (B : Fin n → K → ℕ)
    (hB : TypedEFX' w B) (π : Equiv.Perm (Fin n)) (himp : ∀ i, V w i (B i) ≤ V w i (B (π i))) :
    TypedEFX' w (fun j => B (π j)) := by
  intro i j hij c hc
  show V w i (B (π j)) - w i c ≤ V w i (B (π i))
  by_cases h : π j = i
  · rw [h]; linarith [hw i c, himp i]
  · have := hB i (π j) (Ne.symm h) c hc
    change V w i (B (π j)) - w i c ≤ V w i (B i) at this
    linarith [himp i]

/-- Every self-map of a nonempty finite type has a periodic point. -/
theorem exists_periodicPt (f : Fin n → Fin n) (x0 : Fin n) : ∃ y, y ∈ Function.periodicPts f := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] x0)
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨f^[a] x0, Function.mk_mem_periodicPts (n := b - a) (by omega) ?_⟩
    show f^[b - a] (f^[a] x0) = f^[a] x0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he.symm
  · refine ⟨f^[b] x0, Function.mk_mem_periodicPts (n := a - b) (by omega) ?_⟩
    show f^[a - b] (f^[b] x0) = f^[b] x0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he

/-- An EFX0 reassignment of the bundles of `B` in which some agent `p` is envied by nobody. -/
theorem exists_source (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (B : Fin n → K → ℕ)
    (hB : TypedEFX' w B) (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin n), TypedEFX' w (fun j => B (σ j)) ∧
      ∃ p, ∀ i, i ≠ p → V w i (B (σ p)) ≤ V w i (B (σ i)) := by
  classical
  let S : Finset (Equiv.Perm (Fin n)) := univ.filter (fun σ => TypedEFX' w (fun j => B (σ j)))
  have h1 : (1 : Equiv.Perm (Fin n)) ∈ S := by simpa [S] using hB
  obtain ⟨σ, hσS, hmax⟩ := Finset.exists_max_image S (fun σ => ∑ i, V w i (B (σ i))) ⟨1, h1⟩
  have hσ : TypedEFX' w (fun j => B (σ j)) := (Finset.mem_filter.mp hσS).2
  refine ⟨σ, hσ, ?_⟩
  by_contra hno
  push Not at hno
  choose f hf using hno
  -- `f p ≠ p` envies `p`
  let C := Function.periodicPts f
  obtain ⟨y0, hy0⟩ := exists_periodicPt f ⟨0, hn⟩
  let e : Equiv.Perm C := (Function.bijOn_periodicPts f).equiv f
  let τ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype e
  have hτC : ∀ x (hx : x ∈ C), τ x = f x := by
    intro x hx
    rw [show τ x = ((e ⟨x, hx⟩ : C) : Fin n) from Equiv.Perm.ofSubtype_apply_of_mem e hx]
    rfl
  have hτn : ∀ x, x ∉ C → τ x = x := fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem e hx
  have hmem : ∀ x, τ x ∈ C ↔ x ∈ C := Equiv.Perm.ofSubtype_apply_mem_iff_mem e
  let π : Equiv.Perm (Fin n) := τ.symm
  let X : Fin n → K → ℕ := fun j => B (σ j)
  have hstep : ∀ i ∈ C, V w i (X i) < V w i (X (π i)) := by
    intro i hi
    have hy : τ (π i) = i := τ.apply_symm_apply i
    have hyC : π i ∈ C := (hmem (π i)).mp (by rw [hy]; exact hi)
    have hfy : f (π i) = i := by rw [← hτC _ hyC, hy]
    have := (hf (π i)).2
    rw [hfy] at this
    exact this
  have himp : ∀ i, V w i (X i) ≤ V w i (X (π i)) := by
    intro i
    by_cases hi : i ∈ C
    · exact (hstep i hi).le
    · have : π i = i := by
        rw [Equiv.symm_apply_eq]; exact (hτn i hi).symm
      rw [this]
  have hnew : TypedEFX' w (fun j => B ((σ * π) j)) :=
    efx_of_improve w hw X hσ π himp
  have hmemS : σ * π ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩
  have hlt : ∑ i, V w i (B (σ i)) < ∑ i, V w i (B ((σ * π) i)) :=
    Finset.sum_lt_sum (fun i _ => himp i) ⟨y0, Finset.mem_univ _, hstep y0 hy0⟩
  exact absurd (hmax _ hmemS) (not_le.mpr hlt)

theorem V_add (w : Fin n → K → ℝ) (i : Fin n) (x : K → ℕ) (g : K) (b : Prop) [Decidable b] :
    V w i (fun t => x t + if b ∧ t = g then 1 else 0) = V w i x + if b then w i g else 0 := by
  unfold V
  by_cases hb : b
  · simp only [hb, true_and, ↓reduceIte]
    push_cast
    simp [mul_add, Finset.sum_add_distrib]
  · simp [hb]

/-- **Adding a cheapest good.** One more good of a type that every agent finds cheapest (per item). -/
theorem add_cheapest (w : Fin n → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) (g : K)
    (hg : ∀ i c, w i g ≤ w i c) (hn : 0 < n) (B : Fin n → K → ℕ) (hB : TypedEFX' w B) :
    ∃ B' : Fin n → K → ℕ, TypedEFX' w B' ∧
      ∀ t, ∑ j, B' j t = ∑ j, B j t + if t = g then 1 else 0 := by
  classical
  obtain ⟨σ, hσ, p, hp⟩ := exists_source w hw B hB hn
  refine ⟨fun j t => B (σ j) t + if j = p ∧ t = g then 1 else 0, ?_, ?_⟩
  · intro i j hij c hc
    show V w i (fun t => B (σ j) t + if j = p ∧ t = g then 1 else 0) - w i c ≤
      V w i (fun t => B (σ i) t + if i = p ∧ t = g then 1 else 0)
    rw [V_add, V_add]
    by_cases hjp : j = p
    · subst hjp
      simp only [↓reduceIte, hij, add_zero]
      linarith [hp i hij, hg i c]
    · have hc' : 0 < B (σ j) c := by simpa [hjp] using hc
      have := hσ i j hij c hc'
      change V w i (B (σ j)) - w i c ≤ V w i (B (σ i)) at this
      simp only [hjp, ↓reduceIte, add_zero]
      split_ifs <;> linarith [hw i g]
  · intro t
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun j => B j t)]
    by_cases ht : t = g <;> simp [ht]

/-! ## Three types with a common cheapest type -/

/-- Common cheapest type in position `2`, positive values, count matrices. -/
theorem good_t3c_last (hn : 0 < n) (sizes : Fin 3 → ℕ) (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i t, 0 < w i t) (hc : ∀ i t, w i 2 ≤ w i t) : Good sizes w := by
  obtain ⟨cnt2, hcol2, hT2⟩ := TwoTypes.good_two hn (fun t : Fin 2 => sizes t.castSucc)
    (fun i t => w i t.castSucc) (fun i t => hw i _)
  let B0 : Fin n → Fin 3 → ℕ := fun j => ![cnt2 j 0, cnt2 j 1, 0]
  have hB0 : TypedEFX' w B0 := by
    intro i j hij c hc
    have h0 := hT2 i j hij 0
    have h1 := hT2 i j hij 1
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, B0] at h0 h1 ⊢
    fin_cases c
    · simp only at hc
      have := h0 hc
      simp at this ⊢; linarith
    · simp only at hc
      have := h1 hc
      simp at this ⊢; linarith
    · simp [B0] at hc
  have key : ∀ m : ℕ, ∃ B : Fin n → Fin 3 → ℕ, TypedEFX' w B ∧
      ∑ j, B j 0 = sizes 0 ∧ ∑ j, B j 1 = sizes 1 ∧ ∑ j, B j 2 = m := by
    intro m
    induction m with
    | zero =>
      refine ⟨B0, hB0, ?_, ?_, ?_⟩
      · simpa [B0] using hcol2 0
      · simpa [B0] using hcol2 1
      · simp [B0]
    | succ m ih =>
      obtain ⟨B, hB, h0, h1, h2⟩ := ih
      obtain ⟨B', hB', hs⟩ := add_cheapest w (fun i t => (hw i t).le) 2 hc hn B hB
      refine ⟨B', hB', ?_, ?_, ?_⟩
      · rw [hs 0, h0]; simp
      · rw [hs 1, h1]; simp
      · rw [hs 2, h2]; simp
  obtain ⟨B, hB, h0, h1, h2⟩ := key (sizes 2)
  refine ⟨B, fun t => ?_, hB⟩
  fin_cases t
  · exact h0
  · exact h1
  · exact h2

/-- Any common cheapest type `c`, positive values, count matrices. -/
theorem good_t3c (hn : 0 < n) (sizes : Fin 3 → ℕ) (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i t, 0 < w i t) (c : Fin 3) (hc : ∀ i t, w i c ≤ w i t) : Good sizes w := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 2 c
  have he2 : e 2 = c := Equiv.swap_apply_left 2 c
  obtain ⟨B, hcol, hB⟩ := good_t3c_last hn (fun t => sizes (e t)) (fun i t => w i (e t))
    (fun i t => hw i _) (fun i t => by rw [he2]; exact hc i _)
  refine ⟨fun j t => B j (e.symm t), fun t => by simpa using hcol (e.symm t), ?_⟩
  intro i j hij d hd
  have := hB i j hij (e.symm d) hd
  have hs : ∀ x : Fin 3 → ℕ,
      ∑ t, w i (e t) * (x t : ℝ) = ∑ t, w i t * (x (e.symm t) : ℝ) := fun x => by
    rw [← Equiv.sum_comp e (fun t => w i t * (x (e.symm t) : ℝ))]
    simp
  rw [hs (B j), hs (B i)] at this
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-- **Common cheapest type.** Three types of goods, any `n ≥ 1`, any sizes, nonnegative values, and a type `c`
that every agent finds (weakly) cheapest per item: a complete EFX0 allocation exists. -/
theorem t3c_efx0 (hn : 0 < n) (sizes : Fin 3 → ℕ) (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i t, 0 ≤ w i t) (c : Fin 3) (hc : ∀ i t, w i c ≤ w i t) :
    ∃ owner : Goods sizes → Fin n, IsEFX0 (fun i g => w i g.1) owner := by
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hgood : ∀ k : ℕ, ∃ owner : Goods sizes → Fin n,
      IsEFX (fun i g => w i g.1 + 1 / ((k : ℝ) + 1)) owner := by
    intro k
    have hpos : ∀ i t, 0 < w i t + 1 / ((k : ℝ) + 1) := fun i t => by linarith [hw i t, hε k]
    obtain ⟨cnt, hcol, hT⟩ := good_t3c hn sizes (fun i t => w i t + 1 / ((k : ℝ) + 1)) hpos c
      (fun i t => by linarith [hc i t])
    obtain ⟨owner, hown⟩ := realizable sizes cnt hcol
    refine ⟨owner, (typed_efx_iff (fun i t => w i t + 1 / ((k : ℝ) + 1)) Sigma.fst owner).mpr ?_⟩
    rw [hown, typedEFX_iff_unguarded _ hpos]
    exact hT
  choose o ho using hgood
  exact efx0_of_seq (fun i g => w i g.1) (fun i g => hw i g.1) o ho

end EFX.Cheapest
