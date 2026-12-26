import Formal.EFX

/-!
# Count matrices and allocations

The proof of the main theorem constructs count matrices (how many goods of each type every agent gets). It uses
`typedEFX_iff_unguarded`, `realizable` and the definitions `TypedEFX'`, `Goods` and `Good` of this file. The other
lemmas are general facts about scaling, normalisation and symmetry, which the main theorem does not use.

* `typedEFX_iff_unguarded` — for `w > 0` the guard in `TypedEFX` can be dropped.
* `isEFX_smul_iff` — EFX is invariant under positive per-agent scaling (row normalisation).
* `realizable` — every nonnegative integer matrix with column sums `sizes` is the count matrix of an
  actual complete allocation of the goods `Σ c, Fin (sizes c)`.
* `typedEFX_perm_agents`, `typedEFX_perm_types` — invariance under relabelling agents / types
  (the facts behind the symmetry reductions below).
* `family_of_normalized` — if every normalised positive weight matrix admits some realizable count
  matrix satisfying the unguarded condition, then every positive typed instance has a complete EFX
  allocation.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX

/-- `TypedEFX` without the `0 < w i c` guard: removing any good that is present in the bundle ends the envy. -/
def TypedEFX' {N K : Type*} [Fintype K] (w : N → K → ℝ) (cnt : N → K → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ c, 0 < cnt j c →
    (∑ c', w i c' * (cnt j c' : ℝ)) - w i c ≤ ∑ c', w i c' * (cnt i c' : ℝ)

theorem typedEFX_iff_unguarded {N K : Type*} [Fintype K] (w : N → K → ℝ) (hw : ∀ i c, 0 < w i c)
    (cnt : N → K → ℕ) : TypedEFX w cnt ↔ TypedEFX' w cnt :=
  ⟨fun h i j hij c hc => h i j hij c hc (hw i c), fun h i j hij c hc _ => h i j hij c hc⟩

section Scaling

variable {N G : Type*} [Fintype N] [DecidableEq N] [Fintype G] [DecidableEq G]

theorem val_smul (v : N → G → ℝ) (lam : N → ℝ) (owner : G → N) (i j : N) :
    val (fun i g => lam i * v i g) owner i j = lam i * val v owner i j := by
  unfold val; rw [Finset.mul_sum]

/-- EFX is invariant under multiplying each agent's valuation by a positive constant. -/
theorem isEFX_smul_iff (v : N → G → ℝ) (lam : N → ℝ) (hlam : ∀ i, 0 < lam i) (owner : G → N) :
    IsEFX (fun i g => lam i * v i g) owner ↔ IsEFX v owner := by
  constructor
  · intro h i j hij g hg hv
    have := h i j hij g hg (mul_pos (hlam i) hv)
    rw [val_smul, val_smul] at this
    have hl := hlam i
    nlinarith
  · intro h i j hij g hg hv
    have hv' : 0 < v i g := by
      by_contra hc
      push Not at hc
      have : lam i * v i g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam i).le hc
      linarith
    have := h i j hij g hg hv'
    rw [val_smul, val_smul]
    have hl := hlam i
    nlinarith

end Scaling

section Realize

/-- Every count matrix with the right column sums is realised by a complete allocation of the goods
`Σ c, Fin (sizes c)` (goods of type `c` are the elements of `Fin (sizes c)`). -/
theorem realizable {n k : ℕ} (sizes : Fin k → ℕ) (cnt : Fin n → Fin k → ℕ)
    (hcol : ∀ c, ∑ j, cnt j c = sizes c) :
    ∃ owner : (Σ c : Fin k, Fin (sizes c)) → Fin n, count Sigma.fst owner = cnt := by
  classical
  -- for each type c, split Fin (sizes c) into consecutive blocks of lengths cnt 0 c, cnt 1 c, ...
  let e : ∀ c, Fin (sizes c) ≃ Σ j : Fin n, Fin (cnt j c) := fun c =>
    (finCongr (hcol c).symm).trans finSigmaFinEquiv.symm
  refine ⟨fun g => (e g.1 g.2).1, ?_⟩
  funext j c
  unfold count
  -- the goods of type c owned by j correspond to the block of j in Σ j', Fin (cnt j' c)
  have h1 : (univ.filter (fun g : (Σ c : Fin k, Fin (sizes c)) => (e g.1 g.2).1 = j ∧ g.1 = c)) =
      (univ.filter (fun x : Fin (sizes c) => (e c x).1 = j)).map ⟨Sigma.mk c, sigma_mk_injective⟩ := by
    ext ⟨c', x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      cases hxy
      exact ⟨hy, rfl⟩
  rw [h1, Finset.card_map]
  have h2 : (univ.filter (fun x : Fin (sizes c) => (e c x).1 = j)).card =
      (univ.filter (fun y : Σ j' : Fin n, Fin (cnt j' c) => y.1 = j)).card := by
    apply Finset.card_bij (fun x _ => e c x)
    · intro x hx; simpa using hx
    · intro x _ y _ hxy; exact (e c).injective hxy
    · intro y hy
      exact ⟨(e c).symm y, by simpa using hy, by simp⟩
  rw [h2]
  have h3 : (univ.filter (fun y : Σ j' : Fin n, Fin (cnt j' c) => y.1 = j)) =
      (univ : Finset (Fin (cnt j c))).map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
    ext ⟨j', y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨y, rfl⟩
    · rintro ⟨z, hz⟩; cases hz; rfl
  rw [h3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end Realize

section Perm

variable {N K : Type*} [Fintype K]

/-- Relabelling agents: `TypedEFX` holds for the permuted instance iff it holds for the original. -/
theorem typedEFX_perm_agents (σ : N ≃ N) (w : N → K → ℝ) (cnt : N → K → ℕ) :
    TypedEFX (fun i => w (σ i)) (fun j => cnt (σ j)) ↔ TypedEFX w cnt := by
  constructor
  · intro h i j hij c hc hw
    have := h (σ.symm i) (σ.symm j) (fun e => hij (σ.symm.injective e)) c (by simpa using hc)
      (by simpa using hw)
    simpa using this
  · intro h i j hij c hc hw
    exact h (σ i) (σ j) (fun e => hij (σ.injective e)) c hc hw

/-- Relabelling types (any permutation of `K`; the family is preserved when it maps each type to one of
the same size, as in `Sym2` below). -/
theorem typedEFX_perm_types (π : K ≃ K) (w : N → K → ℝ) (cnt : N → K → ℕ) :
    TypedEFX (fun i c => w i (π c)) (fun j c => cnt j (π c)) ↔ TypedEFX w cnt := by
  have hs : ∀ (f : K → ℝ), ∑ c, f (π c) = ∑ c, f c := fun f => Equiv.sum_comp π f
  constructor
  · intro h i j hij c hc hw
    have := h i j hij (π.symm c) (by simpa using hc) (by simpa using hw)
    simpa [hs (fun c => w i c * (cnt j c : ℝ)), hs (fun c => w i c * (cnt i c : ℝ))] using this
  · intro h i j hij c hc hw
    have := h i j hij (π c) hc hw
    simpa [hs (fun c => w i c * (cnt j c : ℝ)), hs (fun c => w i c * (cnt i c : ℝ))] using this

end Perm

section Family

/-- The goods of the typed family with type sizes `sizes`. -/
abbrev Goods {k : ℕ} (sizes : Fin k → ℕ) := Σ c : Fin k, Fin (sizes c)

/-- **Bridge.** Suppose every normalised strictly positive weight matrix `w`
(`∑ c, sizes c * w i c = 1` for every agent) admits some count matrix with column sums `sizes`
satisfying the unguarded condition `TypedEFX'`. Then every strictly positive
typed instance has a complete EFX allocation, and every nonnegative one a complete EFX0 allocation
(by `efx0_of_efx_pos_typed`). -/
theorem family_of_normalized {n k : ℕ} (sizes : Fin k → ℕ) (hsz : ∀ c, 0 < sizes c)
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → (∀ i, ∑ c, (sizes c : ℝ) * w i c = 1) →
      ∃ cnt : Fin n → Fin k → ℕ, (∀ c, ∑ j, cnt j c = sizes c) ∧ TypedEFX' w cnt)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 < w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX (fun i g => w i g.1) owner := by
  classical
  by_cases hk : k = 0
  · -- no goods at all: the empty allocation is EFX vacuously
    subst hk
    exact ⟨fun g => Fin.elim0 g.1, fun i j _ g => Fin.elim0 g.1⟩
  -- normalise each row
  have hpos : ∀ i, 0 < ∑ c, (sizes c : ℝ) * w i c := by
    intro i
    have hk' : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hk⟩, mem_univ _⟩
    exact Finset.sum_pos (fun c _ => mul_pos (by exact_mod_cast hsz c) (hw i c)) hk'
  set lam : Fin n → ℝ := fun i => 1 / ∑ c, (sizes c : ℝ) * w i c with hlamdef
  have hlam : ∀ i, 0 < lam i := fun i => by simp only [hlamdef]; exact one_div_pos.mpr (hpos i)
  let w' : Fin n → Fin k → ℝ := fun i c => lam i * w i c
  have hw' : ∀ i c, 0 < w' i c := fun i c => mul_pos (hlam i) (hw i c)
  have hnorm : ∀ i, ∑ c, (sizes c : ℝ) * w' i c = 1 := by
    intro i
    have e : ∑ c, (sizes c : ℝ) * w' i c = lam i * ∑ c, (sizes c : ℝ) * w i c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by simp only [w']; ring)
    rw [e, hlamdef]
    exact one_div_mul_cancel (hpos i).ne'
  obtain ⟨cnt, hcol, hT⟩ := H w' hw' hnorm
  obtain ⟨owner, hown⟩ := realizable sizes cnt hcol
  refine ⟨owner, ?_⟩
  -- EFX for w' via the typed reduction, then undo the scaling
  have h1 : TypedEFX w' (count Sigma.fst owner) := by
    rw [hown, typedEFX_iff_unguarded w' hw']; exact hT
  have h2 : IsEFX (fun i (g : Goods sizes) => w' i g.1) owner := (typed_efx_iff w' Sigma.fst owner).mpr h1
  exact (isEFX_smul_iff (fun i (g : Goods sizes) => w i g.1) lam hlam owner).mp h2

end Family

section Symmetry

/-! ### Symmetry breaking is without loss of generality

`Good sizes w` : some count matrix with the right column sums satisfies the unguarded EFX condition at `w`.
`Sym1` and `Sym2` describe two regions of normalised weights. To prove `Good` for all normalised weights it
suffices to prove it for the weights in one of these regions. -/

variable {n k : ℕ}

def Normalized (sizes : Fin k → ℕ) (w : Fin n → Fin k → ℝ) : Prop :=
  ∀ i, ∑ c, (sizes c : ℝ) * w i c = 1

def Good (sizes : Fin k → ℕ) (w : Fin n → Fin k → ℝ) : Prop :=
  ∃ cnt : Fin n → Fin k → ℕ, (∀ c, ∑ j, cnt j c = sizes c) ∧ TypedEFX' w cnt

/-- First region: all agents sorted by their weight for type 0. -/
def Sym1 (w : Fin n → Fin k → ℝ) : Prop :=
  ∀ hk : 0 < k, Antitone (fun i => w i ⟨0, hk⟩)

/-- Second region: agent 0's weights non-increasing inside each class of equal-size types, and agents
`1..n-1` sorted by their weight for type 0. -/
def Sym2 (sizes : Fin k → ℕ) (w : Fin n → Fin k → ℝ) : Prop :=
  (∀ hn : 0 < n, ∀ c c' : Fin k, c ≤ c' → sizes c = sizes c' → w ⟨0, hn⟩ c' ≤ w ⟨0, hn⟩ c) ∧
  (∀ hk : 0 < k, ∀ i i' : Fin n, 0 < i.val → i ≤ i' → w i' ⟨0, hk⟩ ≤ w i ⟨0, hk⟩)

theorem good_transport (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k))
    (hπ : ∀ c, sizes (π c) = sizes c) (w : Fin n → Fin k → ℝ)
    (h : Good sizes (fun i c => w (σ i) (π c))) : Good sizes w := by
  obtain ⟨cnt1, hcol, hT⟩ := h
  refine ⟨fun j c => cnt1 (σ.symm j) (π.symm c), ?_, ?_⟩
  · intro c
    have h1 := hcol (π.symm c)
    have h2 := hπ (π.symm c)
    simp only [Equiv.apply_symm_apply] at h2
    rw [Equiv.sum_comp σ.symm (fun j => cnt1 j (π.symm c)), h1, h2]
  · intro i j hij c hc
    have hij' : σ.symm i ≠ σ.symm j := fun e => hij (σ.symm.injective e)
    have h := hT (σ.symm i) (σ.symm j) hij' (π.symm c) hc
    simp only [Equiv.apply_symm_apply] at h
    have e1 : ∀ a : Fin n, ∑ c', w i c' * (cnt1 a (π.symm c') : ℝ) =
        ∑ c', w i (π c') * (cnt1 a c' : ℝ) := fun a => by
      rw [← Equiv.sum_comp π]; simp
    show (∑ c', w i c' * (cnt1 (σ.symm j) (π.symm c') : ℝ)) - w i c ≤
      ∑ c', w i c' * (cnt1 (σ.symm i) (π.symm c') : ℝ)
    rw [e1, e1]; exact h

theorem normalized_transport (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k))
    (hπ : ∀ c, sizes (π c) = sizes c) (w : Fin n → Fin k → ℝ) (h : Normalized sizes w) :
    Normalized sizes (fun i c => w (σ i) (π c)) := by
  intro i
  have e : ∑ c, (sizes c : ℝ) * w (σ i) (π c) = ∑ c, (sizes (π c) : ℝ) * w (σ i) (π c) := by
    simp only [hπ]
  rw [e, Equiv.sum_comp π (fun c => (sizes c : ℝ) * w (σ i) c)]
  exact h (σ i)

theorem good_of_region (sizes : Fin k → ℕ) (R : (Fin n → Fin k → ℝ) → Prop)
    (hR : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w →
      ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)), (∀ c, sizes (π c) = sizes c) ∧
        R (fun i c => w (σ i) (π c)))
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w → R w → Good sizes w)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 < w i c) (hN : Normalized sizes w) : Good sizes w := by
  obtain ⟨σ, π, hπ, hRw⟩ := hR w hw hN
  exact good_transport sizes σ π hπ w
    (H _ (fun i c => hw (σ i) (π c)) (normalized_transport sizes σ π hπ w hN) hRw)

theorem sym1_wlog (sizes : Fin k → ℕ) (w : Fin n → Fin k → ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)), (∀ c, sizes (π c) = sizes c) ∧
      Sym1 (fun i c => w (σ i) (π c)) := by
  by_cases hk : 0 < k
  · refine ⟨Tuple.sortDesc (fun i => w i ⟨0, hk⟩), Equiv.refl _, fun c => rfl, ?_⟩
    intro hk'
    exact Tuple.antitone_sortDesc (fun i => w i ⟨0, hk⟩)
  · exact ⟨Equiv.refl _, Equiv.refl _, fun c => rfl, fun hk' => absurd hk' hk⟩

theorem sym2_wlog (sizes : Fin k → ℕ) (hmono : Monotone sizes) (w : Fin n → Fin k → ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)), (∀ c, sizes (π c) = sizes c) ∧
      Sym2 sizes (fun i c => w (σ i) (π c)) := by
  classical
  by_cases hn : 0 < n
  swap
  · refine ⟨Equiv.refl _, Equiv.refl _, fun c => rfl, fun hn' => absurd hn' hn, ?_⟩
    intro _ i; exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) hn
  set a0 : Fin n := ⟨0, hn⟩
  -- stage 1: sort the types by (size, decreasing weight of agent 0)
  let key1 : Fin k → ℕ ×ₗ ℝᵒᵈ := fun c => toLex (sizes c, OrderDual.toDual (w a0 c))
  let π := Tuple.sort key1
  have hm1 : Monotone (key1 ∘ π) := Tuple.monotone_sort key1
  have hs_mono : Monotone (sizes ∘ π) := by
    intro c c' hcc
    have := hm1 hcc
    simp only [Function.comp, key1, Prod.Lex.toLex_le_toLex'] at this
    exact this.1
  have hsπ : sizes ∘ π = sizes ∘ (Equiv.refl (Fin k)) :=
    Tuple.unique_monotone hs_mono (by simpa using hmono)
  have hπ : ∀ c, sizes (π c) = sizes c := fun c => congrFun hsπ c
  have hw1 : ∀ c c' : Fin k, c ≤ c' → sizes c = sizes c' → w a0 (π c') ≤ w a0 (π c) := by
    intro c c' hcc hs
    have := hm1 hcc
    simp only [Function.comp, key1, Prod.Lex.toLex_le_toLex'] at this
    have := this.2 (by rw [hπ, hπ, hs])
    simpa using this
  by_cases hk : 0 < k
  swap
  · refine ⟨Equiv.refl _, π, hπ, ?_, fun hk' => absurd hk' hk⟩
    intro hn' c c' hcc hs
    exact hw1 c c' hcc hs
  set c0 : Fin k := ⟨0, hk⟩
  -- stage 2: keep agent 0 first, sort the other agents by decreasing weight of type π c0
  let ind : Fin n → ℕ := fun i => if i.val = 0 then 0 else 1
  have hind : Monotone ind := by
    intro i i' hii
    have hv : i.val ≤ i'.val := hii
    simp only [ind]
    split_ifs with h1 h2 <;> omega
  let key2 : Fin n → ℕ ×ₗ ℝᵒᵈ := fun i => toLex (ind i, OrderDual.toDual (w i (π c0)))
  let σ := Tuple.sort key2
  have hm2 : Monotone (key2 ∘ σ) := Tuple.monotone_sort key2
  have hi_mono : Monotone (ind ∘ σ) := by
    intro i i' hii
    have := hm2 hii
    simp only [Function.comp, key2, Prod.Lex.toLex_le_toLex'] at this
    exact this.1
  have hiσ : ind ∘ σ = ind ∘ (Equiv.refl (Fin n)) :=
    Tuple.unique_monotone hi_mono (by simpa using hind)
  have hσ0 : σ a0 = a0 := by
    have h := congrFun hiσ a0
    simp only [Function.comp, Equiv.refl_apply, ind, a0] at h
    split_ifs at h with h1
    exact Fin.ext h1
  refine ⟨σ, π, hπ, ?_, ?_⟩
  · intro hn' c c' hcc hs
    have e : (⟨0, hn'⟩ : Fin n) = a0 := rfl
    simp only [e, hσ0]
    exact hw1 c c' hcc hs
  · intro hk' i i' hi hii
    have e : (⟨0, hk'⟩ : Fin k) = c0 := rfl
    simp only [e]
    have h := hm2 hii
    simp only [Function.comp, key2, Prod.Lex.toLex_le_toLex'] at h
    have hI : ind (σ i) = ind (σ i') := by
      have a := congrFun hiσ i
      have b := congrFun hiσ i'
      simp only [Function.comp, Equiv.refl_apply] at a b
      rw [a, b]; simp only [ind]
      have : i'.val ≠ 0 := by have := Fin.le_def.mp hii; omega
      simp [Nat.pos_iff_ne_zero.mp hi, this]
    have := h.2 hI
    simpa using this

/-- **Reduction to the first region.** If all positive normalised weights in `Sym1` are `Good`, then every strictly
positive typed instance with these type sizes has a complete EFX allocation. -/
theorem family_of_sym1 {n k : ℕ} (sizes : Fin k → ℕ) (hsz : ∀ c, 0 < sizes c)
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w → Sym1 w → Good sizes w)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 < w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX (fun i g => w i g.1) owner :=
  family_of_normalized sizes hsz
    (fun w hw hN => good_of_region sizes Sym1 (fun w _ _ => sym1_wlog sizes w) H w hw hN) w hw

/-- **Reduction to the second region** (type sizes listed in nondecreasing order). -/
theorem family_of_sym2 {n k : ℕ} (sizes : Fin k → ℕ) (hsz : ∀ c, 0 < sizes c) (hmono : Monotone sizes)
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w → Sym2 sizes w →
      Good sizes w)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 < w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX (fun i g => w i g.1) owner :=
  family_of_normalized sizes hsz
    (fun w hw hN => good_of_region sizes (Sym2 sizes) (fun w _ _ => sym2_wlog sizes hmono w) H w hw hN)
    w hw

/-- The reduction to the second region composed with the perturbation limit: under the same hypothesis, every
*nonnegative* typed instance with these type sizes has a complete EFX0 allocation (hence EFX). -/
theorem family_efx0_of_sym2 {n k : ℕ} (sizes : Fin k → ℕ) (hsz : ∀ c, 0 < sizes c)
    (hmono : Monotone sizes)
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w → Sym2 sizes w →
      Good sizes w)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 ≤ w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX0 (fun i g => w i g.1) owner :=
  efx0_of_efx_pos_typed Sigma.fst (fun w hw => family_of_sym2 sizes hsz hmono H w hw) w hw

theorem family_efx0_of_sym1 {n k : ℕ} (sizes : Fin k → ℕ) (hsz : ∀ c, 0 < sizes c)
    (H : ∀ w : Fin n → Fin k → ℝ, (∀ i c, 0 < w i c) → Normalized sizes w → Sym1 w → Good sizes w)
    (w : Fin n → Fin k → ℝ) (hw : ∀ i c, 0 ≤ w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX0 (fun i g => w i g.1) owner :=
  efx0_of_efx_pos_typed Sigma.fst (fun w hw => family_of_sym1 sizes hsz H w hw) w hw

end Symmetry

end EFX
