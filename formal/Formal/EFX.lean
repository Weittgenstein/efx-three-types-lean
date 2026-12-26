import Mathlib

/-!
# EFX for additive valuations: definitions and basic lemmas

* `IsEFX`, `IsEFX0` — complete allocations are functions `owner : G → N`
  (every good has exactly one owner: nothing is discarded, no charity).
* `val_typed`, `typed_efx_iff` — for typed valuations `v i g = w i (τ g)`, EFX depends only on the
  count matrix `count τ owner j c = #{g | owner g = j ∧ τ g = c}`. The proof works with
  count matrices.
* `efx0_of_efx_pos` — if every strictly positive instance has a complete EFX allocation, then every
  nonnegative instance has a complete EFX0 allocation. `efx0_of_efx_pos_typed` is the same statement
  inside a typed family. So it suffices to consider strictly positive valuations.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX

variable {N G : Type*} [Fintype N] [DecidableEq N] [Fintype G] [DecidableEq G]

/-- The goods owned by `j`. -/
def bundle (owner : G → N) (j : N) : Finset G := univ.filter (fun g => owner g = j)

/-- Agent `i`'s (additive) value for the bundle of agent `j`. -/
def val (v : N → G → ℝ) (owner : G → N) (i j : N) : ℝ := ∑ g ∈ bundle owner j, v i g

/-- EFX: envy toward `j` disappears after removing any good of `A_j` that `i` values positively. -/
def IsEFX (v : N → G → ℝ) (owner : G → N) : Prop :=
  ∀ i j, i ≠ j → ∀ g, owner g = j → 0 < v i g → val v owner i j - v i g ≤ val v owner i i

/-- EFX0: the same after removing any good of `A_j` at all. -/
def IsEFX0 (v : N → G → ℝ) (owner : G → N) : Prop :=
  ∀ i j, i ≠ j → ∀ g, owner g = j → val v owner i j - v i g ≤ val v owner i i

theorem IsEFX0.isEFX {v : N → G → ℝ} {owner : G → N} (h : IsEFX0 v owner) : IsEFX v owner :=
  fun i j hij g hg _ => h i j hij g hg

theorem isEFX_iff_isEFX0_of_pos {v : N → G → ℝ} (hv : ∀ i g, 0 < v i g) (owner : G → N) :
    IsEFX v owner ↔ IsEFX0 v owner :=
  ⟨fun h i j hij g hg => h i j hij g hg (hv i g), IsEFX0.isEFX⟩

/-! ## Typed instances -/

section Typed

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Number of type-`c` goods in the bundle of `j`. -/
def count (τ : G → K) (owner : G → N) (j : N) (c : K) : ℕ :=
  (univ.filter (fun g => owner g = j ∧ τ g = c)).card

theorem val_typed (w : N → K → ℝ) (τ : G → K) (owner : G → N) (i j : N) :
    val (fun i g => w i (τ g)) owner i j = ∑ c, w i c * (count τ owner j c : ℝ) := by
  unfold val bundle count
  rw [← Finset.sum_fiberwise (univ.filter (fun g => owner g = j)) τ (fun g => w i (τ g))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.filter_filter]
  rw [Finset.sum_congr rfl (g := fun _ => w i c) (fun g hg => by
    simp only [Finset.mem_filter] at hg
    rw [hg.2.2])]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- EFX written purely in terms of the count matrix `cnt`. -/
def TypedEFX (w : N → K → ℝ) (cnt : N → K → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ c, 0 < cnt j c → 0 < w i c →
    (∑ c', w i c' * (cnt j c' : ℝ)) - w i c ≤ ∑ c', w i c' * (cnt i c' : ℝ)

theorem typed_efx_iff (w : N → K → ℝ) (τ : G → K) (owner : G → N) :
    IsEFX (fun i g => w i (τ g)) owner ↔ TypedEFX w (count τ owner) := by
  constructor
  · intro h i j hij c hc hw
    unfold count at hc
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have := h i j hij g hg.1 (by simpa [hg.2] using hw)
    simpa [val_typed, hg.2] using this
  · intro h i j hij g hg hw
    have hc : 0 < count τ owner j (τ g) := by
      unfold count
      exact Finset.card_pos.mpr ⟨g, by simp [hg]⟩
    have := h i j hij (τ g) hc hw
    simpa [val_typed] using this

/-- Allocations with the same count matrix are EFX together. -/
theorem typed_efx_congr (w : N → K → ℝ) (τ : G → K) {o₁ o₂ : G → N}
    (hcnt : count τ o₁ = count τ o₂) :
    IsEFX (fun i g => w i (τ g)) o₁ ↔ IsEFX (fun i g => w i (τ g)) o₂ := by
  rw [typed_efx_iff, typed_efx_iff, hcnt]

end Typed

/-! ## Positive valuations suffice -/

theorem val_add_const (v : N → G → ℝ) (ε : ℝ) (owner : G → N) (i j : N) :
    val (fun i g => v i g + ε) owner i j = val v owner i j + ε * (bundle owner j).card := by
  unfold val
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Core limit step: if for every `k` the allocation `o k` is EFX for `v + 1/(k+1)` (entrywise),
then some allocation is EFX0 for `v` (pigeonhole on the finitely many allocations, `ε → 0`). -/
theorem efx0_of_seq (v : N → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) (o : ℕ → G → N)
    (ho : ∀ k : ℕ, IsEFX (fun i g => v i g + 1 / ((k : ℝ) + 1)) (o k)) :
    ∃ owner, IsEFX0 v owner := by
  classical
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  obtain ⟨o₀, hinf'⟩ := Finite.exists_infinite_fiber o
  have hinf : (o ⁻¹' {o₀}).Infinite := Set.infinite_coe_iff.mp hinf'
  refine ⟨o₀, fun i j hij g hg => ?_⟩
  set C : ℝ := (Fintype.card G : ℝ) + 1 with hC
  have hCpos : 0 < C := by positivity
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (C / δ)
  obtain ⟨k, hk_mem, hkK⟩ := hinf.exists_gt K
  have hk : o k = o₀ := hk_mem
  set e : ℝ := 1 / ((k : ℝ) + 1) with he
  have hefx := ho k i j hij g (by rw [hk]; exact hg) (by linarith [hv i g, hε k])
  rw [hk, val_add_const, val_add_const] at hefx
  have hci : ((bundle o₀ i).card : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Finset.card_le_univ _
  have hcj : (0 : ℝ) ≤ (bundle o₀ j).card := by positivity
  have hek : e * C ≤ δ := by
    have hk1 : (C / δ) < (k : ℝ) + 1 := by
      have : (K : ℝ) < k := by exact_mod_cast hkK
      linarith
    have hpos' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [he, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos']
    rw [div_lt_iff₀ hδ] at hk1
    linarith
  have h1 : e * (bundle o₀ i).card ≤ e * Fintype.card G := mul_le_mul_of_nonneg_left hci (hε k).le
  have h2 : 0 ≤ e * (bundle o₀ j).card := mul_nonneg (hε k).le hcj
  have h3 : e * C = e * Fintype.card G + e := by rw [hC]; ring
  linarith

/-- If every strictly positive instance admits a complete EFX allocation, then every nonnegative
instance admits a complete EFX0 allocation. -/
theorem efx0_of_efx_pos
    (h : ∀ v : N → G → ℝ, (∀ i g, 0 < v i g) → ∃ owner, IsEFX v owner)
    (v : N → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) : ∃ owner, IsEFX0 v owner := by
  have hpos : ∀ k : ℕ, ∀ i g, 0 < v i g + 1 / ((k : ℝ) + 1) := fun k i g => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hv i g]
  choose o ho using fun k : ℕ => h (fun i g => v i g + 1 / ((k : ℝ) + 1)) (hpos k)
  exact efx0_of_seq v hv o ho

/-- The same inside a typed family: perturbing every weight by `ε` keeps the family typed. -/
theorem efx0_of_efx_pos_typed {K : Type*} [Fintype K] [DecidableEq K] (τ : G → K)
    (h : ∀ w : N → K → ℝ, (∀ i c, 0 < w i c) → ∃ owner, IsEFX (fun i g => w i (τ g)) owner)
    (w : N → K → ℝ) (hw : ∀ i c, 0 ≤ w i c) :
    ∃ owner, IsEFX0 (fun i g => w i (τ g)) owner := by
  have hpos : ∀ k : ℕ, ∀ i c, 0 < w i c + 1 / ((k : ℝ) + 1) := fun k i c => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hw i c]
  choose o ho using fun k : ℕ => h (fun i c => w i c + 1 / ((k : ℝ) + 1)) (hpos k)
  exact efx0_of_seq (fun i g => w i (τ g)) (fun i g => hw i (τ g)) o ho

end EFX
