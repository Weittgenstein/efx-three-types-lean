import Formal.Rounds

/-!
# The insertion process and the covering lemma (paper: Section "Inserting the leftover goods")

A base `B : Fin n → K → ℕ` (agent `j` owns `B j`) that is EFX0, and goods of one type `g` to be added.
A state is a permutation `σ` (agent `j` now holds the content that `σ j` owned in the base) together with
the numbers `q X` of goods `g` already added to the content `X`.

* `Sees w g j x` : every good in `x` is worth at least `w j g` to `j`.
* `St` : the state is EFX0, and an agent that left its base content sees its new content and values it
  strictly more than its base content.
* `insertion` : for every number `Λ` there is a state with `Λ` goods added, or a state with fewer goods
  that is `Stuck`: the envy relation among seen contents has no cycle (`acyc`), and every content that
  nobody envies is blocked by an agent that does not see it (`block`).
* `cover_point`, `cover_sum` : the covering lemma.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Insert

open EFX.Cheapest

variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- The content `x` with `q` goods of type `g` added. -/
def add (x : K → ℕ) (g : K) (q : ℕ) : K → ℕ := fun t => x t + if t = g then q else 0

theorem V_addq (w : Fin n → K → ℝ) (i : Fin n) (x : K → ℕ) (g : K) (q : ℕ) :
    V w i (add x g q) = V w i x + w i g * q := by
  unfold V add
  push_cast
  simp [mul_add, Finset.sum_add_distrib]

theorem add_zero' (x : K → ℕ) (g : K) : add x g 0 = x := by
  funext t; simp [add]

/-- `j` sees `x`: every good in `x` is worth at least as much to `j` as a good of type `g`. -/
def Sees (w : Fin n → K → ℝ) (g : K) (j : Fin n) (x : K → ℕ) : Prop := ∀ t, 0 < x t → w j g ≤ w j t

section
variable (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (g : K) (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ)

/-- The content `X` in the state `(σ, q)`. -/
def cur (X : Fin n) : K → ℕ := add (B X) g (q X)

/-- The present value of agent `j`. -/
def ut (j : Fin n) : ℝ := V w j (cur B g q (σ j))

/-- `j` envies the content `X` that it sees. -/
def Env (j X : Fin n) : Prop := Sees w g j (B X) ∧ ut w B g σ q j < V w j (cur B g q X)

/-- `j` uses `X`: it holds `X` or envies it. -/
def Uses (j X : Fin n) : Prop := σ j = X ∨ Env w B g σ q j X

/-- Admissible states of the insertion process. -/
structure St : Prop where
  efx : ∀ i X, σ i ≠ X → ∀ t, 0 < cur B g q X t → V w i (cur B g q X) - w i t ≤ ut w B g σ q i
  use : ∀ j, σ j = j ∨ (Sees w g j (B (σ j)) ∧ V w j (B j) < ut w B g σ q j)

/-- No step is possible. -/
structure Stuck : Prop where
  acyc : ∀ S : Finset (Fin n), S.Nonempty → ∃ X ∈ S, ∀ j, σ j ∈ S → ¬ Env w B g σ q j X
  block : ∀ X, (∀ j, ¬ Env w B g σ q j X) → ∃ l t, σ l ≠ X ∧ 0 < B X t ∧ w l t < w l g ∧
    (∀ t', 0 < B X t' → w l t ≤ w l t') ∧ ut w B g σ q l < V w l (cur B g q X) + w l g - w l t

end

variable {w : Fin n → K → ℝ} {B : Fin n → K → ℕ} {g : K} {σ : Equiv.Perm (Fin n)} {q : Fin n → ℕ}

theorem V_cur (w : Fin n → K → ℝ) (B : Fin n → K → ℕ) (g : K) (q : Fin n → ℕ) (i X : Fin n) :
    V w i (cur B g q X) = V w i (B X) + w i g * q X := V_addq w i (B X) g (q X)

/-- Nobody is ever worse off than in the base. -/
theorem St.ge (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) (j : Fin n) : V w j (B j) ≤ ut w B g σ q j := by
  rcases h.use j with h1 | h1
  · unfold ut
    rw [h1, V_cur]
    have := mul_nonneg (hw j g) (Nat.cast_nonneg (α := ℝ) (q j))
    linarith
  · exact h1.2.le

/-- A used content other than the own base content is worth strictly more than the base content. -/
theorem St.uses_lt (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) {j X : Fin n} (hu : Uses w B g σ q j X)
    (hX : X ≠ j) : V w j (B j) < V w j (cur B g q X) := by
  rcases hu with hu | hu
  · rcases h.use j with h1 | h1
    · exact absurd (hu.symm.trans h1) hX
    · have := h1.2
      unfold ut at this
      rwa [hu] at this
  · exact lt_of_le_of_lt (h.ge hw j) hu.2

/-- A used content other than the own base content is seen. -/
theorem St.uses_sees (h : St w B g σ q) {j X : Fin n} (hu : Uses w B g σ q j X) (hX : X ≠ j) :
    Sees w g j (B X) := by
  rcases hu with hu | hu
  · rcases h.use j with h1 | h1
    · exact absurd (hu.symm.trans h1) hX
    · have := h1.1
      rwa [hu] at this
  · exact hu.1

/-- **Rotation.** If every content of a nonempty set `S` is envied by the holder of a content of `S`, the
state can be improved without adding a good. -/
theorem rotate (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hcyc : ∀ X ∈ S, ∃ j, σ j ∈ S ∧ Env w B g σ q j X) :
    ∃ σ' : Equiv.Perm (Fin n), St w B g σ' q ∧ ∑ j, ut w B g σ q j < ∑ j, ut w B g σ' q j := by
  classical
  choose! e he using hcyc
  obtain ⟨X0, hX0⟩ := hS
  -- `f X` is the content held by an envier of `X`
  let f : S → S := fun X => ⟨σ (e X), (he X X.2).1⟩
  let C := Function.periodicPts f
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ C := by
    obtain ⟨a, b, hab, hE⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] ⟨X0, hX0⟩)
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨f^[a] ⟨X0, hX0⟩, Function.mk_mem_periodicPts (n := b - a) (by omega) ?_⟩
      show f^[b - a] (f^[a] _) = f^[a] _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact hE.symm
    · refine ⟨f^[b] ⟨X0, hX0⟩, Function.mk_mem_periodicPts (n := a - b) (by omega) ?_⟩
      show f^[a - b] (f^[b] _) = f^[b] _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact hE
  let ε : Equiv.Perm C := (Function.bijOn_periodicPts f).equiv f
  let τ : Equiv.Perm S := Equiv.Perm.ofSubtype ε
  let T : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype τ
  have hτC : ∀ x (hx : x ∈ C), τ x = f x := by
    intro x hx
    rw [show τ x = ((ε ⟨x, hx⟩ : C) : S) from Equiv.Perm.ofSubtype_apply_of_mem ε hx]; rfl
  have hτn : ∀ x, x ∉ C → τ x = x := fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem ε hx
  have hTS : ∀ x (hx : x ∈ S), T x = τ ⟨x, hx⟩ := fun x hx => Equiv.Perm.ofSubtype_apply_of_mem τ hx
  have hTn : ∀ x, x ∉ S → T x = x := fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx
  -- the new assignment: the holder of `T X` gets `X`
  let σ' : Equiv.Perm (Fin n) := σ.trans T.symm
  have hσ' : ∀ j, T (σ' j) = σ j := fun j => T.apply_symm_apply _
  -- each agent keeps its content or gets one that it envies
  have key : ∀ j, σ' j = σ j ∨ Env w B g σ q j (σ' j) := by
    intro j
    by_cases h1 : σ' j ∈ S
    · by_cases h2 : (⟨σ' j, h1⟩ : S) ∈ C
      · right
        have h3 : T (σ' j) = σ (e (σ' j)) := by rw [hTS _ h1, hτC _ h2]
        have h4 : e (σ' j) = j := σ.injective (by rw [← h3, hσ'])
        have h5 := (he _ h1).2
        rwa [h4] at h5
      · left
        have h3 : T (σ' j) = σ' j := by rw [hTS _ h1, hτn _ h2]
        rw [← hσ', h3]
    · left
      have h3 : T (σ' j) = σ' j := hTn _ h1
      rw [← hσ', h3]
  have hge : ∀ j, ut w B g σ q j ≤ ut w B g σ' q j := by
    intro j
    rcases key j with h1 | h1
    · unfold ut; rw [h1]
    · exact h1.2.le
  refine ⟨σ', ⟨?_, ?_⟩, ?_⟩
  · intro i X hX t ht
    by_cases h1 : σ i = X
    · subst h1
      have : V w i (cur B g q (σ i)) = ut w B g σ q i := rfl
      linarith [hge i, hw i t]
    · linarith [h.efx i X h1 t ht, hge i]
  · intro j
    rcases key j with h1 | h1
    · rcases h.use j with h2 | h2
      · left; rw [h1, h2]
      · right
        refine ⟨by rw [h1]; exact h2.1, lt_of_lt_of_le h2.2 (hge j)⟩
    · right
      exact ⟨h1.1, lt_of_le_of_lt (h.ge hw j) h1.2⟩
  · refine Finset.sum_lt_sum (fun j _ => hge j) ⟨σ.symm (T y0), Finset.mem_univ _, ?_⟩
    have h1 : σ' (σ.symm (T y0)) = y0 := by
      show T.symm (σ (σ.symm (T y0))) = y0
      simp
    rcases key (σ.symm (T y0)) with h2 | h2
    · -- a periodic content is not a fixed point of `T`: its envier holds another content
      exfalso
      rw [h1, Equiv.apply_symm_apply] at h2
      have h3 : T y0 = σ (e y0) := by rw [hTS _ y0.2, hτC _ hy0]
      have h4 := (he y0 y0.2).2.2
      unfold ut at h4
      rw [← h3, ← h2] at h4
      exact lt_irrefl _ h4
    · exact h2.2

theorem V_mono_q (hw : ∀ i t, 0 ≤ w i t) (i X : Fin n) (Y : Fin n) :
    V w i (cur B g q X) ≤ V w i (cur B g (Function.update q Y (q Y + 1)) X) := by
  rw [V_cur, V_cur]
  have h1 : (q X : ℝ) ≤ (Function.update q Y (q Y + 1) X : ℕ) := by
    by_cases h : X = Y
    · subst h; simp
    · simp [Function.update_of_ne h]
  have := mul_le_mul_of_nonneg_left h1 (hw i g)
  linarith

/-- **Adding one good.** If nobody envies `X` and nobody blocks it, a good can be added to `X`. -/
theorem add_one (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) (X : Fin n) (hsrc : ∀ j, ¬ Env w B g σ q j X)
    (hno : ∀ l t, σ l ≠ X → 0 < B X t → w l t < w l g → (∀ t', 0 < B X t' → w l t ≤ w l t') →
      V w l (cur B g q X) + w l g - w l t ≤ ut w B g σ q l) :
    St w B g σ (Function.update q X (q X + 1)) := by
  classical
  have hge : ∀ j, ut w B g σ q j ≤ ut w B g σ (Function.update q X (q X + 1)) j :=
    fun j => V_mono_q hw j (σ j) X
  refine ⟨?_, ?_⟩
  · intro i Y hY t ht
    by_cases hYX : Y = X
    · subst hYX
      have hV : V w i (cur B g (Function.update q Y (q Y + 1)) Y) = V w i (cur B g q Y) + w i g := by
        rw [V_cur, V_cur]; simp; ring
      rw [hV]
      refine le_trans ?_ (hge i)
      -- a good of `B Y` that is worth less than `g`, or none
      by_cases hs : Sees w g i (B Y)
      · have h1 : w i g ≤ w i t := by
          by_cases htB : 0 < B Y t
          · exact hs t htB
          · have : t = g := by
              by_contra htg
              unfold cur add at ht
              simp [htg] at ht
              omega
            rw [this]
        have h2 : V w i (cur B g q Y) ≤ ut w B g σ q i := by
          by_contra h3
          exact hsrc i ⟨hs, not_le.mp h3⟩
        linarith
      · unfold Sees at hs
        push Not at hs
        obtain ⟨t1, ht1, ht1g⟩ := hs
        obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image (univ.filter fun t => 0 < B Y t) (fun t => w i t)
          ⟨t1, by simp [ht1]⟩
        have ht0' : 0 < B Y t0 := by simpa using ht0
        have hmin' : ∀ t', 0 < B Y t' → w i t0 ≤ w i t' := fun t' h' => hmin t' (by simp [h'])
        have ht0g : w i t0 < w i g := lt_of_le_of_lt (hmin' t1 ht1) ht1g
        have h4 := hno i t0 hY ht0' ht0g hmin'
        have h5 : w i t0 ≤ w i t := by
          by_cases htB : 0 < B Y t
          · exact hmin' t htB
          · have : t = g := by
              by_contra htg
              unfold cur add at ht
              simp [htg] at ht
              omega
            rw [this]; exact ht0g.le
        linarith
    · have h1 : cur B g (Function.update q X (q X + 1)) Y = cur B g q Y := by
        unfold cur; rw [Function.update_of_ne hYX]
      rw [h1] at ht ⊢
      exact le_trans (h.efx i Y hY t ht) (hge i)
  · intro j
    rcases h.use j with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.1, lt_of_lt_of_le h1.2 (hge j)⟩

theorem st_base (hB : TypedEFX' w B) : St w B g 1 (fun _ => 0) := by
  have hc : ∀ X, cur B g (fun _ => 0) X = B X := fun X => add_zero' _ _
  refine ⟨?_, fun j => Or.inl rfl⟩
  intro i X hX t ht
  unfold ut
  rw [hc] at ht
  rw [hc, hc]
  exact hB i X hX t ht

/-- **The insertion process.** Either all `Λ` goods are added, or the state is stuck before. -/
theorem insertion (hw : ∀ i t, 0 ≤ w i t) (hB : TypedEFX' w B) (g : K) (Λ : ℕ) :
    ∃ (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ), St w B g σ q ∧
      (∑ X, q X = Λ ∨ (∑ X, q X < Λ ∧ Stuck w B g σ q)) := by
  classical
  -- all admissible states with at most `Λ` goods added; `q` is bounded by `Λ`
  let P : Equiv.Perm (Fin n) × (Fin n → Fin (Λ + 1)) → Prop :=
    fun p => St w B g p.1 (fun X => (p.2 X : ℕ)) ∧ ∑ X, (p.2 X : ℕ) ≤ Λ
  let S : Finset (Equiv.Perm (Fin n) × (Fin n → Fin (Λ + 1))) := univ.filter P
  have hne : S.Nonempty := ⟨(1, fun _ => 0), by
    simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa using st_base (g := g) hB, by simp⟩⟩
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S
    (fun p => toLex (∑ X, (p.2 X : ℕ), ∑ j, ut w B g p.1 (fun X => (p.2 X : ℕ)) j)) hne
  have hp : P p := by simpa [S] using hpS
  set σ := p.1 with hσ
  set q : Fin n → ℕ := fun X => (p.2 X : ℕ) with hq
  refine ⟨σ, q, hp.1, ?_⟩
  rcases hp.2.eq_or_lt with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ⟨?_, ?_⟩⟩
    · intro T hT
      by_contra hno
      push Not at hno
      obtain ⟨σ', h1, h2⟩ := rotate hw hp.1 T hT (fun X hX => by
        obtain ⟨j, hj1, hj2⟩ := hno X hX
        exact ⟨j, hj1, hj2⟩)
      have h3 : (σ', p.2) ∈ S := by
        simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, hp.2⟩
      have h4 := hmax _ h3
      rw [Prod.Lex.toLex_le_toLex] at h4
      rcases h4 with h4 | ⟨_, h4⟩
      · exact lt_irrefl _ h4
      · exact absurd h2 (not_lt.mpr h4)
    · intro X hX
      by_contra hno
      push Not at hno
      have h1 := add_one hw hp.1 X hX hno
      have hqX : q X < Λ := lt_of_le_of_lt (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ X)) h
      let r : Fin n → Fin (Λ + 1) := Function.update p.2 X ⟨q X + 1, by omega⟩
      have hr : (fun Y => (r Y : ℕ)) = Function.update q X (q X + 1) := by
        funext Y
        by_cases hY : Y = X
        · subst hY; simp [r]
        · simp [r, Function.update_of_ne hY, hq]
      have hsum : ∑ Y, (r Y : ℕ) = ∑ Y, q Y + 1 := by
        rw [show (∑ Y, (r Y : ℕ)) = ∑ Y, Function.update q X (q X + 1) Y from
          Finset.sum_congr rfl fun Y _ => congrFun hr Y]
        rw [Finset.sum_update_of_mem (Finset.mem_univ X),
          ← Finset.add_sum_erase univ q (Finset.mem_univ X), Finset.sdiff_singleton_eq_erase]
        ring
      have h3 : (σ, r) ∈ S := by
        simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [hr]; exact h1, by rw [hsum]; exact h⟩
      have h4 := hmax _ h3
      rw [Prod.Lex.toLex_le_toLex] at h4
      rcases h4 with h4 | ⟨h4, _⟩
      · simp only [hsum] at h4
        exact absurd (lt_trans (Nat.lt_succ_self _) h4) (lt_irrefl _)
      · simp only [hsum] at h4
        exact absurd h4 (Nat.succ_ne_self _)

/-! ## The covering lemma -/

/-- **Covering, pointwise.** `e` measures the level of each base content. Whenever the owner `r` of a base
content of level at least `θ` uses a content of lower level, its base value must be smaller by at least the
difference (`hcov`).
If the process is stuck, no source has a level below `θ`, and some content `X0` has, then an owner of a
content of level at least `θ` uses a content whose level is below `θ` but which was filled beyond `θ`. -/
theorem cover_point (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) (hst : Stuck w B g σ q)
    (hg : ∀ r, w r g = 1) (e : Fin n → ℝ)
    (θ : ℝ) (hcov : ∀ r X, θ ≤ e r → Uses w B g σ q r X → e X < e r → V w r (B X) ≤ V w r (B r) - (e r - e X))
    (X0 : Fin n) (h0 : e X0 < θ) (hsrc : ∀ Y, (∀ j, ¬ Env w B g σ q j Y) → θ ≤ e Y) :
    ∃ r X, θ ≤ e r ∧ Uses w B g σ q r X ∧ e X < θ ∧ θ < e X + q X := by
  classical
  by_contra hno
  push Not at hno
  -- owners of contents of level `≥ θ` use only such contents
  have h1 : ∀ r X, θ ≤ e r → Uses w B g σ q r X → θ ≤ e X := by
    intro r X hr hu
    by_contra hX
    push Not at hX
    have h2 := hno r X hr hu hX
    have h3 : X ≠ r := by rintro rfl; linarith
    have h4 := h.uses_lt hw hu h3
    have h5 := hcov r X hr hu (by linarith)
    rw [V_cur, hg r] at h4
    linarith
  let U : Finset (Fin n) := univ.filter fun X => θ ≤ e X
  have hU : ∀ r, r ∈ U → σ r ∈ U := by
    intro r hr
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact h1 r _ hr (Or.inl rfl)
  have hU' : ∀ r, σ r ∈ U → r ∈ U := by
    have h2 : U.image σ = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact hU r hr
      · rw [Finset.card_image_of_injective _ σ.injective]
    intro r hr
    rw [← h2] at hr
    obtain ⟨r', hr', he⟩ := Finset.mem_image.mp hr
    rwa [← σ.injective he]
  obtain ⟨X, hX, hX2⟩ := hst.acyc (univ.filter fun X => ¬ θ ≤ e X) ⟨X0, by simp [h0]⟩
  have hX' : ¬ θ ≤ e X := by simpa using hX
  apply hX'
  apply hsrc
  intro j hj
  by_cases h2 : σ j ∈ U
  · have h3 : θ ≤ e j := by simpa [U] using hU' j h2
    exact hX' (h1 j X h3 (Or.inr hj))
  · refine hX2 j ?_ hj
    simpa [U] using h2

/-- A finite cover of a half-open interval by half-open intervals has at least its length. -/
theorem length_le_of_cover {ι : Type*} (s : Finset ι) (a b : ℝ) (l r : ι → ℝ) (hlr : ∀ i ∈ s, l i ≤ r i)
    (h : ∀ θ, a < θ → θ ≤ b → ∃ i ∈ s, l i < θ ∧ θ ≤ r i) : b - a ≤ ∑ i ∈ s, (r i - l i) := by
  have hsub : Set.Ioc a b ⊆ ⋃ i ∈ s, Set.Ioc (l i) (r i) := by
    intro θ hθ
    obtain ⟨i, hi, h1, h2⟩ := h θ hθ.1 hθ.2
    exact Set.mem_biUnion hi ⟨h1, h2⟩
  have h1 : MeasureTheory.volume (Set.Ioc a b) ≤ ∑ i ∈ s, MeasureTheory.volume (Set.Ioc (l i) (r i)) :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  simp only [Real.volume_Ioc] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hlr i hi))] at h1
  have h2 : 0 ≤ ∑ i ∈ s, (r i - l i) := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hlr i hi)
  exact (ENNReal.ofReal_le_ofReal_iff h2).mp h1

/-- **Covering lemma, length form.** `Y` is a source of least level. -/
theorem cover_sum (hw : ∀ i t, 0 ≤ w i t) (h : St w B g σ q) (hst : Stuck w B g σ q)
    (hg : ∀ r, w r g = 1) (e : Fin n → ℝ)
    (X0 : Fin n)
    (hcov : ∀ r X, e X0 < e r → Uses w B g σ q r X → e X < e r → V w r (B X) ≤ V w r (B r) - (e r - e X))
    (Y : Fin n) (hmin : ∀ Y', (∀ j, ¬ Env w B g σ q j Y') → e Y ≤ e Y') :
    e Y - e X0 ≤ ∑ X ∈ univ.erase Y, (q X : ℝ) := by
  classical
  have h1 := length_le_of_cover (univ.erase Y) (e X0) (e Y) e (fun X => e X + q X)
    (fun X _ => by simp) (fun θ h1 h2 => by
      obtain ⟨r, X, _, _, h3, h4⟩ := cover_point hw h hst hg e θ (fun r X hr => hcov r X (h1.trans_le hr)) X0 h1
        (fun Y' hY' => h2.trans (hmin Y' hY'))
      refine ⟨X, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, h3, h4.le⟩
      rintro rfl
      linarith)
  simpa using h1

/-- In a stuck state there is a source, and one of least level. -/
theorem exists_min_source (hn : 0 < n) (hst : Stuck w B g σ q) (e : Fin n → ℝ) :
    ∃ Y, (∀ j, ¬ Env w B g σ q j Y) ∧ ∀ Y', (∀ j, ¬ Env w B g σ q j Y') → e Y ≤ e Y' := by
  classical
  obtain ⟨X, _, hX⟩ := hst.acyc univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨Y, hY, hY2⟩ := Finset.exists_min_image (univ.filter fun X => ∀ j, ¬ Env w B g σ q j X) e
    ⟨X, by simpa using fun j => hX j (Finset.mem_univ _)⟩
  refine ⟨Y, by simpa using hY, fun Y' hY' => hY2 Y' (by simpa using hY')⟩

end EFX.Insert
