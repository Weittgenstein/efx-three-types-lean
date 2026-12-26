import Formal.Clock

/-!
# The second regime (paper: Section "The second regime")

Common price `F ≥ 1` for the first round: some agents ("winners") hold one good of type a (`Fst.a`) or one good of
type c (`Fst.c`) worth at least `F` to them; everybody else values a and c at most at `F`. Afterwards the clocks run
with prices `1` for b and `E ≥ F` for c; winners start at `F`, the others at `0`.

* `acc2` : acceptance of a content with a first item.
* `good_of_compat2` : a state with the right totals is a solution.
* `event2` : the event in which a winner changes its side.
* `stage2` : if P holds at `E = F`, there is a solution.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

/-- The first item of an agent in the second regime. -/
inductive Fst | no | a | c
deriving DecidableEq

variable {n : ℕ}

/-- Number of goods of type a, c in the first item. -/
def Fst.na : Fst → ℕ | .a => 1 | _ => 0
def Fst.nc : Fst → ℕ | .c => 1 | _ => 0

/-- Content: first item, `y` goods of type b, `x` further goods of type c. -/
def cont2 (f : Fst) (y x : ℕ) : Fin 3 → ℕ := ![f.na, y, f.nc + x]

/-- The setting of the second regime. -/
structure Setting (α ρ : Fin n → ℝ) (F : ℝ) (fs : Fin n → Fst) : Prop where
  one : 1 ≤ F
  no : ∀ l, fs l = .no → α l ≤ F ∧ ρ l ≤ F
  a : ∀ l, fs l = .a → F ≤ α l ∧ ρ l ≤ α l
  c : ∀ l, fs l = .c → F ≤ ρ l ∧ α l ≤ ρ l

/-- Starting time of the clock. -/
def st2 (F : ℝ) (fs : Fin n → Fst) (l : Fin n) : ℝ := if fs l = .no then 0 else F

/-- Value of the first item. -/
def v1 (α ρ : Fin n → ℝ) (l : Fin n) : Fst → ℝ | .no => 0 | .a => α l | .c => ρ l

/-- Surplus of an agent. -/
noncomputable def surp2 (α ρ : Fin n → ℝ) (F E : ℝ) (fs : Fin n → Fst) (l : Fin n) : ℝ :=
  if fs l = .no then 0 else v1 α ρ l (fs l) - lamb E ρ l * F

variable {α ρ : Fin n → ℝ} {F E : ℝ} {fs : Fin n → Fst}

theorem V_cont2 (l : Fin n) (f : Fst) (y x : ℕ) :
    V (W α ρ) l (cont2 f y x) = v1 α ρ l f + y + ρ l * x := by
  rw [V_W]; unfold cont2 v1
  cases f <;> simp [Fst.na, Fst.nc]
  ring

theorem lamb_one (l : Fin n) : 1 ≤ lamb E ρ l := le_max_left _ _

theorem rho_le_lamb (hE : 0 < E) (l : Fin n) : ρ l ≤ lamb E ρ l * E := by
  have : ρ l / E ≤ lamb E ρ l := le_max_right _ _
  rwa [div_le_iff₀ hE] at this

/-- `lamb * F ≤ max(F, ρ)` for `E ≥ F`. -/
theorem lamb_mul_le (hF : 0 < F) (hE : F ≤ E) (hρ : ∀ i, 0 ≤ ρ i) (l : Fin n) : lamb E ρ l * F ≤ max F (ρ l) := by
  unfold lamb
  rcases le_total 1 (ρ l / E) with h | h
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (hF.trans_le hE)]
    exact mul_le_mul_of_nonneg_left hE (hρ l)
  · rw [max_eq_left h, one_mul]; exact le_max_left _ _

theorem surp2_nonneg (S : Setting α ρ F fs) (hE : F ≤ E) (hρ : ∀ i, 0 ≤ ρ i) (l : Fin n) :
    0 ≤ surp2 α ρ F E fs l := by
  have h := lamb_mul_le (zero_lt_one.trans_le S.one) hE hρ l
  unfold surp2
  cases hf : fs l
  · simp
  · have := S.a l hf
    simp only [reduceCtorEq, ite_false, v1]
    have h2 : max F (ρ l) ≤ α l := max_le this.1 this.2
    linarith
  · have := S.c l hf
    simp only [reduceCtorEq, ite_false, v1]
    have h2 : max F (ρ l) ≤ ρ l := max_le this.1 le_rfl
    linarith

/-- The first items cost at most `F`. -/
theorem first_le (S : Setting α ρ F fs) (l : Fin n) :
    α l ≤ lamb E ρ l * F + surp2 α ρ F E fs l ∧ ρ l ≤ lamb E ρ l * F + surp2 α ρ F E fs l := by
  have hF : 0 ≤ F := zero_le_one.trans S.one
  have h1 : F ≤ lamb E ρ l * F := le_mul_of_one_le_left hF (lamb_one l)
  unfold surp2
  cases hf : fs l
  · have := S.no l hf
    simp only [ite_true]
    constructor <;> linarith [this.1, this.2]
  · have := S.a l hf
    simp only [reduceCtorEq, ite_false, v1]
    constructor <;> linarith [this.1, this.2]
  · have := S.c l hf
    simp only [reduceCtorEq, ite_false, v1]
    constructor <;> linarith [this.1, this.2]

/-- **Acceptance of a content with a first item.** -/
theorem acc2 (S : Setting α ρ F fs) (hE : F ≤ E) (l : Fin n) {f : Fst} (hf : f ≠ .no)
    (y x : ℕ) (U : ℝ)
    (hb : 0 < y → lamb E ρ l * (F + E * x) + surp2 α ρ F E fs l + (y - 1) ≤ U)
    (hc : 0 < x → lamb E ρ l * (F + E * (x - 1)) + surp2 α ρ F E fs l + y ≤ U)
    (h0 : x = 0 → (y : ℝ) ≤ U) : Acc (W α ρ) l (cont2 f y x) U := by
  have hE0 : 0 < E := (zero_lt_one.trans_le S.one).trans_le hE
  obtain ⟨h1, h2⟩ := first_le (E := E) S l
  have h3 := rho_le_lamb (ρ := ρ) hE0 l
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h4 : ρ l * x ≤ lamb E ρ l * E * x := mul_le_mul_of_nonneg_right h3 hx
  have hv : v1 α ρ l f ≤ lamb E ρ l * F + surp2 α ρ F E fs l := by cases f <;> simp_all [v1]
  -- without the first item
  have key : (y : ℝ) + ρ l * x ≤ U := by
    rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · rw [hx0]; simpa using h0 hx0
    · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx0
      have h5 : ρ l * ((x : ℝ) - 1) ≤ lamb E ρ l * E * (x - 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
      have := hc hx0
      nlinarith
  intro t ht
  rw [V_cont2]
  fin_cases t
  · cases f
    · exact absurd rfl hf
    · simp only [Fin.zero_eta, W_0, v1]; linarith
    · simp [cont2, Fst.na] at ht
  · have := hb (by simpa [cont2] using ht)
    simp only [Fin.mk_one, W_1]
    nlinarith
  · simp only [Fin.reduceFinMk, W_2]
    cases f
    · exact absurd rfl hf
    · have hx0 : 0 < x := by simpa [cont2, Fst.nc] using ht
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx0
      have h5 : ρ l * ((x : ℝ) - 1) ≤ lamb E ρ l * E * (x - 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
      have := hc hx0
      nlinarith
    · simp only [v1]; linarith

/-- Acceptance of goods of type b only. -/
theorem acc_b (l : Fin n) (y : ℕ) (U : ℝ) (h : 0 < y → (y : ℝ) - 1 ≤ U) : Acc (W α ρ) l (cont2 .no y 0) U := by
  intro t ht
  rw [V_cont2]
  fin_cases t
  · simp [cont2, Fst.na] at ht
  · have := h (by simpa [cont2] using ht)
    simp only [Fin.mk_one, W_1, v1]; push_cast; linarith
  · simp [cont2, Fst.nc] at ht

/-- The sides fit the price. -/
def Valid2 (ρ : Fin n → ℝ) (E : ℝ) (fs : Fin n → Fst) (side : Fin n → Bool) : Prop :=
  ∀ l, (side l = true → E ≤ ρ l ∧ fs l ≠ .no) ∧ (side l = false → ρ l ≤ E)

/-- Content of agent `l` after `m` goods of its flow type. -/
def ct2 (fs : Fin n → Fst) (side : Fin n → Bool) (l : Fin n) (m : ℕ) : Fin 3 → ℕ :=
  cont2 (fs l) (if side l then 0 else m) (if side l then m else 0)

/-- Own value in the second regime. -/
theorem own2 (S : Setting α ρ F fs) (hE : F ≤ E) {side : Fin n → Bool} (hS : Valid2 ρ E fs side) (l : Fin n) (m : ℕ) :
    V (W α ρ) l (ct2 fs side l m) =
      lamb E ρ l * (st2 F fs l + pr E (side l) * m) + surp2 α ρ F E fs l := by
  have hE0 : 0 < E := (zero_lt_one.trans_le S.one).trans_le hE
  unfold ct2
  rw [V_cont2]
  cases hs : side l
  · have h1 : lamb E ρ l = 1 := by
      unfold lamb; rw [max_eq_left]; rw [div_le_one hE0]; exact (hS l).2 hs
    unfold surp2 st2
    cases hf : fs l <;> simp [v1, h1] <;> ring
  · have h1 : lamb E ρ l * E = ρ l := by
      unfold lamb; rw [max_eq_right]
      · field_simp
      · rw [one_le_div hE0]; exact ((hS l).1 hs).1
    have h2 := ((hS l).1 hs).2
    unfold surp2 st2
    cases hf : fs l
    · exact absurd hf h2
    · simp [v1]; rw [← h1]; ring
    · simp [v1]; rw [← h1]; ring

/-- **States of the second regime**, acceptance of the contents of a state at level `t`. -/
theorem acc_level2 (S : Setting α ρ F fs) (hE : F ≤ E) (hρ : ∀ i, 0 ≤ ρ i) {side : Fin n → Bool}
    (hS : Valid2 ρ E fs side) {l : Fin n} {t : ℝ} (ht : 0 ≤ t) {m : ℕ}
    (h : 0 < m → st2 F fs l + pr E (side l) * ((m : ℝ) - 1) ≤ t) (i : Fin n) :
    Acc (W α ρ) i (ct2 fs side l m) (lamb E ρ i * t + surp2 α ρ F E fs i) := by
  have hF := S.one
  have h1 := lamb_one (E := E) (ρ := ρ) i
  have hu := surp2_nonneg (E := E) S hE hρ i
  have ht1 : t ≤ lamb E ρ i * t := le_mul_of_one_le_left ht h1
  unfold ct2
  by_cases hf : fs l = .no
  · have hs : side l = false := by
      by_contra hno
      exact ((hS l).1 (by simpa using hno)).2 hf
    rw [hf, hs]
    refine acc_b i m _ fun hm => ?_
    have := h hm
    simp only [st2, hf, hs, ite_true, pr_false] at this
    linarith
  · have hst : st2 F fs l = F := by simp [st2, hf]
    rw [hst] at h
    cases hs : side l
    · simp only [hs, pr_false, Bool.false_eq_true, ite_false] at h ⊢
      refine acc2 S hE i hf m 0 _ (fun hm => ?_) (fun hx => absurd hx (lt_irrefl _)) (fun _ => ?_)
      · have h2 := h hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ t - F by linarith)]
      · rcases Nat.eq_zero_or_pos m with hm | hm
        · rw [hm]; push_cast; linarith
        · have h2 := h hm; linarith
    · simp only [hs, pr_true, ite_true] at h ⊢
      refine acc2 S hE i hf 0 m _ (fun hy => absurd hy (lt_irrefl _)) (fun hm => ?_) (fun _ => ?_)
      · have h2 := mul_le_mul_of_nonneg_left (h hm) (zero_le_one.trans h1)
        push_cast; linarith
      · push_cast; linarith

/-- Totals. -/
theorem sum_cont2 (fs : Fin n → Fst) (y x : Fin n → ℕ) :
    ∑ l, cont2 (fs l) (y l) (x l) 0 = ∑ l, (fs l).na ∧ ∑ l, cont2 (fs l) (y l) (x l) 1 = ∑ l, y l ∧
      ∑ l, cont2 (fs l) (y l) (x l) 2 = ∑ l, (fs l).nc + ∑ l, x l := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← Finset.sum_add_distrib]; rfl

/-- **A compatible state is a solution.** -/
theorem good_of_compat2 (S : Setting α ρ F fs) (hE : F ≤ E) (hρ : ∀ i, 0 ≤ ρ i) {side : Fin n → Bool}
    (hS : Valid2 ρ E fs side) {N : Bool → ℕ} (h : Compat univ (st2 F fs) side E N) :
    GoodAt (W α ρ) ![∑ l, (fs l).na, N false, ∑ l, (fs l).nc + N true] := by
  obtain ⟨t, k, ht, hk, hN⟩ := h
  obtain ⟨h0, h1, h2⟩ := sum_cont2 fs (fun l => if side l then 0 else k l) (fun l => if side l then k l else 0)
  refine goodAt_of_contents (fun l => ct2 fs side l (k l)) (fun g => ?_)
    (fun l => lamb E ρ l * t + surp2 α ρ F E fs l) (fun l => ?_)
    (fun i l _ => acc_level2 S hE hρ hS ht (hk l (Finset.mem_univ _)).1 i)
  · fin_cases g
    · exact h0
    · refine h1.trans ?_
      show _ = N false
      rw [← hN false]; unfold cnt
      exact Finset.sum_congr rfl fun l _ => by cases side l <;> simp
    · refine h2.trans ?_
      show _ = ∑ l, (fs l).nc + N true
      rw [← hN true]; unfold cnt
      congr 1
  · rw [own2 S hE hS]
    have := mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ _)).2 (zero_le_one.trans (lamb_one (E := E) (ρ := ρ) l))
    linarith

/-- **A winner changes its side.** -/
theorem event2 (S : Setting α ρ F fs) (hE : F ≤ E) (hρ : ∀ i, 0 ≤ ρ i) (hn : 2 ≤ n) {s₁ s₂ : Fin n → Bool}
    (h₁ : Valid2 ρ E fs s₁) (h₂ : Valid2 ρ E fs s₂) (j : Fin n) (hside : ∀ l, l ≠ j → s₂ l = s₁ l)
    (hj1 : s₁ j = true) (hj2 : s₂ j = false) (N : Bool → ℕ)
    (hP : ∀ t k, Lev univ (st2 F fs) s₁ E t k → N false ≤ cnt univ s₁ false k → N true + 1 ≤ cnt univ s₁ true k)
    (hQ : ∀ t k, Lev univ (st2 F fs) s₂ E t k → N true ≤ cnt univ s₂ true k → N false + 1 ≤ cnt univ s₂ false k) :
    GoodAt (W α ρ) ![∑ l, (fs l).na, N false, ∑ l, (fs l).nc + N true] := by
  classical
  have hF := S.one
  have hE1 : 1 ≤ E := hF.trans hE
  have hE0 : 0 < E := by linarith
  let s : Finset (Fin n) := univ.erase j
  have hs : s.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hst : ∀ l, 0 ≤ st2 F fs l := fun l => by unfold st2; split_ifs <;> linarith
  have hfj : fs j ≠ .no := ((h₁ j).1 hj1).2
  have hsj : st2 F fs j = F := by simp [st2, hfj]
  -- the state of all agents, `j` having received `x` goods
  have hext : ∀ (s' : Fin n → Bool) t k (x : ℕ), (∀ l ∈ s, s' l = s₁ l) →
      Lev s (st2 F fs) s₁ E t k → (0 < x → F + pr E (s' j) * ((x : ℝ) - 1) ≤ t) →
      t ≤ F + pr E (s' j) * x → Lev univ (st2 F fs) s' E t (Function.update k j x) := by
    intro s' t k x hS hk h1 h2 l _
    by_cases hl : l = j
    · subst hl; simp only [Function.update_self]; rw [hsj]; exact ⟨h1, h2⟩
    · have hls : l ∈ s := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      rw [Function.update_of_ne hl, hS l hls]
      exact hk l hls
  have hcnt : ∀ (s' : Fin n → Bool) β k (x : ℕ), (∀ l ∈ s, s' l = s₁ l) →
      cnt univ s' β (Function.update k j x) = cnt s s₁ β k + if s' j = β then x else 0 := by
    intro s' β k x hS
    rw [cnt_univ_erase _ _ _ j, Function.update_self]
    congr 1
    unfold cnt
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hS l hl, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hs1 : ∀ l ∈ s, s₁ l = s₁ l := fun _ _ => rfl
  have hs2 : ∀ l ∈ s, s₂ l = s₁ l := fun l hl => hside l (Finset.ne_of_mem_erase hl)
  obtain ⟨t, k, f, w, ht, hk, hf, hw, hC, hout⟩ := single_loop (st := st2 F fs) (fl := s₁) hs hE0
    (fun l _ => hst l) (zero_le_one.trans hF) N
    (fun t k x hk h1 h2 h3 => by
      have h4 := hP t _ (hext s₁ t k x hs1 hk (by simpa [hj1] using h1) (by simpa [hj1] using h2))
        (by rw [hcnt s₁ false k x hs1]; omega)
      rw [hcnt s₁ true k x hs1, hj1] at h4
      simpa using h4)
    (fun t k y hk h1 h2 h3 => by
      have h4 := hQ t _ (hext s₂ t k y hs2 hk (by simpa [hj2] using h1)
        (by simpa [hj2] using h2)) (by rw [hcnt s₂ true k y hs2]; omega)
      rw [hcnt s₂ false k y hs2, hj2] at h4
      simpa using h4)
  have hlj : lamb E ρ j = 1 := by
    unfold lamb; rw [max_eq_left]; rw [div_le_one hE0]; exact (h₂ j).2 hj2
  have hrj : ρ j = E := le_antisymm ((h₂ j).2 hj2) ((h₁ j).1 hj1).1
  have huj : v1 α ρ j (fs j) = F + surp2 α ρ F E fs j := by
    unfold surp2; rw [hlj]; simp [hfj]
  -- if `j` can take everything
  have hall : (0 < f → F + E * w + (f - 1) ≤ t) → (0 < w → F + E * ((w : ℝ) - 1) + f ≤ t) →
      GoodAt (W α ρ) ![∑ l, (fs l).na, N false, ∑ l, (fs l).nc + N true] := by
    intro h1 h2
    obtain ⟨c0, c1, c2⟩ := sum_cont2 fs (fun l => if l = j then f else if s₁ l then 0 else k l)
      (fun l => if l = j then w else if s₁ l then k l else 0)
    refine goodAt_of_contents (fun l => cont2 (fs l) (if l = j then f else if s₁ l then 0 else k l)
      (if l = j then w else if s₁ l then k l else 0)) (fun g => ?_)
      (fun l => lamb E ρ l * t + surp2 α ρ F E fs l) (fun l => ?_) (fun i l _ => ?_)
    · fin_cases g
      · exact c0
      · refine c1.trans ?_
        show _ = N false
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j), ← hf]
        unfold cnt
        simp only [ite_true]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [Finset.ne_of_mem_erase hl, ite_false]
        cases s₁ l <;> simp
      · refine c2.trans ?_
        show _ = ∑ l, (fs l).nc + N true
        congr 1
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j), ← hw]
        unfold cnt
        simp only [ite_true]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [Finset.ne_of_mem_erase hl, ite_false]
    · by_cases hl : l = j
      · subst hl
        simp only [ite_true]
        rw [V_cont2, huj, hlj, hrj]; linarith
      · simp only [hl, ite_false]
        have := own2 S hE h₁ l (k l)
        unfold ct2 at this
        rw [this]
        have := mul_le_mul_of_nonneg_left (hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)).2
          (zero_le_one.trans (lamb_one (E := E) (ρ := ρ) l))
        linarith
    · by_cases hl : l = j
      · subst hl
        simp only [ite_true]
        have hl1 := lamb_one (E := E) (ρ := ρ) i
        have hl0 := zero_le_one.trans hl1
        have hu := surp2_nonneg (E := E) S hE hρ i
        have ht1 : t ≤ lamb E ρ i * t := le_mul_of_one_le_left ht hl1
        refine acc2 S hE i hfj f w _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
        · have h3 := mul_le_mul_of_nonneg_left (h1 h) hl0
          have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast h
          have h4 : (f : ℝ) - 1 ≤ lamb E ρ i * (f - 1) := le_mul_of_one_le_left (by linarith) hl1
          linarith
        · have h3 := mul_le_mul_of_nonneg_left (h2 h) hl0
          have h4 : (f : ℝ) ≤ lamb E ρ i * f := le_mul_of_one_le_left (Nat.cast_nonneg _) hl1
          linarith
        · rcases Nat.eq_zero_or_pos f with hf0 | hf0
          · rw [hf0]; push_cast; linarith
          · have h3 := h1 hf0
            rw [h] at h3; push_cast at h3; linarith
      · simp only [hl, ite_false]
        have := acc_level2 S hE hρ h₁ ht (hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)).1 i
        unfold ct2 at this
        exact this
  rcases hout with h | ⟨_, h⟩ | ⟨hw1, h, p, hp, hpfl, hpt⟩
  · exact hall (fun _ => by linarith) (fun _ => by linarith)
  · exact hall (fun _ => by linarith) (fun _ => by linarith)
  -- a good of type c is due for the winner `p`; `j` keeps `w` goods of type c and buys b from now on
  have hpj : p ≠ j := Finset.ne_of_mem_erase hp
  have hstp : st2 F fs p = F := by simp [st2, ((h₁ p).1 hpfl).2]
  rw [hstp] at hpt
  set K := k p with hK
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have hwK : w ≤ K := by
    have h1 : E * ((w : ℝ) - 1) < E * K := by linarith
    have h2 := lt_of_mul_lt_mul_left h1 hE0.le
    have h3 : (w : ℝ) < K + 1 := by linarith
    have : w < K + 1 := by exact_mod_cast h3
    omega
  have hwK' : (w : ℝ) ≤ K := by exact_mod_cast hwK
  have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have htF : F ≤ t := by rw [hpt]; have := mul_nonneg hE0.le (Nat.cast_nonneg (α := ℝ) K); linarith
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_count one_pos (t - F - E * w)
  have hqf : q ≤ f := hq3 f (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, q + Λ = f := ⟨f - q, by omega⟩
  have hΛ' : (Λ : ℝ) < E := by
    have h1 : (q : ℝ) + Λ = f := by exact_mod_cast hΛ
    linarith
  -- winners on the c side have `K` or `K + 1` goods
  have hkc : ∀ l, l ≠ j → s₁ l = true → k l = K ∨ k l = K + 1 := by
    intro l hl hsl
    have h1 := hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
    have hstl : st2 F fs l = F := by simp [st2, ((h₁ l).1 hsl).2]
    rw [hstl, hsl, pr_true, hpt] at h1
    have h2 : (K : ℝ) ≤ k l := by
      have : E * (K : ℝ) ≤ E * k l := by linarith [h1.2]
      exact le_of_mul_le_mul_left this hE0
    have h2' : K ≤ k l := by exact_mod_cast h2
    have h3 : k l ≤ K + 1 := by
      rcases Nat.eq_zero_or_pos (k l) with h0 | h0
      · omega
      · have h4 := h1.1 h0
        have : E * ((k l : ℝ) - 1) ≤ E * K := by linarith
        have h5 := le_of_mul_le_mul_left this hE0
        have h6 : (k l : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h6
    omega
  -- the second timetable: goods of type b only
  let s2 : Finset (Fin n) := univ.filter fun l => l = j ∨ s₁ l = false ∨ k l = K
  let st' : Fin n → ℝ := fun l => if l = j then F + E * w else if s₁ l then t else st2 F fs l
  let k0 : Fin n → ℕ := fun l => if l = j then q else if s₁ l then 0 else k l
  have hps2 : p ∈ s2 := by simp [s2, hK]
  have hjs2 : j ∈ s2 := by simp [s2]
  have hlev0 : Lev s2 st' (fun _ => false) E t k0 := by
    intro l _
    by_cases hl : l = j
    · subst hl
      simp only [st', k0, ite_true, pr_false]
      exact ⟨fun h0 => by linarith [hq1 h0], by linarith⟩
    · simp only [st', k0, hl, ite_false, pr_false]
      cases hsl : s₁ l
      · have := hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
        rw [hsl] at this
        simpa using this
      · simp
  obtain ⟨t', k', htt', hlev', hsum', hle'⟩ := deal_more ⟨p, hps2⟩ hE0 hlev0 Λ
  -- the level rises by less than `E`
  have hτ : t' - t ≤ Λ := by
    have h1 := (hlev' p hps2).2
    simp only [st', hpj, hpfl, ite_false, ite_true, pr_false, one_mul] at h1
    have h2 : k' p ≤ Λ := by
      have h3 := Finset.sum_le_sum (s := s2.erase p) (fun l _ => hle' l)
      rw [← Finset.add_sum_erase s2 _ hps2, ← Finset.add_sum_erase s2 k0 hps2] at hsum'
      have h4 : k0 p = 0 := by simp [k0, hpj, hpfl]
      omega
    have h3 : (k' p : ℝ) ≤ Λ := by exact_mod_cast h2
    linarith
  -- the final contents
  let y : Fin n → ℕ := fun l => if l ∈ s2 then k' l else 0
  let x : Fin n → ℕ := fun l => if l = j then w else if s₁ l then k l else 0
  let U : Fin n → ℝ := fun l => lamb E ρ l * t + surp2 α ρ F E fs l + (t' - t)
  have hτ0 : 0 ≤ t' - t := sub_nonneg.mpr htt'
  obtain ⟨c0, c1, c2⟩ := sum_cont2 fs y x
  refine goodAt_of_contents (fun l => cont2 (fs l) (y l) (x l)) (fun g => ?_) U (fun l => ?_) (fun i l _ => ?_)
  · fin_cases g
    · exact c0
    · refine c1.trans ?_
      show _ = N false
      have h1 : ∑ l, y l = ∑ l ∈ s2, k' l := by
        simp only [y]; rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ l ∈ s2, k0 l = ∑ l, k0 l := by
        refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hl
        have hsl : s₁ l = true := by simpa using hl.2.1
        simp [k0, hl.1, hsl]
      have h3 : ∑ l, k0 l = q + cnt s s₁ false k := by
        rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j)]
        congr 1
        · simp [k0]
        · unfold cnt
          refine Finset.sum_congr rfl fun l hl => ?_
          simp only [k0, Finset.ne_of_mem_erase hl, ite_false]
          cases s₁ l <;> simp
      omega
    · refine c2.trans ?_
      show _ = ∑ l, (fs l).nc + N true
      congr 1
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j), ← hw]
      unfold cnt
      simp only [x, ite_true]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by simp only [Finset.ne_of_mem_erase hl, ite_false]
  · -- utilities
    have hl1 := lamb_one (E := E) (ρ := ρ) l
    show U l ≤ _
    rw [V_cont2]
    by_cases hl : l = j
    · subst hl
      have h1 := (hlev' l hjs2).2
      simp only [st', ite_true, pr_false, one_mul] at h1
      simp only [U, y, x, hjs2, ite_true]
      rw [huj, hlj, hrj]; linarith
    · cases hsl : s₁ l
      · have hls2 : l ∈ s2 := by simp [s2, hsl]
        have h1 := (hlev' l hls2).2
        simp only [st', hl, hsl, ite_false, pr_false, one_mul, Bool.false_eq_true] at h1
        have h2 := own2 S hE h₁ l (k' l)
        unfold ct2 at h2
        rw [V_cont2] at h2
        have h3 : lamb E ρ l = 1 := by
          unfold lamb; rw [max_eq_left]; rw [div_le_one hE0]; exact (h₁ l).2 hsl
        simp only [hsl, pr_false, h3, Bool.false_eq_true, ite_false] at h2
        simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false, h3, Bool.false_eq_true]
        push_cast at h2 ⊢
        linarith
      · have h2 := own2 S hE h₁ l (k l)
        unfold ct2 at h2
        rw [V_cont2] at h2
        have hstl : st2 F fs l = F := by simp [st2, ((h₁ l).1 hsl).2]
        simp only [hsl, ite_true, pr_true, hstl] at h2
        push_cast at h2
        have h4 : E ≤ lamb E ρ l * E := le_mul_of_one_le_left hE0.le hl1
        rcases hkc l hl hsl with hkl | hkl
        · have hls2 : l ∈ s2 := by simp [s2, hkl]
          have h1 := (hlev' l hls2).2
          simp only [st', hl, hsl, ite_false, ite_true, pr_false, one_mul] at h1
          simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false]
          rw [hkl] at h2 ⊢
          rw [hpt]
          have h5 : v1 α ρ l (fs l) + ρ l * K = lamb E ρ l * (F + E * K) + surp2 α ρ F E fs l := by linarith
          linarith
        · have hls2 : l ∉ s2 := by simp [s2, hl, hsl, hkl]
          simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false]
          rw [hkl] at h2 ⊢
          rw [hpt]
          push_cast at h2 ⊢
          have h5 : v1 α ρ l (fs l) + ρ l * (K + 1) = lamb E ρ l * (F + E * (K + 1)) + surp2 α ρ F E fs l := by
            linarith
          linarith
  · -- acceptance
    have hl1 := lamb_one (E := E) (ρ := ρ) i
    have hl0 := zero_le_one.trans hl1
    have hu := surp2_nonneg (E := E) S hE hρ i
    have ht1 : t ≤ lamb E ρ i * t := le_mul_of_one_le_left ht hl1
    have hlE : 1 ≤ lamb E ρ i * E := le_trans hE1 (le_mul_of_one_le_left hE0.le hl1)
    have hd : 0 ≤ (lamb E ρ i - 1) := by linarith
    show Acc (W α ρ) i _ (U i)
    by_cases hl : l = j
    · subst hl
      have h1 := (hlev' l hjs2).1
      simp only [st', ite_true, pr_false, one_mul] at h1
      simp only [U, y, x, hjs2, ite_true]
      have h6 : 0 ≤ (lamb E ρ i - 1) * (E * (K - w)) := mul_nonneg hd (mul_nonneg hE0.le (by linarith))
      refine acc2 S hE i hfj _ _ _ (fun hy => ?_) (fun _ => ?_) (fun h0 => by omega)
      · have h2 := h1 hy
        rw [hpt]
        nlinarith
      · rcases Nat.eq_zero_or_pos (k' l) with hy | hy
        · rw [hy, hpt]; push_cast
          have h7 := mul_le_mul_of_nonneg_left (show E * ((w : ℝ) - 1) ≤ E * K by
            exact mul_le_mul_of_nonneg_left (by linarith) hE0.le) hl0
          have h8 : 0 ≤ t' - (F + E * K) := by rw [← hpt]; exact hτ0
          nlinarith
        · have h2 := h1 hy
          rw [hpt]
          nlinarith
    · cases hsl : s₁ l
      · have hls2 : l ∈ s2 := by simp [s2, hsl]
        have h1 := (hlev' l hls2).1
        simp only [st', hl, hsl, ite_false, pr_false, one_mul, Bool.false_eq_true] at h1
        simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false, Bool.false_eq_true]
        by_cases hfl : fs l = .no
        · rw [hfl]
          refine acc_b i _ _ fun hy => ?_
          have h2 := h1 hy
          simp only [st2, hfl, ite_true] at h2
          linarith
        · have hstl : st2 F fs l = F := by simp [st2, hfl]
          rw [hstl] at h1
          refine acc2 S hE i hfl _ _ _ (fun hy => ?_) (fun h0 => absurd h0 (lt_irrefl _)) (fun _ => ?_)
          · have h2 := h1 hy
            have h6 : 0 ≤ (lamb E ρ i - 1) * (t - F) := mul_nonneg hd (by linarith)
            push_cast
            nlinarith
          · rcases Nat.eq_zero_or_pos (k' l) with hy | hy
            · rw [hy]; push_cast; linarith
            · have h2 := h1 hy; linarith
      · have hfl : fs l ≠ .no := ((h₁ l).1 hsl).2
        rcases hkc l hl hsl with hkl | hkl
        · have hls2 : l ∈ s2 := by simp [s2, hkl]
          have h1 := (hlev' l hls2).1
          simp only [st', hl, hsl, ite_false, ite_true, pr_false, one_mul] at h1
          simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false]
          have hy1 : (k' l : ℝ) ≤ t' - t + 1 := by
            rcases Nat.eq_zero_or_pos (k' l) with hy | hy
            · rw [hy]; push_cast; linarith
            · have := h1 hy; linarith
          rw [hkl]
          refine acc2 S hE i hfl _ _ _ (fun hy => ?_) (fun _ => ?_) (fun h0 => by omega)
          · rw [← hpt]; linarith
          · have h7 : lamb E ρ i * (F + E * ((K : ℝ) - 1)) = lamb E ρ i * t - lamb E ρ i * E := by rw [hpt]; ring
            rw [h7]; linarith
        · have hls2 : l ∉ s2 := by simp [s2, hl, hsl, hkl]
          simp only [U, y, x, hl, hls2, hsl, ite_true, ite_false]
          rw [hkl]
          refine acc2 S hE i hfl _ _ _ (fun hy => absurd hy (lt_irrefl _)) (fun _ => ?_) (fun h0 => by omega)
          have h7 : F + E * (((K + 1 : ℕ) : ℝ) - 1) = t := by rw [hpt]; push_cast; ring
          rw [h7]; push_cast; linarith

end EFX.Clock
