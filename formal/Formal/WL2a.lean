import Formal.Flip
import Formal.Table

/-!
# The case WL2, tools (paper: Section "The last case", states with a pool)

`Pst` : a state in which `i₀` has no position; the goods c cost `r`, the level is `t ≥ D`, `fl` are the sides, `m` the
numbers of goods, `f'` goods b and `v'` goods c are left.
* `T1` : a satisfied poor agent takes the rest.
* `LM` : Lemma M at a state with `r = 1`.
* `O3` : if the rest has few goods b, it has few goods c.
* `FL` : all goods c are used and enough goods b are left.
* `direct` : WL2 if `s < D` or all agents with `ρ > 1` buy c.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E s t r : ℝ} {S : World n} {i₀ l₀ : Fin n} {N : Fin 3 → ℕ} {k m : Fin n → ℕ}
  {f v f' v' : ℕ} {j₀ : Fin n} {fl : Fin n → Bool}

theorem cnt_upd (fl : Fin n → Bool) (β : Bool) (k : Fin n → ℕ) (i : Fin n) (y : ℕ) :
    cnt univ fl β (Function.update k i y) = cnt (univ.erase i) fl β k + if fl i = β then y else 0 := by
  rw [cnt_univ_erase _ _ _ i, Function.update_self]
  congr 1
  exact cnt_congr fun l hl _ => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _

/-- The holders without `i₀`. -/
def dropH (S : World n) (i₀ : Fin n) : Fin n → Bool := Function.update S.hold i₀ false

theorem dropH_self : dropH S i₀ i₀ = false := by simp [dropH]
theorem dropH_ne {l : Fin n} (h : l ≠ i₀) : dropH S i₀ l = S.hold l := by simp [dropH, h]

/-- The world in which `i₀` has no good a. -/
def Sd (S : World n) (i₀ : Fin n) (fl : Fin n → Bool) : World n := ⟨dropH S i₀, fl⟩

@[simp] theorem Sd_side : (Sd S i₀ fl).side = fl := rfl
@[simp] theorem Sd_hold : (Sd S i₀ fl).hold = dropH S i₀ := rfl

namespace Ev

variable (H : Ev α ρ D E S i₀ l₀ N)
include H

theorem RPE : RP D E E := ⟨H.C.E1.le, le_rfl, H.C.ED.le⟩

theorem V0 : RV α ρ D E E (Sd S i₀ S.side) where
  b := fun l h => (H.C.bs l h).le
  c := fun l h => (H.C.cs l h).le
  h := fun l h => by
    have hl : l ≠ i₀ := by rintro rfl; rw [Sd_hold, dropH_self] at h; exact absurd h (by simp)
    rw [Sd_hold, dropH_ne hl] at h
    refine ⟨H.C.hold_D h, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (H.C.P.rho l) (zero_le_one.trans H.RPE.d1)
    rw [mul_assoc, H.RPE.dE] at h1
    exact h1.trans (H.C.val.holder l h)
  nb := fun l h h1 => by
    by_cases hl : l = i₀
    · rw [hl, H.C.ai]
    · rw [Sd_hold, dropH_ne hl] at h
      have := H.C.val.other l h
      rwa [H.C.lam_b h1, one_mul] at this
  nc := fun l h h1 => by
    have hl : l ≠ i₀ := by rintro rfl; rw [Sd_side, H.C.si] at h1; exact absurd h1 (by simp)
    rw [Sd_hold, dropH_ne hl] at h
    refine ⟨(H.C.cs l h1).le, ?_⟩
    have := H.C.val.other l h
    rwa [← H.C.lam_c h1, mul_assoc, H.RPE.dE]

theorem card0 : (univ.filter fun l => (Sd S i₀ fl).hold l = true).card = N 0 := by
  have h1 := H.h0
  have h2 : (univ.filter fun l => S.hold l = true) = insert i₀ (univ.filter fun l => (Sd S i₀ fl).hold l = true) := by
    ext l
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : l = i₀
    · subst h; simp [H.C.hi]
    · simp [h, dropH_ne h]
  rw [h2, Finset.card_insert_of_notMem (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp [dropH_self])] at h1
  omega

theorem rst_sta {l : Fin n} (hl : l ≠ i₀) : rst D E E (Sd S i₀ S.side) l = sta D S l := by
  unfold rst sta
  rw [Sd_hold, Sd_side, dropH_ne hl, H.RPE.dE, sub_self]
  split_ifs <;> rfl

/-- (P) with a rest of `v'` goods c. -/
theorem X_gen (ht : 0 ≤ t) {k' : Fin n → ℕ} (hk : Lev univ (sta D S) S.side E t k')
    (hb : N 1 ≤ cnt univ S.side false k') (hc : cnt univ S.side true k' + v' ≤ N 2) : (v' : ℝ) < D / E := by
  have h1 := H.hP t k' ht hk hb
  have h2 : v' + 1 + k' l₀ ≤ ⌈t / E⌉₊ := by omega
  have h3 : ((v' + 1 + k' l₀ : ℕ) : ℝ) ≤ (⌈t / E⌉₊ : ℝ) := by exact_mod_cast h2
  have h4 := Nat.ceil_lt_add_one (div_nonneg ht H.C.E0.le)
  have h5 := (H.C.levl hk).2
  have h6 : t / E ≤ D / E + k' l₀ := by
    rw [div_le_iff₀ H.C.E0, add_mul, div_mul_cancel₀ _ H.C.E0.ne']; linarith
  push_cast at h3; linarith

/-- (Q) for the world in which `i₀` has no good a. -/
theorem hQ' : ∀ t k', 0 ≤ t → Lev univ (rst D E E (Sd S i₀ S.side)) S.side E t k' →
    N 2 ≤ cnt univ S.side true k' → N 1 + 1 ≤ cnt univ S.side false k' := by
  intro t k' ht hk hc
  obtain ⟨y, h1, h2, _⟩ := exists_count one_pos (t - D)
  have hk2 : Lev univ (sta D S) S.side E t (Function.update k' i₀ y) := by
    intro l _
    by_cases hl : l = i₀
    · subst hl
      simp only [Function.update_self, sta, H.C.hi, H.C.si, ite_true, pr_false]
      exact ⟨fun h => by linarith [h1 h], by linarith⟩
    · rw [Function.update_of_ne hl, ← H.rst_sta hl]; exact hk l (Finset.mem_univ _)
  have h3 := H.hQ t _ ht hk2 (by
    rw [cnt_upd, H.C.si]; rw [cnt_univ_erase _ _ _ i₀, H.C.si] at hc; simpa using hc)
  rw [cnt_upd, H.C.si, Function.update_self] at h3
  rw [cnt_univ_erase _ _ _ i₀, H.C.si]
  simp only [ite_true] at h3 ⊢
  have h4 := (hk i₀ (Finset.mem_univ _)).2
  simp only [rst, Sd_hold, Sd_side, dropH_self, H.C.si, Bool.false_eq_true, ite_false, pr_false, one_mul, zero_add] at h4
  have h5 : ⌈t⌉₊ ≤ k' i₀ := Nat.ceil_le.mpr h4
  omega

end Ev

namespace WLH

variable (H : WLH α ρ D E s S i₀ l₀ N k f v j₀)
include H

/-- Buyers of b with `ρ > 1` are holders with a surplus. -/
theorem flex {l : Fin n} (hs : S.side l = false) (hl : 1 < ρ l) : 0 < surp D E α ρ l := by
  obtain ⟨k₀, h1, h2⟩ := H.W3
  have h3 := H.W1 l hs
  have h4 := H.H.C.le_ub H.hs k₀
  rw [H.H.C.ub_b hs] at h3
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast H.v1
  have h5 := mul_nonneg (show 0 ≤ ρ l - ρ k₀ by linarith) (show (0 : ℝ) ≤ v - 1 by linarith)
  linarith [show (ρ l - ρ k₀) * ((v : ℝ) - 1) = ρ l * v - ρ l - ρ k₀ * ((v : ℝ) - 1) by ring]

theorem flex_hold {l : Fin n} (hs : S.side l = false) (hl : 1 < ρ l) : S.hold l = true := by
  by_contra h
  have := H.flex hs hl
  rw [surp_other H.H.C.val (by simpa using h)] at this
  exact lt_irrefl _ this

theorem rich {l : Fin n} (h : ¬ ρ l < 1) : 1 < ρ l := lt_of_le_of_ne (not_lt.mp h) (H.H.C.r1 l).symm

theorem pi : ρ i₀ < 1 := by
  by_contra h
  have := H.flex H.H.C.si (H.rich h)
  rw [H.H.C.u_i] at this
  exact lt_irrefl _ this

theorem s0 : 0 < s := by
  have h1 := H.W1 i₀ H.H.C.si
  rw [H.H.C.ub_i] at h1
  have h2 : (1 : ℝ) ≤ f := by exact_mod_cast H.f1
  have := mul_nonneg (H.H.C.r0 i₀) (Nat.cast_nonneg (α := ℝ) v)
  linarith

theorem np (l : Fin n) : (f : ℝ) - 1 + ρ l * v ≤ Ub α ρ D E s l := by
  cases hs : S.side l
  · exact (H.W1 l hs).le
  · exact H.W2 l hs

/-- If no poor agent objects to the rest, nobody does. -/
theorem np_rest (hst : s ≤ t) (hv : v' ≤ v) (h : ∀ l, ρ l < 1 → f' + ρ l * ((v' : ℝ) - 1) ≤ Ub α ρ D E t l)
    {l : Fin n} (hl : 1 < ρ l) : (f' : ℝ) - 1 + ρ l * v' ≤ Ub α ρ D E t l := by
  obtain ⟨k₀, h1, h2⟩ := H.W3
  have h3 := h k₀ h1
  rw [H.H.C.ub_b (H.H.C.side_of_poor h1)] at h2 h3
  have h4 := H.np l
  have h5 := H.H.C.ub_mono hst l
  have hv' : (v' : ℝ) ≤ v := by exact_mod_cast hv
  have h6 := mul_nonneg (show 0 ≤ ρ l - ρ k₀ by linarith) (sub_nonneg.mpr hv')
  linarith [show (ρ l - ρ k₀) * ((v : ℝ) - v') = ρ l * v - ρ l * v' - ρ k₀ * v + ρ k₀ * v' by ring,
    mul_sub (ρ k₀) (v : ℝ) 1, mul_sub (ρ k₀) (v' : ℝ) 1]

end WLH

/-! ## States without a position for `i₀` -/

/-- A state without a position for `i₀`. -/
structure Pst (ρ : Fin n → ℝ) (D E s : ℝ) (S : World n) (i₀ : Fin n) (N : Fin 3 → ℕ) (k : Fin n → ℕ) (r t : ℝ)
    (fl : Fin n → Bool) (m : Fin n → ℕ) (f' v' : ℕ) : Prop where
  P : RP D E r
  st : s ≤ t
  Dt : D ≤ t
  hfl : Fl ρ (Sd S i₀ S.side) fl
  hfr : Fr ρ r fl
  lev : Lev (univ.erase i₀) (rst D E r (Sd S i₀ fl)) fl r t m
  m0 : m i₀ = 0
  ge : ∀ l, S.side l = true → k l ≤ m l
  hb : cnt univ fl false m + f' = N 1
  hc : cnt univ fl true m + v' = N 2

namespace Pst

variable (Q : Pst ρ D E s S i₀ N k r t fl m f' v') (H : WLH α ρ D E s S i₀ l₀ N k f v j₀)

include Q in
theorem fpoor {l : Fin n} (hl : ρ l < 1) : fl l = false := by
  by_contra h
  have := (Q.hfr l).2 (by simpa using h)
  linarith [Q.P.r1]

include Q in
theorem frich {l : Fin n} (hl : fl l = true) : 1 ≤ ρ l := Q.P.r1.trans ((Q.hfr l).2 hl)

include Q in
theorem side_b {l : Fin n} (hl : fl l = false) : S.side l = false := by
  by_contra h
  have := Q.hfl.1 l (by simpa using h)
  rw [hl] at this; exact absurd this (by simp)

include Q in
theorem levl {l : Fin n} (hl : l ≠ i₀) : (0 < m l → rst D E r (Sd S i₀ fl) l + pr r (fl l) * ((m l : ℝ) - 1) ≤ t) ∧
    t ≤ rst D E r (Sd S i₀ fl) l + pr r (fl l) * m l := Q.lev l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)

include Q H

theorem fi : fl i₀ = false := Q.fpoor H.pi

theorem rv : RV α ρ D E r (Sd S i₀ fl) := rv_of H.H.V0 Q.hfl Q.hfr

theorem ub_ru (l : Fin n) : Ub α ρ D E t l ≤ RU α ρ D E r t (Sd S i₀ fl) l := by
  have C := H.H.C
  have hrη := Q.P.reta t
  have hη := Q.P.eta0 Q.Dt
  have hdE := Q.P.dE
  cases hf : fl l
  · rw [C.ub_b (Q.side_b hf)]
    simp only [RU, Sd_side, Sd_hold, hf, Bool.false_eq_true, ite_false]
    by_cases hl : l = i₀
    · subst hl; rw [C.u_i]; simp [dropH_self]
    · simp only [dropH_ne hl]
      cases hh : S.hold l
      · rw [surp_other C.val hh]; simp
      · rw [surp_holder C.val hh, C.lam_b (Q.side_b hf)]; simp only [ite_true]; linarith
  · have hl : l ≠ i₀ := by rintro rfl; rw [Q.fi H] at hf; exact absurd hf (by simp)
    simp only [RU, Sd_side, Sd_hold, hf, ite_true, dropH_ne hl]
    set η := (t - D) / r with hηd
    cases hs : S.side l
    · have h1 : 1 < ρ l := by
        rcases Q.hfl.2 l hf with h | h
        · rw [Sd_side, hs] at h; exact absurd h (by simp)
        · exact h.1
      have hh := H.flex_hold hs h1
      rw [C.ub_b hs, surp_holder C.val hh, C.lam_b hs]
      simp only [hh, ite_true]
      have := mul_le_mul_of_nonneg_right ((Q.hfr l).2 hf) hη
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Q.P.rE (zero_le_one.trans (C.lam1 l))) hη
      rw [C.lam_c hs, mul_assoc, hrη] at h1
      cases hh : S.hold l
      · have h2 : ρ l * (D / E) = lamb E ρ l * D := by rw [← C.lam_c hs, mul_assoc, hdE]
        simp only [Bool.false_eq_true, ite_false]
        rw [mul_add, h2]; unfold Ub; rw [surp_other C.val hh]
        linarith [mul_sub (lamb E ρ l) t D]
      · simp only [ite_true]
        unfold Ub; rw [surp_holder C.val hh]
        linarith [mul_sub (lamb E ρ l) t D]

theorem ru_poor {l : Fin n} (hl : ρ l < 1) : RU α ρ D E r t (Sd S i₀ fl) l = Ub α ρ D E t l := by
  have C := H.H.C
  have hf := Q.fpoor hl
  rw [C.ub_b (Q.side_b hf)]
  simp only [RU, Sd_side, Sd_hold, hf, Bool.false_eq_true, ite_false]
  by_cases hl : l = i₀
  · subst hl; rw [C.u_i]; simp [dropH_self]
  · simp only [dropH_ne hl]
    cases hh : S.hold l
    · rw [surp_other C.val hh]; simp
    · rw [surp_holder C.val hh, C.lam_b (Q.side_b hf)]; simp only [ite_true]; ring

theorem own (l : Fin n) (hl : l ≠ i₀) :
    RU α ρ D E r t (Sd S i₀ fl) l ≤ V (W α ρ) l (cont (Sd S i₀ fl) l (m l)) :=
  rl_own Q.P H.H.C.r0 (Q.rv H) (Q.levl hl).2

theorem own' (l : Fin n) (hl : l ≠ i₀) (hp : ρ l < 1) :
    RU α ρ D E r t (Sd S i₀ fl) i₀ ≤ V (W α ρ) i₀ (cont (Sd S i₀ fl) l (m l)) := by
  have h1 := (Q.levl hl).2
  have hf := Q.fpoor hp
  rw [Q.ru_poor H H.pi, H.H.C.ub_i, V_W, H.H.C.ai]
  simp only [rst, Sd_side, Sd_hold, dropH_ne hl, hf, pr_false, one_mul] at h1
  simp only [cont, Sd_side, Sd_hold, dropH_ne hl, hf]
  cases hh : S.hold l <;> simp [hh] at h1 ⊢ <;> linarith

theorem acc (l p : Fin n) (hp : p ≠ i₀) :
    Acc (W α ρ) l (cont (Sd S i₀ fl) p (m p)) (RU α ρ D E r t (Sd S i₀ fl) l) :=
  rc_acc Q.P (Q.rv H) Q.Dt (rc_cont (Q.levl hp).1) l

theorem tot (g : Fin 3) : N g + cont (Sd S i₀ fl) i₀ (m i₀) g =
    ∑ l, cont (Sd S i₀ fl) l (m l) g + ![0, f', v'] g := by
  obtain ⟨h0, h1, h2⟩ := sum_cont (Sd S i₀ fl) univ m
  have h3 := Q.hb; have h4 := Q.hc
  have h5 := H.H.card0 (fl := fl)
  have h6 : cont (Sd S i₀ fl) i₀ (m i₀) g = 0 := by
    rw [Q.m0]; unfold cont
    rw [Sd_hold, Sd_side, dropH_self, Q.fi H]
    fin_cases g <;> rfl
  rw [h6]
  fin_cases g
  · show N 0 + 0 = ∑ l, cont (Sd S i₀ fl) l (m l) 0 + 0; rw [h0, h5]
  · show N 1 + 0 = ∑ l, cont (Sd S i₀ fl) l (m l) 1 + f'; rw [h1, Sd_side]; omega
  · show N 2 + 0 = ∑ l, cont (Sd S i₀ fl) l (m l) 2 + v'; rw [h2, Sd_side]; omega

theorem vle : v' ≤ v := by
  have h1 := Q.hc; have h2 := H.hv
  have h3 : cnt univ S.side true k ≤ cnt univ fl true m := by
    unfold cnt
    refine Finset.sum_le_sum fun l _ => ?_
    cases hs : S.side l
    · simp
    · simp only [ite_true, Q.hfl.1 l hs]; exact Q.ge l hs
  omega

/-- A flexible agent with goods c makes the rest smaller. -/
theorem vlt {j : Fin n} (h1 : S.side j = false) (h2 : fl j = true) (h3 : 0 < m j) : v' + 1 ≤ v := by
  have h4 := Q.hc; have h5 := H.hv
  have h6 : cnt univ S.side true k < cnt univ fl true m := by
    unfold cnt
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, by simp [h1, h2, h3]⟩
    cases hs : S.side l
    · simp
    · simp only [ite_true, Q.hfl.1 l hs]; exact Q.ge l hs
  omega

/-- **T1.** A satisfied poor agent takes the rest, to which no poor agent objects. -/
theorem T1 {κ : Fin n} (hκ : ρ κ < 1) (h1 : Ub α ρ D E t κ ≤ f' + ρ κ * v')
    (h2 : ∀ l, ρ l < 1 → f' + ρ l * ((v' : ℝ) - 1) ≤ Ub α ρ D E t l) : GoodAt (W α ρ) N := by
  have hX : RU α ρ D E r t (Sd S i₀ fl) κ ≤ V (W α ρ) κ ![0, f', v'] := by
    rw [Q.ru_poor H hκ, V_W]; simpa using h1
  have hXa : ∀ l, Acc (W α ρ) l ![0, f', v'] (RU α ρ D E r t (Sd S i₀ fl) l) := by
    intro l g hg
    refine le_trans ?_ (Q.ub_ru H l)
    rw [V_W]
    by_cases hl : ρ l < 1
    · have h3 := h2 l hl
      fin_cases g
      · simp at hg
      · simp; linarith [mul_sub (ρ l) (v' : ℝ) 1]
      · simp; linarith [mul_sub (ρ l) (v' : ℝ) 1]
    · have h3 := H.np_rest Q.st (Q.vle H) h2 (H.rich hl)
      fin_cases g
      · simp at hg
      · simp; linarith
      · simp; linarith [not_lt.mp hl]
  obtain ⟨_, hT⟩ := place_typed (Y := fun l => cont (Sd S i₀ fl) l (m l)) (Q.own H) (fun h => Q.own' H κ h hκ)
    (Q.acc H) hX hXa
  refine ⟨_, fun g => ?_, hT⟩
  have h3 := place_sum (Y := fun l => cont (Sd S i₀ fl) l (m l)) (κ := κ) (δ := i₀) (X := ![0, f', v']) g
  have h4 := Q.tot H g
  omega

/-- **Few goods c are left**: if some token has at least `f'` goods b, then
`v' < D / E`. -/
theorem O3 {o : ℕ} (h1 : 0 < o → D + ((o : ℝ) - 1) ≤ t) (h2 : t ≤ D + o) (h3 : f' ≤ o) : (v' : ℝ) < D / E := by
  have C := H.H.C
  have ht0 : 0 ≤ t := H.hs.trans Q.st
  choose c hc1 hc2 hc3 using fun l => exists_count (pr_pos C.E0 (S.side l)) (t - sta D S l)
  let k' : Fin n → ℕ := fun l => if l = i₀ then o else if fl l = false then m l else c l
  have hk0 : k' i₀ = o := by simp [k']
  have hkb : ∀ l, l ≠ i₀ → fl l = false → k' l = m l := fun l hl h => by simp [k', hl, h]
  have hkc : ∀ l, fl l = true → k' l = c l := fun l h => by
    have hl : l ≠ i₀ := by rintro rfl; rw [Q.fi H] at h; exact absurd h (by simp)
    simp [k', hl, h]
  have hst : ∀ l, l ≠ i₀ → fl l = false → rst D E r (Sd S i₀ fl) l = sta D S l := fun l hl h => by
    unfold rst sta; rw [Sd_hold, Sd_side, dropH_ne hl, h]; simp
  refine H.H.X_gen ht0 (k' := k') (fun l _ => ?_) ?_ ?_
  · by_cases hl : l = i₀
    · subst hl
      rw [hk0]; simp only [sta, C.hi, C.si, ite_true, pr_false]
      exact ⟨fun h => by linarith [h1 h], by linarith⟩
    · cases hf : fl l
      · have := Q.levl hl
        rw [hst l hl hf, hf] at this
        rw [hkb l hl hf, Q.side_b hf]; exact this
      · rw [hkc l hf]
        exact ⟨fun h => by linarith [hc1 l h], by linarith [hc2 l]⟩
  · have h4 := Q.hb
    rw [cnt_univ_erase _ _ _ i₀, Q.m0] at h4
    rw [cnt_univ_erase _ _ _ i₀, hk0, C.si]
    have h5 : cnt (univ.erase i₀) fl false m ≤ cnt (univ.erase i₀) S.side false k' := by
      unfold cnt
      refine Finset.sum_le_sum fun l hl => ?_
      cases hf : fl l
      · simp only [ite_true, Q.side_b hf]; rw [hkb l (Finset.ne_of_mem_erase hl) hf]
      · simp
    simp only [ite_true]
    simp at h4
    omega
  · have h4 := Q.hc
    have h5 : cnt univ S.side true k' ≤ cnt univ fl true m := by
      unfold cnt
      refine Finset.sum_le_sum fun l _ => ?_
      cases hs : S.side l
      · simp
      · have hf := Q.hfl.1 l hs
        have hl : l ≠ i₀ := by rintro rfl; rw [C.si] at hs; exact absurd hs (by simp)
        simp only [ite_true, hf]
        rw [hkc l hf]
        refine hc3 l (m l) ?_
        have h6 := (Q.levl hl).2
        have hmE : r * (m l : ℝ) ≤ E * m l := mul_le_mul_of_nonneg_right Q.P.rE (Nat.cast_nonneg _)
        simp only [rst, sta, Sd_side, Sd_hold, dropH_ne hl, hf, hs, pr_true, ite_true] at h6 ⊢
        cases hh : S.hold l
        · simp only [hh, Bool.false_eq_true, ite_false] at h6 ⊢
          have h7 : 0 ≤ r * ((m l : ℝ) - D / E) := by rw [mul_sub]; linarith [Q.Dt]
          have h8 := mul_le_mul_of_nonneg_right Q.P.rE (nonneg_of_mul_nonneg_right h7 Q.P.r0)
          rw [mul_sub, mul_sub, Q.P.dE] at h8
          linarith
        · simp only [hh, ite_true] at h6 ⊢
          linarith
    omega

theorem f'pos (C3 : ∃ l, ρ l < 1 ∧ Ub α ρ D E t l ≤ f' + ρ l * v') : 1 ≤ f' := by
  by_contra h
  have hf : f' = 0 := by omega
  obtain ⟨o, h1, h2, _⟩ := exists_count one_pos (t - D)
  have h3 := Q.O3 H (o := o) (fun h => by linarith [h1 h]) (by linarith) (by omega)
  obtain ⟨l, h4, h5⟩ := C3
  have h6 := H.H.C.le_ub (H.hs.trans Q.st) l
  have hE := H.H.C.E1
  have h7 : D / E ≤ D := div_le_self H.H.C.D0.le hE.le
  have h8 : ρ l * (v' : ℝ) ≤ 1 * v' := mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg _)
  rw [hf] at h5
  push_cast at h5
  linarith [Q.Dt]

/-- **Lemma M at a state with `r = 1`.** -/
theorem LM (hr : r = 1) (INQ : ∀ l, (f' : ℝ) - 1 + ρ l * v' ≤ Ub α ρ D E t l)
    (C3 : ∃ l, ρ l < 1 ∧ Ub α ρ D E t l ≤ f' + ρ l * v') : GoodAt (W α ρ) N := by
  have C := H.H.C
  have hD1 := C.D1
  have hDt := Q.Dt
  have hdD : D / E < D := by rw [div_lt_iff₀ C.E0]; nlinarith [C.E1, C.D0]
  have M : MH α ρ D t i₀ (RU α ρ D E r t (Sd S i₀ fl)) (fun l => cont (Sd S i₀ fl) l (m l)) f' v' :=
    { a0 := C.a0, r0 := C.r0, r1 := C.r1
      hU := fun l => ru_ge Q.P (Q.rv H) Q.Dt l
      pi := H.pi
      f1 := Q.f'pos H C3
      own := Q.own H
      own' := Q.own' H
      acc := Q.acc H
      kind := by
        intro p hp
        have h1 := Q.levl hp
        simp only [rst, Sd_side, Sd_hold, dropH_ne hp] at h1
        cases hf : fl p
        · have hpp : ρ p < 1 := lt_of_le_of_ne (hr ▸ (Q.hfr p).1 hf) (C.r1 p)
          simp only [hf, pr_false, Bool.false_eq_true, ite_false, one_mul] at h1
          cases hh : S.hold p
          · simp only [hh, Bool.false_eq_true, ite_false, zero_add] at h1
            have h2 : 0 < m p := by
              by_contra h0
              rw [show m p = 0 by omega] at h1
              have := h1.2; push_cast at this; linarith
            left
            refine ⟨hpp, by simp [cont, dropH_ne hp, hh], by simpa [cont, hf] using h2, by simp [cont, hf], ?_⟩
            simp [cont, hf]; linarith [h1.1 h2]
          · simp only [hh, ite_true] at h1
            rcases Nat.eq_zero_or_pos (m p) with h2 | h2
            · right; right; left
              refine ⟨by simp [cont, dropH_ne hp, hh], by simp [cont, h2], fun h => by linarith, ?_⟩
              simp [cont, hf]; linarith
            · right; right; right
              refine ⟨hpp, by simp [cont, dropH_ne hp, hh], by simpa [cont, hf] using h2, by simp [cont, hf], ?_, ?_⟩
              · simp [cont, hf]; linarith [h1.1 h2]
              · intro h3
                have h4 : f' ≤ m p := by simpa [cont, hf] using h3
                exact (Q.O3 H h1.1 h1.2 h4).trans hdD
        · have hpp : 1 < ρ p := lt_of_le_of_ne (Q.frich hf) (C.r1 p).symm
          simp only [hf, hr, pr_true, ite_true, one_mul] at h1
          cases hh : S.hold p
          · simp only [hh, Bool.false_eq_true, ite_false] at h1
            right; left
            refine ⟨hpp, by simp [cont, dropH_ne hp, hh], by simp [cont, hf], ?_⟩
            simp only [cont, Sd_side, hf, ite_true, Matrix.cons_val]
            rcases Nat.eq_zero_or_pos (m p) with h2 | h2
            · rw [h2]; push_cast; linarith
            · linarith [h1.1 h2]
          · simp only [hh, ite_true] at h1
            right; right; left
            refine ⟨by simp [cont, dropH_ne hp, hh], by simp [cont, hf], fun _ => C.hold_r hh, ?_⟩
            simp only [cont, Sd_side, hf, ite_true, Matrix.cons_val]
            rcases Nat.eq_zero_or_pos (m p) with h2 | h2
            · rw [h2]; push_cast; linarith
            · linarith [h1.1 h2]
      INQ := fun l => (INQ l).trans (Q.ub_ru H l)
      C3 := by
        obtain ⟨l, h1, h2⟩ := C3
        exact ⟨l, h1, by rw [Q.ru_poor H h1]; exact h2⟩
      nob := ⟨l₀, C.ne.symm, by simp [cont, Q.hfl.1 l₀ C.sl]⟩ }
  exact M.good (Q.tot H)

end Pst

end EFX.Clock
