import Formal.WL2a

/-!
# The case WL2 (paper: Section "The last case")

`FL` : all goods c are used and enough goods b are left (by the lemma `flip`).
`direct` : `s < D`, or no buyer of b has `ρ > 1`: Lemma M.
`core` : `s ≥ D`. Along a path the price of c falls from `E` to `1` at the level `s`, then the level rises. The last
state on the path in which some poor agent objects to the rest gives a solution.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E s t r : ℝ} {S : World n} {i₀ l₀ : Fin n} {N : Fin 3 → ℕ} {k m : Fin n → ℕ}
  {f v f' v' : ℕ} {j₀ : Fin n} {fl : Fin n → Bool}

namespace WLH

variable (H : WLH α ρ D E s S i₀ l₀ N k f v j₀)
include H

theorem two_le : 2 ≤ n := by
  have h1 := i₀.isLt; have h2 := l₀.isLt
  have : (i₀ : ℕ) ≠ l₀ := fun h => H.H.C.ne (Fin.ext h)
  omega

/-- All goods c are used and at least `t` goods b are left. -/
theorem FL (hsD : D ≤ s) (P : RP D E r) (Dt : D ≤ t) (hfl : Fl ρ (Sd S i₀ S.side) fl) (hfr : Fr ρ r fl)
    (lev : Lev (univ.erase i₀) (rst D E r (Sd S i₀ fl)) fl r t m) (m0 : m i₀ = 0)
    (hb : cnt univ fl false m + f' = N 1) (hf : t ≤ f') (hc : N 2 ≤ cnt univ fl true m) : GoodAt (W α ρ) N := by
  have C := H.H.C
  have hfi : fl i₀ = false := by
    by_contra h
    have := (hfr i₀).2 (by simpa using h)
    linarith [P.r1, H.pi]
  have ht0 : 0 ≤ t := C.D0.le.trans Dt
  have hcf : ⌈t⌉₊ ≤ f' := Nat.ceil_le.mpr hf
  have h1 := flip H.two_le C.a0 C.r0 P H.H.V0
    (fun l h1 h2 => by
      by_cases hl : l = i₀
      · rw [hl]; exact H.pi.le
      · rw [Sd_hold, dropH_ne hl] at h1
        by_contra h3
        have := H.flex_hold h2 (not_le.mp h3)
        rw [h1] at this; exact absurd this (by simp))
    (fun β => if β then N 2 else N 1)
    (fun t k ht hk h => by
      simp only [ite_true, Bool.false_eq_true, ite_false] at h ⊢
      exact H.H.hQ' t k ht hk h) (k₀ := k)
    (fun l h1 h2 => by
      have hl : l ≠ i₀ := by rintro rfl; rw [Sd_side, C.si] at h1; exact absurd h1 (by simp)
      rw [Sd_hold, dropH_ne hl] at h2
      have h3 := (H.hk l (Finset.mem_univ _)).2
      rw [Sd_side] at h1
      simp only [sta, h1, h2, pr_true, Bool.false_eq_true, ite_false, zero_add] at h3
      rw [div_le_iff₀ C.E0]; linarith)
    (by have := H.hv; have := H.v1; simp only [ite_true, Sd_side]; omega) hfl hfr (k := Function.update m i₀ ⌈t⌉₊)
    (t := t) (fun l _ => by
      by_cases hl : l = i₀
      · subst hl
        have h2 : rst D E r ⟨(Sd S l S.side).hold, fl⟩ l = 0 := by unfold rst; simp [dropH_self, hfi]
        rw [Function.update_self, h2, hfi, pr_false]
        have h3 := Nat.ceil_lt_add_one ht0
        have h4 := Nat.le_ceil t
        exact ⟨fun _ => by linarith, by linarith⟩
      · rw [Function.update_of_ne hl]
        exact lev l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩))
    (by
      rw [cnt_upd, hfi]
      rw [cnt_univ_erase _ _ _ i₀, hfi] at hc
      simpa using hc)
    (by
      rw [cnt_upd, hfi]
      rw [cnt_univ_erase _ _ _ i₀, hfi, m0] at hb
      simp at hb ⊢
      omega)
  rw [H.H.card0] at h1
  convert h1 using 1
  funext g
  fin_cases g <;> rfl

/-- **WL2 when the tokens are bare or no buyer of b has `ρ > 1`.** -/
theorem direct (h : s < D ∨ ∀ l, S.side l = false → ρ l < 1) : GoodAt (W α ρ) N := by
  have C := H.H.C
  have hs0 := H.s0
  have hE := C.E1
  have hD1 := C.D1
  let Y : Fin n → Fin 3 → ℕ := fun l => cont (Sd S i₀ S.side) l (Function.update k i₀ 0 l)
  have hY : ∀ l, l ≠ i₀ → Y l = cont S l (k l) := fun l hl => by
    simp only [Y, Function.update_of_ne hl]
    unfold cont; rw [Sd_side, Sd_hold, dropH_ne hl]
  have hlev := fun l => H.hk l (Finset.mem_univ _)
  have M : MH α ρ D s i₀ (Ub α ρ D E s) Y f v :=
    { a0 := C.a0, r0 := C.r0, r1 := C.r1
      hU := C.le_ub H.hs
      pi := H.pi
      f1 := H.f1
      own := fun l hl => by
        rw [hY l hl, own_value C.E0 C.val, cost_cont]
        have := mul_le_mul_of_nonneg_left (hlev l).2 (zero_le_one.trans (C.lam1 l))
        unfold Ub; linarith
      own' := fun l hl hp => by
        rw [hY l hl, C.value_at C.hi C.u_i ((C.side_of_poor hp).trans C.si.symm), cost_cont]
        have := mul_le_mul_of_nonneg_left (hlev l).2 (zero_le_one.trans (C.lam1 i₀))
        unfold Ub; linarith
      acc := fun l p hp => by
        rw [hY p hp]
        exact acc_level C.P C.E1.le C.ED.le H.hs (hlev p).1 l
      kind := by
        intro p hp
        rw [hY p hp]
        have h1 := hlev p
        simp only [sta] at h1
        cases hs : S.side p
        · simp only [hs, pr_false, one_mul] at h1
          cases hh : S.hold p
          · simp only [hh, Bool.false_eq_true, ite_false, zero_add] at h1
            have hpp : ρ p < 1 := by
              by_contra h2
              have := H.flex_hold hs (H.rich h2)
              rw [hh] at this; exact absurd this (by simp)
            have h2 : 0 < k p := by
              by_contra h0
              rw [show k p = 0 by omega] at h1
              have := h1.2; push_cast at this; linarith
            left
            refine ⟨hpp, by simp [cont, hh], by simpa [cont, hs] using h2, by simp [cont, hs], ?_⟩
            simp [cont, hs]; linarith [h1.1 h2]
          · simp only [hh, ite_true] at h1
            rcases Nat.eq_zero_or_pos (k p) with h2 | h2
            · right; right; left
              refine ⟨by simp [cont, hh], by simp [cont, h2], fun _ => C.hold_r hh, ?_⟩
              simp [cont, hs]; exact hs0
            · right; right; right
              have h3 := h1.1 h2
              have h4 : (1 : ℝ) ≤ k p := by exact_mod_cast h2
              have hpp : ρ p < 1 := by
                rcases h with h | h
                · linarith
                · exact h p hs
              refine ⟨hpp, by simp [cont, hh], by simpa [cont, hs] using h2, by simp [cont, hs], ?_, ?_⟩
              · simp [cont, hs]; linarith
              · intro h5
                have h6 : f ≤ k p := by simpa [cont, hs] using h5
                have hdD : D / E < D := by rw [div_lt_iff₀ C.E0]; nlinarith [C.E1, C.D0]
                refine lt_trans (H.H.X_gen H.hs (k' := Function.update k i₀ (k p)) (fun l _ => ?_) ?_ ?_) hdD
                · by_cases hl : l = i₀
                  · subst hl
                    simp only [Function.update_self, sta, C.hi, C.si, ite_true, pr_false, one_mul]
                    exact h1
                  · rw [Function.update_of_ne hl]; exact hlev l
                · have h7 := H.hf
                  rw [cnt_univ_erase _ _ _ i₀, C.si] at h7
                  rw [cnt_upd, C.si]
                  simp only [ite_true] at h7 ⊢
                  omega
                · have h7 := H.hv
                  rw [cnt_univ_erase _ _ _ i₀, C.si] at h7
                  rw [cnt_upd, C.si]
                  simp at h7 ⊢
                  omega
        · have hpp := C.c1 hs
          simp only [hs, pr_true] at h1
          cases hh : S.hold p
          · simp only [hh, Bool.false_eq_true, ite_false, zero_add] at h1
            right; left
            refine ⟨hpp, by simp [cont, hh], by simp [cont, hs], ?_⟩
            simp only [cont, hs, ite_true, Matrix.cons_val]
            rcases Nat.eq_zero_or_pos (k p) with h2 | h2
            · rw [h2]; push_cast; linarith
            · have h3 := h1.1 h2
              have h4 : (1 : ℝ) ≤ k p := by exact_mod_cast h2
              rcases h4.eq_or_lt with h5 | h5
              · rw [← h5]; linarith
              · have := mul_lt_mul_of_pos_right hE (sub_pos.mpr h5)
                linarith
          · simp only [hh, ite_true] at h1
            right; right; left
            refine ⟨by simp [cont, hh], by simp [cont, hs], fun _ => C.hold_r hh, ?_⟩
            simp only [cont, hs, ite_true, Matrix.cons_val]
            rcases Nat.eq_zero_or_pos (k p) with h2 | h2
            · rw [h2]; push_cast; exact hs0
            · have h3 := h1.1 h2
              have h4 : (1 : ℝ) ≤ k p := by exact_mod_cast h2
              have := mul_le_mul_of_nonneg_right hE.le (sub_nonneg.mpr h4)
              linarith
      INQ := H.np
      C3 := by
        obtain ⟨l, h1, h2⟩ := H.W3
        exact ⟨l, h1, by linarith [mul_sub (ρ l) (v : ℝ) 1, C.r0 l]⟩
      nob := ⟨l₀, C.ne.symm, by rw [hY l₀ C.ne.symm]; simp [cont, C.sl]⟩ }
  refine M.good fun g => ?_
  obtain ⟨h0, h1, h2⟩ := sum_cont (Sd S i₀ S.side) univ (Function.update k i₀ 0)
  have h3 := H.hf; have h4 := H.hv
  have h5 := H.H.card0 (fl := S.side)
  rw [cnt_univ_erase _ _ _ i₀, C.si] at h3 h4
  have h6 : Y i₀ g = 0 := by
    simp only [Y, Function.update_self]
    unfold cont
    rw [Sd_hold, Sd_side, dropH_self, C.si]
    fin_cases g <;> rfl
  rw [h6]
  rw [Sd_side, cnt_upd, C.si] at h1 h2
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h1 h2 h3 h4
  fin_cases g
  · show N 0 + 0 = ∑ l, cont (Sd S i₀ S.side) l (Function.update k i₀ 0 l) 0 + 0; rw [h0, h5]
  · show N 1 + 0 = ∑ l, cont (Sd S i₀ S.side) l (Function.update k i₀ 0 l) 1 + f; rw [h1]; omega
  · show N 2 + 0 = ∑ l, cont (Sd S i₀ S.side) l (Function.update k i₀ 0 l) 2 + v; rw [h2]
    simp at h4 ⊢; omega

/-- The hypothesis (INQ) of Lemma M after a good b that makes all poor agents dissatisfied. -/
theorem inq (hst : s ≤ t) (hv : v' + 1 ≤ v ∨ (v' = v ∧ t = s))
    (h : ∀ l, ρ l < 1 → (f' : ℝ) - 1 + ρ l * v' < Ub α ρ D E t l) (l : Fin n) :
    (f' : ℝ) - 1 + ρ l * v' ≤ Ub α ρ D E t l := by
  by_cases hl : ρ l < 1
  · exact (h l hl).le
  have hl1 := H.rich hl
  obtain ⟨k₀, h1, h2⟩ := H.W3
  have h3 := h k₀ h1
  rw [H.H.C.ub_b (H.H.C.side_of_poor h1)] at h2 h3
  have h4 := H.np l
  have h5 := H.H.C.ub_mono hst l
  rcases hv with hv | ⟨hv, ht⟩
  · have hv' : (v' : ℝ) + 1 ≤ v := by exact_mod_cast hv
    have h6 := mul_nonneg (show 0 ≤ ρ l - ρ k₀ by linarith) (show (0 : ℝ) ≤ v - v' - 1 by linarith)
    linarith [show (ρ l - ρ k₀) * ((v : ℝ) - v' - 1) = ρ l * v - ρ l * v' - ρ l - ρ k₀ * v + ρ k₀ * v' + ρ k₀ by ring,
      mul_sub (ρ k₀) (v : ℝ) 1]
  · subst hv ht
    have h6 : (f' : ℝ) < f + 1 := by linarith [mul_sub (ρ k₀) (v' : ℝ) 1, H.H.C.r0 k₀]
    have h7 : f' ≤ f := by
      have : f' < f + 1 := by exact_mod_cast h6
      omega
    have h8 : (f' : ℝ) ≤ f := by exact_mod_cast h7
    linarith

end WLH

end EFX.Clock
