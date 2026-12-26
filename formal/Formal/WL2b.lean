import Formal.WL2

/-!
# The case WL2, the path (paper: Section "The last case", the path)

The path `θ ≥ 0` : the price of c is `rr E θ = max 1 (E - θ)`, the level is `tt E s θ = s + max 0 (θ - (E - 1))`.
`Stc`, `Dyn` : a state at the point `θ` in which some poor agent objects to the rest or is indifferent.
`core` : the last such state gives a solution. `WLH.good` : the case WL2 is solved.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E s t r θ θ' : ℝ} {S : World n} {i₀ l₀ : Fin n} {N : Fin 3 → ℕ}
  {k m : Fin n → ℕ} {f v f' v' : ℕ} {j₀ : Fin n} {fl : Fin n → Bool}

/-! ## The path -/

/-- The price of c on the path. -/
noncomputable def rr (E θ : ℝ) : ℝ := max 1 (E - θ)

/-- The level on the path. -/
noncomputable def tt (E s θ : ℝ) : ℝ := s + max 0 (θ - (E - 1))

theorem cont_rr (E : ℝ) : Continuous (rr E) := continuous_const.max (continuous_const.sub continuous_id)

theorem cont_tt (E s : ℝ) : Continuous (tt E s) := by unfold tt; fun_prop

theorem rr_anti (h : θ ≤ θ') : rr E θ' ≤ rr E θ := max_le_max le_rfl (by linarith)

theorem tt_mono (h : θ ≤ θ') : tt E s θ ≤ tt E s θ' := by
  have := max_le_max (le_refl (0 : ℝ)) (show θ - (E - 1) ≤ θ' - (E - 1) by linarith)
  unfold tt; linarith

theorem rr_one (E θ : ℝ) : 1 ≤ rr E θ := le_max_left _ _

theorem le_tt (E s θ : ℝ) : s ≤ tt E s θ := by
  have := le_max_left (0 : ℝ) (θ - (E - 1))
  unfold tt; linarith

theorem rr_split (E θ : ℝ) : rr E θ = 1 ∨ θ < E - 1 := by
  by_cases h : θ < E - 1
  · exact Or.inr h
  · left; exact max_eq_left (by linarith)

theorem tt_const (h : θ ≤ E - 1) : tt E s θ = s := by
  unfold tt; rw [max_eq_left (by linarith)]; ring

/-! ## States on the path -/

/-- The part of a state that does not depend on the point of the path. -/
structure Stc (ρ : Fin n → ℝ) (S : World n) (i₀ : Fin n) (N : Fin 3 → ℕ) (k : Fin n → ℕ) (fl : Fin n → Bool)
    (m : Fin n → ℕ) (f' v' : ℕ) : Prop where
  hfl : Fl ρ (Sd S i₀ S.side) fl
  m0 : m i₀ = 0
  ge : ∀ l, S.side l = true → k l ≤ m l
  hb : cnt univ fl false m + f' = N 1
  hc : cnt univ fl true m + v' = N 2
  v1 : 1 ≤ v'

/-- The state fits the point `θ` of the path, and some poor agent objects to the rest or is indifferent. -/
def Dyn (α ρ : Fin n → ℝ) (D E s : ℝ) (S : World n) (i₀ : Fin n) (fl : Fin n → Bool) (m : Fin n → ℕ) (f' v' : ℕ)
    (θ : ℝ) : Prop :=
  0 ≤ θ ∧ Fr ρ (rr E θ) fl ∧ Lev (univ.erase i₀) (rst D E (rr E θ) (Sd S i₀ fl)) fl (rr E θ) (tt E s θ) m ∧
    ∃ l, ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l ≤ f' + ρ l * ((v' : ℝ) - 1)

theorem isClosed_imp (p : Prop) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {θ | p → f θ ≤ g θ} := by
  by_cases hp : p
  · simpa [hp] using isClosed_le hf hg
  · simp [hp]

theorem cont_rst (D E : ℝ) (S : World n) (l : Fin n) : Continuous fun θ => rst D E (rr E θ) S l := by
  unfold rst
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub ((cont_rr E).mul continuous_const)
  · exact continuous_const

theorem cont_pr (E : ℝ) (c : Bool) : Continuous fun θ => pr (rr E θ) c := by
  cases c
  · simpa using continuous_const
  · simpa using cont_rr E

theorem cont_Ub (α ρ : Fin n → ℝ) (D E s : ℝ) (l : Fin n) : Continuous fun θ => Ub α ρ D E (tt E s θ) l := by
  unfold Ub; exact (continuous_const.mul (cont_tt E s)).add continuous_const

theorem isClosed_dyn : IsClosed {θ | Dyn α ρ D E s S i₀ fl m f' v' θ} := by
  have h1 : {θ | Dyn α ρ D E s S i₀ fl m f' v' θ} = ({θ | 0 ≤ θ} ∩ (rr E) ⁻¹' {r | Fr ρ r fl}) ∩
      ((⋂ l, ({θ | (l ∈ univ.erase i₀ ∧ 0 < m l) →
          rst D E (rr E θ) (Sd S i₀ fl) l + pr (rr E θ) (fl l) * ((m l : ℝ) - 1) ≤ tt E s θ} ∩
        {θ | l ∈ univ.erase i₀ → tt E s θ ≤ rst D E (rr E θ) (Sd S i₀ fl) l + pr (rr E θ) (fl l) * m l})) ∩
      ⋃ l, {θ | ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l ≤ f' + ρ l * ((v' : ℝ) - 1)}) := by
    ext θ
    simp only [Dyn, Lev, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨⟨a, b⟩, fun l => ⟨fun h => (c l h.1).1 h.2, fun h => (c l h).2⟩, d⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨a, b, fun l hl => ⟨fun h => (c l).1 ⟨hl, h⟩, (c l).2 hl⟩, d⟩
  rw [h1]
  refine ((isClosed_le continuous_const continuous_id).inter ((isClosed_fr fl).preimage (cont_rr E))).inter
    ((isClosed_iInter fun l => (isClosed_imp _ ((cont_rst D E _ l).add ((cont_pr E _).mul continuous_const))
      (cont_tt E s)).inter (isClosed_imp _ (cont_tt E s) ((cont_rst D E _ l).add ((cont_pr E _).mul continuous_const)))).inter
      (isClosed_iUnion_of_finite fun l => ?_))
  by_cases hl : ρ l < 1
  · simpa [hl] using isClosed_le (cont_Ub α ρ D E s l) continuous_const
  · simp [hl]

theorem sum_cnt (fl : Fin n → Bool) (m : Fin n → ℕ) : cnt univ fl false m + cnt univ fl true m = ∑ l, m l := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by cases fl l <;> simp

theorem finite_stc : {q : (Fin n → Bool) × (Fin n → ℕ) × ℕ × ℕ |
    Stc ρ S i₀ N k q.1 q.2.1 q.2.2.1 q.2.2.2}.Finite := by
  refine Set.Finite.subset (Set.finite_univ.prod ((Set.finite_Iic (fun _ => N 1 + N 2)).prod
    ((Set.finite_Iic (N 1)).prod (Set.finite_Iic (N 2))))) ?_
  rintro ⟨fl, m, f', v'⟩ h
  have h1 := h.hb; have h2 := h.hc
  have h3 := sum_cnt fl m
  simp only at h1 h2
  refine ⟨trivial, fun l => ?_, ?_, ?_⟩
  · have h4 : m l ≤ ∑ l, m l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    show m l ≤ N 1 + N 2
    omega
  · show f' ≤ N 1; omega
  · show v' ≤ N 2; omega

/-! ## Progress -/

open Classical in
/-- Progress of a state: agents that buy c, and goods given to agents that keep them. -/
noncomputable def prog (ρ : Fin n → ℝ) (fl : Fin n → Bool) (m : Fin n → ℕ) : ℕ :=
  ∑ l, ((if fl l = true then 1 else 0) + (if 1 < ρ l ∧ fl l = false then 0 else m l))

theorem prog_le (h : Stc ρ S i₀ N k fl m f' v') : prog ρ fl m ≤ n + N 1 + N 2 := by
  classical
  have h1 := h.hb; have h2 := h.hc
  have h3 := sum_cnt fl m
  have h4 : prog ρ fl m ≤ ∑ l : Fin n, (1 + m l) := by
    unfold prog
    refine Finset.sum_le_sum fun l _ => Nat.add_le_add ?_ ?_ <;> split_ifs <;> omega
  rw [Finset.sum_add_distrib] at h4
  simp at h4
  omega

theorem prog_deal {p : Fin n} (hp : fl p = true ∨ ρ p < 1) :
    prog ρ fl m < prog ρ fl (Function.update m p (m p + 1)) := by
  classical
  unfold prog
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
  · by_cases hl : l = p
    · subst hl; rw [Function.update_self]; split_ifs <;> omega
    · rw [Function.update_of_ne hl]
  · have : ¬ (1 < ρ p ∧ fl p = false) := by
      rintro ⟨h1, h2⟩
      rcases hp with h | h
      · rw [h2] at h; exact absurd h (by simp)
      · linarith
    simp only [this, ite_false, Function.update_self]; omega

theorem prog_switch {j : Fin n} (h1 : fl j = false) (h2 : 1 < ρ j) (x : ℕ) :
    prog ρ fl m < prog ρ (Function.update fl j true) (Function.update m j x) := by
  classical
  unfold prog
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · by_cases hl : l = j
    · subst hl; simp [h1, h2]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  · simp only [h1, h2, Function.update_self]; simp

theorem cnt_sw (fl : Fin n → Bool) (β c : Bool) (m : Fin n → ℕ) (j : Fin n) (x : ℕ) :
    cnt univ (Function.update fl j c) β (Function.update m j x) =
      cnt (univ.erase j) fl β m + if c = β then x else 0 := by
  rw [cnt_univ_erase _ _ _ j, Function.update_self, Function.update_self]
  congr 1
  unfold cnt
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), Function.update_of_ne (Finset.ne_of_mem_erase hl)]

namespace WLH

variable (H : WLH α ρ D E s S i₀ l₀ N k f v j₀)
include H

theorem rp (θ : ℝ) (hθ : 0 ≤ θ) : RP D E (rr E θ) :=
  ⟨rr_one E θ, max_le H.H.C.E1.le (by linarith), H.H.C.ED.le⟩

theorem pst (hsD : D ≤ s) (hθ : 0 ≤ θ) (hS : Stc ρ S i₀ N k fl m f' v') (hfr : Fr ρ (rr E θ) fl)
    (hlev : Lev (univ.erase i₀) (rst D E (rr E θ) (Sd S i₀ fl)) fl (rr E θ) (tt E s θ) m) :
    Pst ρ D E s S i₀ N k (rr E θ) (tt E s θ) fl m f' v' :=
  ⟨H.rp θ hθ, le_tt E s θ, hsD.trans (le_tt E s θ), hS.hfl, hfr, hlev, hS.m0, hS.ge, hS.hb, hS.hc⟩

/-- There is a last point of the path with a state. -/
theorem exists_max : ∃ θ, (∃ fl m f' v', Stc ρ S i₀ N k fl m f' v' ∧ Dyn α ρ D E s S i₀ fl m f' v' θ) ∧
    ∀ θ', (∃ fl m f' v', Stc ρ S i₀ N k fl m f' v' ∧ Dyn α ρ D E s S i₀ fl m f' v' θ') → θ' ≤ θ := by
  have C := H.H.C
  let F := {q : (Fin n → Bool) × (Fin n → ℕ) × ℕ × ℕ | Stc ρ S i₀ N k q.1 q.2.1 q.2.2.1 q.2.2.2}
  let Θ : Set ℝ := ⋃ q ∈ F, {θ | Dyn α ρ D E s S i₀ q.1 q.2.1 q.2.2.1 q.2.2.2 θ}
  have hcl : IsClosed Θ := finite_stc.isClosed_biUnion fun q _ => isClosed_dyn
  have hmem : ∀ θ, θ ∈ Θ ↔ ∃ fl m f' v', Stc ρ S i₀ N k fl m f' v' ∧ Dyn α ρ D E s S i₀ fl m f' v' θ := by
    intro θ
    simp only [Θ, F, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Prod.exists]
  have hsub : Θ ⊆ Set.Icc 0 (N 1 + N 2 + E) := by
    intro θ hθ
    obtain ⟨fl, m, f', v', h1, h2, _, _, l, h3, h4⟩ := (hmem θ).mp hθ
    refine ⟨h2, ?_⟩
    have h5 := C.le_ub (H.hs.trans (le_tt E s θ)) l
    have h6 : (f' : ℝ) ≤ N 1 := by exact_mod_cast (show f' ≤ N 1 by have := h1.hb; omega)
    have h7 : (v' : ℝ) ≤ N 2 := by exact_mod_cast (show v' ≤ N 2 by have := h1.hc; omega)
    have h8 : (1 : ℝ) ≤ v' := by exact_mod_cast h1.v1
    have h9 : ρ l * ((v' : ℝ) - 1) ≤ 1 * ((v' : ℝ) - 1) := mul_le_mul_of_nonneg_right h3.le (by linarith)
    have h10 : s + (θ - (E - 1)) ≤ tt E s θ := by
      have := le_max_right (0 : ℝ) (θ - (E - 1))
      unfold tt; linarith
    linarith [H.hs]
  have hne : Θ.Nonempty := by
    refine ⟨0, (hmem 0).mpr ⟨S.side, Function.update k i₀ 0, f, v, ?_, le_rfl, ?_, ?_, ?_⟩⟩
    · refine ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, by simp, fun l hl => ?_, ?_, ?_, H.v1⟩
      · have : l ≠ i₀ := by rintro rfl; rw [C.si] at hl; exact absurd hl (by simp)
        rw [Function.update_of_ne this]
      · have h3 := H.hf
        rw [cnt_univ_erase _ _ _ i₀, C.si] at h3
        rw [cnt_upd, C.si]; simp only [ite_true] at h3 ⊢; omega
      · have h3 := H.hv
        rw [cnt_univ_erase _ _ _ i₀, C.si] at h3
        rw [cnt_upd, C.si]; simp at h3 ⊢; omega
    · have : rr E 0 = E := by unfold rr; rw [sub_zero]; exact max_eq_right C.E1.le
      rw [this]
      exact fun l => ⟨fun h => (C.bs l h).le, fun h => (C.cs l h).le⟩
    · have h1 : rr E 0 = E := by unfold rr; rw [sub_zero]; exact max_eq_right C.E1.le
      rw [h1, tt_const (by linarith [C.E1])]
      intro l hl
      have hl' := Finset.ne_of_mem_erase hl
      rw [H.H.rst_sta hl', Function.update_of_ne hl']
      exact H.hk l (Finset.mem_univ _)
    · obtain ⟨l, h1, h2⟩ := H.W3
      exact ⟨l, h1, by rw [tt_const (by linarith [C.E1])]; exact h2.le⟩
  obtain ⟨θ, h1, h2⟩ := (isCompact_Icc.of_isClosed_subset hcl hsub).exists_isGreatest hne
  exact ⟨θ, (hmem θ).mp h1, fun θ' h => h2 ((hmem θ').mpr h)⟩

/-- **WL2 at a level `s ≥ D` with a buyer of b who values c more.** -/
theorem core (hsD : D ≤ s) {j₁ : Fin n} (hj1 : S.side j₁ = false) (hj2 : 1 < ρ j₁) : GoodAt (W α ρ) N := by
  classical
  by_contra hG
  have C := H.H.C
  obtain ⟨θ, ⟨fl, m, f', v', hS, hDy⟩, hmax⟩ := H.exists_max
  suffices key : ∀ c fl m f' v', Stc ρ S i₀ N k fl m f' v' → Dyn α ρ D E s S i₀ fl m f' v' θ →
      (n + N 1 + N 2) - prog ρ fl m = c → False from key _ fl m f' v' hS hDy rfl
  clear hS hDy
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  clear fl m f' v'
  intro fl m f' v' hS hDy hc
  obtain ⟨hθ, hfr, hlev, C3⟩ := hDy
  have Q := H.pst hsD hθ hS hfr hlev
  have hC3 : ∃ l, ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l ≤ f' + ρ l * (v' : ℝ) := by
    obtain ⟨l, h1, h2⟩ := C3
    exact ⟨l, h1, by linarith [mul_sub (ρ l) (v' : ℝ) 1, C.r0 l]⟩
  -- no state with more progress
  have next : ∀ fl₂ m₂ f₂ v₂, Stc ρ S i₀ N k fl₂ m₂ f₂ v₂ → Fr ρ (rr E θ) fl₂ →
      Lev (univ.erase i₀) (rst D E (rr E θ) (Sd S i₀ fl₂)) fl₂ (rr E θ) (tt E s θ) m₂ →
      prog ρ fl m < prog ρ fl₂ m₂ → ∀ l, ρ l < 1 → (f₂ : ℝ) + ρ l * ((v₂ : ℝ) - 1) ≤ Ub α ρ D E (tt E s θ) l := by
    intro fl₂ m₂ f₂ v₂ h1 h2 h3 h4 l hl
    by_contra h5
    push Not at h5
    have h6 := prog_le h1
    exact ih _ (by omega) fl₂ m₂ f₂ v₂ h1 ⟨hθ, h2, h3, l, hl, h5.le⟩ rfl
  have ht0 := H.H.C.le_ub (H.hs.trans (le_tt E s θ))
  -- 1. nobody objects
  by_cases hobj : ∃ l, ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l < f' + ρ l * ((v' : ℝ) - 1)
  swap
  · push Not at hobj
    obtain ⟨κ, hκ, h1⟩ := hC3
    exact hG (Q.T1 H hκ h1 hobj)
  -- 2. a flexible agent changes to c
  by_cases hsw : ∃ j, fl j = false ∧ 1 < ρ j ∧ ρ j = rr E θ
  · obtain ⟨j, hfj, hj, hjr⟩ := hsw
    have hsj := Q.side_b hfj
    have hhj := H.flex_hold hsj hj
    have hji : j ≠ i₀ := by rintro rfl; linarith [H.pi]
    obtain ⟨x, hx1, hx2, _⟩ := exists_count Q.P.r0 (tt E s θ - D)
    have hfl₂ : Fl ρ (Sd S i₀ S.side) (Function.update fl j true) := by
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · by_cases h : l = j
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]; exact hS.hfl.1 l hl
      · by_cases h : l = j
        · right; rw [h, Sd_hold, dropH_ne hji]; exact ⟨hj, hhj⟩
        · rw [Function.update_of_ne h] at hl; exact hS.hfl.2 l hl
    have hfr₂ : Fr ρ (rr E θ) (Function.update fl j true) := by
      intro l
      by_cases h : l = j
      · rw [h, Function.update_self]; exact ⟨fun h => absurd h (by simp), fun _ => hjr.ge⟩
      · rw [Function.update_of_ne h]; exact hfr l
    have hlev₂ : Lev (univ.erase i₀) (rst D E (rr E θ) (Sd S i₀ (Function.update fl j true)))
        (Function.update fl j true) (rr E θ) (tt E s θ) (Function.update m j x) := by
      intro l hl
      by_cases h : l = j
      · have h2 : rst D E (rr E θ) (Sd S i₀ (Function.update fl j true)) j = D := by
          unfold rst; rw [Sd_hold, dropH_ne hji, hhj]; simp
        rw [h, h2, Function.update_self, Function.update_self, pr_true]
        exact ⟨fun h => by linarith [hx1 h], by linarith⟩
      · have h2 : rst D E (rr E θ) (Sd S i₀ (Function.update fl j true)) l = rst D E (rr E θ) (Sd S i₀ fl) l := by
          unfold rst; rw [Sd_hold, Sd_side, Sd_side, Function.update_of_ne h, Sd_hold]
        rw [h2, Function.update_of_ne h, Function.update_of_ne h]
        exact hlev l hl
    have h0₂ : Function.update m j x i₀ = 0 := by rw [Function.update_of_ne hji.symm]; exact hS.m0
    have hge₂ : ∀ l, S.side l = true → k l ≤ Function.update m j x l := by
      intro l hl
      have : l ≠ j := by rintro rfl; rw [hsj] at hl; exact absurd hl (by simp)
      rw [Function.update_of_ne this]; exact hS.ge l hl
    have hb₂ : cnt univ (Function.update fl j true) false (Function.update m j x) + m j = cnt univ fl false m := by
      rw [cnt_sw, cnt_univ_erase fl false m j, hfj]; simp
    have hc₂ : cnt univ (Function.update fl j true) true (Function.update m j x) = cnt univ fl true m + x := by
      rw [cnt_sw, cnt_univ_erase fl true m j, hfj]; simp
    have hmj : tt E s θ ≤ D + m j := by
      have := (Q.levl hji).2
      rwa [hfj, pr_false, one_mul, show rst D E (rr E θ) (Sd S i₀ fl) j = D by
        unfold rst; rw [Sd_hold, dropH_ne hji, hhj]; simp] at this
    have C3₂ : ∃ l, ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l ≤ (f' + m j : ℕ) + ρ l * ((v' : ℝ) - x) := by
      obtain ⟨l, h1, h2⟩ := C3
      refine ⟨l, h1, ?_⟩
      have hm0 : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
      have h3 : ρ l * ((x : ℝ) - 1) ≤ m j := by
        rcases Nat.eq_zero_or_pos x with h | h
        · rw [h]; push_cast; linarith [C.r0 l]
        · have h4 : (1 : ℝ) ≤ x := by exact_mod_cast h
          have h5 := hx1 h
          have h6 : ρ l * ((x : ℝ) - 1) ≤ rr E θ * ((x : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right (h1.le.trans (rr_one E θ)) (by linarith)
          linarith
      push_cast
      linarith [mul_sub (ρ l) (v' : ℝ) 1, mul_sub (ρ l) (x : ℝ) 1, mul_sub (ρ l) (v' : ℝ) x]
    have h1 := hS.hb; have h2 := hS.hc; have h3 := hS.v1
    by_cases hxv : x < v'
    · have hS₂ : Stc ρ S i₀ N k (Function.update fl j true) (Function.update m j x) (f' + m j) (v' - x) :=
        ⟨hfl₂, h0₂, hge₂, by omega, by omega, by omega⟩
      obtain ⟨κ, h4, h5⟩ := C3₂
      exact hG ((H.pst hsD hθ hS₂ hfr₂ hlev₂).T1 H h4 (by rw [Nat.cast_sub hxv.le]; exact h5)
        (next _ _ _ _ hS₂ hfr₂ hlev₂ (prog_switch hfj hj x)))
    · refine hG (H.FL hsD Q.P Q.Dt hfl₂ hfr₂ hlev₂ h0₂ (f' := f' + m j) (by omega) ?_ (by omega))
      obtain ⟨κ, h4, h5⟩ := C3₂
      have h6 : (v' : ℝ) ≤ x := by exact_mod_cast not_lt.mp hxv
      have h7 := mul_nonneg (C.r0 κ) (sub_nonneg.mpr h6)
      linarith [ht0 κ, mul_sub (ρ κ) (v' : ℝ) x, mul_sub (ρ κ) (x : ℝ) v']
  -- 3. a good c is due
  by_cases hcd : ∃ p, p ≠ i₀ ∧ fl p = true ∧ tt E s θ = rst D E (rr E θ) (Sd S i₀ fl) p + rr E θ * m p
  · obtain ⟨p, hp, hfp, hpt⟩ := hcd
    have hlev₂ := lev_update Q.P.r0 (p := p) (by rw [hfp, pr_true]; exact hpt) hlev
    have hb₂ := cnt_update (fl := fl) (k := m) (Finset.mem_univ p) false 1
    have hc₂ := cnt_update (fl := fl) (k := m) (Finset.mem_univ p) true 1
    rw [hfp] at hb₂ hc₂
    simp only [ite_true, Bool.true_eq_false, ite_false, add_zero] at hb₂ hc₂
    have h0₂ : Function.update m p (m p + 1) i₀ = 0 := by rw [Function.update_of_ne hp.symm]; exact hS.m0
    have hge₂ : ∀ l, S.side l = true → k l ≤ Function.update m p (m p + 1) l := by
      intro l hl
      by_cases h : l = p
      · rw [h, Function.update_self]; have := hS.ge p (h ▸ hl); omega
      · rw [Function.update_of_ne h]; exact hS.ge l hl
    have h1 := hS.hb; have h2 := hS.hc; have h3 := hS.v1
    by_cases hv2 : 2 ≤ v'
    · have hS₂ : Stc ρ S i₀ N k fl (Function.update m p (m p + 1)) f' (v' - 1) :=
        ⟨hS.hfl, h0₂, hge₂, by omega, by omega, by omega⟩
      obtain ⟨κ, h4, h5⟩ := C3
      exact hG ((H.pst hsD hθ hS₂ hfr hlev₂).T1 H h4 (by rw [Nat.cast_sub h3]; push_cast; exact h5)
        (next _ _ _ _ hS₂ hfr hlev₂ (prog_deal (Or.inl hfp))))
    · refine hG (H.FL hsD Q.P Q.Dt hS.hfl hfr hlev₂ h0₂ (f' := f') (by omega) ?_ (by omega))
      obtain ⟨κ, h4, h5⟩ := C3
      have h6 : v' = 1 := by omega
      rw [h6] at h5
      push_cast at h5
      linarith [ht0 κ]
  -- 4. the price is 1 and a good b is due
  by_cases hbd : rr E θ = 1 ∧ ∃ p, p ≠ i₀ ∧ fl p = false ∧ tt E s θ = rst D E (rr E θ) (Sd S i₀ fl) p + m p
  · obtain ⟨hr1, p, hp, hfp, hpt⟩ := hbd
    have hpp : ρ p < 1 := lt_of_le_of_ne (hr1 ▸ (hfr p).1 hfp) (C.r1 p)
    have hf1 := Q.f'pos H hC3
    have hlev₂ := lev_update Q.P.r0 (p := p) (by rw [hfp, pr_false, one_mul]; exact hpt) hlev
    have hb₂ := cnt_update (fl := fl) (k := m) (Finset.mem_univ p) false 1
    have hc₂ := cnt_update (fl := fl) (k := m) (Finset.mem_univ p) true 1
    rw [hfp] at hb₂ hc₂
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at hb₂ hc₂
    have h0₂ : Function.update m p (m p + 1) i₀ = 0 := by rw [Function.update_of_ne hp.symm]; exact hS.m0
    have hge₂ : ∀ l, S.side l = true → k l ≤ Function.update m p (m p + 1) l := by
      intro l hl
      have : l ≠ p := by rintro rfl; rw [Q.side_b hfp] at hl; exact absurd hl (by simp)
      rw [Function.update_of_ne this]; exact hS.ge l hl
    have h1 := hS.hb; have h2 := hS.hc
    have hS₂ : Stc ρ S i₀ N k fl (Function.update m p (m p + 1)) (f' - 1) v' :=
      ⟨hS.hfl, h0₂, hge₂, by omega, by omega, hS.v1⟩
    have hcast : ((f' - 1 : ℕ) : ℝ) = (f' : ℝ) - 1 := by rw [Nat.cast_sub hf1]; simp
    have hno := next _ _ _ _ hS₂ hfr hlev₂ (prog_deal (Or.inr hpp))
    by_cases hC : ∃ l, ρ l < 1 ∧ Ub α ρ D E (tt E s θ) l ≤ (f' - 1 : ℕ) + ρ l * (v' : ℝ)
    · obtain ⟨κ, h4, h5⟩ := hC
      exact hG ((H.pst hsD hθ hS₂ hfr hlev₂).T1 H h4 h5 hno)
    · push Not at hC
      rw [hcast] at hC
      refine hG (Q.LM H hr1 (H.inq Q.st ?_ hC) hC3)
      have hle := Q.vle H
      rcases (le_tt E s θ).eq_or_lt with h4 | h4
      · by_cases h5 : v' = v
        · exact Or.inr ⟨h5, h4.symm⟩
        · left; omega
      · left
        have hf1 : fl j₁ = true := by
          by_contra h5
          have := (hfr j₁).1 (by simpa using h5)
          rw [hr1] at this; linarith
        have hji : j₁ ≠ i₀ := by rintro rfl; linarith [H.pi]
        refine Q.vlt H hj1 hf1 (Nat.pos_of_ne_zero fun h5 => ?_)
        have h6 := (Q.levl hji).2
        rw [h5, show rst D E (rr E θ) (Sd S i₀ fl) j₁ = D by
          unfold rst; rw [Sd_hold, dropH_ne hji, H.flex_hold hj1 hj2]; simp] at h6
        push_cast at h6
        linarith
  -- 5. nothing is due: the path goes on
  push Not at hsw hcd hbd
  have hinv : ∀ᶠ θ' in 𝓝[>] θ, Dyn α ρ D E s S i₀ fl m f' v' θ' := by
    have hgt : ∀ᶠ θ' in 𝓝[>] θ, θ < θ' := self_mem_nhdsWithin
    have hopen : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f θ < g θ → ∀ᶠ θ' in 𝓝[>] θ, f θ' < g θ' :=
      fun hf hg h => mem_nhdsWithin_of_mem_nhds ((isOpen_lt hf hg).mem_nhds h)
    have e1 : ∀ᶠ θ' in 𝓝[>] θ, ∀ l, 1 < ρ l ∧ fl l = false → ρ l < rr E θ' := by
      rw [Filter.eventually_all]
      intro l
      by_cases h : 1 < ρ l ∧ fl l = false
      · have h1 : ρ l < rr E θ := lt_of_le_of_ne ((hfr l).1 h.2) (hsw l h.2 h.1)
        exact (hopen continuous_const (cont_rr E) h1).mono fun _ h2 _ => h2
      · exact Filter.Eventually.of_forall fun _ h2 => absurd h2 h
    have e2 : ∀ᶠ θ' in 𝓝[>] θ, ∀ l, l ∈ univ.erase i₀ →
        tt E s θ' ≤ rst D E (rr E θ') (Sd S i₀ fl) l + pr (rr E θ') (fl l) * m l := by
      rw [Filter.eventually_all]
      intro l
      by_cases hl : l ∈ univ.erase i₀
      swap
      · exact Filter.Eventually.of_forall fun _ h2 => absurd h2 hl
      have hl' := Finset.ne_of_mem_erase hl
      have h1 := (hlev l hl).2
      have hcts := (cont_rst D E (Sd S i₀ fl) l).add ((cont_pr E (fl l)).mul (continuous_const (y := (m l : ℝ))))
      cases hfll : fl l
      · rcases rr_split E θ with hr | hr
        · have h2 := hbd hr l hl' hfll
          rw [hfll, pr_false, one_mul] at h1
          refine (hopen (cont_tt E s) hcts (by
            show tt E s θ < rst D E (rr E θ) (Sd S i₀ fl) l + pr (rr E θ) (fl l) * m l
            rw [hfll, pr_false, one_mul]; exact lt_of_le_of_ne h1 h2)).mono fun θ' h3 _ => ?_
          have h4 : tt E s θ' < rst D E (rr E θ') (Sd S i₀ fl) l + pr (rr E θ') (fl l) * m l := h3
          rw [hfll] at h4; exact h4.le
        · refine (hopen continuous_id continuous_const hr).mono fun θ' h3 _ => ?_
          have h4 : θ' < E - 1 := h3
          have h5 : rst D E (rr E θ') (Sd S i₀ fl) l = rst D E (rr E θ) (Sd S i₀ fl) l := by
            unfold rst; rw [Sd_side, hfll]; simp
          rw [h5, show tt E s θ' = tt E s θ from (tt_const h4.le).trans (tt_const hr.le).symm]
          rw [hfll, pr_false] at h1
          exact h1
      · have h2 := hcd l hl' hfll
        rw [hfll, pr_true] at h1
        refine (hopen (cont_tt E s) hcts (by
          show tt E s θ < rst D E (rr E θ) (Sd S i₀ fl) l + pr (rr E θ) (fl l) * m l
          rw [hfll, pr_true]; exact lt_of_le_of_ne h1 h2)).mono fun θ' h3 _ => ?_
        have h4 : tt E s θ' < rst D E (rr E θ') (Sd S i₀ fl) l + pr (rr E θ') (fl l) * m l := h3
        rw [hfll] at h4; exact h4.le
    obtain ⟨l₁, hl1, hl2⟩ := hobj
    have e3 := hopen (cont_Ub α ρ D E s l₁) (continuous_const (y := (f' : ℝ) + ρ l₁ * ((v' : ℝ) - 1))) hl2
    filter_upwards [hgt, e1, e2, e3] with θ' h1 h2 h3 h4
    have hra := rr_anti (E := E) h1.le
    have hta := tt_mono (E := E) (s := s) h1.le
    refine ⟨hθ.trans h1.le, fun l => ⟨fun h5 => ?_, fun h5 => hra.trans ((hfr l).2 h5)⟩, fun l hl => ⟨fun h5 => ?_, h3 l hl⟩,
      l₁, hl1, h4.le⟩
    · by_cases h6 : ρ l < 1
      · exact h6.le.trans (rr_one E θ')
      · exact (h2 l ⟨H.rich h6, h5⟩).le
    · have h6 := (hlev l hl).1 h5
      have h7 : (1 : ℝ) ≤ m l := by exact_mod_cast h5
      have h8 : rr E θ' * ((m l : ℝ) - 1) ≤ rr E θ * ((m l : ℝ) - 1) := mul_le_mul_of_nonneg_right hra (by linarith)
      have hDt := Q.Dt
      cases hfll : fl l
      · have h9 : rst D E (rr E θ') (Sd S i₀ fl) l = rst D E (rr E θ) (Sd S i₀ fl) l := by
          unfold rst; rw [Sd_side, hfll]; simp
        rw [h9]; rw [hfll, pr_false] at h6
        rw [pr_false]; linarith
      · rw [hfll, pr_true] at h6
        rw [pr_true]
        unfold rst at h6 ⊢
        rw [Sd_hold, Sd_side, hfll] at h6 ⊢
        simp only [ite_true] at h6 ⊢
        cases hh : dropH S i₀ l
        · simp only [hh, Bool.false_eq_true, ite_false] at h6 ⊢
          by_cases h10 : 0 ≤ (m l : ℝ) - 1 - D / E
          · have := mul_le_mul_of_nonneg_right hra h10
            linarith [mul_sub (rr E θ') ((m l : ℝ) - 1) (D / E), mul_sub (rr E θ) ((m l : ℝ) - 1) (D / E)]
          · push Not at h10
            have := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (rr_one E θ')) h10.le
            linarith [mul_sub (rr E θ') ((m l : ℝ) - 1) (D / E)]
        · simp only [hh, ite_true] at h6 ⊢
          linarith
  obtain ⟨θ', h1, h2⟩ := (hinv.and self_mem_nhdsWithin).exists
  have h3 := hmax θ' ⟨fl, m, f', v', hS, h1⟩
  have h4 : θ < θ' := h2
  linarith

/-- **The case WL2 is solved.** -/
theorem good : GoodAt (W α ρ) N := by
  by_cases h : s < D ∨ ∀ l, S.side l = false → ρ l < 1
  · exact H.direct h
  · push Not at h
    obtain ⟨h1, j, h2, h3⟩ := h
    exact H.core h1 h2 (H.rich (not_lt.mpr h3))

end WLH

/-- **The exchange events are solved** (generic prices). -/
theorem Ev.good (H : Ev α ρ D E S i₀ l₀ N) : GoodAt (W α ρ) N := H.table fun _ _ _ _ _ h => h.good

end EFX.Clock
