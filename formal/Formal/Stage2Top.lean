import Formal.Stage2

/-!
# The second regime, conclusion (paper: Section "The second regime")

`stage2` : if P holds at the price `E = F`, the price can be raised until it is compatible or a winner changes its
side between P and Q (`event2`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {F : ℝ} {fs : Fin n → Fst}

theorem isClosed_valid2 (ρ : Fin n → ℝ) (fs : Fin n → Fst) (s : Fin n → Bool) :
    IsClosed {E | Valid2 ρ E fs s} := by
  have h : {E | Valid2 ρ E fs s} = ⋂ l, {E | (s l = true → E ≤ ρ l ∧ fs l ≠ .no) ∧ (s l = false → ρ l ≤ E)} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  rw [h]
  refine isClosed_iInter fun l => ?_
  cases hs : s l
  · have : {E : ℝ | (false = true → E ≤ ρ l ∧ fs l ≠ .no) ∧ (false = false → ρ l ≤ E)} = Set.Ici (ρ l) := by
      ext E; simp
    rw [this]; exact isClosed_Ici
  · by_cases hf : fs l = .no
    · have : {E : ℝ | (true = true → E ≤ ρ l ∧ fs l ≠ .no) ∧ (true = false → ρ l ≤ E)} = ∅ := by
        ext E; simp [hf]
      rw [this]; exact isClosed_empty
    · have : {E : ℝ | (true = true → E ≤ ρ l ∧ fs l ≠ .no) ∧ (true = false → ρ l ≤ E)} = Set.Iic (ρ l) := by
        ext E; simp [hf]
      rw [this]; exact isClosed_Iic

/-- **The second regime always has a solution.** -/
theorem stage2 (S : Setting α ρ F fs) (hρ : ∀ i, 0 ≤ ρ i) (hn : 2 ≤ n) (N : Bool → ℕ) (s0 : Fin n → Bool)
    (h0 : Valid2 ρ F fs s0) (hbad : Bad univ (st2 F fs) s0 F N false) :
    GoodAt (W α ρ) ![∑ l, (fs l).na, N false, ∑ l, (fs l).nc + N true] := by
  classical
  by_contra hG
  have hF := S.one
  have hF0 : 0 < F := by linarith
  have hst : ∀ l ∈ (univ : Finset (Fin n)), 0 ≤ st2 F fs l := fun l _ => by unfold st2; split_ifs <;> linarith
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hno : ∀ E, F ≤ E → ∀ s, Valid2 ρ E fs s → ¬ Compat univ (st2 F fs) s E N :=
    fun E hE s hs hC => hG (good_of_compat2 S hE hρ hs hC)
  let hi : ℝ := F + ∑ l, ρ l
  have hFhi : F ≤ hi := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hρ l)
  have hρhi : ∀ l, ρ l ≤ hi := fun l => by
    have := Finset.single_le_sum (fun i _ => hρ i) (Finset.mem_univ l)
    simp only [hi]; linarith
  let PP : Bool → (Fin n → Bool) → Set ℝ := fun β s =>
    {E | E ∈ Set.Icc F hi ∧ Bad univ (st2 F fs) s E N β} ∩ {E | Valid2 ρ E fs s}
  have hcl : ∀ β s, IsClosed (PP β s) := fun β s =>
    (isClosed_bad hne (fun _ => st2 F fs) (fun _ => continuous_const) s N β F hi hF0).inter (isClosed_valid2 ρ fs s)
  have htri : ∀ E, F ≤ E → ∀ s, Valid2 ρ E fs s →
      Bad univ (st2 F fs) s E N false ∨ Bad univ (st2 F fs) s E N true := fun E hE s hs =>
    (tri (fl := s) hne (hF0.trans_le hE) hst N).resolve_left (hno E hE s hs)
  -- at the upper end nobody buys c
  have hall : Valid2 ρ hi fs (fun _ => false) := fun l => ⟨fun h => by simp at h, fun _ => hρhi l⟩
  have htop : Bad univ (st2 F fs) (fun _ => false) hi N true := by
    rcases htri hi hFhi _ hall with h | h
    · obtain ⟨t, k, _, _, h2⟩ := h
      have : cnt (univ : Finset (Fin n)) (fun _ => false) (!false) k = 0 := by simp [cnt]
      omega
    · exact h
  obtain ⟨E, hE, ⟨s₁, hs₁⟩, s₂, hs₂⟩ := critical_pair (PP false) (PP true) hFhi (hcl false) (hcl true)
    (fun E hE => by
      let s : Fin n → Bool := fun l => decide (E < ρ l)
      have hs : Valid2 ρ E fs s := by
        intro l
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h1 : E < ρ l := by simpa [s] using h
          refine ⟨h1.le, fun hf => ?_⟩
          linarith [(S.no l hf).2, hE.1]
        · have h1 : ¬ E < ρ l := by simpa [s] using h
          exact not_lt.mp h1
      refine ⟨s, ?_⟩
      rcases htri E hE.1 s hs with h | h
      · exact Or.inl ⟨⟨hE, h⟩, hs⟩
      · exact Or.inr ⟨⟨hE, h⟩, hs⟩)
    ⟨s0, ⟨⟨le_rfl, hFhi⟩, hbad⟩, h0⟩ ⟨_, ⟨⟨hFhi, le_rfl⟩, htop⟩, hall⟩
  have hE0 : 0 < E := hF0.trans_le hE.1
  have hv1 : Valid2 ρ E fs s₁ := hs₁.2
  have hv2 : Valid2 ρ E fs s₂ := hs₂.2
  -- a step between adjacent worlds
  have hmix : ∀ c : Fin n → Bool, (∀ l, c l = s₁ l ∨ c l = s₂ l) → Valid2 ρ E fs c := by
    intro c hc l
    rcases hc l with h | h
    · rw [h]; exact hv1 l
    · rw [h]; exact hv2 l
  obtain ⟨c, d, ⟨hc, hd, j, hj, hjl⟩, hPc, hQd⟩ := chain (Φ := fun s => Bad univ (st2 F fs) s E N false)
    (Ψ := fun s => Bad univ (st2 F fs) s E N true) (side_path s₁ s₂) hs₂.1.2
    (not_both_bad hE0 hst (hno E hE.1 s₂ hv2))
    (fun c d h => htri E hE.1 d (hmix d h.2.1)) hs₁.1.2
  have hvc := hmix c hc
  have hvd := hmix d hd
  cases hcj : c j
  · -- from b to c : P is kept
    have hdj : d j = true := by
      cases h : d j
      · exact absurd (hcj.trans h.symm) hj
      · rfl
    refine not_both_bad hE0 hst (hno E hE.1 d hvd) ⟨bad_false_mono hE0 (fun l _ hl => ?_) (fun l _ hl => ?_) hPc, hQd⟩
    · have : l ≠ j := by rintro rfl; rw [hdj] at hl; exact absurd hl (by simp)
      rw [← hjl l this]; exact ⟨hl, le_rfl⟩
    · have : l ≠ j := by rintro rfl; rw [hcj] at hl; exact absurd hl (by simp)
      rw [hjl l this]; exact ⟨hl, le_rfl⟩
  · have hdj : d j = false := by
      cases h : d j
      · rfl
      · exact absurd (hcj.trans h.symm) hj
    exact hG (event2 S hE.1 hρ hn hvc hvd j hjl hcj hdj N
      (fun t k hk h => star_of_bad hE0 hst (hno E hE.1 c hvc) hPc hk h)
      (fun t k hk h => star_of_bad hE0 hst (hno E hE.1 d hvd) hQd hk h))

end EFX.Clock
