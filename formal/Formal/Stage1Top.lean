import Formal.Stage1

/-!
# The first regime, conclusion (paper: Section "A contested type")

`adjacent` : at one price, a world with P and a world with Q (same prices, same number of holders) give a solution,
because on a path between them two adjacent worlds have P and Q.
`stage1` : raising the price from `E₀` to `F`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E : ℝ}

theorem adjacent (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) (hn : 2 ≤ n) (hX : ExchangeSolved α ρ) (hE : 1 ≤ E)
    (hD : E ≤ D) {T : ℕ} (N : Bool → ℕ) {S₁ S₂ : World n} (hc₁ : (holders S₁).card = T) (hc₂ : (holders S₂).card = T)
    (h₁ : Valid α ρ D E S₁) (h₂ : Valid α ρ D E S₂) (hP : Bad univ (sta D S₁) S₁.side E N false)
    (hQ : Bad univ (sta D S₂) S₂.side E N true) : GoodAt (W α ρ) ![T, N false, N true] := by
  classical
  by_contra hG
  have hE0 : 0 < E := by linarith
  have hst : ∀ S : World n, ∀ l ∈ (univ : Finset (Fin n)), 0 ≤ sta D S l := fun S l _ => by
    unfold sta; split_ifs <;> linarith
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Vd : World n → Prop := fun S => Valid α ρ D E S ∧ (holders S).card = T
  have hno : ∀ S, Vd S → ¬ Compat univ (sta D S) S.side E N := by
    intro S hS hC
    have := good_of_compat1 hE hD hS.1 hC
    rw [show (univ.filter fun l => S.hold l = true).card = T from hS.2] at this
    exact hG this
  have htri : ∀ S, Vd S → Bad univ (sta D S) S.side E N false ∨ Bad univ (sta D S) S.side E N true := fun S hS =>
    (tri hne hE0 (hst S) N).resolve_left (hno S hS)
  -- elementary steps
  let Rs : World n → World n → Prop := fun c d => d.hold = c.hold ∧ ∃ j, c.side j ≠ d.side j ∧ ∀ l, l ≠ j → d.side l = c.side l
  let Rh : World n → World n → Prop := fun c d => d.side = c.side ∧ ∃ i l, i ≠ l ∧ c.hold i = true ∧ c.hold l = false ∧
    d.hold i = false ∧ d.hold l = true ∧ ∀ m, m ≠ i → m ≠ l → d.hold m = c.hold m
  let R : World n → World n → Prop := fun c d => Vd c ∧ Vd d ∧ (Rs c d ∨ Rh c d)
  have hmixs : ∀ c : Fin n → Bool, (∀ l, c l = S₁.side l ∨ c l = S₂.side l) → Vd ⟨S₁.hold, c⟩ := by
    intro c hc
    refine ⟨⟨fun l hl => ?_, fun l hl => ?_, h₁.holder, h₁.other⟩, hc₁⟩
    · rcases hc l with h | h
      · exact h₁.c_side l (h ▸ hl)
      · exact h₂.c_side l (h ▸ hl)
    · rcases hc l with h | h
      · exact h₁.b_side l (h ▸ hl)
      · exact h₂.b_side l (h ▸ hl)
  have hmixh : ∀ c : Fin n → Bool, (∀ l, c l = S₁.hold l ∨ c l = S₂.hold l) →
      (univ.filter fun l => c l = true).card = (univ.filter fun l => S₂.hold l = true).card → Vd ⟨c, S₂.side⟩ := by
    intro c hc hcard
    refine ⟨⟨h₂.c_side, h₂.b_side, fun l hl => ?_, fun l hl => ?_⟩, hcard.trans hc₂⟩
    · rcases hc l with h | h
      · exact h₁.holder l (h ▸ hl)
      · exact h₂.holder l (h ▸ hl)
    · rcases hc l with h | h
      · exact h₁.other l (h ▸ hl)
      · exact h₂.other l (h ▸ hl)
  have hpath1 : Relation.ReflTransGen R S₁ ⟨S₁.hold, S₂.side⟩ := by
    have := (side_path S₁.side S₂.side).lift (p := R) (fun s => (⟨S₁.hold, s⟩ : World n))
      (fun c d h => ⟨hmixs c h.1, hmixs d h.2.1, Or.inl ⟨rfl, h.2.2⟩⟩)
    exact this
  have hpath2 : Relation.ReflTransGen R ⟨S₁.hold, S₂.side⟩ S₂ := by
    have := (hold_path S₁.hold S₂.hold (hc₁.trans hc₂.symm)).lift (p := R) (fun s => (⟨s, S₂.side⟩ : World n))
      (fun c d h => ⟨hmixh c h.1 h.2.2.1.1, hmixh d h.2.1 h.2.2.1.2, Or.inr ⟨rfl, h.2.2.2⟩⟩)
    exact this
  obtain ⟨c, d, ⟨hc, hd, hstep⟩, hPc, hQd⟩ := chain (Φ := fun S : World n => Bad univ (sta D S) S.side E N false)
    (Ψ := fun S : World n => Bad univ (sta D S) S.side E N true) (hpath1.trans hpath2) hQ
    (not_both_bad hE0 (hst S₂) (hno S₂ ⟨h₂, hc₂⟩)) (fun c d h => htri d h.2.1) hP
  have hexcl := not_both_bad hE0 (hst d) (hno d hd)
  have hP' := fun t k hk h => star_of_bad (t := t) (k := k) hE0 (hst c) (hno c hc) hPc hk h
  have hQ' := fun t k hk h => star_of_bad (t := t) (k := k) hE0 (hst d) (hno d hd) hQd hk h
  rcases hstep with ⟨hhold, j, hj, hjl⟩ | ⟨hside, i, l, hil, hci, hcl, hdi, hdl, hdm⟩
  · -- an agent changes its side
    have hsta : ∀ m, sta D d m = sta D c m := fun m => by unfold sta; rw [hhold]
    cases hcj : c.side j
    · have hdj : d.side j = true := by
        cases h : d.side j
        · exact absurd (hcj.trans h.symm) hj
        · rfl
      refine hexcl ⟨bad_false_mono hE0 (fun m _ hm => ?_) (fun m _ hm => ?_) hPc, hQd⟩
      · have : m ≠ j := by rintro rfl; rw [hdj] at hm; exact absurd hm (by simp)
        rw [← hjl m this, hsta]; exact ⟨hm, le_rfl⟩
      · have : m ≠ j := by rintro rfl; rw [hcj] at hm; exact absurd hm (by simp)
        rw [hjl m this, hsta]; exact ⟨hm, le_rfl⟩
    · have hdj : d.side j = false := by
        cases h : d.side j
        · rfl
        · exact absurd (hcj.trans h.symm) hj
      have := single_event hn hα hρ hE hD hc.1 hd.1 j hhold hjl hcj hdj N hP' hQ'
      rw [show (univ.filter fun l => c.hold l = true).card = T from hc.2] at this
      exact hG this
  · -- two agents exchange a good of type a
    have hstai : sta D c i = D ∧ sta D d i = 0 := by simp [sta, hci, hdi]
    have hstal : sta D c l = 0 ∧ sta D d l = D := by simp [sta, hcl, hdl]
    have hstam : ∀ m, m ≠ i → m ≠ l → sta D d m = sta D c m := fun m h1 h2 => by unfold sta; rw [hdm m h1 h2]
    have hD0 : 0 ≤ D := by linarith
    -- both on the same side: the timetable is the same up to names
    have hsame : c.side i = c.side l → False := by
      intro h
      apply hexcl
      refine ⟨?_, hQd⟩
      have h1 := bad_perm (Equiv.swap i l) hPc
      have h2 : (fun m => sta D c (Equiv.swap i l m)) = sta D d := by
        funext m
        by_cases hmi : m = i
        · rw [hmi, Equiv.swap_apply_left, hstal.1, hstai.2]
        · by_cases hml : m = l
          · rw [hml, Equiv.swap_apply_right, hstai.1, hstal.2]
          · rw [Equiv.swap_apply_of_ne_of_ne hmi hml, hstam m hmi hml]
      have h3 : (fun m => c.side (Equiv.swap i l m)) = d.side := by
        funext m
        rw [hside]
        by_cases hmi : m = i
        · rw [hmi, Equiv.swap_apply_left, h]
        · by_cases hml : m = l
          · rw [hml, Equiv.swap_apply_right, h]
          · rw [Equiv.swap_apply_of_ne_of_ne hmi hml]
      rw [h2, h3] at h1
      exact h1
    cases hsi : c.side i <;> cases hsl : c.side l
    · exact hsame (hsi.trans hsl.symm)
    · have := hX D E c d i l N hE hD hc.1 hd.1 hside hil hci hcl hdi hdl hdm hsi hsl hP' hQ'
      rw [hc.2] at this
      exact hG this
    · refine hexcl ⟨bad_false_mono hE0 (fun m _ hm => ?_) (fun m _ hm => ?_) hPc, hQd⟩
      · rw [hside] at hm
        refine ⟨hm, ?_⟩
        by_cases hmi : m = i
        · rw [hmi, hsi] at hm; exact absurd hm (by simp)
        · by_cases hml : m = l
          · rw [hml, hstal.1, hstal.2]; exact hD0
          · rw [hstam m hmi hml]
      · refine ⟨by rw [hside]; exact hm, ?_⟩
        by_cases hmi : m = i
        · rw [hmi, hstai.1, hstai.2]; exact hD0
        · by_cases hml : m = l
          · rw [hml, hsl] at hm; exact absurd hm (by simp)
          · rw [hstam m hmi hml]
    · exact hsame (hsi.trans hsl.symm)

/-- **The first regime.** -/
theorem stage1 (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) (hn : 2 ≤ n) (hX : ExchangeSolved α ρ) {T : ℕ} (hT : 1 ≤ T)
    {E₀ F : ℝ} (h1 : 1 ≤ E₀) (hEF : E₀ ≤ F) (HF : Finset (Fin n)) (hHF : HF.card = T)
    (hHF1 : ∀ l ∈ HF, F ≤ α l ∧ ρ l ≤ α l) (N : Bool → ℕ) (S₀ : World n) (hc₀ : (holders S₀).card = T)
    (hS₀ : Val α ρ S₀ E₀) (hbad : Bad univ (sta (DS α ρ S₀ E₀) S₀) S₀.side E₀ N false) :
    GoodAt (W α ρ) ![T, N false, N true] ∨ ∃ S : World n, (holders S).card = T ∧ Val α ρ S F ∧
      Bad univ (sta (DS α ρ S F) S) S.side F N false := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hG, hF⟩ := hcon
  have hTn : T ≤ n := by rw [← hHF]; simpa using Finset.card_le_univ HF
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hneS : ∀ S : World n, (holders S).card = T → (holders S).Nonempty := fun S h => by
    rw [← Finset.card_pos]; omega
  have hDS : ∀ S : World n, ∀ E, (holders S).card = T → E₀ ≤ E → E ≤ F → Val α ρ S E → E ≤ DS α ρ S E :=
    fun S E hS h2 h3 hv => le_DS (hneS S hS) (h1.trans h2) hv h3 HF (hS.trans hHF.symm) hHF1
  have htri : ∀ S : World n, ∀ E, (holders S).card = T → E₀ ≤ E → E ≤ F → Val α ρ S E →
      Bad univ (sta (DS α ρ S E) S) S.side E N false ∨ Bad univ (sta (DS α ρ S E) S) S.side E N true := by
    intro S E hS h2 h3 hv
    have hE1 : 1 ≤ E := h1.trans h2
    have hD := hDS S E hS h2 h3 hv
    refine (tri hne (by linarith) (fun l _ => ?_) N).resolve_left fun hC => ?_
    · unfold sta; split_ifs <;> linarith
    · have := good_of_compat1 hE1 hD (valid_of_val (hneS S hS) hE1 hv) hC
      rw [show (univ.filter fun l => S.hold l = true).card = T from hS] at this
      exact hG this
  let PP : Bool → World n → Set ℝ := fun β S => if (holders S).card = T then
    {E | E ∈ Set.Icc E₀ F ∧ Bad univ (sta (DS α ρ S E) S) S.side E N β} ∩ {E | Val α ρ S E} else ∅
  have hcl : ∀ β S, IsClosed (PP β S) := by
    intro β S
    by_cases hS : (holders S).card = T
    · simp only [PP, hS, ite_true]
      refine (isClosed_bad hne (fun E => sta (DS α ρ S E) S) (fun l => ?_) S.side N β E₀ F (by linarith)).inter
        (isClosed_val α ρ S)
      unfold sta
      cases S.hold l
      · simpa using continuous_const
      · simpa using continuous_DS α ρ S
    · simp only [PP, hS, ite_false]; exact isClosed_empty
  have hmem : ∀ β S E, E ∈ PP β S → (holders S).card = T ∧ E ∈ Set.Icc E₀ F ∧
      Bad univ (sta (DS α ρ S E) S) S.side E N β ∧ Val α ρ S E := by
    intro β S E h
    by_cases hS : (holders S).card = T
    · simp only [PP, hS, ite_true] at h
      exact ⟨hS, h.1.1, h.1.2, h.2⟩
    · simp only [PP, hS, ite_false] at h
      exact absurd h (Set.notMem_empty _)
  have hmem' : ∀ β S E, (holders S).card = T → E ∈ Set.Icc E₀ F →
      Bad univ (sta (DS α ρ S E) S) S.side E N β → Val α ρ S E → E ∈ PP β S := by
    intro β S E hS hE hb hv
    simp only [PP, hS, ite_true]
    exact ⟨⟨hE, hb⟩, hv⟩
  obtain ⟨E, hE, ⟨S₁, hS₁⟩, S₂, hS₂⟩ := critical_pair (PP false) (PP true) hEF (hcl false) (hcl true)
    (fun E hE => by
      obtain ⟨S, hS, hv, _⟩ := exists_val α ρ E T hTn
      refine ⟨S, (htri S E hS hE.1 hE.2 hv).imp (fun h => hmem' _ _ _ hS hE h hv) (fun h => hmem' _ _ _ hS hE h hv)⟩)
    ⟨S₀, hmem' _ _ _ hc₀ ⟨le_rfl, hEF⟩ hbad hS₀⟩
    (by
      obtain ⟨S, hS, hv, _⟩ := exists_val α ρ F T hTn
      refine ⟨S, hmem' _ _ _ hS ⟨hEF, le_rfl⟩ ((htri S F hS hEF le_rfl hv).resolve_left (hF S hS hv)) hv⟩)
  obtain ⟨a1, _, a3, a4⟩ := hmem _ _ _ hS₁
  obtain ⟨b1, _, b3, b4⟩ := hmem _ _ _ hS₂
  have hE1 : 1 ≤ E := h1.trans hE.1
  have hDeq := DS_eq hE1 (hneS S₁ a1) (a1.trans b1.symm) a4 b4
  have hv2 := valid_of_val (hneS S₂ b1) hE1 b4
  rw [← hDeq] at hv2 b3
  exact hG (adjacent hα hρ hn hX hE1 (hDS S₁ E a1 hE.1 hE.2 a4) N a1 b1 (valid_of_val (hneS S₁ a1) hE1 a4) hv2 a3 b3)

end EFX.Clock
