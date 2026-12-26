import Formal.Stage1Top
import Formal.Stage2Top

/-!
# Joining the two regimes (paper: Section "A contested type")

`goodAt_perm`, `goodAt_scale` : names of the types and units of the agents do not matter.
`exists_F` : the threshold `F` and the `T` agents `HF` that define the end of the first regime.
`at_F` : if P holds at the price `F` and there are enough goods of type c for the first round, the second regime
gives a solution.
`from_P` : if P holds at the price `1`, there is a solution (exchanging the names a and c if necessary).
`contested` : the contested sizes, given the exchange event for the values with renamed types.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ}

theorem goodAt_perm {w : Fin n → Fin 3 → ℝ} {s : Fin 3 → ℕ} (π : Equiv.Perm (Fin 3))
    (h : GoodAt (fun i t => w i (π t)) (fun t => s (π t))) : GoodAt w s := by
  obtain ⟨B, hcol, hB⟩ := h
  have hV : ∀ i j, ∑ t, w i t * ((B j (π.symm t) : ℕ) : ℝ) = ∑ t, w i (π t) * (B j t : ℝ) := by
    intro i j
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun t _ => by simp
  refine ⟨fun j t => B j (π.symm t), fun t => ?_, fun i j hij t ht => ?_⟩
  · have := hcol (π.symm t); simpa using this
  · have := hB i j hij (π.symm t) ht
    simp only [Equiv.apply_symm_apply] at this
    rw [hV, hV]; exact this

theorem goodAt_scale {w w' : Fin n → Fin 3 → ℝ} {s : Fin 3 → ℕ} (k : Fin n → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ i t, w i t = k i * w' i t) (hG : GoodAt w' s) : GoodAt w s := by
  obtain ⟨B, hcol, hB⟩ := hG
  refine ⟨B, hcol, fun i j hij t ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hB i j hij t ht) (hk i).le
  have hV : ∀ j, ∑ t, w i t * (B j t : ℝ) = k i * ∑ t, w' i t * (B j t : ℝ) := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [h]; ring
  rw [hV, hV, h]
  linarith

/-- Exchanging the names a and c. -/
theorem goodAt_swap_ac {α ρ : Fin n → ℝ} {a b c : ℕ} (h : GoodAt (W ρ α) ![c, b, a]) : GoodAt (W α ρ) ![a, b, c] := by
  apply goodAt_perm (Equiv.swap 0 2)
  convert h using 1
  · funext i t; fin_cases t <;> simp [W, Equiv.swap_apply_def]
  · funext t; fin_cases t <;> simp [Equiv.swap_apply_def]

/-- Exchanging the names b and c. -/
theorem goodAt_swap_bc {α ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) {a b c : ℕ}
    (h : GoodAt (W (fun i => α i / ρ i) (fun i => 1 / ρ i)) ![a, c, b]) : GoodAt (W α ρ) ![a, b, c] := by
  apply goodAt_perm (Equiv.swap 1 2)
  refine goodAt_scale ρ hρ (w' := W (fun i => α i / ρ i) (fun i => 1 / ρ i)) (fun i t => ?_) ?_
  · have := (hρ i).ne'
    fin_cases t
    · simp [W, Equiv.swap_apply_def]; field_simp
    · simp [W]
    · simp [W]; field_simp
  · convert h using 1
    funext t; fin_cases t <;> simp [Equiv.swap_apply_def]

variable {α ρ : Fin n → ℝ}

/-- The threshold `F` above `θ`: `T` agents value a at `F` or more and more than c, the others do not. -/
theorem exists_F (hαρ : ∀ l, α l ≠ ρ l) (hαα : ∀ i l, i ≠ l → α i ≠ α l) {T : ℕ} (hT : 1 ≤ T) {θ : ℝ}
    (hc : T < (univ.filter fun l => ρ l < α l ∧ θ < α l).card) :
    ∃ (HF : Finset (Fin n)) (F : ℝ) (h : Fin n), HF.card = T ∧ h ∈ HF ∧ α h = F ∧ θ < F ∧
      (∀ l ∈ HF, F ≤ α l ∧ ρ l < α l) ∧ ∀ l ∉ HF, α l < F ∨ α l < ρ l := by
  classical
  let f : Fin n → ℝ := fun l => if ρ l < α l then α l else θ
  have hTn : T ≤ n := by
    have := Finset.card_le_univ (univ.filter fun l => ρ l < α l ∧ θ < α l)
    simp only [Fintype.card_fin] at this; omega
  obtain ⟨H, hHc, hH⟩ := top_set f T hTn
  have hHne : H.Nonempty := by rw [← Finset.card_pos]; omega
  have hbig : ∀ l ∈ H, ρ l < α l ∧ θ < α l := by
    intro l hl
    by_contra hno
    have hfl : f l ≤ θ := by
      simp only [f]
      by_cases h1 : ρ l < α l
      · simp only [h1, ite_true]; exact not_lt.mp fun h2 => hno ⟨h1, h2⟩
      · simp only [h1, ite_false]; exact le_rfl
    have hsub : (univ.filter fun l => ρ l < α l ∧ θ < α l) ⊆ H := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      by_contra hmH
      have h1 := hH m hmH l hl
      have h2 : f m = α m := by simp [f, hm.1]
      linarith [hm.2]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image H α hHne
  refine ⟨H, α h, h, hHc, hh, rfl, (hbig h hh).2, fun l hl => ⟨hmin l hl, (hbig l hl).1⟩, fun l hl => ?_⟩
  by_cases h1 : ρ l < α l
  · left
    have h2 := hH l hl h hh
    simp only [f, h1, (hbig h hh).1, ite_true] at h2
    exact lt_of_le_of_ne h2 (hαα l h (by rintro rfl; exact hl hh))
  · right
    exact lt_of_le_of_ne (not_lt.mp h1) (hαρ l)

theorem lamb_mul_self {F : ℝ} (hF : 0 < F) (l : Fin n) : lamb F ρ l * F = max F (ρ l) := by
  unfold lamb
  rw [max_mul_of_nonneg _ _ hF.le, one_mul, div_mul_cancel₀ _ hF.ne']

/-- **From the end of the first regime to the second one.** -/
theorem at_F (hρ : ∀ i, 0 < ρ i) (hn : 2 ≤ n) (hαρ : ∀ i l, α i ≠ ρ l) {T : ℕ} {F : ℝ} (hF : 1 ≤ F)
    {HF : Finset (Fin n)} {h : Fin n} (hc : HF.card = T) (hh : h ∈ HF) (hhF : α h = F)
    (h1 : ∀ l ∈ HF, F ≤ α l ∧ ρ l < α l) (h2 : ∀ l ∉ HF, α l < F ∨ α l < ρ l) (N : Bool → ℕ) {S : World n}
    (hS : (holders S).card = T) (hv : Val α ρ S F) (hbad : Bad univ (sta (DS α ρ S F) S) S.side F N false)
    (hnc : (univ.filter fun l => F < ρ l ∧ α l < ρ l).card ≤ N true) : GoodAt (W α ρ) ![T, N false, N true] := by
  classical
  have hF0 : 0 < F := by linarith
  have hw1 : ∀ l ∈ HF, F ≤ wv α ρ l F := fun l hl => by
    rw [le_wv, lamb_mul_self hF0]; exact max_le (h1 l hl).1 (h1 l hl).2.le
  have hw2 : ∀ l ∉ HF, wv α ρ l F < F := fun l hl => by
    by_contra hno
    rw [not_lt, le_wv, lamb_mul_self hF0] at hno
    rcases h2 l hl with h3 | h3
    · exact absurd ((le_max_left _ _).trans hno) (not_le.mpr h3)
    · exact absurd ((le_max_right _ _).trans hno) (not_le.mpr h3)
  -- the holders are the agents in `HF`, the price of a is `F`
  have hH : holders S = HF := by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) (hc.trans hS.symm).le
    by_contra hlF
    have h3 : ∃ m ∈ HF, m ∉ holders S := by
      by_contra hno
      push Not at hno
      have h4 := Finset.eq_of_subset_of_card_le hno (hS.trans hc.symm).le
      exact hlF (h4 ▸ hl)
    obtain ⟨m, hm, hmS⟩ := h3
    have h5 := (hv m).2 l (by simpa [mem_holders] using hmS) (mem_holders.mp hl)
    rw [max_eq_left hF] at h5
    linarith [hw1 m hm, hw2 l hlF]
  have hhold : ∀ l, S.hold l = true ↔ l ∈ HF := fun l => by rw [← hH, mem_holders]
  have hne : (holders S).Nonempty := by rw [hH]; exact ⟨h, hh⟩
  have hDS : DS α ρ S F = F := by
    refine le_antisymm ?_ (le_DS hne hF hv le_rfl HF (hS.trans hc.symm) fun l hl => ⟨(h1 l hl).1, (h1 l hl).2.le⟩)
    refine (DS_le ((hhold h).mpr hh) hF).trans ?_
    rw [wv_le, lamb_mul_self hF0, hhF]; exact le_max_left _ _
  rw [hDS] at hbad
  let fs : Fin n → Fst := fun l => if l ∈ HF then .a else if F < ρ l ∧ α l < ρ l then .c else .no
  have hfa : ∀ l, fs l = .a ↔ l ∈ HF := fun l => by
    simp only [fs]; split_ifs with h3 h4 <;> simp [h3]
  have hfc : ∀ l, fs l = .c ↔ F < ρ l ∧ α l < ρ l := fun l => by
    simp only [fs]
    by_cases h3 : l ∈ HF
    · have h4 := (h1 l h3).2
      simp only [h3, ite_true, reduceCtorEq, false_iff, not_and, not_lt]
      exact fun _ => h4.le
    · by_cases h4 : F < ρ l ∧ α l < ρ l <;> simp [h3, h4]
  have hfn : ∀ l, fs l = .no → l ∉ HF ∧ ¬ (F < ρ l ∧ α l < ρ l) := fun l hl => by
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · rw [(hfa l).mpr h3] at hl; exact absurd hl (by simp)
    · rw [(hfc l).mpr h3] at hl; exact absurd hl (by simp)
  have hSet : Setting α ρ F fs := by
    refine ⟨hF, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨h3, h4⟩ := hfn l hl
      rcases h2 l h3 with h5 | h5
      · refine ⟨h5.le, ?_⟩
        by_contra h6
        push Not at h6
        exact h4 ⟨h6, h5.trans h6⟩
      · have h6 : ρ l ≤ F := not_lt.mp fun h6 => h4 ⟨h6, h5⟩
        exact ⟨h5.le.trans h6, h6⟩
    · have h3 := h1 l ((hfa l).mp hl); exact ⟨h3.1, h3.2.le⟩
    · have h3 := (hfc l).mp hl; exact ⟨h3.1.le, h3.2.le⟩
  have hv2 : Valid2 ρ F fs S.side := by
    intro l
    refine ⟨fun hs => ?_, (hv l).1.2⟩
    have h3 := (hv l).1.1 hs
    refine ⟨h3, fun hl => ?_⟩
    obtain ⟨h4, h5⟩ := hfn l hl
    have h6 : F < ρ l := lt_of_le_of_ne h3 (by rw [← hhF]; exact hαρ h l)
    rcases h2 l h4 with h7 | h7
    · exact h5 ⟨h6, h7.trans h6⟩
    · exact h5 ⟨h6, h7⟩
  have hna : ∑ l, (fs l).na = T := by
    rw [← hc, show HF = univ.filter fun l => l ∈ HF by ext l; simp, Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h3 : l ∈ HF
    · rw [(hfa l).mpr h3]; simp [h3, Fst.na]
    · have h4 : fs l ≠ .a := fun h5 => h3 ((hfa l).mp h5)
      rw [ite_eq_right h3]
      cases h5 : fs l
      · rfl
      · exact absurd h5 h4
      · rfl
  set nc := ∑ l, (fs l).nc with hncd
  have hnc' : nc = (univ.filter fun l => F < ρ l ∧ α l < ρ l).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h3 : F < ρ l ∧ α l < ρ l
    · rw [(hfc l).mpr h3]; simp [h3, Fst.nc]
    · have h4 : fs l ≠ .c := fun h5 => h3 ((hfc l).mp h5)
      rw [ite_eq_right h3]
      cases h5 : fs l
      · rfl
      · rfl
      · exact absurd h5 h4
  rw [← hnc'] at hnc
  let N' : Bool → ℕ := fun β => if β then N true - nc else N false
  have hbad' : Bad univ (st2 F fs) S.side F N' false := by
    obtain ⟨t, k, hk, h3, h4⟩ := hbad
    have hcside : ∀ l, fs l = .c → S.side l = true ∧ S.hold l = false := by
      intro l hl
      have h5 := (hfc l).mp hl
      constructor
      · by_contra hs
        have := (hv l).1.2 (by simpa using hs)
        linarith [h5.1]
      · by_contra hs
        have := (h1 l ((hhold l).mp (by simpa using hs))).2
        linarith [h5.2]
    refine ⟨t, fun l => k l - (fs l).nc, fun l hl => ?_, ?_, ?_⟩
    · have h5 := hk l hl
      cases hf : fs l
      · have h6 : S.hold l = false := by
          by_contra hs
          exact (hfn l hf).1 ((hhold l).mp (by simpa using hs))
        simpa [st2, hf, Fst.nc, sta, h6] using h5
      · have h6 : S.hold l = true := (hhold l).mpr ((hfa l).mp hf)
        simpa [st2, hf, Fst.nc, sta, h6] using h5
      · obtain ⟨h6, h7⟩ := hcside l hf
        simp only [sta, h7, h6, pr_true, Bool.false_eq_true, ite_false, zero_add] at h5
        simp only [st2, hf, Fst.nc, h6, pr_true, reduceCtorEq, ite_false]
        rcases Nat.eq_zero_or_pos (k l) with h8 | h8
        · rw [h8] at h5 ⊢
          have := h5.2
          push_cast at this ⊢
          exact ⟨fun h9 => absurd h9 (by simp), by linarith⟩
        · have h9 : ((k l - 1 : ℕ) : ℝ) = (k l : ℝ) - 1 := by rw [Nat.cast_sub h8]; simp
          rw [h9]
          exact ⟨fun _ => by linarith [h5.1 h8], by linarith [h5.2]⟩
    · show _ ≤ N false
      refine le_trans ?_ h3
      refine Nat.add_le_add_right (cnt_mono fun l _ _ => Nat.sub_le _ _) 1
    · show N true - nc + 1 ≤ _
      have h5 : cnt univ S.side true k ≤ cnt univ S.side true (fun l => k l - (fs l).nc) + nc := by
        unfold cnt
        rw [hncd, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases h6 : S.side l = true
        · simp only [h6, ite_true]; omega
        · simp [h6]
      have h6 : N true + 1 ≤ cnt univ S.side true k := h4
      simp only [Bool.not_false]
      omega
  have := stage2 hSet (fun i => (hρ i).le) hn N' S.side hv2 hbad'
  rw [hna] at this
  have h3 : ∑ l, (fs l).nc + N' true = N true := by
    show nc + (N true - nc) = N true; omega
  rw [h3] at this
  exact this

/-- The values of a and c are pairwise different (all in units of b). -/
structure Dist (α ρ : Fin n → ℝ) : Prop where
  ar : ∀ i l, α i ≠ ρ l
  aa : ∀ i l, i ≠ l → α i ≠ α l
  rr : ∀ i l, i ≠ l → ρ i ≠ ρ l

theorem Dist.swap (h : Dist α ρ) : Dist ρ α := ⟨fun i l => (h.ar l i).symm, h.rr, h.aa⟩

/-- **If P holds at the price 1 there is a solution.** -/
theorem from_P (hα : ∀ i, 0 < α i) (hρ : ∀ i, 0 < ρ i) (hn : 2 ≤ n) (hd : Dist α ρ) (hX : ExchangeSolved α ρ)
    (hX' : ExchangeSolved ρ α) {T : ℕ} (hT : 1 ≤ T) (hc : T < (univ.filter fun l => ρ l < α l ∧ 1 < α l).card)
    (N : Bool → ℕ) (hN : 1 ≤ N true) {S₀ : World n} (hS₀ : (holders S₀).card = T) (hv₀ : Val α ρ S₀ 1)
    (hbad : Bad univ (sta (DS α ρ S₀ 1) S₀) S₀.side 1 N false) : GoodAt (W α ρ) ![T, N false, N true] := by
  classical
  have hα0 := fun i => (hα i).le
  have hρ0 := fun i => (hρ i).le
  obtain ⟨HF, F, h, h1, h2, h3, h4, h5, h6⟩ := exists_F (fun l => hd.ar l l) hd.aa hT hc
  rcases stage1 hα0 hρ0 hn hX hT le_rfl h4.le HF h1 (fun l hl => ⟨(h5 l hl).1, (h5 l hl).2.le⟩) N S₀ hS₀ hv₀ hbad with
    hG | ⟨S, hS, hv, hb⟩
  · exact hG
  by_cases hnc : (univ.filter fun l => F < ρ l ∧ α l < ρ l).card ≤ N true
  · exact at_F hρ hn hd.ar h4.le h1 h2 h3 h5 h6 N hS hv hb hnc
  -- too few goods of type c for the first round: exchange the names of a and c
  push Not at hnc
  have hF0 : 0 < F := by linarith
  apply goodAt_swap_ac
  have hc' : N true < (univ.filter fun l => α l < ρ l ∧ F < ρ l).card := by
    refine lt_of_lt_of_le hnc (Finset.card_le_card fun l hl => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact ⟨hl.2, hl.1⟩
  obtain ⟨HF', F', h', a1, a2, a3, a4, a5, a6⟩ := exists_F (fun l => hd.swap.ar l l) hd.swap.aa hN hc'
  have hTn : N true ≤ n := by rw [← a1]; simpa using Finset.card_le_univ HF'
  obtain ⟨S₁, b1, b2, b3⟩ := exists_val ρ α F (N true) hTn
  have hne₁ : (holders S₁).Nonempty := by rw [← Finset.card_pos]; omega
  let N' : Bool → ℕ := fun β => if β then T else N false
  have hD' : F ≤ DS ρ α S₁ F :=
    le_DS hne₁ h4.le b2 a4.le HF' (b1.trans a1.symm) fun l hl => ⟨(a5 l hl).1, (a5 l hl).2.le⟩
  -- the agents in `HF` hold no good of the new type a and buy the new type c
  have hHF : ∀ l ∈ HF, S₁.hold l = false ∧ S₁.side l = true := by
    intro l hl
    refine ⟨?_, b3 l (h5 l hl).1⟩
    by_contra hs
    have hs' : S₁.hold l = true := by simpa using hs
    have h7 : ∃ m, (F < ρ m ∧ α m < ρ m) ∧ S₁.hold m = false := by
      by_contra hno
      push Not at hno
      have : (univ.filter fun l => F < ρ l ∧ α l < ρ l) ⊆ holders S₁ := fun m hm => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact mem_holders.mpr (by simpa using hno m hm)
      have := Finset.card_le_card this
      omega
    obtain ⟨m, ⟨h8, h9⟩, h10⟩ := h7
    have h11 := (b2 m).2 l h10 hs'
    rw [max_eq_left h4.le] at h11
    have h12 : ¬ wv ρ α m F ≤ F := by
      rw [wv_le, lamb_mul_self hF0, not_le]; exact max_lt h8 h9
    have h13 : wv ρ α l F ≤ F := by
      rw [wv_le, lamb_mul_self hF0]; exact (h5 l hl).2.le.trans (le_max_right _ _)
    exact h12 (h11.trans h13)
  have hstn : ∀ l ∈ (univ : Finset (Fin n)), 0 ≤ sta (DS ρ α S₁ F) S₁ l := fun l _ => by
    unfold sta; split_ifs <;> linarith
  by_cases hC : Compat univ (sta (DS ρ α S₁ F) S₁) S₁.side F N'
  · have := good_of_compat1 h4.le hD' (valid_of_val hne₁ h4.le b2) hC
    rw [show (univ.filter fun l => S₁.hold l = true).card = N true from b1] at this
    exact this
  have hbad₁ : Bad univ (sta (DS ρ α S₁ F) S₁) S₁.side F N' false := by
    rcases (tri ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hF0 hstn N').resolve_left hC with h7 | h7
    · exact h7
    · -- at level 0 all goods of the new type c can be given
      exfalso
      have h8 : Lev univ (sta (DS ρ α S₁ F) S₁) S₁.side F 0 (fun l => if l ∈ HF then 1 else 0) := by
        intro l _
        by_cases hl : l ∈ HF
        · obtain ⟨h9, h10⟩ := hHF l hl
          simp only [hl, ite_true, sta, h9, h10, pr_true, Bool.false_eq_true, ite_false]
          push_cast; constructor
          · intro _; linarith
          · linarith
        · simp only [hl, ite_false]
          have := hstn l (Finset.mem_univ _)
          push_cast
          exact ⟨fun h9 => absurd h9 (by simp), by linarith⟩
      have h9 : cnt univ S₁.side true (fun l => if l ∈ HF then 1 else 0) = T := by
        unfold cnt
        rw [← h1, show HF = univ.filter fun l => l ∈ HF by ext l; simp, Finset.card_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ HF
        · simp [hl, (hHF l hl).2]
        · simp [hl]
      have h10 : cnt univ S₁.side false (fun l => if l ∈ HF then 1 else 0) = 0 := by
        unfold cnt
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l ∈ HF
        · simp [(hHF l hl).2]
        · simp [hl]
      have := star_of_bad hF0 hstn hC h7 h8 (by rw [h9]; exact le_rfl)
      simp only [Bool.not_true] at this
      omega
  rcases stage1 hρ0 hα0 hn hX' hN h4.le a4.le HF' a1 (fun l hl => ⟨(a5 l hl).1, (a5 l hl).2.le⟩) N' S₁ b1 b2 hbad₁ with
    hG | ⟨S₂, c1, c2, c3⟩
  · exact hG
  refine at_F hα hn hd.swap.ar (h4.le.trans a4.le) a1 a2 a3 a5 a6 N' c1 c2 c3 ?_
  show _ ≤ T
  rw [← h1]
  refine Finset.card_le_card fun l hl => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  by_contra hlF
  rcases h6 l hlF with h7 | h7
  · linarith [hl.1]
  · linarith [hl.2]

/-- **The contested sizes**, given the exchange events. -/
theorem contested (hα : ∀ i, 0 < α i) (hρ : ∀ i, 0 < ρ i) (hn : 2 ≤ n) (hd : Dist α ρ)
    (hd' : Dist (fun i => α i / ρ i) (fun i => 1 / ρ i)) (hX : ExchangeSolved α ρ) (hX' : ExchangeSolved ρ α)
    (hY : ExchangeSolved (fun i => α i / ρ i) (fun i => 1 / ρ i))
    (hY' : ExchangeSolved (fun i => 1 / ρ i) (fun i => α i / ρ i)) {T : ℕ} (hT : 1 ≤ T)
    (hc : T < (univ.filter fun l => ρ l < α l ∧ 1 < α l).card)
    (N : Bool → ℕ) (hNb : 1 ≤ N false) (hNc : 1 ≤ N true) : GoodAt (W α ρ) ![T, N false, N true] := by
  classical
  have hTn : T ≤ n := by
    have := Finset.card_le_univ (univ.filter fun l => ρ l < α l ∧ 1 < α l)
    simp only [Fintype.card_fin] at this; omega
  obtain ⟨S, h1, h2, _⟩ := exists_val α ρ 1 T hTn
  have hne : (holders S).Nonempty := by rw [← Finset.card_pos]; omega
  have hD : 1 ≤ DS α ρ S 1 := by
    obtain ⟨HF, F, h, a1, _, _, a4, a5, _⟩ := exists_F (fun l => hd.ar l l) hd.aa hT hc
    exact le_DS hne le_rfl h2 a4.le HF (h1.trans a1.symm) fun l hl => ⟨(a5 l hl).1, (a5 l hl).2.le⟩
  have hst : ∀ l ∈ (univ : Finset (Fin n)), 0 ≤ sta (DS α ρ S 1) S l := fun l _ => by
    unfold sta; split_ifs <;> linarith
  rcases tri (fl := S.side) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ one_pos hst N with hC | hP | hQ
  · have := good_of_compat1 le_rfl hD (valid_of_val hne le_rfl h2) hC
    rw [show (univ.filter fun l => S.hold l = true).card = T from h1] at this
    exact this
  · exact from_P hα hρ hn hd hX hX' hT hc N hNc h1 h2 hP
  · -- exchange the names of b and c
    apply goodAt_swap_bc hρ
    have hwv : ∀ l, wv (fun i => α i / ρ i) (fun i => 1 / ρ i) l (max 1 1) = wv α ρ l (max 1 1) := by
      intro l
      have h3 := hρ l
      have h4 : ρ l * max 1 (1 / ρ l) = max 1 (ρ l) := by
        rw [mul_max_of_nonneg _ _ h3.le, mul_one, mul_one_div_cancel h3.ne', max_comm]
      unfold wv lamb
      simp only [max_self, div_one]
      rw [div_div, h4]
    let S' : World n := ⟨S.hold, fun l => !(S.side l)⟩
    have hDS : DS (fun i => α i / ρ i) (fun i => 1 / ρ i) S' 1 = DS α ρ S 1 := by
      unfold DS
      have : holders S' = holders S := rfl
      simp only [this, hwv]
    have hv' : Val (fun i => α i / ρ i) (fun i => 1 / ρ i) S' 1 := by
      intro l
      refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, fun l' h3 h4 => ?_⟩
      · have : S.side l = false := by simpa [S'] using hs
        rw [le_div_iff₀ (hρ l), one_mul]; exact (h2 l).1.2 this
      · have : S.side l = true := by simpa [S'] using hs
        rw [div_le_iff₀ (hρ l), one_mul]; exact (h2 l).1.1 this
      · rw [hwv, hwv]; exact (h2 l).2 l' h3 h4
    have hpr : ∀ c, pr 1 c = 1 := fun c => by cases c <;> rfl
    have hb' : Bad univ (sta (DS (fun i => α i / ρ i) (fun i => 1 / ρ i) S' 1) S') S'.side 1
        (fun β => N (!β)) false := by
      rw [hDS]
      obtain ⟨t, k, hk, h3, h4⟩ := hQ
      have hcnt : ∀ β, cnt univ S'.side β k = cnt univ S.side (!β) k := by
        intro β
        unfold cnt
        refine Finset.sum_congr rfl fun l _ => ?_
        show (if (!S.side l) = β then k l else 0) = _
        cases S.side l <;> cases β <;> rfl
      refine ⟨t, k, fun l hl => ?_, ?_, ?_⟩
      · have := hk l hl
        rw [hpr] at this ⊢; exact this
      · rw [hcnt]; exact h3
      · rw [hcnt]; exact h4
    refine from_P (S₀ := S') (fun i => div_pos (hα i) (hρ i)) (fun i => one_div_pos.mpr (hρ i)) hn hd' hY hY' hT ?_
      (fun β => N (!β)) hNb h1 hv' hb'
    refine lt_of_lt_of_le hc (Finset.card_le_card fun l hl => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨by rw [div_lt_div_iff_of_pos_right (hρ l)]; exact hl.2, by rw [one_lt_div (hρ l)]; exact hl.1⟩

end EFX.Clock
