import Formal.Single

/-!
# The first regime (paper: Section "A contested type")

`wv l E = α l / lamb E ρ l` is the price that agent `l` would pay for a good of type a at the price `E` of c.
`DS S E` is the least such price among the holders of the world `S`; `Val S E` says that `S` fits the price `E`.

* `ExchangeSolved` : the statement of the exchange event (two agents swap a good of type a), proved in `ThreeTypes.lean` (`exchange_solved`).
* `stage1` : if P holds at the price `E₀ ≥ 1`, then there is a solution, or P still holds at the price `F`, where at
  least `T` agents value a at `F` or more and not less than c.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E : ℝ}

/-- **A compatible state is a solution.** -/
theorem good_of_compat1 (hE : 1 ≤ E) (hD : E ≤ D) {S : World n} (hS : Valid α ρ D E S) {N : Bool → ℕ}
    (h : Compat univ (sta D S) S.side E N) :
    GoodAt (W α ρ) ![(univ.filter fun l => S.hold l = true).card, N false, N true] := by
  have hE0 : 0 < E := by linarith
  have P := pos_std α ρ D hE0
  obtain ⟨t, k, ht, hk, hN⟩ := h
  obtain ⟨h0, h1, h2⟩ := sum_cont S univ k
  refine goodAt_of_contents (fun l => cont S l (k l)) (fun g => ?_) (fun l => lamb E ρ l * t + surp D E α ρ l)
    (fun l => ?_) (fun i l _ => acc_level P hE hD ht (hk l (Finset.mem_univ _)).1 i)
  · fin_cases g
    · exact h0
    · exact h1.trans (hN false)
    · exact h2.trans (hN true)
  · rw [own_value hE0 hS, cost_cont]
    have := mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ _)).2 (zero_le_one.trans (P.one l))
    linarith

/-- The price that agent `l` would pay for a good of type a. -/
noncomputable def wv (α ρ : Fin n → ℝ) (l : Fin n) (E : ℝ) : ℝ := α l / lamb E ρ l

theorem lamb_pos (E : ℝ) (ρ : Fin n → ℝ) (l : Fin n) : 0 < lamb E ρ l := zero_lt_one.trans_le (le_max_left _ _)

theorem le_wv (l : Fin n) : D ≤ wv α ρ l E ↔ lamb E ρ l * D ≤ α l := by
  unfold wv; rw [le_div_iff₀ (lamb_pos E ρ l), mul_comm]

theorem wv_le (l : Fin n) : wv α ρ l E ≤ D ↔ α l ≤ lamb E ρ l * D := by
  unfold wv; rw [div_le_iff₀ (lamb_pos E ρ l), mul_comm]

theorem continuous_wv (α ρ : Fin n → ℝ) (l : Fin n) : Continuous fun E => wv α ρ l (max E 1) := by
  have h1 : ∀ E : ℝ, max E 1 ≠ 0 := fun E => (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have h2 : Continuous fun E : ℝ => max E 1 := continuous_id.max continuous_const
  have h3 : Continuous fun E : ℝ => ρ l / max E 1 := continuous_const.div h2 h1
  have h4 : Continuous fun E : ℝ => lamb (max E 1) ρ l := continuous_const.max h3
  exact continuous_const.div h4 fun E => (lamb_pos (max E 1) ρ l).ne'

/-- The holders. -/
def holders (S : World n) : Finset (Fin n) := univ.filter fun l => S.hold l = true

theorem mem_holders {S : World n} {l : Fin n} : l ∈ holders S ↔ S.hold l = true := by simp [holders]

/-- The least price among the holders (the price is truncated at 1 to keep continuity). -/
noncomputable def DS (α ρ : Fin n → ℝ) (S : World n) (E : ℝ) : ℝ :=
  if h : (holders S).Nonempty then (holders S).inf' h (fun l => wv α ρ l (max E 1)) else 1

theorem continuous_DS (α ρ : Fin n → ℝ) (S : World n) : Continuous (DS α ρ S) := by
  unfold DS
  by_cases h : (holders S).Nonempty
  · simp only [h, dite_true]
    exact Continuous.finset_inf'_apply h fun l _ => continuous_wv α ρ l
  · simp only [h, dite_false]; exact continuous_const

/-- `S` fits the price `E`. -/
def Val (α ρ : Fin n → ℝ) (S : World n) (E : ℝ) : Prop :=
  ∀ l, ((S.side l = true → E ≤ ρ l) ∧ (S.side l = false → ρ l ≤ E)) ∧
    ∀ l', S.hold l = false → S.hold l' = true → wv α ρ l (max E 1) ≤ wv α ρ l' (max E 1)

theorem isClosed_val (α ρ : Fin n → ℝ) (S : World n) : IsClosed {E | Val α ρ S E} := by
  have h : {E | Val α ρ S E} = ⋂ l, (({E | S.side l = true → E ≤ ρ l} ∩ {E | S.side l = false → ρ l ≤ E}) ∩
      ⋂ l', {E | S.hold l = false → S.hold l' = true → wv α ρ l (max E 1) ≤ wv α ρ l' (max E 1)}) := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Val]
  rw [h]
  have himp : ∀ (p : Prop) (f g : ℝ → ℝ), Continuous f → Continuous g → IsClosed {E | p → f E ≤ g E} := by
    intro p f g hf hg
    by_cases hp : p
    · simpa [hp] using isClosed_le hf hg
    · simp [hp]
  refine isClosed_iInter fun l => ((himp _ _ _ continuous_id continuous_const).inter
    (himp _ _ _ continuous_const continuous_id)).inter (isClosed_iInter fun l' => ?_)
  by_cases h1 : S.hold l = false
  · simpa [h1] using himp (S.hold l' = true) _ _ (continuous_wv α ρ l) (continuous_wv α ρ l')
  · simp [h1]

theorem DS_le {S : World n} {l : Fin n} (hl : S.hold l = true) (hE : 1 ≤ E) : DS α ρ S E ≤ wv α ρ l E := by
  have h : (holders S).Nonempty := ⟨l, mem_holders.mpr hl⟩
  unfold DS
  simp only [h, dite_true]
  have := Finset.inf'_le (fun l => wv α ρ l (max E 1)) (mem_holders.mpr hl)
  rw [max_eq_left hE] at this ⊢; exact this

theorem exists_DS {S : World n} (h : (holders S).Nonempty) (hE : 1 ≤ E) :
    ∃ l, S.hold l = true ∧ DS α ρ S E = wv α ρ l E := by
  obtain ⟨l, hl, h1⟩ := Finset.exists_mem_eq_inf' h (fun l => wv α ρ l (max E 1))
  refine ⟨l, mem_holders.mp hl, ?_⟩
  unfold DS
  simp only [h, dite_true]
  rw [h1, max_eq_left hE]

theorem valid_of_val {S : World n} (h : (holders S).Nonempty) (hE : 1 ≤ E) (hS : Val α ρ S E) :
    Valid α ρ (DS α ρ S E) E S where
  c_side := fun l hl => (hS l).1.1 hl
  b_side := fun l hl => (hS l).1.2 hl
  holder := fun l hl => (le_wv l).mp (DS_le hl hE)
  other := fun l hl => by
    obtain ⟨l', hl', h1⟩ := exists_DS (α := α) (ρ := ρ) h hE
    rw [h1]
    have := (hS l).2 l' hl hl'
    rw [max_eq_left hE] at this
    exact (wv_le l).mp this

/-- Two worlds with equally many holders that fit the same price have the same price of a. -/
theorem DS_eq {S S' : World n} (hE : 1 ≤ E) (hne : (holders S).Nonempty) (hcard : (holders S).card = (holders S').card)
    (hS : Val α ρ S E) (hS' : Val α ρ S' E) : DS α ρ S E = DS α ρ S' E := by
  have hne' : (holders S').Nonempty := by rw [← Finset.card_pos] at hne ⊢; omega
  -- one inequality; the other one by symmetry
  have key : ∀ A B : World n, (holders A).Nonempty → (holders A).card = (holders B).card → Val α ρ A E → Val α ρ B E →
      DS α ρ A E ≤ DS α ρ B E := by
    intro A B hA hAB hvA hvB
    have hB : (holders B).Nonempty := by rw [← Finset.card_pos] at hA ⊢; omega
    obtain ⟨l, hl, h1⟩ := exists_DS (α := α) (ρ := ρ) hB hE
    rw [h1]
    by_cases h2 : A.hold l = true
    · exact DS_le h2 hE
    · -- some holder of `A` does not hold in `B`
      have h3 : ∃ i ∈ holders A, i ∉ holders B := by
        by_contra hno
        push Not at hno
        have h4 : holders A = holders B := Finset.eq_of_subset_of_card_le hno hAB.ge
        exact h2 (mem_holders.mp (h4 ▸ mem_holders.mpr hl))
      obtain ⟨i, hi, hiB⟩ := h3
      have h5 := (hvB i).2 l (by simpa [mem_holders] using hiB) hl
      rw [max_eq_left hE] at h5
      exact (DS_le (mem_holders.mp hi) hE).trans h5
  exact le_antisymm (key S S' hne hcard hS hS') (key S' S hne' hcard.symm hS' hS)

/-- If at least `T` agents value a at `F ≥ E` or more and not less than c, the price of a is at least `E`. -/
theorem le_DS {S : World n} (hne : (holders S).Nonempty) (hE : 1 ≤ E) (hS : Val α ρ S E) {F : ℝ}
    (hEF : E ≤ F) (HF : Finset (Fin n)) (hcard : (holders S).card = HF.card)
    (hHF : ∀ l ∈ HF, F ≤ α l ∧ ρ l ≤ α l) : E ≤ DS α ρ S E := by
  have h1 : ∀ l ∈ HF, E ≤ wv α ρ l E := by
    intro l hl
    obtain ⟨h2, h3⟩ := hHF l hl
    rw [le_wv]
    unfold lamb
    rcases le_total 1 (ρ l / E) with h | h
    · rw [max_eq_right h, div_mul_cancel₀ _ (by linarith)]; exact h3
    · rw [max_eq_left h]; linarith
  obtain ⟨l, hl, h2⟩ := exists_DS (α := α) (ρ := ρ) hne hE
  rw [h2]
  by_cases h3 : l ∈ HF
  · exact h1 l h3
  · have h4 : ∃ i ∈ HF, i ∉ holders S := by
      by_contra hno
      push Not at hno
      have h5 : HF = holders S := Finset.eq_of_subset_of_card_le hno hcard.le
      exact h3 (h5 ▸ mem_holders.mpr hl)
    obtain ⟨i, hi, hiS⟩ := h4
    have h5 := (hS i).2 l (by simpa [mem_holders] using hiS) hl
    rw [max_eq_left hE] at h5
    exact (h1 i hi).trans h5

/-- The statement of the exchange event: at the prices `D ≥ E ≥ 1` two worlds fit that differ only in the holders
`i` (first world, buys b) and `l` (second world, buys c); P holds in the first world and Q in the second one. -/
def ExchangeSolved (α ρ : Fin n → ℝ) : Prop :=
  ∀ (D E : ℝ) (S S' : World n) (i l : Fin n) (N : Bool → ℕ), 1 ≤ E → E ≤ D → Valid α ρ D E S → Valid α ρ D E S' →
    S'.side = S.side → i ≠ l → S.hold i = true → S.hold l = false → S'.hold i = false → S'.hold l = true →
    (∀ m, m ≠ i → m ≠ l → S'.hold m = S.hold m) → S.side i = false → S.side l = true →
    (∀ t k, Lev univ (sta D S) S.side E t k → N false ≤ cnt univ S.side false k → N true + 1 ≤ cnt univ S.side true k) →
    (∀ t k, Lev univ (sta D S') S'.side E t k → N true ≤ cnt univ S'.side true k →
      N false + 1 ≤ cnt univ S'.side false k) →
    GoodAt (W α ρ) ![(holders S).card, N false, N true]

/-- From one set to another one of the same size, exchanging one pair of elements at a time. -/
theorem hold_path (a b : Fin n → Bool)
    (hcard : (univ.filter fun l => a l = true).card = (univ.filter fun l => b l = true).card) :
    Relation.ReflTransGen (fun c d : Fin n → Bool => (∀ l, c l = a l ∨ c l = b l) ∧ (∀ l, d l = a l ∨ d l = b l) ∧
      ((univ.filter fun l => c l = true).card = (univ.filter fun l => b l = true).card ∧
        (univ.filter fun l => d l = true).card = (univ.filter fun l => b l = true).card) ∧
      ∃ i l, i ≠ l ∧ c i = true ∧ c l = false ∧ d i = false ∧ d l = true ∧ ∀ m, m ≠ i → m ≠ l → d m = c m) a b := by
  classical
  -- walk from any `c` between `a` and `b` with the right number of elements
  suffices H : ∀ m, ∀ c : Fin n → Bool, (∀ l, c l = a l ∨ c l = b l) →
      (univ.filter fun l => c l = true).card = (univ.filter fun l => b l = true).card →
      (univ.filter fun l => c l ≠ b l).card = m →
      Relation.ReflTransGen (fun c d : Fin n → Bool => (∀ l, c l = a l ∨ c l = b l) ∧ (∀ l, d l = a l ∨ d l = b l) ∧
      ((univ.filter fun l => c l = true).card = (univ.filter fun l => b l = true).card ∧
        (univ.filter fun l => d l = true).card = (univ.filter fun l => b l = true).card) ∧
      ∃ i l, i ≠ l ∧ c i = true ∧ c l = false ∧ d i = false ∧ d l = true ∧ ∀ m, m ≠ i → m ≠ l → d m = c m) c b by
    exact H _ a (fun _ => Or.inl rfl) hcard rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc hcb hm
    by_cases heq : c = b
    · rw [heq]
    · -- an element to give away and one to take
      have h1 : ∃ i, c i = true ∧ b i = false := by
        by_contra hno
        push Not at hno
        apply heq
        have h2 : (univ.filter fun l => c l = true) = univ.filter fun l => b l = true := by
          refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) hcb.ge
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          simpa using hno l hl
        funext l
        have h3 := Finset.ext_iff.mp h2 l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
        cases h4 : c l <;> cases h5 : b l <;> simp_all
      have h2 : ∃ l, c l = false ∧ b l = true := by
        by_contra hno
        push Not at hno
        apply heq
        have h2 : (univ.filter fun l => b l = true) = univ.filter fun l => c l = true := by
          refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) hcb.le
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          by_contra h3
          exact hno l (by simpa using h3) hl
        funext l
        have h3 := Finset.ext_iff.mp h2 l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
        cases h4 : c l <;> cases h5 : b l <;> simp_all
      obtain ⟨i, hi1, hi2⟩ := h1
      obtain ⟨l, hl1, hl2⟩ := h2
      have hil : i ≠ l := by rintro rfl; rw [hi1] at hl1; exact absurd hl1 (by simp)
      let d : Fin n → Bool := Function.update (Function.update c i false) l true
      have hdi : d i = false := by simp [d, Function.update_of_ne hil]
      have hdl : d l = true := by simp [d]
      have hdm : ∀ m, m ≠ i → m ≠ l → d m = c m := fun m h3 h4 => by
        simp [d, Function.update_of_ne h4, Function.update_of_ne h3]
      have hd : ∀ m, d m = a m ∨ d m = b m := by
        intro m
        by_cases h3 : m = i
        · rw [h3, hdi, hi2]; exact Or.inr rfl
        · by_cases h4 : m = l
          · rw [h4, hdl, hl2]; exact Or.inr rfl
          · rw [hdm m h3 h4]; exact hc m
      have hsplit : ∀ (p : Fin n → Bool) (s : Fin n → Bool), (univ.filter fun x => p x = s x).card =
          (if p i = s i then 1 else 0) + ((if p l = s l then 1 else 0) +
            (((univ.erase i).erase l).filter fun x => p x = s x).card) := by
        intro p s
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩)]
      have hrest : ∀ s : Fin n → Bool, (((univ.erase i).erase l).filter fun x => d x = s x).card =
          (((univ.erase i).erase l).filter fun x => c x = s x).card := by
        intro s
        congr 1
        refine Finset.filter_congr fun x hx => ?_
        have h3 := Finset.ne_of_mem_erase hx
        have h4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        rw [hdm x h4 h3]
      have hdcard : (univ.filter fun x => d x = true).card = (univ.filter fun x => c x = true).card := by
        rw [hsplit d (fun _ => true), hsplit c (fun _ => true), hrest (fun _ => true)]
        simp [hdi, hdl, hi1, hl1]
      refine Relation.ReflTransGen.head ⟨hc, hd, ⟨hcb, hdcard.trans hcb⟩, i, l, hil, hi1, hl1, hdi, hdl, hdm⟩ ?_
      have hlt : (univ.filter fun x => d x ≠ b x).card < m := by
        have h3 : ∀ p : Fin n → Bool, (univ.filter fun x => p x ≠ b x).card + (univ.filter fun x => p x = b x).card = n := by
          intro p
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => p x = b x)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          simp only [ne_eq]
          omega
        have h4 := h3 c; have h5 := h3 d
        have h6 := hsplit d b; have h7 := hsplit c b
        rw [hrest b] at h6
        simp only [hdi, hdl, hi2, hl2, ite_true] at h6
        simp only [hi1, hl1, hi2, hl2, Bool.true_eq_false, Bool.false_eq_true, ite_false] at h7
        omega
      exact ih _ hlt d hd (hdcard.trans hcb) rfl

/-- The `T` agents with the largest values of `f`. -/
theorem top_set (f : Fin n → ℝ) (T : ℕ) (hT : T ≤ n) :
    ∃ H : Finset (Fin n), H.card = T ∧ ∀ l ∉ H, ∀ l' ∈ H, f l ≤ f l' := by
  classical
  induction T with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ T ih =>
    obtain ⟨H, hc, hH⟩ := ih (by omega)
    have hne : (univ \ H).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (univ \ H) f hne
    have hpH : p ∉ H := (Finset.mem_sdiff.mp hp).2
    refine ⟨insert p H, by rw [Finset.card_insert_of_notMem hpH, hc], fun l hl l' hl' => ?_⟩
    rw [Finset.mem_insert, not_or] at hl
    rcases Finset.mem_insert.mp hl' with h | h
    · rw [h]; exact hmax l (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl.2⟩)
    · exact hH l hl.2 l' h

/-- At every price some world with `T` holders fits; the sides are chosen by `sd` where both fit. -/
theorem exists_val (α ρ : Fin n → ℝ) (E : ℝ) (T : ℕ) (hT : T ≤ n) :
    ∃ S : World n, (holders S).card = T ∧ Val α ρ S E ∧ ∀ l, E ≤ ρ l → S.side l = true := by
  classical
  obtain ⟨H, hc, hH⟩ := top_set (fun l => wv α ρ l (max E 1)) T hT
  refine ⟨⟨fun l => decide (l ∈ H), fun l => decide (E ≤ ρ l)⟩, ?_, fun l => ⟨⟨fun h => ?_, fun h => ?_⟩, fun l' h h' => ?_⟩,
    fun l hl => by simpa using hl⟩
  · rw [← hc]; congr 1; ext l; simp [holders]
  · simpa using h
  · have : ¬ E ≤ ρ l := by simpa using h
    exact (not_le.mp this).le
  · exact hH l (by simpa using h) l' (by simpa using h')

instance : Finite (World n) :=
  Finite.of_injective (fun S : World n => (S.hold, S.side)) fun S S' h => by
    cases S; cases S'; simp_all

/-- Relabelling the agents of a timetable. -/
theorem bad_perm {st : Fin n → ℝ} {fl : Fin n → Bool} {N : Bool → ℕ} {β : Bool} (π : Equiv.Perm (Fin n))
    (h : Bad univ st fl E N β) : Bad univ (fun l => st (π l)) (fun l => fl (π l)) E N β := by
  obtain ⟨t, k, hk, h1, h2⟩ := h
  have hc : ∀ γ, cnt univ (fun l => fl (π l)) γ (fun l => k (π l)) = cnt univ fl γ k := fun γ =>
    Equiv.sum_comp π (fun l => if fl l = γ then k l else 0)
  exact ⟨t, fun l => k (π l), fun l _ => hk (π l) (Finset.mem_univ _), by rw [hc]; exact h1, by rw [hc]; exact h2⟩

end EFX.Clock
