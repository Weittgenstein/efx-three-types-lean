import Mathlib.Algebra.MvPolynomial.Funext
import Formal.WL2b
import Formal.Top

/-!
# The main theorem: EFX for three types of goods

* `exchange_solved` : for generic values the exchange events are solved (`Ev.good`).
* `GenW`, `exists_gen` : generic values; every matrix of values has generic positive matrices nearby.
* `good_generic`, `goodAt_closed`, `goodAt_three` : generic values, limits, all nonnegative values.
* `three_types` : **`n ≥ 1` agents, three types of goods with any multiplicities, additive nonnegative values: a
  complete EFX0 allocation exists.** `three_types_goods` : the same for any finite set of goods on which the values
  have at most three different columns.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ}

/-! ## The exchange events -/

/-- Generic values in units of b. -/
structure Gen (α ρ : Fin n → ℝ) : Prop where
  r1 : ∀ m, ρ m ≠ 1
  ar : ∀ l, ρ l ≠ α l
  e1 : ∀ i l, i ≠ l → ρ l * α i ≠ α l
  em : ∀ i l m, i ≠ l → ρ m * α l ≠ ρ l * α i

/-- **The exchange events are solved.** -/
theorem exchange_solved (hα : ∀ i, 0 < α i) (hρ : ∀ i, 0 < ρ i) (hG : Gen α ρ) : ExchangeSolved α ρ := by
  classical
  intro D E S S' i l N h1E hED hS hS' hside hil hi hl hi' hl' hoth hsi hsl hP hQ
  have hE0 : 0 < E := by linarith
  have hD0 : 0 < D := by linarith
  have hli : lamb E ρ i = 1 := lamb_b hE0 hS hsi
  have hlc : lamb E ρ l * E = ρ l := lamb_c hE0 hS hsl
  have hai : α i = D := by
    have h1 := hS'.other i hi'
    have h2 := hS.holder i hi
    rw [hli, one_mul] at h1 h2
    exact le_antisymm h1 h2
  have hal : α l = lamb E ρ l * D := le_antisymm (hS.other l hl) (hS'.holder l hl')
  have key : α l * E = ρ l * α i := by rw [hal, hai, ← hlc]; ring
  have hE1 : 1 < E := lt_of_le_of_ne h1E fun h => hG.e1 i l hil (by rw [← key, ← h, mul_one])
  have hED' : E < D := lt_of_le_of_ne hED fun h => hG.ar l (by
    rw [hai, ← h] at key; exact (mul_right_cancel₀ hE0.ne' key).symm)
  have hne : ∀ m, ρ m ≠ E := fun m h => hG.em i l m hil (by rw [h, ← key]; ring)
  let Sp : World n := ⟨fun m => S.hold m || S'.hold m, S.side⟩
  have hSl : ∀ m, m ≠ l → Sp.hold m = S.hold m := by
    intro m hm
    by_cases h : m = i
    · simp [Sp, h, hi]
    · simp [Sp, hoth m h hm]
  have hSi : ∀ m, m ≠ i → Sp.hold m = S'.hold m := by
    intro m hm
    by_cases h : m = l
    · simp [Sp, h, hl']
    · simp [Sp, hoth m hm h]
  have hpi : Sp.hold i = true := by simp [Sp, hi]
  have hpl : Sp.hold l = true := by simp [Sp, hl']
  have hV : Valid α ρ D E Sp := by
    refine ⟨hS.c_side, hS.b_side, fun m hm => ?_, fun m hm => ?_⟩
    · by_cases h : m = l
      · rw [h]; exact hS'.holder l hl'
      · rw [hSl m h] at hm; exact hS.holder m hm
    · by_cases h : m = l
      · rw [h, hpl] at hm; exact absurd hm (by simp)
      · rw [hSl m h] at hm; exact hS.other m hm
  have C : Ctx α ρ D E Sp i l :=
    { E1 := hE1, ED := hED', val := hV, hi := hpi, hl := hpl, si := hsi, sl := hsl, ai := hai, al := hal
      bs := fun m h => lt_of_le_of_ne (hS.b_side m h) (hne m)
      cs := fun m h => lt_of_le_of_ne (hS.c_side m h) (hne m).symm
      r1 := hG.r1, r0 := fun m => (hρ m).le, a0 := fun m => (hα m).le }
  have H : Ev α ρ D E Sp i l ![(holders S).card, N false, N true] :=
    { C := C
      h0 := by
        have h1 : (univ.filter fun m => Sp.hold m = true) = insert l (holders S) := by
          ext m
          unfold holders
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : m = l
          · simp [h, hpl]
          · simp [h, hSl m h]
        rw [h1, Finset.card_insert_of_notMem (by unfold holders; simp [hl])]
        rfl
      hP := fun t k ht hk hb => by
        have hk₁ : Lev univ (sta D S) S.side E t (Function.update k l ⌈t / E⌉₊) := by
          intro m _
          by_cases h : m = l
          · subst h
            have h1 := Nat.ceil_lt_add_one (div_nonneg ht hE0.le)
            have h2 := Nat.le_ceil (t / E)
            rw [div_le_iff₀ hE0] at h2
            have h3 : E * ((⌈t / E⌉₊ : ℝ) - 1) ≤ E * (t / E) := mul_le_mul_of_nonneg_left (by linarith) hE0.le
            rw [mul_div_cancel₀ _ hE0.ne'] at h3
            simp only [Function.update_self, sta, hl, hsl, pr_true, Bool.false_eq_true, ite_false, zero_add]
            exact ⟨fun _ => h3, by linarith⟩
          · rw [Function.update_of_ne h]
            have h1 := hk m (Finset.mem_univ _)
            unfold sta at h1 ⊢
            rw [hSl m h] at h1; exact h1
        change N false ≤ cnt univ S.side false k at hb
        show N true + 1 + k l ≤ cnt univ S.side true k + _
        have h1 := hP t _ hk₁ (by
          rw [cnt_upd, hsl]; rw [cnt_univ_erase _ _ _ l, hsl] at hb; simpa using hb)
        rw [cnt_upd, hsl] at h1
        rw [cnt_univ_erase _ _ _ l, hsl]
        simp only [ite_true] at h1 ⊢
        omega
      hQ := fun t k ht hk hb => by
        have hk₁ : Lev univ (sta D S') S'.side E t (Function.update k i ⌈t⌉₊) := by
          intro m _
          by_cases h : m = i
          · subst h
            have h1 := Nat.ceil_lt_add_one ht
            have h2 := Nat.le_ceil t
            simp only [Function.update_self, sta, hi', hside, hsi, pr_false, Bool.false_eq_true, ite_false, zero_add,
              one_mul]
            exact ⟨fun _ => by linarith, h2⟩
          · rw [Function.update_of_ne h]
            have h1 := hk m (Finset.mem_univ _)
            unfold sta at h1 ⊢
            rw [hSi m h] at h1; rw [hside]; exact h1
        change N true ≤ cnt univ S.side true k at hb
        show N false + 1 + k i ≤ cnt univ S.side false k + _
        have h1 := hQ t _ hk₁ (by
          rw [hside, cnt_upd, hsi]; rw [cnt_univ_erase _ _ _ i, hsi] at hb; simpa using hb)
        rw [hside, cnt_upd, hsi] at h1
        rw [cnt_univ_erase _ _ _ i, hsi]
        simp only [ite_true] at h1 ⊢
        omega }
  exact H.good

/-! ## Generic values -/

/-- Products of three values are different if one of the entries occurs on one side only. -/
def GenW (w : Fin n → Fin 3 → ℝ) : Prop :=
  ∀ p q : Fin 3 → Fin n × Fin 3, (∃ x, ∀ y, q y ≠ p x) →
    ∏ x, w (p x).1 (p x).2 ≠ ∏ x, w (q x).1 (q x).2

/-- **Generic values exist near any values.** -/
theorem exists_gen (w : Fin n → Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w' : Fin n → Fin 3 → ℝ, (∀ i t, w i t < w' i t ∧ w' i t < w i t + δ) ∧ GenW w' := by
  classical
  let I := (Fin 3 → Fin n × Fin 3) × (Fin 3 → Fin n × Fin 3)
  let P : I → MvPolynomial (Fin n × Fin 3) ℝ := fun c =>
    if ∃ x, ∀ y, c.2 y ≠ c.1 x then ∏ x, MvPolynomial.X (c.1 x) - ∏ x, MvPolynomial.X (c.2 x) else 1
  have hP : ∀ c, P c ≠ 0 := by
    intro c
    by_cases h : ∃ x, ∀ y, c.2 y ≠ c.1 x
    · simp only [P, h, ite_true]
      obtain ⟨x, hx⟩ := h
      intro h0
      have h1 := congrArg (MvPolynomial.eval fun z => if z = c.1 x then (0 : ℝ) else 1) h0
      simp only [map_sub, map_prod, MvPolynomial.eval_X, map_zero] at h1
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp), Finset.prod_eq_one fun y _ => by simp [hx y]] at h1
      norm_num at h1
    · simp only [P, h, ite_false]; exact one_ne_zero
  have hQ : ∏ c, P c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hP c
  have hex : ∃ x ∈ Set.pi Set.univ (fun z : Fin n × Fin 3 => Set.Ioo (w z.1 z.2) (w z.1 z.2 + δ)),
      MvPolynomial.eval x (∏ c, P c) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hQ (MvPolynomial.funext_set (fun z : Fin n × Fin 3 => Set.Ioo (w z.1 z.2) (w z.1 z.2 + δ))
      (fun z => Set.Ioo_infinite (lt_add_of_pos_right _ hδ)) fun x hx => by rw [hno x hx, map_zero])
  obtain ⟨x, hx, hx2⟩ := hex
  refine ⟨fun i t => x (i, t), fun i t => ?_, fun p q hpq h => ?_⟩
  · have := hx (i, t) (Set.mem_univ _); exact ⟨this.1, this.2⟩
  · rw [map_prod] at hx2
    have h1 := Finset.prod_ne_zero_iff.mp hx2 (p, q) (Finset.mem_univ _)
    simp only [P, hpq, ite_true, map_sub, map_prod, MvPolynomial.eval_X] at h1
    exact h1 (sub_eq_zero.mpr h)

namespace GenW

variable {w : Fin n → Fin 3 → ℝ} (h : GenW w)
include h

theorem three {z₁ z₂ z₃ y₁ y₂ y₃ : Fin n × Fin 3} (h1 : y₁ ≠ z₁) (h2 : y₂ ≠ z₁) (h3 : y₃ ≠ z₁) :
    w z₁.1 z₁.2 * w z₂.1 z₂.2 * w z₃.1 z₃.2 ≠ w y₁.1 y₁.2 * w y₂.1 y₂.2 * w y₃.1 y₃.2 := by
  have := h ![z₁, z₂, z₃] ![y₁, y₂, y₃] ⟨0, fun y => by fin_cases y <;> simpa⟩
  simpa [Fin.prod_univ_three] using this

theorem two {z₁ z₂ y₁ y₂ : Fin n × Fin 3} (h1 : y₁ ≠ z₁) (h2 : y₂ ≠ z₁) :
    w z₁.1 z₁.2 * w z₂.1 z₂.2 ≠ w y₁.1 y₁.2 * w y₂.1 y₂.2 := fun h0 =>
  h.three (z₂ := z₂) (z₃ := y₁) h1 h2 h1 (by rw [h0])

theorem one {z₁ y₁ : Fin n × Fin 3} (h1 : y₁ ≠ z₁) : w z₁.1 z₁.2 ≠ w y₁.1 y₁.2 := fun h0 =>
  h.two (z₂ := y₁) h1 h1 (by rw [h0])

theorem dist (hw : ∀ i t, 0 < w i t) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Dist (fun i => w i a / w i b) (fun i => w i c / w i b) where
  ar := fun i l h0 => by
    rw [div_eq_div_iff (hw i b).ne' (hw l b).ne'] at h0
    exact h.two (z₁ := (i, a)) (z₂ := (l, b)) (y₁ := (l, c)) (y₂ := (i, b)) (by simp [hac.symm]) (by simp [hab.symm]) h0
  aa := fun i l hil h0 => by
    rw [div_eq_div_iff (hw i b).ne' (hw l b).ne'] at h0
    exact h.two (z₁ := (i, a)) (z₂ := (l, b)) (y₁ := (l, a)) (y₂ := (i, b)) (by simp [hil.symm]) (by simp [hab.symm]) h0
  rr := fun i l hil h0 => by
    rw [div_eq_div_iff (hw i b).ne' (hw l b).ne'] at h0
    exact h.two (z₁ := (i, c)) (z₂ := (l, b)) (y₁ := (l, c)) (y₂ := (i, b)) (by simp [hil.symm]) (by simp [hbc]) h0

theorem gen (hw : ∀ i t, 0 < w i t) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Gen (fun i => w i a / w i b) (fun i => w i c / w i b) where
  r1 := fun m h0 => by
    rw [div_eq_one_iff_eq (hw m b).ne'] at h0
    exact h.one (z₁ := (m, c)) (y₁ := (m, b)) (by simp [hbc]) h0
  ar := fun l h0 => by
    rw [div_left_inj₀ (hw l b).ne'] at h0
    exact h.one (z₁ := (l, c)) (y₁ := (l, a)) (by simp [hac]) h0
  e1 := fun i l hil h0 => by
    have h1 := (hw i b).ne'; have h2 := (hw l b).ne'
    have h3 : w i a * w l c = w l a * w i b := by field_simp at h0; linarith
    exact h.two (z₁ := (i, a)) (z₂ := (l, c)) (y₁ := (l, a)) (y₂ := (i, b)) (by simp [hil.symm]) (by simp [hab.symm]) h3
  em := fun i l m hil h0 => by
    have h1 := (hw i b).ne'; have h2 := (hw l b).ne'; have h3 := (hw m b).ne'
    have h4 : w i a * w l c * w m b = w m c * w l a * w i b := by field_simp at h0; linarith
    exact h.three (z₁ := (i, a)) (z₂ := (l, c)) (z₃ := (m, b)) (y₁ := (m, c)) (y₂ := (l, a)) (y₃ := (i, b))
      (by simp [hac.symm]) (by simp [hil.symm]) (by simp [hab.symm]) h4

end GenW

/-- **Generic positive values**, count matrices. -/
theorem good_generic (hn : 0 < n) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 < w i t) (hG : GenW w) (s : Fin 3 → ℕ) :
    GoodAt w s := by
  classical
  choose τ hτ using fun i => Finite.exists_max (fun t => w i t)
  refine goodAt_of_contested hn w (fun i t => (hw i t).le) τ hτ (fun s ⟨t, h1, h2⟩ => ?_) s
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 t
  have hσ : σ 0 = t := Equiv.swap_apply_left 0 t
  set a := σ 0 with ha
  set b := σ 1 with hb
  set c := σ 2 with hc
  have hab : a ≠ b := fun h => absurd (σ.injective h) (by decide)
  have hac : a ≠ c := fun h => absurd (σ.injective h) (by decide)
  have hbc : b ≠ c := fun h => absurd (σ.injective h) (by decide)
  by_cases hsb : s b = 0
  · exact goodAt_two hn w (fun i t => (hw i t).le) s b hsb
  by_cases hsc : s c = 0
  · exact goodAt_two hn w (fun i t => (hw i t).le) s c hsc
  refine goodAt_perm σ ?_
  have e : (fun u => s (σ u)) = ![s a, s b, s c] := by funext u; fin_cases u <;> rfl
  rw [e]
  refine goodAt_scale (w' := W (fun i => w i a / w i b) (fun i => w i c / w i b)) (fun i => w i b) (fun i => hw i b)
    (fun i u => ?_) ?_
  · have h3 := (hw i b).ne'
    fin_cases u
    · show w i a = w i b * (w i a / w i b); field_simp
    · show w i b = w i b * 1; ring
    · show w i c = w i b * (w i c / w i b); field_simp
  have hα : ∀ i, 0 < w i a / w i b := fun i => div_pos (hw i a) (hw i b)
  have hρ : ∀ i, 0 < w i c / w i b := fun i => div_pos (hw i c) (hw i b)
  have hq1 : (fun i => w i a / w i b / (w i c / w i b)) = fun i => w i a / w i c := by
    funext i; exact div_div_div_cancel_right₀ (hw i b).ne' _ _
  have hq2 : (fun i => 1 / (w i c / w i b)) = fun i => w i b / w i c := by
    funext i; exact one_div_div _ _
  have hfav : favCount τ t ≤ n := by
    have := Finset.card_le_univ (univ.filter fun j => τ j = t)
    simpa [favCount] using this
  have hG1 := exchange_solved hα hρ (hG.gen hw hab hac hbc)
  have hG2 := exchange_solved hρ hα (hG.gen hw hbc.symm hac.symm hab.symm)
  have hG3 := exchange_solved (fun i => div_pos (hw i a) (hw i c)) (fun i => div_pos (hw i b) (hw i c))
    (hG.gen hw hac hab hbc.symm)
  have hG4 := exchange_solved (fun i => div_pos (hw i b) (hw i c)) (fun i => div_pos (hw i a) (hw i c))
    (hG.gen hw hbc hab.symm hac.symm)
  refine contested hα hρ (by omega) (hG.dist hw hab hac hbc) (by rw [hq1, hq2]; exact hG.dist hw hac hab hbc.symm)
    hG1 hG2 (by rw [hq1, hq2]; exact hG3) (by rw [hq1, hq2]; exact hG4) (T := s a) (by rw [hσ]; exact h1) ?_
    (fun β => if β then s c else s b) (by simp; omega) (by simp; omega)
  refine lt_of_lt_of_le (by rw [hσ]; exact h2) (Finset.card_le_card fun i hi => ?_)
  have h4 : τ i = t := (Finset.mem_filter.mp hi).2
  have h5 : ∀ u, u ≠ a → w i u < w i a := fun u hu => by
    refine lt_of_le_of_ne (by rw [hσ, ← h4]; exact hτ i u) fun h6 => ?_
    exact hG.one (z₁ := (i, u)) (y₁ := (i, a)) (by simp [hu.symm]) h6
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (h5 c hac.symm) (hw i b)
  · rw [lt_div_iff₀ (hw i b), one_mul]; exact h5 b hab.symm

/-! ## Limits -/

/-- The set of values with an EFX0 count matrix of given sizes is closed. -/
theorem goodAt_closed {K : Type*} [Fintype K] [DecidableEq K] (s : K → ℕ) :
    IsClosed {w : Fin n → K → ℝ | GoodAt w s} := by
  classical
  let F : Set (Fin n → K → ℕ) := {B | ∀ t, ∑ j, B j t = s t}
  have hF : F.Finite := by
    refine Set.Finite.subset (Set.finite_Iic (fun (_ : Fin n) (t : K) => s t)) fun B hB j t => ?_
    show B j t ≤ s t
    rw [← hB t]
    exact Finset.single_le_sum (f := fun j => B j t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h1 : {w : Fin n → K → ℝ | GoodAt w s} = ⋃ B ∈ F, {w | TypedEFX' w B} := by
    ext w
    simp only [GoodAt, F, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h1]
  refine hF.isClosed_biUnion fun B _ => ?_
  have h2 : {w : Fin n → K → ℝ | TypedEFX' w B} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), ⋂ c, ⋂ (_ : 0 < B j c),
      {w : Fin n → K → ℝ | (∑ c', w i c' * (B j c' : ℝ)) - w i c ≤ ∑ c', w i c' * (B i c' : ℝ)} := by
    ext w
    simp only [TypedEFX', Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h2]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun c =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- **Main theorem**, count matrices. -/
theorem goodAt_three (hn : 0 < n) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 ≤ w i t) (s : Fin 3 → ℕ) : GoodAt w s := by
  have h1 : w ∈ closure {w : Fin n → Fin 3 → ℝ | GoodAt w s} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w', h2, h3⟩ := exists_gen w (half_pos hε)
    refine ⟨w', good_generic hn w' (fun i t => lt_of_le_of_lt (hw i t) (h2 i t).1) h3 s, ?_⟩
    refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun i => (dist_pi_le_iff (half_pos hε).le).mpr fun t => ?_)
      (half_lt_self hε)
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [(h2 i t).1])]
    linarith [(h2 i t).2]
  rw [(goodAt_closed s).closure_eq] at h1
  exact h1

/-! ## Allocations -/

/-- **Main theorem.** `n ≥ 1` agents, three types of goods with any multiplicities, additive nonnegative values: a
complete EFX0 allocation exists. -/
theorem three_types (hn : 0 < n) (sizes : Fin 3 → ℕ) (w : Fin n → Fin 3 → ℝ) (hw : ∀ i t, 0 ≤ w i t) :
    ∃ owner : EFX.Goods sizes → Fin n, EFX.IsEFX0 (fun i g => w i g.1) owner := by
  classical
  obtain ⟨B, hcol, hB⟩ := goodAt_three hn w hw sizes
  obtain ⟨owner, hown⟩ := EFX.realizable sizes B hcol
  refine ⟨owner, fun i j hij g hg => ?_⟩
  have h1 : 0 < B j g.1 := by
    rw [← hown]
    unfold EFX.count
    exact Finset.card_pos.mpr ⟨g, by simp [hg]⟩
  have h2 := hB i j hij g.1 h1
  rw [← hown] at h2
  rw [EFX.val_typed w Sigma.fst owner i j, EFX.val_typed w Sigma.fst owner i i]
  exact h2

/-- **Main theorem** for any finite set of goods on which the agents' values have at most three different columns. -/
theorem three_types_goods (hn : 0 < n) {G : Type*} [Fintype G] (v : Fin n → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (τ : G → Fin 3) (hτ : ∀ g g', τ g = τ g' → ∀ i, v i g = v i g') : ∃ owner : G → Fin n, IsEFX0 v owner := by
  classical
  let sizes : Fin 3 → ℕ := fun t => Fintype.card {g // τ g = t}
  let w : Fin n → Fin 3 → ℝ := fun i t => if h : ∃ g, τ g = t then v i h.choose else 0
  have hw : ∀ i t, 0 ≤ w i t := fun i t => by
    by_cases h : ∃ g, τ g = t
    · simp only [w, h, dite_true]; exact hv _ _
    · simp only [w, h, dite_false]; exact le_rfl
  have hvw : ∀ i g, v i g = w i (τ g) := fun i g => by
    have h : ∃ g', τ g' = τ g := ⟨g, rfl⟩
    simp only [w, h, dite_true]
    exact hτ _ _ h.choose_spec.symm i
  let e : G ≃ EFX.Goods sizes :=
    (Equiv.sigmaFiberEquiv τ).symm.trans (Equiv.sigmaCongrRight fun t => Fintype.equivFin {g // τ g = t})
  have he : ∀ g, (e g).1 = τ g := fun g => rfl
  obtain ⟨owner, ho⟩ := three_types hn sizes w hw
  refine ⟨fun g => owner (e g), ?_⟩
  have hval : ∀ i j, EFX.val v (fun g => owner (e g)) i j = EFX.val (fun i (g : EFX.Goods sizes) => w i g.1) owner i j := by
    intro i j
    unfold EFX.val bundle
    exact Finset.sum_equiv e (fun g => by simp) (fun g _ => by show v i g = w i (e g).1; rw [he, ← hvw])
  intro i j hij g hg
  rw [hval, hval]
  have h1 : v i g = w i (e g).1 := by rw [he, ← hvw]
  rw [h1]
  exact ho i j hij (e g) hg

end EFX.Clock
