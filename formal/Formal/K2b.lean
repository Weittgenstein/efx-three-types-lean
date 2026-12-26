import Formal.K1

/-!
# The windows M2 and K2b (paper: "Window 3" and "Window 2")

`l₀` holds a good of type a and buys c; a b-side agent `κ` takes `c^v b^q`, its position goes to `i₀`.
`M2` : `κ` takes all the rest. `K2b_window` : `κ` takes as few goods b as it needs, the others are inserted.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E t : ℝ} {S : World n} {i₀ l₀ κ : Fin n} {k : Fin n → ℕ}

/-- `κ` on the c-side takes `c^w b^q` and `l₀` the position of `κ`; nothing is left. -/
theorem direct_c (C : Ctx α ρ D E S i₀ l₀) (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (hs : S.side κ = true)
    {q w : ℕ} (need : Ub α ρ D E t κ ≤ q + ρ κ * w)
    (acc : ∀ l, l ≠ κ → Acc (W α ρ) l ![0, q, w] (Ub α ρ D E t l)) {N : Fin 3 → ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (h1 : N 1 = cnt univ S.side false k + q)
    (h2 : N 2 + k l₀ = cnt univ S.side true k + w) : GoodAt (W α ρ) N := by
  have hT := win_typed C ht C.hl C.u_l (hs.trans C.sl.symm) hk (by rw [V_W]; simpa using need) acc
  refine ⟨winB S k κ l₀ ![0, q, w], fun g => ?_, hT⟩
  have h3 := winB_sum (S := S) (k := k) (κ := κ) (δ := l₀) (X := ![0, q, w]) g
  obtain ⟨h4, h5, h6⟩ := sum_cont S univ k
  fin_cases g
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h3 ⊢
    rw [h4] at h3
    have h9 : cont S l₀ (k l₀) 0 = 1 := by simp [cont, C.hl]
    omega
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one] at h3 ⊢
    rw [h5] at h3
    have h9 : cont S l₀ (k l₀) 1 = 0 := by simp [cont, C.sl]
    simp at h3; omega
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at h3 ⊢
    rw [h6] at h3
    have h9 : cont S l₀ (k l₀) 2 = k l₀ := by simp [cont, C.sl]
    omega

theorem totals_b (C : Ctx α ρ D E S i₀ l₀) {q v L : ℕ} {N : Fin 3 → ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card)
    (h1 : N 1 + k i₀ = cnt univ S.side false k + (q + L)) (h2 : N 2 = cnt univ S.side true k + v) (g : Fin 3) :
    ∑ m, winB S k κ i₀ ![0, q, v] m g + (if g = 1 then L else 0) = N g := by
  have h3 := winB_sum (S := S) (k := k) (κ := κ) (δ := i₀) (X := ![0, q, v]) g
  obtain ⟨h4, h5, h6⟩ := sum_cont S univ k
  fin_cases g
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h3 ⊢
    rw [h4] at h3
    have h9 : cont S i₀ (k i₀) 0 = 1 := by simp [cont, C.hi]
    simp; omega
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one] at h3 ⊢
    rw [h5] at h3
    have h9 : cont S i₀ (k i₀) 1 = k i₀ := by simp [cont, C.si]
    simp at h3 ⊢; omega
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at h3 ⊢
    rw [h6] at h3
    have h9 : cont S i₀ (k i₀) 2 = 0 := by simp [cont, C.si]
    simp at h3 ⊢; omega

/-- **The window M2**: `κ` on the b-side takes everything that is left, `i₀` the position of `κ`. -/
theorem direct_b (C : Ctx α ρ D E S i₀ l₀) (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (hs : S.side κ = false)
    {f v : ℕ} (need : Ub α ρ D E t κ ≤ f + ρ κ * v)
    (acc : ∀ l, l ≠ κ → Acc (W α ρ) l ![0, f, v] (Ub α ρ D E t l)) {N : Fin 3 → ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (h1 : N 1 + k i₀ = cnt univ S.side false k + f)
    (h2 : N 2 = cnt univ S.side true k + v) : GoodAt (W α ρ) N :=
  ⟨winB S k κ i₀ ![0, f, v], fun g => by
      simpa using totals_b (κ := κ) (k := k) C (q := f) (v := v) (L := 0) h0 (by simpa using h1) h2 g,
    win_typed C ht C.hi C.u_i (hs.trans C.si.symm) hk (by rw [V_W]; simpa using need) acc⟩

/-- Hypotheses of the window K2b, with the owner `κ` of the special content and its number `q` of goods b. -/
structure K2H (α ρ : Fin n → ℝ) (D E t : ℝ) (S : World n) (i₀ l₀ κ : Fin n) (k : Fin n → ℕ) (f v q : ℕ) : Prop where
  C : Ctx α ρ D E S i₀ l₀
  ht : 0 ≤ t
  hk : Lev univ (sta D S) S.side E t k
  sκ : S.side κ = false
  v1 : 1 ≤ v
  need : Ub α ρ D E t κ ≤ q + ρ κ * v
  qf : q ≤ f
  few : 0 < q → (q : ℝ) - 1 < Ub α ρ D E t κ - ρ κ * v
  least : ∀ g, S.side g = false → Ub α ρ D E t κ - ρ κ * v ≤ Ub α ρ D E t g - ρ g * v
  H4 : ∀ g, S.side g = false → f + ρ g * ((v : ℝ) - 1) ≤ Ub α ρ D E t g
  ab : (∀ l, S.side l = true → f - 1 + ρ l * v < Ub α ρ D E t l) ∨
    ∀ l, S.side l = true → Ub α ρ D E t κ - ρ κ * v < Ub α ρ D E t l - ρ l * v
  due : ∃ j, S.side j = true ∧ sta D S j + E * k j = t

namespace K2H

variable {f v q : ℕ} (H : K2H α ρ D E t S i₀ l₀ κ k f v q)
include H

theorem v1R : (1 : ℝ) ≤ v := by exact_mod_cast H.v1

/-- Few goods are left to insert. -/
theorem small : (f : ℝ) - q ≤ ρ κ := by
  have h1 := H.H4 κ H.sκ
  have h2 := H.need
  linarith [show ρ κ * ((v : ℝ) - 1) = ρ κ * v - ρ κ by ring]

/-- The base is EFX0. -/
theorem acc (l : Fin n) (_ : l ≠ κ) : Acc (W α ρ) l ![0, q, v] (Ub α ρ D E t l) := by
  have hqf : (q : ℝ) ≤ f := by exact_mod_cast H.qf
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hb : 0 < q → (q : ℝ) - 1 + ρ l * v ≤ Ub α ρ D E t l := by
    intro hq
    have h1 := H.few hq
    cases hs : S.side l
    · linarith [H.least l hs]
    · rcases H.ab with h | h
      · linarith [h l hs]
      · linarith [h l hs]
  have hc : (q : ℝ) + ρ l * ((v : ℝ) - 1) ≤ Ub α ρ D E t l := by
    have e1 : ρ l * ((v : ℝ) - 1) = ρ l * v - ρ l := by ring
    cases hs : S.side l
    · linarith [H.H4 l hs]
    · have h1 := H.C.c1 hs
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rcases H.ab with h | h
        · linarith [h l hs]
        · have h2 := h l hs
          have h3 := H.small
          have h4 := H.H4 κ H.sκ
          have h5 := H.C.bs κ H.sκ
          have h6 := H.C.cs l hs
          have h7 : (q : ℝ) = 0 := by exact_mod_cast h0
          have h8 : ρ κ * ((v : ℝ) - 1) = ρ κ * v - ρ κ := by ring
          linarith
      · linarith [hb h0]
  intro g hg
  rw [V_W]
  fin_cases g
  · simp at hg
  · have h0 : 0 < q := by simpa using hg
    have := hb h0
    simp; linarith
  · simp
    linarith [show ρ l * ((v : ℝ) - 1) = ρ l * v - ρ l by ring]

theorem typed : TypedEFX' (W α ρ) (winB S k κ i₀ ![0, q, v]) :=
  win_typed H.C H.ht H.C.hi H.C.u_i (H.sκ.trans H.C.si.symm) H.hk (by rw [V_W]; simpa using H.need) H.acc

variable {σ : Equiv.Perm (Fin n)} {r : Fin n → ℕ}

/-- **Window K2b, core**: there is no stuck state. -/
theorem contra (st : St (W α ρ) (winB S k κ i₀ ![0, q, v]) 1 σ r)
    (stuck : Stuck (W α ρ) (winB S k κ i₀ ![0, q, v]) 1 σ r) (lam : ∑ X, r X + q + 1 ≤ f) : False := by
  classical
  have C := H.C
  set B := winB S k κ i₀ ![0, q, v] with hB
  have hss : S.side κ = S.side i₀ := H.sκ.trans C.si.symm
  have hge0 : ∀ l, Ub α ρ D E t l ≤ V (W α ρ) l (B l) :=
    win_ge C C.hi C.u_i hss H.hk (by rw [V_W]; simpa using H.need)
  have hge : ∀ l, Ub α ρ D E t l ≤ ut (W α ρ) B 1 σ r l := fun l => (hge0 l).trans (st.ge C.hw l)
  have lamR : (∑ X, (r X : ℝ)) + q + 1 ≤ f := by exact_mod_cast lam
  have hrle : ∀ X, (r X : ℝ) ≤ ∑ X, (r X : ℝ) := fun X =>
    Finset.single_le_sum (f := fun X => (r X : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ X)
  have hBκ : ∀ l, V (W α ρ) l (B κ) = q + ρ l * v := fun l => by rw [hB, winB_self, V_W]; simp
  -- the special content is not a source
  have hκ : ¬ ∀ j, ¬ Env (W α ρ) B 1 σ r j κ := by
    intro hY
    obtain ⟨l, h1 | ⟨_, hl, _, hb⟩⟩ := block_b stuck hY
    · have := h1.1
      rw [hB, winB_self] at this
      exact absurd this (by simp)
    · rw [hBκ] at hb
      have h2 := H.H4 l (C.side_of_poor hl)
      linarith [hge l, hrle κ, show ρ l * ((v : ℝ) - 1) = ρ l * v - ρ l by ring]
  -- levels
  let e : Fin n → ℝ := fun X => if X = κ then q - (Ub α ρ D E t κ - ρ κ * v) else cost D E (B X) - t
  have eκ : e κ = q - (Ub α ρ D E t κ - ρ κ * v) := by simp [e]
  have ene : ∀ X, X ≠ κ → e X = cost D E (B X) - t := fun X hX => by simp only [e, ite_eq_right hX]
  have hval : ∀ m, m ≠ κ → V (W α ρ) m (B m) = Ub α ρ D E t m + lamb E ρ m * e m := fun m hm => by
    rw [hB, win_val C C.hi C.u_i hss hm, ene m hm]; unfold Ub; ring
  have hge0' : ∀ m, m ≠ κ → 0 ≤ e m := fun m hm => by
    rw [ene m hm]; linarith [win_cost (X := ![0, q, v]) (δ := i₀) C H.hk hm]
  have hvalκ : V (W α ρ) κ (B κ) = Ub α ρ D E t κ + e κ := by rw [hBκ, eκ]; ring
  have hown : ∀ m, m ≠ κ → Ub α ρ D E t m + e m ≤ V (W α ρ) m (B m) := fun m hm => by
    rw [hval m hm]
    linarith [le_mul_of_one_le_left (hge0' m hm) (C.lam1 m)]
  -- a due position of type c
  obtain ⟨j, hj, hjt⟩ := H.due
  have hjκ : j ≠ κ := by rintro rfl; rw [H.sκ] at hj; exact absurd hj (by simp)
  have hji : j ≠ i₀ := by rintro rfl; rw [C.si] at hj; exact absurd hj (by simp)
  have ej : e j = 0 := by
    rw [ene j hjκ, hB, winB_of_ne hjκ, Equiv.swap_apply_of_ne_of_ne hjκ hji, cost_cont, hj, pr_true, hjt, sub_self]
  -- the covering condition
  have hcov : ∀ i X, e j < e i → Uses (W α ρ) B 1 σ r i X → e X < e i →
      V (W α ρ) i (B X) ≤ V (W α ρ) i (B i) - (e i - e X) := by
    intro i X _ hu hlt
    have hiX : X ≠ i := by rintro rfl; exact lt_irrefl _ hlt
    by_cases hX : X = κ
    · have hi : i ≠ κ := fun h => hiX (hX.trans h.symm)
      rw [hX, hBκ]
      have h1 := hown i hi
      cases hs : S.side i
      · have h2 := H.least i hs
        rw [eκ]; linarith
      · rcases H.ab with h | h
        · exfalso
          have h2 := st.uses_lt C.hw hu hiX
          rw [hX, V_cur_b, hBκ] at h2
          linarith [h i hs, hge0 i, hrle κ]
        · have h2 := h i hs
          rw [eκ]; linarith
    · have h1 := val_price C.P i (B X) (winB_0_le hX)
      have h2 : lamb E ρ i * cost D E (B X) + surp D E α ρ i = Ub α ρ D E t i + lamb E ρ i * e X := by
        rw [ene X hX]; unfold Ub; ring
      rw [h2] at h1
      by_cases hi : i = κ
      · rw [hi, hvalκ]
        rw [hi, C.lam_b H.sκ, one_mul] at h1
        linarith
      · rw [hval i hi]
        have h3 : e i - e X ≤ lamb E ρ i * (e i - e X) := le_mul_of_one_le_left (by linarith) (C.lam1 i)
        linarith [show lamb E ρ i * (e i - e X) = lamb E ρ i * e i - lamb E ρ i * e X by ring]
  obtain ⟨Y, hY, hmin⟩ := exists_min_source (lt_of_le_of_lt (Nat.zero_le _) κ.isLt) stuck e
  have hYκ : Y ≠ κ := by rintro rfl; exact hκ hY
  have h1 := cover_sum C.hw st stuck (fun _ => rfl) e j hcov Y hmin
  obtain ⟨l, t0, _, ht0, hlt, _, hbl⟩ := stuck.block Y hY
  have h2 := blocked_cost C.P C.ED.le (T := t) (hge l) (winB_0_le hYκ) ht0 hlt hbl
  rw [ej, ene Y hYκ] at h1
  have h3 : (∑ X, (r X : ℝ)) = r Y + ∑ X ∈ univ.erase Y, (r X : ℝ) :=
    (Finset.add_sum_erase univ _ (Finset.mem_univ Y)).symm
  linarith [H.small, C.bs κ H.sκ]

theorem good {N : Fin 3 → ℕ} (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card)
    (h1 : N 1 + k i₀ = cnt univ S.side false k + f) (h2 : N 2 = cnt univ S.side true k + v) : GoodAt (W α ρ) N := by
  have hqf := H.qf
  obtain ⟨σ, r, hst, hsum | ⟨hlt, hstuck⟩⟩ := insertion H.C.hw H.typed 1 (f - q)
  · refine goodAt_of_st hst N fun g => ?_
    rw [hsum]
    exact totals_b H.C h0 (by omega) h2 g
  · exact (H.contra hst hstuck (by omega)).elim

end K2H

/-- **The window K2b**, with the hypotheses as they arise in the case table. -/
theorem K2b_window (C : Ctx α ρ D E S i₀ l₀) (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {f v : ℕ}
    (v1 : 1 ≤ v) (hC2 : ∃ g, S.side g = false ∧ Ub α ρ D E t g ≤ f + ρ g * v)
    (H4 : ∀ g, S.side g = false → f + ρ g * ((v : ℝ) - 1) ≤ Ub α ρ D E t g)
    (ab : (∀ l, S.side l = true → f - 1 + ρ l * v < Ub α ρ D E t l) ∨
      ∃ g, S.side g = false ∧ ∀ l, S.side l = true → Ub α ρ D E t g - ρ g * v < Ub α ρ D E t l - ρ l * v)
    (due : ∃ j, S.side j = true ∧ sta D S j + E * k j = t) {N : Fin 3 → ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (h1 : N 1 + k i₀ = cnt univ S.side false k + f)
    (h2 : N 2 = cnt univ S.side true k + v) : GoodAt (W α ρ) N := by
  classical
  obtain ⟨κ, hκ, hmin⟩ := (univ.filter fun g => S.side g = false).exists_min_image
    (fun g => Ub α ρ D E t g - ρ g * v) ⟨i₀, by simp [C.si]⟩
  have sκ : S.side κ = false := by simpa using hκ
  have least : ∀ g, S.side g = false → Ub α ρ D E t κ - ρ κ * v ≤ Ub α ρ D E t g - ρ g * v := fun g hg =>
    hmin g (by simp [hg])
  obtain ⟨g₁, hg₁, hg₁'⟩ := hC2
  have hqf : ⌈Ub α ρ D E t κ - ρ κ * v⌉₊ ≤ f := Nat.ceil_le.mpr (by linarith [least g₁ hg₁])
  have H : K2H α ρ D E t S i₀ l₀ κ k f v ⌈Ub α ρ D E t κ - ρ κ * v⌉₊ :=
    { C := C, ht := ht, hk := hk, sκ := sκ, v1 := v1, qf := hqf, least := least, H4 := H4, due := due
      need := by linarith [Nat.le_ceil (Ub α ρ D E t κ - ρ κ * v)]
      few := fun h => by
        have h3 := Nat.ceil_lt_add_one (Nat.ceil_pos.mp h).le
        linarith
      ab := by
        rcases ab with h | ⟨g, hg, h⟩
        · exact Or.inl h
        · exact Or.inr fun l hl => lt_of_le_of_lt (least g hg) (h l hl) }
  exact H.good h0 h1 h2

end EFX.Clock
