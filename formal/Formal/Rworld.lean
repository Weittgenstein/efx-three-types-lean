import Formal.LemmaM

/-!
# Worlds with a lower price for goods of type c (paper: Section "The last case", r-worlds)

Goods c cost `r` with `1 ≤ r ≤ E ≤ D`. Holders of a good a start at `D`, buyers of c without a good a at
`D - r (D / E)`, buyers of b without a good a at `0`. At the levels `t ≥ D` all contents of a state are accepted by
all agents (`rc_acc`). `cover_bk`, `cover_ck`, `blocked_r` are the inequalities for the insertion of goods b.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E r t : ℝ} {S : World n}

/-! ## Prices that fit one agent -/

theorem val_own {l : Fin n} {A C u : ℝ} (h1 : ρ l ≤ C) (h2 : α l ≤ A + u) (h3 : 0 ≤ u) (x : Fin 3 → ℕ)
    (hx : x 0 ≤ 1) : V (W α ρ) l x ≤ cost A C x + u := by
  have P : Pos (fun _ : Fin n => α l) (fun _ => ρ l) A C (fun _ => 1) (fun _ => u) :=
    ⟨fun _ => le_rfl, fun _ => by linarith, fun _ => by linarith, fun _ => h3⟩
  have h := val_price P l x hx
  rw [one_mul] at h
  exact h

theorem remove_own {l : Fin n} {A C u : ℝ} (h1 : ρ l ≤ C) (h2 : α l ≤ A + u) (h3 : 0 ≤ u) (x : Fin 3 → ℕ)
    (hx : x 0 ≤ 1) {g : Fin 3} (hg : 0 < x g) : V (W α ρ) l x - W α ρ l g ≤ cost A C x - price A C g + u := by
  have P : Pos (fun _ : Fin n => α l) (fun _ => ρ l) A C (fun _ => 1) (fun _ => u) :=
    ⟨fun _ => le_rfl, fun _ => by linarith, fun _ => by linarith, fun _ => h3⟩
  have h := remove_price P l x hx hg
  rw [one_mul] at h
  exact h

/-! ## The worlds -/

/-- Prices `1 ≤ r ≤ E ≤ D`. -/
structure RP (D E r : ℝ) : Prop where
  r1 : 1 ≤ r
  rE : r ≤ E
  ED : E ≤ D

namespace RP

variable (P : RP D E r)
include P

theorem r0 : 0 < r := zero_lt_one.trans_le P.r1
theorem E0 : 0 < E := P.r0.trans_le P.rE
theorem D0 : 0 < D := P.E0.trans_le P.ED
theorem d1 : 1 ≤ D / E := (one_le_div P.E0).mpr P.ED
theorem dE : E * (D / E) = D := mul_div_cancel₀ D P.E0.ne'
theorem rd : r * (D / E) ≤ D := by
  have := mul_le_mul_of_nonneg_right P.rE (zero_le_one.trans P.d1)
  rwa [P.dE] at this
theorem reta (t : ℝ) : r * ((t - D) / r) = t - D := mul_div_cancel₀ _ P.r0.ne'
theorem eta0 (ht : D ≤ t) : 0 ≤ (t - D) / r := div_nonneg (by linarith) P.r0.le

end RP

/-- The world fits the prices. -/
structure RV (α ρ : Fin n → ℝ) (D E r : ℝ) (S : World n) : Prop where
  b : ∀ l, S.side l = false → ρ l ≤ r
  c : ∀ l, S.side l = true → r ≤ ρ l
  h : ∀ l, S.hold l = true → D ≤ α l ∧ ρ l * (D / E) ≤ α l
  nb : ∀ l, S.hold l = false → S.side l = false → α l ≤ D
  nc : ∀ l, S.hold l = false → S.side l = true → E ≤ ρ l ∧ α l ≤ ρ l * (D / E)

/-- Starting times. -/
noncomputable def rst (D E r : ℝ) (S : World n) (l : Fin n) : ℝ :=
  if S.hold l then D else if S.side l then D - r * (D / E) else 0

/-- The value of agent `l` at the level `t`. -/
noncomputable def RU (α ρ : Fin n → ℝ) (D E r t : ℝ) (S : World n) (l : Fin n) : ℝ :=
  if S.side l then (if S.hold l then α l + ρ l * ((t - D) / r) else ρ l * ((t - D) / r + D / E))
  else (if S.hold l then α l + (t - D) else t)

theorem rst_nonneg (P : RP D E r) (S : World n) (l : Fin n) : 0 ≤ rst D E r S l := by
  unfold rst
  have := P.rd; have := P.D0
  split_ifs <;> linarith

/-- Buyers of b. -/
theorem bkind (h : RV α ρ D E r S) (t : ℝ) {l : Fin n} (hs : S.side l = false) :
    ∃ u, 0 ≤ u ∧ α l ≤ D + u ∧ RU α ρ D E r t S l = t + u ∧
      ∀ k : ℕ, V (W α ρ) l (cont S l k) = rst D E r S l + k + u := by
  cases hh : S.hold l
  · refine ⟨0, le_rfl, by linarith [h.nb l hh hs], by simp [RU, hs, hh], fun k => ?_⟩
    rw [V_W]; simp [cont, rst, hs, hh]
  · refine ⟨α l - D, by linarith [(h.h l hh).1], by linarith, ?_, fun k => ?_⟩
    · simp only [RU, hs, hh, ite_true, Bool.false_eq_true, ite_false]; ring
    · rw [V_W]; simp [cont, rst, hs, hh]; ring

/-- Buyers of c. -/
theorem ckind (P : RP D E r) (h : RV α ρ D E r S) (t : ℝ) {l : Fin n} (hs : S.side l = true) :
    ∃ u, 0 ≤ u ∧ α l ≤ ρ l * (D / E) + u ∧ D ≤ ρ l * (D / E) + u ∧
      RU α ρ D E r t S l = ρ l * ((t - D) / r + D / E) + u ∧
      ∀ k : ℕ, ∃ q : ℝ, V (W α ρ) l (cont S l k) = ρ l * q + u ∧ rst D E r S l + r * k = D - r * (D / E) + r * q := by
  cases hh : S.hold l
  · obtain ⟨h1, h2⟩ := h.nc l hh hs
    refine ⟨0, le_rfl, by linarith, ?_, by simp [RU, hs, hh], fun k => ⟨k, ?_, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans P.d1)
      rw [P.dE] at this; linarith
    · rw [V_W]; simp [cont, hs, hh]
    · simp [rst, hs, hh]
  · obtain ⟨h1, h2⟩ := h.h l hh
    refine ⟨α l - ρ l * (D / E), by linarith, by linarith, by linarith, ?_, fun k => ⟨k + D / E, ?_, ?_⟩⟩
    · simp only [RU, hs, hh, ite_true]; ring
    · rw [V_W]; simp [cont, hs, hh]; ring
    · simp only [rst, hh, ite_true]; ring

theorem ru_ge (P : RP D E r) (h : RV α ρ D E r S) (ht : D ≤ t) (l : Fin n) : t ≤ RU α ρ D E r t S l := by
  cases hs : S.side l
  · obtain ⟨u, h1, _, h3, _⟩ := bkind h t hs
    rw [h3]; linarith
  · obtain ⟨u, h1, _, h3, h4, _⟩ := ckind P h t hs
    have h5 := mul_le_mul_of_nonneg_right (h.c l hs) (P.eta0 ht)
    rw [P.reta] at h5
    rw [h4, mul_add]; linarith

/-- The own content is worth at least the value at the level. -/
theorem rl_own (P : RP D E r) (hρ : ∀ i, 0 ≤ ρ i) (h : RV α ρ D E r S) {l : Fin n} {k : ℕ}
    (hk : t ≤ rst D E r S l + pr r (S.side l) * k) : RU α ρ D E r t S l ≤ V (W α ρ) l (cont S l k) := by
  cases hs : S.side l
  · obtain ⟨u, _, _, h3, h4⟩ := bkind h t hs
    rw [hs, pr_false] at hk
    rw [h3, h4]; linarith
  · obtain ⟨u, _, _, _, h4, h5⟩ := ckind P h t hs
    obtain ⟨q, h6, h7⟩ := h5 k
    rw [hs, pr_true, h7] at hk
    rw [h4, h6]
    have h8 : r * ((t - D) / r + D / E) ≤ r * q := by rw [mul_add, P.reta]; linarith
    have := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h8 P.r0) (hρ l)
    linarith

/-! ## Acceptance -/

/-- The contents of a state at the level `t`. -/
def RC (D E r t : ℝ) (x : Fin 3 → ℕ) : Prop :=
  (x 0 = 0 ∧ x 2 = 0 ∧ (0 < x 1 → (x 1 : ℝ) - 1 ≤ t)) ∨
  (x 0 = 0 ∧ x 1 = 0 ∧ (0 < x 2 → D - r * (D / E) + r * ((x 2 : ℝ) - 1) ≤ t)) ∨
  (x 0 = 1 ∧ (0 < x 1 → D + ((x 1 : ℝ) - 1) + r * x 2 ≤ t) ∧ (x 1 = 0 → 0 < x 2 → D + r * ((x 2 : ℝ) - 1) ≤ t))

theorem RC.x0 {x : Fin 3 → ℕ} (h : RC D E r t x) : x 0 ≤ 1 := by
  rcases h with h | h | h <;> omega

theorem rc_cont {l : Fin n} {k : ℕ} (h : 0 < k → rst D E r S l + pr r (S.side l) * ((k : ℝ) - 1) ≤ t) :
    RC D E r t (cont S l k) := by
  unfold RC cont rst at *
  cases hh : S.hold l <;> cases hs : S.side l
  · left; simp [hh, hs] at h ⊢; exact fun h0 => by linarith [h h0]
  · right; left; simpa [hh, hs] using h
  · right; right; simp [hh, hs] at h ⊢; exact h
  · right; right; simp [hh, hs] at h ⊢; exact h

theorem rc_acc (P : RP D E r) (h : RV α ρ D E r S) (ht : D ≤ t) {x : Fin 3 → ℕ} (hx : RC D E r t x) (l : Fin n) :
    Acc (W α ρ) l x (RU α ρ D E r t S l) := by
  intro g hg
  have hr1 := P.r1; have hrE := P.rE; have hED := P.ED; have hrd := P.rd; have hd := P.d1
  cases hs : S.side l
  · obtain ⟨u, h1, h2, h3, _⟩ := bkind h t hs
    have h4 := remove_own (h.b l hs) h2 h1 x hx.x0 hg
    rw [h3]
    suffices h5 : cost D r x - price D r g ≤ t by linarith
    unfold cost
    rcases hx with ⟨x0, x2, hx⟩ | ⟨x0, x1, hx⟩ | ⟨x0, hx1, hx2⟩
    · fin_cases g
      · simp [x0] at hg
      · have := hx (by simpa using hg)
        simp [x0, x2]; linarith
      · simp [x2] at hg
    · fin_cases g
      · simp [x0] at hg
      · simp [x1] at hg
      · have := hx (by simpa using hg)
        simp [x0, x1]; linarith
    · have c0 : (0 : ℝ) ≤ x 2 := Nat.cast_nonneg _
      fin_cases g
      · simp only [x0, Fin.zero_eta, price_0]
        push_cast
        rcases Nat.eq_zero_or_pos (x 1) with h6 | h6
        · rcases Nat.eq_zero_or_pos (x 2) with h7 | h7
          · rw [h6, h7]; push_cast; linarith
          · rw [h6]; push_cast; linarith [hx2 h6 h7]
        · linarith [hx1 h6]
      · simp only [x0, Fin.mk_one, price_1]
        push_cast
        linarith [hx1 (by simpa using hg)]
      · simp only [x0, Fin.reduceFinMk, price_2]
        push_cast
        rcases Nat.eq_zero_or_pos (x 1) with h6 | h6
        · rw [h6]; push_cast; linarith [hx2 h6 (by simpa using hg)]
        · linarith [hx1 h6]
  · obtain ⟨u, h1, h2, h3, h4, _⟩ := ckind P h t hs
    have hρr := h.c l hs
    have hη := P.eta0 ht
    have hrη := P.reta t
    have hge := ru_ge P h ht l
    have h5 := remove_own (le_refl (ρ l)) h2 h1 x hx.x0 hg
    have hρ0 : 0 ≤ ρ l := by linarith
    have hρη := mul_nonneg hρ0 hη
    have hρd := mul_le_mul_of_nonneg_left hd hρ0
    set η := (t - D) / r with hηd
    -- an inequality for the numbers of goods c
    have key : ∀ y : ℝ, r * y ≤ r * η → ρ l * y ≤ ρ l * η := fun y hy =>
      mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hy P.r0) hρ0
    rcases hx with ⟨x0, x2, hx⟩ | ⟨x0, x1, hx⟩ | ⟨x0, hx1, hx2⟩
    · refine le_trans ?_ hge
      rw [V_W, x0, x2]
      fin_cases g
      · simp [x0] at hg
      · have := hx (by simpa using hg)
        simp; linarith
      · simp [x2] at hg
    · rw [h4]
      refine h5.trans ?_
      unfold cost
      fin_cases g
      · simp [x0] at hg
      · simp [x1] at hg
      · have h6 := hx (by simpa using hg)
        have h7 := key ((x 2 : ℝ) - 1 - D / E) (by rw [hrη]; linarith)
        simp only [x0, x1, Fin.reduceFinMk, price_2]
        push_cast; linarith
    · rw [h4]
      refine h5.trans ?_
      unfold cost
      have hb : 0 < x 1 → (x 1 : ℝ) - 1 + ρ l * x 2 ≤ ρ l * η := by
        intro h6
        have h7 := hx1 h6
        have h8 : (1 : ℝ) ≤ x 1 := by exact_mod_cast h6
        have h9 : 0 ≤ r * (η - x 2) := by rw [mul_sub, hrη]; linarith
        have h10 : r * (η - x 2) ≤ ρ l * (η - x 2) :=
          mul_le_mul_of_nonneg_right hρr (nonneg_of_mul_nonneg_right h9 P.r0)
        rw [mul_sub, mul_sub, hrη] at h10
        linarith
      have hc : x 1 = 0 → 0 < x 2 → ρ l * ((x 2 : ℝ) - 1) ≤ ρ l * η := fun h6 h7 =>
        key _ (by rw [hrη]; linarith [hx2 h6 h7])
      fin_cases g
      · simp only [x0, Fin.zero_eta, price_0]
        push_cast
        rcases Nat.eq_zero_or_pos (x 1) with h6 | h6
        · rcases Nat.eq_zero_or_pos (x 2) with h7 | h7
          · rw [h6, h7]; push_cast; linarith
          · rw [h6]; push_cast; linarith [hc h6 h7]
        · linarith [hb h6]
      · simp only [x0, Fin.mk_one, price_1]
        push_cast
        linarith [hb (by simpa using hg)]
      · simp only [x0, Fin.reduceFinMk, price_2]
        push_cast
        rcases Nat.eq_zero_or_pos (x 1) with h6 | h6
        · rw [h6]; push_cast; linarith [hc h6 (by simpa using hg)]
        · linarith [hb h6]

/-- **A state with the right totals at a level `t ≥ D` is a solution.** -/
theorem good_of_lev (P : RP D E r) (hρ : ∀ i, 0 ≤ ρ i) (h : RV α ρ D E r S) (ht : D ≤ t) {k : Fin n → ℕ}
    (hk : Lev univ (rst D E r S) S.side r t k) :
    GoodAt (W α ρ) ![(univ.filter fun l => S.hold l = true).card, cnt univ S.side false k, cnt univ S.side true k] := by
  obtain ⟨h0, h1, h2⟩ := sum_cont S univ k
  refine goodAt_of_contents (fun l => cont S l (k l)) (fun g => ?_) (RU α ρ D E r t S)
    (fun l => rl_own P hρ h (hk l (Finset.mem_univ _)).2)
    (fun i l _ => rc_acc P h ht (rc_cont (hk l (Finset.mem_univ _)).1) i)
  fin_cases g
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-! ## The insertion of goods b -/

/-- `τ` is the time of the content `x`. -/
def RT (D E r : ℝ) (x : Fin 3 → ℕ) (τ : ℝ) : Prop :=
  (x 0 = 0 ∧ x 2 = 0 ∧ τ = x 1) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ τ = D - r * (D / E) + r * x 2) ∨
    (x 0 = 1 ∧ τ = D + x 1 + r * x 2)

theorem rt_cont (l : Fin n) (k : ℕ) : RT D E r (cont S l k) (rst D E r S l + pr r (S.side l) * k) := by
  unfold RT cont rst
  cases hh : S.hold l <;> cases hs : S.side l
  · left; simp
  · right; left; simp
  · right; right; simp
  · right; right; simp

theorem cover_bk (P : RP D E r) {i : Fin n} {u τi τ : ℝ} {x y : Fin 3 → ℕ} (h1 : ρ i ≤ r) (h2 : α i ≤ D + u)
    (h3 : 0 ≤ u) (hy : V (W α ρ) i y = τi + u) (hx : RT D E r x τ) :
    V (W α ρ) i x ≤ V (W α ρ) i y - (τi - τ) := by
  have hrd := P.rd
  have h0 : x 0 ≤ 1 := by rcases hx with h | h | h <;> omega
  have h4 := val_own h1 h2 h3 x h0
  suffices h5 : cost D r x ≤ τ by rw [hy]; linarith
  unfold cost
  rcases hx with ⟨x0, x2, hx⟩ | ⟨x0, x1, hx⟩ | ⟨x0, hx⟩
  · rw [hx, x0, x2]; push_cast; linarith
  · rw [hx, x0, x1]; push_cast; linarith
  · rw [hx, x0]; push_cast; linarith

theorem cover_ck (P : RP D E r) {i : Fin n} {u q τi τ : ℝ} {x y : Fin 3 → ℕ} (h1 : r ≤ ρ i)
    (h2 : α i ≤ ρ i * (D / E) + u) (h3 : 0 ≤ u) (h4 : D ≤ ρ i * (D / E) + u) (hq : D / E ≤ q)
    (hy : V (W α ρ) i y = ρ i * q + u) (hτ : τi = D - r * (D / E) + r * q) (hx : RT D E r x τ) (hlt : τ < τi) :
    V (W α ρ) i x ≤ V (W α ρ) i y - (τi - τ) := by
  have hr0 := P.r0
  have h0 : x 0 ≤ 1 := by rcases hx with h | h | h <;> omega
  -- the numbers of goods c compared
  have key : ∀ z o : ℝ, 0 ≤ o → r * z + o < r * q → r * (q - z) - o ≤ ρ i * (q - z) - o := by
    intro z o ho hz
    have : 0 ≤ q - z := by
      by_contra hno
      have := mul_neg_of_pos_of_neg hr0 (not_le.mp hno)
      linarith [mul_sub r q z]
    linarith [mul_le_mul_of_nonneg_right h1 this]
  rcases hx with ⟨x0, x2, hx⟩ | ⟨x0, x1, hx⟩ | ⟨x0, hx⟩
  · rw [hy, V_W, x0, x2, hτ, hx]
    push_cast
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hq)
    linarith [mul_sub r q (D / E), mul_sub (ρ i) q (D / E)]
  · have h5 := val_own (le_refl (ρ i)) h2 h3 x h0
    unfold cost at h5
    rw [x0, x1] at h5
    push_cast at h5
    have h6 := key (x 2) 0 le_rfl (by linarith)
    rw [hy, hτ, hx]
    linarith [mul_sub r q (x 2 : ℝ), mul_sub (ρ i) q (x 2 : ℝ)]
  · have h5 := val_own (le_refl (ρ i)) h2 h3 x h0
    unfold cost at h5
    rw [x0] at h5
    push_cast at h5
    have h6 := key (x 2 + D / E) (x 1) (Nat.cast_nonneg _) (by rw [mul_add]; linarith)
    rw [hy, hτ, hx]
    linarith [mul_sub r q (x 2 + D / E : ℝ), mul_sub (ρ i) q (x 2 + D / E : ℝ), mul_add r (x 2 : ℝ) (D / E),
      mul_add (ρ i) (x 2 : ℝ) (D / E)]

/-- **A blocked source is late.** -/
theorem blocked_r (P : RP D E r) (h : RV α ρ D E r S) (ht : D ≤ t) {B : Fin n → Fin 3 → ℕ}
    {σ : Equiv.Perm (Fin n)} {q : Fin n → ℕ} (hge : ∀ l, RU α ρ D E r t S l ≤ ut (W α ρ) B 1 σ q l)
    (hst : Stuck (W α ρ) B 1 σ q) {Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) B 1 σ q j Y) (hc : RC D E r t (B Y))
    {τ : ℝ} (hτ : RT D E r (B Y) τ) : r < 1 + q Y + (τ - t) := by
  have hr1 := P.r1; have hrE := P.rE; have hED := P.ED; have hrd := P.rd; have hd := P.d1
  have hrη := P.reta t
  obtain ⟨l, ⟨ha, hal, _, hb⟩ | ⟨hc2, hl, _, hb⟩⟩ := block_b hst hY
  · -- a good a is the least one for `l`
    have hhl : S.hold l = false := by
      by_contra hno
      have := (h.h l (by simpa using hno)).1
      linarith
    have hU := hge l
    rcases hτ with hτ | hτ | ⟨y0, hτ⟩
    · omega
    · omega
    rcases hc with hc | hc | ⟨_, hc1, hc2⟩
    · omega
    · omega
    rw [V_W, y0] at hb
    push_cast at hb
    have z0 : (0 : ℝ) ≤ B Y 2 := Nat.cast_nonneg _
    cases hs : S.side l
    · obtain ⟨u, h1, _, h3, _⟩ := bkind h t hs
      rw [h3] at hU
      have := mul_le_mul_of_nonneg_right (h.b l hs) z0
      rw [hτ]; linarith
    · obtain ⟨u, h1, _, _, h4, _⟩ := ckind P h t hs
      rw [h4] at hU
      have hρr := h.c l hs
      set η := (t - D) / r with hη
      have h5 : r * (B Y 2 : ℝ) ≤ r * (η + 1) := by
        rw [mul_add, hrη]
        rcases Nat.eq_zero_or_pos (B Y 1) with h6 | h6
        · rcases Nat.eq_zero_or_pos (B Y 2) with h7 | h7
          · rw [h7]; push_cast; linarith
          · linarith [hc2 h6 h7]
        · have h8 : (1 : ℝ) ≤ B Y 1 := by exact_mod_cast h6
          linarith [hc1 h6]
      have h6 : 0 ≤ η + 1 - B Y 2 := by linarith [le_of_mul_le_mul_left h5 P.r0]
      have h7 := mul_nonneg (sub_nonneg.mpr hρr) h6
      have h8 := mul_le_mul_of_nonneg_left hd (show 0 ≤ ρ l by linarith)
      have e1 : (ρ l - r) * (η + 1 - B Y 2) = ρ l * η + ρ l - ρ l * B Y 2 - r * η - r + r * B Y 2 := by ring
      rw [hτ]
      linarith [mul_add (ρ l) η (D / E)]
  · -- a good c is the least one for `l`
    have hs : S.side l = false := by
      by_contra hno
      have := h.c l (by simpa using hno)
      linarith
    obtain ⟨u, h1, h2, h3, _⟩ := bkind h t hs
    have hU := hge l
    rw [h3] at hU
    have hz1 : (1 : ℝ) ≤ B Y 2 := by exact_mod_cast hc2
    have h5 := mul_le_mul_of_nonneg_right (h.b l hs) (sub_nonneg.mpr hz1)
    rw [V_W] at hb
    rcases hτ with hτ | ⟨y0, y1, hτ⟩ | ⟨y0, hτ⟩
    · omega
    · rw [y0, y1] at hb
      push_cast at hb
      rw [hτ]
      linarith [mul_sub r (B Y 2 : ℝ) 1, mul_sub (ρ l) (B Y 2 : ℝ) 1]
    · rw [y0] at hb
      push_cast at hb
      rw [hτ]
      linarith [mul_sub r (B Y 2 : ℝ) 1, mul_sub (ρ l) (B Y 2 : ℝ) 1]

end EFX.Clock
