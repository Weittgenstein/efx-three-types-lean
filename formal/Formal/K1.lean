import Formal.Window

/-!
# The window K1 (paper: "Window 1")

`i₀` holds a good of type a and buys b; a c-side agent `κ` takes `c^w b^q`, its position goes to `l₀`; the other
loose goods of type b are inserted. `K1H` collects the hypotheses, `K1S` a stuck state of the insertion process in
which all goods of type b that are due have been given; it is contradictory (`K1S.contra`).
The number `h` is 0 for a window after the event and 1 for a window before the purchase of a good c.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E t : ℝ} {S : World n} {i₀ l₀ κ : Fin n} {k : Fin n → ℕ} {Q w q h : ℕ}

/-- Hypotheses of the window K1. -/
structure K1H (α ρ : Fin n → ℝ) (D E t : ℝ) (S : World n) (i₀ l₀ κ : Fin n) (k : Fin n → ℕ) (Q w q h : ℕ) :
    Prop where
  C : Ctx α ρ D E S i₀ l₀
  ht : 0 ≤ t
  hk : Lev univ (sta D S) S.side E t k
  sκ : S.side κ = true
  w1 : 1 ≤ w
  wx : k l₀ + h ≤ w
  h1 : h ≤ 1
  need : Ub α ρ D E t κ ≤ q + ρ κ * w
  acc : ∀ l, l ≠ κ → Acc (W α ρ) l ![0, q, w] (Ub α ρ D E t l)
  H2 : ∀ l, S.side l = true → Q + ρ l * ((w : ℝ) - 1) ≤ Ub α ρ D E t l
  H3 : ∀ g, S.side g = false → Q + k i₀ + ρ g * ((w : ℝ) - h - k l₀) ≤ Ub α ρ D E t g
  hx : h = 1 → 0 < k l₀ → D + E * ((k l₀ : ℝ) - 1) < t

/-- A stuck state of the insertion process of the window K1. -/
structure K1S (α ρ : Fin n → ℝ) (D E t : ℝ) (S : World n) (i₀ l₀ κ : Fin n) (k : Fin n → ℕ) (Q w q h : ℕ)
    (σ : Equiv.Perm (Fin n)) (r : Fin n → ℕ) : Prop where
  H : K1H α ρ D E t S i₀ l₀ κ k Q w q h
  hb : ∀ m, S.side m = false → t < sta D S m + k m
  st : St (W α ρ) (winB S k κ l₀ ![0, q, w]) 1 σ r
  stuck : Stuck (W α ρ) (winB S k κ l₀ ![0, q, w]) 1 σ r
  lam : ∑ X, r X + q + 1 ≤ Q

namespace K1S

variable {σ : Equiv.Perm (Fin n)} {r : Fin n → ℕ} (K : K1S α ρ D E t S i₀ l₀ κ k Q w q h σ r)
include K

local notation "𝔹" => winB S k κ l₀ ![0, q, w]
local notation "𝔭" => Equiv.swap κ l₀
local notation "𝔲" => ut (W α ρ) (winB S k κ l₀ ![0, q, w]) 1 σ r
local notation "𝔳" => Ub α ρ D E t

theorem hss : S.side κ = S.side l₀ := K.H.sκ.trans K.H.C.sl.symm

theorem rle (X : Fin n) : (r X : ℝ) + q + 1 ≤ Q := by
  have h1 : r X ≤ ∑ X, r X := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
  have := K.lam
  have : r X + q + 1 ≤ Q := by omega
  exact_mod_cast this

theorem rle2 {X Y : Fin n} (hXY : X ≠ Y) : (r X : ℝ) + r Y + q + 1 ≤ Q := by
  have h1 : r X + r Y ≤ ∑ X, r X := by
    rw [← Finset.sum_pair (f := r) hXY]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have := K.lam
  have : r X + r Y + q + 1 ≤ Q := by omega
  exact_mod_cast this

theorem ge0 (l : Fin n) : 𝔳 l ≤ V (W α ρ) l (𝔹 l) :=
  win_ge K.H.C K.H.C.hl K.H.C.u_l K.hss K.H.hk (by rw [V_W]; simpa using K.H.need) l

theorem ge (l : Fin n) : 𝔳 l ≤ 𝔲 l := (K.ge0 l).trans (K.st.ge K.H.C.hw l)

theorem hy : t < D + k i₀ := by
  have := K.hb i₀ K.H.C.si
  simpa [sta, K.H.C.hi] using this

theorem lx : 0 < k l₀ → D + E * ((k l₀ : ℝ) - 1) ≤ t := by
  have := (K.H.hk l₀ (Finset.mem_univ _)).1
  simpa [sta, K.H.C.hl, K.H.C.sl] using this

theorem lx' : t ≤ D + E * k l₀ := by
  have := (K.H.hk l₀ (Finset.mem_univ _)).2
  simpa [sta, K.H.C.hl, K.H.C.sl] using this

theorem yx : E * ((k l₀ : ℝ) - 1) < k i₀ := by
  have hE := K.H.C.E0
  have hy0 : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (k l₀) with h0 | h0
  · rw [h0]; push_cast; linarith
  · linarith [K.lx h0, K.hy]

theorem wxR : (k l₀ : ℝ) + h ≤ w := by exact_mod_cast K.H.wx
theorem w1R : (1 : ℝ) ≤ w := by exact_mod_cast K.H.w1

theorem h3i : Q + k i₀ + ρ i₀ * ((w : ℝ) - h - k l₀) ≤ t := by
  have := K.H.H3 i₀ K.H.C.si
  rwa [K.H.C.ub_i] at this

theorem Qy : (Q : ℝ) + k i₀ ≤ t := by
  have h1 := K.h3i
  have h2 := mul_nonneg (K.H.C.r0 i₀) (show (0 : ℝ) ≤ (w : ℝ) - h - k l₀ by linarith [K.wxR])
  linarith

theorem Ew : E * ((w : ℝ) - 1) ≤ t := by
  have h1 := K.H.H2 l₀ K.H.C.sl
  rw [K.H.C.ub_l, ← K.H.C.lam_c K.H.C.sl] at h1
  have h2 : lamb E ρ l₀ * (E * ((w : ℝ) - 1)) ≤ lamb E ρ l₀ * t := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  exact le_of_mul_le_mul_left h2 (zero_lt_one.trans_le (K.H.C.lam1 l₀))

/-- The inequality (H2) also holds for the poor agents. -/
theorem poor_ge {l : Fin n} (hl : ρ l < 1) : Q + ρ l * ((w : ℝ) - 1) ≤ 𝔳 l := by
  have h1 := K.H.H3 l (K.H.C.side_of_poor hl)
  have hr := K.H.C.r0 l
  have hE := K.H.C.E1
  have hy0 : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
  suffices h2 : ρ l * ((k l₀ : ℝ) + h - 1) ≤ k i₀ by
    have : ρ l * ((w : ℝ) - 1) = ρ l * ((w : ℝ) - h - k l₀) + ρ l * ((k l₀ : ℝ) + h - 1) := by ring
    linarith
  rcases Nat.eq_zero_or_pos (k l₀) with h0 | h0
  · rw [h0]
    have h3 : (h : ℝ) ≤ 1 := by exact_mod_cast K.H.h1
    have : ρ l * (((0 : ℕ) : ℝ) + h - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr (by push_cast; linarith)
    linarith
  · have h4 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp K.H.h1 with h5 | h5
    · rw [h5]; push_cast
      have h6 := K.yx
      have h7 : ρ l * ((k l₀ : ℝ) + 0 - 1) ≤ 1 * ((k l₀ : ℝ) + 0 - 1) :=
        mul_le_mul_of_nonneg_right hl.le (by linarith)
      have h8 : 1 * ((k l₀ : ℝ) - 1) ≤ E * ((k l₀ : ℝ) - 1) := mul_le_mul_of_nonneg_right hE.le (by linarith)
      linarith
    · have h6 := K.H.hx h5 h0
      have h8 : 1 * ((k l₀ : ℝ) - 1) ≤ E * ((k l₀ : ℝ) - 1) := mul_le_mul_of_nonneg_right hE.le (by linarith)
      have h9 : (k l₀ : ℝ) < k i₀ + 1 := by linarith [K.hy]
      have h10 : k l₀ ≤ k i₀ := by
        have : k l₀ < k i₀ + 1 := by exact_mod_cast h9
        omega
      have h11 : (k l₀ : ℝ) ≤ k i₀ := by exact_mod_cast h10
      rw [h5]; push_cast
      have h12 : ρ l * ((k l₀ : ℝ) + 1 - 1) ≤ 1 * ((k l₀ : ℝ) + 1 - 1) :=
        mul_le_mul_of_nonneg_right hl.le (by linarith)
      linarith

/-- (i) The special content is not a source. -/
theorem kap_env : ¬ ∀ j, ¬ Env (W α ρ) 𝔹 1 σ r j κ := by
  intro hY
  obtain ⟨l, h1 | h1⟩ := block_b K.stuck hY
  · have := h1.1
    rw [winB_self] at this
    exact absurd this (by simp)
  · obtain ⟨_, hl, _, hb⟩ := h1
    rw [winB_self, V_W] at hb
    have h2 := K.poor_ge hl
    have h3 := K.ge l
    have h4 := K.rle κ
    simp at hb
    linarith

/-- (ii) c-piles are not sources. -/
theorem pile_c {Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) 𝔹 1 σ r j Y) (hne : Y ≠ κ) (hh : S.hold (𝔭 Y) = false)
    (hs : S.side (𝔭 Y) = true) : False := by
  obtain ⟨l, h1 | h1⟩ := block_b K.stuck hY
  · have := h1.1
    rw [winB_of_ne hne, cont_0, hh] at this
    exact absurd this (by simp)
  · obtain ⟨h2, hl, _, hb⟩ := h1
    rw [winB_of_ne hne, cont_2] at h2
    rw [winB_of_ne hne, V_cont, hh, hs] at hb
    simp only [Bool.false_eq_true, ite_false, ite_true, zero_add] at hb
    set c := k (𝔭 Y) with hc
    have hcpos : 0 < c := h2.2
    have hlev : E * ((c : ℝ) - 1) ≤ t := by
      have := (K.H.hk (𝔭 Y) (Finset.mem_univ _)).1 hcpos
      simpa [sta, hh, hs] using this
    have h3 := K.poor_ge hl
    have h4 := K.ge l
    have h5 := K.rle2 hne
    have hr0 := K.H.C.r0 l
    have hE := K.H.C.E1
    have hrk : (0 : ℝ) ≤ r κ := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have h6 : (q : ℝ) + r κ < ρ l * ((c : ℝ) - w) := by
      have : ρ l * ((c : ℝ) - w) = ρ l * c - ρ l * ((w : ℝ) - 1) - ρ l := by ring
      linarith
    have h7 : w < c := by
      by_contra hno
      have : (c : ℝ) ≤ w := by exact_mod_cast not_lt.mp hno
      have := mul_nonpos_of_nonneg_of_nonpos hr0 (show (c : ℝ) - w ≤ 0 by linarith)
      linarith
    -- the need of `κ`
    have h8 : lamb E ρ κ * (t - E * w) ≤ q := by
      have h9 := K.H.C.lam_le_ub (t := t) κ
      have h10 := K.H.need
      rw [← K.H.C.lam_c K.H.sκ] at h10
      have : lamb E ρ κ * (t - E * w) = lamb E ρ κ * t - lamb E ρ κ * E * w := by ring
      linarith
    have hlk := K.H.C.lam1 κ
    have h11 : (c : ℝ) - w ≤ (c : ℝ) - w := le_rfl
    have h12 : ρ l * ((c : ℝ) - w) ≤ 1 * ((c : ℝ) - w) :=
      mul_le_mul_of_nonneg_right hl.le (by have : (w : ℝ) < c := by exact_mod_cast h7
                                           linarith)
    rcases Nat.lt_or_ge (w + 1) c with h13 | h13
    · -- at least two goods more than in the special content
      have h14 : (w : ℝ) + 2 ≤ c := by exact_mod_cast h13
      have h15 : E * ((c : ℝ) - 1 - w) ≤ t - E * w := by
        have : E * ((c : ℝ) - 1 - w) = E * ((c : ℝ) - 1) - E * w := by ring
        linarith
      have h16 : (1 : ℝ) * ((c : ℝ) - 1 - w) < E * ((c : ℝ) - 1 - w) :=
        mul_lt_mul_of_pos_right hE (by linarith)
      have h17 : t - E * w ≤ lamb E ρ κ * (t - E * w) := le_mul_of_one_le_left (by linarith) hlk
      have h18 : (c : ℝ) < q + w + 1 := by linarith
      have h19 : c < q + w + 1 := by exact_mod_cast h18
      have h20 : (c : ℝ) ≤ q + w := by exact_mod_cast (show c ≤ q + w by omega)
      linarith
    · -- one good more: the special content is bare and nobody envies it
      have h14 : c = w + 1 := by omega
      have h15 : (c : ℝ) = w + 1 := by exact_mod_cast h14
      rw [h15] at h12 h6 hlev
      have h16 : (q : ℝ) + r κ < 1 := by linarith
      have h17 : q + r κ < 1 := by exact_mod_cast h16
      have hq : q = 0 := by omega
      have hrk0 : r κ = 0 := by omega
      have h18 : t ≤ E * w := by
        by_contra hno
        push Not at hno
        have : 0 < lamb E ρ κ * (t - E * w) := mul_pos (by linarith) (by linarith)
        rw [hq] at h8; push_cast at h8; linarith
      apply K.kap_env
      rintro j ⟨_, hj⟩
      rw [V_cur_b, winB_self, V_W, hrk0] at hj
      simp at hj
      have hq' : (q : ℝ) = 0 := by exact_mod_cast hq
      have h19 := K.ge j
      have h20 := K.H.C.lam_le_ub (t := t) j
      have h21 : ρ j * w ≤ lamb E ρ j * E * w := mul_le_mul_of_nonneg_right (K.H.C.P.rho j) (Nat.cast_nonneg _)
      have h22 : lamb E ρ j * E * w = lamb E ρ j * t := by
        have : t = E * w := le_antisymm h18 (by linarith)
        rw [this]; ring
      linarith

theorem tok_le {p p' : Fin n} (hp : S.hold p = true) (sp : S.side p = false) (hp' : S.hold p' = true)
    (sp' : S.side p' = false) : k p ≤ k p' := by
  by_contra hno
  push Not at hno
  have h1 := (K.H.hk p (Finset.mem_univ _)).1 (by omega)
  have h2 := K.hb p' sp'
  simp only [sta, hp, hp', sp, pr_false, ite_true] at h1 h2
  have h3 : (k p' : ℝ) + 1 ≤ k p := by exact_mod_cast hno
  linarith

theorem tok_eq {p : Fin n} (hp : S.hold p = true) (sp : S.side p = false) : k p = k i₀ :=
  le_antisymm (K.tok_le hp sp K.H.C.hi K.H.C.si) (K.tok_le K.H.C.hi K.H.C.si hp sp)

theorem pile_eq {p : Fin n} (hp : S.hold p = false) (sp : S.side p = false) : k p = ⌊t⌋₊ + 1 := by
  have h2 := K.hb p sp
  simp only [sta, hp, Bool.false_eq_true, ite_false, zero_add] at h2
  have h3 : 0 < k p := by
    have : (0 : ℝ) < k p := lt_of_le_of_lt K.H.ht h2
    exact_mod_cast this
  have h1 := (K.H.hk p (Finset.mem_univ _)).1 h3
  simp only [sta, hp, sp, pr_false, Bool.false_eq_true, ite_false, zero_add, one_mul] at h1
  have : ⌊t⌋₊ = k p - 1 := by
    rw [Nat.floor_eq_iff K.H.ht, Nat.cast_sub h3]
    push_cast
    exact ⟨h1, by linarith⟩
  omega

/-- (iii) and the summary: a source is a token with at least one good of type c. -/
theorem source {Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) 𝔹 1 σ r j Y) :
    Y ≠ κ ∧ S.hold (𝔭 Y) = true ∧ S.side (𝔭 Y) = true ∧ 1 ≤ k (𝔭 Y) := by
  have hne : Y ≠ κ := by rintro rfl; exact K.kap_env hY
  -- contents without c are not blocked
  have hfree : ¬ (0 < 𝔹 Y 2) → False := by
    intro h2
    obtain ⟨l, h1 | h1⟩ := block_b K.stuck hY
    · obtain ⟨h0, _, _, hb⟩ := h1
      rw [winB_of_ne hne, cont_0] at h0
      rw [winB_of_ne hne, cont_2] at h2
      rw [winB_of_ne hne, V_cont, h0] at hb
      simp only [ite_true] at hb
      have h3 := K.ge l
      have h4 := K.H.C.le_ub (t := t) K.H.ht l
      have h5 := K.Qy
      have h6 := K.rle Y
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hy0 : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
      cases hs : S.side (𝔭 Y)
      · rw [hs] at hb
        simp only [Bool.false_eq_true, ite_false] at hb
        rw [K.tok_eq h0 hs] at hb
        linarith
      · have h7 : k (𝔭 Y) = 0 := by
          by_contra hno; exact h2 ⟨hs, by omega⟩
        rw [hs, h7] at hb
        simp at hb
        linarith
    · exact h2 h1.1
  have h2 : 0 < 𝔹 Y 2 := by by_contra h2; exact hfree h2
  rw [winB_of_ne hne, cont_2] at h2
  refine ⟨hne, ?_, h2.1, h2.2⟩
  by_contra hh
  exact K.pile_c hY hne (by simpa using hh) h2.1

/-- The level of a content above `t`. -/
local notation "𝔢" => fun X => cost D E (winB S k κ l₀ ![0, q, w] X) - t

theorem ge_t {m : Fin n} (h : m ≠ κ) : 0 ≤ cost D E (𝔹 m) - t := by
  have := win_cost (X := ![0, q, w]) (δ := l₀) K.H.C K.H.hk h
  linarith

theorem cost_κ : cost D E (𝔹 κ) = q + E * w := by rw [winB_self]; unfold cost; simp

theorem cost_tok {Y : Fin n} (hne : Y ≠ κ) (hh : S.hold (𝔭 Y) = true) (hs : S.side (𝔭 Y) = true) :
    cost D E (𝔹 Y) = D + E * k (𝔭 Y) := by
  rw [winB_of_ne hne, cost_cont, hs]; simp [sta, hh]

/-- The covering condition for the owners above the special content. -/
theorem hcov (i X : Fin n) (hi : cost D E (𝔹 κ) - t < cost D E (𝔹 i) - t)
    (hlt : cost D E (𝔹 X) - t < cost D E (𝔹 i) - t) :
    V (W α ρ) i (𝔹 X) ≤ V (W α ρ) i (𝔹 i) - ((cost D E (𝔹 i) - t) - (cost D E (𝔹 X) - t)) := by
  have hne : i ≠ κ := by rintro rfl; exact lt_irrefl _ hi
  have h0 : 𝔹 X 0 ≤ 1 := by
    by_cases h : X = κ
    · rw [h, winB_self]; simp
    · exact winB_0_le h
  have h1 := val_price K.H.C.P i (𝔹 X) h0
  rw [win_val K.H.C K.H.C.hl K.H.C.u_l K.hss hne]
  have h2 : cost D E (𝔹 i) - cost D E (𝔹 X) ≤ lamb E ρ i * (cost D E (𝔹 i) - cost D E (𝔹 X)) :=
    le_mul_of_one_le_left (by linarith) (K.H.C.lam1 i)
  rw [mul_sub] at h2
  linarith

/-- A source of least level: two inequalities for its goods and its level. -/
structure Src (Y : Fin n) : Prop where
  src : ∀ j, ¬ Env (W α ρ) 𝔹 1 σ r j Y
  min : ∀ Y', (∀ j, ¬ Env (W α ρ) 𝔹 1 σ r j Y') → cost D E (𝔹 Y) - t ≤ cost D E (𝔹 Y') - t

variable {Y : Fin n}

theorem exists_src : ∃ Y, Src (α := α) (ρ := ρ) (D := D) (E := E) (t := t) (S := S) (l₀ := l₀) (κ := κ) (k := k)
    (w := w) (q := q) (σ := σ) (r := r) Y := by
  obtain ⟨Y, h1, h2⟩ := exists_min_source (lt_of_le_of_lt (Nat.zero_le _) κ.isLt) K.stuck 𝔢
  exact ⟨Y, h1, h2⟩

local notation "𝔖" => Src (α := α) (ρ := ρ) (D := D) (E := E) (t := t) (S := S) (l₀ := l₀) (κ := κ) (k := k)
    (w := w) (q := q) (σ := σ) (r := r)

theorem s1 (hY : 𝔖 Y) : 1 + r Y + D + E * k (𝔭 Y) ≤ Q + E * w := by
  obtain ⟨hne, hh, hs, _⟩ := K.source hY.src
  have h1 := cover_sum K.H.C.hw K.st K.stuck (fun _ => rfl) 𝔢 κ (fun i X hi _ hlt => K.hcov i X hi hlt) Y hY.min
  rw [K.cost_κ, K.cost_tok hne hh hs] at h1
  have h2 : (∑ X, (r X : ℝ)) = r Y + ∑ X ∈ univ.erase Y, (r X : ℝ) :=
    (Finset.add_sum_erase univ _ (Finset.mem_univ Y)).symm
  have h3 : (∑ X, (r X : ℝ)) + q + 1 ≤ Q := by exact_mod_cast K.lam
  linarith

theorem s2 (hY : 𝔖 Y) : E + t < 1 + r Y + D + E * k (𝔭 Y) := by
  obtain ⟨hne, hh, hs, _⟩ := K.source hY.src
  obtain ⟨l, t0, _, ht0, hlt, _, hbl⟩ := K.stuck.block Y hY.src
  have h1 := blocked_cost K.H.C.P K.H.C.ED.le (T := t) (K.ge l) (winB_0_le hne) ht0 hlt hbl
  rw [K.cost_tok hne hh hs] at h1
  linarith

theorem star (hY : 𝔖 Y) : E + k i₀ + ρ i₀ * ((w : ℝ) - h - k l₀) < E * w := by
  linarith [K.s1 hY, K.s2 hY, K.h3i]

theorem kp_lev (hY : 𝔖 Y) : D + E * ((k (𝔭 Y) : ℝ) - 1) ≤ t ∧ t ≤ D + E * k (𝔭 Y) := by
  obtain ⟨hne, hh, hs, hk⟩ := K.source hY.src
  have := K.H.hk (𝔭 Y) (Finset.mem_univ _)
  simp only [sta, hh, hs, pr_true, ite_true] at this
  exact ⟨this.1 hk, this.2⟩

theorem kp_le (hY : 𝔖 Y) : k (𝔭 Y) ≤ k l₀ + 1 := by
  have h1 := (K.kp_lev hY).1
  have h2 := K.lx'
  have h3 : E * ((k (𝔭 Y) : ℝ) - 1) ≤ E * k l₀ := by linarith
  have h4 := le_of_mul_le_mul_left h3 K.H.C.E0
  have h5 : (k (𝔭 Y) : ℝ) ≤ k l₀ + 1 := by linarith
  exact_mod_cast h5

/-- (iv) The special content has more than `k l₀` goods of type c. -/
theorem iva (hY : 𝔖 Y) : k l₀ + 1 ≤ w := by
  by_contra hno
  have h1 : w = k l₀ := by have := K.H.wx; omega
  have h2 : h = 0 := by have := K.H.wx; omega
  have h3 := K.star hY
  have h4 := K.yx
  rw [h1, h2] at h3
  push_cast at h3
  have : E * ((k l₀ : ℝ) - 1) = E * k l₀ - E := by ring
  linarith [show ρ i₀ * ((k l₀ : ℝ) - 0 - k l₀) = 0 by ring]

theorem ivb (hY : 𝔖 Y) (h1 : w = k l₀ + 1) : t < D + E * k l₀ := by
  by_contra hno
  push Not at hno
  have h3 := K.star hY
  have h4 := K.hy
  have h5 : (w : ℝ) = k l₀ + 1 := by exact_mod_cast h1
  have h6 : (h : ℝ) ≤ 1 := by exact_mod_cast K.H.h1
  have h7 := mul_nonneg (K.H.C.r0 i₀) (show (0 : ℝ) ≤ (w : ℝ) - h - k l₀ by linarith)
  rw [h5] at h3 h7
  linarith [show E * ((k l₀ : ℝ) + 1) = E * k l₀ + E by ring]

/-- (v) The blocker is not a c-side agent. -/
theorem not_c (hY : 𝔖 Y) {l : Fin n} (hs : S.side l = true) (hb : 𝔲 l < ρ l * k (𝔭 Y) + r Y + 1) : False := by
  have h1 := K.H.H2 l hs
  have h2 := K.ge l
  have h3 := K.rle Y
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h4 : 0 < ρ l * ((k (𝔭 Y) : ℝ) - w + 1) := by
    have : ρ l * ((k (𝔭 Y) : ℝ) - w + 1) = ρ l * k (𝔭 Y) - ρ l * ((w : ℝ) - 1) := by ring
    linarith
  have h5 : (0 : ℝ) < (k (𝔭 Y) : ℝ) - w + 1 := by
    by_contra hno
    have := mul_nonpos_of_nonneg_of_nonpos (K.H.C.r0 l) (not_lt.mp hno)
    linarith
  have h6 : (w : ℝ) < k (𝔭 Y) + 1 := by linarith
  have h7 : w < k (𝔭 Y) + 1 := by exact_mod_cast h6
  have h8 := K.kp_le hY
  have h9 := K.iva hY
  have h10 : w = k l₀ + 1 := by omega
  have h11 : k (𝔭 Y) = k l₀ + 1 := by omega
  have h12 := K.ivb hY h10
  have h13 := (K.kp_lev hY).1
  rw [h11] at h13
  push_cast at h13
  linarith [show D + E * ((k l₀ : ℝ) + 1 - 1) = D + E * k l₀ by ring]

/-- (vi) A flexible blocker is possible only for `w = k l₀ + 1`, `h = 1`. -/
theorem flex_h (hY : 𝔖 Y) {l : Fin n} (hs : S.side l = false) (ha : α l < 1)
    (hb : 𝔲 l < ρ l * k (𝔭 Y) + r Y + 1) : w = k l₀ + 1 ∧ h = 1 := by
  have hh : S.hold l = false := by
    by_contra hno
    exact absurd (K.H.C.hold_1 (by simpa using hno)) (not_lt.mpr ha.le)
  have h2 := K.ge l
  have h3 := K.H.H3 l hs
  rw [K.H.C.ub_b hs, surp_other K.H.C.val hh, add_zero] at h2 h3
  have h4 := K.s1 hY
  have h5 := K.hy
  have h6 := K.Ew
  have hk1 : (1 : ℝ) ≤ k (𝔭 Y) := by exact_mod_cast (K.source hY.src).2.2.2
  have hrE := K.H.C.bs l hs
  -- `E (k - 1) < ρ (k + x' + h - w)`
  have h7 : E * ((k (𝔭 Y) : ℝ) - 1) < ρ l * ((k (𝔭 Y) : ℝ) + k l₀ + h - w) := by
    have e1 : E * ((k (𝔭 Y) : ℝ) - 1) = E * k (𝔭 Y) - E := by ring
    have e2 : ρ l * ((k (𝔭 Y) : ℝ) + k l₀ + h - w) = ρ l * k (𝔭 Y) - ρ l * ((w : ℝ) - h - k l₀) := by ring
    have e3 : E * ((w : ℝ) - 1) = E * w - E := by ring
    linarith
  have h8 : w ≤ k l₀ + h := by
    by_contra hno
    have h9 : (k l₀ : ℝ) + h + 1 ≤ w := by exact_mod_cast (show k l₀ + h + 1 ≤ w by omega)
    have h10 : ρ l * ((k (𝔭 Y) : ℝ) + k l₀ + h - w) ≤ ρ l * ((k (𝔭 Y) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (K.H.C.r0 l)
    have h11 : ρ l * ((k (𝔭 Y) : ℝ) - 1) ≤ E * ((k (𝔭 Y) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hrE.le (by linarith)
    linarith
  have h12 := K.iva hY
  have h13 := K.H.h1
  omega

/-! ### Walking back from the contents without c -/

theorem side_p (m : Fin n) : S.side (𝔭 m) = S.side m := swap_side K.hss m

/-- The contents with a good of type c belong to c-side agents. -/
theorem c_owner {X : Fin n} (h : 0 < 𝔹 X 2) : S.side X = true := by
  by_cases hX : X = κ
  · rw [hX]; exact K.H.sκ
  · rw [winB_of_ne hX, cont_2, K.side_p] at h; exact h.1

/-- Some c-side agent uses a content without c. -/
theorem free_user : ∃ g X, S.side g = true ∧ 𝔹 X 2 = 0 ∧ Uses (W α ρ) 𝔹 1 σ r g X := by
  classical
  by_contra hno
  push Not at hno
  have hi0 : 𝔹 i₀ 2 = 0 := by
    have h1 : i₀ ≠ κ := by rintro rfl; have := K.H.C.si; rw [K.H.sκ] at this; exact absurd this (by simp)
    by_contra h2
    have := K.c_owner (Nat.pos_of_ne_zero h2)
    rw [K.H.C.si] at this; exact absurd this (by simp)
  obtain ⟨X, hX, hX2⟩ := K.stuck.acyc (univ.filter fun X => 𝔹 X 2 = 0) ⟨i₀, by simp [hi0]⟩
  have hX0 : 𝔹 X 2 = 0 := by simpa using hX
  have h1 : ∃ j, Env (W α ρ) 𝔹 1 σ r j X := by
    by_contra h2
    push Not at h2
    obtain ⟨hne, _, hs, hk⟩ := K.source h2
    have h3 : 0 < 𝔹 X 2 := by rw [winB_of_ne hne, cont_2]; exact ⟨hs, hk⟩
    omega
  obtain ⟨j, hj⟩ := h1
  have h2 : 𝔹 (σ j) 2 ≠ 0 := fun h => hX2 j (by simp [h]) hj
  have h3 : S.side (σ j) = true := K.c_owner (Nat.pos_of_ne_zero h2)
  -- the c-side agents hold exactly the contents of the c-side agents
  have h4 : ∀ g, S.side g = true → S.side (σ g) = true := fun g hg =>
    K.c_owner (Nat.pos_of_ne_zero fun h => hno g (σ g) hg h (Or.inl rfl))
  have h5 : (univ.filter fun g => S.side g = true).image σ = univ.filter fun g => S.side g = true := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      simpa using h4 g (by simpa using hg)
    · rw [Finset.card_image_of_injective _ σ.injective]
  have h6 : σ j ∈ (univ.filter fun g => S.side g = true).image σ := by rw [h5]; simpa using h3
  obtain ⟨g, hg, hgj⟩ := Finset.mem_image.mp h6
  have h7 : g = j := σ.injective hgj
  rw [h7] at hg
  exact hno j X (by simpa using hg) hX0 (Or.inr hj)

/-- A content without c is a pile of goods b, or a token with some goods b. -/
theorem free_cases {X : Fin n} (h : 𝔹 X 2 = 0) :
    X ≠ κ ∧ ((S.hold (𝔭 X) = false ∧ S.side (𝔭 X) = false) ∨ (S.hold (𝔭 X) = true ∧ S.side (𝔭 X) = false) ∨
      (S.hold (𝔭 X) = true ∧ S.side (𝔭 X) = true ∧ k (𝔭 X) = 0) ∨
      (S.hold (𝔭 X) = false ∧ S.side (𝔭 X) = true ∧ k (𝔭 X) = 0)) := by
  have hne : X ≠ κ := by
    rintro rfl
    rw [winB_self] at h
    have := K.H.w1
    simp at h; omega
  refine ⟨hne, ?_⟩
  rw [winB_of_ne hne] at h
  have h2 : ¬ (S.side (𝔭 X) = true ∧ 0 < k (𝔭 X)) := by rw [← cont_2]; omega
  cases h3 : S.hold (𝔭 X) <;> cases h4 : S.side (𝔭 X) <;> simp_all

/-- An agent that uses a token values a more than b. -/
theorem uses_tok {j X : Fin n} (hu : Uses (W α ρ) 𝔹 1 σ r j X) (hne : X ≠ κ) (hh : S.hold (𝔭 X) = true) :
    1 ≤ α j := by
  by_cases hX : X = j
  · by_cases h1 : j = l₀
    · rw [h1]; exact (K.H.C.hold_1 K.H.C.hl).le
    · rw [hX, Equiv.swap_apply_of_ne_of_ne (hX ▸ hne) h1] at hh
      exact (K.H.C.hold_1 hh).le
  · have := K.st.uses_sees hu hX
    exact (sees_b.mp this).1 (by rw [winB_of_ne hne, cont_0]; exact hh)

/-- Beside a source `Y`, if a poor agent blocks it, no other agent uses a token without c. -/
theorem no_ab (hY : 𝔖 Y) {i : Fin n} (hi : ρ i < 1)
    (hv : 𝔲 i < max (α i) (ρ i) + ρ i * ((k (𝔭 Y) : ℝ) - 1) + r Y + 1) {j X : Fin n} (hj : 1 < ρ j)
    (hu : Uses (W α ρ) 𝔹 1 σ r j X) (h0 : 𝔹 X 2 = 0) (hh : S.hold (𝔭 X) = true) : False := by
  obtain ⟨hYκ, hYh, hYs, hYk⟩ := K.source hY.src
  obtain ⟨hne, _⟩ := K.free_cases h0
  have haj := K.uses_tok hu hne hh
  have h1 := src_b hY.src (j := j) (fun _ => haj) (fun _ => hj.le)
  rw [winB_of_ne hYκ, V_cont, hYh, hYs] at h1
  simp only [ite_true] at h1
  have h2 := uses_le hu
  -- `X` is `a b^y`
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ l, V (W α ρ) l (𝔹 X) = α l + c := by
    rw [winB_of_ne hne] at h0 ⊢
    refine ⟨if S.side (𝔭 X) then 0 else k (𝔭 X), fun l => ?_⟩
    rw [V_cont, hh]
    cases h3 : S.side (𝔭 X)
    · simp
    · have h4 : ¬ (S.side (𝔭 X) = true ∧ 0 < k (𝔭 X)) := by rw [← cont_2 S]; omega
      have h5 : k (𝔭 X) = 0 := by by_contra h5; exact h4 ⟨h3, by omega⟩
      simp [h5]
  rw [V_cur_b, hc] at h2
  have hk1 : (1 : ℝ) ≤ k (𝔭 Y) := by exact_mod_cast hYk
  have h3 : (k (𝔭 Y) : ℝ) + r Y < c + r X := by
    have : 1 * (k (𝔭 Y) : ℝ) < ρ j * k (𝔭 Y) := mul_lt_mul_of_pos_right hj (by linarith)
    linarith
  have h4 : k (𝔭 Y) + r Y + 1 ≤ c + r X := by
    have : k (𝔭 Y) + r Y < c + r X := by exact_mod_cast h3
    omega
  have h4' : (k (𝔭 Y) : ℝ) + r Y + 1 ≤ c + r X := by exact_mod_cast h4
  -- the blocker does not object to `X`
  have h5 : α i + (c + r X) - 1 ≤ 𝔲 i ∧ (c + r X : ℝ) ≤ 𝔲 i := by
    by_cases hX : σ i = X
    · have h6 : 𝔲 i = α i + c + r X := by unfold ut; rw [hX, V_cur_b, hc]
      rw [h6]
      exact ⟨by linarith, by linarith [K.H.C.a0 i]⟩
    · have hp1 : 0 < cur 𝔹 1 r X 1 := by
        have : cur 𝔹 1 r X 1 = c + r X := by
          have h7 := hc i
          rw [winB_of_ne hne] at h7 h0
          rw [V_W] at h7
          have h8 : cont S (𝔭 X) (k (𝔭 X)) 0 = 1 := by unfold cont; simp [hh]
          rw [h8, h0] at h7
          have h9 : (cont S (𝔭 X) (k (𝔭 X)) 1 : ℝ) = c := by push_cast at h7; linarith
          have h10 : cont S (𝔭 X) (k (𝔭 X)) 1 = c := by exact_mod_cast h9
          unfold cur add
          rw [winB_of_ne hne, h10]; simp
        omega
      have hp0 : 0 < cur 𝔹 1 r X 0 := by
        unfold cur add
        rw [winB_of_ne hne]
        have := (cont_0 S (𝔭 X) (k (𝔭 X))).mpr hh
        simpa using this
      have h7 := K.st.efx i X hX 1 hp1
      have h8 := K.st.efx i X hX 0 hp0
      rw [V_cur_b, hc] at h7 h8
      simp only [W_1, W_0] at h7 h8
      exact ⟨by linarith, by linarith⟩
  have hr0 := K.H.C.r0 i
  have h6 : ρ i * ((k (𝔭 Y) : ℝ) - 1) ≤ 1 * ((k (𝔭 Y) : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hi.le (by linarith)
  rcases le_total (α i) 1 with h7 | h7
  · have : max (α i) (ρ i) ≤ 1 := max_le h7 hi.le
    linarith [h5.2]
  · have : max (α i) (ρ i) = α i := max_eq_left (hi.le.trans h7)
    rw [this] at hv
    linarith [h5.1]

theorem t_ge (hY : 𝔖 Y) : D ≤ t := by
  have h1 := (K.kp_lev hY).1
  have h2 : (1 : ℝ) ≤ k (𝔭 Y) := by exact_mod_cast (K.source hY.src).2.2.2
  have := mul_nonneg K.H.C.E0.le (show (0 : ℝ) ≤ (k (𝔭 Y) : ℝ) - 1 by linarith)
  linarith

/-- Kinds of the contents without c when some token has a good of type c. -/
theorem free_cases' (hD : D ≤ t) {X : Fin n} (h : 𝔹 X 2 = 0) :
    X ≠ κ ∧ ((S.hold (𝔭 X) = false ∧ S.side (𝔭 X) = false) ∨ (S.hold (𝔭 X) = true ∧ S.side (𝔭 X) = false) ∨
      (S.hold (𝔭 X) = true ∧ S.side (𝔭 X) = true ∧ k (𝔭 X) = 0 ∧ t ≤ D)) := by
  obtain ⟨hne, h1 | h1 | h1 | h1⟩ := K.free_cases h
  · exact ⟨hne, Or.inl h1⟩
  · exact ⟨hne, Or.inr (Or.inl h1)⟩
  · refine ⟨hne, Or.inr (Or.inr ⟨h1.1, h1.2.1, h1.2.2, ?_⟩)⟩
    have := (K.H.hk (𝔭 X) (Finset.mem_univ _)).2
    rw [h1.2.2] at this
    simpa [sta, h1.1] using this
  · have := (K.H.hk (𝔭 X) (Finset.mem_univ _)).2
    rw [h1.2.2] at this
    simp [sta, h1.1] at this
    linarith [K.H.C.D0]

/-- Value of a pile of goods b. -/
theorem V_pile {X : Fin n} (hne : X ≠ κ) (hh : S.hold (𝔭 X) = false) (hs : S.side (𝔭 X) = false) (j : Fin n) :
    V (W α ρ) j (cur 𝔹 1 r X) = ((⌊t⌋₊ + 1 : ℕ) : ℝ) + r X := by
  rw [V_cur_b, winB_of_ne hne, V_cont, hh, hs, K.pile_eq hh hs]; simp

/-- Value of a token with goods b. -/
theorem V_tok {X : Fin n} (hne : X ≠ κ) (hh : S.hold (𝔭 X) = true) (hs : S.side (𝔭 X) = false) (j : Fin n) :
    V (W α ρ) j (cur 𝔹 1 r X) = α j + k i₀ + r X := by
  rw [V_cur_b, winB_of_ne hne, V_cont, hh, hs, K.tok_eq hh hs]; simp

theorem base_b {i : Fin n} (hs : S.side i = false) : i ≠ κ ∧ 𝔭 i = i := by
  have h1 : i ≠ κ := by rintro rfl; rw [K.H.sκ] at hs; exact absurd hs (by simp)
  have h2 : i ≠ l₀ := by rintro rfl; rw [K.H.C.sl] at hs; exact absurd hs (by simp)
  exact ⟨h1, Equiv.swap_apply_of_ne_of_ne h1 h2⟩

theorem y0_gt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t

/-- The number of goods b in a source and the level of a source that is blocked by a poor agent. -/
theorem G_ge (hY : 𝔖 Y) {i : Fin n} (hi : ρ i < 1)
    (hv : 𝔲 i < max (α i) (ρ i) + ρ i * ((k (𝔭 Y) : ℝ) - 1) + r Y + 1) :
    E + (D + k i₀ - t) ≤ 1 + r Y + (D + E * k (𝔭 Y) - t) ∧
      E + (((⌊t⌋₊ + 1 : ℕ) : ℝ) - t) < 1 + r Y + (D + E * k (𝔭 Y) - t) := by
  have hsi := K.H.C.side_of_poor hi
  have hk1 : (1 : ℝ) ≤ k (𝔭 Y) := by exact_mod_cast (K.source hY.src).2.2.2
  have hE := K.H.C.E1
  have hE1 : (E - 1) * 1 ≤ (E - 1) * (k (𝔭 Y) : ℝ) := mul_le_mul_of_nonneg_left hk1 (by linarith)
  have hE2 : (E - 1) * (k (𝔭 Y) : ℝ) = E * k (𝔭 Y) - k (𝔭 Y) := by ring
  have hr : ρ i * ((k (𝔭 Y) : ℝ) - 1) ≤ 1 * ((k (𝔭 Y) : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hi.le (by linarith)
  have hy := K.hy
  have hDt := K.t_ge hY
  -- the agent has a token
  have caseA : 1 ≤ α i → α i + k i₀ ≤ 𝔲 i → E + (D + k i₀ - t) ≤ 1 + r Y + (D + E * k (𝔭 Y) - t) ∧
      E + (((⌊t⌋₊ + 1 : ℕ) : ℝ) - t) < 1 + r Y + (D + E * k (𝔭 Y) - t) := by
    intro h1 h2
    rw [max_eq_left (hi.le.trans h1)] at hv
    have h3 : (k i₀ : ℝ) < k (𝔭 Y) + r Y := by linarith
    have h4 : (k i₀ : ℝ) + 1 ≤ k (𝔭 Y) + r Y := by
      have : k i₀ < k (𝔭 Y) + r Y := by exact_mod_cast h3
      exact_mod_cast this
    have h5 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ t + 1 := by push_cast; linarith [Nat.floor_le K.H.ht]
    constructor <;> linarith
  -- the agent has a pile
  have caseB : S.hold i = false → ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ 𝔲 i → E + (D + k i₀ - t) ≤
      1 + r Y + (D + E * k (𝔭 Y) - t) ∧ E + (((⌊t⌋₊ + 1 : ℕ) : ℝ) - t) < 1 + r Y + (D + E * k (𝔭 Y) - t) := by
    intro h1 h2
    have h3 : max (α i) (ρ i) ≤ D := by
      refine max_le ?_ (hi.le.trans K.H.C.D1.le)
      have := K.H.C.val.other i h1
      rwa [K.H.C.lam_b hsi, one_mul] at this
    have h4 : 1 * ((k (𝔭 Y) : ℝ) - 1) ≤ E * ((k (𝔭 Y) : ℝ) - 1) := mul_le_mul_of_nonneg_right hE.le (by linarith)
    have h5 : E * ((k (𝔭 Y) : ℝ) - 1) = E * k (𝔭 Y) - E := by ring
    have h6 := K.y0_gt
    have h7 : (k i₀ : ℝ) ≤ k (𝔭 Y) + r Y := by
      rcases Nat.eq_zero_or_pos (k i₀) with h8 | h8
      · rw [h8]; positivity
      · have h9 := (K.H.hk i₀ (Finset.mem_univ _)).1 h8
        simp only [sta, K.H.C.hi, K.H.C.si, pr_false, ite_true, one_mul] at h9
        have h10 : (k i₀ : ℝ) < k (𝔭 Y) + r Y + 1 := by linarith
        have : k i₀ < k (𝔭 Y) + r Y + 1 := by exact_mod_cast h10
        exact_mod_cast (show k i₀ ≤ k (𝔭 Y) + r Y by omega)
    constructor <;> linarith
  obtain ⟨hiκ, hpi⟩ := K.base_b hsi
  cases hh : S.hold i
  · -- the present content
    have h0 : 𝔹 (σ i) 2 = 0 := by
      by_contra hno
      by_cases h1 : σ i = i
      · have := K.c_owner (Nat.pos_of_ne_zero hno)
        rw [h1, hsi] at this; exact absurd this (by simp)
      · have := (sees_b.mp (K.st.uses_sees (Or.inl rfl) h1)).2 (Nat.pos_of_ne_zero hno)
        linarith
    obtain ⟨hne, h1 | h1 | h1⟩ := K.free_cases' hDt h0
    · refine caseB hh ?_
      have : 𝔲 i = V (W α ρ) i (cur 𝔹 1 r (σ i)) := rfl
      rw [this, K.V_pile hne h1.1 h1.2]
      linarith [Nat.cast_nonneg (α := ℝ) (r (σ i))]
    · refine caseA (K.uses_tok (Or.inl rfl) hne h1.1) ?_
      have : 𝔲 i = V (W α ρ) i (cur 𝔹 1 r (σ i)) := rfl
      rw [this, K.V_tok hne h1.1 h1.2]
      linarith [Nat.cast_nonneg (α := ℝ) (r (σ i))]
    · obtain ⟨h2, h3, h4, h5⟩ := h1
      refine caseA (K.uses_tok (Or.inl rfl) hne h2) ?_
      have h6 : σ i ≠ i := by
        intro h
        rw [h, hpi, hsi] at h3; exact absurd h3 (by simp)
      have h7 := K.st.uses_lt K.H.C.hw (Or.inl rfl) h6
      have h8 : 𝔲 i = α i + r (σ i) := by
        have : 𝔲 i = V (W α ρ) i (cur 𝔹 1 r (σ i)) := rfl
        rw [this, V_cur_b, winB_of_ne hne, V_cont, h2, h3, h4]; simp
      have h9 : V (W α ρ) i (cur 𝔹 1 r (σ i)) = α i + r (σ i) := h8
      rw [h9, winB_of_ne hiκ, hpi, V_cont, hh, hsi, K.pile_eq hh hsi] at h7
      simp only [Bool.false_eq_true, ite_false, zero_add] at h7
      have h10 : α i ≤ D := by
        have := K.H.C.val.other i hh
        rwa [K.H.C.lam_b hsi, one_mul] at this
      have h11 : 0 < r (σ i) := by
        have : (0 : ℝ) < r (σ i) := by linarith [K.y0_gt]
        exact_mod_cast this
      have h12 : k i₀ ≤ 1 := by
        by_contra hno
        have h13 := (K.H.hk i₀ (Finset.mem_univ _)).1 (by omega)
        simp only [sta, K.H.C.hi, K.H.C.si, pr_false, ite_true, one_mul] at h13
        have : (2 : ℝ) ≤ k i₀ := by exact_mod_cast (show 2 ≤ k i₀ by omega)
        linarith
      rw [h8]
      have : (k i₀ : ℝ) ≤ r (σ i) := by exact_mod_cast h12.trans h11
      linarith
  · refine caseA (K.H.C.hold_1 hh).le ?_
    refine le_trans ?_ (K.st.ge K.H.C.hw i)
    rw [winB_of_ne hiκ, hpi, V_cont, hh, hsi, K.tok_eq hh hsi]
    simp

/-- The last case of (vi): a flexible blocker in the situation `h = 1`. -/
theorem flex_false (hY : 𝔖 Y) {l : Fin n} (hs : S.side l = false) (ha : α l < 1)
    (hb : 𝔲 l < ρ l * k (𝔭 Y) + r Y + 1) : False := by
  obtain ⟨hw, hh1⟩ := K.flex_h hY hs ha hb
  have h1 := K.ivb hY hw
  obtain ⟨hYκ, hYh, hYs, hYk⟩ := K.source hY.src
  have hlev := K.kp_lev hY
  have hE0 := K.H.C.E0
  -- all tokens on the c-side have `k l₀` goods
  have h2 : k (𝔭 Y) ≤ k l₀ := by
    have h3 : E * ((k (𝔭 Y) : ℝ) - 1) < E * k l₀ := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 hE0.le
    have h5 : (k (𝔭 Y) : ℝ) < k l₀ + 1 := by linarith
    have : k (𝔭 Y) < k l₀ + 1 := by exact_mod_cast h5
    omega
  have h3 := K.H.hx hh1 (by omega)
  have h4 : k l₀ ≤ k (𝔭 Y) := by
    have h5 : E * ((k l₀ : ℝ) - 1) < E * k (𝔭 Y) := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hE0.le
    have h7 : (k l₀ : ℝ) < k (𝔭 Y) + 1 := by linarith
    have : k l₀ < k (𝔭 Y) + 1 := by exact_mod_cast h7
    omega
  have hkp : k (𝔭 Y) = k l₀ := le_antisymm h2 h4
  have hx1 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast (hkp ▸ hYk)
  have hwR : (w : ℝ) = k l₀ + 1 := by exact_mod_cast hw
  have hh : S.hold l = false := by
    by_contra hno
    exact absurd (K.H.C.hold_1 (by simpa using hno)) (not_lt.mpr ha.le)
  obtain ⟨hlκ, hpl⟩ := K.base_b hs
  have h5 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ 𝔲 l := by
    refine le_trans ?_ (K.st.ge K.H.C.hw l)
    rw [winB_of_ne hlκ, hpl, V_cont, hh, hs, K.pile_eq hh hs]; simp
  have hy0 := K.y0_gt
  have h6 : (Q : ℝ) + k i₀ + 1 ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    have h7 : (Q : ℝ) + k i₀ < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := lt_of_le_of_lt K.Qy hy0
    have : Q + k i₀ < ⌊t⌋₊ + 1 := by exact_mod_cast h7
    exact_mod_cast this
  rw [hkp] at hb
  have hrE := K.H.C.bs l hs
  have hrE' : ρ l * (k l₀ : ℝ) < E * k l₀ := mul_lt_mul_of_pos_right hrE (by linarith)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hDE := K.H.C.ED
  obtain ⟨g, X, hg, h0, hu⟩ := K.free_user
  have hgE : E * (k l₀ : ℝ) ≤ ρ g * k l₀ := mul_le_mul_of_nonneg_right (K.H.C.cs g hg).le (by linarith)
  obtain ⟨hne, h7 | h7 | h7⟩ := K.free_cases' (K.t_ge hY) h0
  · have hXY : X ≠ Y := by rintro rfl; rw [hYh] at h7; exact absurd h7.1 (by simp)
    have hXg : X ≠ g := by rintro rfl; rw [K.side_p, hg] at h7; exact absurd h7.2 (by simp)
    have h8 := K.st.uses_lt K.H.C.hw hu hXg
    rw [K.V_pile hne h7.1 h7.2] at h8
    have h9 := K.ge0 g
    have h10 := K.H.H2 g hg
    have h11 := K.rle2 hXY
    rw [hwR, show ρ g * ((k l₀ : ℝ) + 1 - 1) = ρ g * k l₀ by ring] at h10
    linarith
  · have hXY : X ≠ Y := by rintro rfl; rw [hYs] at h7; exact absurd h7.2 (by simp)
    have h8 := K.uses_tok hu hne h7.1
    have h9 := src_b hY.src (j := g) (fun _ => h8) (fun _ => (K.H.C.c1 hg).le)
    rw [winB_of_ne hYκ, V_cont, hYh, hYs, hkp] at h9
    simp only [ite_true] at h9
    have h10 := uses_le hu
    rw [K.V_tok hne h7.1 h7.2] at h10
    have h11 := K.rle2 hXY
    have h12 : E * ((k l₀ : ℝ) - 1) = E * k l₀ - E := by ring
    linarith
  · have h8 : 0 ≤ E * ((k l₀ : ℝ) - 1) := mul_nonneg hE0.le (by linarith)
    linarith [h7.2.2.2]

/-- **Window K1, core**: there is no stuck state. -/
theorem contra : False := by
  classical
  obtain ⟨Y, hY⟩ := K.exists_src
  obtain ⟨hYκ, hYh, hYs, hYk⟩ := K.source hY.src
  have hV : ∀ l, V (W α ρ) l (𝔹 Y) = α l + ρ l * k (𝔭 Y) := fun l => by
    rw [winB_of_ne hYκ, V_cont, hYh, hYs]; simp
  obtain ⟨l, ⟨_, ha, _, hb⟩ | ⟨_, hl, hal, hb⟩⟩ := block_b K.stuck hY.src
  · rw [hV] at hb
    have hb' : 𝔲 l < ρ l * k (𝔭 Y) + r Y + 1 := by linarith
    cases hs : S.side l
    · exact K.flex_false hY hs ha hb'
    · exact K.not_c hY hs hb'
  have hY0 : 0 < 𝔹 Y 0 := by rw [winB_of_ne hYκ, cont_0]; exact hYh
  have hal' := hal hY0
  rw [hV] at hb
  have hv : 𝔲 l < max (α l) (ρ l) + ρ l * ((k (𝔭 Y) : ℝ) - 1) + r Y + 1 := by
    rw [max_eq_left hal']; linarith [show ρ l * ((k (𝔭 Y) : ℝ) - 1) = ρ l * k (𝔭 Y) - ρ l by ring]
  obtain ⟨hGa, hGb⟩ := K.G_ge hY hl hv
  have hDt := K.t_ge hY
  -- a content without c that a c-side agent uses is a pile
  have hpile : ∀ g X, S.side g = true → 𝔹 X 2 = 0 → Uses (W α ρ) 𝔹 1 σ r g X →
      X ≠ κ ∧ S.hold (𝔭 X) = false ∧ S.side (𝔭 X) = false := by
    intro g X hg h0 hu
    obtain ⟨hne, h1 | h1 | h1⟩ := K.free_cases' hDt h0
    · exact ⟨hne, h1⟩
    · exact (K.no_ab hY hl hv (K.H.C.c1 hg) hu h0 h1.1).elim
    · exact (K.no_ab hY hl hv (K.H.C.c1 hg) hu h0 h1.1).elim
  -- the user of highest level
  let G : Finset (Fin n) := univ.filter fun g => S.side g = true ∧ ∃ X, 𝔹 X 2 = 0 ∧ Uses (W α ρ) 𝔹 1 σ r g X
  let f : Fin n → ℝ := fun g => if g = κ then 0 else cost D E (𝔹 g) - t
  have hG : G.Nonempty := by
    obtain ⟨g, X, h1, h2, h3⟩ := K.free_user
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, X, h2, h3⟩⟩
  obtain ⟨g, hgG, hgmax⟩ := G.exists_max_image f hG
  obtain ⟨-, hg, X, h0, hu⟩ := Finset.mem_filter.mp hgG
  obtain ⟨hXκ, hXh, hXs⟩ := hpile g X hg h0 hu
  have hXg : X ≠ g := by rintro rfl; rw [K.side_p, hg] at hXs; exact absurd hXs (by simp)
  have hXY : X ≠ Y := by rintro rfl; rw [hYh] at hXh; exact absurd hXh (by simp)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hw1 := K.w1R
  have hE0 := K.H.C.E0
  have heκ := K.cost_κ
  -- levels are nonnegative
  have heκ0 : 0 ≤ cost D E (𝔹 κ) - t := by
    rw [heκ]
    have h1 := K.H.C.lam_le_ub (t := t) κ
    have h2 := K.H.need
    rw [← K.H.C.lam_c K.H.sκ] at h2
    have h3 : lamb E ρ κ * (t - E * w) ≤ q := by
      have : lamb E ρ κ * (t - E * w) = lamb E ρ κ * t - lamb E ρ κ * E * w := by ring
      linarith
    rcases le_total t (E * w) with h4 | h4
    · linarith
    · have : t - E * w ≤ lamb E ρ κ * (t - E * w) := le_mul_of_one_le_left (by linarith) (K.H.C.lam1 κ)
      linarith
  have hf0 : 0 ≤ f g := by
    by_cases h : g = κ
    · simp [f, h]
    · simp only [f, ite_eq_right h]; exact K.ge_t h
  -- the user values the pile more than its own content
  have h6 : Q + E * ((w : ℝ) - 1) + f g < ((⌊t⌋₊ + 1 : ℕ) : ℝ) + r X := by
    have h1 := K.st.uses_lt K.H.C.hw hu hXg
    rw [K.V_pile hXκ hXh hXs] at h1
    have h2 := K.H.H2 g hg
    have h3 : E * ((w : ℝ) - 1) ≤ ρ g * ((w : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (K.H.C.cs g hg).le (by linarith)
    by_cases h : g = κ
    · have h4 : f g = 0 := by simp [f, h]
      have h5 := K.ge0 g
      linarith
    · have h4 : f g = cost D E (𝔹 g) - t := by simp only [f, ite_eq_right h]
      rw [win_val K.H.C K.H.C.hl K.H.C.u_l K.hss h] at h1
      have h5 : cost D E (𝔹 g) - t ≤ lamb E ρ g * (cost D E (𝔹 g) - t) :=
        le_mul_of_one_le_left (K.ge_t h) (K.H.C.lam1 g)
      have h7 : lamb E ρ g * (cost D E (𝔹 g) - t) = lamb E ρ g * cost D E (𝔹 g) - lamb E ρ g * t := by ring
      unfold Ub at h2
      linarith
  -- the sum of the inserted goods
  set R : ℝ := ∑ X' ∈ (univ.erase Y).erase X, (r X' : ℝ) with hR
  have hXmem : X ∈ univ.erase Y := Finset.mem_erase.mpr ⟨hXY, Finset.mem_univ _⟩
  have hsum : (r Y : ℝ) + (r X + R) + q + 1 ≤ Q := by
    rw [hR, Finset.add_sum_erase _ (fun X' => (r X' : ℝ)) hXmem,
      Finset.add_sum_erase _ (fun X' => (r X' : ℝ)) (Finset.mem_univ Y)]
    exact_mod_cast K.lam
  -- the covering
  set m : ℝ := max (cost D E (𝔹 κ) - t) (f g) with hm
  set eb : ℝ := ((⌊t⌋₊ + 1 : ℕ) : ℝ) - t with heb
  set ea : ℝ := D + k i₀ - t with hea
  have hcover := length_le_of_cover (univ.erase Y) m (cost D E (𝔹 Y) - t)
    (fun X' => if X' = X then max m eb else cost D E (𝔹 X') - t)
    (fun X' => if X' = X then max (max m eb) ea else cost D E (𝔹 X') - t + r X')
    (fun X' _ => by
      by_cases h : X' = X
      · simp only [ite_eq_left h]; exact le_max_left _ _
      · simp only [ite_eq_right h]; linarith [Nat.cast_nonneg (α := ℝ) (r X')])
    (by
      intro θ hθ hθY
      have hκθ : cost D E (𝔹 κ) - t < θ := lt_of_le_of_lt (le_max_left _ _) hθ
      obtain ⟨j, X', hj, hu', h1, h2⟩ := cover_point K.H.C.hw K.st K.stuck (fun _ => rfl)
        (fun X => cost D E (𝔹 X) - t) θ (fun i X hi _ hlt => K.hcov i X (hκθ.trans_le hi) hlt) κ hκθ
        (fun Y' hY' => hθY.trans (hY.min Y' hY'))
      have hne : X' ≠ Y := by rintro rfl; exact absurd h1 (not_lt.mpr hθY)
      refine ⟨X', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      by_cases h : X' = X
      · subst h
        simp only [ite_true]
        have hcX : cost D E (𝔹 X') - t = eb := by
          rw [winB_of_ne hXκ, cost_cont, hXs, K.pile_eq hXh hXs, heb]; simp [sta, hXh]
        rw [hcX] at h1
        refine ⟨max_lt hθ h1, ?_⟩
        have hjs : S.side j = false := by
          by_contra hno
          have hno' : S.side j = true := by simpa using hno
          have h3 := hgmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno', X', h0, hu'⟩)
          by_cases h4 : j = κ
          · rw [h4] at hj; linarith
          · have h5 : f j = cost D E (𝔹 j) - t := by simp only [f, ite_eq_right h4]
            have : f g ≤ m := le_max_right _ _
            linarith
        obtain ⟨hjκ, hjp⟩ := K.base_b hjs
        cases hjh : S.hold j
        · exfalso
          have : cost D E (𝔹 j) - t = eb := by
            rw [winB_of_ne hjκ, hjp, cost_cont, hjs, K.pile_eq hjh hjs, heb]; simp [sta, hjh]
          linarith
        · have : cost D E (𝔹 j) - t = ea := by
            rw [winB_of_ne hjκ, hjp, cost_cont, hjs, K.tok_eq hjh hjs, hea]; simp [sta, hjh]
          rw [this] at hj
          exact hj.trans (le_max_right _ _)
      · simp only [ite_eq_right h]; exact ⟨h1, h2.le⟩)
  have hsum2 : ∑ X' ∈ univ.erase Y, ((if X' = X then max (max m eb) ea else cost D E (𝔹 X') - t + r X') -
      (if X' = X then max m eb else cost D E (𝔹 X') - t)) = max (max m eb) ea - max m eb + R := by
    rw [← Finset.add_sum_erase _ _ hXmem, hR]
    simp only [ite_true]
    congr 1
    refine Finset.sum_congr rfl fun X' hX' => ?_
    simp only [ite_eq_right (Finset.ne_of_mem_erase hX')]; ring
  rw [hsum2, K.cost_tok hYκ hYh hYs] at hcover
  have h7 : 1 + r Y + R + (cost D E (𝔹 κ) - t) + f g < E + eb := by
    rw [heκ, heb]; linarith [show E * ((w : ℝ) - 1) = E * w - E by ring]
  have h8 : m ≤ (cost D E (𝔹 κ) - t) + f g := max_le (by linarith) (by linarith)
  have h9 : eb ≤ max m eb := le_max_right _ _
  rcases le_total ea (max m eb) with h10 | h10
  · rw [max_eq_left h10] at hcover; linarith
  · rw [max_eq_right h10] at hcover; linarith

end K1S

end EFX.Clock

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E t : ℝ} {S : World n} {i₀ l₀ κ : Fin n} {k : Fin n → ℕ} {Q w q h : ℕ}

/-- The preparation: every buyer of b whose next good is due at `t` gets it. -/
theorem raise {st : Fin n → ℝ} {fl : Fin n → Bool} (hk : Lev univ st fl E t k) :
    ∃ k', Lev univ st fl E t k' ∧ (∀ m, fl m = false → t < st m + k' m) ∧ (∀ m, fl m = true → k' m = k m) ∧
      (∀ m, k m ≤ k' m) ∧ ∀ m, fl m = false → cnt univ fl false k + k' m ≤ cnt univ fl false k' + k m := by
  classical
  let k' : Fin n → ℕ := fun l => if fl l = false ∧ st l + k l = t then k l + 1 else k l
  have hle : ∀ m, k m ≤ k' m := fun m => by simp only [k']; split_ifs <;> omega
  refine ⟨k', fun l _ => ?_, fun m hm => ?_, fun m hm => ?_, hle, fun m hm => ?_⟩
  · have h1 := hk l (Finset.mem_univ _)
    by_cases h : fl l = false ∧ st l + k l = t
    · have h2 : k' l = k l + 1 := by simp only [k', ite_eq_left h]
      rw [h2, h.1]
      push_cast
      rw [pr_false]
      constructor
      · intro _; linarith [h.2]
      · linarith [h.2]
    · have h2 : k' l = k l := by simp only [k', ite_eq_right h]
      rw [h2]; exact h1
  · have h1 := (hk m (Finset.mem_univ _)).2
    rw [hm, pr_false, one_mul] at h1
    by_cases h : fl m = false ∧ st m + k m = t
    · have h2 : k' m = k m + 1 := by simp only [k', ite_eq_left h]
      rw [h2]; push_cast; linarith [h.2]
    · have h2 : k' m = k m := by simp only [k', ite_eq_right h]
      rw [h2]
      exact lt_of_le_of_ne h1 fun h3 => h ⟨hm, h3.symm⟩
  · have h : ¬ (fl m = false ∧ st m + k m = t) := fun h => by rw [hm] at h; exact absurd h.1 (by simp)
    simp only [k', ite_eq_right h]
  · have h1 := cnt_update (s := univ) (fl := fl) (k := k) (Finset.mem_univ m) false (k' m - k m)
    rw [hm] at h1
    simp only [ite_true] at h1
    have h2 : cnt univ fl false (Function.update k m (k m + (k' m - k m))) ≤ cnt univ fl false k' := by
      refine cnt_mono fun l _ _ => ?_
      by_cases h3 : l = m
      · rw [h3, Function.update_self]; have := hle m; omega
      · rw [Function.update_of_ne h3]; exact hle l
    have := hle m
    omega

/-- **The window K1.** `Q` goods of type b and the right number of goods of type c are left. -/
theorem K1_window (H : K1H α ρ D E t S i₀ l₀ κ k Q w q h) (hqQ : q ≤ Q) {N : Fin 3 → ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (h1 : N 1 = cnt univ S.side false k + Q)
    (h2 : N 2 + k l₀ = cnt univ S.side true k + w) : GoodAt (W α ρ) N := by
  classical
  have C := H.C
  have hs : S.side κ = S.side l₀ := H.sκ.trans C.sl.symm
  have hκl : ∀ k' : Fin n → ℕ, Lev univ (sta D S) S.side E t k' →
      TypedEFX' (W α ρ) (winB S k' κ l₀ ![0, q, w]) := fun k' hk' =>
    win_typed C H.ht C.hl C.u_l hs hk' (by rw [V_W]; simpa using H.need) H.acc
  -- the totals
  have htot : ∀ (k' : Fin n → ℕ) (L : ℕ), (∀ m, S.side m = true → k' m = k m) →
      cnt univ S.side false k' + q + L = N 1 → ∀ g : Fin 3, ∑ m, winB S k' κ l₀ ![0, q, w] m g + (if g = 1 then L else 0) =
        N g := by
    intro k' L hc hb g
    have h3 := winB_sum (S := S) (k := k') (κ := κ) (δ := l₀) (X := ![0, q, w]) g
    obtain ⟨h4, h5, h6⟩ := sum_cont S univ k'
    have h7 : cnt univ S.side true k' = cnt univ S.side true k := cnt_congr fun l _ hl => hc l hl
    have h8 := hc l₀ C.sl
    fin_cases g
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h3 ⊢
      rw [h4] at h3
      have h9 : cont S l₀ (k' l₀) 0 = 1 := by simp [cont, C.hl]
      simp; omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one] at h3 ⊢
      rw [h5] at h3
      have h9 : cont S l₀ (k' l₀) 1 = 0 := by simp [cont, C.sl]
      simp at h3 ⊢; omega
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at h3 ⊢
      rw [h6] at h3
      have h9 : cont S l₀ (k' l₀) 2 = k' l₀ := by simp [cont, C.sl]
      simp at h3 ⊢; omega
  obtain ⟨k', hk', hb, hc, hle, hcnt⟩ := raise H.hk
  have hmono : cnt univ S.side false k ≤ cnt univ S.side false k' := cnt_mono fun l _ _ => hle l
  rcases Nat.lt_or_ge (cnt univ S.side false k + (Q - q)) (cnt univ S.side false k') with hlt | hge
  · -- the due goods suffice
    obtain ⟨k'', hk'', hc'', hs''⟩ := interp C.E0 H.hk hk' false (cnt univ S.side false k + (Q - q)) (by omega) hlt.le
    have h3 := htot k'' 0 (fun m hm => hs'' m (by rw [hm]; simp)) (by omega)
    exact ⟨winB S k'' κ l₀ ![0, q, w], fun g => by simpa using h3 g, hκl k'' hk''⟩
  · set Q' := Q - (cnt univ S.side false k' - cnt univ S.side false k) with hQ'
    have hcQ : cnt univ S.side false k' + Q' = cnt univ S.side false k + Q := by omega
    have hqQ' : q ≤ Q' := by omega
    have hQQ : Q' ≤ Q := Nat.sub_le _ _
    have hkl : k' l₀ = k l₀ := hc l₀ C.sl
    have hki : Q' + k' i₀ ≤ Q + k i₀ := by have := hcnt i₀ C.si; omega
    have H' : K1H α ρ D E t S i₀ l₀ κ k' Q' w q h :=
      { C := C, ht := H.ht, hk := hk', sκ := H.sκ, w1 := H.w1, wx := by rw [hkl]; exact H.wx, h1 := H.h1
        need := H.need, acc := H.acc
        H2 := fun l hl => by
          have h3 := H.H2 l hl
          have h4 : (Q' : ℝ) ≤ Q := by exact_mod_cast hQQ
          linarith
        H3 := fun g hg => by
          have h3 := H.H3 g hg
          have h4 : (Q' : ℝ) + k' i₀ ≤ Q + k i₀ := by exact_mod_cast hki
          rw [hkl]; linarith
        hx := fun h3 h4 => by rw [hkl] at h4 ⊢; exact H.hx h3 h4 }
    obtain ⟨σ, r, hst, hsum | ⟨hlt, hstuck⟩⟩ := insertion C.hw (hκl k' hk') 1 (Q' - q)
    · refine goodAt_of_st hst N fun g => ?_
      rw [hsum]; exact htot k' (Q' - q) hc (by omega) g
    · exact (K1S.contra ⟨H', hb, hst, hstuck, by omega⟩).elim

end EFX.Clock
