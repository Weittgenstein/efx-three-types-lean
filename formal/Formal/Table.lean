import Formal.K2b
import Formal.Loop

/-!
# The case table of the exchange events (paper: Section "Two agents exchange a token")

`Ev` : the data of an exchange event, seen in the world in which both `i₀` and `l₀` hold a good of type a.
`hP`, `hQ` are the conditions (P), (Q). `table` reduces the event to the case WL2 (structure `WLH`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E t : ℝ} {S : World n} {i₀ l₀ : Fin n} {N : Fin 3 → ℕ} {k : Fin n → ℕ}

/-- An exchange event. -/
structure Ev (α ρ : Fin n → ℝ) (D E : ℝ) (S : World n) (i₀ l₀ : Fin n) (N : Fin 3 → ℕ) : Prop where
  C : Ctx α ρ D E S i₀ l₀
  h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card
  hP : ∀ t k, 0 ≤ t → Lev univ (sta D S) S.side E t k → N 1 ≤ cnt univ S.side false k →
    N 2 + 1 + k l₀ ≤ cnt univ S.side true k + ⌈t / E⌉₊
  hQ : ∀ t k, 0 ≤ t → Lev univ (sta D S) S.side E t k → N 2 ≤ cnt univ S.side true k →
    N 1 + 1 + k i₀ ≤ cnt univ S.side false k + ⌈t⌉₊

/-- Condition (C1⁻) of the paper. -/
def C1m (α ρ : Fin n → ℝ) (D E : ℝ) (S : World n) (l₀ : Fin n) (N : Fin 3 → ℕ) (t : ℝ) (k : Fin n → ℕ) : Prop :=
  ∃ Q w : ℕ, N 1 = cnt univ S.side false k + Q ∧ N 2 + k l₀ = cnt univ S.side true k + w ∧ 1 ≤ w ∧
    ∃ l, S.side l = true ∧ Ub α ρ D E t l ≤ Q + ρ l * ((w : ℝ) - 1)

/-- Condition (C2) of the paper. -/
def C2 (α ρ : Fin n → ℝ) (D E : ℝ) (S : World n) (i₀ : Fin n) (N : Fin 3 → ℕ) (t : ℝ) (k : Fin n → ℕ) : Prop :=
  ∃ f v : ℕ, N 1 + k i₀ = cnt univ S.side false k + f ∧ N 2 = cnt univ S.side true k + v ∧
    ∃ g, S.side g = false ∧ Ub α ρ D E t g ≤ f + ρ g * v

/-- Priorities for simultaneous deals. -/
noncomputable def prio (ρ : Fin n → ℝ) (S : World n) (i₀ l₀ : Fin n) (m : Fin n) : ℕ :=
  open Classical in
  if m = i₀ then 0 else if m = l₀ then 4 else if S.side m = true then 3 else
    if S.hold m = true ∧ ρ m < 1 then 1 else 2

/-- The case WL2: at the level `s` a position of a buyer of b is due, afterwards nobody accepts all the rest, and only
poor agents object to it before. -/
structure WLH (α ρ : Fin n → ℝ) (D E s : ℝ) (S : World n) (i₀ l₀ : Fin n) (N : Fin 3 → ℕ) (k : Fin n → ℕ)
    (f v : ℕ) (j : Fin n) : Prop where
  H : Ev α ρ D E S i₀ l₀ N
  hs : 0 ≤ s
  hk : Lev univ (sta D S) S.side E s k
  ord : Ord (sta D S) S.side E (prio ρ S i₀ l₀) s k
  hf : N 1 + k i₀ = cnt univ S.side false k + f
  hv : N 2 = cnt univ S.side true k + v
  f1 : 1 ≤ f
  v1 : 1 ≤ v
  W1 : ∀ g, S.side g = false → f - 1 + ρ g * v < Ub α ρ D E s g
  W2 : ∀ l, S.side l = true → f - 1 + ρ l * v ≤ Ub α ρ D E s l
  W3 : ∃ l, ρ l < 1 ∧ Ub α ρ D E s l < f + ρ l * ((v : ℝ) - 1)
  j0 : j ≠ i₀
  jb : S.side j = false
  jt : sta D S j + k j = s
  jmin : ∀ j', sta D S j' + pr E (S.side j') * k j' = s → prio ρ S i₀ l₀ j ≤ prio ρ S i₀ l₀ j'

namespace Ctx

variable (C : Ctx α ρ D E S i₀ l₀)
include C

theorem ub_reach {l : Fin n} {x : ℝ} (h : Ub α ρ D E t l < x) : ∃ t', t < t' ∧ Ub α ρ D E t' l ≤ x := by
  have h1 := zero_lt_one.trans_le (C.lam1 l)
  refine ⟨(x - surp D E α ρ l) / lamb E ρ l, ?_, ?_⟩
  · rw [lt_div_iff₀ h1]; unfold Ub at h; linarith
  · unfold Ub; rw [mul_div_cancel₀ _ h1.ne']; linarith

theorem levi (hk : Lev univ (sta D S) S.side E t k) :
    (0 < k i₀ → D + (k i₀ : ℝ) - 1 ≤ t) ∧ t ≤ D + k i₀ := by
  have := hk i₀ (Finset.mem_univ _)
  simp only [sta, C.hi, C.si, pr_false, ite_true, one_mul] at this
  exact ⟨fun h => by linarith [this.1 h], this.2⟩

theorem levl (hk : Lev univ (sta D S) S.side E t k) :
    (0 < k l₀ → D + E * ((k l₀ : ℝ) - 1) ≤ t) ∧ t ≤ D + E * k l₀ := by
  have := hk l₀ (Finset.mem_univ _)
  simpa only [sta, C.hl, C.sl, pr_true, ite_true] using this

/-- `ρ (x' - 1) ≤ y'` for the buyers of b. -/
theorem yx (hk : Lev univ (sta D S) S.side E t k) {g : Fin n} (hg : S.side g = false) :
    ρ g * ((k l₀ : ℝ) - 1) ≤ k i₀ := by
  have hy : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (k l₀) with h0 | h0
  · rw [h0]; push_cast; linarith [C.r0 g]
  · have h1 := (C.levl hk).1 h0
    have h2 := (C.levi hk).2
    have h3 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast h0
    have h4 : ρ g * ((k l₀ : ℝ) - 1) ≤ E * ((k l₀ : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (C.bs g hg).le (by linarith)
    linarith

/-- `y' - 1 ≤ ρ x'` for the buyers of c. -/
theorem xy (hk : Lev univ (sta D S) S.side E t k) {l : Fin n} (hl : S.side l = true) :
    (k i₀ : ℝ) - 1 ≤ ρ l * k l₀ := by
  have hx : (0 : ℝ) ≤ k l₀ := Nat.cast_nonneg _
  have h4 : E * (k l₀ : ℝ) ≤ ρ l * k l₀ := mul_le_mul_of_nonneg_right (C.cs l hl).le hx
  have h5 := mul_nonneg C.E0.le hx
  rcases Nat.eq_zero_or_pos (k i₀) with h0 | h0
  · rw [h0]; push_cast; linarith
  · linarith [(C.levi hk).1 h0, (C.levl hk).2]

/-- The inequality (H2) for the poor agents. -/
theorem poor_acc (hk : Lev univ (sta D S) S.side E t k) {Q w h : ℕ} (h1 : h ≤ 1)
    (H3 : ∀ g, S.side g = false → Q + k i₀ + ρ g * ((w : ℝ) - h - k l₀) ≤ Ub α ρ D E t g)
    (hx : h = 1 → 0 < k l₀ → D + E * ((k l₀ : ℝ) - 1) < t) {l : Fin n} (hl : ρ l < 1) :
    Q + ρ l * ((w : ℝ) - 1) ≤ Ub α ρ D E t l := by
  have hs := C.side_of_poor hl
  have h2 := H3 l hs
  suffices h3 : ρ l * ((k l₀ : ℝ) + h - 1) ≤ k i₀ by
    linarith [show ρ l * ((w : ℝ) - 1) = ρ l * ((w : ℝ) - h - k l₀) + ρ l * ((k l₀ : ℝ) + h - 1) by ring]
  have hy : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h5 | h5
  · rw [h5]; push_cast; rw [add_zero]; exact C.yx hk hs
  · rw [h5]; push_cast
    rw [add_sub_cancel_right]
    rcases Nat.eq_zero_or_pos (k l₀) with h0 | h0
    · rw [h0]; push_cast; linarith
    · have h6 := hx h5 h0
      have h7 := (C.levi hk).2
      have h8 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast h0
      have h9 : 1 * ((k l₀ : ℝ) - 1) ≤ E * ((k l₀ : ℝ) - 1) := mul_le_mul_of_nonneg_right C.E1.le (by linarith)
      have h10 : (k l₀ : ℝ) < k i₀ + 1 := by linarith
      have h11 : k l₀ ≤ k i₀ := by
        have : k l₀ < k i₀ + 1 := by exact_mod_cast h10
        omega
      have h12 : (k l₀ : ℝ) ≤ k i₀ := by exact_mod_cast h11
      have h13 : ρ l * (k l₀ : ℝ) ≤ 1 * k l₀ := mul_le_mul_of_nonneg_right hl.le (by linarith)
      linarith

/-- **K1 at a state** where C1 holds: either the window solves the event or some buyer of b objects to the special
content. -/
theorem K1_at (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {Q w h : ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (hQb : N 1 = cnt univ S.side false k + Q)
    (hwc : N 2 + k l₀ = cnt univ S.side true k + w) (w1 : 1 ≤ w) (wx : k l₀ + h ≤ w) (h1 : h ≤ 1)
    (hC1 : ∃ l, S.side l = true ∧ Ub α ρ D E t l ≤ Q + ρ l * w)
    (H2 : ∀ l, S.side l = true → Q + ρ l * ((w : ℝ) - 1) ≤ Ub α ρ D E t l)
    (H3 : ∀ g, S.side g = false → Q + k i₀ + ρ g * ((w : ℝ) - h - k l₀) ≤ Ub α ρ D E t g)
    (hx : h = 1 → 0 < k l₀ → D + E * ((k l₀ : ℝ) - 1) < t) :
    GoodAt (W α ρ) N ∨ ∃ g, S.side g = false ∧
      ((∀ l, S.side l = true → Ub α ρ D E t g - ρ g * w < Ub α ρ D E t l - ρ l * w) ∨
        Ub α ρ D E t g < ρ g * ((w : ℝ) - 1)) := by
  classical
  obtain ⟨κ, hκ, hmin⟩ := (univ.filter fun g => S.side g = true).exists_min_image
    (fun g => Ub α ρ D E t g - ρ g * w) ⟨l₀, by simp [C.sl]⟩
  have sκ : S.side κ = true := by simpa using hκ
  have least : ∀ l, S.side l = true → Ub α ρ D E t κ - ρ κ * w ≤ Ub α ρ D E t l - ρ l * w := fun l hl =>
    hmin l (by simp [hl])
  set q := ⌈Ub α ρ D E t κ - ρ κ * w⌉₊ with hq
  obtain ⟨l₁, hl₁, hl₁'⟩ := hC1
  have hqQ : q ≤ Q := Nat.ceil_le.mpr (by linarith [least l₁ hl₁])
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have need : Ub α ρ D E t κ ≤ q + ρ κ * w := by linarith [Nat.le_ceil (Ub α ρ D E t κ - ρ κ * w)]
  have few : 0 < q → (q : ℝ) - 1 < Ub α ρ D E t κ - ρ κ * w := fun h => by
    have := Nat.ceil_lt_add_one (Nat.ceil_pos.mp h).le
    linarith
  by_cases hacc : ∀ l, l ≠ κ → Acc (W α ρ) l ![0, q, w] (Ub α ρ D E t l)
  · exact Or.inl (K1_window ⟨C, ht, hk, sκ, w1, wx, h1, need, hacc, H2, H3, hx⟩ hqQ h0 hQb hwc)
  · right
    push Not at hacc
    obtain ⟨l, _, hl⟩ := hacc
    unfold Acc at hl
    push Not at hl
    obtain ⟨c, hc, hv⟩ := hl
    rw [V_W] at hv
    -- an objection because of a good b
    have key : 0 < q → Ub α ρ D E t l < q - 1 + ρ l * w → ∃ g, S.side g = false ∧
        ((∀ l, S.side l = true → Ub α ρ D E t g - ρ g * w < Ub α ρ D E t l - ρ l * w) ∨
          Ub α ρ D E t g < ρ g * ((w : ℝ) - 1)) := by
      intro hq0 h2
      have h3 := few hq0
      cases hs : S.side l
      · exact ⟨l, hs, Or.inl fun l' hl' => by linarith [least l' hl']⟩
      · linarith [least l hs]
    fin_cases c
    · simp at hc
    · have hq0 : 0 < q := by simpa using hc
      simp at hv
      exact key hq0 (by linarith)
    · simp at hv
      have e1 : ρ l * ((w : ℝ) - 1) = ρ l * w - ρ l := by ring
      cases hs : S.side l
      · rcases Nat.eq_zero_or_pos q with h2 | h2
        · refine ⟨l, hs, Or.inr ?_⟩
          rw [h2] at hv; push_cast at hv; linarith
        · rcases lt_or_ge (ρ l) 1 with h3 | h3
          · linarith [C.poor_acc hk h1 H3 hx h3]
          · exact key h2 (by linarith)
      · linarith [H2 l hs]

/-- K1 at a state with `h = 0`, when the special content is accepted. -/
theorem K1_at0 (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {Q w : ℕ}
    (h0 : N 0 + 1 = (univ.filter fun l => S.hold l = true).card) (hQb : N 1 = cnt univ S.side false k + Q)
    (hwc : N 2 + k l₀ = cnt univ S.side true k + w) (w1 : 1 ≤ w) (wx : k l₀ ≤ w)
    (hC1 : ∃ l, S.side l = true ∧ Ub α ρ D E t l ≤ Q + ρ l * w)
    (H2 : ∀ l, S.side l = true → Q + ρ l * ((w : ℝ) - 1) ≤ Ub α ρ D E t l)
    (H3 : ∀ g, S.side g = false → Q + k i₀ + ρ g * ((w : ℝ) - k l₀) ≤ Ub α ρ D E t g) :
    GoodAt (W α ρ) N ∨ ∃ g, S.side g = false ∧
      ∀ l, S.side l = true → Ub α ρ D E t g - ρ g * w < Ub α ρ D E t l - ρ l * w := by
  rcases C.K1_at (h := 0) ht hk h0 hQb hwc w1 (by simpa using wx) (by omega) hC1 H2
    (fun g hg => by simpa using H3 g hg) (fun h => by omega) with h | ⟨g, hg, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨g, hg, h⟩
  · exfalso
    have h1 := H3 g hg
    have h2 := C.yx hk hg
    have h3 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith [show ρ g * ((w : ℝ) - 1) = ρ g * ((w : ℝ) - k l₀) + ρ g * ((k l₀ : ℝ) - 1) by ring]

end Ctx

namespace Ev

variable (H : Ev α ρ D E S i₀ l₀ N)
include H

local notation "𝔟" => cnt univ S.side false
local notation "𝔠" => cnt univ S.side true
local notation "𝔳" => Ub α ρ D E

/-! ### Consequences of (P) and (Q) -/

theorem P' (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (h : N 1 ≤ 𝔟 k) {w : ℕ} (hw : N 2 + k l₀ = 𝔠 k + w) :
    E * w < t := by
  have h1 := H.hP t k ht hk h
  have h2 : w < ⌈t / E⌉₊ := by omega
  have h3 := Nat.lt_ceil.mp h2
  rwa [lt_div_iff₀ H.C.E0, mul_comm] at h3

theorem Q' (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (h : N 2 ≤ 𝔠 k) {f : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f) :
    (f : ℝ) < t := by
  have h1 := H.hQ t k ht hk h
  exact Nat.lt_ceil.mp (by omega)

theorem C2_pos (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f)
    (hv : N 2 = 𝔠 k + v) {g : Fin n} (hg : S.side g = false) (h : 𝔳 t g ≤ f + ρ g * v) : 1 ≤ f ∧ 1 ≤ v := by
  have C := H.C
  have hle := C.le_ub ht g
  have hv1 : 1 ≤ v := by
    by_contra hno
    have h0 : v = 0 := by omega
    have := H.Q' ht hk (by omega) hf
    rw [h0] at h; push_cast at h; linarith
  refine ⟨?_, hv1⟩
  by_contra hno
  have h0 : f = 0 := by omega
  have h1 := H.P' ht hk (by omega) (w := v + k l₀) (by omega)
  rw [h0] at h
  push_cast at h h1
  have h2 : ρ g * (v : ℝ) ≤ E * v := mul_le_mul_of_nonneg_right (C.bs g hg).le (Nat.cast_nonneg _)
  have h3 : 0 ≤ E * (k l₀ : ℝ) := mul_nonneg C.E0.le (Nat.cast_nonneg _)
  linarith [show E * ((v : ℝ) + k l₀) = E * v + E * k l₀ by ring]

theorem C1m_pos (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {Q w : ℕ} (hQ : N 1 = 𝔟 k + Q)
    (hw : N 2 + k l₀ = 𝔠 k + w) {l : Fin n} (hl : S.side l = true) (h : 𝔳 t l ≤ Q + ρ l * ((w : ℝ) - 1)) :
    1 ≤ Q := by
  have C := H.C
  by_contra hno
  have h0 : Q = 0 := by omega
  have h1 := H.P' ht hk (by omega) hw
  have h2 := C.lam_le_ub (t := t) l
  rw [h0, ← C.lam_c hl] at h
  push_cast at h
  have h3 : lamb E ρ l * t ≤ lamb E ρ l * (E * ((w : ℝ) - 1)) := by linarith
  have h4 := le_of_mul_le_mul_left h3 (zero_lt_one.trans_le (C.lam1 l))
  linarith [C.E0, show E * ((w : ℝ) - 1) = E * w - E by ring]

/-- A consequence of (Q): if a buyer of c objects to the rest, enough goods c are left for the token of `l₀`. -/
theorem P1 (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {Q w : ℕ} (hQ : N 1 = 𝔟 k + Q)
    (hw : N 2 + k l₀ = 𝔠 k + w) {l : Fin n} (hl : S.side l = true) (h : 𝔳 t l ≤ Q + ρ l * w) :
    k l₀ ≤ w ∧ 1 ≤ w := by
  have C := H.C
  by_contra hno
  have h0 : N 2 ≤ 𝔠 k := by omega
  have h1 := H.Q' ht hk h0 (f := Q + k i₀) (by omega)
  push_cast at h1
  have hy : (0 : ℝ) ≤ k i₀ := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos w with h2 | h2
  · rw [h2] at h; push_cast at h
    linarith [C.le_ub ht l]
  · have h3 : w + 1 ≤ k l₀ := by omega
    have h4 := (C.levl hk).1 (by omega)
    have h5 : (w : ℝ) + 1 ≤ k l₀ := by exact_mod_cast h3
    have h6 : E * (w : ℝ) ≤ E * ((k l₀ : ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith) C.E0.le
    have h7 := C.lam_le_ub (t := t) l
    have h8 := C.lam1 l
    have h9 : lamb E ρ l * (E * w) ≤ lamb E ρ l * (t - D) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h10 : D ≤ lamb E ρ l * D := le_mul_of_one_le_left C.D0.le h8
    rw [← C.lam_c hl] at h
    linarith [(C.levi hk).2, show lamb E ρ l * (t - D) = lamb E ρ l * t - lamb E ρ l * D by ring]

/-- `Q ≥ 1` if a buyer of c objects to all the rest. -/
theorem Q_pos (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f)
    (hv : N 2 = 𝔠 k + v) {l : Fin n} (hl : S.side l = true) (h : 𝔳 t l < f - 1 + ρ l * v) : k i₀ + 1 ≤ f := by
  have C := H.C
  by_contra hno
  have h1 := H.P' ht hk (by omega) (w := v + k l₀) (by omega)
  have h2 := C.xy hk hl
  have h3 : (f : ℝ) ≤ k i₀ := by exact_mod_cast (show f ≤ k i₀ by omega)
  have h4 := C.lam_le_ub (t := t) l
  have h5 : lamb E ρ l * (E * ((v + k l₀ : ℕ) : ℝ)) < lamb E ρ l * t :=
    mul_lt_mul_of_pos_left h1 (zero_lt_one.trans_le (C.lam1 l))
  have h6 : lamb E ρ l * (E * ((v + k l₀ : ℕ) : ℝ)) = ρ l * v + ρ l * k l₀ := by
    rw [← mul_assoc, C.lam_c hl]; push_cast; ring
  linarith

/-! ### Failing conditions as inequalities -/

theorem H2_of (hn : ¬ C1m α ρ D E S l₀ N t k) {Q w : ℕ} (hQ : N 1 = 𝔟 k + Q) (hw : N 2 + k l₀ = 𝔠 k + w)
    (w1 : 1 ≤ w) (l : Fin n) (hl : S.side l = true) : Q + ρ l * ((w : ℝ) - 1) ≤ 𝔳 t l := by
  by_contra h
  push Not at h
  exact hn ⟨Q, w, hQ, hw, w1, l, hl, h.le⟩

theorem H3_of (hn : ¬ C2 α ρ D E S i₀ N t k) {Q w : ℕ} (hQ : N 1 = 𝔟 k + Q) (hw : N 2 + k l₀ = 𝔠 k + w)
    (hx : k l₀ ≤ w) (g : Fin n) (hg : S.side g = false) : Q + k i₀ + ρ g * ((w : ℝ) - k l₀) < 𝔳 t g := by
  by_contra h
  push Not at h
  refine hn ⟨Q + k i₀, w - k l₀, by omega, by omega, g, hg, ?_⟩
  rw [Nat.cast_sub hx]; push_cast; exact h

theorem W1_of (hn : ¬ C2 α ρ D E S i₀ N t k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f) (hv : N 2 = 𝔠 k + v)
    (g : Fin n) (hg : S.side g = false) : f + ρ g * v < 𝔳 t g := by
  by_contra h
  push Not at h
  exact hn ⟨f, v, hf, hv, g, hg, h⟩

theorem H2_tight (hn : ∀ t' > t, ¬ C1m α ρ D E S l₀ N t' k) {Q w : ℕ} (hQ : N 1 = 𝔟 k + Q)
    (hw : N 2 + k l₀ = 𝔠 k + w) (w1 : 1 ≤ w) (l : Fin n) (hl : S.side l = true) :
    Q + ρ l * ((w : ℝ) - 1) ≤ 𝔳 t l := by
  by_contra h
  push Not at h
  obtain ⟨t', ht', h'⟩ := H.C.ub_reach h
  exact hn t' ht' ⟨Q, w, hQ, hw, w1, l, hl, h'⟩

theorem W1_tight (hn : ∀ t' > t, ¬ C2 α ρ D E S i₀ N t' k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f) (hv : N 2 = 𝔠 k + v)
    (g : Fin n) (hg : S.side g = false) : f + ρ g * v ≤ 𝔳 t g := by
  by_contra h
  push Not at h
  obtain ⟨t', ht', h'⟩ := H.C.ub_reach h
  exact hn t' ht' ⟨f, v, hf, hv, g, hg, h'⟩

/-! ### The cases -/

/-- Case A, tight. -/
theorem A_tight (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (h1 : C1m α ρ D E S l₀ N t k)
    (h2 : ¬ C2 α ρ D E S i₀ N t k) (hn : ∀ t' > t, ¬ C1m α ρ D E S l₀ N t' k) : GoodAt (W α ρ) N := by
  have C := H.C
  obtain ⟨Q, w, hQ, hw, w1, l₁, hl₁, h₁⟩ := h1
  have hr := C.c1 hl₁
  have hC1 : 𝔳 t l₁ ≤ Q + ρ l₁ * w := by linarith [show ρ l₁ * ((w : ℝ) - 1) = ρ l₁ * w - ρ l₁ by ring]
  obtain ⟨hx, _⟩ := H.P1 ht hk hQ hw hl₁ hC1
  have H3 := H.H3_of h2 hQ hw hx
  rcases C.K1_at0 ht hk H.h0 hQ hw w1 hx ⟨l₁, hl₁, hC1⟩ (H.H2_tight hn hQ hw w1) (fun g hg => (H3 g hg).le)
    with h | ⟨g, hg, h⟩
  · exact h
  · exfalso
    have e1 := h l₁ hl₁
    have e2 := H3 g hg
    have e3 := C.yx hk hg
    linarith [C.bs g hg, C.cs l₁ hl₁, show ρ l₁ * ((w : ℝ) - 1) = ρ l₁ * w - ρ l₁ by ring,
      show ρ g * ((w : ℝ) - k l₀) = ρ g * w - ρ g * k l₀ by ring,
      show ρ g * ((k l₀ : ℝ) - 1) = ρ g * k l₀ - ρ g by ring]

/-- Case A, broken by a deal. -/
theorem A_event (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (h1 : C1m α ρ D E S l₀ N t k)
    (h2 : ¬ C2 α ρ D E S i₀ N t k) {j : Fin n} (hj : sta D S j + pr E (S.side j) * k j = t)
    (h1' : ¬ C1m α ρ D E S l₀ N t (Function.update k j (k j + 1)))
    (h2' : ¬ C2 α ρ D E S i₀ N t (Function.update k j (k j + 1))) : GoodAt (W α ρ) N := by
  have C := H.C
  obtain ⟨Q, w, hQ, hw, w1, l₁, hl₁, h₁⟩ := h1
  have hr := C.c1 hl₁
  have hk' := lev_update C.E0 hj.symm hk
  have cb := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) false 1
  have cc := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) true 1
  have ew : ρ l₁ * ((w : ℝ) - 1) = ρ l₁ * w - ρ l₁ := by ring
  cases hs : S.side j
  · -- a good b
    rw [hs] at cb cc
    simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at cb cc
    have hjl : l₀ ≠ j := by rintro rfl; rw [C.sl] at hs; exact absurd hs (by simp)
    have hkl : Function.update k j (k j + 1) l₀ = k l₀ := Function.update_of_ne hjl _ _
    have hQ1 := H.C1m_pos ht hk hQ hw hl₁ h₁
    have hQ' : N 1 = 𝔟 (Function.update k j (k j + 1)) + (Q - 1) := by omega
    have hw' : N 2 + Function.update k j (k j + 1) l₀ = 𝔠 (Function.update k j (k j + 1)) + w := by
      rw [hkl, cc]; exact hw
    have hQc : ((Q - 1 : ℕ) : ℝ) = Q - 1 := by rw [Nat.cast_sub hQ1]; simp
    have hC1 : 𝔳 t l₁ ≤ ((Q - 1 : ℕ) : ℝ) + ρ l₁ * w := by rw [hQc]; linarith
    obtain ⟨hx, _⟩ := H.P1 ht hk' hQ' hw' hl₁ hC1
    rcases C.K1_at0 ht hk' H.h0 hQ' hw' w1 hx ⟨l₁, hl₁, hC1⟩ (H.H2_of h1' hQ' hw' w1)
      (fun g hg => (H.H3_of h2' hQ' hw' hx g hg).le) with h | ⟨g, hg, h⟩
    · exact h
    · exfalso
      rw [hkl] at hx
      have e1 := h l₁ hl₁
      have e2 := H.H3_of h2 hQ hw hx g hg
      have e3 := C.yx hk hg
      linarith [C.bs g hg, C.cs l₁ hl₁, show ρ g * ((w : ℝ) - k l₀) = ρ g * w - ρ g * k l₀ by ring,
        show ρ g * ((k l₀ : ℝ) - 1) = ρ g * k l₀ - ρ g by ring]
  · -- a good c
    rw [hs] at cb cc
    simp only [ite_true, Bool.true_eq_false, ite_false, add_zero] at cb cc
    by_cases hjl : j = l₀
    · exfalso
      refine h1' ⟨Q, w, by omega, ?_, w1, l₁, hl₁, h₁⟩
      rw [cc, hjl, Function.update_self]; omega
    · have hkl : Function.update k j (k j + 1) l₀ = k l₀ := Function.update_of_ne (Ne.symm hjl) _ _
      have hQ' : N 1 = 𝔟 (Function.update k j (k j + 1)) + Q := by omega
      have hw' : N 2 + Function.update k j (k j + 1) l₀ = 𝔠 (Function.update k j (k j + 1)) + (w - 1) := by
        rw [hkl, cc]; omega
      have hwc : ((w - 1 : ℕ) : ℝ) = w - 1 := by rw [Nat.cast_sub w1]; simp
      have hC1 : 𝔳 t l₁ ≤ Q + ρ l₁ * ((w - 1 : ℕ) : ℝ) := by rw [hwc]; exact h₁
      obtain ⟨hx, w1'⟩ := H.P1 ht hk' hQ' hw' hl₁ hC1
      rcases C.K1_at0 ht hk' H.h0 hQ' hw' w1' hx ⟨l₁, hl₁, hC1⟩ (H.H2_of h1' hQ' hw' w1')
        (fun g hg => (H.H3_of h2' hQ' hw' hx g hg).le) with h | ⟨g, hg, h⟩
      · exact h
      · exfalso
        rw [hkl] at hx
        have e1 := h l₁ hl₁
        have e2 := H.H3_of h2 hQ hw (by omega) g hg
        have e3 := C.yx hk hg
        rw [hwc] at e1
        linarith [show ρ g * ((w : ℝ) - k l₀) = ρ g * w - ρ g * k l₀ by ring,
          show ρ g * ((k l₀ : ℝ) - 1) = ρ g * k l₀ - ρ g by ring, show ρ g * ((w : ℝ) - 1) = ρ g * w - ρ g by ring]

/-- M2 : a buyer `g₀` of b takes everything, when nobody objects. -/
theorem M2 (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f)
    (hv : N 2 = 𝔠 k + v) {g₀ : Fin n} (hg₀ : S.side g₀ = false) (h₀ : 𝔳 t g₀ ≤ f + ρ g₀ * v)
    (hb : ∀ l, (f : ℝ) - 1 + ρ l * v ≤ 𝔳 t l) (hc : ∀ l, ρ l < 1 → f + ρ l * ((v : ℝ) - 1) ≤ 𝔳 t l) :
    GoodAt (W α ρ) N := by
  refine direct_b H.C ht hk hg₀ h₀ (fun l _ c hc' => ?_) H.h0 hf hv
  rw [V_W]
  have h1 := hb l
  fin_cases c
  · simp at hc'
  · simp; linarith
  · simp
    rcases lt_or_ge (ρ l) 1 with h2 | h2
    · linarith [hc l h2, show ρ l * ((v : ℝ) - 1) = ρ l * v - ρ l by ring]
    · linarith

/-- Case B1: C2 becomes an equality. -/
theorem B_tight (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) (h2 : C2 α ρ D E S i₀ N t k)
    (hn1 : ∀ t' > t, ¬ C1m α ρ D E S l₀ N t' k) (hn2 : ∀ t' > t, ¬ C2 α ρ D E S i₀ N t' k) :
    GoodAt (W α ρ) N := by
  have C := H.C
  obtain ⟨f, v, hf, hv, g₀, hg₀, h₀⟩ := h2
  have W1 := H.W1_tight hn2 hf hv
  by_cases hc : ∃ l, S.side l = true ∧ 𝔳 t l < f - 1 + ρ l * v
  · obtain ⟨l, hl, h⟩ := hc
    have hQ1 := H.Q_pos ht hk hf hv hl h
    have hv1 := (H.C2_pos ht hk hf hv hg₀ h₀).2
    have hQ : N 1 = 𝔟 k + (f - k i₀) := by omega
    have hw : N 2 + k l₀ = 𝔠 k + (v + k l₀) := by omega
    have hQc : ((f - k i₀ : ℕ) : ℝ) = f - k i₀ := by rw [Nat.cast_sub (by omega)]
    have hwc : ((v + k l₀ : ℕ) : ℝ) = v + k l₀ := by push_cast; ring
    have hxy := C.xy hk hl
    have hC1 : 𝔳 t l ≤ ((f - k i₀ : ℕ) : ℝ) + ρ l * ((v + k l₀ : ℕ) : ℝ) := by
      rw [hQc, hwc, mul_add]; linarith
    rcases C.K1_at0 ht hk H.h0 hQ hw (by omega) (by omega) ⟨l, hl, hC1⟩ (H.H2_tight hn1 hQ hw (by omega))
      (fun g hg => by rw [hQc, hwc]; linarith [W1 g hg, show ρ g * ((v : ℝ) + k l₀ - k l₀) = ρ g * v by ring])
      with h' | ⟨g, hg, h'⟩
    · exact h'
    · exfalso
      have e1 := h' l hl
      rw [hwc, mul_add, mul_add] at e1
      have e2 : ρ g * (k l₀ : ℝ) ≤ ρ l * k l₀ :=
        mul_le_mul_of_nonneg_right ((C.bs g hg).trans (C.cs l hl)).le (Nat.cast_nonneg _)
      linarith [W1 g hg]
  · push Not at hc
    refine H.M2 ht hk hf hv hg₀ h₀ (fun l => ?_) (fun l hl => ?_)
    · cases hs : S.side l
      · linarith [W1 l hs]
      · exact hc l hs
    · linarith [W1 l (C.side_of_poor hl), C.r0 l, show ρ l * ((v : ℝ) - 1) = ρ l * v - ρ l by ring]

/-- (α), a hypothesis of the window K2b, from the failure of C1. -/
theorem alpha (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {f v : ℕ} (hf : N 1 + k i₀ = 𝔟 k + f)
    (hv : N 2 = 𝔠 k + v)
    (h : ¬ ∃ Q, f = Q + k i₀ ∧ ∃ l, S.side l = true ∧ 𝔳 t l ≤ (Q : ℝ) + ρ l * ((v + k l₀ : ℕ) : ℝ)) (l : Fin n)
    (hl : S.side l = true) : f - 1 + ρ l * v < 𝔳 t l := by
  have C := H.C
  have hxy := C.xy hk hl
  rcases Nat.lt_or_ge f (k i₀) with h1 | h1
  · have h2 := H.P' ht hk (by omega) (w := v + k l₀) (by omega)
    have h3 : (f : ℝ) + 1 ≤ k i₀ := by exact_mod_cast h1
    have h4 := C.lam_le_ub (t := t) l
    have h5 : lamb E ρ l * (E * ((v + k l₀ : ℕ) : ℝ)) < lamb E ρ l * t :=
      mul_lt_mul_of_pos_left h2 (zero_lt_one.trans_le (C.lam1 l))
    have h6 : lamb E ρ l * (E * ((v + k l₀ : ℕ) : ℝ)) = ρ l * v + ρ l * k l₀ := by
      rw [← mul_assoc, C.lam_c hl]; push_cast; ring
    linarith
  · by_contra hno
    push Not at hno
    refine h ⟨f - k i₀, by omega, l, hl, ?_⟩
    rw [Nat.cast_sub h1]; push_cast
    linarith [show ρ l * ((v : ℝ) + k l₀) = ρ l * v + ρ l * k l₀ by ring]

/-- Cases A', B2 and B3: C2 is broken by a good of type c. -/
theorem B_c (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k)
    (ord : Ord (sta D S) S.side E (prio ρ S i₀ l₀) t k) (h2 : C2 α ρ D E S i₀ N t k) {j : Fin n}
    (hs : S.side j = true) (hj : sta D S j + pr E (S.side j) * k j = t)
    (h1' : ¬ C1m α ρ D E S l₀ N t (Function.update k j (k j + 1)))
    (h2' : ¬ C2 α ρ D E S i₀ N t (Function.update k j (k j + 1))) : GoodAt (W α ρ) N := by
  have C := H.C
  obtain ⟨f, v, hf, hv, g₀, hg₀, h₀⟩ := h2
  obtain ⟨f1, v1⟩ := H.C2_pos ht hk hf hv hg₀ h₀
  have hk' := lev_update C.E0 hj.symm hk
  have cb := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) false 1
  have cc := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) true 1
  rw [hs] at cb cc
  simp only [ite_true, Bool.true_eq_false, ite_false, add_zero] at cb cc
  have hji : i₀ ≠ j := by rintro rfl; rw [C.si] at hs; exact absurd hs (by simp)
  have hki : Function.update k j (k j + 1) i₀ = k i₀ := Function.update_of_ne hji _ _
  have hvc : ((v - 1 : ℕ) : ℝ) = v - 1 := by rw [Nat.cast_sub v1]; simp
  have hwc : ((v + k l₀ : ℕ) : ℝ) = v + k l₀ := by push_cast; ring
  -- (H4)
  have H4 : ∀ g, S.side g = false → f + ρ g * ((v : ℝ) - 1) < 𝔳 t g := fun g hg => by
    have := H.W1_of h2' (f := f) (v := v - 1) (by rw [hki, cb]; exact hf) (by rw [cc]; omega) g hg
    rwa [hvc] at this
  have hK2b := fun ab => K2b_window C ht hk v1 ⟨g₀, hg₀, h₀⟩ (fun g hg => (H4 g hg).le) ab
    ⟨j, hs, by rw [hs, pr_true] at hj; exact hj⟩ H.h0 hf hv
  have hgl : ∀ g l, S.side g = false → S.side l = true → ρ g ≤ ρ l := fun g l hg hl =>
    ((C.bs g hg).trans (C.cs l hl)).le
  have hx0 : (0 : ℝ) ≤ k l₀ := Nat.cast_nonneg _
  by_cases hC1 : ∃ Q, f = Q + k i₀ ∧ ∃ l, S.side l = true ∧ 𝔳 t l ≤ (Q : ℝ) + ρ l * ((v + k l₀ : ℕ) : ℝ)
  swap
  · exact hK2b (Or.inl (H.alpha ht hk hf hv hC1))
  obtain ⟨Q, hfQ, l₂, hl₂, h₂⟩ := hC1
  have hfQ' : (f : ℝ) = Q + k i₀ := by exact_mod_cast hfQ
  -- an objection to the special content of K1 gives (β)
  have hbeta : ∀ g, S.side g = false →
      (∀ l, S.side l = true → 𝔳 t g - ρ g * ((v + k l₀ : ℕ) : ℝ) < 𝔳 t l - ρ l * ((v + k l₀ : ℕ) : ℝ)) →
      GoodAt (W α ρ) N := fun g hg h => hK2b (Or.inr ⟨g, hg, fun l hl => by
    have e1 := h l hl
    have e2 : ρ g * (k l₀ : ℝ) ≤ ρ l * k l₀ := mul_le_mul_of_nonneg_right (hgl g l hg hl) hx0
    rw [hwc, mul_add, mul_add] at e1
    linarith⟩)
  by_cases hjl : j = l₀
  · -- the good goes to the token of `l₀`
    have hkl : Function.update k j (k j + 1) l₀ = k l₀ + 1 := by rw [hjl, Function.update_self]
    have hQ' : N 1 = 𝔟 (Function.update k j (k j + 1)) + Q := by omega
    have hw' : N 2 + Function.update k j (k j + 1) l₀ = 𝔠 (Function.update k j (k j + 1)) + (v + k l₀) := by
      rw [hkl, cc]; omega
    rcases C.K1_at0 ht hk' H.h0 hQ' hw' (by omega) (by rw [hkl]; omega) ⟨l₂, hl₂, h₂⟩ (H.H2_of h1' hQ' hw' (by omega))
      (fun g hg => (H.H3_of h2' hQ' hw' (by rw [hkl]; omega) g hg).le) with h | ⟨g, hg, h⟩
    · exact h
    · exact hbeta g hg h
  have hkl : Function.update k j (k j + 1) l₀ = k l₀ := Function.update_of_ne (Ne.symm hjl) _ _
  by_cases hC1m : C1m α ρ D E S l₀ N t k
  · -- A' : K1 after the deal
    obtain ⟨Q₁, w, hQ, hw, w1, l₁, hl₁, h₁⟩ := hC1m
    have hQQ : Q₁ = Q := by omega
    have hwv : w = v + k l₀ := by omega
    rw [hQQ] at h₁ hQ
    have hQ' : N 1 = 𝔟 (Function.update k j (k j + 1)) + Q := by omega
    have hw' : N 2 + Function.update k j (k j + 1) l₀ = 𝔠 (Function.update k j (k j + 1)) + (w - 1) := by
      rw [hkl, cc]; omega
    have hwc1 : ((w - 1 : ℕ) : ℝ) = w - 1 := by rw [Nat.cast_sub w1]; simp
    have hwR : (w : ℝ) = v + k l₀ := by exact_mod_cast hwv
    have hC1' : 𝔳 t l₁ ≤ Q + ρ l₁ * ((w - 1 : ℕ) : ℝ) := by rw [hwc1]; exact h₁
    obtain ⟨hx, w1'⟩ := H.P1 ht hk' hQ' hw' hl₁ hC1'
    rcases C.K1_at0 ht hk' H.h0 hQ' hw' w1' hx ⟨l₁, hl₁, hC1'⟩ (H.H2_of h1' hQ' hw' w1')
      (fun g hg => (H.H3_of h2' hQ' hw' hx g hg).le) with h | ⟨g, hg, h⟩
    · exact h
    · rw [hwc1, hwR] at h
      rcases Nat.eq_zero_or_pos (k l₀) with h0 | h0
      · exfalso
        have e1 := h l₁ hl₁
        have e2 := H4 g hg
        rw [hwR] at h₁
        rw [h0] at e1 h₁
        push_cast at e1 h₁
        rw [add_zero] at e1 h₁
        linarith [Nat.cast_nonneg (α := ℝ) (k i₀)]
      · refine hK2b (Or.inr ⟨g, hg, fun l hl => ?_⟩)
        have e1 := h l hl
        have h3 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast h0
        have e2 : ρ g * ((k l₀ : ℝ) - 1) ≤ ρ l * ((k l₀ : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (hgl g l hg hl) (by linarith)
        linarith [show ρ g * ((v : ℝ) + k l₀ - 1) = ρ g * v + ρ g * ((k l₀ : ℝ) - 1) by ring,
          show ρ l * ((v : ℝ) + k l₀ - 1) = ρ l * v + ρ l * ((k l₀ : ℝ) - 1) by ring]
  · -- B2 : K1 before the deal
    have hQ : N 1 = 𝔟 k + Q := by omega
    have hw : N 2 + k l₀ = 𝔠 k + (v + k l₀) := by omega
    have H2 := H.H2_of hC1m hQ hw (by omega)
    rcases C.K1_at (h := 1) ht hk H.h0 hQ hw (by omega) (by omega) le_rfl ⟨l₂, hl₂, h₂⟩ H2
      (fun g hg => by
        have := H4 g hg
        rw [hwc, Nat.cast_one, show (v : ℝ) + k l₀ - 1 - k l₀ = v - 1 by ring, ← hfQ']; exact this.le)
      (fun _ h0 => by
        refine lt_of_le_of_ne ((C.levl hk).1 h0) fun h3 => ?_
        have h4 := ord l₀ j h0 (by simp only [sta, C.hl, C.sl, pr_true, ite_true]; exact h3) hj
        have h5 : prio ρ S i₀ l₀ l₀ = 4 := by simp [prio, C.ne.symm]
        have h6 : prio ρ S i₀ l₀ j = 3 := by simp [prio, hji.symm, hjl, hs]
        omega) with h | ⟨g, hg, h | h⟩
    · exact h
    · exact hbeta g hg h
    · -- the special content would be bare
      have e1 := H4 g hg
      rw [hwc] at h
      have h0 : 0 < k l₀ := by
        by_contra hno
        have h0 : k l₀ = 0 := by omega
        rw [h0] at h; push_cast at h
        rw [add_zero] at h
        linarith [Nat.cast_nonneg (α := ℝ) f]
      refine hK2b (Or.inr ⟨g, hg, fun l hl => ?_⟩)
      have e2 := H2 l hl
      rw [hwc] at e2
      have h3 : (1 : ℝ) ≤ k l₀ := by exact_mod_cast h0
      have e3 : ρ g * ((k l₀ : ℝ) - 1) ≤ ρ l * ((k l₀ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (hgl g l hg hl) (by linarith)
      linarith [Nat.cast_nonneg (α := ℝ) Q, show ρ g * ((v : ℝ) + k l₀ - 1) = ρ g * v + ρ g * ((k l₀ : ℝ) - 1) by ring,
          show ρ l * ((v : ℝ) + k l₀ - 1) = ρ l * v + ρ l * ((k l₀ : ℝ) - 1) by ring]

/-- Case B4 (and A' for a good b): C2 is broken by a good of type b. What remains is WL2. -/
theorem B_b (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k)
    (ord : Ord (sta D S) S.side E (prio ρ S i₀ l₀) t k) (h2 : C2 α ρ D E S i₀ N t k) {j : Fin n}
    (hs : S.side j = false) (hji : j ≠ i₀) (hj : sta D S j + pr E (S.side j) * k j = t)
    (hmin : ∀ j', sta D S j' + pr E (S.side j') * k j' = t → prio ρ S i₀ l₀ j ≤ prio ρ S i₀ l₀ j')
    (h1' : ¬ C1m α ρ D E S l₀ N t (Function.update k j (k j + 1)))
    (h2' : ¬ C2 α ρ D E S i₀ N t (Function.update k j (k j + 1)))
    (hWL : ∀ f v, WLH α ρ D E t S i₀ l₀ N k f v j → GoodAt (W α ρ) N) : GoodAt (W α ρ) N := by
  classical
  have C := H.C
  obtain ⟨f, v, hf, hv, g₀, hg₀, h₀⟩ := h2
  obtain ⟨f1, v1⟩ := H.C2_pos ht hk hf hv hg₀ h₀
  have hk' := lev_update C.E0 hj.symm hk
  have cb := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) false 1
  have cc := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) true 1
  rw [hs] at cb cc
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at cb cc
  have hjl : l₀ ≠ j := by rintro rfl; rw [C.sl] at hs; exact absurd hs (by simp)
  have hkl : Function.update k j (k j + 1) l₀ = k l₀ := Function.update_of_ne hjl _ _
  have hki : Function.update k j (k j + 1) i₀ = k i₀ := Function.update_of_ne hji.symm _ _
  have hfc : ((f - 1 : ℕ) : ℝ) = f - 1 := by rw [Nat.cast_sub f1]; simp
  have hwc : ((v + k l₀ : ℕ) : ℝ) = v + k l₀ := by push_cast; ring
  have hx0 : (0 : ℝ) ≤ k l₀ := Nat.cast_nonneg _
  have W1 : ∀ g, S.side g = false → f - 1 + ρ g * v < 𝔳 t g := fun g hg => by
    have := H.W1_of h2' (f := f - 1) (v := v) (by rw [hki, cb]; omega) (by rw [cc]; exact hv) g hg
    rwa [hfc] at this
  by_cases hc : ∃ l, S.side l = true ∧ 𝔳 t l < f - 1 + ρ l * v
  · obtain ⟨l, hl, h⟩ := hc
    have hQ1 := H.Q_pos ht hk hf hv hl h
    obtain ⟨Q, rfl⟩ : ∃ Q, f = Q + 1 + k i₀ := ⟨f - 1 - k i₀, by omega⟩
    have hQ : N 1 = 𝔟 k + (Q + 1) := by omega
    have hQ' : N 1 = 𝔟 (Function.update k j (k j + 1)) + Q := by omega
    have hw : N 2 + k l₀ = 𝔠 k + (v + k l₀) := by omega
    have hw' : N 2 + Function.update k j (k j + 1) l₀ = 𝔠 (Function.update k j (k j + 1)) + (v + k l₀) := by
      rw [hkl, cc]; omega
    push_cast at h W1
    -- (I1) is impossible
    have hno : ∀ g x, S.side g = false → x - ρ g * ((v + k l₀ : ℕ) : ℝ) < 𝔳 t l - ρ l * ((v + k l₀ : ℕ) : ℝ) →
        x < Q + k i₀ + ρ g * v := by
      intro g x hg h3
      have e2 : ρ g * (k l₀ : ℝ) ≤ ρ l * k l₀ :=
        mul_le_mul_of_nonneg_right ((C.bs g hg).trans (C.cs l hl)).le hx0
      rw [hwc, mul_add, mul_add] at h3
      linarith
    by_cases hC1 : ∃ l', S.side l' = true ∧ 𝔳 t l' ≤ Q + ρ l' * ((v + k l₀ : ℕ) : ℝ)
    · rcases C.K1_at0 ht hk' H.h0 hQ' hw' (by omega) (by rw [hkl]; omega) hC1 (H.H2_of h1' hQ' hw' (by omega))
        (fun g hg => (H.H3_of h2' hQ' hw' (by rw [hkl]; omega) g hg).le) with h' | ⟨g, hg, h'⟩
      · exact h'
      · linarith [W1 g hg, hno g _ hg (h' l hl)]
    · push Not at hC1
      obtain ⟨κ, hκ, hmin'⟩ := (univ.filter fun g => S.side g = true).exists_min_image
        (fun g => 𝔳 t g - ρ g * ((v + k l₀ : ℕ) : ℝ)) ⟨l₀, by simp [C.sl]⟩
      have sκ : S.side κ = true := by simpa using hκ
      have least := hmin' l (by simp [hl])
      have hxy := C.xy hk hl
      have hQl := hC1 l hl
      have hQκ := hC1 κ sκ
      -- the token of `i₀` has many goods
      have hy : ρ l * (k l₀ : ℝ) < k i₀ := by rw [hwc, mul_add] at hQl; linarith
      have hy1 : k l₀ + 1 ≤ k i₀ := by
        have h3 : 1 * (k l₀ : ℝ) ≤ ρ l * k l₀ := mul_le_mul_of_nonneg_right (C.c1 hl).le hx0
        have h4 : (k l₀ : ℝ) < k i₀ := by linarith
        exact_mod_cast h4
      have hy1' : (k l₀ : ℝ) + 1 ≤ k i₀ := by exact_mod_cast hy1
      refine direct_c (q := Q + 1) (w := v + k l₀) C ht hk sκ ?_ (fun l' _ c hc' => ?_) H.h0 hQ hw
      · have : 𝔳 t l ≤ Q + 1 + ρ l * ((v + k l₀ : ℕ) : ℝ) := by rw [hwc, mul_add]; linarith
        push_cast at least this ⊢
        linarith
      · have hb : (Q : ℝ) + ρ l' * ((v + k l₀ : ℕ) : ℝ) ≤ 𝔳 t l' := by
          cases hs' : S.side l'
          · have := hno l' (Q + ρ l' * ((v + k l₀ : ℕ) : ℝ)) hs' (by linarith)
            linarith [W1 l' hs']
          · exact (hC1 l' hs').le
        rw [V_W]
        fin_cases c
        · simp at hc'
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, W_1]
          push_cast at hb ⊢
          linarith
        · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, W_2]
          rcases lt_or_ge (ρ l') 1 with h3 | h3
          · have h4 := W1 l' (C.side_of_poor h3)
            have h5 := hC1 l hl
            have h6 : ρ l' * (k l₀ : ℝ) ≤ 1 * k l₀ := mul_le_mul_of_nonneg_right h3.le hx0
            push_cast
            linarith [C.r0 l', show ρ l' * ((v : ℝ) + k l₀) = ρ l' * v + ρ l' * k l₀ by ring]
          · push_cast at hb ⊢
            linarith
  · push Not at hc
    by_cases hp : ∃ l, ρ l < 1 ∧ 𝔳 t l < f + ρ l * ((v : ℝ) - 1)
    · exact hWL f v ⟨H, ht, hk, ord, hf, hv, f1, v1, W1, hc, hp, hji, hs, by rw [hs, pr_false, one_mul] at hj; exact hj,
        hmin⟩
    · push Not at hp
      refine H.M2 ht hk hf hv hg₀ h₀ (fun l => ?_) hp
      cases hs' : S.side l
      · exact (W1 l hs').le
      · exact hc l hs'

/-- **The case table**: the event is solved, or it is the case WL2. -/
theorem table (hWL : ∀ s k f v j, WLH α ρ D E s S i₀ l₀ N k f v j → GoodAt (W α ρ) N) : GoodAt (W α ρ) N := by
  classical
  have C := H.C
  have : Nonempty (Fin n) := ⟨i₀⟩
  have hst : ∀ l, 0 ≤ sta D S l := fun l => by unfold sta; split_ifs; exacts [C.D0.le, le_rfl]
  have hcont : ∀ l, Continuous fun t => 𝔳 t l := fun l => by unfold Ub; fun_prop
  have hr : ∀ l, ρ l ≤ ∑ m, ρ m := fun l => Finset.single_le_sum (fun m _ => C.r0 m) (Finset.mem_univ l)
  have hr0 : 0 ≤ ∑ m, ρ m := Finset.sum_nonneg fun m _ => C.r0 m
  obtain ⟨t, k, ht, hk, hord, hΦ, hend⟩ := loop (st := sta D S) (fl := S.side) C.E1.le hst (prio ρ S i₀ l₀)
    (fun t k => C1m α ρ D E S l₀ N t k ∨ C2 α ρ D E S i₀ N t k)
    (fun k => by
      refine IsClosed.union (s₁ := {t | C1m α ρ D E S l₀ N t k}) (s₂ := {t | C2 α ρ D E S i₀ N t k}) ?_ ?_
      · by_cases h : ∃ Q w : ℕ, N 1 = 𝔟 k + Q ∧ N 2 + k l₀ = 𝔠 k + w ∧ 1 ≤ w
        · obtain ⟨Q, w, h1, h2, h3⟩ := h
          have : {t | C1m α ρ D E S l₀ N t k} = ⋃ l, {t | S.side l = true ∧ 𝔳 t l ≤ Q + ρ l * ((w : ℝ) - 1)} := by
            ext t
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨Q', w', h1', h2', _, l, hl, h⟩
              have e1 : Q' = Q := by omega
              have e2 : w' = w := by omega
              rw [e1, e2] at h
              exact ⟨l, hl, h⟩
            · rintro ⟨l, hl, h⟩; exact ⟨Q, w, h1, h2, h3, l, hl, h⟩
          rw [this]
          refine isClosed_iUnion_of_finite fun l => ?_
          by_cases hl : S.side l = true
          · simp only [hl, true_and]; exact isClosed_le (hcont l) continuous_const
          · simp [hl]
        · have : {t | C1m α ρ D E S l₀ N t k} = ∅ := by
            ext t
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨Q, w, h1, h2, h3, _⟩; exact h ⟨Q, w, h1, h2, h3⟩
          rw [this]; exact isClosed_empty
      · by_cases h : ∃ f v : ℕ, N 1 + k i₀ = 𝔟 k + f ∧ N 2 = 𝔠 k + v
        · obtain ⟨f, v, h1, h2⟩ := h
          have : {t | C2 α ρ D E S i₀ N t k} = ⋃ l, {t | S.side l = false ∧ 𝔳 t l ≤ f + ρ l * v} := by
            ext t
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨f', v', h1', h2', l, hl, h⟩
              have e1 : f' = f := by omega
              have e2 : v' = v := by omega
              rw [e1, e2] at h
              exact ⟨l, hl, h⟩
            · rintro ⟨l, hl, h⟩; exact ⟨f, v, h1, h2, l, hl, h⟩
          rw [this]
          refine isClosed_iUnion_of_finite fun l => ?_
          by_cases hl : S.side l = false
          · simp only [hl, true_and]; exact isClosed_le (hcont l) continuous_const
          · simp [hl]
        · have : {t | C2 α ρ D E S i₀ N t k} = ∅ := by
            ext t
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨f, v, h1, h2, _⟩; exact h ⟨f, v, h1, h2⟩
          rw [this]; exact isClosed_empty)
    (fun t t' k htt h => by
      have hmono : ∀ l, 𝔳 t l ≤ 𝔳 t' l := fun l => by linarith [C.ub_mono htt l]
      rcases h with ⟨Q, w, h1, h2, h3, l, hl, h⟩ | ⟨f, v, h1, h2, l, hl, h⟩
      · exact Or.inl ⟨Q, w, h1, h2, h3, l, hl, (hmono l).trans h⟩
      · exact Or.inr ⟨f, v, h1, h2, l, hl, (hmono l).trans h⟩)
    (N 1 + (∑ m, ρ m) * N 2)
    (fun t k h => by
      by_cases ht : 0 ≤ t
      swap
      · exact (not_le.mp ht).le.trans (by positivity)
      rcases h with ⟨Q, w, h1, h2, h3, l, hl, h⟩ | ⟨f, v, h1, h2, l, hl, h⟩
      · have e1 : (Q : ℝ) ≤ N 1 := by exact_mod_cast (show Q ≤ N 1 by omega)
        have e2 : k l₀ ≤ 𝔠 k := by have := le_cnt (fl := S.side) (Finset.mem_univ l₀) k; rwa [C.sl] at this
        have e3 : (w : ℝ) ≤ N 2 := by exact_mod_cast (show w ≤ N 2 by omega)
        have e4 : ρ l * (w : ℝ) ≤ (∑ m, ρ m) * N 2 := mul_le_mul (hr l) e3 (Nat.cast_nonneg _) hr0
        linarith [C.le_ub ht l, C.r0 l, show ρ l * ((w : ℝ) - 1) = ρ l * w - ρ l by ring]
      · have e2 : k i₀ ≤ 𝔟 k := by have := le_cnt (fl := S.side) (Finset.mem_univ i₀) k; rwa [C.si] at this
        have e1 : (f : ℝ) ≤ N 1 := by exact_mod_cast (show f ≤ N 1 by omega)
        have e3 : (v : ℝ) ≤ N 2 := by exact_mod_cast (show v ≤ N 2 by omega)
        have e4 : ρ l * (v : ℝ) ≤ (∑ m, ρ m) * N 2 := mul_le_mul (hr l) e3 (Nat.cast_nonneg _) hr0
        linarith [C.le_ub ht l])
    (Or.inr ⟨N 1, N 2, by simp [cnt], by simp [cnt], i₀, C.si, by
      rw [C.ub_i]; have := C.r0 i₀; positivity⟩)
  by_cases h2 : C2 α ρ D E S i₀ N t k
  · rcases hend with ⟨_, hafter⟩ | ⟨j, hj, hmin, hjΦ⟩
    · exact H.B_tight ht hk h2 (fun t' h h' => hafter t' h (Or.inl h')) (fun t' h h' => hafter t' h (Or.inr h'))
    · have h1' : ¬ C1m α ρ D E S l₀ N t (Function.update k j (k j + 1)) := fun h => hjΦ (Or.inl h)
      have h2' : ¬ C2 α ρ D E S i₀ N t (Function.update k j (k j + 1)) := fun h => hjΦ (Or.inr h)
      cases hs : S.side j
      · have hji : j ≠ i₀ := by
          rintro rfl
          obtain ⟨f, v, hf, hv, g, hg, h⟩ := h2
          have cb := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) false 1
          have cc := cnt_update (s := univ) (fl := S.side) (k := k) (Finset.mem_univ j) true 1
          rw [hs] at cb cc
          simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at cb cc
          exact h2' ⟨f, v, by rw [cb, Function.update_self]; omega, by rw [cc]; exact hv, g, hg, h⟩
        exact H.B_b ht hk hord h2 hs hji hj (fun j' hj' => hmin j' hj') h1' h2' fun f v h => hWL t k f v j h
      · exact H.B_c ht hk hord h2 hs hj h1' h2'
  · have h1 : C1m α ρ D E S l₀ N t k := hΦ.resolve_right h2
    rcases hend with ⟨_, hafter⟩ | ⟨j, hj, _, hjΦ⟩
    · exact H.A_tight ht hk h1 h2 fun t' h h' => hafter t' h (Or.inl h')
    · exact H.A_event ht hk h1 h2 hj (fun h => hjΦ (Or.inl h)) fun h => hjΦ (Or.inr h)

end Ev

end EFX.Clock
