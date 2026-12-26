import Formal.Clock

/-!
# Windows for the exchange events (paper: Section "Two agents exchange a token")

`Ctx` : prices `1 < E < D`, a world `S` in which both `i₀` (buys b, `α = D`) and `l₀` (buys c, `α = lam D`) hold a
good of type a. In the window one of the two positions is not used: `winB S k κ δ X` gives the special content `X`
to the agent `κ`, the position of `κ` to `δ` (whose own position is dropped), and every other agent keeps its position.
`Ub t l` is the value that agent `l` has at least at the level `t`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E t : ℝ} {S : World n} {i₀ l₀ : Fin n} {k : Fin n → ℕ}

/-- The value guaranteed at the level `t`. -/
noncomputable def Ub (α ρ : Fin n → ℝ) (D E t : ℝ) (l : Fin n) : ℝ := lamb E ρ l * t + surp D E α ρ l

/-- The situation of an exchange event. -/
structure Ctx (α ρ : Fin n → ℝ) (D E : ℝ) (S : World n) (i₀ l₀ : Fin n) : Prop where
  E1 : 1 < E
  ED : E < D
  val : Valid α ρ D E S
  hi : S.hold i₀ = true
  hl : S.hold l₀ = true
  si : S.side i₀ = false
  sl : S.side l₀ = true
  ai : α i₀ = D
  al : α l₀ = lamb E ρ l₀ * D
  bs : ∀ l, S.side l = false → ρ l < E
  cs : ∀ l, S.side l = true → E < ρ l
  r1 : ∀ l, ρ l ≠ 1
  r0 : ∀ l, 0 ≤ ρ l
  a0 : ∀ l, 0 ≤ α l

namespace Ctx

variable (C : Ctx α ρ D E S i₀ l₀)
include C

theorem E0 : 0 < E := zero_lt_one.trans C.E1
theorem D1 : 1 < D := C.E1.trans C.ED
theorem D0 : 0 < D := zero_lt_one.trans C.D1
theorem ne : i₀ ≠ l₀ := by rintro rfl; have := C.si; rw [C.sl] at this; exact absurd this (by simp)
theorem P : Pos α ρ D E (lamb E ρ) (surp D E α ρ) := pos_std α ρ D C.E0
theorem hw : ∀ i t, 0 ≤ W α ρ i t := by
  intro i t; fin_cases t
  · exact C.a0 i
  · exact zero_le_one
  · exact C.r0 i
theorem lam_b {l : Fin n} (h : S.side l = false) : lamb E ρ l = 1 := lamb_b C.E0 C.val h
theorem lam_c {l : Fin n} (h : S.side l = true) : lamb E ρ l * E = ρ l := lamb_c C.E0 C.val h
theorem lam1 (l : Fin n) : 1 ≤ lamb E ρ l := C.P.one l
theorem u0 (l : Fin n) : 0 ≤ surp D E α ρ l := C.P.u0 l
theorem u_i : surp D E α ρ i₀ = 0 := by
  rw [surp_holder C.val C.hi, C.lam_b C.si, C.ai]; ring
theorem u_l : surp D E α ρ l₀ = 0 := by rw [surp_holder C.val C.hl, C.al]; ring
theorem ub_b {l : Fin n} (h : S.side l = false) : Ub α ρ D E t l = t + surp D E α ρ l := by
  unfold Ub; rw [C.lam_b h, one_mul]
theorem ub_i : Ub α ρ D E t i₀ = t := by rw [C.ub_b C.si, C.u_i, add_zero]
theorem ub_l : Ub α ρ D E t l₀ = lamb E ρ l₀ * t := by unfold Ub; rw [C.u_l, add_zero]
theorem lam_le_ub (l : Fin n) : lamb E ρ l * t ≤ Ub α ρ D E t l := by unfold Ub; linarith [C.u0 l]
theorem le_ub (ht : 0 ≤ t) (l : Fin n) : t ≤ Ub α ρ D E t l :=
  (le_mul_of_one_le_left ht (C.lam1 l)).trans (C.lam_le_ub l)
theorem ub_mono {t' : ℝ} (h : t ≤ t') (l : Fin n) : Ub α ρ D E t l + (t' - t) ≤ Ub α ρ D E t' l := by
  unfold Ub
  have := le_mul_of_one_le_left (sub_nonneg.mpr h) (C.lam1 l)
  rw [mul_sub] at this; linarith
theorem c1 {l : Fin n} (h : S.side l = true) : 1 < ρ l := C.E1.trans (C.cs l h)
theorem side_of_poor {l : Fin n} (h : ρ l < 1) : S.side l = false := by
  cases hs : S.side l
  · rfl
  · exact absurd (C.c1 hs) (not_lt.mpr h.le)
theorem hold_al {l : Fin n} (h : S.hold l = true) : α l = lamb E ρ l * D + surp D E α ρ l := by
  rw [surp_holder C.val h]; ring
theorem hold_D {l : Fin n} (h : S.hold l = true) : D ≤ α l :=
  (le_mul_of_one_le_left C.D0.le (C.lam1 l)).trans (C.val.holder l h)
theorem hold_1 {l : Fin n} (h : S.hold l = true) : 1 < α l := C.D1.trans_le (C.hold_D h)
theorem hold_r {l : Fin n} (h : S.hold l = true) : ρ l < α l := by
  refine lt_of_le_of_lt (C.P.rho l) (lt_of_lt_of_le ?_ (C.val.holder l h))
  exact mul_lt_mul_of_pos_left C.ED (zero_lt_one.trans_le (C.lam1 l))

/-- Value of the position `p` for an agent `δ` with surplus 0 on the same side. -/
theorem value_at {δ p : Fin n} (hδ : S.hold δ = true) (hu : surp D E α ρ δ = 0) (hs : S.side p = S.side δ) (c : ℕ) :
    V (W α ρ) δ (cont S p c) = lamb E ρ δ * cost D E (cont S p c) + surp D E α ρ δ := by
  have ha := C.hold_al hδ
  rw [hu, add_zero] at ha
  rw [V_W, hu, ha]
  unfold cost cont
  cases hsd : S.side δ
  · rw [C.lam_b hsd, hs, hsd]; cases S.hold p <;> simp
  · rw [← C.lam_c hsd, hs, hsd]
    cases S.hold p <;> simp <;> ring

end Ctx

/-- The base of a window. -/
def winB (S : World n) (k : Fin n → ℕ) (κ δ : Fin n) (X : Fin 3 → ℕ) (m : Fin n) : Fin 3 → ℕ :=
  if m = κ then X else cont S (Equiv.swap κ δ m) (k (Equiv.swap κ δ m))

section win

variable {κ δ : Fin n} {X : Fin 3 → ℕ}

theorem winB_self : winB S k κ δ X κ = X := by simp [winB]

theorem winB_of_ne {m : Fin n} (h : m ≠ κ) :
    winB S k κ δ X m = cont S (Equiv.swap κ δ m) (k (Equiv.swap κ δ m)) := by simp [winB, h]

theorem swap_side (hs : S.side κ = S.side δ) (m : Fin n) : S.side (Equiv.swap κ δ m) = S.side m := by
  by_cases h1 : m = κ
  · rw [h1, Equiv.swap_apply_left, hs]
  · by_cases h2 : m = δ
    · rw [h2, Equiv.swap_apply_right, hs]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_ne {m : Fin n} (h : m ≠ κ) : Equiv.swap κ δ m ≠ δ := fun h1 =>
  h ((Equiv.swap κ δ).injective (h1.trans (Equiv.swap_apply_left κ δ).symm))

theorem winB_sum (g : Fin 3) :
    ∑ m, winB S k κ δ X m g + cont S δ (k δ) g = X g + ∑ m, cont S m (k m) g := by
  classical
  have h1 : ∑ m, cont S m (k m) g = ∑ m, cont S (Equiv.swap κ δ m) (k (Equiv.swap κ δ m)) g :=
    (Equiv.sum_comp (Equiv.swap κ δ) fun m => cont S m (k m) g).symm
  rw [h1, ← Finset.add_sum_erase univ _ (Finset.mem_univ κ),
    ← Finset.add_sum_erase univ (fun m => cont S (Equiv.swap κ δ m) (k (Equiv.swap κ δ m)) g) (Finset.mem_univ κ),
    winB_self, Equiv.swap_apply_left]
  rw [Finset.sum_congr rfl fun m hm => by rw [winB_of_ne (Finset.ne_of_mem_erase hm)]]
  ring

theorem winB_0_le {m : Fin n} (h : m ≠ κ) : winB S k κ δ X m 0 ≤ 1 := by
  rw [winB_of_ne h]; exact cont_0_le _ _ _

variable (C : Ctx α ρ D E S i₀ l₀)
include C

/-- The value of the own content in the window. -/
theorem win_val (hδ : S.hold δ = true) (hu : surp D E α ρ δ = 0) (hs : S.side κ = S.side δ) {m : Fin n} (h : m ≠ κ) :
    V (W α ρ) m (winB S k κ δ X m) = lamb E ρ m * cost D E (winB S k κ δ X m) + surp D E α ρ m := by
  rw [winB_of_ne h]
  by_cases h2 : m = δ
  · rw [h2, Equiv.swap_apply_right]; exact C.value_at hδ hu hs _
  · rw [Equiv.swap_apply_of_ne_of_ne h h2]; exact own_value C.E0 C.val _ _

theorem win_cost (hk : Lev univ (sta D S) S.side E t k) {m : Fin n} (h : m ≠ κ) :
    t ≤ cost D E (winB S k κ δ X m) := by
  rw [winB_of_ne h, cost_cont]; exact (hk _ (Finset.mem_univ _)).2

theorem win_acc (ht : 0 ≤ t) (hk : Lev univ (sta D S) S.side E t k) {m : Fin n} (h : m ≠ κ) (l : Fin n) :
    Acc (W α ρ) l (winB S k κ δ X m) (Ub α ρ D E t l) := by
  rw [winB_of_ne h]
  exact acc_level C.P C.E1.le C.ED.le ht (hk _ (Finset.mem_univ _)).1 l

theorem win_ge (hδ : S.hold δ = true) (hu : surp D E α ρ δ = 0) (hs : S.side κ = S.side δ)
    (hk : Lev univ (sta D S) S.side E t k) (hX : Ub α ρ D E t κ ≤ V (W α ρ) κ X) (m : Fin n) :
    Ub α ρ D E t m ≤ V (W α ρ) m (winB S k κ δ X m) := by
  by_cases h : m = κ
  · rw [h, winB_self]; exact hX
  · rw [win_val C hδ hu hs h]
    have := mul_le_mul_of_nonneg_left (win_cost (X := X) (δ := δ) C hk h) (zero_le_one.trans (C.lam1 m))
    unfold Ub; linarith

/-- **The base of a window is EFX0** if nobody objects to the special content at the level `t`. -/
theorem win_typed (ht : 0 ≤ t) (hδ : S.hold δ = true) (hu : surp D E α ρ δ = 0) (hs : S.side κ = S.side δ)
    (hk : Lev univ (sta D S) S.side E t k) (hX : Ub α ρ D E t κ ≤ V (W α ρ) κ X)
    (hacc : ∀ l, l ≠ κ → Acc (W α ρ) l X (Ub α ρ D E t l)) : TypedEFX' (W α ρ) (winB S k κ δ X) := by
  refine typed_of_contents _ _ (win_ge C hδ hu hs hk hX) fun i j hij => ?_
  by_cases h : j = κ
  · rw [h, winB_self]; exact hacc i (h ▸ hij)
  · exact win_acc C ht hk h i

end win

/-! ## Seeing and blocking for the insertion of goods of type b -/

theorem V_cont (α ρ : Fin n → ℝ) (S : World n) (j p : Fin n) (c : ℕ) :
    V (W α ρ) j (cont S p c) = (if S.hold p then α j else 0) + (if S.side p then ρ j * c else (c : ℝ)) := by
  rw [V_W]; unfold cont
  cases S.hold p <;> cases S.side p <;> simp

theorem cont_0 (S : World n) (p : Fin n) (c : ℕ) : 0 < cont S p c 0 ↔ S.hold p = true := by
  unfold cont; cases S.hold p <;> simp

theorem cont_2 (S : World n) (p : Fin n) (c : ℕ) : 0 < cont S p c 2 ↔ S.side p = true ∧ 0 < c := by
  unfold cont; cases S.side p <;> simp

theorem sees_b {j : Fin n} {x : Fin 3 → ℕ} :
    Sees (W α ρ) 1 j x ↔ (0 < x 0 → 1 ≤ α j) ∧ (0 < x 2 → 1 ≤ ρ j) := by
  constructor
  · intro h; exact ⟨fun h0 => by simpa using h 0 h0, fun h2 => by simpa using h 2 h2⟩
  · rintro ⟨h0, h2⟩ t ht
    fin_cases t
    · simpa using h0 ht
    · simp
    · simpa using h2 ht

section st

variable {B : Fin n → Fin 3 → ℕ} {σ : Equiv.Perm (Fin n)} {r : Fin n → ℕ}

theorem V_cur_b (j X : Fin n) : V (W α ρ) j (cur B 1 r X) = V (W α ρ) j (B X) + r X := by rw [V_cur]; simp

/-- An agent that sees a source has at least its value. -/
theorem src_b {j Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) B 1 σ r j Y) (h0 : 0 < B Y 0 → 1 ≤ α j)
    (h2 : 0 < B Y 2 → 1 ≤ ρ j) : V (W α ρ) j (B Y) + r Y ≤ ut (W α ρ) B 1 σ r j := by
  rw [← V_cur_b]
  exact not_lt.mp fun h => hY j ⟨sees_b.mpr ⟨h0, h2⟩, h⟩

theorem uses_le {w : Fin n → Fin 3 → ℝ} {g : Fin 3} {j X : Fin n} (h : Uses w B g σ r j X) :
    ut w B g σ r j ≤ V w j (cur B g r X) := by
  rcases h with h | h
  · unfold ut; rw [h]
  · exact h.2.le

/-- The blocker of a source, for the insertion of goods of type b. -/
theorem block_b (hst : Stuck (W α ρ) B 1 σ r) {Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) B 1 σ r j Y) :
    ∃ l, (0 < B Y 0 ∧ α l < 1 ∧ (0 < B Y 2 → α l ≤ ρ l) ∧
        ut (W α ρ) B 1 σ r l < V (W α ρ) l (B Y) + r Y + 1 - α l) ∨
      (0 < B Y 2 ∧ ρ l < 1 ∧ (0 < B Y 0 → ρ l ≤ α l) ∧
        ut (W α ρ) B 1 σ r l < V (W α ρ) l (B Y) + r Y + 1 - ρ l) := by
  obtain ⟨l, t, _, ht, hlt, hmin, hb⟩ := hst.block Y hY
  refine ⟨l, ?_⟩
  rw [V_cur_b] at hb
  fin_cases t
  · left; exact ⟨ht, by simpa using hlt, fun h => by simpa using hmin 2 h, by simpa using hb⟩
  · exact absurd hlt (lt_irrefl _)
  · right; exact ⟨ht, by simpa using hlt, fun h => by simpa using hmin 0 h, by simpa using hb⟩

end st

end EFX.Clock
