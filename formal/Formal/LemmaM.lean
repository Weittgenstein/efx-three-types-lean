import Formal.Window

/-!
# Lemma M: inserting goods of type c (paper: Section "The last case")

All agents except `i₀` have contents `Y m`; `f` goods b and `v` goods c are left. Buyers of c have contents without b,
the poor agents (`ρ < 1`) have goods b or bare tokens. The poor agent with the least need takes `b^f c^z`, `i₀` takes
its content, and the other goods of type c are inserted. This never gets stuck.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D t : ℝ} {i₀ : Fin n} {U : Fin n → ℝ} {Y : Fin n → Fin 3 → ℕ} {f v : ℕ}

/-! ## An agent takes a new content and hands over its old one -/

/-- `κ` takes `X`, the agent `δ` takes the content of `κ`, the content of `δ` is dropped. -/
def place (Y : Fin n → Fin 3 → ℕ) (κ δ : Fin n) (X : Fin 3 → ℕ) (m : Fin n) : Fin 3 → ℕ :=
  if m = κ then X else Y (Equiv.swap κ δ m)

theorem place_self {κ δ : Fin n} {X : Fin 3 → ℕ} : place Y κ δ X κ = X := by simp [place]

theorem place_of_ne {κ δ m : Fin n} {X : Fin 3 → ℕ} (h : m ≠ κ) : place Y κ δ X m = Y (Equiv.swap κ δ m) := by
  simp [place, h]

theorem place_sum {κ δ : Fin n} {X : Fin 3 → ℕ} (g : Fin 3) :
    ∑ m, place Y κ δ X m g + Y δ g = X g + ∑ m, Y m g := by
  classical
  have h1 : ∑ m, Y m g = ∑ m, Y (Equiv.swap κ δ m) g := (Equiv.sum_comp (Equiv.swap κ δ) fun m => Y m g).symm
  rw [h1, ← Finset.add_sum_erase univ _ (Finset.mem_univ κ),
    ← Finset.add_sum_erase univ (fun m => Y (Equiv.swap κ δ m) g) (Finset.mem_univ κ), place_self,
    Equiv.swap_apply_left]
  have : ∑ m ∈ univ.erase κ, place Y κ δ X m g = ∑ m ∈ univ.erase κ, Y (Equiv.swap κ δ m) g :=
    Finset.sum_congr rfl fun m hm => by rw [place_of_ne (Finset.ne_of_mem_erase hm)]
  rw [this]; ring

/-- Values and acceptance after the change. -/
theorem place_typed {κ : Fin n} {X : Fin 3 → ℕ} (own : ∀ l, l ≠ i₀ → U l ≤ V (W α ρ) l (Y l))
    (own' : κ ≠ i₀ → U i₀ ≤ V (W α ρ) i₀ (Y κ)) (acc : ∀ l m, m ≠ i₀ → Acc (W α ρ) l (Y m) (U l))
    (hX : U κ ≤ V (W α ρ) κ X) (hXa : ∀ l, Acc (W α ρ) l X (U l)) :
    (∀ l, U l ≤ V (W α ρ) l (place Y κ i₀ X l)) ∧ TypedEFX' (W α ρ) (place Y κ i₀ X) := by
  have h1 : ∀ l, U l ≤ V (W α ρ) l (place Y κ i₀ X l) := by
    intro l
    by_cases h : l = κ
    · rw [h, place_self]; exact hX
    · rw [place_of_ne h]
      by_cases h2 : l = i₀
      · rw [h2, Equiv.swap_apply_right]; exact own' fun h3 => h (h2.trans h3.symm)
      · rw [Equiv.swap_apply_of_ne_of_ne h h2]; exact own l h2
  refine ⟨h1, typed_of_contents _ _ h1 fun i j _ => ?_⟩
  by_cases h : j = κ
  · rw [h, place_self]; exact hXa i
  · rw [place_of_ne h]
    refine acc i _ fun h2 => h ?_
    have := congrArg (Equiv.swap κ i₀) h2
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this

/-! ## Seeing and blocking for goods of type c -/

theorem sees_c {j : Fin n} {x : Fin 3 → ℕ} :
    Sees (W α ρ) 2 j x ↔ (0 < x 0 → ρ j ≤ α j) ∧ (0 < x 1 → ρ j ≤ 1) := by
  constructor
  · intro h; exact ⟨fun h0 => by simpa using h 0 h0, fun h2 => by simpa using h 1 h2⟩
  · rintro ⟨h0, h2⟩ t ht
    fin_cases t
    · simpa using h0 ht
    · simpa using h2 ht
    · simp

section st

variable {B : Fin n → Fin 3 → ℕ} {σ : Equiv.Perm (Fin n)} {q : Fin n → ℕ}

theorem V_cur_c (j X : Fin n) :
    V (W α ρ) j (cur B 2 q X) = α j * B X 0 + B X 1 + ρ j * ((B X 2 : ℝ) + q X) := by
  rw [V_cur, V_W, W_2]; ring

theorem block_c (hst : Stuck (W α ρ) B 2 σ q) {Y : Fin n} (hY : ∀ j, ¬ Env (W α ρ) B 2 σ q j Y) :
    ∃ l, (0 < B Y 0 ∧ α l < ρ l ∧ (0 < B Y 1 → α l ≤ 1) ∧
        ut (W α ρ) B 2 σ q l < α l * B Y 0 + B Y 1 + ρ l * ((B Y 2 : ℝ) + q Y) + ρ l - α l) ∨
      (0 < B Y 1 ∧ 1 < ρ l ∧ (0 < B Y 0 → 1 ≤ α l) ∧
        ut (W α ρ) B 2 σ q l < α l * B Y 0 + B Y 1 + ρ l * ((B Y 2 : ℝ) + q Y) + ρ l - 1) := by
  obtain ⟨l, t, _, ht, hlt, hmin, hb⟩ := hst.block Y hY
  refine ⟨l, ?_⟩
  rw [V_cur_c] at hb
  fin_cases t
  · left; exact ⟨ht, by simpa using hlt, fun h => by simpa using hmin 1 h, by simpa using hb⟩
  · right; exact ⟨ht, by simpa using hlt, fun h => by simpa using hmin 0 h, by simpa using hb⟩
  · exact absurd hlt (lt_irrefl _)

end st

/-! ## The lemma -/

/-- The four kinds of contents. -/
def Kind (α ρ : Fin n → ℝ) (D t : ℝ) (f v : ℕ) (m : Fin n) (x : Fin 3 → ℕ) : Prop :=
  (ρ m < 1 ∧ x 0 = 0 ∧ 0 < x 1 ∧ x 2 = 0 ∧ (x 1 : ℝ) ≤ t + 1) ∨
  (1 < ρ m ∧ x 0 = 0 ∧ x 1 = 0 ∧ (x 2 : ℝ) < t + 1) ∨
  (x 0 = 1 ∧ x 1 = 0 ∧ (1 < ρ m → ρ m < α m) ∧ (x 2 : ℝ) < t) ∨
  (ρ m < 1 ∧ x 0 = 1 ∧ 0 < x 1 ∧ x 2 = 0 ∧ (x 1 : ℝ) ≤ t - D + 1 ∧ (f ≤ x 1 → (v : ℝ) < D))

/-- Hypotheses of Lemma M. -/
structure MH (α ρ : Fin n → ℝ) (D t : ℝ) (i₀ : Fin n) (U : Fin n → ℝ) (Y : Fin n → Fin 3 → ℕ) (f v : ℕ) : Prop where
  a0 : ∀ l, 0 ≤ α l
  r0 : ∀ l, 0 ≤ ρ l
  r1 : ∀ l, ρ l ≠ 1
  hU : ∀ l, t ≤ U l
  pi : ρ i₀ < 1
  f1 : 1 ≤ f
  own : ∀ l, l ≠ i₀ → U l ≤ V (W α ρ) l (Y l)
  own' : ∀ m, m ≠ i₀ → ρ m < 1 → U i₀ ≤ V (W α ρ) i₀ (Y m)
  acc : ∀ l m, m ≠ i₀ → Acc (W α ρ) l (Y m) (U l)
  kind : ∀ m, m ≠ i₀ → Kind α ρ D t f v m (Y m)
  INQ : ∀ l, (f : ℝ) - 1 + ρ l * v ≤ U l
  C3 : ∃ l, ρ l < 1 ∧ U l ≤ f + ρ l * v
  nob : ∃ m, m ≠ i₀ ∧ Y m 1 = 0

/-- A stuck state. -/
structure MS (α ρ : Fin n → ℝ) (D t : ℝ) (i₀ : Fin n) (U : Fin n → ℝ) (Y : Fin n → Fin 3 → ℕ) (f v : ℕ) (κ : Fin n)
    (z : ℕ) (σ : Equiv.Perm (Fin n)) (q : Fin n → ℕ) : Prop where
  H : MH α ρ D t i₀ U Y f v
  pκ : ρ κ < 1
  need : U κ ≤ f + ρ κ * z
  st : St (W α ρ) (place Y κ i₀ ![0, f, z]) 2 σ q
  stuck : Stuck (W α ρ) (place Y κ i₀ ![0, f, z]) 2 σ q
  lam : ∑ X, q X + z + 1 ≤ v

namespace MS

variable {κ : Fin n} {z : ℕ} {σ : Equiv.Perm (Fin n)} {q : Fin n → ℕ} (K : MS α ρ D t i₀ U Y f v κ z σ q)
include K

local notation "𝔹" => place Y κ i₀ ![0, f, z]
local notation "𝔲" => ut (W α ρ) (place Y κ i₀ ![0, f, z]) 2 σ q

theorem hw : ∀ i t, 0 ≤ W α ρ i t := fun i t => by
  fin_cases t
  · exact K.H.a0 i
  · exact zero_le_one
  · exact K.H.r0 i

theorem Bκ : 𝔹 κ 0 = 0 ∧ 𝔹 κ 1 = f ∧ 𝔹 κ 2 = z := by rw [place_self]; simp

theorem kindB {X : Fin n} (h : X ≠ κ) : Kind α ρ D t f v X (𝔹 X) := by
  rw [place_of_ne h]
  by_cases h2 : X = i₀
  · have hκ : κ ≠ i₀ := fun h3 => h (h2.trans h3.symm)
    have h4 := K.H.kind κ hκ
    have h5 := K.H.pi
    have h6 := K.pκ
    rw [h2, Equiv.swap_apply_right]
    rcases h4 with h4 | h4 | h4 | h4
    · exact Or.inl ⟨h5, h4.2⟩
    · linarith [h4.1]
    · exact Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.1, fun h7 => by linarith, h4.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h5, h4.2⟩))
  · rw [Equiv.swap_apply_of_ne_of_ne h h2]; exact K.H.kind X h2

theorem ge0 (l : Fin n) : U l ≤ V (W α ρ) l (𝔹 l) := by
  by_cases h : l = κ
  · rw [h, place_self, V_W]; simpa using K.need
  · rw [place_of_ne h]
    by_cases h2 : l = i₀
    · rw [h2, Equiv.swap_apply_right]; exact K.H.own' κ (fun h3 => h (h2.trans h3.symm)) K.pκ
    · rw [Equiv.swap_apply_of_ne_of_ne h h2]; exact K.H.own l h2

theorem ge (l : Fin n) : U l ≤ 𝔲 l := (K.ge0 l).trans (K.st.ge K.hw l)

theorem qle (X : Fin n) : q X + z + 1 ≤ v := by
  have h1 : q X ≤ ∑ X, q X := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
  have := K.lam
  omega

theorem qle2 {X Z : Fin n} (h : X ≠ Z) : q X + q Z + z + 1 ≤ v := by
  have h1 : q X + q Z ≤ ∑ X, q X := by
    rw [← Finset.sum_pair (f := q) h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have := K.lam
  omega

theorem tz : t ≤ f + z := by
  have h1 := K.H.hU κ
  have h2 : ρ κ * (z : ℝ) ≤ 1 * z := mul_le_mul_of_nonneg_right K.pκ.le (Nat.cast_nonneg _)
  linarith [K.need]

theorem f1R : (1 : ℝ) ≤ f := by exact_mod_cast K.H.f1

theorem rich {l : Fin n} (h : ¬ ρ l < 1) : 1 < ρ l := lt_of_le_of_ne (not_lt.mp h) (K.H.r1 l).symm

/-- A poor agent that values `c` many goods c more than its level needs very many of them. -/
theorem poor_many {l : Fin n} (hl : ρ l < 1) {c : ℕ} (h : U l < ρ l * c) : v + f ≤ c := by
  have h1 := K.H.INQ l
  have hf := K.f1R
  have h2 : (f : ℝ) - 1 < ρ l * ((c : ℝ) - v) := by linarith [show ρ l * ((c : ℝ) - v) = ρ l * c - ρ l * v by ring]
  have h3 : (0 : ℝ) < (c : ℝ) - v := by
    by_contra hno
    have := mul_nonpos_of_nonneg_of_nonpos (K.H.r0 l) (not_lt.mp hno)
    linarith
  have h4 : ρ l * ((c : ℝ) - v) ≤ 1 * ((c : ℝ) - v) := mul_le_mul_of_nonneg_right hl.le h3.le
  have h5 : (v : ℝ) + f < c + 1 := by linarith
  have h6 : v + f < c + 1 := by exact_mod_cast h5
  omega

/-- The present content of an agent with `ρ > 1` has no b. -/
theorem rich_nob {l : Fin n} (hl : 1 < ρ l) : 𝔹 (σ l) 1 = 0 := by
  by_contra h
  have h0 : 0 < 𝔹 (σ l) 1 := Nat.pos_of_ne_zero h
  by_cases h1 : σ l = l
  · rw [h1] at h0
    have h2 : l ≠ κ := by rintro rfl; linarith [K.pκ]
    rcases K.kindB h2 with h3 | h3 | h3 | h3
    · linarith [h3.1]
    · omega
    · omega
    · linarith [h3.1]
  · linarith [(sees_c.mp (K.st.uses_sees (Or.inl rfl) h1)).2 h0]

/-- (a) The special content is not a source. -/
theorem W_env : ¬ ∀ j, ¬ Env (W α ρ) 𝔹 2 σ q j κ := by
  intro hY
  obtain ⟨b0, b1, b2⟩ := K.Bκ
  obtain ⟨l, h1 | ⟨_, hl, _, hb⟩⟩ := block_c K.stuck hY
  · omega
  · rw [b0, b1, b2] at hb
    have h1 := K.H.INQ l
    have h2 := K.ge l
    have h3 : ((z : ℝ) + q κ + 1) ≤ v := by exact_mod_cast (show z + q κ + 1 ≤ v by have := K.qle κ; omega)
    have h4 : ρ l * ((z : ℝ) + q κ + 1) ≤ ρ l * v := mul_le_mul_of_nonneg_left h3 (K.H.r0 l)
    push_cast at hb
    linarith [show ρ l * ((z : ℝ) + q κ + 1) = ρ l * ((z : ℝ) + q κ) + ρ l by ring]

/-- (b) A pile of goods b is not a source. -/
theorem pile_b {X : Fin n} (hX : X ≠ κ) (h0 : 𝔹 X 0 = 0) (h2 : 𝔹 X 2 = 0) (h1 : (𝔹 X 1 : ℝ) ≤ t + 1)
    (hY : ∀ j, ¬ Env (W α ρ) 𝔹 2 σ q j X) : False := by
  obtain ⟨l, h3 | ⟨_, hl, _, hb⟩⟩ := block_c K.stuck hY
  · omega
  rw [h0, h2] at hb
  push_cast at hb
  have h4 := K.H.INQ l
  have h5 := K.ge l
  have h6 : (q X : ℝ) + q κ + z + 1 ≤ v := by exact_mod_cast K.qle2 hX
  have h7 : ρ l * ((q X : ℝ) + q κ + z + 1) ≤ ρ l * v := mul_le_mul_of_nonneg_left h6 (K.H.r0 l)
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q κ := Nat.cast_nonneg _
  have h8 : 1 * ((q κ : ℝ) + z) ≤ ρ l * ((q κ : ℝ) + z) := mul_le_mul_of_nonneg_right hl.le (by linarith)
  have h9 : (f : ℝ) + (q κ + z) < 𝔹 X 1 := by
    linarith [show ρ l * ((q X : ℝ) + q κ + z + 1) = ρ l * q X + ρ l * ((q κ : ℝ) + z) + ρ l by ring,
      show ρ l * (0 + (q X : ℝ)) = ρ l * q X by ring]
  have h10 : f + (q κ + z) + 1 ≤ 𝔹 X 1 := by exact_mod_cast h9
  have h11 : (f : ℝ) + (q κ + z) + 1 ≤ 𝔹 X 1 := by exact_mod_cast h10
  -- so the special content is a bare `b^t`
  have h12 := K.H.hU κ
  have h13 := K.need
  have h14 : (1 - ρ κ) * (z : ℝ) + q κ ≤ 0 := by linarith [show (1 - ρ κ) * (z : ℝ) = z - ρ κ * z by ring]
  have h15 : 0 ≤ (1 - ρ κ) * (z : ℝ) := mul_nonneg (by linarith [K.pκ]) hz0
  have h16 : (z : ℝ) = 0 := by
    have : (1 - ρ κ) * (z : ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith [K.pκ]
    · exact h
  apply K.W_env
  rintro j ⟨_, hj⟩
  obtain ⟨b0, b1, b2⟩ := K.Bκ
  rw [V_cur_c, b0, b1, b2, h16] at hj
  have h17 : (q κ : ℝ) = 0 := by linarith
  rw [h17] at hj
  push_cast at hj
  linarith [K.ge j, K.H.hU j]

/-- (d) No poor agent uses a pile of goods c. -/
theorem poor_pile {j X : Fin n} (hj : ρ j < 1) (hX : 1 < ρ X) (h0 : 𝔹 X 0 = 0) (h1 : 𝔹 X 1 = 0)
    (h2 : (𝔹 X 2 : ℝ) < t + 1) (hu : Uses (W α ρ) 𝔹 2 σ q j X) : False := by
  have hne : X ≠ j := by rintro rfl; linarith
  have h3 := K.st.uses_lt K.hw hu hne
  rw [V_cur_c, h0, h1] at h3
  have h4 : U j < ρ j * ((𝔹 X 2 + q X : ℕ) : ℝ) := by
    push_cast at h3 ⊢; linarith [K.ge0 j]
  have h5 := K.poor_many hj h4
  have h6 := K.qle X
  have h7 : f + z + 1 ≤ 𝔹 X 2 := by omega
  have h8 : (f : ℝ) + z + 1 ≤ 𝔹 X 2 := by exact_mod_cast h7
  linarith [K.tz]

/-- (c) A pile of goods c is not a source. -/
theorem pile_c {X : Fin n} (h0 : 𝔹 X 0 = 0) (h1 : 𝔹 X 1 = 0) (hY : ∀ j, ¬ Env (W α ρ) 𝔹 2 σ q j X) : False := by
  obtain ⟨l, h | h⟩ := block_c K.stuck hY <;> omega

/-- An agent with `ρ > 1` on a token values a at least as much as c. -/
theorem rich_tok {l X : Fin n} (hl : 1 < ρ l) (hu : Uses (W α ρ) 𝔹 2 σ q l X) (h0 : 𝔹 X 0 = 1) (h1 : 𝔹 X 1 = 0) :
    ρ l ≤ α l := by
  by_cases h2 : X = l
  · have h3 : l ≠ κ := by rintro rfl; linarith [K.pκ]
    rw [h2] at h0 h1
    rcases K.kindB h3 with h4 | h4 | h4 | h4
    · omega
    · omega
    · exact (h4.2.2.1 hl).le
    · omega
  · exact (sees_c.mp (K.st.uses_sees hu h2)).1 (by omega)

/-- (e) Tokens without b are not blocked. -/
theorem token_c {X : Fin n} (h0 : 𝔹 X 0 = 1) (h1 : 𝔹 X 1 = 0) (h2 : (𝔹 X 2 : ℝ) < t)
    (hY : ∀ j, ¬ Env (W α ρ) 𝔹 2 σ q j X) : False := by
  classical
  obtain ⟨l, ⟨_, hal, _, hb⟩ | h⟩ := block_c K.stuck hY
  swap
  · omega
  rw [h0, h1] at hb
  have hb' : 𝔲 l < ρ l * ((𝔹 X 2 + q X + 1 : ℕ) : ℝ) := by push_cast at hb ⊢; linarith
  by_cases hl : ρ l < 1
  · have h3 := K.poor_many hl (lt_of_le_of_lt (K.ge l) hb')
    have h4 := K.qle X
    have h5 : (f : ℝ) + z ≤ 𝔹 X 2 := by exact_mod_cast (show f + z ≤ 𝔹 X 2 by omega)
    linarith [K.tz]
  have hl1 := K.rich hl
  -- the present content of an agent with `ρ > 1`
  have hcur : ∀ i, 1 < ρ i → (1 < ρ (σ i) ∧ 𝔹 (σ i) 0 = 0 ∧ 𝔹 (σ i) 1 = 0 ∧ (𝔹 (σ i) 2 : ℝ) < t + 1) ∨
      (𝔹 (σ i) 0 = 1 ∧ 𝔹 (σ i) 1 = 0 ∧ ρ i ≤ α i) := by
    intro i hi
    have h3 := K.rich_nob hi
    have h4 : σ i ≠ κ := fun h => by rw [h, K.Bκ.2.1] at h3; have := K.H.f1; omega
    rcases K.kindB h4 with h5 | h5 | h5 | h5
    · omega
    · exact Or.inl h5
    · exact Or.inr ⟨h5.1, h5.2.1, K.rich_tok hi (Or.inl rfl) h5.1 h5.2.1⟩
    · omega
  have hut : ∀ i, 𝔲 i = α i * 𝔹 (σ i) 0 + 𝔹 (σ i) 1 + ρ i * ((𝔹 (σ i) 2 : ℝ) + q (σ i)) := fun i => V_cur_c _ _
  rcases hcur l hl1 with h3 | h3
  swap
  · linarith [h3.2.2]
  -- the least pile of goods c
  obtain ⟨X₁, hX₁, hmin⟩ := (univ.filter fun X => 1 < ρ X ∧ 𝔹 X 0 = 0 ∧ 𝔹 X 1 = 0 ∧ (𝔹 X 2 : ℝ) < t + 1).exists_min_image
    (fun X => 𝔹 X 2 + q X) ⟨σ l, by simpa using h3⟩
  obtain ⟨p1, p2, p3, p4⟩ : 1 < ρ X₁ ∧ 𝔹 X₁ 0 = 0 ∧ 𝔹 X₁ 1 = 0 ∧ (𝔹 X₁ 2 : ℝ) < t + 1 := by simpa using hX₁
  have h4 := hmin (σ l) (by simpa using h3)
  have h5 : 𝔹 (σ l) 2 + q (σ l) < 𝔹 X 2 + q X + 1 := by
    rw [hut, h3.2.1, h3.2.2.1] at hb'
    have h6 : ρ l * ((𝔹 (σ l) 2 + q (σ l) : ℕ) : ℝ) < ρ l * ((𝔹 X 2 + q X + 1 : ℕ) : ℝ) := by
      push_cast at hb' ⊢; linarith
    exact_mod_cast lt_of_mul_lt_mul_left h6 (K.H.r0 l)
  have h6 : ∃ j, Env (W α ρ) 𝔹 2 σ q j X₁ := by
    by_contra hno
    push Not at hno
    exact K.pile_c p2 p3 hno
  obtain ⟨j, hj⟩ := h6
  have hj1 : 1 < ρ j := K.rich fun h => K.poor_pile h p1 p2 p3 p4 (Or.inr hj)
  have hj2 := hj.2
  change 𝔲 j < _ at hj2
  rw [hut, V_cur_c, p2, p3] at hj2
  rcases hcur j hj1 with h7 | h7
  · have h8 := hmin (σ j) (by simpa using h7)
    have h9 : ((𝔹 X₁ 2 : ℝ) + q X₁) ≤ (𝔹 (σ j) 2 : ℝ) + q (σ j) := by exact_mod_cast h8
    have h10 := mul_le_mul_of_nonneg_left h9 (K.H.r0 j)
    rw [h7.2.1, h7.2.2.1] at hj2
    linarith
  · obtain ⟨a1, a2, a3⟩ := h7
    rw [a1, a2] at hj2
    have h8 : V (W α ρ) j (cur 𝔹 2 q X) ≤ 𝔲 j :=
      not_lt.mp fun h => hY j ⟨sees_c.mpr ⟨fun _ => a3, fun h => by omega⟩, h⟩
    rw [hut, V_cur_c, h0, h1, a1, a2] at h8
    have h9 : ((𝔹 X 2 : ℝ) + q X) ≤ (𝔹 (σ j) 2 : ℝ) + q (σ j) :=
      le_of_mul_le_mul_left (by linarith : ρ j * ((𝔹 X 2 : ℝ) + q X) ≤ ρ j * ((𝔹 (σ j) 2 : ℝ) + q (σ j)))
        (by linarith)
    have h10 : (𝔹 (σ j) 2 : ℝ) + q (σ j) < (𝔹 X₁ 2 : ℝ) + q X₁ := by
      refine lt_of_mul_lt_mul_left ?_ (K.H.r0 j)
      push_cast at hj2
      linarith [K.H.a0 j]
    have h11 : 𝔹 X 2 + q X < 𝔹 X₁ 2 + q X₁ := by exact_mod_cast lt_of_le_of_lt h9 h10
    omega

/-- (f), (g) Tokens with b are not blocked. -/
theorem token_b {X : Fin n} (h0 : 𝔹 X 0 = 1) (h1 : 0 < 𝔹 X 1) (h2 : 𝔹 X 2 = 0) (h3 : (𝔹 X 1 : ℝ) ≤ t - D + 1)
    (h4 : f ≤ 𝔹 X 1 → (v : ℝ) < D) (hY : ∀ j, ¬ Env (W α ρ) 𝔹 2 σ q j X) : False := by
  classical
  have h1R : (1 : ℝ) ≤ 𝔹 X 1 := by exact_mod_cast h1
  -- the blocker is not poor
  have hbl : ∃ l, 1 < ρ l ∧ ((α l ≤ 1 ∧ 𝔲 l < 𝔹 X 1 + ρ l * ((q X : ℝ) + 1)) ∨
      (1 ≤ α l ∧ 𝔲 l < α l + 𝔹 X 1 - 1 + ρ l * ((q X : ℝ) + 1))) := by
    obtain ⟨l, ⟨_, hal, hal1, hb⟩ | ⟨_, hl, hal, hb⟩⟩ := block_c K.stuck hY
    · rw [h0, h2] at hb
      have hb' : 𝔲 l < 𝔹 X 1 + ρ l * ((q X : ℝ) + 1) := by push_cast at hb; linarith
      refine ⟨l, K.rich fun hl => ?_, Or.inl ⟨hal1 h1, hb'⟩⟩
      have h5 := K.H.INQ l
      have h6 := K.ge l
      have h7 : (q X : ℝ) + z + 1 ≤ v := by exact_mod_cast K.qle X
      have h8 : ρ l * ((q X : ℝ) + z + 1) ≤ ρ l * v := mul_le_mul_of_nonneg_left h7 (K.H.r0 l)
      have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
      have h9 := mul_nonneg (K.H.r0 l) hz0
      have h10 : (f : ℝ) < 𝔹 X 1 + 1 := by
        linarith [show ρ l * ((q X : ℝ) + z + 1) = ρ l * ((q X : ℝ) + 1) + ρ l * z by ring]
      have h11 : f ≤ 𝔹 X 1 := by
        have : f < 𝔹 X 1 + 1 := by exact_mod_cast h10
        omega
      have h12 := h4 h11
      have h13 : (f : ℝ) ≤ 𝔹 X 1 := by exact_mod_cast h11
      linarith [K.tz, Nat.cast_nonneg (α := ℝ) (q X)]
    · rw [h0, h2] at hb
      exact ⟨l, hl, Or.inr ⟨hal (by omega), by push_cast at hb; linarith⟩⟩
  obtain ⟨l, hl, hbl⟩ := hbl
  -- a content without b that only agents on contents with b envy
  obtain ⟨m, hm, hm1⟩ := K.H.nob
  have hne : Equiv.swap κ i₀ m ≠ κ := fun h => hm (by
    have := congrArg (Equiv.swap κ i₀) h
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)
  have hm2 : 𝔹 (Equiv.swap κ i₀ m) 1 = 0 := by rw [place_of_ne hne, Equiv.swap_apply_self]; exact hm1
  obtain ⟨Z, hZ, hZ2⟩ := K.stuck.acyc (univ.filter fun X => 𝔹 X 1 = 0) ⟨Equiv.swap κ i₀ m, by simp [hm2]⟩
  have hZ1 : 𝔹 Z 1 = 0 := by simpa using hZ
  have hZκ : Z ≠ κ := fun h => by rw [h, K.Bκ.2.1] at hZ1; have := K.H.f1; omega
  have hk := K.kindB hZκ
  have hZs : ∃ j, Env (W α ρ) 𝔹 2 σ q j Z := by
    by_contra hno
    push Not at hno
    rcases hk with h5 | h5 | h5 | h5
    · omega
    · exact K.pile_c h5.2.1 h5.2.2.1 hno
    · exact K.token_c h5.1 h5.2.1 h5.2.2.2 hno
    · omega
  obtain ⟨j, hj⟩ := hZs
  have hj1 : 𝔹 (σ j) 1 ≠ 0 := fun h => hZ2 j (by simp [h]) hj
  have hjp : ρ j < 1 := by
    by_contra h
    exact hj1 (K.rich_nob (K.rich h))
  have hZ0 : 𝔹 Z 0 = 1 := by
    rcases hk with h5 | h5 | h5 | h5
    · omega
    · exact (K.poor_pile hjp h5.1 h5.2.1 h5.2.2.1 h5.2.2.2 (Or.inr hj)).elim
    · exact h5.1
    · exact h5.2.1
  have hja : ρ j ≤ α j := (sees_c.mp hj.1).1 (by omega)
  have h5 : V (W α ρ) j (cur 𝔹 2 q X) ≤ 𝔲 j :=
    not_lt.mp fun h => hY j ⟨sees_c.mpr ⟨fun _ => hja, fun _ => hjp.le⟩, h⟩
  have h6 := lt_of_le_of_lt h5 hj.2
  rw [V_cur_c, V_cur_c, h0, h2, hZ0, hZ1] at h6
  push_cast at h6
  have h7 : (𝔹 X 1 : ℝ) < ρ j * ((𝔹 Z 2 : ℝ) + q Z - q X) := by
    linarith [show ρ j * ((𝔹 Z 2 : ℝ) + q Z - q X) = ρ j * ((𝔹 Z 2 : ℝ) + q Z) - ρ j * (0 + (q X : ℝ)) by ring]
  have h8 : (0 : ℝ) < (𝔹 Z 2 : ℝ) + q Z - q X := by
    by_contra hno
    have := mul_nonpos_of_nonneg_of_nonpos (K.H.r0 j) (not_lt.mp hno)
    linarith
  have h9 : ρ j * ((𝔹 Z 2 : ℝ) + q Z - q X) ≤ 1 * ((𝔹 Z 2 : ℝ) + q Z - q X) :=
    mul_le_mul_of_nonneg_right hjp.le h8.le
  have h10 : (𝔹 X 1 : ℝ) + q X < (𝔹 Z 2 : ℝ) + q Z := by linarith
  have h11 : 𝔹 X 1 + q X + 1 ≤ 𝔹 Z 2 + q Z := by exact_mod_cast h10
  have h12 : (𝔹 X 1 : ℝ) + q X + 1 ≤ (𝔹 Z 2 : ℝ) + q Z := by exact_mod_cast h11
  -- the blocker `l` would object to the token `Z`
  have h13 : 1 * ((𝔹 Z 2 : ℝ) + q Z - q X - 1) ≤ ρ l * ((𝔹 Z 2 : ℝ) + q Z - q X - 1) :=
    mul_le_mul_of_nonneg_right hl.le (by linarith)
  have h14 : 1 * ((𝔹 Z 2 : ℝ) + q Z - q X - 2) ≤ ρ l * ((𝔹 Z 2 : ℝ) + q Z - q X - 2) :=
    mul_le_mul_of_nonneg_right hl.le (by linarith)
  have e1 : ρ l * ((𝔹 Z 2 : ℝ) + q Z - q X - 1) = ρ l * ((𝔹 Z 2 : ℝ) + q Z) - ρ l * ((q X : ℝ) + 1) := by ring
  have e2 : ρ l * ((𝔹 Z 2 : ℝ) + q Z - q X - 2) = ρ l * ((𝔹 Z 2 : ℝ) + q Z) - ρ l * ((q X : ℝ) + 1) - ρ l := by ring
  by_cases h15 : σ l = Z
  · have h16 := K.rich_tok hl (Or.inl h15) hZ0 hZ1
    have h17 : 𝔲 l = α l * 𝔹 (σ l) 0 + 𝔹 (σ l) 1 + ρ l * ((𝔹 (σ l) 2 : ℝ) + q (σ l)) := V_cur_c _ _
    rw [h15, hZ0, hZ1] at h17
    push_cast at h17
    rcases hbl with ⟨h18, h19⟩ | ⟨h18, h19⟩ <;> linarith
  · have c0 : 0 < cur 𝔹 2 q Z 0 := by simp [cur, add, hZ0]
    have c2 : 0 < cur 𝔹 2 q Z 2 := by simp [cur, add]; omega
    have h16 := K.st.efx l Z h15 0 c0
    have h17 := K.st.efx l Z h15 2 c2
    rw [V_cur_c, hZ0, hZ1] at h16 h17
    simp only [W_0, W_2] at h16 h17
    push_cast at h16 h17
    rcases hbl with ⟨h18, h19⟩ | ⟨h18, h19⟩ <;> linarith

/-- There is no stuck state. -/
theorem contra : False := by
  obtain ⟨X, hX, _⟩ := exists_min_source (lt_of_le_of_lt (Nat.zero_le _) κ.isLt) K.stuck (fun _ => 0)
  by_cases h : X = κ
  · rw [h] at hX; exact K.W_env hX
  · rcases K.kindB h with h1 | h1 | h1 | h1
    · exact K.pile_b h h1.2.1 h1.2.2.2.1 h1.2.2.2.2 hX
    · exact K.pile_c h1.2.1 h1.2.2.1 hX
    · exact K.token_c h1.1 h1.2.1 h1.2.2.2 hX
    · exact K.token_b h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2 hX

end MS

/-- **Lemma M.** -/
theorem MH.good (H : MH α ρ D t i₀ U Y f v) {N : Fin 3 → ℕ} (hN : ∀ g, N g + Y i₀ g = ∑ m, Y m g + ![0, f, v] g) :
    GoodAt (W α ρ) N := by
  classical
  have hex : ∃ z : ℕ, ∃ l, ρ l < 1 ∧ U l ≤ f + ρ l * (z : ℝ) := ⟨v, H.C3⟩
  set z := Nat.find hex with hz
  obtain ⟨κ, pκ, need⟩ := Nat.find_spec hex
  have hzv : z ≤ v := Nat.find_min' hex H.C3
  have hw : ∀ i t, 0 ≤ W α ρ i t := fun i t => by
    fin_cases t
    · exact H.a0 i
    · exact zero_le_one
    · exact H.r0 i
  have hacc : ∀ l, Acc (W α ρ) l ![0, f, z] (U l) := by
    intro l c hc
    rw [V_W]
    have h1 := H.INQ l
    have h2 : ρ l * (z : ℝ) ≤ ρ l * v := mul_le_mul_of_nonneg_left (by exact_mod_cast hzv) (H.r0 l)
    fin_cases c
    · simp at hc
    · simp; linarith
    · have h3 : 0 < z := by simpa using hc
      simp
      by_cases hl : ρ l < 1
      · have h4 : ¬ ∃ l, ρ l < 1 ∧ U l ≤ f + ρ l * ((z - 1 : ℕ) : ℝ) := Nat.find_min hex (by omega)
        push Not at h4
        have h5 := h4 l hl
        rw [Nat.cast_sub (by omega)] at h5
        push_cast at h5
        linarith [show ρ l * ((z : ℝ) - 1) = ρ l * z - ρ l by ring]
      · linarith [not_lt.mp hl]
  obtain ⟨_, hT⟩ := place_typed (κ := κ) (X := ![0, f, z]) H.own (fun h => H.own' κ h pκ) H.acc
    (by rw [V_W]; simpa using need) hacc
  obtain ⟨σ, q, hst, hsum | ⟨hlt, hstuck⟩⟩ := insertion hw hT 2 (v - z)
  · refine goodAt_of_st hst N fun g => ?_
    have h1 := place_sum (Y := Y) (κ := κ) (δ := i₀) (X := ![0, f, z]) g
    have h2 := hN g
    rw [hsum]
    fin_cases g
    · simp at h1 h2 ⊢; omega
    · simp at h1 h2 ⊢; omega
    · simp at h1 h2 ⊢; omega
  · exact (MS.contra ⟨H, pκ, need, hst, hstuck, by omega⟩).elim

end EFX.Clock
