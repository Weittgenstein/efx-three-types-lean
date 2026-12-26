import Formal.Insert
import Formal.Sched
import Formal.Reduce

/-!
# Prices and clocks for three types of goods (paper: Section "Prices and clocks")

Types: `0 = a`, `1 = b`, `2 = c`. Values are in units of `b`: agent `i` values a good of type a at `α i`, of type b
at `1`, of type c at `ρ i`. Prices: `D` for a, `1` for b, `E` for c.

* `Pos` : agent constants `lam`, `u` with `ρ ≤ lam E`, `α ≤ lam D + u`, `1 ≤ lam`, `0 ≤ u`.
* `val_price`, `acc_price` : values are bounded through prices.
* `World` : the holders of a and the sides; `Valid` : the world fits the prices.
* `cont`, `own_value`, `acc_level` : the contents of a state at level `t`, the exact value of the own content and
  the acceptance of all contents at the level `lam t + u` (every state is EFX0).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ}

/-- Values in units of b. -/
def W (α ρ : Fin n → ℝ) : Fin n → Fin 3 → ℝ := fun i => ![α i, 1, ρ i]

@[simp] theorem W_0 (α ρ : Fin n → ℝ) (i : Fin n) : W α ρ i 0 = α i := rfl
@[simp] theorem W_1 (α ρ : Fin n → ℝ) (i : Fin n) : W α ρ i 1 = 1 := rfl
@[simp] theorem W_2 (α ρ : Fin n → ℝ) (i : Fin n) : W α ρ i 2 = ρ i := rfl

theorem V_W (α ρ : Fin n → ℝ) (i : Fin n) (x : Fin 3 → ℕ) :
    V (W α ρ) i x = α i * x 0 + x 1 + ρ i * x 2 := by
  unfold V; rw [Fin.sum_univ_three]; simp

/-- Prices of the three types. -/
def price (D E : ℝ) : Fin 3 → ℝ := ![D, 1, E]

@[simp] theorem price_0 (D E : ℝ) : price D E 0 = D := rfl
@[simp] theorem price_1 (D E : ℝ) : price D E 1 = 1 := rfl
@[simp] theorem price_2 (D E : ℝ) : price D E 2 = E := rfl

/-- Price of a content. -/
def cost (D E : ℝ) (x : Fin 3 → ℕ) : ℝ := D * x 0 + x 1 + E * x 2

/-- Agent `l`, having value `U`, does not object to the content `x`. -/
def Acc (w : Fin n → Fin 3 → ℝ) (l : Fin n) (x : Fin 3 → ℕ) (U : ℝ) : Prop := ∀ t, 0 < x t → V w l x - w l t ≤ U

theorem Acc.mono {w : Fin n → Fin 3 → ℝ} {l : Fin n} {x : Fin 3 → ℕ} {U U' : ℝ} (h : Acc w l x U) (hU : U ≤ U') :
    Acc w l x U' := fun t ht => (h t ht).trans hU

/-- Agent constants that fit the prices. -/
structure Pos (α ρ : Fin n → ℝ) (D E : ℝ) (lam u : Fin n → ℝ) : Prop where
  one : ∀ i, 1 ≤ lam i
  rho : ∀ i, ρ i ≤ lam i * E
  al : ∀ i, α i ≤ lam i * D + u i
  u0 : ∀ i, 0 ≤ u i

variable {α ρ : Fin n → ℝ} {D E : ℝ} {lam u : Fin n → ℝ}

theorem nat_le_one_cases {m : ℕ} (h : m ≤ 1) : m = 0 ∨ m = 1 := by omega

/-- **Values and prices**, value form. -/
theorem val_price (P : Pos α ρ D E lam u) (l : Fin n) (x : Fin 3 → ℕ) (hx : x 0 ≤ 1) :
    V (W α ρ) l x ≤ lam l * cost D E x + u l := by
  rw [V_W]; unfold cost
  have h1 := P.one l; have h2 := P.rho l; have h3 := P.al l; have h4 := P.u0 l
  have hb : (0 : ℝ) ≤ x 1 := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ x 2 := Nat.cast_nonneg _
  have h5 : (x 1 : ℝ) ≤ lam l * x 1 := le_mul_of_one_le_left hb h1
  have h6 : ρ l * x 2 ≤ lam l * E * x 2 := mul_le_mul_of_nonneg_right h2 hc
  rcases nat_le_one_cases hx with h0 | h0 <;> rw [h0] <;> push_cast <;> nlinarith

/-- **Values and prices**, form with one good removed. -/
theorem remove_price (P : Pos α ρ D E lam u) (l : Fin n) (x : Fin 3 → ℕ) (hx : x 0 ≤ 1) {t : Fin 3} (ht : 0 < x t) :
    V (W α ρ) l x - W α ρ l t ≤ lam l * (cost D E x - price D E t) + u l := by
  have h1 := P.one l; have h2 := P.rho l; have h3 := P.al l; have h4 := P.u0 l
  rw [V_W]; unfold cost
  have hb : (0 : ℝ) ≤ x 1 := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ x 2 := Nat.cast_nonneg _
  have h5 : (x 1 : ℝ) ≤ lam l * x 1 := le_mul_of_one_le_left hb h1
  have h6 : ρ l * x 2 ≤ lam l * E * x 2 := mul_le_mul_of_nonneg_right h2 hc
  fin_cases t
  · have h0 : x 0 = 1 := by simp at ht; omega
    simp only [Fin.zero_eta, W_0, price_0, h0]
    push_cast; nlinarith
  · have hb1 : (1 : ℝ) ≤ x 1 := by exact_mod_cast ht
    have h7 : (x 1 : ℝ) - 1 ≤ lam l * (x 1 - 1) := le_mul_of_one_le_left (by linarith) h1
    simp only [Fin.mk_one, W_1, price_1]
    rcases nat_le_one_cases hx with h0 | h0 <;> rw [h0] <;> push_cast <;> nlinarith
  · have hc1 : (1 : ℝ) ≤ x 2 := by exact_mod_cast ht
    have h7 : ρ l * ((x 2 : ℝ) - 1) ≤ lam l * E * (x 2 - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
    simp only [Fin.reduceFinMk, W_2, price_2]
    rcases nat_le_one_cases hx with h0 | h0 <;> rw [h0] <;> push_cast <;> nlinarith

/-- **Values and prices**, acceptance form: if the price of `x` without any one of its goods is at most `T`, then `x` is
accepted by an agent with value at least `lam T + u`. -/
theorem acc_price (P : Pos α ρ D E lam u) (l : Fin n) (x : Fin 3 → ℕ) (hx : x 0 ≤ 1) (T : ℝ)
    (h : ∀ t, 0 < x t → cost D E x - price D E t ≤ T) : Acc (W α ρ) l x (lam l * T + u l) := by
  intro t ht
  refine (remove_price P l x hx ht).trans ?_
  have := mul_le_mul_of_nonneg_left (h t ht) (zero_le_one.trans (P.one l))
  linarith

/-- **Blocked sources are expensive.** For a blocked content `1 + q + (price - t) > E`. -/
theorem blocked_cost (P : Pos α ρ D E lam u) (hD : E ≤ D) {B : Fin n → Fin 3 → ℕ}
    {σ : Equiv.Perm (Fin n)} {q : Fin n → ℕ} {T : ℝ} {l Y : Fin n} {t : Fin 3}
    (hU : lam l * T + u l ≤ ut (W α ρ) B 1 σ q l) (hY : B Y 0 ≤ 1) (ht : 0 < B Y t)
    (hlt : W α ρ l t < W α ρ l 1)
    (hb : ut (W α ρ) B 1 σ q l < V (W α ρ) l (cur B 1 q Y) + W α ρ l 1 - W α ρ l t) :
    E < 1 + q Y + (cost D E (B Y) - T) := by
  have ht1 : t ≠ 1 := by rintro rfl; exact lt_irrefl _ hlt
  let x : Fin 3 → ℕ := add (B Y) 1 (q Y + 1)
  have hx0 : x 0 = B Y 0 := by simp [x, add]
  have hx1 : x 1 = B Y 1 + (q Y + 1) := by simp [x, add]
  have hx2 : x 2 = B Y 2 := by simp [x, add]
  have hxt : 0 < x t := by simp only [x, add, ht1, ite_false]; omega
  have h1 := remove_price P l x (by rw [hx0]; exact hY) hxt
  have h2 : V (W α ρ) l x = V (W α ρ) l (cur B 1 q Y) + W α ρ l 1 := by
    rw [V_cur, V_addq]; push_cast; ring
  have h3 : cost D E x = cost D E (B Y) + q Y + 1 := by
    unfold cost; rw [hx0, hx1, hx2]; push_cast; ring
  have h4 : E ≤ price D E t := by
    fin_cases t
    · simpa using hD
    · exact absurd rfl ht1
    · simp
  rw [h2, h3] at h1
  have h5 : lam l * T < lam l * (cost D E (B Y) + q Y + 1 - price D E t) := by linarith
  have h6 := lt_of_mul_lt_mul_left h5 (zero_le_one.trans (P.one l))
  linarith

/-- Contents with the right totals that are accepted at levels below the own values give an EFX0 matrix. -/
theorem goodAt_of_contents {w : Fin n → Fin 3 → ℝ} {N : Fin 3 → ℕ} (B : Fin n → Fin 3 → ℕ)
    (hsum : ∀ t, ∑ j, B j t = N t) (U : Fin n → ℝ) (hU : ∀ i, U i ≤ V w i (B i))
    (hacc : ∀ i j, i ≠ j → Acc w i (B j) (U i)) : GoodAt w N :=
  ⟨B, hsum, fun i j hij t ht => (hacc i j hij t ht).trans (hU i)⟩

theorem typed_of_contents {w : Fin n → Fin 3 → ℝ} (B : Fin n → Fin 3 → ℕ) (U : Fin n → ℝ)
    (hU : ∀ i, U i ≤ V w i (B i)) (hacc : ∀ i j, i ≠ j → Acc w i (B j) (U i)) : TypedEFX' w B :=
  fun i j hij t ht => (hacc i j hij t ht).trans (hU i)

/-- A finished insertion state gives an EFX0 matrix. -/
theorem goodAt_of_st {w : Fin n → Fin 3 → ℝ} {B : Fin n → Fin 3 → ℕ} {g : Fin 3} {σ : Equiv.Perm (Fin n)}
    {q : Fin n → ℕ} (h : St w B g σ q) (N : Fin 3 → ℕ)
    (hsum : ∀ t, ∑ j, B j t + (if t = g then ∑ X, q X else 0) = N t) : GoodAt w N := by
  refine ⟨fun j => cur B g q (σ j), fun t => ?_, ?_⟩
  · rw [Equiv.sum_comp σ (fun X => cur B g q X t), ← hsum t]
    unfold cur add
    rw [Finset.sum_add_distrib]
    by_cases ht : t = g <;> simp [ht]
  · intro i j hij t ht
    exact h.efx i (σ j) (fun he => hij (σ.injective he)) t ht

/-! ## Worlds -/

/-- Holders of a good of type a, and the side of each agent (`true`: buys c, `false`: buys b). -/
structure World (n : ℕ) where
  hold : Fin n → Bool
  side : Fin n → Bool

/-- Value per unit of money. -/
noncomputable def lamb (E : ℝ) (ρ : Fin n → ℝ) (l : Fin n) : ℝ := max 1 (ρ l / E)

/-- Surplus of a holder. -/
noncomputable def surp (D E : ℝ) (α ρ : Fin n → ℝ) (l : Fin n) : ℝ := max 0 (α l - lamb E ρ l * D)

theorem pos_std (α ρ : Fin n → ℝ) (D : ℝ) {E : ℝ} (hE : 0 < E) : Pos α ρ D E (lamb E ρ) (surp D E α ρ) where
  one := fun _ => le_max_left _ _
  rho := fun i => by
    have : ρ i / E ≤ lamb E ρ i := le_max_right _ _
    rwa [div_le_iff₀ hE] at this
  al := fun i => by
    have : α i - lamb E ρ i * D ≤ surp D E α ρ i := le_max_right _ _
    linarith
  u0 := fun _ => le_max_left _ _

/-- The world `S` fits the prices `D`, `E`. -/
structure Valid (α ρ : Fin n → ℝ) (D E : ℝ) (S : World n) : Prop where
  c_side : ∀ l, S.side l = true → E ≤ ρ l
  b_side : ∀ l, S.side l = false → ρ l ≤ E
  holder : ∀ l, S.hold l = true → lamb E ρ l * D ≤ α l
  other : ∀ l, S.hold l = false → α l ≤ lamb E ρ l * D

/-- Starting time of the clock of agent `l`. -/
def sta (D : ℝ) (S : World n) (l : Fin n) : ℝ := if S.hold l then D else 0

/-- Content of agent `l` after `m` goods of its flow type. -/
def cont (S : World n) (l : Fin n) (m : ℕ) : Fin 3 → ℕ :=
  ![if S.hold l then 1 else 0, if S.side l then 0 else m, if S.side l then m else 0]

theorem cont_0_le (S : World n) (l : Fin n) (m : ℕ) : cont S l m 0 ≤ 1 := by
  unfold cont; simp; split_ifs <;> simp

theorem cost_cont (D E : ℝ) (S : World n) (l : Fin n) (m : ℕ) :
    cost D E (cont S l m) = sta D S l + pr E (S.side l) * m := by
  unfold cost cont sta
  cases S.hold l <;> cases S.side l <;> simp

theorem lamb_b {S : World n} (hE : 0 < E) (hS : Valid α ρ D E S) {l : Fin n} (h : S.side l = false) :
    lamb E ρ l = 1 := by
  unfold lamb
  rw [max_eq_left]
  rw [div_le_one hE]; exact hS.b_side l h

theorem lamb_c {S : World n} (hE : 0 < E) (hS : Valid α ρ D E S) {l : Fin n} (h : S.side l = true) :
    lamb E ρ l * E = ρ l := by
  unfold lamb
  rw [max_eq_right]
  · field_simp
  · rw [one_le_div hE]; exact hS.c_side l h

theorem surp_other {S : World n} (hS : Valid α ρ D E S) {l : Fin n} (h : S.hold l = false) :
    surp D E α ρ l = 0 := by
  unfold surp
  rw [max_eq_left]
  linarith [hS.other l h]

theorem surp_holder {S : World n} (hS : Valid α ρ D E S) {l : Fin n} (h : S.hold l = true) :
    surp D E α ρ l = α l - lamb E ρ l * D := by
  unfold surp
  rw [max_eq_right]
  linarith [hS.holder l h]

/-- The value of the own content is `lam * price + u`. -/
theorem own_value {S : World n} (hE : 0 < E) (hS : Valid α ρ D E S) (l : Fin n) (m : ℕ) :
    V (W α ρ) l (cont S l m) = lamb E ρ l * cost D E (cont S l m) + surp D E α ρ l := by
  rw [V_W]
  unfold cost cont
  cases hh : S.hold l
  · rw [surp_other hS hh]
    cases hs : S.side l
    · rw [lamb_b hE hS hs]; simp
    · have := lamb_c hE hS hs
      simp; rw [← this]; ring
  · rw [surp_holder hS hh]
    cases hs : S.side l
    · rw [lamb_b hE hS hs]; simp; ring
    · have := lamb_c hE hS hs
      simp; rw [← this]; ring

/-- Contents of a state at level `t`: every good can be removed so that the price drops to `≤ t`. -/
theorem cost_level {S : World n} (hE : 1 ≤ E) (hD : E ≤ D) {l : Fin n} {t : ℝ} (ht : 0 ≤ t) {m : ℕ}
    (h : 0 < m → sta D S l + pr E (S.side l) * ((m : ℝ) - 1) ≤ t) :
    ∀ g, 0 < cont S l m g → cost D E (cont S l m) - price D E g ≤ t := by
  intro g hg
  rw [cost_cont]
  have hpr : pr E (S.side l) ≤ D := by cases S.side l <;> simp <;> linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    fin_cases g
    · have hh : S.hold l = true := by
        by_contra hno; simp [cont, hno] at hg
      simp [sta, hh]; exact ht
    · simp [cont] at hg
    · simp [cont] at hg
  · have h1 := h hm
    fin_cases g
    · have hh : S.hold l = true := by
        by_contra hno; simp [cont, hno] at hg
      simp only [sta, hh, ite_true] at h1 ⊢
      simp only [Fin.zero_eta, price_0]
      linarith
    · have hs : S.side l = false := by
        by_contra hno
        have hs' : S.side l = true := by simpa using hno
        simp [cont, hs'] at hg
      simp only [hs, pr_false] at h1 ⊢
      simp only [Fin.mk_one, price_1]
      linarith
    · have hs : S.side l = true := by
        by_contra hno; simp [cont, hno] at hg
      simp only [hs, pr_true] at h1 ⊢
      simp only [Fin.reduceFinMk, price_2]
      linarith

/-- **Every state is EFX0**, acceptance. -/
theorem acc_level (P : Pos α ρ D E lam u) {S : World n} (hE : 1 ≤ E) (hD : E ≤ D) {l : Fin n} {t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (h : 0 < m → sta D S l + pr E (S.side l) * ((m : ℝ) - 1) ≤ t) (i : Fin n) :
    Acc (W α ρ) i (cont S l m) (lam i * t + u i) :=
  acc_price P i _ (cont_0_le S l m) t (cost_level hE hD ht h)

/-- Totals of the contents of a state. -/
theorem sum_cont (S : World n) (s : Finset (Fin n)) (k : Fin n → ℕ) :
    ∑ l ∈ s, cont S l (k l) 0 = (s.filter fun l => S.hold l = true).card ∧
      ∑ l ∈ s, cont S l (k l) 1 = cnt s S.side false k ∧ ∑ l ∈ s, cont S l (k l) 2 = cnt s S.side true k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_filter]; rfl
  · unfold cnt
    refine Finset.sum_congr rfl fun l _ => ?_
    cases h : S.side l <;> simp [cont, h]
  · unfold cnt
    refine Finset.sum_congr rfl fun l _ => ?_
    cases h : S.side l <;> simp [cont, h]

theorem cnt_univ_erase (fl : Fin n → Bool) (β : Bool) (k : Fin n → ℕ) (j : Fin n) :
    cnt univ fl β k = cnt (univ.erase j) fl β k + if fl j = β then k j else 0 := by
  unfold cnt
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j)]
  ring

end EFX.Clock
