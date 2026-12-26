import Mathlib

/-!
# Timetables (paper: Section "Prices and clocks")

Agent `l` receives goods of one flow type (`fl l = true`: type c, price `E`; `false`: type b, price `1`) at the
times `st l`, `st l + p`, `st l + 2 p`, … where `p = pr E (fl l)`. A state at level `t` is a vector `k` of numbers
of received goods such that every good given is due at time `≤ t` and every good due at a time `< t` is given
(`Lev`); goods due exactly at `t` may be given or not.

* `next_due`, `lev_update` : the next good of the timetable.
* `tri` : for target numbers `N` either some state has exactly these numbers of goods (`Compat`), or one type
  runs out strictly before the other one is used up (`Bad β`: too few of type `β`, too many of the other type).
* `star_of_bad` : without `Compat`, `Bad β` implies that at every level at which `N β` goods of type `β` are given
  more than `N (!β)` goods of the other type are given. `Bad false` is condition (P) of the paper, `Bad true` is (Q).
* `isClosed_bad` : `Bad β` is a closed condition on the price when the starting times depend continuously on it.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Sched

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Price of the flow good: type c (`true`) costs `E`, type b (`false`) costs `1`. -/
def pr (E : ℝ) (c : Bool) : ℝ := if c then E else 1

@[simp] theorem pr_true (E : ℝ) : pr E true = E := rfl
@[simp] theorem pr_false (E : ℝ) : pr E false = 1 := rfl

theorem pr_pos {E : ℝ} (hE : 0 < E) (c : Bool) : 0 < pr E c := by cases c <;> simp [hE]

/-- `k` is a state at level `t` for the agents in `s`. -/
def Lev (s : Finset ι) (st : ι → ℝ) (fl : ι → Bool) (E t : ℝ) (k : ι → ℕ) : Prop :=
  ∀ l ∈ s, (0 < k l → st l + pr E (fl l) * ((k l : ℝ) - 1) ≤ t) ∧ t ≤ st l + pr E (fl l) * k l

/-- Number of goods of type `β` given in the state `k`. -/
def cnt (s : Finset ι) (fl : ι → Bool) (β : Bool) (k : ι → ℕ) : ℕ := ∑ l ∈ s, if fl l = β then k l else 0

variable {s : Finset ι} {st : ι → ℝ} {fl : ι → Bool} {E t : ℝ} {k : ι → ℕ}

theorem cnt_update {p : ι} (hp : p ∈ s) (β : Bool) (m : ℕ) :
    cnt s fl β (Function.update k p (k p + m)) = cnt s fl β k + if fl p = β then m else 0 := by
  unfold cnt
  rw [← Finset.add_sum_erase s _ hp, ← Finset.add_sum_erase s (fun l => if fl l = β then k l else 0) hp]
  have : ∑ x ∈ s.erase p, (if fl x = β then Function.update k p (k p + m) x else 0) =
      ∑ x ∈ s.erase p, (if fl x = β then k x else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  by_cases h : fl p = β <;> simp [h]; ring

theorem cnt_congr {k' : ι → ℕ} {β : Bool} (h : ∀ l ∈ s, fl l = β → k l = k' l) : cnt s fl β k = cnt s fl β k' := by
  unfold cnt
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases hβ : fl l = β
  · simp [hβ, h l hl hβ]
  · simp [hβ]

theorem cnt_mono {k' : ι → ℕ} {β : Bool} (h : ∀ l ∈ s, fl l = β → k l ≤ k' l) : cnt s fl β k ≤ cnt s fl β k' := by
  unfold cnt
  refine Finset.sum_le_sum fun l hl => ?_
  by_cases hβ : fl l = β
  · simp [hβ, h l hl hβ]
  · simp [hβ]

theorem lev_zero (h : ∀ l ∈ s, 0 ≤ st l) : Lev s st fl E 0 (fun _ => 0) := by
  intro l hl
  simpa using h l hl

/-- The next good of the timetable: `p` is due at the level `t' ≥ t`, and no good is due before. -/
theorem next_due (hs : s.Nonempty) (h : Lev s st fl E t k) :
    ∃ p ∈ s, ∃ t', t ≤ t' ∧ t' = st p + pr E (fl p) * k p ∧ Lev s st fl E t' k := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun l => st l + pr E (fl l) * k l) hs
  refine ⟨p, hp, _, (h p hp).2, rfl, fun l hl => ⟨fun hk => ((h l hl).1 hk).trans (h p hp).2, hmin l hl⟩⟩

/-- Giving the good that is due. -/
theorem lev_update (hE : 0 < E) {p : ι} (hp : t = st p + pr E (fl p) * k p) (h : Lev s st fl E t k) :
    Lev s st fl E t (Function.update k p (k p + 1)) := by
  intro l hl
  by_cases hlp : l = p
  · subst hlp
    have := pr_pos hE (fl l)
    simp only [Function.update_self]
    push_cast
    refine ⟨fun _ => by rw [hp]; ring_nf; exact le_refl _, ?_⟩
    rw [mul_add]; linarith
  · rw [Function.update_of_ne hlp]; exact h l hl

/-- Two states: at the lower level no agent has more goods. -/
theorem le_of_lt_level (hE : 0 < E) {t' : ℝ} {k' : ι → ℕ} (h : Lev s st fl E t k) (h' : Lev s st fl E t' k')
    (ht : t < t') : ∀ l ∈ s, k l ≤ k' l := by
  intro l hl
  by_contra hno
  push Not at hno
  have h1 := (h l hl).1 (by omega)
  have h2 := (h' l hl).2
  have h3 : (k' l : ℝ) ≤ (k l : ℝ) - 1 := by
    have : k' l + 1 ≤ k l := hno
    have : ((k' l + 1 : ℕ) : ℝ) ≤ k l := by exact_mod_cast this
    push_cast at this; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (pr_pos hE (fl l)).le
  linarith

/-- Two states at the same level differ by at most one good per agent. -/
theorem le_succ_of_level (hE : 0 < E) {k' : ι → ℕ} (h : Lev s st fl E t k) (h' : Lev s st fl E t k') :
    ∀ l ∈ s, k l ≤ k' l + 1 := by
  intro l hl
  by_contra hno
  push Not at hno
  have h1 := (h l hl).1 (by omega)
  have h2 := (h' l hl).2
  have h3 : (k' l : ℝ) + 1 ≤ (k l : ℝ) - 1 := by
    have : k' l + 2 ≤ k l := hno
    have : ((k' l + 2 : ℕ) : ℝ) ≤ k l := by exact_mod_cast this
    push_cast at this; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (pr_pos hE (fl l)).le
  have := pr_pos hE (fl l)
  rw [mul_add] at h4
  linarith

/-- Between two states at one level every intermediate number of goods of type `β` occurs. -/
theorem interp (hE : 0 < E) {k₁ k₂ : ι → ℕ} (h₁ : Lev s st fl E t k₁) (h₂ : Lev s st fl E t k₂) (β : Bool) (N : ℕ)
    (hN₁ : cnt s fl β k₁ ≤ N) (hN₂ : N ≤ cnt s fl β k₂) :
    ∃ k, Lev s st fl E t k ∧ cnt s fl β k = N ∧ ∀ l, fl l ≠ β → k l = k₁ l := by
  induction hm : N - cnt s fl β k₁ generalizing k₁ with
  | zero => exact ⟨k₁, h₁, by omega, fun _ _ => rfl⟩
  | succ m ih =>
    have h3 : ∃ l ∈ s, fl l = β ∧ k₁ l < k₂ l := by
      by_contra hno
      push Not at hno
      have := cnt_mono (s := s) (fl := fl) (β := β) (k := k₂) (k' := k₁) hno
      omega
    obtain ⟨l, hl, hβ, hlt⟩ := h3
    have h4 : k₂ l = k₁ l + 1 := by have := le_succ_of_level hE h₂ h₁ l hl; omega
    have h5 : Lev s st fl E t (Function.update k₁ l (k₁ l + 1)) := by
      intro l' hl'
      by_cases hll : l' = l
      · subst hll; simp only [Function.update_self]; rw [← h4]; exact h₂ l' hl'
      · rw [Function.update_of_ne hll]; exact h₁ l' hl'
    have h6 : cnt s fl β (Function.update k₁ l (k₁ l + 1)) = cnt s fl β k₁ + 1 := by
      rw [cnt_update hl]; simp [hβ]
    obtain ⟨k, hk1, hk2, hk3⟩ := ih h5 (by omega) (by omega)
    refine ⟨k, hk1, hk2, fun l' hl' => ?_⟩
    rw [hk3 l' hl', Function.update_of_ne]
    rintro rfl; exact hl' hβ

/-- Some state gives exactly `N false` goods of type b and `N true` goods of type c. -/
def Compat (s : Finset ι) (st : ι → ℝ) (fl : ι → Bool) (E : ℝ) (N : Bool → ℕ) : Prop :=
  ∃ t k, 0 ≤ t ∧ Lev s st fl E t k ∧ ∀ β, cnt s fl β k = N β

/-- Too few goods of type `β` and too many of the other type at some level. -/
def Bad (s : Finset ι) (st : ι → ℝ) (fl : ι → Bool) (E : ℝ) (N : Bool → ℕ) (β : Bool) : Prop :=
  ∃ t k, Lev s st fl E t k ∧ cnt s fl β k + 1 ≤ N β ∧ N (!β) + 1 ≤ cnt s fl (!β) k

/-- **Trichotomy.** -/
theorem tri (hs : s.Nonempty) (hE : 0 < E) (hst : ∀ l ∈ s, 0 ≤ st l) (N : Bool → ℕ) :
    Compat s st fl E N ∨ Bad s st fl E N false ∨ Bad s st fl E N true := by
  suffices H : ∀ m t k, 0 ≤ t → Lev s st fl E t k → (∀ β, cnt s fl β k ≤ N β) →
      (N false + N true) - (cnt s fl false k + cnt s fl true k) = m →
      Compat s st fl E N ∨ Bad s st fl E N false ∨ Bad s st fl E N true by
    exact H _ 0 (fun _ => 0) le_rfl (lev_zero hst) (fun β => by simp [cnt]) rfl
  intro m
  induction m with
  | zero =>
    intro t k ht hk hle hm
    have h1 := hle false; have h2 := hle true
    exact Or.inl ⟨t, k, ht, hk, fun β => by cases β <;> omega⟩
  | succ m ih =>
    intro t k ht hk hle hm
    obtain ⟨p, hp, t', htt', ht', hk'⟩ := next_due hs hk
    have hup := lev_update hE ht' hk'
    by_cases hfull : cnt s fl (fl p) k = N (fl p)
    · -- the type of `p` is used up, the other one is not
      have h1 := hle false; have h2 := hle true
      right
      have key : Bad s st fl E N (!(fl p)) := by
        refine ⟨t', _, hup, ?_, ?_⟩
        · rw [cnt_update hp]
          cases hf : fl p <;> simp [hf] at hfull ⊢ <;> omega
        · rw [cnt_update hp]
          cases hf : fl p <;> simp [hf] at hfull ⊢ <;> omega
      cases hf : fl p
      · right; simpa [hf] using key
      · left; simpa [hf] using key
    · have h1 := hle false; have h2 := hle true
      refine ih t' _ (ht.trans htt') hup (fun β => ?_) ?_
      · rw [cnt_update hp]
        cases hf : fl p <;> cases β <;> simp [hf] at hfull ⊢ <;> omega
      · rw [cnt_update hp, cnt_update hp]
        cases hf : fl p <;> simp [hf] at hfull ⊢ <;> omega

/-- Without a compatible state, `Bad β` holds strictly at every level. -/
theorem star_of_bad (hE : 0 < E) (hst : ∀ l ∈ s, 0 ≤ st l) {N : Bool → ℕ}
    (hno : ¬ Compat s st fl E N) {β : Bool} (hbad : Bad s st fl E N β) {t : ℝ} {k : ι → ℕ}
    (hk : Lev s st fl E t k) (hN : N β ≤ cnt s fl β k) : N (!β) + 1 ≤ cnt s fl (!β) k := by
  obtain ⟨t₁, k₁, hk₁, h1, h2⟩ := hbad
  rcases lt_trichotomy t t₁ with ht | ht | ht
  · have := cnt_mono (fl := fl) (β := β) fun l hl _ => le_of_lt_level hE hk hk₁ ht l hl
    omega
  · subst ht
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha1, ha2, _⟩ := interp hE hk₁ hk β (N β) (by omega) hN
    obtain ⟨b, hb1, hb2, _⟩ := interp hE hk hk₁ (!β) (N (!β)) (by omega) (by omega)
    apply hno
    refine ⟨t, fun l => if fl l = β then a l else b l, ?_, ?_, ?_⟩
    · -- the level is nonnegative because some good is given
      have h3 : ∃ l ∈ s, 0 < k₁ l := by
        by_contra hz
        push Not at hz
        have : cnt s fl (!β) k₁ ≤ cnt s fl (!β) (fun _ => 0) := cnt_mono fun l hl _ => hz l hl
        have h0 : cnt s fl (!β) (fun _ => 0) = 0 := by simp [cnt]
        omega
      obtain ⟨l, hl, hl0⟩ := h3
      have h4 := (hk₁ l hl).1 hl0
      have h5 : (1 : ℝ) ≤ k₁ l := by exact_mod_cast hl0
      have h6 := mul_nonneg (pr_pos hE (fl l)).le (sub_nonneg.mpr h5)
      linarith [hst l hl]
    · intro l hl
      by_cases hβ : fl l = β
      · simp only [hβ, ite_true]; rw [← hβ]; exact ha1 l hl
      · simp only [hβ, ite_false]; exact hb1 l hl
    · intro γ
      by_cases hγ : γ = β
      · subst hγ
        rw [← ha2]
        exact cnt_congr fun l _ hl => by simp [hl]
      · have hγ' : γ = !β := by cases γ <;> cases β <;> simp_all
        rw [hγ', ← hb2]
        exact cnt_congr fun l _ hl => by
          have : fl l ≠ β := by rw [hl]; cases β <;> simp
          simp [this]
  · have := cnt_mono (fl := fl) (β := !β) fun l hl _ => le_of_lt_level hE hk₁ hk ht l hl
    omega

/-! ## One agent takes the rest -/

/-- The least number `m` of steps of length `p` that covers `x`. -/
theorem exists_count {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃ m : ℕ, (0 < m → p * ((m : ℝ) - 1) < x) ∧ x ≤ p * m ∧ ∀ m' : ℕ, x ≤ p * m' → m ≤ m' := by
  classical
  have hex : ∃ m : ℕ, x ≤ p * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (x / p)
    refine ⟨m, ?_⟩
    rw [div_le_iff₀ hp] at hm
    linarith
  refine ⟨Nat.find hex, fun h => ?_, Nat.find_spec hex, fun m' hm' => Nat.find_min' hex hm'⟩
  have h1 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  rw [Nat.cast_sub h, Nat.cast_one] at h1
  exact not_le.mp h1

theorem lev_between {t' t'' : ℝ} (h : Lev s st fl E t k) (h' : Lev s st fl E t' k) (h1 : t ≤ t'') (h2 : t'' ≤ t') :
    Lev s st fl E t'' k :=
  fun l hl => ⟨fun hk => ((h l hl).1 hk).trans h1, h2.trans (h' l hl).2⟩

/-- **The rest for one agent.** The agents in `s` follow the timetable; an agent `j` outside of `s` whose
clock starts at `sj` buys either type. `hP`, `hQ` are the statements P, Q for the timetables in which `j` buys c
or b. At the last state at which `j` is satisfied with all remaining goods, either `j` is satisfied exactly, or the
next good to be given would dissatisfy `j`. -/
theorem single_loop (hs : s.Nonempty) (hE : 0 < E) (hst : ∀ l ∈ s, 0 ≤ st l) {sj : ℝ} (hsj : 0 ≤ sj)
    (N : Bool → ℕ)
    (hP : ∀ t k (x : ℕ), Lev s st fl E t k → (0 < x → sj + E * ((x : ℝ) - 1) ≤ t) → t ≤ sj + E * x →
      N false ≤ cnt s fl false k → N true + 1 ≤ cnt s fl true k + x)
    (hQ : ∀ t k (y : ℕ), Lev s st fl E t k → (0 < y → sj + ((y : ℝ) - 1) ≤ t) → t ≤ sj + y →
      N true ≤ cnt s fl true k → N false + 1 ≤ cnt s fl false k + y) :
    ∃ t k, ∃ f w : ℕ, 0 ≤ t ∧ Lev s st fl E t k ∧ cnt s fl false k + f = N false ∧ cnt s fl true k + w = N true ∧
      t ≤ sj + f + E * w ∧ (sj + f + E * w = t ∨ (1 ≤ f ∧ sj + f - 1 + E * w < t) ∨
        (1 ≤ w ∧ sj + f + E * ((w : ℝ) - 1) < t ∧ ∃ p ∈ s, fl p = true ∧ t = st p + E * k p)) := by
  suffices H : ∀ m : ℕ, ∀ t k, ∀ f w : ℕ, f + w = m → 0 ≤ t → Lev s st fl E t k → cnt s fl false k + f = N false →
      cnt s fl true k + w = N true → t ≤ sj + f + E * w →
      ∃ t k, ∃ f w : ℕ, 0 ≤ t ∧ Lev s st fl E t k ∧ cnt s fl false k + f = N false ∧ cnt s fl true k + w = N true ∧
      t ≤ sj + f + E * w ∧ (sj + f + E * w = t ∨ (1 ≤ f ∧ sj + f - 1 + E * w < t) ∨
        (1 ≤ w ∧ sj + f + E * ((w : ℝ) - 1) < t ∧ ∃ p ∈ s, fl p = true ∧ t = st p + E * k p)) by
    refine H _ 0 (fun _ => 0) (N false) (N true) rfl le_rfl (lev_zero hst) (by simp [cnt]) (by simp [cnt]) ?_
    have h1 : (0 : ℝ) ≤ N false := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ E * N true := mul_nonneg hE.le (Nat.cast_nonneg _)
    linarith
  intro m
  induction m with
  | zero =>
    intro t k f w hm ht hk hf hw hC
    have hf0 : f = 0 := by omega
    have hw0 : w = 0 := by omega
    subst hf0 hw0
    -- nothing is left: `t ≤ sj`, contradiction with P unless ... : both types are used up
    exfalso
    have h1 := hP t k 0 hk (by simp) (by simpa using hC) (by omega)
    omega
  | succ m ih =>
    intro t k f w hm ht hk hf hw hC
    obtain ⟨p, hp, t', htt', ht', hk'⟩ := next_due hs hk
    by_cases hlt : sj + f + E * w ≤ t'
    · exact ⟨_, k, f, w, ht.trans hC, lev_between hk hk' hC hlt, hf, hw, le_rfl, Or.inl rfl⟩
    · push Not at hlt
      have hup := lev_update hE ht' hk'
      cases hfl : fl p
      · -- a good of type b is due
        rcases Nat.eq_zero_or_pos f with hf0 | hf0
        · exfalso
          subst hf0
          obtain ⟨x, hx1, hx2, hx3⟩ := exists_count hE (t' - sj)
          have h1 := hP t' k x hk' (fun h => by linarith [hx1 h]) (by linarith) (by omega)
          have h2 := hx3 w (by push_cast at hlt; linarith)
          omega
        · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          by_cases hC' : t' ≤ sj + f' + E * w
          · refine ih t' _ f' w (by omega) (ht.trans htt') hup ?_ ?_ hC'
            · rw [cnt_update hp]; simp [hfl]; omega
            · rw [cnt_update hp]; simp [hfl]; omega
          · push Not at hC'
            refine ⟨t', k, f' + 1, w, ht.trans htt', hk', hf, hw, hlt.le, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
            push_cast; linarith
      · -- a good of type c is due
        rcases Nat.eq_zero_or_pos w with hw0 | hw0
        · exfalso
          subst hw0
          obtain ⟨y, hy1, hy2, hy3⟩ := exists_count one_pos (t' - sj)
          have h1 := hQ t' k y hk' (fun h => by linarith [hy1 h]) (by linarith) (by omega)
          have h2 := hy3 f (by push_cast at hlt; linarith)
          omega
        · obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
          by_cases hC' : t' ≤ sj + f + E * w'
          · refine ih t' _ f w' (by omega) (ht.trans htt') hup ?_ ?_ hC'
            · rw [cnt_update hp]; simp [hfl]; omega
            · rw [cnt_update hp]; simp [hfl]; omega
          · push Not at hC'
            refine ⟨t', k, f, w' + 1, ht.trans htt', hk', hf, hw, hlt.le, Or.inr (Or.inr ⟨by omega, ?_, p, hp, hfl, ?_⟩)⟩
            · push_cast; linarith
            · rw [ht', hfl]; simp

/-- Following the timetable for `m` more goods (one flow type). -/
theorem deal_more (hs : s.Nonempty) (hE : 0 < E) {β : Bool} (h : Lev s st (fun _ => β) E t k) (m : ℕ) :
    ∃ t' k', t ≤ t' ∧ Lev s st (fun _ => β) E t' k' ∧ ∑ l ∈ s, k' l = ∑ l ∈ s, k l + m ∧ ∀ l, k l ≤ k' l := by
  induction m generalizing t k with
  | zero => exact ⟨t, k, le_rfl, h, by simp, fun _ => le_rfl⟩
  | succ m ih =>
    obtain ⟨p, hp, t₁, ht₁, hdue, h₁⟩ := next_due hs h
    obtain ⟨t', k', h2, h3, h4, h5⟩ := ih (lev_update hE hdue h₁)
    refine ⟨t', k', ht₁.trans h2, h3, ?_, fun l => le_trans ?_ (h5 l)⟩
    · rw [h4, Finset.sum_update_of_mem hp, ← Finset.add_sum_erase s k hp, Finset.sdiff_singleton_eq_erase]
      ring
    · by_cases hl : l = p
      · subst hl; simp
      · rw [Function.update_of_ne hl]

/-! ## `Bad` is closed in the price -/

/-- Taking back the good given last. -/
theorem undeal (hE : 0 < E) (h : Lev s st fl E t k) (hk : ∃ l ∈ s, 0 < k l) :
    ∃ t', ∃ p ∈ s, 0 < k p ∧ Lev s st fl E t' (Function.update k p (k p - 1)) := by
  obtain ⟨l0, hl0, hk0⟩ := hk
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (s.filter fun l => 0 < k l)
    (fun l => st l + pr E (fl l) * ((k l : ℝ) - 1)) ⟨l0, by simp [hl0, hk0]⟩
  simp only [Finset.mem_filter] at hp hmax
  refine ⟨st p + pr E (fl p) * ((k p : ℝ) - 1), p, hp.1, hp.2, fun l hl => ?_⟩
  have hpp := pr_pos hE (fl p)
  by_cases hlp : l = p
  · subst hlp
    have h1 : ((k l - 1 : ℕ) : ℝ) = (k l : ℝ) - 1 := by rw [Nat.cast_sub hp.2]; simp
    simp only [Function.update_self, h1]
    refine ⟨fun _ => ?_, le_rfl⟩
    have : pr E (fl l) * ((k l : ℝ) - 1 - 1) ≤ pr E (fl l) * ((k l : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hpp.le
    linarith
  · rw [Function.update_of_ne hlp]
    exact ⟨fun hk => hmax l ⟨hl, hk⟩, ((h p hp.1).1 hp.2).trans (h l hl).2⟩

/-- In `Bad β` the number of goods of the other type may be taken to be exactly `N (!β) + 1`. -/
theorem bad_exact (hE : 0 < E) {N : Bool → ℕ} {β : Bool} (h : Bad s st fl E N β) :
    ∃ t k, Lev s st fl E t k ∧ cnt s fl β k + 1 ≤ N β ∧ cnt s fl (!β) k = N (!β) + 1 := by
  obtain ⟨t, k, hk, h1, h2⟩ := h
  induction hm : cnt s fl β k + cnt s fl (!β) k using Nat.strong_induction_on generalizing t k with
  | _ m ih =>
    by_cases h3 : cnt s fl (!β) k = N (!β) + 1
    · exact ⟨t, k, hk, h1, h3⟩
    · have h4 : ∃ l ∈ s, 0 < k l := by
        by_contra hz
        push Not at hz
        have : cnt s fl (!β) k ≤ cnt s fl (!β) (fun _ => 0) := cnt_mono fun l hl _ => hz l hl
        have h0 : cnt s fl (!β) (fun _ => 0) = 0 := by simp [cnt]
        omega
      obtain ⟨t', p, hp, hkp, hk'⟩ := undeal hE hk h4
      have h5 : ∀ γ, cnt s fl γ k = cnt s fl γ (Function.update k p (k p - 1)) + if fl p = γ then 1 else 0 := by
        intro γ
        have := cnt_update (fl := fl) (k := Function.update k p (k p - 1)) hp γ 1
        rw [← this]
        congr 1
        rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel hkp, Function.update_eq_self]
      have h6 := h5 β; have h7 := h5 (!β)
      have h8 : (fl p = β ∧ ¬ fl p = !β) ∨ (¬ fl p = β ∧ fl p = !β) := by
        cases fl p <;> cases β <;> simp
      rcases h8 with ⟨h8, h9⟩ | ⟨h8, h9⟩
      · rw [ite_eq_left h8] at h6; rw [ite_eq_right h9] at h7
        exact ih _ (by omega) t' _ hk' (by omega) (by omega) rfl
      · rw [ite_eq_right h8] at h6; rw [ite_eq_left h9] at h7
        exact ih _ (by omega) t' _ hk' (by omega) (by omega) rfl

theorem le_cnt {l : ι} (hl : l ∈ s) (k : ι → ℕ) : k l ≤ cnt s fl (fl l) k := by
  unfold cnt
  refine le_trans ?_ (Finset.single_le_sum (f := fun x => if fl x = fl l then k x else 0) (fun _ _ => Nat.zero_le _) hl)
  simp

/-- The level can be eliminated from `Lev`. -/
theorem exists_lev_iff (hs : s.Nonempty) (st : ι → ℝ) (fl : ι → Bool) (E : ℝ) (k : ι → ℕ) :
    (∃ t, Lev s st fl E t k) ↔ ∀ l ∈ s, 0 < k l → ∀ l' ∈ s,
      st l + pr E (fl l) * ((k l : ℝ) - 1) ≤ st l' + pr E (fl l') * k l' := by
  constructor
  · rintro ⟨t, h⟩ l hl hk l' hl'
    exact ((h l hl).1 hk).trans (h l' hl').2
  · intro h
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun l => st l + pr E (fl l) * k l) hs
    exact ⟨_, fun l hl => ⟨fun hk => h l hl hk p hp, hmin l hl⟩⟩

theorem lev_congr {k' : ι → ℕ} (h : ∀ l ∈ s, k l = k' l) : Lev s st fl E t k ↔ Lev s st fl E t k' := by
  constructor <;> intro H l hl
  · rw [← h l hl]; exact H l hl
  · rw [h l hl]; exact H l hl

/-- **Closedness.** If the starting times depend continuously on the price, `Bad β` is a closed condition. -/
theorem isClosed_bad (hs : s.Nonempty) (st : ℝ → ι → ℝ) (hst : ∀ l, Continuous fun E => st E l)
    (fl : ι → Bool) (N : Bool → ℕ) (β : Bool) (lo hi : ℝ) (hlo : 0 < lo) :
    IsClosed {E | E ∈ Set.Icc lo hi ∧ Bad s (st E) fl E N β} := by
  classical
  let M := N false + N true + 1
  have h1 : {E | E ∈ Set.Icc lo hi ∧ Bad s (st E) fl E N β} =
      ⋃ k ∈ {k : ι → Fin (M + 1) | cnt s fl β (fun l => (k l : ℕ)) + 1 ≤ N β ∧
        N (!β) + 1 ≤ cnt s fl (!β) (fun l => (k l : ℕ))},
        {E | E ∈ Set.Icc lo hi ∧ ∀ l ∈ s, 0 < (k l : ℕ) → ∀ l' ∈ s,
          st E l + pr E (fl l) * (((k l : ℕ) : ℝ) - 1) ≤ st E l' + pr E (fl l') * ((k l' : ℕ) : ℝ)} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hE, hbad⟩
      obtain ⟨t, k, hk, h2, h3⟩ := bad_exact (hlo.trans_le hE.1) hbad
      have hb : ∀ l ∈ s, k l < M + 1 := by
        intro l hl
        have h4 := le_cnt (fl := fl) hl k
        have h5 : N β ≤ N false + N true := by cases β <;> omega
        have h6 : N (!β) ≤ N false + N true := by cases β <;> simp
        by_cases hβ : fl l = β
        · rw [hβ] at h4; omega
        · have : fl l = !β := by cases hf : fl l <;> cases β <;> simp_all
          rw [this] at h4; omega
      let k' : ι → Fin (M + 1) := fun l => if hl : l ∈ s then ⟨k l, hb l hl⟩ else 0
      have hkk : ∀ l ∈ s, k l = ((k' l : Fin (M + 1)) : ℕ) := fun l hl => by simp [k', hl]
      refine ⟨k', ⟨?_, ?_⟩, hE, ?_⟩
      · rw [← cnt_congr fun l hl _ => hkk l hl]; exact h2
      · rw [← cnt_congr fun l hl _ => hkk l hl]; exact h3.ge
      · exact (exists_lev_iff hs _ _ _ _).mp ⟨t, (lev_congr hkk).mp hk⟩
    · rintro ⟨k, ⟨h2, h3⟩, hE, h4⟩
      obtain ⟨t, ht⟩ := (exists_lev_iff hs (st E) fl E (fun l => (k l : ℕ))).mpr h4
      exact ⟨hE, t, _, ht, h2, h3⟩
  rw [h1]
  have hpr : ∀ c, Continuous fun E => pr E c := by
    intro c; cases c
    · exact continuous_const
    · exact continuous_id
  refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun k _ => ?_
  have h5 : {E | E ∈ Set.Icc lo hi ∧ ∀ l ∈ s, 0 < (k l : ℕ) → ∀ l' ∈ s,
        st E l + pr E (fl l) * (((k l : ℕ) : ℝ) - 1) ≤ st E l' + pr E (fl l') * ((k l' : ℕ) : ℝ)} =
      Set.Icc lo hi ∩ ⋂ l ∈ s, ⋂ (_ : 0 < (k l : ℕ)), ⋂ l' ∈ s,
        {E | st E l + pr E (fl l) * (((k l : ℕ) : ℝ) - 1) ≤ st E l' + pr E (fl l') * ((k l' : ℕ) : ℝ)} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h5]
  refine isClosed_Icc.inter ?_
  refine isClosed_biInter fun l _ => isClosed_iInter fun _ => isClosed_biInter fun l' _ => ?_
  exact isClosed_le ((hst l).add ((hpr _).mul continuous_const)) ((hst l').add ((hpr _).mul continuous_const))

/-- **Critical pair.** Finitely many worlds, each valid on a closed set of prices; at every price some world is
valid, and every valid world is of kind `PP` or `QQ`. If `PP` occurs at the lower end and `QQ` at the upper end,
then at some price a valid world of kind `PP` and a valid world of kind `QQ` occur together. -/
theorem critical_pair {W : Type*} [Finite W] (PP QQ : W → Set ℝ) {lo hi : ℝ} (hlo : lo ≤ hi)
    (hP : ∀ S, IsClosed (PP S)) (hQ : ∀ S, IsClosed (QQ S))
    (hcov : ∀ E ∈ Set.Icc lo hi, ∃ S, E ∈ PP S ∨ E ∈ QQ S)
    (h0 : ∃ S, lo ∈ PP S) (h1 : ∃ S, hi ∈ QQ S) :
    ∃ E ∈ Set.Icc lo hi, (∃ S, E ∈ PP S) ∧ ∃ S, E ∈ QQ S := by
  have hc := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := lo) (b := hi))
    (⋃ S, PP S) (⋃ S, QQ S) (isClosed_iUnion_of_finite hP) (isClosed_iUnion_of_finite hQ)
    (fun E hE => by
      obtain ⟨S, hS | hS⟩ := hcov E hE
      · exact Or.inl (Set.mem_iUnion.mpr ⟨S, hS⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨S, hS⟩))
    (by obtain ⟨S, hS⟩ := h0; exact ⟨lo, ⟨le_rfl, hlo⟩, Set.mem_iUnion.mpr ⟨S, hS⟩⟩)
    (by obtain ⟨S, hS⟩ := h1; exact ⟨hi, ⟨hlo, le_rfl⟩, Set.mem_iUnion.mpr ⟨S, hS⟩⟩)
  obtain ⟨E, hE, h2, h3⟩ := hc
  exact ⟨E, hE, Set.mem_iUnion.mp h2, Set.mem_iUnion.mp h3⟩

/-! ## Comparing worlds -/

/-- The greatest number `m` of goods given up to `x`. -/
theorem exists_count_max {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ∃ m : ℕ, (0 < m → p * ((m : ℝ) - 1) ≤ x) ∧ x ≤ p * m ∧ ∀ m' : ℕ, (0 < m' → p * ((m' : ℝ) - 1) ≤ x) → m' ≤ m := by
  obtain ⟨m, h1, h2, h3⟩ := exists_count hp x
  by_cases hx : p * m ≤ x
  · refine ⟨m + 1, fun _ => by push_cast; linarith, by push_cast; linarith, fun m' hm' => ?_⟩
    by_contra hno
    push Not at hno
    have h4 := hm' (by omega)
    have h5 : ((m + 2 : ℕ) : ℝ) ≤ m' := by exact_mod_cast hno
    push_cast at h5
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ m' - 1 by linarith) hp.le
    linarith
  · push Not at hx
    refine ⟨m, fun h => (h1 h).le, h2, fun m' hm' => ?_⟩
    by_contra hno
    push Not at hno
    have h4 := hm' (by omega)
    have h5 : ((m + 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast hno
    push_cast at h5
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ m' - 1 by linarith) hp.le
    linarith

/-- If type c is bought by more agents and earlier, and type b by fewer agents and later, P is kept. -/
theorem bad_false_mono (hE : 0 < E) {st' : ι → ℝ} {fl' : ι → Bool} {N : Bool → ℕ}
    (hb : ∀ l ∈ s, fl' l = false → fl l = false ∧ st l ≤ st' l)
    (hc : ∀ l ∈ s, fl l = true → fl' l = true ∧ st' l ≤ st l)
    (h : Bad s st fl E N false) : Bad s st' fl' E N false := by
  classical
  obtain ⟨t, k, hk, h1, h2⟩ := h
  choose m hm1 hm2 hm3 using fun l => exists_count (pr_pos hE (fl' l)) (t - st' l)
  choose M hM1 hM2 hM3 using fun l => exists_count_max (pr_pos hE (fl' l)) (t - st' l)
  refine ⟨t, fun l => if fl' l then M l else m l, fun l _ => ?_, le_trans ?_ h1, le_trans h2 ?_⟩
  · cases hf : fl' l
    · simp only [hf, Bool.false_eq_true, ite_false]
      have a1 := hm1 l; have a2 := hm2 l
      rw [hf] at a1 a2
      exact ⟨fun h0 => by linarith [a1 h0], by linarith⟩
    · simp only [hf, ite_true]
      have a1 := hM1 l; have a2 := hM2 l
      rw [hf] at a1 a2
      exact ⟨fun h0 => by linarith [a1 h0], by linarith⟩
  · refine Nat.add_le_add_right ?_ 1
    unfold cnt
    refine Finset.sum_le_sum fun l hl => ?_
    cases hf : fl' l
    · obtain ⟨h3, h4⟩ := hb l hl hf
      simp only [hf, h3, ite_true, Bool.false_eq_true, ite_false]
      refine hm3 l (k l) ?_
      have := (hk l hl).2
      rw [h3] at this; rw [hf]; linarith
    · simp
  · unfold cnt
    refine Finset.sum_le_sum fun l hl => ?_
    cases hf : fl l
    · simp
    · obtain ⟨h3, h4⟩ := hc l hl hf
      simp only [h3, Bool.not_false, ite_true]
      refine hM3 l (k l) fun h0 => ?_
      have := (hk l hl).1 h0
      rw [hf] at this; rw [h3]; linarith

/-- P and Q exclude each other when no state is compatible. -/
theorem not_both_bad (hE : 0 < E) (hst : ∀ l ∈ s, 0 ≤ st l) {N : Bool → ℕ}
    (hno : ¬ Compat s st fl E N) : ¬ (Bad s st fl E N false ∧ Bad s st fl E N true) := by
  rintro ⟨h1, t, k, hk, h2, h3⟩
  have := star_of_bad hE hst hno h1 hk (by simp at h3; omega)
  simp only [Bool.not_false] at this
  omega

/-- On a path from a point of kind `Φ` to a point of kind `Ψ` there is a step from `Φ` to `Ψ`. -/
theorem chain {X : Type*} {r : X → X → Prop} {Φ Ψ : X → Prop} {a b : X} (h : Relation.ReflTransGen r a b)
    (hb : Ψ b) (hno : ¬ (Φ b ∧ Ψ b)) (hor : ∀ c d, r c d → Φ d ∨ Ψ d) (ha : Φ a) :
    ∃ c d, r c d ∧ Φ c ∧ Ψ d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd ⟨ha, hb⟩ hno
  | head h1 _ ih =>
    rcases hor _ _ h1 with h3 | h3
    · exact ih h3
    · exact ⟨_, _, h1, ha, h3⟩

/-- Changing a Boolean vector one coordinate at a time. -/
theorem side_path (a b : ι → Bool) :
    Relation.ReflTransGen (fun c d : ι → Bool => (∀ l, c l = a l ∨ c l = b l) ∧ (∀ l, d l = a l ∨ d l = b l) ∧
      ∃ j, c j ≠ d j ∧ ∀ l, l ≠ j → d l = c l) a b := by
  classical
  have H : ∀ A : Finset ι, Relation.ReflTransGen (fun c d : ι → Bool => (∀ l, c l = a l ∨ c l = b l) ∧
      (∀ l, d l = a l ∨ d l = b l) ∧ ∃ j, c j ≠ d j ∧ ∀ l, l ≠ j → d l = c l) a
      (fun l => if l ∈ A then b l else a l) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | insert j A hj ih =>
      by_cases hab : a j = b j
      · have : (fun l => if l ∈ insert j A then b l else a l) = fun l => if l ∈ A then b l else a l := by
          funext l
          by_cases hl : l = j
          · subst hl; simp [hj, hab]
          · simp [Finset.mem_insert, hl]
        rw [this]; exact ih
      · refine ih.tail ⟨fun l => ?_, fun l => ?_, j, ?_, fun l hl => ?_⟩
        · by_cases hl : l ∈ A <;> simp [hl]
        · by_cases hl : l ∈ insert j A
          · right; simp only [hl, ite_true]
          · left; simp only [hl, ite_false]
        · simpa [hj] using hab
        · simp [Finset.mem_insert, hl]
  simpa using H univ

end EFX.Sched
