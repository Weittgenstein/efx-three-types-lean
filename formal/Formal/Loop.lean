import Formal.Sched

/-!
# Following a timetable up to the last state with a property (paper: Section "Two agents exchange a token")

`Ord prio t k` : among the goods due exactly at the level `t`, those of agents with smaller `prio` were given first.
`loop` : if the property `Φ t k` holds at the start, is closed and monotone in the level and fails above some level,
there is a last state with `Φ`: either no good is due at its level and `Φ` fails at all higher levels (tight), or a
good is due (the first one in the order) and `Φ` fails after it is given.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Sched

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {st : ι → ℝ} {fl : ι → Bool} {E t : ℝ} {k : ι → ℕ}

/-- Goods due at the level `t` are given in the order of `prio`. -/
def Ord (st : ι → ℝ) (fl : ι → Bool) (E : ℝ) (prio : ι → ℕ) (t : ℝ) (k : ι → ℕ) : Prop :=
  ∀ j j', 0 < k j → st j + pr E (fl j) * ((k j : ℝ) - 1) = t → st j' + pr E (fl j') * k j' = t → prio j ≤ prio j'

theorem count_le (hE : 1 ≤ E) (hst : ∀ l, 0 ≤ st l) (h : Lev univ st fl E t k) {B : ℝ} (htB : t ≤ B) (j : ι) :
    k j ≤ ⌈B⌉₊ + 1 := by
  by_contra hno
  push Not at hno
  have h1 := (h j (Finset.mem_univ _)).1 (by omega)
  have hp : 1 ≤ pr E (fl j) := by cases fl j <;> simp [hE]
  have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (k j : ℝ) - 1 := by
    have : ⌈B⌉₊ + 2 ≤ k j := hno
    have : ((⌈B⌉₊ + 2 : ℕ) : ℝ) ≤ k j := by exact_mod_cast this
    push_cast at this; linarith
  have h3 : (k j : ℝ) - 1 ≤ pr E (fl j) * ((k j : ℝ) - 1) :=
    le_mul_of_one_le_left (by have := Nat.cast_nonneg (α := ℝ) ⌈B⌉₊; linarith) hp
  have := Nat.le_ceil B
  linarith [hst j]

/-- **The last state with a property.** -/
theorem loop [Nonempty ι] (hE : 1 ≤ E) (hst : ∀ l, 0 ≤ st l) (prio : ι → ℕ) (Φ : ℝ → (ι → ℕ) → Prop)
    (hcl : ∀ k, IsClosed {t | Φ t k}) (hmono : ∀ t t' k, t ≤ t' → Φ t' k → Φ t k) (B : ℝ)
    (hB : ∀ t k, Φ t k → t ≤ B) (h0 : Φ 0 (fun _ => 0)) :
    ∃ t k, 0 ≤ t ∧ Lev univ st fl E t k ∧ Ord st fl E prio t k ∧ Φ t k ∧
      (((∀ j, t < st j + pr E (fl j) * k j) ∧ ∀ t', t < t' → ¬ Φ t' k) ∨
        ∃ j, st j + pr E (fl j) * k j = t ∧ (∀ j', st j' + pr E (fl j') * k j' = t → prio j ≤ prio j') ∧
          ¬ Φ t (Function.update k j (k j + 1))) := by
  classical
  have hE0 : 0 < E := by linarith
  have hpos := fun j => pr_pos hE0 (fl j)
  set C : ℕ := ∑ _j : ι, (⌈B⌉₊ + 1) with hC
  have hsum : ∀ t k, Lev univ st fl E t k → Φ t k → ∑ j, k j ≤ C := fun t k h hΦ =>
    Finset.sum_le_sum fun j _ => count_le hE hst h (hB t k hΦ) j
  suffices H : ∀ m t k, C - ∑ j, k j = m → 0 ≤ t → Lev univ st fl E t k → Ord st fl E prio t k → Φ t k →
      ∃ t k, 0 ≤ t ∧ Lev univ st fl E t k ∧ Ord st fl E prio t k ∧ Φ t k ∧
      (((∀ j, t < st j + pr E (fl j) * k j) ∧ ∀ t', t < t' → ¬ Φ t' k) ∨
        ∃ j, st j + pr E (fl j) * k j = t ∧ (∀ j', st j' + pr E (fl j') * k j' = t → prio j ≤ prio j') ∧
          ¬ Φ t (Function.update k j (k j + 1))) from
    H _ 0 (fun _ => 0) rfl le_rfl (lev_zero fun l _ => hst l) (fun j j' h => absurd h (lt_irrefl _)) h0
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t k hm ht hk hord hΦ
    obtain ⟨p, _, t₁, ht₁, hp, hk₁⟩ := next_due Finset.univ_nonempty hk
    by_cases hΦ₁ : Φ t₁ k
    · -- the goods due at `t₁` : take the first one in the order
      have hord₁ : Ord st fl E prio t₁ k := by
        rcases ht₁.eq_or_lt with h | h
        · rw [← h]; exact hord
        · intro j j' hj h1 _
          have := (hk j (Finset.mem_univ _)).1 hj
          exact absurd (h1 ▸ h) (not_lt.mpr this)
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (univ.filter fun j => st j + pr E (fl j) * k j = t₁) prio
        ⟨p, by simp [hp.symm]⟩
      have hj' : st j + pr E (fl j) * k j = t₁ := by simpa using hj
      have hmin' : ∀ j', st j' + pr E (fl j') * k j' = t₁ → prio j ≤ prio j' := fun j' h => hmin j' (by simpa using h)
      by_cases hΦ₂ : Φ t₁ (Function.update k j (k j + 1))
      · have hk₂ : Lev univ st fl E t₁ (Function.update k j (k j + 1)) := lev_update hE0 hj'.symm hk₁
        have hs : ∑ x, Function.update k j (k j + 1) x = ∑ x, k x + 1 := by
          rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase univ k (Finset.mem_univ j),
            Finset.sdiff_singleton_eq_erase]; ring
        refine ih (C - ∑ x, Function.update k j (k j + 1) x) ?_ t₁ _ rfl (ht.trans ht₁) hk₂ ?_ hΦ₂
        · have := hsum _ _ hk₂ hΦ₂
          omega
        · intro a a' ha h1 h2
          have h3 : st a' + pr E (fl a') * k a' = t₁ := by
            by_cases h4 : a' = j
            · rw [h4]; exact hj'
            · rwa [Function.update_of_ne h4] at h2
          by_cases h4 : a = j
          · rw [h4]; exact hmin' a' h3
          · rw [Function.update_of_ne h4] at ha h1
            exact hord₁ a a' ha h1 h3
      · exact ⟨t₁, k, ht.trans ht₁, hk₁, hord₁, hΦ₁, Or.inr ⟨j, hj', hmin', hΦ₂⟩⟩
    · -- the property ends before the next good is due
      obtain ⟨t₂, ⟨h1, h2⟩, h3⟩ := (isCompact_Icc.inter_right (hcl k) (s := Set.Icc t t₁)).exists_isGreatest
        ⟨t, ⟨le_rfl, ht₁⟩, hΦ⟩
      have h2' : Φ t₂ k := h2
      have h4 : t₂ < t₁ := lt_of_le_of_ne h1.2 fun h => hΦ₁ (h ▸ h2')
      have h5 : ∀ j, t₂ < st j + pr E (fl j) * k j := fun j => h4.trans_le (hk₁ j (Finset.mem_univ _)).2
      refine ⟨t₂, k, ht.trans h1.1, fun l hl => ⟨fun h => ((hk l hl).1 h).trans h1.1, (h5 l).le⟩, ?_, h2',
        Or.inl ⟨h5, fun t' ht' hΦ' => ?_⟩⟩
      · intro j j' _ _ h6
        exact absurd h6 (h5 j').ne'
      · by_cases h6 : t' ≤ t₁
        · exact absurd (h3 ⟨⟨h1.1.trans ht'.le, h6⟩, hΦ'⟩) (not_le.mpr ht')
        · exact hΦ₁ (hmono t₁ t' k (not_le.mp h6).le hΦ')

end EFX.Sched
