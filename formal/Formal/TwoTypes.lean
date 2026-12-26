import Formal.Bridge

/-!
# EFX for two types of goods, any number of agents and goods

Count-model proof of the theorem of Gorantla, Marwaha and Velusamy (arXiv 2202.05186, Thm 3.1),
strengthened to EFX0 for nonnegative values via `efx0_of_efx_pos_typed`.

Construction (positive values `w i 0, w i 1`):
1. `N1 = {i | w i 1 < w i 0}`, `N2` the rest. `R` full rounds: `N1` agents take a type-0 good,
   `N2` agents a type-1 good, while both types still have enough goods for the round.
2. The type `a` that ran short is handed to the top `u_a` agents `P ⊆ N_a` by ratio `w a / w b`.
3. All remaining goods are of type `b`. Agents outside `P` receive them in rounds while no agent of
   `P` envies anyone (stage `S3`); then rounds over everybody, `P` first (stage `S4`).
The final allocation is described by its count matrix; `efx_S3` and `efx_S4` check the EFX0 inequalities
for every ordered pair of roles (`P`, `Q = N_a \ P`, `N_b`), and `stage_exists` shows one of the two
descriptions is always available.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.TwoTypes

variable {n : ℕ}

/-- Unguarded EFX (EFX0 for positive values) for two types, written per type: for `i ≠ j` and each type
present in `j`'s bundle, removing one good of that type kills `i`'s envy. -/
def EFX2 (α β : Fin n → ℝ) (xa xb : Fin n → ℕ) : Prop :=
  ∀ i j, i ≠ j →
    (0 < xa j → α i * xa j + β i * xb j - α i ≤ α i * xa i + β i * xb i) ∧
    (0 < xb j → α i * xa j + β i * xb j - β i ≤ α i * xa i + β i * xb i)

theorem EFX2.swap {α β : Fin n → ℝ} {xa xb : Fin n → ℕ} (h : EFX2 α β xa xb) : EFX2 β α xb xa := by
  intro i j hij
  obtain ⟨h1, h2⟩ := h i j hij
  exact ⟨fun hj => by linarith [h2 hj], fun hj => by linarith [h1 hj]⟩

theorem typedEFX'_of_EFX2 (w : Fin n → Fin 2 → ℝ) (cnt : Fin n → Fin 2 → ℕ)
    (h : EFX2 (fun i => w i 0) (fun i => w i 1) (fun j => cnt j 0) (fun j => cnt j 1)) :
    TypedEFX' w cnt := by
  intro i j hij c hc
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases c
  · exact (h i j hij).1 hc
  · exact (h i j hij).2 hc

/-! ## The stage after steps 1–2 -/

section Stage

variable (α β : Fin n → ℝ) (P Na : Finset (Fin n)) (R : ℕ)

/-- Hypotheses on the stage: `P ⊆ N_a`, agents of `N_a` weakly prefer `a`, the others weakly prefer `b`,
and `P` holds the top ratios `α / β` inside `N_a`. -/
structure Setup : Prop where
  hα : ∀ i, 0 < α i
  hβ : ∀ i, 0 < β i
  hPNa : P ⊆ Na
  hNa : ∀ i ∈ Na, β i ≤ α i
  hNb : ∀ i, i ∉ Na → α i ≤ β i
  hratio : ∀ k ∈ P, ∀ l ∈ Na, l ∉ P → α l * β k ≤ α k * β l

/-- `a`-goods held after steps 1–2. -/
def xa (i : Fin n) : ℕ := if i ∈ P then R + 1 else if i ∈ Na then R else 0

/-- `b`-goods held after step 1. -/
def xb0 (i : Fin n) : ℕ := if i ∈ Na then 0 else R

/-- Some agent of `P` (holding `R+1` `a`-goods, no `b`-good) strictly prefers the bundle of an agent
outside `P` once every agent outside `P` has received `t` extra `b`-goods. -/
def Envious (t : ℕ) : Prop :=
  ∃ k ∈ P, ∃ j, j ∉ P ∧
    α k * ((R : ℝ) + 1) < α k * (xa P Na R j : ℝ) + β k * ((xb0 Na R j : ℝ) + t)

variable {α β P Na R}

/-- Real-valued facts about the roles, ready for `nlinarith`. -/
theorem xa_P {i : Fin n} (h : i ∈ P) : (xa P Na R i : ℝ) = R + 1 := by simp [xa, h]
theorem xa_Q {i : Fin n} (h : i ∉ P) (h' : i ∈ Na) : (xa P Na R i : ℝ) = R := by simp [xa, h, h']
theorem xa_B {i : Fin n} (h : i ∉ P) (h' : i ∉ Na) : (xa P Na R i : ℝ) = 0 := by simp [xa, h, h']
theorem xb0_A {i : Fin n} (h' : i ∈ Na) : (xb0 Na R i : ℝ) = 0 := by simp [xb0, h']
theorem xb0_B {i : Fin n} (h' : i ∉ Na) : (xb0 Na R i : ℝ) = R := by simp [xb0, h']

theorem not_envious_zero (hS : Setup α β P Na) : ¬ Envious α β P Na R 0 := by
  rintro ⟨k, hk, j, hj, hlt⟩
  have hkA : k ∈ Na := hS.hPNa hk
  have hαk := hS.hα k
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  by_cases hjA : j ∈ Na
  · rw [xa_Q hj hjA, xb0_A hjA] at hlt
    push_cast at hlt
    nlinarith
  · rw [xa_B hj hjA, xb0_B hjA] at hlt
    push_cast at hlt
    have := hS.hNa k hkA
    nlinarith

theorem envious_eventually (hS : Setup α β P Na) (hP : P.Nonempty) (hrest : ∃ j, j ∉ P) :
    ∃ t, Envious α β P Na R t := by
  obtain ⟨k, hk⟩ := hP
  obtain ⟨j, hj⟩ := hrest
  obtain ⟨t, ht⟩ := exists_nat_gt (α k * ((R : ℝ) + 1) / β k)
  refine ⟨t, k, hk, j, hj, ?_⟩
  have hβk := hS.hβ k
  have hαk := hS.hα k
  have h1 : α k * ((R : ℝ) + 1) < β k * t := by
    rw [div_lt_iff₀ hβk] at ht; linarith
  have h2 : (0 : ℝ) ≤ α k * (xa P Na R j : ℝ) := mul_nonneg hαk.le (Nat.cast_nonneg _)
  have h3 : β k * (t : ℝ) ≤ β k * ((xb0 Na R j : ℝ) + t) := by
    have : (0 : ℝ) ≤ xb0 Na R j := Nat.cast_nonneg _
    nlinarith
  linarith

/-- Stage `S3`: step 3 ran out of goods. `P` got no `b`-good; the others got `s` or `s + 1`, and no
agent of `P` envied anyone at level `s`. -/
theorem efx_S3 (hS : Setup α β P Na) (c : Fin n → ℕ) (s : ℕ) (hs : ¬ Envious α β P Na R s)
    (hcP : ∀ i ∈ P, c i = 0) (hcR : ∀ i, i ∉ P → c i = s ∨ c i = s + 1) :
    EFX2 α β (xa P Na R) (fun i => xb0 Na R i + c i) := by
  have hne : ∀ k ∈ P, ∀ j, j ∉ P →
      α k * (xa P Na R j : ℝ) + β k * ((xb0 Na R j : ℝ) + s) ≤ α k * ((R : ℝ) + 1) := by
    intro k hk j hj
    by_contra hlt
    exact hs ⟨k, hk, j, hj, lt_of_not_ge hlt⟩
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  intro i j hij
  have hαi := hS.hα i
  have hβi := hS.hβ i
  simp only [Nat.cast_add]
  by_cases hiP : i ∈ P
  · have hiA : i ∈ Na := hS.hPNa hiP
    have hβα := hS.hNa i hiA
    rw [xa_P hiP, xb0_A hiA, hcP i hiP]
    by_cases hjP : j ∈ P
    · have hjA : j ∈ Na := hS.hPNa hjP
      rw [xa_P hjP, xb0_A hjA, hcP j hjP]
      push_cast
      constructor <;> intro _ <;> nlinarith
    · have hcj := hcR j hjP
      have hj' := hne i hiP j hjP
      have hcj' : (c j : ℝ) ≤ s + 1 := by rcases hcj with h | h <;> rw [h] <;> push_cast <;> linarith
      by_cases hjA : j ∈ Na
      · rw [xa_Q hjP hjA, xb0_A hjA] at hj' ⊢
        push_cast
        constructor <;> intro _ <;> nlinarith
      · rw [xa_B hjP hjA, xb0_B hjA] at hj' ⊢
        push_cast
        constructor <;> intro _ <;> nlinarith
  · have hci := hcR i hiP
    have hci' : (s : ℝ) ≤ c i := by
      rcases hci with h | h
      · rw [h]
      · rw [h]; push_cast; linarith
    by_cases hjP : j ∈ P
    · have hjA : j ∈ Na := hS.hPNa hjP
      rw [xa_P hjP, xb0_A hjA, hcP j hjP]
      by_cases hiA : i ∈ Na
      · rw [xa_Q hiP hiA, xb0_A hiA]
        push_cast
        constructor
        · intro _; nlinarith [mul_nonneg hβi.le (Nat.cast_nonneg (α := ℝ) (c i))]
        · intro h; simp [xb0, hjA] at h
      · rw [xa_B hiP hiA, xb0_B hiA]
        have hαβ := hS.hNb i hiA
        push_cast
        constructor
        · intro _; nlinarith [mul_nonneg hβi.le (Nat.cast_nonneg (α := ℝ) (c i))]
        · intro h; simp [xb0, hjA] at h
    · have hcj := hcR j hjP
      have hcij : (c j : ℝ) ≤ c i + 1 := by
        rcases hci with h | h <;> rcases hcj with h' | h' <;> rw [h, h'] <;> push_cast <;> linarith
      by_cases hiA : i ∈ Na
      · have hβα := hS.hNa i hiA
        rw [xa_Q hiP hiA, xb0_A hiA]
        by_cases hjA : j ∈ Na
        · rw [xa_Q hjP hjA, xb0_A hjA]
          constructor <;> intro _ <;> nlinarith
        · rw [xa_B hjP hjA, xb0_B hjA]
          constructor
          · intro h; simp [xa, hjP, hjA] at h
          · intro _; nlinarith
      · have hαβ := hS.hNb i hiA
        rw [xa_B hiP hiA, xb0_B hiA]
        by_cases hjA : j ∈ Na
        · rw [xa_Q hjP hjA, xb0_A hjA]
          constructor
          · intro h
            have hR1 : (1 : ℝ) ≤ R := by
              have : 0 < R := by simpa [xa, hjP, hjA] using h
              exact_mod_cast this
            nlinarith
          · intro _; nlinarith
        · rw [xa_B hjP hjA, xb0_B hjA]
          constructor
          · intro h; simp [xa, hjP, hjA] at h
          · intro _; nlinarith

/-- The witness of `Envious T` gives `α k < T β k` for an agent `k ∈ P`. -/
theorem ratio_lt_of_envious (hS : Setup α β P Na) {T : ℕ} (hT1 : 1 ≤ T)
    {k : Fin n} (hk : k ∈ P) {j : Fin n} (hj : j ∉ P)
    (hlt : α k * ((R : ℝ) + 1) < α k * (xa P Na R j : ℝ) + β k * ((xb0 Na R j : ℝ) + T)) :
    α k < T * β k := by
  have hkA : k ∈ Na := hS.hPNa hk
  have hβα := hS.hNa k hkA
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hβk := hS.hβ k
  by_cases hjA : j ∈ Na
  · rw [xa_Q hj hjA, xb0_A hjA] at hlt
    nlinarith
  · rw [xa_B hj hjA, xb0_B hjA] at hlt
    by_contra hge
    push Not at hge
    -- α k ≥ T β k ⇒ α k (R+1) ≥ T β k (R+1) ≥ β k (R+T)
    have h1 : (T : ℝ) * β k * ((R : ℝ) + 1) ≤ α k * ((R : ℝ) + 1) := by nlinarith
    have h2 : β k * ((R : ℝ) + T) ≤ (T : ℝ) * β k * ((R : ℝ) + 1) := by nlinarith
    nlinarith

/-- Stage `S4`: step 3 stopped after `T ≥ 1` rounds because some agent of `P` envied someone (it did not
at level `T - 1`); step 4 handed out `d` (values `e` or `e + 1`, `P` first) to everybody. -/
theorem efx_S4 (hS : Setup α β P Na) (c d : Fin n → ℕ) (T e : ℕ) (hT1 : 1 ≤ T)
    (hT : Envious α β P Na R T) (hT' : ¬ Envious α β P Na R (T - 1))
    (hd : ∀ i, d i = e ∨ d i = e + 1) (hord : ∀ k ∈ P, ∀ j, j ∉ P → d j ≤ d k)
    (hcP : ∀ i ∈ P, c i = d i) (hcR : ∀ i, i ∉ P → c i = T + d i) :
    EFX2 α β (xa P Na R) (fun i => xb0 Na R i + c i) := by
  have hTr : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub hT1]; simp
  have hne : ∀ k ∈ P, ∀ j, j ∉ P →
      α k * (xa P Na R j : ℝ) + β k * ((xb0 Na R j : ℝ) + T - 1) ≤ α k * ((R : ℝ) + 1) := by
    intro k hk j hj
    by_contra hlt
    refine hT' ⟨k, hk, j, hj, ?_⟩
    rw [hTr]; push Not at hlt; linarith
  obtain ⟨k0, hk0, j0, hj0, hlt0⟩ := hT
  have hk0r := ratio_lt_of_envious hS hT1 hk0 hj0 hlt0
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hdd : ∀ i j, (d j : ℝ) ≤ d i + 1 := by
    intro i j
    rcases hd i with h | h <;> rcases hd j with h' | h' <;> rw [h, h'] <;> push_cast <;> linarith
  intro i j hij
  have hαi := hS.hα i
  have hβi := hS.hβ i
  have hdij := hdd i j
  simp only [Nat.cast_add]
  by_cases hiP : i ∈ P
  · have hiA : i ∈ Na := hS.hPNa hiP
    have hβα := hS.hNa i hiA
    rw [xa_P hiP, xb0_A hiA, hcP i hiP]
    by_cases hjP : j ∈ P
    · have hjA : j ∈ Na := hS.hPNa hjP
      rw [xa_P hjP, xb0_A hjA, hcP j hjP]
      constructor <;> intro _ <;> nlinarith
    · have hj' := hne i hiP j hjP
      have hord' : (d j : ℝ) ≤ d i := by exact_mod_cast hord i hiP j hjP
      rw [hcR j hjP]
      by_cases hjA : j ∈ Na
      · rw [xa_Q hjP hjA, xb0_A hjA] at hj' ⊢
        push_cast
        constructor <;> intro _ <;> nlinarith
      · rw [xa_B hjP hjA, xb0_B hjA] at hj' ⊢
        push_cast
        constructor <;> intro _ <;> nlinarith
  · rw [hcR i hiP]
    by_cases hjP : j ∈ P
    · have hjA : j ∈ Na := hS.hPNa hjP
      rw [xa_P hjP, xb0_A hjA, hcP j hjP]
      by_cases hiA : i ∈ Na
      · rw [xa_Q hiP hiA, xb0_A hiA]
        have hβα := hS.hNa i hiA
        -- ratio: α i β k0 ≤ α k0 β i and α k0 < T β k0 give α i < T β i
        have hrat := hS.hratio k0 hk0 i hiA hiP
        have hβk0 := hS.hβ k0
        have hiT : α i < T * β i := by
          by_contra hge
          push Not at hge
          have : (T : ℝ) * β i * β k0 ≤ α k0 * β i := by nlinarith
          nlinarith
        push_cast
        constructor
        · intro _; nlinarith
        · intro _; nlinarith
      · rw [xa_B hiP hiA, xb0_B hiA]
        have hαβ := hS.hNb i hiA
        push_cast
        constructor <;> intro _ <;> nlinarith
    · rw [hcR j hjP]
      by_cases hiA : i ∈ Na
      · have hβα := hS.hNa i hiA
        rw [xa_Q hiP hiA, xb0_A hiA]
        by_cases hjA : j ∈ Na
        · rw [xa_Q hjP hjA, xb0_A hjA]
          push_cast
          constructor <;> intro _ <;> nlinarith
        · rw [xa_B hjP hjA, xb0_B hjA]
          push_cast
          constructor
          · intro h; simp [xa, hjP, hjA] at h
          · intro _; nlinarith
      · have hαβ := hS.hNb i hiA
        rw [xa_B hiP hiA, xb0_B hiA]
        by_cases hjA : j ∈ Na
        · rw [xa_Q hjP hjA, xb0_A hjA]
          push_cast
          constructor
          · intro h
            have hR1 : (1 : ℝ) ≤ R := by
              have : 0 < R := by simpa [xa, hjP, hjA] using h
              exact_mod_cast this
            nlinarith
          · intro _; nlinarith
        · rw [xa_B hjP hjA, xb0_B hjA]
          push_cast
          constructor
          · intro h; simp [xa, hjP, hjA] at h
          · intro _; nlinarith

end Stage

/-! ## Counting helpers -/

section Counting

theorem sum_ite_mem_const (S : Finset (Fin n)) (a : ℕ) :
    ∑ i, (if i ∈ S then a else 0) = S.card * a := by
  rw [← Finset.sum_filter]
  simp

theorem sum_rr (S T : Finset (Fin n)) (hT : T ⊆ S) (q : ℕ) :
    ∑ i, (if i ∈ S then q + (if i ∈ T then 1 else 0) else 0) = S.card * q + T.card := by
  have h : ∀ i, (if i ∈ S then q + (if i ∈ T then 1 else 0) else 0) =
      (if i ∈ S then q else 0) + (if i ∈ T then 1 else 0) := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · have : i ∉ T := fun h => hi (hT h)
      simp [hi, this]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, sum_ite_mem_const,
    sum_ite_mem_const, mul_one]

theorem sum_dist (T : Finset (Fin n)) (e : ℕ) :
    ∑ i, (e + (if i ∈ T then 1 else 0)) = n * e + T.card := by
  rw [Finset.sum_add_distrib, sum_ite_mem_const, mul_one]
  simp

/-- A set of `r ≤ n` agents that either contains `P` or is contained in it (`P` picks first). -/
theorem exists_pfirst (P : Finset (Fin n)) (r : ℕ) (hr : r ≤ n) :
    ∃ T : Finset (Fin n), T.card = r ∧ (P ⊆ T ∨ T ⊆ P) := by
  classical
  by_cases h : r ≤ P.card
  · obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨T, hc, Or.inr hT⟩
  · push Not at h
    have hle : r - P.card ≤ Pᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨T', hT', hc'⟩ := Finset.exists_subset_card_eq hle
    refine ⟨P ∪ T', ?_, Or.inl Finset.subset_union_left⟩
    have hdis : Disjoint P T' := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact (Finset.mem_compl.mp (hT' ha')) ha
    rw [Finset.card_union_of_disjoint hdis]; omega

/-- The top `u` elements of `S` for a score `f`. -/
theorem exists_top (S : Finset (Fin n)) (f : Fin n → ℝ) (u : ℕ) (hu : u ≤ S.card) :
    ∃ P ⊆ S, P.card = u ∧ ∀ k ∈ P, ∀ l ∈ S, l ∉ P → f l ≤ f k := by
  classical
  induction u with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ u ih =>
    obtain ⟨P, hPS, hPc, hP⟩ := ih (by omega)
    have hne : (S \ P).Nonempty := by
      have := Finset.card_sdiff_add_card_eq_card hPS
      rw [← Finset.card_pos]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (S \ P) f hne
    rw [Finset.mem_sdiff] at hm
    refine ⟨insert m P, Finset.insert_subset hm.1 hPS, by rw [Finset.card_insert_of_notMem hm.2, hPc], ?_⟩
    intro k hk l hl hlP
    rw [Finset.mem_insert] at hk hlP
    push Not at hlP
    rcases hk with rfl | hk
    · exact hmax l (Finset.mem_sdiff.mpr ⟨hl, hlP.2⟩)
    · exact hP k hk l hl hlP.2

end Counting

/-! ## Steps 3–4 always reach `S3` or `S4` -/

theorem stage_exists {α β : Fin n → ℝ} {P Na : Finset (Fin n)} (R : ℕ) (hS : Setup α β P Na)
    (hrest : ∃ j, j ∉ P) (u : ℕ) :
    ∃ c : Fin n → ℕ, ∑ i, c i = u ∧ EFX2 α β (xa P Na R) (fun i => xb0 Na R i + c i) := by
  classical
  have hSne : Pᶜ.Nonempty := by
    obtain ⟨j, hj⟩ := hrest; exact ⟨j, Finset.mem_compl.mpr hj⟩
  set L := Pᶜ.card with hLdef
  have hL : 0 < L := Finset.card_pos.mpr hSne
  -- stage S3 candidate: round robin over the agents outside `P`
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (Nat.mod_lt u hL).le
  set q := u / L with hq
  let c3 : Fin n → ℕ := fun i => if i ∈ Pᶜ then q + (if i ∈ T then 1 else 0) else 0
  have hc3sum : ∑ i, c3 i = u := by
    simp only [c3]; rw [sum_rr Pᶜ T hTS q, hTc, hq]; exact Nat.div_add_mod u L
  have hc3P : ∀ i ∈ P, c3 i = 0 := by
    intro i hi; simp [c3, hi]
  have hc3R : ∀ i, i ∉ P → c3 i = q ∨ c3 i = q + 1 := by
    intro i hi; by_cases h : i ∈ T <;> simp [c3, hi, h]
  have hc3R' : u % L = 0 → ∀ i, i ∉ P → c3 i = q := by
    intro h0 i hi
    have : T = ∅ := Finset.card_eq_zero.mp (by rw [hTc, h0])
    simp [c3, hi, this]
  by_cases hfin : ∃ t, Envious α β P Na R t
  · set Ts := Nat.find hfin with hTs
    have hT0 : 1 ≤ Ts := by
      rcases Nat.eq_zero_or_pos Ts with h | h
      · have hs0 := Nat.find_spec hfin
        rw [← hTs, h] at hs0
        exact absurd hs0 (not_envious_zero hS)
      · exact h
    by_cases hu : u ≤ L * Ts
    · -- step 3 runs out of goods
      by_cases hr : u % L = 0
      · have hLq : L * q = u := by
          have := Nat.div_add_mod u L; rw [hr, ← hq] at this; simpa using this
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · refine ⟨c3, hc3sum, efx_S3 hS c3 0 (not_envious_zero hS) hc3P ?_⟩
          intro i hi; left; rw [hc3R' hr i hi, hq0]
        · have hqT : q ≤ Ts := Nat.le_of_mul_le_mul_left (by omega) hL
          refine ⟨c3, hc3sum, efx_S3 hS c3 (q - 1)
            (Nat.find_min hfin (show q - 1 < Nat.find hfin by rw [← hTs]; omega)) hc3P ?_⟩
          intro i hi; right; rw [hc3R' hr i hi]; omega
      · have hqT : q < Ts := by
          have h1 := Nat.div_add_mod u L
          rw [← hq] at h1
          by_contra hge
          push Not at hge
          have : L * Ts ≤ L * q := Nat.mul_le_mul_left L hge
          omega
        exact ⟨c3, hc3sum, efx_S3 hS c3 q (Nat.find_min hfin hqT) hc3P hc3R⟩
    · -- step 4
      push Not at hu
      set u' := u - L * Ts with hu'
      obtain ⟨j0, _⟩ := hrest
      have hn : 0 < n := j0.pos
      obtain ⟨T', hT'c, hT'P⟩ := exists_pfirst P (u' % n) (Nat.mod_lt u' hn).le
      set e := u' / n with he
      let d : Fin n → ℕ := fun i => e + (if i ∈ T' then 1 else 0)
      let c4 : Fin n → ℕ := fun i => if i ∈ P then d i else Ts + d i
      have hsd : ∑ i, d i = u' := by
        simp only [d]; rw [sum_dist T' e, hT'c, he]; exact Nat.div_add_mod u' n
      refine ⟨c4, ?_, efx_S4 hS c4 d Ts e hT0 (Nat.find_spec hfin)
        (Nat.find_min hfin (show Ts - 1 < Nat.find hfin by rw [← hTs]; omega)) ?_ ?_ ?_ ?_⟩
      · have h4 : ∀ i, c4 i = d i + (if i ∈ Pᶜ then Ts else 0) := by
          intro i; by_cases h : i ∈ P <;> simp [c4, h, Nat.add_comm]
        rw [Finset.sum_congr rfl (fun i _ => h4 i), Finset.sum_add_distrib, hsd, sum_ite_mem_const]
        have hLT : Pᶜ.card * Ts = L * Ts := rfl
        omega
      · intro i; by_cases h : i ∈ T' <;> simp [d, h]
      · intro k hk j hj
        by_cases hjT : j ∈ T'
        · have hkT : k ∈ T' := by
            rcases hT'P with h | h
            · exact h hk
            · exact absurd (h hjT) hj
          simp [d, hjT, hkT]
        · simp [d, hjT]
      · intro i hi; simp [c4, hi]
      · intro i hi; simp [c4, hi]
  · push Not at hfin
    exact ⟨c3, hc3sum, efx_S3 hS c3 q (hfin q) hc3P hc3R⟩

/-! ## Assembly -/

theorem sum_xa {P Na : Finset (Fin n)} (R : ℕ) (hPNa : P ⊆ Na) :
    ∑ j, xa P Na R j = Na.card * R + P.card := by
  have h : ∀ j, xa P Na R j = (if j ∈ Na then R else 0) + (if j ∈ P then 1 else 0) := by
    intro j
    by_cases hP : j ∈ P
    · simp [xa, hP, hPNa hP]
    · by_cases hA : j ∈ Na <;> simp [xa, hP, hA]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, sum_ite_mem_const,
    sum_ite_mem_const, mul_one]

theorem sum_xb0 (Na : Finset (Fin n)) (R : ℕ) : ∑ j, xb0 Na R j = Naᶜ.card * R := by
  have h : ∀ j, xb0 Na R j = if j ∈ Naᶜ then R else 0 := by
    intro j; by_cases hA : j ∈ Na <;> simp [xb0, hA]
  rw [Finset.sum_congr rfl (fun j _ => h j), sum_ite_mem_const]

/-- **Two types, positive values.** Some count matrix with the right column sums is EFX0. -/
theorem good_two (hn : 0 < n) (sizes : Fin 2 → ℕ) (w : Fin n → Fin 2 → ℝ)
    (hw : ∀ i c, 0 < w i c) : Good sizes w := by
  classical
  set A := sizes 0 with hA
  set B := sizes 1 with hB
  set N1 : Finset (Fin n) := Finset.univ.filter (fun i => w i 1 < w i 0) with hN1
  set n1 := N1.card with hn1
  set n2 := N1ᶜ.card with hn2
  have hn12 : n1 + n2 = n := by
    rw [hn1, hn2, Finset.card_add_card_compl, Fintype.card_fin]
  have hex : ∃ r, ¬ ((r + 1) * n1 ≤ A ∧ (r + 1) * n2 ≤ B) := by
    refine ⟨A + B, fun ⟨h1, h2⟩ => ?_⟩
    rcases Nat.eq_zero_or_pos n1 with h | h
    · have : 1 ≤ n2 := by omega
      nlinarith
    · nlinarith
  set R := Nat.find hex with hRdef
  have hR1 : R * n1 ≤ A ∧ R * n2 ≤ B := by
    rcases Nat.eq_zero_or_pos R with h0 | hpos
    · rw [h0]; simp
    · have := Nat.find_min hex (show R - 1 < R by omega)
      push Not at this
      have e : R - 1 + 1 = R := by omega
      rw [e] at this
      exact this
  have hR2 := Nat.find_spec hex
  rw [← hRdef] at hR2
  have hmem1 : ∀ i, i ∈ N1 ↔ w i 1 < w i 0 := by intro i; simp [hN1]
  by_cases hcase : A - R * n1 < n1
  · -- Case I: type 0 ran short; `a = 0`, `N_a = N1`
    obtain ⟨P, hPN, hPc, hPtop⟩ :=
      exists_top N1 (fun i => w i 0 / w i 1) (A - R * n1) hcase.le
    have hS : Setup (fun i => w i 0) (fun i => w i 1) P N1 :=
      { hα := fun i => hw i 0
        hβ := fun i => hw i 1
        hPNa := hPN
        hNa := fun i hi => ((hmem1 i).mp hi).le
        hNb := fun i hi => not_lt.mp (fun h => hi ((hmem1 i).mpr h))
        hratio := fun k hk l hl hlP => by
          have := hPtop k hk l hl hlP
          rwa [div_le_div_iff₀ (hw l 1) (hw k 1)] at this }
    have hrest : ∃ j, j ∉ P := by
      by_contra h
      push Not at h
      have : N1.card ≤ P.card := Finset.card_le_card (fun j _ => h j)
      omega
    obtain ⟨c, hcsum, hE⟩ := stage_exists R hS hrest (B - R * n2)
    refine ⟨fun j t => if t = 0 then xa P N1 R j else xb0 N1 R j + c j, ?_, ?_⟩
    · intro t
      fin_cases t
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        rw [sum_xa R hPN, hPc]
        have : N1.card * R = R * n1 := by rw [hn1, mul_comm]
        omega
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [Finset.sum_add_distrib, sum_xb0, hcsum]
        have : N1ᶜ.card * R = R * n2 := by rw [hn2, mul_comm]
        omega
    · apply typedEFX'_of_EFX2
      simpa using hE
  · -- Case II: type 1 ran short; `a = 1`, `N_a = N1ᶜ`
    have hcase2 : B - R * n2 < n2 := by
      have e1 : (R + 1) * n1 = R * n1 + n1 := by ring
      have e2 : (R + 1) * n2 = R * n2 + n2 := by ring
      rw [e1, e2] at hR2
      omega
    obtain ⟨P, hPN, hPc, hPtop⟩ :=
      exists_top N1ᶜ (fun i => w i 1 / w i 0) (B - R * n2) hcase2.le
    have hS : Setup (fun i => w i 1) (fun i => w i 0) P N1ᶜ :=
      { hα := fun i => hw i 1
        hβ := fun i => hw i 0
        hPNa := hPN
        hNa := fun i hi => not_lt.mp (fun h => (Finset.mem_compl.mp hi) ((hmem1 i).mpr h))
        hNb := fun i hi => by
          have : i ∈ N1 := by simpa using hi
          exact ((hmem1 i).mp this).le
        hratio := fun k hk l hl hlP => by
          have := hPtop k hk l hl hlP
          rwa [div_le_div_iff₀ (hw l 0) (hw k 0)] at this }
    have hrest : ∃ j, j ∉ P := by
      by_contra h
      push Not at h
      have : N1ᶜ.card ≤ P.card := Finset.card_le_card (fun j _ => h j)
      omega
    obtain ⟨c, hcsum, hE⟩ := stage_exists R hS hrest (A - R * n1)
    refine ⟨fun j t => if t = 0 then xb0 N1ᶜ R j + c j else xa P N1ᶜ R j, ?_, ?_⟩
    · intro t
      fin_cases t
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        rw [Finset.sum_add_distrib, sum_xb0, hcsum, compl_compl]
        have : N1.card * R = R * n1 := by rw [hn1, mul_comm]
        omega
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [sum_xa R hPN, hPc]
        have : N1ᶜ.card * R = R * n2 := by rw [hn2, mul_comm]
        omega
    · apply typedEFX'_of_EFX2
      simpa using hE.swap

/-- **Theorem (two types).** For any number `n ≥ 1` of agents, any type sizes and any nonnegative
values of the two types, a complete EFX0 allocation (hence a complete EFX allocation) exists. -/
theorem two_types_efx0 (hn : 0 < n) (sizes : Fin 2 → ℕ) (w : Fin n → Fin 2 → ℝ)
    (hw : ∀ i c, 0 ≤ w i c) :
    ∃ owner : Goods sizes → Fin n, IsEFX0 (fun i g => w i g.1) owner := by
  refine efx0_of_efx_pos_typed Sigma.fst (fun w' hw' => ?_) w hw
  obtain ⟨cnt, hcol, hT⟩ := good_two hn sizes w' hw'
  obtain ⟨owner, hown⟩ := realizable sizes cnt hcol
  refine ⟨owner, (typed_efx_iff w' Sigma.fst owner).mpr ?_⟩
  rw [hown, typedEFX_iff_unguarded w' hw']
  exact hT

end EFX.TwoTypes
