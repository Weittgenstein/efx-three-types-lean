import Formal.Clock

/-!
# Critical events of a single agent (paper: Section "One agent changes her type")

`single_event`: prices `D ≥ E ≥ 1`; two worlds that differ only in the side of one agent `j` (who buys c in the
first and b in the second one, so `ρ j = E`); P holds in the first world and Q in the second one. Then an EFX0
count matrix with the totals `T, N_b, N_c` exists.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E : ℝ} {lam u : Fin n → ℝ}

/-- Totals of a base in which agent `j` has the content `x` and the others follow the state `k`. -/
theorem sum_base (S : World n) (j : Fin n) (x : Fin 3 → ℕ) (k : Fin n → ℕ) :
    (∑ l, (if l = j then x else cont S l (k l)) 0 =
        x 0 + ((univ.erase j).filter fun l => S.hold l = true).card) ∧
      (∑ l, (if l = j then x else cont S l (k l)) 1 = x 1 + cnt (univ.erase j) S.side false k) ∧
      (∑ l, (if l = j then x else cont S l (k l)) 2 = x 2 + cnt (univ.erase j) S.side true k) := by
  have h : ∀ t : Fin 3, ∑ l, (if l = j then x else cont S l (k l)) t =
      x t + ∑ l ∈ univ.erase j, cont S l (k l) t := by
    intro t
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  obtain ⟨h0, h1, h2⟩ := sum_cont S (univ.erase j) k
  exact ⟨by rw [h 0, h0], by rw [h 1, h1], by rw [h 2, h2]⟩

theorem card_hold (S : World n) (j : Fin n) :
    (univ.filter fun l => S.hold l = true).card =
      (if S.hold j then 1 else 0) + ((univ.erase j).filter fun l => S.hold l = true).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase univ _ (Finset.mem_univ j)]

/-- **A single agent changes sides.** -/
theorem single_event (hn : 2 ≤ n) (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) (hE : 1 ≤ E) (hD : E ≤ D) {S₁ S₂ : World n} (h₁ : Valid α ρ D E S₁)
    (h₂ : Valid α ρ D E S₂) (j : Fin n) (hhold : S₂.hold = S₁.hold) (hside : ∀ l, l ≠ j → S₂.side l = S₁.side l)
    (hj1 : S₁.side j = true) (hj2 : S₂.side j = false) (N : Bool → ℕ)
    (hP : ∀ t k, Lev univ (sta D S₁) S₁.side E t k → N false ≤ cnt univ S₁.side false k →
      N true + 1 ≤ cnt univ S₁.side true k)
    (hQ : ∀ t k, Lev univ (sta D S₂) S₂.side E t k → N true ≤ cnt univ S₂.side true k →
      N false + 1 ≤ cnt univ S₂.side false k) :
    GoodAt (W α ρ) ![(univ.filter fun l => S₁.hold l = true).card, N false, N true] := by
  classical
  have hE0 : 0 < E := by linarith
  have hD0 : 0 < D := by linarith
  have P := pos_std α ρ D hE0
  set lam := lamb E ρ with hlam
  set u := surp D E α ρ with hu
  let s : Finset (Fin n) := univ.erase j
  have hs : s.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hst : ∀ S : World n, ∀ l, 0 ≤ sta D S l := fun S l => by unfold sta; split_ifs <;> linarith
  -- the state of all agents, `j` having received `x` goods
  have hext : ∀ (S : World n) t k (x : ℕ), (∀ l ∈ s, S.side l = S₁.side l) → S.hold = S₁.hold →
      Lev s (sta D S₁) S₁.side E t k → (0 < x → sta D S j + pr E (S.side j) * ((x : ℝ) - 1) ≤ t) →
      t ≤ sta D S j + pr E (S.side j) * x → Lev univ (sta D S) S.side E t (Function.update k j x) := by
    intro S t k x hS hh hk h1 h2 l _
    by_cases hl : l = j
    · subst hl; simp only [Function.update_self]; exact ⟨h1, h2⟩
    · have hls : l ∈ s := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      rw [Function.update_of_ne hl, hS l hls]
      have : sta D S l = sta D S₁ l := by unfold sta; rw [hh]
      rw [this]; exact hk l hls
  have hcnt : ∀ (S : World n) β k (x : ℕ), (∀ l ∈ s, S.side l = S₁.side l) →
      cnt univ S.side β (Function.update k j x) = cnt s S₁.side β k + if S.side j = β then x else 0 := by
    intro S β k x hS
    rw [cnt_univ_erase _ _ _ j, Function.update_self]
    congr 1
    unfold cnt
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hS l hl, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hs1 : ∀ l ∈ s, S₁.side l = S₁.side l := fun _ _ => rfl
  have hs2 : ∀ l ∈ s, S₂.side l = S₁.side l := fun l hl => hside l (Finset.ne_of_mem_erase hl)
  have hsta2 : sta D S₂ j = sta D S₁ j := by unfold sta; rw [hhold]
  obtain ⟨t, k, f, w, ht, hk, hf, hw, hC, hout⟩ := single_loop (st := sta D S₁) (fl := S₁.side) hs hE0
    (fun l _ => hst S₁ l) (hst S₁ j) N
    (fun t k x hk h1 h2 h3 => by
      have h4 := hP t _ (hext S₁ t k x hs1 rfl hk (by simpa [hj1] using h1) (by simpa [hj1] using h2))
        (by rw [hcnt S₁ false k x hs1]; omega)
      rw [hcnt S₁ true k x hs1, hj1] at h4
      simpa using h4)
    (fun t k y hk h1 h2 h3 => by
      have h4 := hQ t _ (hext S₂ t k y hs2 hhold hk (by rw [hsta2]; simpa [hj2] using h1)
        (by rw [hsta2]; simpa [hj2] using h2)) (by rw [hcnt S₂ true k y hs2]; omega)
      rw [hcnt S₂ false k y hs2, hj2] at h4
      simpa using h4)
  -- the agent `j` : `lam j = 1`, `ρ j = E`
  have hlj : lam j = 1 := lamb_b hE0 h₂ hj2
  have hrj : ρ j = E := by have := lamb_c hE0 h₁ hj1; rw [← hlam, hlj] at this; linarith
  let aj : ℕ := if S₁.hold j then 1 else 0
  have haj : aj ≤ 1 := by simp only [aj]; split_ifs <;> simp
  have hsj : sta D S₁ j = D * aj := by simp only [sta, aj]; split_ifs <;> simp
  have hVj : ∀ q x : ℕ, V (W α ρ) j ![aj, q, x] = lam j * cost D E ![aj, q, x] + u j := by
    intro q x
    rw [V_W, hlj, hrj]
    unfold cost
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases hh : S₁.hold j
    · have h3 : u j = 0 := surp_other h₁ hh
      rw [h3]; simp [aj, hh]
    · have h3 : u j = α j - lam j * D := surp_holder h₁ hh
      rw [h3, hlj]; simp [aj, hh]; ring
  have hcj : ∀ q x : ℕ, cost D E ![aj, q, x] = sta D S₁ j + q + E * x := by
    intro q x; rw [hsj]; unfold cost; simp
  -- a base in which `j` has the content `x`
  let B : (Fin 3 → ℕ) → Fin n → Fin 3 → ℕ := fun x l => if l = j then x else cont S₁ l (k l)
  have hB0 : ∀ x : Fin 3 → ℕ, x 0 ≤ 1 → ∀ l, B x l 0 ≤ 1 := by
    intro x hx l
    by_cases hl : l = j
    · simp only [B, hl, ite_true]; exact hx
    · simp only [B, hl, ite_false]; exact cont_0_le _ _ _
  have hcost : ∀ l, l ≠ j → t ≤ cost D E (cont S₁ l (k l)) := by
    intro l hl
    rw [cost_cont]
    exact (hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)).2
  have hown : ∀ q x : ℕ, ∀ l, V (W α ρ) l (B ![aj, q, x] l) = lam l * cost D E (B ![aj, q, x] l) + u l := by
    intro q x l
    by_cases hl : l = j
    · subst hl; simp only [B, ite_true]; exact hVj q x
    · simp only [B, hl, ite_false]; exact own_value hE0 h₁ l (k l)
  have hge : ∀ q x : ℕ, t ≤ sta D S₁ j + q + E * x → ∀ l, t ≤ cost D E (B ![aj, q, x] l) := by
    intro q x h l
    by_cases hl : l = j
    · subst hl; simp only [B, ite_true]; rw [hcj]; exact h
    · simp only [B, hl, ite_false]; exact hcost l hl
  have hU : ∀ q x : ℕ, t ≤ sta D S₁ j + q + E * x → ∀ l,
      lam l * t + u l ≤ V (W α ρ) l (B ![aj, q, x] l) := by
    intro q x h l
    rw [hown]
    have := mul_le_mul_of_nonneg_left (hge q x h l) (zero_le_one.trans (P.one l))
    linarith
  have hacc : ∀ x : Fin 3 → ℕ, x 0 ≤ 1 → (∀ g, 0 < x g → cost D E x - price D E g ≤ t) →
      ∀ i l, Acc (W α ρ) i (B x l) (lam i * t + u i) := by
    intro x hx h i l
    by_cases hl : l = j
    · simp only [B, hl, ite_true]; exact acc_price P i x hx t h
    · simp only [B, hl, ite_false]
      exact acc_level P hE hD ht (hk l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)).1 i
  have hsum : ∀ q x : ℕ, ∀ r : ℕ, q + r = f → x = w → ∀ g : Fin 3,
      ∑ l, B ![aj, q, x] l g + (if g = 1 then r else 0) =
        ![(univ.filter fun l => S₁.hold l = true).card, N false, N true] g := by
    intro q x r hq hx g
    obtain ⟨h0, h1, h2⟩ := sum_base S₁ j ![aj, q, x] k
    fin_cases g
    · show ∑ l, B ![aj, q, x] l 0 + 0 = _
      rw [show ∑ l, B ![aj, q, x] l 0 = _ from h0]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [card_hold S₁ j]; simp [aj]
    · show ∑ l, B ![aj, q, x] l 1 + r = _
      rw [show ∑ l, B ![aj, q, x] l 1 = _ from h1]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      change q + cnt s S₁.side false k + r = N false
      omega
    · show ∑ l, B ![aj, q, x] l 2 + 0 = _
      rw [show ∑ l, B ![aj, q, x] l 2 = _ from h2]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      change x + cnt s S₁.side true k + 0 = N true
      omega
  -- if `j` can take everything
  have hall : (∀ g, 0 < (![aj, f, w] : Fin 3 → ℕ) g → cost D E ![aj, f, w] - price D E g ≤ t) →
      GoodAt (W α ρ) ![(univ.filter fun l => S₁.hold l = true).card, N false, N true] := by
    intro h
    refine goodAt_of_contents (B ![aj, f, w]) (fun g => by simpa using hsum f w 0 rfl rfl g) _
      (hU f w hC) (fun i l _ => hacc _ (by simpa using haj) h i l)
  have hprice : ∀ g, 1 ≤ price D E g := by
    intro g; fin_cases g
    · show 1 ≤ D; linarith
    · exact le_rfl
    · exact hE
  rcases hout with h | ⟨_, h⟩ | ⟨hw1, h, p, hp, hpfl, hpt⟩
  · exact hall fun g _ => by rw [hcj, h]; linarith [hprice g]
  · exact hall fun g _ => by rw [hcj]; linarith [hprice g]
  -- a good of type c is due for `p`, and `j` would not be satisfied afterwards
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_count one_pos (t - sta D S₁ j - E * w)
  have hqf : q ≤ f := hq3 f (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, q + Λ = f := ⟨f - q, by omega⟩
  have hΛ' : (Λ : ℝ) < E := by
    have h1 : (q : ℝ) + Λ = f := by exact_mod_cast hΛ
    linarith
  have hCq : t ≤ sta D S₁ j + q + E * w := by linarith
  have hw1' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hbase : TypedEFX' (W α ρ) (B ![aj, q, w]) := by
    refine typed_of_contents _ _ (hU q w hCq) (fun i l _ => hacc _ (by simpa using haj) ?_ i l)
    intro g hg
    rw [hcj]
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
      fin_cases g
      · have ha : aj = 1 := by simp at hg; omega
        have h1 : sta D S₁ j = D := by rw [hsj, ha]; simp
        simp only [Fin.zero_eta, price_0]; push_cast; rw [h1] at h ⊢; linarith
      · simp at hg
      · simp only [Fin.reduceFinMk, price_2]; push_cast; linarith
    · have := hq1 hq0
      linarith [hprice g]
  have hw : ∀ i t, 0 ≤ W α ρ i t := fun i t => by
    fin_cases t
    · exact hα i
    · exact zero_le_one
    · exact hρ i
  obtain ⟨σ, r, hst', hr | ⟨hr, hstuck⟩⟩ := insertion hw hbase 1 Λ
  · exact goodAt_of_st hst' _ (fun g => by rw [hr]; exact hsum q w Λ hΛ rfl g)
  · exfalso
    let e : Fin n → ℝ := fun X => cost D E (B ![aj, q, w] X) - t
    have hB0' := hB0 ![aj, q, w] (by simpa using haj)
    have hcov : ∀ i X, Uses (W α ρ) (B ![aj, q, w]) 1 σ r i X → e X < e i →
        V (W α ρ) i (B ![aj, q, w] X) ≤ V (W α ρ) i (B ![aj, q, w] i) - (e i - e X) := by
      intro i X _ hlt
      have h1 := val_price P i (B ![aj, q, w] X) (hB0' X)
      rw [hown]
      have h2 : e i - e X ≤ lam i * (e i - e X) := le_mul_of_one_le_left (by linarith) (P.one i)
      have h3 : lam i * (e i - e X) = lam i * cost D E (B ![aj, q, w] i) - lam i * cost D E (B ![aj, q, w] X) := by
        simp only [e]; ring
      linarith
    obtain ⟨Y, hY, hYmin⟩ := exists_min_source (by omega) hstuck e
    obtain ⟨l, t0, _, ht0, hlt, _, hbl⟩ := hstuck.block Y hY
    have h1 := blocked_cost P hD ((hU q w hCq l).trans (hst'.ge hw l)) (hB0' Y) ht0 hlt hbl
    have h2 := cover_sum hw hst' hstuck (fun _ => rfl) e p (fun i X _ => hcov i X) Y hYmin
    have hep : e p = 0 := by
      have hpj : p ≠ j := Finset.ne_of_mem_erase hp
      simp only [e, B, hpj, ite_false]
      rw [cost_cont, hpfl, hpt]; simp
    have h3 : (∑ X, (r X : ℝ)) = r Y + ∑ X ∈ univ.erase Y, (r X : ℝ) :=
      (Finset.add_sum_erase univ _ (Finset.mem_univ Y)).symm
    have h4 : (∑ X, (r X : ℝ)) + 1 ≤ Λ := by
      have : ∑ X, r X + 1 ≤ Λ := hr
      exact_mod_cast this
    have h5 : e Y = cost D E (B ![aj, q, w] Y) - t := rfl
    linarith

end EFX.Clock
