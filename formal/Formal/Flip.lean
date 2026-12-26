import Formal.Rworld
import Formal.Single

/-!
# Flexible agents change from b to c (paper: Section "The last case", flip)

`r_event` : at the price `r = ρ j` of c, the holder `j` can buy b or c. If P holds when `j` buys c and Q holds when
`j` buys b, there is a solution.
`flip` : if at some price `r₁ ≤ E` some state at a level `t ≥ D` has at least `N_c` goods c and at most `N_b` goods b,
and Q holds at the price `E`, there is a solution.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EFX.Clock

open EFX.Cheapest EFX.Insert EFX.Sched EFX.Reduce

variable {n : ℕ} {α ρ : Fin n → ℝ} {D E r t : ℝ} {S : World n}

/-- **A flexible agent changes sides.** -/
theorem r_event (hn : 2 ≤ n) (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) (P : RP D E r) {S₁ S : World n}
    (h₁ : RV α ρ D E r S₁) (h₂ : RV α ρ D E r S) (j : Fin n) (hhold : S₁.hold = S.hold)
    (hside : ∀ l, l ≠ j → S₁.side l = S.side l) (hj : S.hold j = true) (hj1 : S₁.side j = true)
    (hj2 : S.side j = false) (N : Bool → ℕ)
    (hP : ∀ t k, Lev univ (rst D E r S₁) S₁.side r t k → N false ≤ cnt univ S₁.side false k →
      N true + 1 ≤ cnt univ S₁.side true k)
    (hQ : ∀ t k, Lev univ (rst D E r S) S.side r t k → N true ≤ cnt univ S.side true k →
      N false + 1 ≤ cnt univ S.side false k) :
    GoodAt (W α ρ) ![(univ.filter fun l => S.hold l = true).card, N false, N true] := by
  classical
  have hr0 := P.r0
  have hD0 := P.D0
  have hr1 := P.r1
  let s : Finset (Fin n) := univ.erase j
  have hs : s.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hstj : ∀ S' : World n, S'.hold = S.hold → rst D E r S' j = D := fun S' h => by
    unfold rst; rw [h, hj]; simp
  -- the state of all agents, `j` having received `x` goods
  have hext : ∀ (S' : World n) t k (x : ℕ), (∀ l ∈ s, S'.side l = S.side l) → S'.hold = S.hold →
      Lev s (rst D E r S) S.side r t k → (0 < x → D + pr r (S'.side j) * ((x : ℝ) - 1) ≤ t) →
      t ≤ D + pr r (S'.side j) * x → Lev univ (rst D E r S') S'.side r t (Function.update k j x) := by
    intro S' t k x hS hh hk h1 h2 l _
    by_cases hl : l = j
    · subst hl; simp only [Function.update_self]; rw [hstj S' hh]; exact ⟨h1, h2⟩
    · have hls : l ∈ s := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      rw [Function.update_of_ne hl, hS l hls]
      have : rst D E r S' l = rst D E r S l := by unfold rst; rw [hh, hS l hls]
      rw [this]; exact hk l hls
  have hcnt : ∀ (S' : World n) β k (x : ℕ), (∀ l ∈ s, S'.side l = S.side l) →
      cnt univ S'.side β (Function.update k j x) = cnt s S.side β k + if S'.side j = β then x else 0 := by
    intro S' β k x hS
    rw [cnt_univ_erase _ _ _ j, Function.update_self]
    congr 1
    unfold cnt
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hS l hl, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hs1 : ∀ l ∈ s, S₁.side l = S.side l := fun l hl => hside l (Finset.ne_of_mem_erase hl)
  have hs2 : ∀ l ∈ s, S.side l = S.side l := fun _ _ => rfl
  obtain ⟨t, k, f, w, ht, hk, hf, hw, hC, hout⟩ := single_loop (st := rst D E r S) (fl := S.side) hs hr0
    (fun l _ => rst_nonneg P S l) hD0.le N
    (fun t k x hk h1 h2 h3 => by
      have h4 := hP t _ (hext S₁ t k x hs1 hhold hk (by simpa [hj1] using h1) (by simpa [hj1] using h2))
        (by rw [hcnt S₁ false k x hs1]; omega)
      rw [hcnt S₁ true k x hs1, hj1] at h4
      simpa using h4)
    (fun t k y hk h1 h2 h3 => by
      have h4 := hQ t _ (hext S t k y hs2 rfl hk (by simpa [hj2] using h1) (by simpa [hj2] using h2))
        (by rw [hcnt S true k y hs2]; omega)
      rw [hcnt S false k y hs2, hj2] at h4
      simpa using h4)
  have hrj : ρ j = r := le_antisymm (h₂.b j hj2) (h₁.c j hj1)
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ r * w := mul_nonneg hr0.le (Nat.cast_nonneg _)
  -- the level is at least `D`
  have htD : D ≤ t := by
    rcases hout with h | ⟨h1, h⟩ | ⟨h1, h, _⟩
    · linarith
    · have : (1 : ℝ) ≤ f := by exact_mod_cast h1
      linarith
    · have : (1 : ℝ) ≤ w := by exact_mod_cast h1
      have := mul_nonneg hr0.le (sub_nonneg.mpr this)
      linarith
  have hks : ∀ l, l ≠ j → l ∈ s := fun l hl => Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
  -- a base in which `j` has the content `x`
  let B : (Fin 3 → ℕ) → Fin n → Fin 3 → ℕ := fun x l => if l = j then x else cont S l (k l)
  have hU : ∀ q x : ℕ, t ≤ D + q + r * x → ∀ l, RU α ρ D E r t S l ≤ V (W α ρ) l (B ![1, q, x] l) := by
    intro q x h l
    by_cases hl : l = j
    · subst hl
      simp only [B, ite_true]
      rw [V_W, hrj]
      simp [RU, hj2, hj]; linarith
    · simp only [B, hl, ite_false]
      exact rl_own P hρ h₂ (hk l (hks l hl)).2
  have hRC : ∀ x : Fin 3 → ℕ, RC D E r t x → ∀ l, RC D E r t (B x l) := by
    intro x hx l
    by_cases hl : l = j
    · simp only [B, hl, ite_true]; exact hx
    · simp only [B, hl, ite_false]; exact rc_cont (hk l (hks l hl)).1
  have hsum : ∀ q x : ℕ, ∀ y : ℕ, q + y = f → x = w → ∀ g : Fin 3,
      ∑ l, B ![1, q, x] l g + (if g = 1 then y else 0) =
        ![(univ.filter fun l => S.hold l = true).card, N false, N true] g := by
    intro q x y hq hx g
    obtain ⟨h0, h1, h2⟩ := sum_base S j ![1, q, x] k
    fin_cases g
    · show ∑ l, B ![1, q, x] l 0 + 0 = _
      rw [show ∑ l, B ![1, q, x] l 0 = _ from h0]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [card_hold S j]; simp [hj]
    · show ∑ l, B ![1, q, x] l 1 + y = _
      rw [show ∑ l, B ![1, q, x] l 1 = _ from h1]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      change q + cnt s S.side false k + y = N false
      omega
    · show ∑ l, B ![1, q, x] l 2 + 0 = _
      rw [show ∑ l, B ![1, q, x] l 2 = _ from h2]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      change x + cnt s S.side true k + 0 = N true
      omega
  have hall : RC D E r t ![1, f, w] →
      GoodAt (W α ρ) ![(univ.filter fun l => S.hold l = true).card, N false, N true] := by
    intro h
    exact goodAt_of_contents (B ![1, f, w]) (fun g => by simpa using hsum f w 0 rfl rfl g) _
      (hU f w hC) (fun i l _ => rc_acc P h₂ htD (hRC _ h l) i)
  rcases hout with h | ⟨h1, h⟩ | ⟨hw1, h, p, hp, hpfl, hpt⟩
  · refine hall (Or.inr (Or.inr ⟨rfl, fun _ => ?_, fun _ _ => ?_⟩))
    · simp; linarith
    · simp; linarith [mul_sub r (w : ℝ) 1]
  · refine hall (Or.inr (Or.inr ⟨rfl, fun _ => ?_, fun h2 _ => ?_⟩))
    · simp; linarith
    · simp at h2; omega
  -- a good of type c is due for `p`, and `j` would not be satisfied afterwards
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_count one_pos (t - D - r * w)
  have hqf : q ≤ f := hq3 f (by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, q + Λ = f := ⟨f - q, by omega⟩
  have hΛ' : (Λ : ℝ) < r := by
    have h1 : (q : ℝ) + Λ = f := by exact_mod_cast hΛ
    linarith [mul_sub r (w : ℝ) 1]
  have hCq : t ≤ D + q + r * w := by linarith
  have hrc : ∀ l, RC D E r t (B ![1, q, w] l) := by
    refine hRC _ (Or.inr (Or.inr ⟨rfl, fun h2 => ?_, fun _ _ => ?_⟩))
    · have := hq1 (by simpa using h2)
      simp; linarith
    · simp; linarith
  have hbase : TypedEFX' (W α ρ) (B ![1, q, w]) :=
    typed_of_contents _ _ (hU q w hCq) (fun i l _ => rc_acc P h₂ htD (hrc l) i)
  have hw : ∀ i t, 0 ≤ W α ρ i t := fun i t => by
    fin_cases t
    · exact hα i
    · exact zero_le_one
    · exact hρ i
  obtain ⟨σ, y, hst', hr | ⟨hr, hstuck⟩⟩ := insertion hw hbase 1 Λ
  · exact goodAt_of_st hst' _ (fun g => by rw [hr]; exact hsum q w Λ hΛ rfl g)
  · exfalso
    let T : Fin n → ℝ := fun l => if l = j then D + q + r * w else rst D E r S l + pr r (S.side l) * k l
    let e : Fin n → ℝ := fun X => T X - t
    have hRT : ∀ l, RT D E r (B ![1, q, w] l) (T l) := by
      intro l
      by_cases hl : l = j
      · simp only [B, T, hl, ite_true]; right; right; simp
      · simp only [B, T, hl, ite_false]; exact rt_cont l (k l)
    have hcov : ∀ i X, Uses (W α ρ) (B ![1, q, w]) 1 σ y i X → e X < e i →
        V (W α ρ) i (B ![1, q, w] X) ≤ V (W α ρ) i (B ![1, q, w] i) - (e i - e X) := by
      intro i X _ hlt
      have hlt' : T X < T i := by simp only [e] at hlt; linarith
      have he : e i - e X = T i - T X := by simp only [e]; ring
      rw [he]
      by_cases hi : i = j
      · refine cover_bk P (u := α i - D) (hi ▸ hrj.le) (by linarith) (by rw [hi]; linarith [(h₂.h j hj).1]) ?_ (hRT X)
        simp only [B, T, hi, ite_true]
        rw [V_W, hrj]; simp; ring
      · have hBi : B ![1, q, w] i = cont S i (k i) := by simp only [B, hi, ite_false]
        have hTi : T i = rst D E r S i + pr r (S.side i) * k i := by simp only [T, hi, ite_false]
        cases hsi : S.side i
        · obtain ⟨u, a1, a2, _, a4⟩ := bkind h₂ t hsi
          refine cover_bk P (h₂.b i hsi) a2 a1 ?_ (hRT X)
          rw [hBi, a4, hTi, hsi, pr_false]; ring
        · obtain ⟨u, a1, a2, a3, _, a5⟩ := ckind P h₂ t hsi
          obtain ⟨x, a6, a7⟩ := a5 (k i)
          have hTi' : T i = D - r * (D / E) + r * x := by rw [hTi, hsi, pr_true]; exact a7
          have h7 : t ≤ T i := by rw [hTi]; exact (hk i (hks i hi)).2
          have h8 : D / E ≤ x := le_of_mul_le_mul_left (by linarith : r * (D / E) ≤ r * x) hr0
          exact cover_ck P (h₂.c i hsi) a2 a1 a3 h8 (by rw [hBi]; exact a6) hTi' (hRT X) hlt'
    obtain ⟨Y, hY, hYmin⟩ := exists_min_source (by omega) hstuck e
    have h1 := blocked_r P h₂ htD (fun l => (hU q w hCq l).trans (hst'.ge hw l)) hstuck hY (hrc Y) (hRT Y)
    have h2 := cover_sum hw hst' hstuck (fun _ => rfl) e p (fun i X _ => hcov i X) Y hYmin
    have hep : e p = 0 := by
      have hpj : p ≠ j := Finset.ne_of_mem_erase hp
      simp only [e, T, hpj, ite_false]
      rw [hpfl, hpt]; simp
    have h3 : (∑ X, (y X : ℝ)) = y Y + ∑ X ∈ univ.erase Y, (y X : ℝ) :=
      (Finset.add_sum_erase univ _ (Finset.mem_univ Y)).symm
    have h4 : (∑ X, (y X : ℝ)) + 1 ≤ Λ := by
      have : ∑ X, y X + 1 ≤ Λ := hr
      exact_mod_cast this
    have h5 : e Y = T Y - t := rfl
    linarith

/-! ## The family of worlds -/

/-- `fl` is a choice of sides: buyers of c keep their side, holders with `ρ > 1` may buy c. -/
def Fl (ρ : Fin n → ℝ) (S : World n) (fl : Fin n → Bool) : Prop :=
  (∀ l, S.side l = true → fl l = true) ∧ ∀ l, fl l = true → S.side l = true ∨ (1 < ρ l ∧ S.hold l = true)

/-- `fl` fits the price `r`. -/
def Fr (ρ : Fin n → ℝ) (r : ℝ) (fl : Fin n → Bool) : Prop :=
  ∀ l, (fl l = false → ρ l ≤ r) ∧ (fl l = true → r ≤ ρ l)

theorem rv_of (V0 : RV α ρ D E E S) {fl : Fin n → Bool} (h : Fl ρ S fl) (hr : Fr ρ r fl) :
    RV α ρ D E r ⟨S.hold, fl⟩ where
  b := fun l => (hr l).1
  c := fun l => (hr l).2
  h := V0.h
  nb := fun l h1 h2 => V0.nb l h1 (by
    by_contra h3
    have := h.1 l (by simpa using h3)
    simp only at h2
    rw [this] at h2; exact absurd h2 (by simp))
  nc := fun l h1 h2 => V0.nc l h1 (by
    rcases h.2 l h2 with h3 | ⟨_, h3⟩
    · exact h3
    · simp only at h1; rw [h3] at h1; exact absurd h1 (by simp))

theorem isClosed_fr (fl : Fin n → Bool) : IsClosed {r | Fr ρ r fl} := by
  have : {r | Fr ρ r fl} = ⋂ l, {r | (fl l = false → ρ l ≤ r) ∧ (fl l = true → r ≤ ρ l)} := by
    ext r; simp [Fr]
  rw [this]
  refine isClosed_iInter fun l => ?_
  cases fl l
  · simpa using isClosed_le continuous_const continuous_id
  · simpa using isClosed_le continuous_id continuous_const

/-- **Flip.** -/
theorem flip (hn : 2 ≤ n) (hα : ∀ i, 0 ≤ α i) (hρ : ∀ i, 0 ≤ ρ i) {r₁ : ℝ} (P : RP D E r₁) (V0 : RV α ρ D E E S)
    (hp : ∀ l, S.hold l = false → S.side l = false → ρ l ≤ 1) (N : Bool → ℕ)
    (hQ : ∀ t k, 0 ≤ t → Lev univ (rst D E E S) S.side E t k → N true ≤ cnt univ S.side true k →
      N false + 1 ≤ cnt univ S.side false k)
    {k₀ : Fin n → ℕ} (hk₀ : ∀ l, S.side l = true → S.hold l = false → D / E ≤ k₀ l)
    (hN : cnt univ S.side true k₀ < N true) {fl : Fin n → Bool} (hfl : Fl ρ S fl) (hr : Fr ρ r₁ fl) {k : Fin n → ℕ}
    (hk : Lev univ (rst D E r₁ ⟨S.hold, fl⟩) fl r₁ t k)
    (h1 : N true ≤ cnt univ fl true k) (h2 : cnt univ fl false k ≤ N false) :
    GoodAt (W α ρ) ![(univ.filter fun l => S.hold l = true).card, N false, N true] := by
  classical
  by_contra hG
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hRP : ∀ r ∈ Set.Icc r₁ E, RP D E r := fun r hr => ⟨P.r1.trans hr.1, hr.2, P.ED⟩
  let bad : Bool → ℝ → (Fin n → Bool) → Prop := fun β r fl => Bad univ (rst D E r ⟨S.hold, fl⟩) fl r N β
  -- no compatible states
  have hno : ∀ r ∈ Set.Icc r₁ E, ∀ fl, Fl ρ S fl → Fr ρ r fl →
      ¬ Compat univ (rst D E r ⟨S.hold, fl⟩) fl r N := by
    rintro r hrI fl hfl hr ⟨t, k, ht0, hk, hc⟩
    have P' := hRP r hrI
    by_cases ht : D ≤ t
    · have h3 := good_of_lev P' hρ (rv_of V0 hfl hr) ht (S := ⟨S.hold, fl⟩) hk
      simp only at h3
      rw [hc false, hc true] at h3
      exact hG h3
    · push Not at ht
      have h3 : cnt univ fl true k ≤ cnt univ S.side true k₀ := by
        unfold cnt
        refine Finset.sum_le_sum fun l _ => ?_
        cases hfll : fl l
        · simp
        have h4 := (hk l (Finset.mem_univ _)).1
        cases hhl : S.hold l
        · have h5 : S.side l = true := (hfl.2 l hfll).resolve_right fun h => by rw [hhl] at h; exact absurd h.2 (by simp)
          simp only [h5, ite_true]
          by_contra hcon
          push Not at hcon
          have h6 := h4 (by omega)
          simp only [rst, hhl, hfll, pr_true, ite_true, Bool.false_eq_true, ite_false] at h6
          have h7 : ((k₀ l : ℝ) + 1) ≤ k l := by exact_mod_cast hcon
          have h8 := mul_le_mul_of_nonneg_left
            (show D / E ≤ (k l : ℝ) - 1 by linarith [hk₀ l h5 hhl]) P'.r0.le
          linarith
        · have h5 : k l = 0 := by
            by_contra h0
            have h6 := h4 (Nat.pos_of_ne_zero h0)
            simp only [rst, hhl, hfll, pr_true, ite_true] at h6
            have h7 : (1 : ℝ) ≤ k l := by exact_mod_cast Nat.pos_of_ne_zero h0
            have := mul_nonneg P'.r0.le (sub_nonneg.mpr h7)
            linarith
          simp [h5]
      have := hc true
      omega
  have htri : ∀ r ∈ Set.Icc r₁ E, ∀ fl, Fl ρ S fl → Fr ρ r fl → bad false r fl ∨ bad true r fl := fun r hrI fl hfl hr =>
    (tri hne (hRP r hrI).r0 (fun l _ => rst_nonneg (hRP r hrI) _ l) N).resolve_left (hno r hrI fl hfl hr)
  have hI0 : r₁ ∈ Set.Icc r₁ E := ⟨le_rfl, P.rE⟩
  have hI1 : E ∈ Set.Icc r₁ E := ⟨P.rE, le_rfl⟩
  -- P at the price `r₁`
  have hb0 : bad false r₁ fl := by
    refine (htri r₁ hI0 fl hfl hr).resolve_right fun hb => ?_
    have := star_of_bad P.r0 (fun l _ => rst_nonneg P _ l) (hno r₁ hI0 fl hfl hr) hb hk h1
    simp only [Bool.not_true] at this
    omega
  -- Q at the price `E`
  have hfl1 : Fl ρ S S.side := ⟨fun _ h => h, fun _ h => Or.inl h⟩
  have hr1 : Fr ρ E S.side := fun l => ⟨V0.b l, V0.c l⟩
  have hb1 : bad true E S.side := by
    refine (htri E hI1 S.side hfl1 hr1).resolve_left ?_
    rintro ⟨t, k, hk, h3, h4⟩
    simp only [Bool.not_false] at h4
    by_cases ht0 : 0 ≤ t
    · have := hQ t k ht0 hk (by omega)
      omega
    · have h5 : cnt univ S.side true k = 0 := by
        unfold cnt
        refine Finset.sum_eq_zero fun l _ => ?_
        have h6 : k l = 0 := by
          by_contra h0
          have h7 := (hk l (Finset.mem_univ _)).1 (Nat.pos_of_ne_zero h0)
          have h8 : (1 : ℝ) ≤ k l := by exact_mod_cast Nat.pos_of_ne_zero h0
          have h9 := mul_nonneg (pr_pos P.E0 (S.side l)).le (sub_nonneg.mpr h8)
          have h10 := rst_nonneg (hRP E hI1) S l
          have h11 : rst D E E ⟨S.hold, S.side⟩ l = rst D E E S l := rfl
          linarith
        simp [h6]
      omega
  -- a critical price
  let PP : Bool → (Fin n → Bool) → Set ℝ := fun β fl =>
    if Fl ρ S fl then {r | r ∈ Set.Icc r₁ E ∧ Bad univ (rst D E r ⟨S.hold, fl⟩) fl r N β} ∩ {r | Fr ρ r fl} else ∅
  have hcl : ∀ β fl, IsClosed (PP β fl) := by
    intro β fl
    by_cases hfl : Fl ρ S fl
    · simp only [PP, hfl, ite_true]
      refine (isClosed_bad hne (fun r => rst D E r ⟨S.hold, fl⟩) (fun l => ?_) fl N β r₁ E P.r0).inter (isClosed_fr fl)
      unfold rst
      split_ifs
      · exact continuous_const
      · exact continuous_const.sub (continuous_id.mul continuous_const)
      · exact continuous_const
    · simp only [PP, hfl, ite_false]; exact isClosed_empty
  have hmem : ∀ β fl r, r ∈ PP β fl → Fl ρ S fl ∧ r ∈ Set.Icc r₁ E ∧ bad β r fl ∧ Fr ρ r fl := by
    intro β fl r h
    by_cases hfl : Fl ρ S fl
    · simp only [PP, hfl, ite_true] at h
      exact ⟨hfl, h.1.1, h.1.2, h.2⟩
    · simp only [PP, hfl, ite_false] at h
      exact absurd h (Set.notMem_empty _)
  have hmem' : ∀ β fl r, Fl ρ S fl → r ∈ Set.Icc r₁ E → bad β r fl → Fr ρ r fl → r ∈ PP β fl := by
    intro β fl r hfl hrI hb hr
    simp only [PP, hfl, ite_true]
    exact ⟨⟨hrI, hb⟩, hr⟩
  obtain ⟨r, hrI, ⟨fl₁, hf1⟩, fl₂, hf2⟩ := critical_pair (PP false) (PP true) P.rE (hcl false) (hcl true)
    (fun r hrI => by
      let g : Fin n → Bool := fun l => S.side l || (S.hold l && decide (r < ρ l))
      have hg1 : Fl ρ S g := by
        refine ⟨fun l h => by simp [g, h], fun l h => ?_⟩
        simp only [g, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.imp_right fun h => ⟨(P.r1.trans hrI.1).trans_lt h.2, h.1⟩
      have hg2 : Fr ρ r g := by
        refine fun l => ⟨fun h => ?_, fun h => ?_⟩
        · simp only [g, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
          rcases h.2 with h3 | h3
          · exact (hp l h3 h.1).trans (P.r1.trans hrI.1)
          · exact not_lt.mp h3
        · simp only [g, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with h3 | h3
          · exact hrI.2.trans (V0.c l h3)
          · exact h3.2.le
      exact ⟨g, (htri r hrI g hg1 hg2).imp (fun h => hmem' _ _ _ hg1 hrI h hg2) (fun h => hmem' _ _ _ hg1 hrI h hg2)⟩)
    ⟨fl, hmem' _ _ _ hfl hI0 hb0 hr⟩ ⟨S.side, hmem' _ _ _ hfl1 hI1 hb1 hr1⟩
  obtain ⟨a1, _, a3, a4⟩ := hmem _ _ _ hf1
  obtain ⟨b1, _, b3, b4⟩ := hmem _ _ _ hf2
  have P' := hRP r hrI
  have hst : ∀ fl : Fin n → Bool, ∀ l ∈ (univ : Finset (Fin n)), 0 ≤ rst D E r ⟨S.hold, fl⟩ l :=
    fun fl l _ => rst_nonneg P' _ l
  let Vd : (Fin n → Bool) → Prop := fun fl => Fl ρ S fl ∧ Fr ρ r fl
  have hmix : ∀ c : Fin n → Bool, (∀ l, c l = fl₁ l ∨ c l = fl₂ l) → Vd c := by
    intro c hc
    refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, fun l => ?_⟩
    · rcases hc l with h | h
      · rw [h]; exact a1.1 l hl
      · rw [h]; exact b1.1 l hl
    · rcases hc l with h | h
      · exact a1.2 l (h ▸ hl)
      · exact b1.2 l (h ▸ hl)
    · rcases hc l with h | h
      · rw [h]; exact a4 l
      · rw [h]; exact b4 l
  have hpath : Relation.ReflTransGen (fun c d => Vd c ∧ Vd d ∧ ∃ j, c j ≠ d j ∧ ∀ l, l ≠ j → d l = c l) fl₁ fl₂ :=
    (side_path fl₁ fl₂).lift (fun s => s) (fun c d h => ⟨hmix c h.1, hmix d h.2.1, h.2.2⟩)
  obtain ⟨c, d, ⟨hc, hd, j, hj, hjl⟩, hPc, hQd⟩ := chain (Φ := bad false r) (Ψ := bad true r) hpath b3
    (not_both_bad P'.r0 (hst fl₂) (hno r hrI fl₂ b1 b4)) (fun c d h => htri r hrI d h.2.1.1 h.2.1.2) a3
  have hrst : ∀ l, l ≠ j → rst D E r ⟨S.hold, d⟩ l = rst D E r ⟨S.hold, c⟩ l := fun l hl => by
    unfold rst; simp only [hjl l hl]
  cases hcj : c j
  · have hdj : d j = true := by
      cases h : d j
      · exact absurd (hcj.trans h.symm) hj
      · rfl
    refine not_both_bad P'.r0 (hst d) (hno r hrI d hd.1 hd.2) ⟨bad_false_mono P'.r0 (fun l _ hl => ?_) (fun l _ hl => ?_) hPc, hQd⟩
    · have : l ≠ j := by rintro rfl; rw [hdj] at hl; exact absurd hl (by simp)
      rw [← hjl l this, hrst l this]; exact ⟨hl, le_rfl⟩
    · have : l ≠ j := by rintro rfl; rw [hcj] at hl; exact absurd hl (by simp)
      rw [hjl l this, hrst l this]; exact ⟨hl, le_rfl⟩
  · have hdj : d j = false := by
      cases h : d j
      · rfl
      · exact absurd (hcj.trans h.symm) hj
    have hhj : S.hold j = true := by
      rcases hc.1.2 j hcj with h | h
      · have := hd.1.1 j h
        rw [hdj] at this; exact absurd this (by simp)
      · exact h.2
    exact hG (r_event hn hα hρ P' (S₁ := ⟨S.hold, c⟩) (S := ⟨S.hold, d⟩) (rv_of V0 hc.1 hc.2) (rv_of V0 hd.1 hd.2) j rfl
      (fun l hl => (hjl l hl).symm) hhj hcj hdj N
      (fun t k hk h => star_of_bad P'.r0 (hst c) (hno r hrI c hc.1 hc.2) hPc hk h)
      (fun t k hk h => star_of_bad P'.r0 (hst d) (hno r hrI d hd.1 hd.2) hQd hk h))

end EFX.Clock
