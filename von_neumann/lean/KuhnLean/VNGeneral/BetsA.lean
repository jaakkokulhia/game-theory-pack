import KuhnLean.VNGeneral.BetsB
import KuhnLean.VNGeneral.Laws

/-!
# Several bet sizes, independent hands: an optimal strategy of the first player in `thm:bets` (a)

`Bets.lean` proves that, with `Pr(X = Y) = 0`, the strategy `γ^{λ*}` of the second player holds the
first to `W₀ + Ũ(λ*)` and that against every strategy of the second player the first has a reply
winning at least `W₀ + Ũ(λ*)`; the value statement there assumes the existence of a value.  Here
we construct a strategy `β*` of the first player that wins at least `W₀ + Ũ(λ*)` against every
strategy of the second player, so that the value is certified without a minimax theorem.

## The construction

Write `m = m(x)`, `λ = λ*`, `c_i = 1/(b_i+2)`, `C_i* = λ c_i`.  Against `γ^λ` the hand `x` has the
"pieces" (`pv`): `0` (check, slope `0` in `λ`), `b_i (λ c_i - m)` (bet `b_i` for value, slope
`b_i c_i`), `m - λ` (bluff, any bet, slope `-1`), and `Ũ`'s integrand is their maximum.  The slopes
are distinct.  `J⁺(x)` is the active piece with the largest slope, `J⁻(x)` the one with the
smallest (`Lex 1`, `Lex (-1)`); the right and left derivatives of `Ũ` at `λ` are the integrals of
the slopes of `J⁺` and `J⁻`.  `λ` minimises `Ũ` on all of `ℝ`, so the right derivative `R` is
`≥ 0` and the left derivative `L` is `≤ 0`; choose `ρ ∈ [0,1]` with `ρ R + (1-ρ) L = 0`.  Then

  `β*_i = ρ (1{J⁺ = i} + w_i 1{J⁺ = bluff}) + (1-ρ) (1{J⁻ = i} + w_i 1{J⁻ = bluff})`,

with the bluffs divided among the bets in the proportions `w_i ∝ b_i c_i A_i`, where `A_i` is the
probability of betting `b_i` for value.  `β*` is a best reply to `γ^λ` (pointwise), and for every
bet the bluffs are `b_i/(b_i+2)` times the value bets, which are the second player's
indifference conditions (`kapR`, `kapL`).  The guarantee then follows from linear minorants of
`C ↦ max(m - (b_i+2) C, b_i (C - m))` at `C_i*` (`guarantee_of_cond`).
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon VNGeneral.Bets

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.BetsA

/-! ### The pieces of `Ũ`'s integrand -/

section Pieces

variable (G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ)

/-- The pieces of `Ũ`'s integrand at `λ`: `j = 0` check, `1 ≤ j ≤ k` the bet `b_j` for value,
`j = k + 1` a bluff. -/
def pv (lam : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 0 else if j ≤ k then b j * (lam / (b j + 2) - mG G x) else mG G x - lam

/-- The slopes of the pieces in `λ`. -/
def sl (j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ k then b j / (b j + 2) else -1

/-- `j` is an active piece at `x`, and among the active pieces it has the largest value of
`σ · slope` (`σ = 1`: largest slope; `σ = -1`: smallest slope). -/
def Lex (σ lam : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  ∀ l ∈ Finset.range (k + 2), pv G k b lam l x ≤ pv G k b lam j x ∧
    (pv G k b lam l x = pv G k b lam j x → σ * sl k b l ≤ σ * sl k b j)

/-- The indicator of `Lex σ λ j`. -/
def ind (σ lam : ℝ) (j : ℕ) (x : ℝ) : ℝ := {x | Lex G k b σ lam j x}.indicator 1 x

/-- The slope of the selected piece: `∑_i sl_i 1{J = i} + sl_{k+1} 1{J = k+1}`. -/
def sD (σ lam : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, sl k b i * ind G k b σ lam i x + sl k b (k + 1) * ind G k b σ lam (k + 1) x

/-- The strategy `β*` with the mixing weight `ρ` and the bluff weights `w`:
`β*_i = ρ (1{J⁺ = i} + w_i 1{J⁺ = k+1}) + (1-ρ) (1{J⁻ = i} + w_i 1{J⁻ = k+1})`. -/
def betaS (lam ρ : ℝ) (w : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ρ * (ind G k b 1 lam i x + w i * ind G k b 1 lam (k + 1) x) +
    (1 - ρ) * (ind G k b (-1) lam i x + w i * ind G k b (-1) lam (k + 1) x)

end Pieces

section PiecesB

variable (G : Measure ℝ) (b : ℕ → ℝ)

/-- What the bet `b_i` gains over a check against `γ^λ`, with a hand that is not an atom of `G`:
`max(m - λ, b_i (λ/(b_i+2) - m))`. -/
def ub (lam : ℝ) (i : ℕ) (x : ℝ) : ℝ := max (mG G x - lam) (b i * (lam / (b i + 2) - mG G x))

/-- The slope in `C` of the piece of `C ↦ max(m - (b_i+2) C, b_i (C - m))` active just to the
right of `C_i* = λ/(b_i+2)`. -/
def kapR (lam : ℝ) (i : ℕ) (x : ℝ) : ℝ := if mG G x ≤ 2 * (lam / (b i + 2)) then b i else -(b i + 2)

/-- The slope of the piece active just to the left of `C_i*`. -/
def kapL (lam : ℝ) (i : ℕ) (x : ℝ) : ℝ := if mG G x < 2 * (lam / (b i + 2)) then b i else -(b i + 2)

end PiecesB

variable {F G : Measure ℝ} {k : ℕ} {b : ℕ → ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]

lemma bpos (hb : IsBets k b) {j : ℕ} (hj : j ≤ k) : 0 < b j + 2 := by linarith [hb.nonneg hj]

lemma pv_shift (hb : IsBets k b) (t lam : ℝ) (j : ℕ) (x : ℝ) :
    pv G k b t j x = pv G k b lam j x + (t - lam) * sl k b j := by
  unfold pv sl
  split_ifs with h0 h1
  · ring
  · have := bpos hb h1; field_simp; ring
  · ring

lemma pv_zero (lam x : ℝ) : pv G k b lam 0 x = 0 := by simp [pv]

lemma pv_top (lam x : ℝ) : pv G k b lam (k + 1) x = mG G x - lam := by simp [pv]

lemma pv_bet {i : ℕ} (hi : i ∈ Finset.Icc 1 k) (lam x : ℝ) :
    pv G k b lam i x = b i * (lam / (b i + 2) - mG G x) := by
  rw [Finset.mem_Icc] at hi
  simp [pv, show i ≠ 0 by omega, hi.2]

lemma sl_zero : sl k b 0 = 0 := by simp [sl]

lemma sl_top : sl k b (k + 1) = -1 := by simp [sl]

lemma sl_bet {i : ℕ} (hi : i ∈ Finset.Icc 1 k) : sl k b i = b i / (b i + 2) := by
  rw [Finset.mem_Icc] at hi
  simp [sl, show i ≠ 0 by omega, hi.2]

lemma sl_nonneg (hb : IsBets k b) {j : ℕ} (hj : j ≤ k) : 0 ≤ sl k b j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; rw [sl_zero]
  · rw [sl_bet (Finset.mem_Icc.2 ⟨h, hj⟩)]
    exact div_nonneg (hb.nonneg hj) (bpos hb hj).le

lemma sl_pos (hb : IsBets k b) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) : 0 < sl k b i := by
  rw [sl_bet hi]
  have := Finset.mem_Icc.1 hi
  exact div_pos (hb.pos this.1 this.2) (bpos hb this.2)

lemma sl_lt (hb : IsBets k b) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k) :
    sl k b i < sl k b j := by
  rw [sl_bet (Finset.mem_Icc.2 ⟨hi, by omega⟩), sl_bet (Finset.mem_Icc.2 ⟨by omega, hj⟩)]
  have h1 := bpos hb (show i ≤ k by omega)
  have h2 := bpos hb hj
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [hb.lt_of_lt hij hj]

lemma sl_ne_of_lt (hb : IsBets k b) {j j' : ℕ} (hjj : j < j') (hj' : j' ≤ k + 1) :
    sl k b j ≠ sl k b j' := by
  rcases Nat.lt_or_ge j' (k + 1) with h | h
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [sl_zero]; exact (sl_pos hb (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).ne
    · exact (sl_lt hb h0 hjj (by omega)).ne
  · have : j' = k + 1 := by omega
    subst this
    rw [sl_top]
    have := sl_nonneg hb (show j ≤ k by omega)
    intro h; linarith

lemma sl_inj (hb : IsBets k b) {j j' : ℕ} (hj : j ∈ Finset.range (k + 2))
    (hj' : j' ∈ Finset.range (k + 2)) (h : sl k b j = sl k b j') : j = j' := by
  rw [Finset.mem_range] at hj hj'
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h (sl_ne_of_lt hb hlt (by omega))
  · exact heq
  · exact absurd h.symm (sl_ne_of_lt hb hgt (by omega))

lemma pv_le_Uint {t : ℝ} {j : ℕ} (hj : j ∈ Finset.range (k + 2)) (x : ℝ) :
    pv G k b t j x ≤ Uint G k b t x := by
  rw [Finset.mem_range] at hj
  unfold pv Uint
  split_ifs with h0 h1
  · exact le_trans (le_max_left _ _) (base_le_bestOf _ _ k)
  · exact le_bestOf _ (fun i => b i * (t / (b i + 2) - mG G x)) k j
      (Finset.mem_Icc.2 ⟨by omega, h1⟩)
  · exact le_trans (le_max_right _ _) (base_le_bestOf _ _ k)

lemma Uint_le_of {t M x : ℝ} (h : ∀ j ∈ Finset.range (k + 2), pv G k b t j x ≤ M) :
    Uint G k b t x ≤ M := by
  have h0 := h 0 (by simp)
  have hk1 := h (k + 1) (by simp)
  rw [pv_zero] at h0
  rw [pv_top] at hk1
  unfold Uint
  refine bestOf_le (max_le h0 hk1) k fun i hi => ?_
  have := h i (by rw [Finset.mem_range]; have := Finset.mem_Icc.1 hi; omega)
  rwa [pv_bet hi] at this

lemma Uint_eq_of_active {t x : ℝ} {J : ℕ} (hJ : J ∈ Finset.range (k + 2))
    (h : ∀ l ∈ Finset.range (k + 2), pv G k b t l x ≤ pv G k b t J x) :
    Uint G k b t x = pv G k b t J x :=
  le_antisymm (Uint_le_of h) (pv_le_Uint hJ x)

/-! ### The selected pieces -/

lemma exists_lex (σ lam x : ℝ) : ∃ j ∈ Finset.range (k + 2), Lex G k b σ lam j x := by
  classical
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (k + 2))
    (fun j => pv G k b lam j x) ⟨0, by simp⟩
  set S := (Finset.range (k + 2)).filter (fun l => pv G k b lam l x = pv G k b lam j0 x)
  obtain ⟨j1, hj1, hmax1⟩ := Finset.exists_max_image S (fun l => σ * sl k b l)
    ⟨j0, Finset.mem_filter.2 ⟨hj0, rfl⟩⟩
  have hj1' := Finset.mem_filter.1 hj1
  refine ⟨j1, hj1'.1, fun l hl => ⟨by rw [hj1'.2]; exact hmax l hl, fun he => ?_⟩⟩
  exact hmax1 l (Finset.mem_filter.2 ⟨hl, he.trans hj1'.2⟩)

lemma lex_unique (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {j j' : ℕ}
    (hj : j ∈ Finset.range (k + 2)) (hj' : j' ∈ Finset.range (k + 2))
    (h : Lex G k b σ lam j x) (h' : Lex G k b σ lam j' x) : j = j' := by
  have he : pv G k b lam j' x = pv G k b lam j x := le_antisymm (h j' hj').1 (h' j hj).1
  have s1 := (h j' hj').2 he
  have s2 := (h' j hj).2 he.symm
  exact sl_inj hb hj hj' (mul_left_cancel₀ hσ (le_antisymm s2 s1))

lemma measurable_pv (lam : ℝ) (j : ℕ) : Measurable (pv G k b lam j) := by
  unfold pv
  split_ifs
  · exact measurable_const
  · exact measurable_const.mul (measurable_const.sub measurable_mG)
  · exact measurable_mG.sub measurable_const

lemma measurableSet_lex (σ lam : ℝ) (j : ℕ) : MeasurableSet {x | Lex G k b σ lam j x} := by
  have e : {x | Lex G k b σ lam j x} = ⋂ l ∈ Finset.range (k + 2),
      ({x | pv G k b lam l x ≤ pv G k b lam j x} ∩
        ({x | pv G k b lam l x = pv G k b lam j x}ᶜ ∪ {_x | σ * sl k b l ≤ σ * sl k b j})) := by
    ext x
    simp only [Lex, mem_setOf_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
    refine forall₂_congr fun l _ => and_congr Iff.rfl ?_
    rw [imp_iff_not_or]
  rw [e]
  refine Finset.measurableSet_biInter _ fun l _ => ?_
  exact (measurableSet_le (measurable_pv lam l) (measurable_pv lam j)).inter
    ((measurableSet_eq_fun (measurable_pv lam l) (measurable_pv lam j)).compl.union
      (MeasurableSet.const _))

lemma measurable_ind (σ lam : ℝ) (j : ℕ) : Measurable (ind G k b σ lam j) :=
  measurable_one.indicator (measurableSet_lex σ lam j)

lemma ind_nonneg (σ lam : ℝ) (j : ℕ) (x : ℝ) : 0 ≤ ind G k b σ lam j x := by
  unfold ind; by_cases h : x ∈ {x | Lex G k b σ lam j x}
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]

lemma ind_le_one (σ lam : ℝ) (j : ℕ) (x : ℝ) : ind G k b σ lam j x ≤ 1 := by
  unfold ind; by_cases h : x ∈ {x | Lex G k b σ lam j x}
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; exact zero_le_one

lemma ind_of_lex {σ lam x : ℝ} {j : ℕ} (h : Lex G k b σ lam j x) : ind G k b σ lam j x = 1 := by
  unfold ind; rw [indicator_of_mem (show x ∈ {x | Lex G k b σ lam j x} from h)]; rfl

lemma ind_of_not_lex {σ lam x : ℝ} {j : ℕ} (h : ¬ Lex G k b σ lam j x) :
    ind G k b σ lam j x = 0 := by
  unfold ind; rw [indicator_of_notMem (show x ∉ {x | Lex G k b σ lam j x} from h)]

lemma ind_eq (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {J : ℕ}
    (hJ : J ∈ Finset.range (k + 2)) (hLJ : Lex G k b σ lam J x) {j : ℕ}
    (hj : j ∈ Finset.range (k + 2)) : ind G k b σ lam j x = if j = J then 1 else 0 := by
  by_cases h : j = J
  · subst h; rw [if_pos rfl, ind_of_lex hLJ]
  · rw [if_neg h, ind_of_not_lex fun h' => h (lex_unique hb hσ hj hJ h' hLJ)]

lemma sum_ind (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {J : ℕ}
    (hJ : J ∈ Finset.range (k + 2)) (hLJ : Lex G k b σ lam J x) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, g i * ind G k b σ lam i x = if J ∈ Finset.Icc 1 k then g J else 0 := by
  rw [Finset.sum_congr rfl fun i hi => by
    rw [ind_eq hb hσ hJ hLJ (show i ∈ Finset.range (k + 2) by
      rw [Finset.mem_range]; have := Finset.mem_Icc.1 hi; omega)]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

lemma ind_top (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {J : ℕ}
    (hJ : J ∈ Finset.range (k + 2)) (hLJ : Lex G k b σ lam J x) :
    ind G k b σ lam (k + 1) x = if k + 1 = J then 1 else 0 :=
  ind_eq hb hσ hJ hLJ (by simp)

lemma idx_cases {J : ℕ} (hJ : J ∈ Finset.range (k + 2)) :
    J = 0 ∨ J ∈ Finset.Icc 1 k ∨ J = k + 1 := by
  rw [Finset.mem_range] at hJ; rw [Finset.mem_Icc]; omega

lemma sD_eq (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {J : ℕ}
    (hJ : J ∈ Finset.range (k + 2)) (hLJ : Lex G k b σ lam J x) :
    sD G k b σ lam x = sl k b J := by
  unfold sD
  rw [sum_ind hb hσ hJ hLJ, ind_top hb hσ hJ hLJ]
  rcases idx_cases hJ with h | h | h
  · subst h
    rw [if_neg (by simp), if_neg (by omega), sl_zero]; ring
  · rw [if_pos h, if_neg (by have := Finset.mem_Icc.1 h; omega)]; ring
  · subst h
    rw [if_neg (by simp), if_pos rfl]; ring

/-! ### One-sided derivatives of `Ũ` -/

lemma ev_right (hb : IsBets k b) {lam x : ℝ} {J : ℕ} (hJ : J ∈ Finset.range (k + 2))
    (hL : Lex G k b 1 lam J x) :
    ∀ᶠ t in 𝓝[>] lam, Uint G k b t x = Uint G k b lam x + (t - lam) * sl k b J := by
  have hU := Uint_eq_of_active hJ fun l hl => (hL l hl).1
  have key : ∀ l ∈ Finset.range (k + 2), ∀ᶠ t in 𝓝[>] lam,
      pv G k b lam l x + (t - lam) * sl k b l ≤ pv G k b lam J x + (t - lam) * sl k b J := by
    intro l hl
    rcases (hL l hl).1.lt_or_eq with hlt | heq
    · have hc : Continuous fun t => (pv G k b lam J x + (t - lam) * sl k b J) -
          (pv G k b lam l x + (t - lam) * sl k b l) := by fun_prop
      have h0 : (0 : ℝ) < (fun t => (pv G k b lam J x + (t - lam) * sl k b J) -
          (pv G k b lam l x + (t - lam) * sl k b l)) lam := by simp; linarith
      have := hc.continuousAt.eventually (lt_mem_nhds h0)
      filter_upwards [nhdsWithin_le_nhds this] with t ht
      linarith
    · have hs := (hL l hl).2 heq
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : 0 ≤ t - lam := by linarith [show lam < t from ht]
      rw [heq]; nlinarith
  filter_upwards [(Filter.eventually_all_finset _).2 key] with t ht
  rw [hU, Uint_eq_of_active hJ fun l hl => by
    rw [pv_shift hb t lam l x, pv_shift hb t lam J x]; exact ht l hl, pv_shift hb t lam J x]

lemma ev_left (hb : IsBets k b) {lam x : ℝ} {J : ℕ} (hJ : J ∈ Finset.range (k + 2))
    (hL : Lex G k b (-1) lam J x) :
    ∀ᶠ t in 𝓝[<] lam, Uint G k b t x = Uint G k b lam x + (t - lam) * sl k b J := by
  have hU := Uint_eq_of_active hJ fun l hl => (hL l hl).1
  have key : ∀ l ∈ Finset.range (k + 2), ∀ᶠ t in 𝓝[<] lam,
      pv G k b lam l x + (t - lam) * sl k b l ≤ pv G k b lam J x + (t - lam) * sl k b J := by
    intro l hl
    rcases (hL l hl).1.lt_or_eq with hlt | heq
    · have hc : Continuous fun t => (pv G k b lam J x + (t - lam) * sl k b J) -
          (pv G k b lam l x + (t - lam) * sl k b l) := by fun_prop
      have h0 : (0 : ℝ) < (fun t => (pv G k b lam J x + (t - lam) * sl k b J) -
          (pv G k b lam l x + (t - lam) * sl k b l)) lam := by simp; linarith
      have := hc.continuousAt.eventually (lt_mem_nhds h0)
      filter_upwards [nhdsWithin_le_nhds this] with t ht
      linarith
    · have hs := (hL l hl).2 heq
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t - lam ≤ 0 := by linarith [show t < lam from ht]
      rw [heq]; nlinarith
  filter_upwards [(Filter.eventually_all_finset _).2 key] with t ht
  rw [hU, Uint_eq_of_active hJ fun l hl => by
    rw [pv_shift hb t lam l x, pv_shift hb t lam J x]; exact ht l hl, pv_shift hb t lam J x]

lemma Ut_hasDerivWithinAt_right (hb : IsBets k b) (lam : ℝ) :
    HasDerivWithinAt (Ut F G k b) (∫ x, sD G k b 1 lam x ∂F) (Ici lam) lam := by
  refine VNGeneral.Laws.hasDerivWithinAt_integral_right (K := 1) (fun t => measurable_Uint t)
    (fun t => integrable_Uint hb t) (fun t x => by
      rw [one_mul]; exact VNGeneral.BetsB.abs_Uint_sub_le hb t lam x) fun x => ?_
  obtain ⟨J, hJ, hLJ⟩ := exists_lex (G := G) (k := k) (b := b) 1 lam x
  rw [sD_eq hb one_ne_zero hJ hLJ]
  exact ev_right hb hJ hLJ

lemma Ut_hasDerivWithinAt_left (hb : IsBets k b) (lam : ℝ) :
    HasDerivWithinAt (Ut F G k b) (∫ x, sD G k b (-1) lam x ∂F) (Iic lam) lam := by
  refine VNGeneral.Laws.hasDerivWithinAt_integral_left (K := 1) (fun t => measurable_Uint t)
    (fun t => integrable_Uint hb t) (fun t x => by
      rw [one_mul]; exact VNGeneral.BetsB.abs_Uint_sub_le hb t lam x) fun x => ?_
  obtain ⟨J, hJ, hLJ⟩ := exists_lex (G := G) (k := k) (b := b) (-1) lam x
  rw [sD_eq hb (by norm_num) hJ hLJ]
  exact ev_left hb hJ hLJ

/-- A minimiser of `Ũ` on `[0, b_1 + 2]` minimises `Ũ` on all of `ℝ`. -/
theorem Ut_global_min (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ}
    (hmin : IsMinOn (Ut F G k b) (Icc 0 (b 1 + 2)) lam) (t : ℝ) :
    Ut F G k b lam ≤ Ut F G k b t := by
  have hb1 : 0 ≤ b 1 := hb.nonneg hk
  rcases lt_or_ge t 0 with ht | ht
  · refine le_trans (hmin ⟨le_rfl, by linarith⟩) (integral_mono (integrable_Uint hb 0)
      (integrable_Uint hb t) fun x => ?_)
    refine Uint_le_of fun j hj => le_trans ?_ (pv_le_Uint (show k + 1 ∈ Finset.range (k + 2) by
      simp) x)
    rw [pv_top]
    have hm := mG_nonneg (G := G) x
    rcases idx_cases hj with h | h | h
    · subst h; rw [pv_zero]; linarith
    · rw [pv_bet h, zero_div]; have := hb.nonneg (Finset.mem_Icc.1 h).2; nlinarith
    · subst h; rw [pv_top]; linarith
  rcases le_or_gt t (b 1 + 2) with ht' | ht'
  · exact hmin ⟨ht, ht'⟩
  refine le_trans (hmin ⟨by linarith, le_rfl⟩) (integral_mono (integrable_Uint hb _)
    (integrable_Uint hb t) fun x => ?_)
  refine Uint_le_of fun j hj => ?_
  rcases idx_cases hj with h | h | h
  · subst h; rw [pv_zero]; exact le_trans (by rw [pv_zero]) (pv_le_Uint (G := G) (k := k) (b := b) (t := t) (j := 0) (by simp) x)
  · rw [pv_shift hb (b 1 + 2) t j x]
    have := sl_nonneg hb (Finset.mem_Icc.1 h).2
    have := pv_le_Uint (G := G) (k := k) (b := b) (t := t) hj x
    nlinarith
  · subst h
    rw [pv_top]
    have := mG_le_two (G := G) x
    have := pv_le_Uint (G := G) (k := k) (b := b) (t := t) (j := 0) (by simp) x
    rw [pv_zero] at this
    linarith

lemma deriv_right_nonneg {f : ℝ → ℝ} {a d : ℝ} (hmin : ∀ t, f a ≤ f t)
    (hd : HasDerivWithinAt f d (Ici a) a) : 0 ≤ d := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmin t)) (by linarith [show a < t from ht])

lemma deriv_left_nonpos {f : ℝ → ℝ} {a d : ℝ} (hmin : ∀ t, f a ≤ f t)
    (hd : HasDerivWithinAt f d (Iic a) a) : d ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin t)) (by linarith [show t < a from ht])

lemma exists_rho {R L : ℝ} (hR : 0 ≤ R) (hL : L ≤ 0) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, ρ * R + (1 - ρ) * L = 0 := by
  rcases eq_or_lt_of_le (show L ≤ R by linarith) with h | h
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by subst h; linarith⟩
  · refine ⟨-L / (R - L), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · have : R - L ≠ 0 := by linarith
      field_simp; ring

/-! ### Integrals of the indicators -/

lemma integrable_ind (σ lam : ℝ) (j : ℕ) : Integrable (ind G k b σ lam j) F :=
  integrable_of_bdd (measurable_ind σ lam j) 1 fun x => by
    rw [abs_of_nonneg (ind_nonneg σ lam j x)]; exact ind_le_one σ lam j x

lemma integral_ind (σ lam : ℝ) (j : ℕ) :
    ∫ x, ind G k b σ lam j x ∂F = F.real {x | Lex G k b σ lam j x} :=
  integral_indicator_one (measurableSet_lex σ lam j)

lemma integral_sD (σ lam : ℝ) :
    ∫ x, sD G k b σ lam x ∂F = ∑ i ∈ Finset.Icc 1 k, sl k b i * F.real {x | Lex G k b σ lam i x} +
      sl k b (k + 1) * F.real {x | Lex G k b σ lam (k + 1) x} := by
  unfold sD
  rw [integral_add (integrable_finsetSum _ fun i _ => (integrable_ind σ lam i).const_mul _)
    ((integrable_ind σ lam (k + 1)).const_mul _), integral_finsetSum _ fun i _ =>
      (integrable_ind σ lam i).const_mul _, integral_const_mul, integral_ind]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_ind]

/-! ### A sufficient condition for a guarantee -/

lemma delta_ge_kapR {lam : ℝ} {i : ℕ} (hbi : 0 ≤ b i) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : ℝ} (hx : G {x} = 0) :
    ub G b lam i x + (∫ y, g y ∂G - lam / (b i + 2)) * kapR G b lam i x ≤
      Delta G (b i) g x := by
  obtain ⟨h1, h2⟩ := Delta_ge (G := G) hbi hgm hg hx
  have hm : mG G x = 2 * sG G x := mG_eq_of_noAtom hx
  have hpos : 0 < b i + 2 := by linarith
  set C := ∫ y, g y ∂G
  set Cs := lam / (b i + 2) with hCs
  have hlam : lam = (b i + 2) * Cs := by rw [hCs]; field_simp
  unfold ub kapR
  rw [← hCs, hm] at *
  split_ifs with h
  · rw [max_eq_right (by rw [hlam]; nlinarith)]; nlinarith
  · rw [max_eq_left (by rw [hlam]; push_neg at h; nlinarith)]; rw [hlam]; nlinarith

lemma delta_ge_kapL {lam : ℝ} {i : ℕ} (hbi : 0 ≤ b i) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : ℝ} (hx : G {x} = 0) :
    ub G b lam i x + (∫ y, g y ∂G - lam / (b i + 2)) * kapL G b lam i x ≤
      Delta G (b i) g x := by
  obtain ⟨h1, h2⟩ := Delta_ge (G := G) hbi hgm hg hx
  have hm : mG G x = 2 * sG G x := mG_eq_of_noAtom hx
  have hpos : 0 < b i + 2 := by linarith
  set C := ∫ y, g y ∂G
  set Cs := lam / (b i + 2) with hCs
  have hlam : lam = (b i + 2) * Cs := by rw [hCs]; field_simp
  unfold ub kapL
  rw [← hCs, hm] at *
  split_ifs with h
  · rw [max_eq_right (by rw [hlam]; nlinarith)]; nlinarith
  · rw [max_eq_left (by rw [hlam]; push_neg at h; nlinarith)]; rw [hlam]; nlinarith

lemma measurable_kapR (lam : ℝ) (i : ℕ) : Measurable (kapR G b lam i) :=
  Measurable.ite (measurableSet_le measurable_mG measurable_const) measurable_const measurable_const

lemma measurable_kapL (lam : ℝ) (i : ℕ) : Measurable (kapL G b lam i) :=
  Measurable.ite (measurableSet_lt measurable_mG measurable_const) measurable_const measurable_const

/-- **The sufficient condition.**  Let `β` be a strategy of the first player that is a best reply
to `γ^λ` pointwise (`∑_i β_i u_i = Ũ`'s integrand) and satisfies, for every bet `b_i`, the
indifference conditions of the second player at `C_i* = λ/(b_i+2)`:
`b_i ∫_{m ≤ 2C_i*} β_i - (b_i+2) ∫_{m > 2C_i*} β_i ≥ 0` (`kapR`) and
`b_i ∫_{m < 2C_i*} β_i - (b_i+2) ∫_{m ≥ 2C_i*} β_i ≤ 0` (`kapL`).  Then, with `Pr(X = Y) = 0`, `β`
wins at least `W₀ + Ũ(λ)` against every strategy of the second player. -/
theorem guarantee_of_cond (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    {lam : ℝ} {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 k β)
    (hbest : ∀ x, ∑ i ∈ Finset.Icc 1 k, β i x * ub G b lam i x = Uint G k b lam x)
    (hR : ∀ i ∈ Finset.Icc 1 k, 0 ≤ ∫ x, β i x * kapR G b lam i x ∂F)
    (hL : ∀ i ∈ Finset.Icc 1 k, ∫ x, β i x * kapL G b lam i x ∂F ≤ 0)
    {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 k γ) :
    W0 F G + Ut F G k b lam ≤ W F G k b β γ := by
  classical
  rw [W_eq hβ hγ]
  refine add_le_add le_rfl ?_
  set C : ℕ → ℝ := fun i => ∫ y, γ i y ∂G with hC
  set Cs : ℕ → ℝ := fun i => lam / (b i + 2) with hCs
  set κ : ℕ → ℝ → ℝ := fun i x => if Cs i ≤ C i then kapR G b lam i x else kapL G b lam i x
    with hκ
  have hβ1 : ∀ i ∈ Finset.Icc 1 k, ∀ x, β i x ≤ 1 := fun i hi x =>
    le_trans (Finset.single_le_sum (fun l hl => (hβ.2 x).1 l hl) hi) (hβ.2 x).2
  have hint_bk : ∀ i ∈ Finset.Icc 1 k, Integrable (fun x => β i x * κ i x) F := by
    intro i hi
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hκm : Measurable (κ i) := by
      simp only [hκ]; split_ifs
      · exact measurable_kapR lam i
      · exact measurable_kapL lam i
    refine integrable_of_bdd ((hβ.1 i hi).mul hκm) (b i + 2) fun x => ?_
    have hκb : |κ i x| ≤ b i + 2 := by
      simp only [hκ, kapR, kapL]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [abs_mul, abs_of_nonneg ((hβ.2 x).1 i hi)]
    calc β i x * |κ i x| ≤ 1 * (b i + 2) :=
          mul_le_mul (hβ1 i hi x) hκb (abs_nonneg _) zero_le_one
      _ = b i + 2 := one_mul _
  have hterm : ∀ i ∈ Finset.Icc 1 k, 0 ≤ (C i - Cs i) * ∫ x, β i x * κ i x ∂F := by
    intro i hi
    by_cases h : Cs i ≤ C i
    · simp only [hκ, if_pos h]; exact mul_nonneg (by linarith) (hR i hi)
    · simp only [hκ, if_neg h]
      exact mul_nonneg_of_nonpos_of_nonpos (by push_neg at h; linarith) (hL i hi)
  set T : ℝ → ℝ := fun x => Uint G k b lam x + ∑ i ∈ Finset.Icc 1 k, (C i - Cs i) * (β i x * κ i x)
    with hT
  have hTint : Integrable T F := (integrable_Uint hb lam).add
    (integrable_finsetSum _ fun i hi => (hint_bk i hi).const_mul _)
  have hTeq : ∫ x, T x ∂F = Ut F G k b lam +
      ∑ i ∈ Finset.Icc 1 k, (C i - Cs i) * ∫ x, β i x * κ i x ∂F := by
    simp only [hT]
    rw [integral_add (integrable_Uint hb lam)
      (integrable_finsetSum _ fun i hi => (hint_bk i hi).const_mul _),
      integral_finsetSum _ fun i hi => (hint_bk i hi).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hle : Ut F G k b lam ≤ ∫ x, T x ∂F := by
    rw [hTeq]; linarith [Finset.sum_nonneg hterm]
  refine hle.trans (integral_mono_ae hTint ?_ ?_)
  · refine integrable_of_bdd (Finset.measurable_sum _ fun i hi =>
      (hβ.1 i hi).mul (measurable_Delta (hγ i hi).1)) (∑ i ∈ Finset.Icc 1 k, (4 + |b i|))
      fun x => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg ((hβ.2 x).1 i hi)]
    have := abs_Delta_le (G := G) (bi := b i) (hγ i hi).2 x
    nlinarith [abs_nonneg (Delta G (b i) (γ i) x), (hβ.2 x).1 i hi, hβ1 i hi x]
  · filter_upwards [ae_noAtom hties] with x hx
    simp only [hT]
    rw [← hbest x, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hpt : ub G b lam i x + (C i - Cs i) * κ i x ≤ Delta G (b i) (γ i) x := by
      simp only [hκ]
      split_ifs
      · exact delta_ge_kapR hbi (hγ i hi).1 (hγ i hi).2 hx
      · exact delta_ge_kapL hbi (hγ i hi).1 (hγ i hi).2 hx
    have := mul_le_mul_of_nonneg_left hpt ((hβ.2 x).1 i hi)
    calc β i x * ub G b lam i x + (C i - Cs i) * (β i x * κ i x)
        = β i x * (ub G b lam i x + (C i - Cs i) * κ i x) := by ring
      _ ≤ _ := this

/-! ### The construction of `β*` -/

lemma act_sum (hb : IsBets k b) {σ lam x : ℝ} (hσ : σ ≠ 0) {J : ℕ}
    (hJ : J ∈ Finset.range (k + 2)) (hLJ : Lex G k b σ lam J x) (w g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 k, (ind G k b σ lam i x + w i * ind G k b σ lam (k + 1) x) * g i =
      (if J ∈ Finset.Icc 1 k then g J else 0) +
        (if k + 1 = J then 1 else 0) * ∑ i ∈ Finset.Icc 1 k, w i * g i := by
  have e : ∀ i, (ind G k b σ lam i x + w i * ind G k b σ lam (k + 1) x) * g i =
      g i * ind G k b σ lam i x + ind G k b σ lam (k + 1) x * (w i * g i) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ind hb hσ hJ hLJ, ind_top hb hσ hJ hLJ]

/-- Each side (`J⁺` or `J⁻`) is a best reply to `γ^λ`. -/
lemma side_best (hb : IsBets k b) {σ : ℝ} (hσ : σ ≠ 0) (lam x : ℝ) {w : ℕ → ℝ}
    (hw1 : ∑ i ∈ Finset.Icc 1 k, w i = 1) :
    ∑ i ∈ Finset.Icc 1 k, (ind G k b σ lam i x + w i * ind G k b σ lam (k + 1) x) *
      ub G b lam i x = Uint G k b lam x := by
  obtain ⟨J, hJ, hLJ⟩ := exists_lex (G := G) (k := k) (b := b) σ lam x
  rw [act_sum hb hσ hJ hLJ]
  have hU := Uint_eq_of_active hJ fun l hl => (hLJ l hl).1
  rcases idx_cases hJ with h | h | h
  · subst h
    rw [if_neg (by simp), if_neg (by omega), hU, pv_zero]; ring
  · rw [if_pos h, if_neg (by have := Finset.mem_Icc.1 h; omega), hU, pv_bet h]
    have h1 := (hLJ (k + 1) (by simp)).1
    rw [pv_top, pv_bet h] at h1
    unfold ub; rw [max_eq_right h1]; ring
  · subst h
    rw [if_neg (by simp), if_pos rfl, hU, pv_top]
    have hub : ∀ i ∈ Finset.Icc 1 k, ub G b lam i x = mG G x - lam := by
      intro i hi
      have h1 := (hLJ i (by rw [Finset.mem_range]; have := Finset.mem_Icc.1 hi; omega)).1
      rw [pv_top, pv_bet hi] at h1
      unfold ub; rw [max_eq_left h1]
    rw [Finset.sum_congr rfl fun i hi => by rw [hub i hi], ← Finset.sum_mul, hw1]; ring

lemma side_sum (hb : IsBets k b) {σ : ℝ} (hσ : σ ≠ 0) (lam x : ℝ) {w : ℕ → ℝ}
    (hw1 : ∑ i ∈ Finset.Icc 1 k, w i = 1) :
    ∑ i ∈ Finset.Icc 1 k, (ind G k b σ lam i x + w i * ind G k b σ lam (k + 1) x) ≤ 1 := by
  obtain ⟨J, hJ, hLJ⟩ := exists_lex (G := G) (k := k) (b := b) σ lam x
  have := act_sum hb hσ hJ hLJ w (fun _ => 1)
  simp only [mul_one] at this
  rw [this, hw1]
  rcases idx_cases hJ with h | h | h
  · subst h; rw [if_neg (by simp), if_neg (by omega)]; norm_num
  · rw [if_pos h, if_neg (by have := Finset.mem_Icc.1 h; omega)]; norm_num
  · subst h; rw [if_neg (by simp), if_pos rfl]; norm_num

/-- Hands that bet `b_i` for value have `m ≤ 2 C_i*`. -/
lemma lex_bet_side (hb : IsBets k b) {σ lam x : ℝ} {i : ℕ} (hi : i ∈ Finset.Icc 1 k)
    (h : Lex G k b σ lam i x) : mG G x ≤ 2 * (lam / (b i + 2)) := by
  have h1 := (h (k + 1) (by simp)).1
  rw [pv_top, pv_bet hi] at h1
  have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
  have hpos : 0 < b i + 2 := by linarith
  set Cs := lam / (b i + 2) with hCs
  have hlam : lam = (b i + 2) * Cs := by rw [hCs]; field_simp
  rw [hlam] at h1
  nlinarith

/-- Bluffing hands have `m ≥ λ ≥ 2 C_i*`. -/
lemma lex_bluff_side (hb : IsBets k b) {σ lam x : ℝ} (hlam : 0 ≤ lam) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 k) (h : Lex G k b σ lam (k + 1) x) :
    2 * (lam / (b i + 2)) ≤ mG G x := by
  have h1 := (h 0 (by simp)).1
  rw [pv_top, pv_zero] at h1
  have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
  have hpos : 0 < b i + 2 := by linarith
  have : 2 * (lam / (b i + 2)) ≤ lam := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]; nlinarith
  linarith

lemma F1 (hb : IsBets k b) (σ lam x : ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    ind G k b σ lam i x * kapR G b lam i x = b i * ind G k b σ lam i x := by
  by_cases h : Lex G k b σ lam i x
  · rw [ind_of_lex h]; unfold kapR; rw [if_pos (lex_bet_side hb hi h)]; ring
  · rw [ind_of_not_lex h]; ring

lemma F2 (hb : IsBets k b) (σ lam x : ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    -(b i + 2) * ind G k b σ lam (k + 1) x ≤ ind G k b σ lam (k + 1) x * kapR G b lam i x := by
  have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
  have hk : -(b i + 2) ≤ kapR G b lam i x := by unfold kapR; split_ifs <;> linarith
  have := ind_nonneg (G := G) (k := k) (b := b) σ lam (k + 1) x
  nlinarith

lemma F3 (hb : IsBets k b) (σ lam x : ℝ) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    ind G k b σ lam i x * kapL G b lam i x ≤ b i * ind G k b σ lam i x := by
  have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
  have hk : kapL G b lam i x ≤ b i := by unfold kapL; split_ifs <;> linarith
  have := ind_nonneg (G := G) (k := k) (b := b) σ lam i x
  nlinarith

lemma F4 (hb : IsBets k b) (σ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 k) :
    ind G k b σ lam (k + 1) x * kapL G b lam i x = -(b i + 2) * ind G k b σ lam (k + 1) x := by
  by_cases h : Lex G k b σ lam (k + 1) x
  · rw [ind_of_lex h]; unfold kapL
    rw [if_neg (not_lt.2 (lex_bluff_side hb hlam hi h))]; ring
  · rw [ind_of_not_lex h]; ring

lemma integral_comb4 (a1 a2 a3 a4 : ℝ) {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Integrable f1 F)
    (h2 : Integrable f2 F) (h3 : Integrable f3 F) (h4 : Integrable f4 F) :
    ∫ x, (a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x) ∂F =
      a1 * ∫ x, f1 x ∂F + a2 * ∫ x, f2 x ∂F + a3 * ∫ x, f3 x ∂F + a4 * ∫ x, f4 x ∂F := by
  have i12 : Integrable (fun x => a1 * f1 x + a2 * f2 x) F := (h1.const_mul a1).add (h2.const_mul a2)
  have i123 : Integrable (fun x => a1 * f1 x + a2 * f2 x + a3 * f3 x) F := i12.add (h3.const_mul a3)
  rw [integral_add i123 (h4.const_mul a4), integral_add i12 (h3.const_mul a3),
    integral_add (h1.const_mul a1) (h2.const_mul a2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **Existence of `β*`.**  Let `Pr(X = Y) = 0` and let `λ*` minimise `Ũ` on `[0, b_1 + 2]`.  Then
there is a strategy `β*` of the first player that is a best reply to `γ^{λ*}` at every hand
(`∑_i β*_i u_i = Ũ`'s integrand), satisfies the second player's indifference conditions for every
bet at once, and wins at least `W₀ + Ũ(λ*)` against every strategy of the second player. -/
theorem exists_beta_star (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {lam : ℝ} (hls : lam ∈ Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Icc 0 (b 1 + 2)) lam) :
    ∃ β, IsStrat1 k β ∧ (∀ x, ∑ i ∈ Finset.Icc 1 k, β i x * ub G b lam i x = Uint G k b lam x) ∧
      (∀ i ∈ Finset.Icc 1 k, 0 ≤ ∫ x, β i x * kapR G b lam i x ∂F) ∧
      (∀ i ∈ Finset.Icc 1 k, ∫ x, β i x * kapL G b lam i x ∂F ≤ 0) ∧
      ∀ γ, IsStrat2 k γ → W0 F G + Ut F G k b lam ≤ W F G k b β γ := by
  classical
  have hglob := Ut_global_min (F := F) hb hk hmin
  have hR := deriv_right_nonneg hglob (Ut_hasDerivWithinAt_right (F := F) hb lam)
  have hL := deriv_left_nonpos hglob (Ut_hasDerivWithinAt_left (F := F) hb lam)
  rw [integral_sD] at hR hL
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ⟩ := exists_rho hR hL
  rw [sl_top] at hρ
  -- value and bluff masses
  set Ap : ℕ → ℝ := fun j => F.real {x | Lex G k b 1 lam j x} with hAp
  set Am : ℕ → ℝ := fun j => F.real {x | Lex G k b (-1) lam j x} with hAm
  set Ai : ℕ → ℝ := fun i => ρ * Ap i + (1 - ρ) * Am i with hAi
  set Bl : ℝ := ρ * Ap (k + 1) + (1 - ρ) * Am (k + 1) with hBl
  have hAi0 : ∀ i, 0 ≤ Ai i := fun i => by
    have h1 : 0 ≤ Ap i := measureReal_nonneg
    have h2 : 0 ≤ Am i := measureReal_nonneg
    simp only [hAi]; nlinarith
  have hBleq : Bl = ∑ i ∈ Finset.Icc 1 k, sl k b i * Ai i := by
    have e : ∑ i ∈ Finset.Icc 1 k, sl k b i * Ai i =
        ρ * ∑ i ∈ Finset.Icc 1 k, sl k b i * Ap i + (1 - ρ) * ∑ i ∈ Finset.Icc 1 k, sl k b i * Am i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hAi]; ring
    rw [e]; simp only [hBl, hAp, hAm] at hρ ⊢; linarith
  have hslAi0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ sl k b i * Ai i := fun i hi =>
    mul_nonneg (sl_pos hb hi).le (hAi0 i)
  have hBl0 : 0 ≤ Bl := hBleq ▸ Finset.sum_nonneg hslAi0
  -- the bluff weights
  set w : ℕ → ℝ := fun i => if Bl = 0 then (if i = k then 1 else 0) else sl k b i * Ai i / Bl
    with hw
  have hkmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hk, le_rfl⟩
  have hw0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i := by
    intro i hi
    simp only [hw]; split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hslAi0 i hi) hBl0
  have hw1 : ∑ i ∈ Finset.Icc 1 k, w i = 1 := by
    by_cases hB : Bl = 0
    · simp only [hw, if_pos hB]; rw [Finset.sum_ite_eq', if_pos hkmem]
    · simp only [hw, if_neg hB]; rw [← Finset.sum_div, ← hBleq, div_self hB]
  have hwBl : ∀ i ∈ Finset.Icc 1 k, w i * Bl = sl k b i * Ai i := by
    intro i hi
    by_cases hB : Bl = 0
    · rw [hB, mul_zero]
      exact ((Finset.sum_eq_zero_iff_of_nonneg hslAi0).1 (hBleq ▸ hB) i hi).symm
    · simp only [hw, if_neg hB]; field_simp
  -- the strategy
  set β : ℕ → ℝ → ℝ := betaS G k b lam ρ w with hβdef
  have hsplit : ∀ (g : ℕ → ℝ) x, ∑ i ∈ Finset.Icc 1 k, β i x * g i =
      ρ * ∑ i ∈ Finset.Icc 1 k, (ind G k b 1 lam i x + w i * ind G k b 1 lam (k + 1) x) * g i +
      (1 - ρ) * ∑ i ∈ Finset.Icc 1 k,
        (ind G k b (-1) lam i x + w i * ind G k b (-1) lam (k + 1) x) * g i := by
    intro g x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hβdef]; unfold betaS; ring
  have hβ : IsStrat1 k β := by
    refine ⟨fun i _ => ?_, fun x => ⟨fun i hi => ?_, ?_⟩⟩
    · simp only [hβdef]
      exact (measurable_const.mul ((measurable_ind 1 lam i).add
        (measurable_const.mul (measurable_ind 1 lam (k + 1))))).add
        (measurable_const.mul ((measurable_ind (-1) lam i).add
          (measurable_const.mul (measurable_ind (-1) lam (k + 1)))))
    · simp only [hβdef, betaS]
      have := ind_nonneg (G := G) (k := k) (b := b) 1 lam i x
      have := ind_nonneg (G := G) (k := k) (b := b) 1 lam (k + 1) x
      have := ind_nonneg (G := G) (k := k) (b := b) (-1) lam i x
      have := ind_nonneg (G := G) (k := k) (b := b) (-1) lam (k + 1) x
      have := hw0 i hi
      have h1ρ : 0 ≤ 1 - ρ := by linarith
      positivity
    · have := hsplit (fun _ => 1) x
      simp only [mul_one] at this
      rw [this]
      have e1 := side_sum (G := G) hb one_ne_zero lam x hw1
      have e2 := side_sum (G := G) hb (show (-1 : ℝ) ≠ 0 by norm_num) lam x hw1
      nlinarith
  have hbest : ∀ x, ∑ i ∈ Finset.Icc 1 k, β i x * ub G b lam i x = Uint G k b lam x := by
    intro x
    rw [hsplit, side_best hb one_ne_zero lam x hw1,
      side_best hb (show (-1 : ℝ) ≠ 0 by norm_num) lam x hw1]; ring
  -- the indifference conditions
  have hQ : ∀ i ∈ Finset.Icc 1 k, ∫ x, (ρ * b i * ind G k b 1 lam i x +
      (-(ρ * (b i + 2) * w i)) * ind G k b 1 lam (k + 1) x +
      (1 - ρ) * b i * ind G k b (-1) lam i x +
      (-((1 - ρ) * (b i + 2) * w i)) * ind G k b (-1) lam (k + 1) x) ∂F = 0 := by
    intro i hi
    rw [integral_comb4 _ _ _ _ (integrable_ind 1 lam i) (integrable_ind 1 lam (k + 1))
      (integrable_ind (-1) lam i) (integrable_ind (-1) lam (k + 1)),
      integral_ind, integral_ind, integral_ind, integral_ind]
    have h1 := hwBl i hi
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hpos : 0 < b i + 2 := by linarith
    have hsl : (b i + 2) * sl k b i = b i := by rw [sl_bet hi]; field_simp
    simp only [hBl, hAi, hAp, hAm] at h1
    linear_combination (-(b i + 2)) * h1 - (ρ * F.real {x | Lex G k b 1 lam i x} +
      (1 - ρ) * F.real {x | Lex G k b (-1) lam i x}) * hsl
  have hint4 : ∀ i, Integrable (fun x => ρ * b i * ind G k b 1 lam i x +
      (-(ρ * (b i + 2) * w i)) * ind G k b 1 lam (k + 1) x +
      (1 - ρ) * b i * ind G k b (-1) lam i x +
      (-((1 - ρ) * (b i + 2) * w i)) * ind G k b (-1) lam (k + 1) x) F := fun i =>
    ((((integrable_ind 1 lam i).const_mul _).add ((integrable_ind 1 lam (k + 1)).const_mul _)).add
      ((integrable_ind (-1) lam i).const_mul _)).add ((integrable_ind (-1) lam (k + 1)).const_mul _)
  have hβm : ∀ i ∈ Finset.Icc 1 k, Measurable (β i) := hβ.1
  have hβ1 : ∀ i ∈ Finset.Icc 1 k, ∀ x, β i x ≤ 1 := fun i hi x =>
    le_trans (Finset.single_le_sum (fun l hl => (hβ.2 x).1 l hl) hi) (hβ.2 x).2
  have hintk : ∀ i ∈ Finset.Icc 1 k, ∀ κ : ℝ → ℝ, Measurable κ → (∀ x, |κ x| ≤ b i + 2) →
      Integrable (fun x => β i x * κ x) F := by
    intro i hi κ hκm hκb
    refine integrable_of_bdd ((hβm i hi).mul hκm) (b i + 2) fun x => ?_
    rw [abs_mul, abs_of_nonneg ((hβ.2 x).1 i hi)]
    calc β i x * |κ x| ≤ 1 * (b i + 2) := mul_le_mul (hβ1 i hi x) (hκb x) (abs_nonneg _) zero_le_one
      _ = b i + 2 := one_mul _
  have hRi : ∀ i ∈ Finset.Icc 1 k, 0 ≤ ∫ x, β i x * kapR G b lam i x ∂F := by
    intro i hi
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    rw [← hQ i hi]
    refine integral_mono (hint4 i) (hintk i hi _ (measurable_kapR lam i) fun x => ?_) fun x => ?_
    · unfold kapR; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · have e : β i x * kapR G b lam i x = ρ * (ind G k b 1 lam i x * kapR G b lam i x) +
          ρ * w i * (ind G k b 1 lam (k + 1) x * kapR G b lam i x) +
          (1 - ρ) * (ind G k b (-1) lam i x * kapR G b lam i x) +
          (1 - ρ) * w i * (ind G k b (-1) lam (k + 1) x * kapR G b lam i x) := by
        simp only [hβdef]; unfold betaS; ring
      simp only
      rw [e, F1 hb 1 lam x hi, F1 hb (-1) lam x hi]
      have h2 := mul_le_mul_of_nonneg_left (F2 (G := G) hb 1 lam x hi)
        (mul_nonneg hρ0 (hw0 i hi))
      have h3 := mul_le_mul_of_nonneg_left (F2 (G := G) hb (-1) lam x hi)
        (mul_nonneg (show 0 ≤ 1 - ρ by linarith) (hw0 i hi))
      linarith
  have hLi : ∀ i ∈ Finset.Icc 1 k, ∫ x, β i x * kapL G b lam i x ∂F ≤ 0 := by
    intro i hi
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    rw [← hQ i hi]
    refine integral_mono (hintk i hi _ (measurable_kapL lam i) fun x => ?_) (hint4 i) fun x => ?_
    · unfold kapL; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · have e : β i x * kapL G b lam i x = ρ * (ind G k b 1 lam i x * kapL G b lam i x) +
          ρ * w i * (ind G k b 1 lam (k + 1) x * kapL G b lam i x) +
          (1 - ρ) * (ind G k b (-1) lam i x * kapL G b lam i x) +
          (1 - ρ) * w i * (ind G k b (-1) lam (k + 1) x * kapL G b lam i x) := by
        simp only [hβdef]; unfold betaS; ring
      simp only
      rw [e, F4 hb 1 hls.1 x hi, F4 hb (-1) hls.1 x hi]
      have h2 := mul_le_mul_of_nonneg_left (F3 (G := G) hb 1 lam x hi) hρ0
      have h3 := mul_le_mul_of_nonneg_left (F3 (G := G) hb (-1) lam x hi)
        (show 0 ≤ 1 - ρ by linarith)
      linarith
  exact ⟨β, hβ, hbest, hRi, hLi, fun γ hγ => guarantee_of_cond hties hb hβ hbest hRi hLi hγ⟩


/-! ### Theorem `thm:bets` (a) without a minimax theorem -/

/-- **Theorem `thm:bets` (a), unconditionally.**  Let the hands be independent with
`Pr(X = Y) = 0`, and let `λ*` minimise `Ũ` on `[0, b_1 + 2]`.  Then `Ũ` is convex, and
`V = W₀ + Ũ(λ*)` is the value of the game, certified by strategies of both players: some strategy
`β*` of the first player wins at least `V` against every strategy of the second player; `γ^{λ*}`
exists, and every such strategy holds the first player to at most `V`; hence no strategy of the
first player guarantees more than `V` and no strategy of the second player concedes less than
`V`, and `γ^{λ*}` is optimal.  (This is `Bets.thm_bets_a_value` without its value hypothesis.) -/
theorem thm_bets_a_uncond (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {lamStar : ℝ} (hls : lamStar ∈ Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Icc 0 (b 1 + 2)) lamStar) :
    ConvexOn ℝ (Icc 0 (b 1 + 2)) (Ut F G k b) ∧
    (∃ β, IsStrat1 k β ∧ ∀ γ, IsStrat2 k γ → W0 F G + Ut F G k b lamStar ≤ W F G k b β γ) ∧
    (∃ γ, IsGammaLam G k b lamStar γ) ∧
    (∀ γ, IsGammaLam G k b lamStar γ → IsStrat2 k γ ∧
      ∀ β, IsStrat1 k β → W F G k b β γ ≤ W0 F G + Ut F G k b lamStar) ∧
    (∀ v, (∃ β, IsStrat1 k β ∧ ∀ γ, IsStrat2 k γ → v ≤ W F G k b β γ) →
      v ≤ W0 F G + Ut F G k b lamStar) ∧
    (∀ v, (∃ γ, IsStrat2 k γ ∧ ∀ β, IsStrat1 k β → W F G k b β γ ≤ v) →
      W0 F G + Ut F G k b lamStar ≤ v) := by
  obtain ⟨hconv, -, h⟩ := thm_bets_a (F := F) hties hb hk
  obtain ⟨⟨γs, hγs⟩, hup, -⟩ := h lamStar hls hmin
  obtain ⟨βs, hβs, -, -, -, hguar⟩ := exists_beta_star (F := F) hties hb hk hls hmin
  refine ⟨hconv, ⟨βs, hβs, hguar⟩, ⟨γs, hγs⟩, hup, fun v ⟨β, hβ, hv⟩ => ?_,
    fun v ⟨γ, hγ, hv⟩ => ?_⟩
  · exact le_trans (hv γs (hup γs hγs).1) ((hup γs hγs).2 β hβ)
  · exact le_trans (hguar γ hγ) (hv βs hβs)

/-- The hypotheses of `Bets.thm_bets_a_value` hold for `V = W₀ + Ũ(λ*)`; so its conclusion holds
without assuming the existence of a value. -/
theorem thm_bets_a_value_uncond (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0)
    (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ} (hls : lamStar ∈ Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Icc 0 (b 1 + 2)) lamStar) :
    (∃ β, IsStrat1 k β ∧ ∀ γ, IsStrat2 k γ → W0 F G + Ut F G k b lamStar ≤ W F G k b β γ) ∧
    (∃ γ, IsStrat2 k γ ∧ ∀ β, IsStrat1 k β → W F G k b β γ ≤ W0 F G + Ut F G k b lamStar) ∧
    ∀ γ, IsGammaLam G k b lamStar γ → ∀ β, IsStrat1 k β →
      W F G k b β γ ≤ W0 F G + Ut F G k b lamStar := by
  obtain ⟨-, h1, ⟨γs, hγs⟩, hup, -, -⟩ := thm_bets_a_uncond (F := F) hties hb hk hls hmin
  have hV2 : ∃ γ, IsStrat2 k γ ∧ ∀ β, IsStrat1 k β → W F G k b β γ ≤ W0 F G + Ut F G k b lamStar :=
    ⟨γs, (hup γs hγs).1, (hup γs hγs).2⟩
  exact ⟨h1, hV2, (thm_bets_a_value hties hb hk hls hmin _ h1 hV2).2⟩

end VNGeneral.BetsA
