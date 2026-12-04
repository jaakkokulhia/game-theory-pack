import KuhnLean.VNGeneral.BetsCommon

/-!
# Several bet sizes, independent hands: Theorem `thm:bets` (a)

The hands `X ~ F` and `Y ~ G` are independent, `F`, `G` probability measures on `ℝ`.  The first
player checks or bets one of `b 1 < ⋯ < b k` (`IsBets k b`, `b 0 = 0`); a strategy of the first player is a
family of measurable functions `β i : ℝ → ℝ` (`i ∈ [1, k]`) with `β i x ≥ 0` and
`∑_i β i x ≤ 1`.  A strategy of the second player is a family of measurable functions
`γ i : ℝ → [0, 1]`, the probability of a call of the bet `b i`.  The payoff `W` is the integral
over `F ⊗ G` of the first player's winnings.

Ties: Theorem `thm:bets` (a) assumes `Pr(X = Y) = 0`, i.e. `(F ⊗ G)(diagonal) = 0`.
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.Bets

/-! ### The game -/

/-- The sign function. -/
def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

/-- A strategy of the first player: measurable betting probabilities with total at most `1`. -/
def IsStrat1 (k : ℕ) (β : ℕ → ℝ → ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 k, Measurable (β i)) ∧
    ∀ x, (∀ i ∈ Finset.Icc 1 k, 0 ≤ β i x) ∧ ∑ i ∈ Finset.Icc 1 k, β i x ≤ 1

/-- A strategy of the second player: measurable calling probabilities in `[0, 1]`. -/
def IsStrat2 (k : ℕ) (γ : ℕ → ℝ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, Measurable (γ i) ∧ ∀ y, 0 ≤ γ i y ∧ γ i y ≤ 1

/-- A pure strategy: all probabilities are `0` or `1`. -/
def IsPure (k : ℕ) (f : ℕ → ℝ → ℝ) : Prop := ∀ i ∈ Finset.Icc 1 k, ∀ x, f i x = 0 ∨ f i x = 1

/-- The first player's expected winnings with the hands `x`, `y`. -/
def payoffK (k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 - ∑ i ∈ Finset.Icc 1 k, β i x) * sgn (x - y) +
    ∑ i ∈ Finset.Icc 1 k, β i x * ((1 - γ i y) + γ i y * ((1 + b i) * sgn (x - y)))

section Defs

variable (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ)

/-- The first player's expected winnings `W(β, γ)`. -/
def W (β γ : ℕ → ℝ → ℝ) : ℝ := ∫ p, payoffK k b β γ p.1 p.2 ∂(F.prod G)

/-- `W₀ = E sgn (X - Y)`. -/
def W0 : ℝ := ∫ p, sgn (p.1 - p.2) ∂(F.prod G)

/-- `s(x) = G((x, ∞))`. -/
def sG (x : ℝ) : ℝ := G.real (Ioi x)

/-- `m(x) = 2 s(x) + e(x)` with `e(x) = G({x})`. -/
def mG (x : ℝ) : ℝ := 2 * sG G x + G.real {x}

/-- What betting `bi` rather than checking changes the first player's winnings by, with the hands
`x`, `y`, when the second player calls with probability `gy`. -/
def betDiff (bi gy x y : ℝ) : ℝ := (1 - gy) + gy * ((1 + bi) * sgn (x - y)) - sgn (x - y)

/-- `Δ^{(i)}_γ(x)`: what betting `bi` rather than checking with the hand `x` gains on average
against the calling probabilities `g`. -/
def Delta (bi : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, betDiff bi (g y) x y ∂G

/-- The integrand of `Ũ`: `max{0, m(x) - λ, max_i b_i (λ/(b_i+2) - m(x))}`. -/
def Uint (lam x : ℝ) : ℝ :=
  bestOf (max 0 (mG G x - lam)) (fun i => b i * (lam / (b i + 2) - mG G x)) k

/-- `Ũ(λ) = ∫ max{0, m(x) - λ, max_i b_i (λ/(b_i+2) - m(x))} dF(x)`. -/
def Ut (lam : ℝ) : ℝ := ∫ x, Uint G k b lam x ∂F

/-- `g` calls with the best hands of total probability `C`: it is a measurable strategy, it calls
with certainty with every hand above a hand that calls with positive probability, and
`∫ g dG = C`.  (This is the strategy `γ_C` of the paper, up to its description by a level.) -/
def IsTopCall (g : ℝ → ℝ) (C : ℝ) : Prop :=
  Measurable g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ y y', y < y' → 0 < g y → g y' = 1) ∧
    ∫ y, g y ∂G = C

/-- `γ^λ`: the second player calls the bet `b_i` with the best hands of total probability `min(1, λ/(b_i+2))`. -/
def IsGammaLam (lam : ℝ) (γ : ℕ → ℝ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, IsTopCall G (γ i) (min 1 (lam / (b i + 2)))

end Defs

/-! ### Basic facts -/

lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma sgn_cases (t : ℝ) : (0 < t ∧ sgn t = 1) ∨ (t < 0 ∧ sgn t = -1) ∨ (t = 0 ∧ sgn t = 0) := by
  unfold sgn
  rcases lt_trichotomy t 0 with h | h | h
  · right; left; simp [h, not_lt.2 h.le]
  · right; right; simp [h]
  · left; simp [h]

lemma abs_sgn_le (t : ℝ) : |sgn t| ≤ 1 := by
  rcases sgn_cases t with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (M : ℝ) (h : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact h x)

lemma abs_betDiff_le {bi gy : ℝ} (hg0 : 0 ≤ gy) (hg1 : gy ≤ 1) (x y : ℝ) :
    |betDiff bi gy x y| ≤ 4 + |bi| := by
  unfold betDiff
  have h1 := le_abs_self bi
  have h2 := neg_abs_le bi
  have h3 : 0 ≤ |bi| := abs_nonneg bi
  rcases sgn_cases (x - y) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rw [abs_le] <;>
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg1 h3, mul_nonneg hg0 h3]

lemma measurable_betDiff {bi : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => betDiff bi (g p.2) p.1 p.2 := by
  unfold betDiff
  have hs : Measurable fun p : ℝ × ℝ => sgn (p.1 - p.2) :=
    measurable_sgn.comp (measurable_fst.sub measurable_snd)
  have hg2 : Measurable fun p : ℝ × ℝ => g p.2 := hg.comp measurable_snd
  exact ((measurable_const.sub hg2).add (hg2.mul (measurable_const.mul hs))).sub hs

lemma payoffK_eq (k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℝ → ℝ) (x y : ℝ) :
    payoffK k b β γ x y - sgn (x - y) =
      ∑ i ∈ Finset.Icc 1 k, β i x * betDiff (b i) (γ i y) x y := by
  unfold payoffK betDiff
  have : ∑ i ∈ Finset.Icc 1 k, β i x * ((1 - γ i y) + γ i y * ((1 + b i) * sgn (x - y))
      - sgn (x - y)) = ∑ i ∈ Finset.Icc 1 k, β i x * ((1 - γ i y) + γ i y * ((1 + b i) *
        sgn (x - y))) - (∑ i ∈ Finset.Icc 1 k, β i x) * sgn (x - y) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

section Prob

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {k : ℕ}
  {b : ℕ → ℝ}

lemma measurable_Delta {bi : ℝ} {g : ℝ → ℝ} (hg : Measurable g) : Measurable (Delta G bi g) :=
  (MeasureTheory.StronglyMeasurable.integral_prod_right'
    (measurable_betDiff (bi := bi) hg).stronglyMeasurable).measurable

lemma abs_Delta_le {bi : ℝ} {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (x : ℝ) :
    |Delta G bi g x| ≤ 4 + |bi| := by
  have := norm_integral_le_of_norm_le_const (μ := G) (C := 4 + |bi|)
    (f := fun y => betDiff bi (g y) x y)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_betDiff_le (hg y).1 (hg y).2 x y)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
  exact this

/-- Lemma `lem:comparisons` (c) for several bets: `W(β, γ) = W₀ + ∫ ∑_i β_i Δ^{(i)}_{γ_i} dF`. -/
lemma W_eq {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 k β) (hγ : IsStrat2 k γ) :
    W F G k b β γ = W0 F G + ∫ x, ∑ i ∈ Finset.Icc 1 k, β i x * Delta G (b i) (γ i) x ∂F := by
  have hs : Measurable fun p : ℝ × ℝ => sgn (p.1 - p.2) :=
    measurable_sgn.comp (measurable_fst.sub measurable_snd)
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      Measurable fun p : ℝ × ℝ => β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 := fun i hi =>
    ((hβ.1 i hi).comp measurable_fst).mul (measurable_betDiff (hγ i hi).1)
  have hdiff : Measurable fun p : ℝ × ℝ =>
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 :=
    Finset.measurable_sum _ hterm
  set M : ℝ := ∑ i ∈ Finset.Icc 1 k, (4 + |b i|)
  have hbound : ∀ p : ℝ × ℝ,
      |∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2| ≤ M := by
    intro p
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    have hβ0 := (hβ.2 p.1).1 i hi
    have hβ1 : β i p.1 ≤ 1 := le_trans (Finset.single_le_sum (fun l hl => (hβ.2 p.1).1 l hl) hi)
      (hβ.2 p.1).2
    rw [abs_of_nonneg hβ0]
    have := abs_betDiff_le (bi := b i) ((hγ i hi).2 p.2).1 ((hγ i hi).2 p.2).2 p.1 p.2
    nlinarith [abs_nonneg (betDiff (b i) (γ i p.2) p.1 p.2)]
  have hint_diff : Integrable (fun p : ℝ × ℝ =>
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2) (F.prod G) :=
    integrable_of_bdd hdiff M hbound
  have hint_s : Integrable (fun p : ℝ × ℝ => sgn (p.1 - p.2)) (F.prod G) :=
    integrable_of_bdd hs 1 fun p => abs_sgn_le _
  have hpay : (fun p : ℝ × ℝ => payoffK k b β γ p.1 p.2) = fun p =>
      sgn (p.1 - p.2) + ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 := by
    funext p; have := payoffK_eq k b β γ p.1 p.2; linarith
  unfold W W0
  rw [hpay, integral_add hint_s hint_diff, integral_prod _ hint_diff]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; rfl
  · intro i hi
    refine (integrable_of_bdd (((measurable_betDiff (bi := b i) (hγ i hi).1).comp
      (measurable_const.prodMk measurable_id)).const_mul (β i x)) (|β i x| * (4 + |b i|))
      fun y => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_betDiff_le ((hγ i hi).2 y).1 ((hγ i hi).2 y).2 x y)
      (abs_nonneg _)

/-- `∫ g dG = ∫_{(-∞,x)} g dG + ∫_{(x,∞)} g dG` when `x` is not an atom of `G`. -/
lemma integral_split {g : ℝ → ℝ} (hg : Integrable g G) {x : ℝ} (hx : G {x} = 0) :
    ∫ y, g y ∂G = ∫ y in Iio x, g y ∂G + ∫ y in Ioi x, g y ∂G := by
  have h : ∀ y, g y = (Iio x).indicator g y + (Ioi x).indicator g y + ({x} : Set ℝ).indicator g y := by
    intro y
    rcases lt_trichotomy y x with h | h | h
    · simp [indicator, h, h.ne, not_lt.2 h.le]
    · simp [indicator, h]
    · simp [indicator, h, h.ne', not_lt.2 h.le]
  rw [integral_congr_ae (ae_of_all _ h), integral_add, integral_add, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioi, integral_indicator (measurableSet_singleton x),
    setIntegral_measure_zero _ hx, add_zero]
  · exact hg.indicator measurableSet_Iio
  · exact hg.indicator measurableSet_Ioi
  · exact (hg.indicator measurableSet_Iio).add (hg.indicator measurableSet_Ioi)
  · exact hg.indicator (measurableSet_singleton x)

lemma integrable_strat {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    Integrable g G :=
  integrable_of_bdd hgm 1 fun y => by rw [abs_le]; constructor <;> linarith [hg y]

/-- Lemma `lem:comparisons` (a) at a hand `x` that is not an atom of `G`:
`Δ = 2 s(x) + b Γ((-∞, x)) - (b+2) Γ((x, ∞))`. -/
lemma Delta_eq {bi : ℝ} {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : ℝ}
    (hx : G {x} = 0) :
    Delta G bi g x = 2 * sG G x + bi * ∫ y in Iio x, g y ∂G - (bi + 2) * ∫ y in Ioi x, g y ∂G := by
  have hgi := integrable_strat (G := G) hgm hg
  have h : ∀ y, betDiff bi (g y) x y = (Iio x).indicator (fun y => bi * g y) y +
      (Ioi x).indicator (fun y => 2 - (bi + 2) * g y) y +
      ({x} : Set ℝ).indicator (fun y => 1 - g y) y := by
    intro y
    unfold betDiff
    rcases lt_trichotomy y x with h | h | h
    · have : sgn (x - y) = 1 := by unfold sgn; simp [sub_pos.2 h]
      simp [indicator, h, h.ne, not_lt.2 h.le, this]; ring
    · subst h; simp [indicator, sgn]
    · have : sgn (x - y) = -1 := by
        unfold sgn; simp [sub_neg.2 h, not_lt.2 (sub_nonpos.2 h.le)]
      simp [indicator, h, h.ne', not_lt.2 h.le, this]; ring
  have i1 : Integrable (fun y => bi * g y) G := hgi.const_mul bi
  have i2 : Integrable (fun y => 2 - (bi + 2) * g y) G := (integrable_const 2).sub (hgi.const_mul _)
  have i3 : Integrable (fun y => 1 - g y) G := (integrable_const 1).sub hgi
  unfold Delta
  rw [integral_congr_ae (ae_of_all _ h), integral_add, integral_add,
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
    integral_indicator (measurableSet_singleton x), setIntegral_measure_zero _ hx, add_zero,
    integral_const_mul, integral_sub, setIntegral_const, integral_const_mul]
  · unfold sG; simp only [smul_eq_mul]; ring
  · exact integrable_const _
  · exact (hgi.const_mul _).integrableOn
  · exact i1.indicator measurableSet_Iio
  · exact i2.indicator measurableSet_Ioi
  · exact (i1.indicator measurableSet_Iio).add (i2.indicator measurableSet_Ioi)
  · exact i3.indicator (measurableSet_singleton x)

lemma setIntegral_strat_bounds {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (s : Set ℝ) (hs : MeasurableSet s) :
    0 ≤ ∫ y in s, g y ∂G ∧ ∫ y in s, g y ∂G ≤ G.real s := by
  have hgi := integrable_strat (G := G) hgm hg
  refine ⟨setIntegral_nonneg hs fun y _ => (hg y).1, ?_⟩
  have := setIntegral_mono_on hgi.integrableOn (integrable_const (1 : ℝ)).integrableOn hs
    (fun y _ => (hg y).2)
  rwa [setIntegral_const, smul_eq_mul, mul_one] at this

/-- Lemma `lem:threshold` with `Pr(X=Y)=0`: against calling probabilities with total `C`, the bet
`bi ≥ 0` with a hand `x` that is not an atom of `G` gains at least `2s(x) - (bi+2)C` and at least
`bi (C - 2s(x))`. -/
lemma Delta_ge {bi : ℝ} (hbi : 0 ≤ bi) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) {x : ℝ} (hx : G {x} = 0) :
    2 * sG G x - (bi + 2) * ∫ y, g y ∂G ≤ Delta G bi g x ∧
      bi * (∫ y, g y ∂G - 2 * sG G x) ≤ Delta G bi g x := by
  have hgi := integrable_strat (G := G) hgm hg
  rw [Delta_eq hgm hg hx, integral_split hgi hx]
  obtain ⟨hA0, hAs⟩ := setIntegral_strat_bounds (G := G) hgm hg (Ioi x) measurableSet_Ioi
  obtain ⟨hB0, -⟩ := setIntegral_strat_bounds (G := G) hgm hg (Iio x) measurableSet_Iio
  unfold sG
  constructor
  · nlinarith [mul_nonneg hbi hB0]
  · nlinarith [mul_nonneg hbi (sub_nonneg.2 hAs)]

/-- Against a strategy that calls with the best hands of total probability `C`, the bet `bi`
with a hand `x` that is not an atom of `G` gains `2s(x) - (bi+2)C` or `bi (C - 2s(x))`. -/
lemma Delta_topCall {bi : ℝ} {g : ℝ → ℝ} {C : ℝ} (hg : IsTopCall G g C) {x : ℝ} (hx : G {x} = 0) :
    Delta G bi g x = 2 * sG G x - (bi + 2) * C ∨ Delta G bi g x = bi * (C - 2 * sG G x) := by
  obtain ⟨hgm, hg01, hthr, hC⟩ := hg
  have hgi := integrable_strat (G := G) hgm hg01
  have hsplit := integral_split hgi hx
  rw [hC] at hsplit
  rw [Delta_eq hgm hg01 hx]
  by_cases h : ∀ y ∈ Ioi x, g y = 1
  · right
    have hA : ∫ y in Ioi x, g y ∂G = sG G x := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => h y hy), setIntegral_const,
        smul_eq_mul, mul_one]; rfl
    rw [hA] at hsplit ⊢
    have hB : ∫ y in Iio x, g y ∂G = C - sG G x := by linarith
    rw [hB]; ring
  · left
    push_neg at h
    obtain ⟨y, hy, hgy⟩ := h
    have hzero : ∀ y' ∈ Iio x, g y' = 0 := by
      intro y' hy'
      rcases (hg01 y').1.lt_or_eq with h' | h'
      · exact absurd (hthr y' y (lt_trans hy' hy) h') hgy
      · exact h'.symm
    have hB : ∫ y in Iio x, g y ∂G = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iio hzero]; simp
    rw [hB] at hsplit ⊢
    have hA : ∫ y in Ioi x, g y ∂G = C := by linarith
    rw [hA]; ring

/-- `Pr(X = Y) = 0` means that `F`-almost every hand is not an atom of `G`. -/
lemma ae_noAtom (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) : ∀ᵐ x ∂F, G {x} = 0 := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  rw [Measure.prod_apply hD, lintegral_eq_zero_iff (measurable_measure_prodMk_left hD)] at hties
  filter_upwards [hties] with x hx
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simpa [this] using hx

lemma mG_eq_of_noAtom {x : ℝ} (hx : G {x} = 0) : mG G x = 2 * sG G x := by
  unfold mG; simp [Measure.real, hx]

lemma sG_nonneg (x : ℝ) : 0 ≤ sG G x := measureReal_nonneg

lemma sG_add_le (x : ℝ) : sG G x + G.real {x} ≤ 1 := by
  unfold sG
  rw [← measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl x))
    (measurableSet_singleton x)]
  exact le_trans (measureReal_mono (subset_univ _)) (by rw [probReal_univ])

lemma mG_nonneg (x : ℝ) : 0 ≤ mG G x := by
  unfold mG; have := sG_nonneg (G := G) x; have : 0 ≤ G.real {x} := measureReal_nonneg; linarith

lemma mG_le_two (x : ℝ) : mG G x ≤ 2 := by
  unfold mG; have := sG_add_le (G := G) x; have : 0 ≤ G.real {x} := measureReal_nonneg; linarith

lemma antitone_sG : Antitone (sG G) := fun x y h => measureReal_mono (Ioi_subset_Ioi h)

lemma measurable_mG : Measurable (mG G) := by
  have e : mG G = fun x => sG G x + G.real (Ici x) := by
    funext x
    unfold mG sG
    rw [← Ioi_insert, insert_eq, union_comm, measureReal_union
      (Set.disjoint_singleton_right.2 (lt_irrefl x)) (measurableSet_singleton x)]
    ring
  rw [e]
  exact (antitone_sG (G := G)).measurable.add
    (Antitone.measurable fun x y h => measureReal_mono (Ici_subset_Ici.2 h))

/-! ### The function `Ũ` -/

lemma Uint_nonneg (lam x : ℝ) : 0 ≤ Uint G k b lam x :=
  le_trans (le_max_left _ _) (base_le_bestOf _ _ k)

lemma Uint_le (hb : IsBets k b) (lam x : ℝ) : Uint G k b lam x ≤ 2 + |lam| := by
  refine bestOf_le (max_le (by positivity) ?_) k fun i hi => ?_
  · have := mG_le_two (G := G) x; have := neg_abs_le lam; linarith
  · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hpos : 0 < b i + 2 := by linarith
    have hm := mG_nonneg (G := G) x
    have h1 : b i * (lam / (b i + 2) - mG G x) ≤ b i / (b i + 2) * lam := by
      have : b i * (lam / (b i + 2)) = b i / (b i + 2) * lam := by ring
      nlinarith
    have h2 : b i / (b i + 2) * lam ≤ |lam| := by
      have h3 : 0 ≤ b i / (b i + 2) := div_nonneg hbi hpos.le
      have h4 : b i / (b i + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      calc b i / (b i + 2) * lam ≤ b i / (b i + 2) * |lam| :=
            mul_le_mul_of_nonneg_left (le_abs_self lam) h3
        _ ≤ 1 * |lam| := mul_le_mul_of_nonneg_right h4 (abs_nonneg lam)
        _ = |lam| := one_mul _
    linarith

lemma measurable_Uint (lam : ℝ) : Measurable (Uint G k b lam) :=
  measurable_bestOf (measurable_const.max ((measurable_mG (G := G)).sub measurable_const))
    (fun i => measurable_const.mul (measurable_const.sub (measurable_mG (G := G)))) k

lemma integrable_Uint (hb : IsBets k b) (lam : ℝ) : Integrable (Uint G k b lam) F :=
  integrable_of_bdd (measurable_Uint lam) (2 + |lam|) fun x => by
    rw [abs_of_nonneg (Uint_nonneg lam x)]; exact Uint_le hb lam x

lemma abs_bestOf_sub_le {base base' d : ℝ} {f f' : ℕ → ℝ} (h0 : |base - base'| ≤ d) :
    ∀ k, (∀ i ∈ Finset.Icc 1 k, |f i - f' i| ≤ d) → |bestOf base f k - bestOf base' f' k| ≤ d
  | 0, _ => h0
  | k + 1, h => by
    have ih := abs_bestOf_sub_le h0 k fun i hi => h i (by simp at hi ⊢; omega)
    exact le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le ih (h (k + 1) (by simp)))

/-- `Ũ` is `1`-Lipschitz, hence continuous. -/
lemma abs_Ut_sub_le (hb : IsBets k b) (lam mu : ℝ) :
    |Ut F G k b lam - Ut F G k b mu| ≤ |lam - mu| := by
  unfold Ut
  rw [← integral_sub (integrable_Uint hb lam) (integrable_Uint hb mu)]
  have hpt : ∀ x, |Uint G k b lam x - Uint G k b mu x| ≤ |lam - mu| := by
    intro x
    refine abs_bestOf_sub_le ?_ k fun i hi => ?_
    · refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le (by simp) ?_)
      rw [show mG G x - lam - (mG G x - mu) = mu - lam by ring, abs_sub_comm]
    · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
      have hpos : 0 < b i + 2 := by linarith
      rw [show b i * (lam / (b i + 2) - mG G x) - b i * (mu / (b i + 2) - mG G x) =
        b i / (b i + 2) * (lam - mu) by field_simp; ring, abs_mul,
        abs_of_nonneg (div_nonneg hbi hpos.le)]
      have h4 : b i / (b i + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      exact le_trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)) (by rw [one_mul])
  have := norm_integral_le_of_norm_le_const (μ := F) (C := |lam - mu|)
    (f := fun x => Uint G k b lam x - Uint G k b mu x)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

lemma continuous_Ut (hb : IsBets k b) : Continuous (Ut F G k b) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_Ut_sub_le hb x y

/-- `Ũ` is convex. -/
theorem convexOn_Ut (hb : IsBets k b) : ConvexOn ℝ (Set.Icc 0 (b 1 + 2)) (Ut F G k b) := by
  refine ⟨convex_Icc _ _, fun lam _ mu _ a c ha hc hac => ?_⟩
  simp only [smul_eq_mul]
  unfold Ut
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_Uint hb lam).const_mul a) ((integrable_Uint hb mu).const_mul c)]
  refine integral_mono (integrable_Uint hb _)
    (((integrable_Uint hb lam).const_mul a).add ((integrable_Uint hb mu).const_mul c)) fun x => ?_
  have hU1 := Uint_nonneg (G := G) (k := k) (b := b) lam x
  have hU2 := Uint_nonneg (G := G) (k := k) (b := b) mu x
  refine bestOf_le ?_ k fun i hi => ?_
  · refine max_le (by positivity) ?_
    have e1 : mG G x - lam ≤ Uint G k b lam x :=
      le_trans (le_max_right _ _) (base_le_bestOf _ _ k)
    have e2 : mG G x - mu ≤ Uint G k b mu x :=
      le_trans (le_max_right _ _) (base_le_bestOf _ _ k)
    have : mG G x - (a * lam + c * mu) = a * (mG G x - lam) + c * (mG G x - mu) := by
      obtain rfl : c = 1 - a := by linarith
      ring
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left e1 ha) (mul_le_mul_of_nonneg_left e2 hc)
  · have e1 : b i * (lam / (b i + 2) - mG G x) ≤ Uint G k b lam x :=
      le_bestOf _ (fun i => b i * (lam / (b i + 2) - mG G x)) k i hi
    have e2 : b i * (mu / (b i + 2) - mG G x) ≤ Uint G k b mu x :=
      le_bestOf _ (fun i => b i * (mu / (b i + 2) - mG G x)) k i hi
    have : b i * ((a * lam + c * mu) / (b i + 2) - mG G x) =
        a * (b i * (lam / (b i + 2) - mG G x)) + c * (b i * (mu / (b i + 2) - mG G x)) := by
      obtain rfl : c = 1 - a := by linarith
      ring
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left e1 ha) (mul_le_mul_of_nonneg_left e2 hc)

/-- The minimum of `Ũ` on `[0, b_1 + 2]` exists. -/
theorem exists_min_Ut (hb : IsBets k b) (hk : 1 ≤ k) :
    ∃ lam ∈ Set.Icc (0 : ℝ) (b 1 + 2), IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lam := by
  have := hb.nonneg hk
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith))
    (continuous_Ut (F := F) (G := G) hb).continuousOn

/-! ### The second player's strategy `γ^λ` -/

/-- Against `γ^λ`, `0 ≤ λ ≤ b_1 + 2`, every strategy of the first player wins at most
`W₀ + Ũ(λ)`. -/
theorem W_gammaLam_le (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2)) {γ : ℕ → ℝ → ℝ}
    (hγ : IsGammaLam G k b lam γ) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 k β) :
    W F G k b β γ ≤ W0 F G + Ut F G k b lam := by
  have hγs : IsStrat2 k γ := fun i hi => ⟨(hγ i hi).1, (hγ i hi).2.1⟩
  rw [W_eq hβ hγs]
  refine add_le_add le_rfl (integral_mono_ae ?_ (integrable_Uint hb lam) ?_)
  · refine integrable_of_bdd (Finset.measurable_sum _ fun i hi =>
      (hβ.1 i hi).mul (measurable_Delta (hγs i hi).1)) (∑ i ∈ Finset.Icc 1 k, (4 + |b i|))
      fun x => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg ((hβ.2 x).1 i hi)]
    have hβ1 : β i x ≤ 1 := le_trans (Finset.single_le_sum (fun l hl => (hβ.2 x).1 l hl) hi)
      (hβ.2 x).2
    have := abs_Delta_le (G := G) (bi := b i) (hγs i hi).2 x
    nlinarith [abs_nonneg (Delta G (b i) (γ i) x), (hβ.2 x).1 i hi]
  · filter_upwards [ae_noAtom hties] with x hx
    refine sum_mul_le_of_le (Uint_nonneg lam x) (hβ.2 x).1 (hβ.2 x).2 fun i hi => ?_
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hb1 := hb.le_of_le (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    have hpos : 0 < b i + 2 := by linarith
    have hC : min 1 (lam / (b i + 2)) = lam / (b i + 2) := by
      apply min_eq_right; rw [div_le_one hpos]; linarith [hlam.2]
    have h := Delta_topCall (bi := b i) (hγ i hi) hx
    rw [hC] at h
    have he : (b i + 2) * (lam / (b i + 2)) = lam := by field_simp
    rw [he, ← mG_eq_of_noAtom hx] at h
    have e1 : mG G x - lam ≤ Uint G k b lam x :=
      le_trans (le_max_right _ _) (base_le_bestOf _ _ k)
    have e2 : b i * (lam / (b i + 2) - mG G x) ≤ Uint G k b lam x :=
      le_bestOf _ (fun i => b i * (lam / (b i + 2) - mG G x)) k i hi
    rcases h with h | h <;> rw [h]
    · exact e1
    · exact e2

/-! ### A best reply of the first player -/

/-- The index of a largest of `0 = g 0, g 1, …, g l` (`0` meaning a check). -/
def bestIdx (g : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => if bestOf 0 g l < g (l + 1) then l + 1 else bestIdx g l

lemma bestIdx_spec (g : ℕ → ℝ) :
    ∀ l, (bestIdx g l = 0 ∧ bestOf 0 g l = 0) ∨
      (bestIdx g l ∈ Finset.Icc 1 l ∧ bestOf 0 g l = g (bestIdx g l))
  | 0 => Or.inl ⟨rfl, rfl⟩
  | l + 1 => by
    simp only [bestIdx]
    split_ifs with h
    · right
      exact ⟨by simp, max_eq_right h.le⟩
    · have e : bestOf 0 g (l + 1) = bestOf 0 g l := max_eq_left (not_lt.1 h)
      rw [e]
      rcases bestIdx_spec g l with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨by simp at h1 ⊢; omega, h2⟩

lemma measurable_bestIdx {g : ℕ → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) :
    ∀ l, Measurable fun x => bestIdx (fun i => g i x) l
  | 0 => measurable_const
  | l + 1 => by
    simp only [bestIdx]
    exact Measurable.ite (measurableSet_lt (measurable_bestOf measurable_const hg l) (hg (l + 1)))
      measurable_const (measurable_bestIdx hg l)

/-- Against every strategy `γ`, the first player has a pure strategy that wins at least
`W₀ + Ũ(λ)` for some `λ ∈ [0, b_1 + 2]`. -/
theorem exists_reply_ge (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 k γ) :
    ∃ lam ∈ Set.Icc (0 : ℝ) (b 1 + 2), ∃ β, IsStrat1 k β ∧ IsPure k β ∧
      W0 F G + Ut F G k b lam ≤ W F G k b β γ := by
  classical
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
  set Cs : ℕ → ℝ := fun i => ∫ y, γ i y ∂G
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 k) (fun i => (b i + 2) * Cs i) hne
  set lam := (b i0 + 2) * Cs i0
  have hCs : ∀ i ∈ Finset.Icc 1 k, 0 ≤ Cs i ∧ Cs i ≤ 1 := by
    intro i hi
    have := setIntegral_strat_bounds (G := G) (hγ i hi).1 (hγ i hi).2 univ MeasurableSet.univ
    rw [Measure.restrict_univ, probReal_univ] at this
    exact this
  have hb1 := hb.nonneg hk
  have hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2) := by
    refine ⟨mul_nonneg (by linarith [hb.nonneg (Finset.mem_Icc.1 hi0).2]) (hCs i0 hi0).1, ?_⟩
    have h1 := hmin 1 (Finset.mem_Icc.2 ⟨le_rfl, hk⟩)
    have h2 : (b 1 + 2) * Cs 1 ≤ (b 1 + 2) * 1 :=
      mul_le_mul_of_nonneg_left (hCs 1 (Finset.mem_Icc.2 ⟨le_rfl, hk⟩)).2 (by linarith)
    linarith
  -- the gains: defined for every index, measurable
  set g : ℕ → ℝ → ℝ := fun i x => if i ∈ Finset.Icc 1 k then Delta G (b i) (γ i) x else 0
  have hgm : ∀ i, Measurable (g i) := fun i => by
    simp only [g]; split_ifs with hi
    · exact measurable_Delta (hγ i hi).1
    · exact measurable_const
  set idx : ℝ → ℕ := fun x => bestIdx (fun i => g i x) k
  have hidx : Measurable idx := measurable_bestIdx hgm k
  set β : ℕ → ℝ → ℝ := fun i x => if idx x = i then 1 else 0
  have hβm : ∀ i, Measurable (β i) := fun i =>
    Measurable.ite (hidx (measurableSet_singleton i)) measurable_const measurable_const
  have hsum : ∀ x, ∑ i ∈ Finset.Icc 1 k, β i x * Delta G (b i) (γ i) x = bestOf 0 (fun i => g i x) k := by
    intro x
    have : ∀ i ∈ Finset.Icc 1 k, β i x * Delta G (b i) (γ i) x = if idx x = i then g i x else 0 := by
      intro i hi; simp only [β, g, hi, if_true]; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    rcases bestIdx_spec (fun i => g i x) k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h0 : idx x = 0 := h1
      rw [h2, h0]; simp
    · rw [h2, if_pos h1]
  have hβs : IsStrat1 k β := by
    refine ⟨fun i _ => hβm i, fun x => ⟨fun i _ => by simp only [β]; split_ifs <;> norm_num, ?_⟩⟩
    have : ∑ i ∈ Finset.Icc 1 k, β i x = if idx x ∈ Finset.Icc 1 k then 1 else 0 := by
      simp only [β]; exact Finset.sum_ite_eq _ _ _
    rw [this]; split_ifs <;> norm_num
  refine ⟨lam, hlam, β, hβs, fun i _ x => by simp only [β]; split_ifs <;> simp, ?_⟩
  rw [W_eq hβs hγ]
  refine add_le_add le_rfl (integral_mono_ae (integrable_Uint hb lam) ?_ ?_)
  · refine integrable_of_bdd (Finset.measurable_sum _ fun i hi =>
      (hβm i).mul (measurable_Delta (hγ i hi).1)) (∑ i ∈ Finset.Icc 1 k, (4 + |b i|))
      fun x => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    have h1 : |β i x| ≤ 1 := by simp only [β]; split_ifs <;> norm_num
    have := abs_Delta_le (G := G) (bi := b i) (hγ i hi).2 x
    nlinarith [abs_nonneg (Delta G (b i) (γ i) x), abs_nonneg (β i x)]
  · filter_upwards [ae_noAtom hties] with x hx
    rw [hsum x]
    refine bestOf_le (max_le (base_le_bestOf _ _ k) ?_) k fun i hi => ?_
    · have h := (Delta_ge (hb.nonneg (Finset.mem_Icc.1 hi0).2) (hγ i0 hi0).1 (hγ i0 hi0).2 hx).1
      rw [mG_eq_of_noAtom hx]
      have hg0 : g i0 x = Delta G (b i0) (γ i0) x := by simp only [g, if_pos hi0]
      exact le_trans h (hg0 ▸ le_bestOf 0 (fun i => g i x) k i0 hi0)
    · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
      have hpos : 0 < b i + 2 := by linarith
      have h := (Delta_ge hbi (hγ i hi).1 (hγ i hi).2 hx).2
      have hle : lam / (b i + 2) ≤ Cs i := by
        rw [div_le_iff₀ hpos, mul_comm]; exact hmin i hi
      have hgi : g i x = Delta G (b i) (γ i) x := by simp only [g, if_pos hi]
      rw [mG_eq_of_noAtom hx]
      refine le_trans ?_ (le_trans h (hgi ▸ le_bestOf 0 (fun i => g i x) k i hi))
      exact mul_le_mul_of_nonneg_left (by simp only [Cs] at hle; linarith) hbi


/-! ### Existence of `γ_C` and of `γ^λ` -/

lemma real_Ici_eq (q : ℝ) : G.real (Ici q) = G.real (Ioi q) + G.real {q} := by
  rw [← Ioi_insert, insert_eq, union_comm, measureReal_union
    (Set.disjoint_singleton_right.2 (lt_irrefl q)) (measurableSet_singleton q)]

/-- For `0 ≤ C ≤ 1` there is a strategy `γ_C` that calls with the best hands of total
probability `C` (with a level `q` and a probability `θ` at `q`, as in the paper). -/
theorem exists_topCall {C : ℝ} (h0 : 0 ≤ C) (h1 : C ≤ 1) : ∃ g, IsTopCall G g C := by
  classical
  rcases eq_or_lt_of_le h1 with hC1 | hC1
  · refine ⟨fun _ => 1, measurable_const, fun _ => by norm_num, fun _ _ _ _ => rfl, ?_⟩
    simp [hC1]
  rcases eq_or_lt_of_le h0 with hC0 | hC0
  · refine ⟨fun _ => 0, measurable_const, fun _ => by norm_num,
      fun _ _ _ h => absurd h (lt_irrefl 0), ?_⟩
    simp [← hC0]
  set c : ENNReal := ENNReal.ofReal C with hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.2 hC0
  have hc1 : c < G univ := by rw [measure_univ, hc]; exact ENNReal.ofReal_lt_one.2 hC1
  set S : Set ℝ := {t | G (Ioi t) ≤ c} with hS
  have hup : ∀ t t', t ≤ t' → t ∈ S → t' ∈ S := fun t t' h ht =>
    le_trans (measure_mono (Ioi_subset_Ioi h)) ht
  -- `S` is non-empty
  have htop : Tendsto (fun t : ℝ => G (Ioi t)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := G) (s := fun t : ℝ => Ioi t)
      (fun t => measurableSet_Ioi.nullMeasurableSet) (fun t t' h => Ioi_subset_Ioi h)
      ⟨0, measure_ne_top _ _⟩
    have e : (⋂ t : ℝ, Ioi t) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨x, le_rfl⟩
    rw [e, measure_empty] at h
    exact h
  obtain ⟨t1, ht1⟩ := (htop.eventually (gt_mem_nhds hc0)).exists
  have hSne : S.Nonempty := ⟨t1, ht1.le⟩
  -- `S` is bounded below
  obtain ⟨t0, ht0⟩ := ((tendsto_measure_Ici_atBot G).eventually (lt_mem_nhds hc1)).exists
  have hlow : ∀ t ∈ S, t0 ≤ t := by
    intro t ht
    by_contra h
    have : G (Ici t0) ≤ G (Ioi t) := measure_mono fun y hy => lt_of_lt_of_le (not_le.1 h) hy
    exact absurd (le_trans this ht) (not_le.2 ht0)
  have hbdd : BddBelow S := ⟨t0, fun t ht => hlow t ht⟩
  set q := sInf S with hq
  -- `G((q, ∞)) ≤ C`
  have hIoi : G (Ioi q) ≤ c := by
    have hmono : Monotone fun n : ℕ => Ioi (q + 1 / ((n : ℝ) + 1)) := by
      intro n n' h
      apply Ioi_subset_Ioi
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
      linarith
    have hlim := tendsto_measure_iUnion_atTop (μ := G) hmono
    have e : (⋃ n : ℕ, Ioi (q + 1 / ((n : ℝ) + 1))) = Ioi q := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨n, hn⟩; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
    rw [e] at hlim
    refine le_of_tendsto' hlim fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < q + 1 / ((n : ℝ) + 1) by
      linarith)
    exact hup a _ hlt.le ha
  -- `C ≤ G([q, ∞))`
  have hIci : c ≤ G (Ici q) := by
    have hanti : Antitone fun n : ℕ => Ioi (q - 1 / ((n : ℝ) + 1)) := by
      intro n n' h
      apply Ioi_subset_Ioi
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
      linarith
    have hlim := tendsto_measure_iInter_atTop (μ := G)
      (fun n => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have e : (⋂ n : ℕ, Ioi (q - 1 / ((n : ℝ) + 1))) = Ici q := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_Ici]
      constructor
      · intro h
        by_contra hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
        have := h n; linarith
      · intro hx n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [e] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : q - 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := csInf_le hbdd h; linarith
    simp only [hS, mem_setOf_eq, not_le] at hnot
    exact hnot.le
  have hr1 : G.real (Ioi q) ≤ C := ENNReal.toReal_le_of_le_ofReal h0 hIoi
  have hr2 : C ≤ G.real (Ici q) := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hIci
  rw [real_Ici_eq] at hr2
  have he0 : 0 ≤ G.real {q} := measureReal_nonneg
  set θ : ℝ := if G.real {q} = 0 then 0 else (C - G.real (Ioi q)) / G.real {q} with hθ
  have hθ01 : 0 ≤ θ ∧ θ ≤ 1 := by
    simp only [hθ]
    split_ifs with h
    · norm_num
    · have hp : 0 < G.real {q} := lt_of_le_of_ne he0 (Ne.symm h)
      exact ⟨div_nonneg (by linarith) hp.le, by rw [div_le_one hp]; linarith⟩
  refine ⟨fun y => if q < y then 1 else if y = q then θ else 0, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton q) measurable_const measurable_const)
  · intro y; dsimp only; split_ifs <;> first | exact hθ01 | norm_num
  · intro y y' hyy' hy
    simp only at hy ⊢
    have hqy : q ≤ y := by
      by_contra h
      rw [if_neg (by intro h'; exact h (le_of_lt h')), if_neg (by intro h'; exact h h'.symm.le)] at hy
      exact lt_irrefl 0 hy
    rw [if_pos (lt_of_le_of_lt hqy hyy')]
  · have hpt : ∀ y, (if q < y then (1 : ℝ) else if y = q then θ else 0) =
        (Ioi q).indicator (fun _ => (1 : ℝ)) y + ({q} : Set ℝ).indicator (fun _ => θ) y := by
      intro y
      by_cases h1 : q < y
      · simp [indicator, h1, h1.ne']
      · by_cases h2 : y = q
        · simp [indicator, h2]
        · simp [indicator, h1, h2]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      ((integrable_const θ).indicator (measurableSet_singleton q)),
      integral_indicator measurableSet_Ioi, integral_indicator (measurableSet_singleton q),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    simp only [hθ]
    split_ifs with h
    · rw [h] at hr2; linarith
    · field_simp; ring

/-- `γ^λ` exists for every `λ ≥ 0`. -/
theorem exists_gammaLam (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ γ, IsGammaLam G k b lam γ := by
  have h : ∀ i, ∃ g, i ∈ Finset.Icc 1 k → IsTopCall G g (min 1 (lam / (b i + 2))) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 k
    · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
      obtain ⟨g, hg⟩ := exists_topCall (G := G) (C := min 1 (lam / (b i + 2)))
        (le_min zero_le_one (div_nonneg hlam (by linarith))) (min_le_left _ _)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose γ hγ using h
  exact ⟨γ, fun i hi => hγ i hi⟩

/-! ### Theorem `thm:bets` (a) -/

/-- **Theorem `thm:bets` (a).**  Let the hands be independent with `Pr(X = Y) = 0`.  Then `Ũ`
is convex on `[0, b_1 + 2]` and has a minimiser there; for every minimiser `λ*`, `γ^{λ*}` exists,
every such strategy holds the first player to `W₀ + Ũ(λ*)`, and against every strategy of the
second player the first has a pure strategy that wins at least `W₀ + Ũ(λ*)`.  Hence
`W₀ + min Ũ` is the value and `γ^{λ*}` is optimal (`thm_bets_a_value`). -/
theorem thm_bets_a (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) :
    ConvexOn ℝ (Set.Icc 0 (b 1 + 2)) (Ut F G k b) ∧
      (∃ lam ∈ Set.Icc (0 : ℝ) (b 1 + 2), IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lam) ∧
      ∀ lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2),
        IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar →
        (∃ γ, IsGammaLam G k b lamStar γ) ∧
        (∀ γ, IsGammaLam G k b lamStar γ → IsStrat2 k γ ∧
          ∀ β, IsStrat1 k β → W F G k b β γ ≤ W0 F G + Ut F G k b lamStar) ∧
        (∀ γ, IsStrat2 k γ → ∃ β, IsStrat1 k β ∧ IsPure k β ∧
          W0 F G + Ut F G k b lamStar ≤ W F G k b β γ) := by
  refine ⟨convexOn_Ut hb, exists_min_Ut hb hk, fun lamStar hls hmin => ⟨exists_gammaLam hb hls.1,
    fun γ hγ => ⟨fun i hi => ⟨(hγ i hi).1, (hγ i hi).2.1⟩,
      fun β hβ => W_gammaLam_le hties hb hls hγ hβ⟩, fun γ hγ => ?_⟩⟩
  obtain ⟨lam, hlam, β, h1, h2, h3⟩ := exists_reply_ge (F := F) hties hb hk hγ
  exact ⟨β, h1, h2, le_trans (add_le_add le_rfl (hmin hlam)) h3⟩

/-- **Theorem `thm:bets` (a), the value.**  If `V` is the value of the game (by Sion's minimax
theorem it exists; here it enters as the existence of a strategy of each player guaranteeing it),
then `V = W₀ + min Ũ` and `γ^{λ*}` is optimal for every minimiser `λ*`. -/
theorem thm_bets_a_value (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {lamStar : ℝ} (hls : lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar) (V : ℝ)
    (hV1 : ∃ β, IsStrat1 k β ∧ ∀ γ, IsStrat2 k γ → V ≤ W F G k b β γ)
    (hV2 : ∃ γ, IsStrat2 k γ ∧ ∀ β, IsStrat1 k β → W F G k b β γ ≤ V) :
    V = W0 F G + Ut F G k b lamStar ∧
      ∀ γ, IsGammaLam G k b lamStar γ → ∀ β, IsStrat1 k β → W F G k b β γ ≤ V := by
  obtain ⟨-, -, h⟩ := thm_bets_a hties hb hk
  obtain ⟨⟨γs, hγs⟩, hup, hlow⟩ := h lamStar hls hmin
  obtain ⟨β1, hβ1, h1⟩ := hV1
  obtain ⟨γ2, hγ2, h2⟩ := hV2
  have e1 : V ≤ W0 F G + Ut F G k b lamStar :=
    le_trans (h1 _ (hup γs hγs).1) ((hup γs hγs).2 β1 hβ1)
  obtain ⟨β, hβ, -, hβ'⟩ := hlow γ2 hγ2
  have e : V = W0 F G + Ut F G k b lamStar := le_antisymm e1 (le_trans hβ' (h2 β hβ))
  exact ⟨e, fun γ hγ β hβ => e ▸ (hup γ hγ).2 β hβ⟩

end Prob

end VNGeneral.Bets
