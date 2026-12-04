import Mathlib

/-!
# Generalised von Neumann poker with hands of a joint density on the unit square

Setting for the results on the Farlie–Gumbel–Morgenstern density
`h(x,y) = 1 + θ(1-2x)(1-2y)` (Section "Dependent hands" of the paper
"Von Neumann Poker with Arbitrary Hands, Decks, Bets and Dependence").

* Hands `x` (first player) and `y` (second player) lie in `[0,1]`; the reference measure
  is Lebesgue measure `μ` on `[0,1]` (both marginals of `h` are uniform).
* A strategy is a measurable function `ℝ → ℝ` with values in `[0,1]`
  (`β` = betting probability, `γ` = calling probability).
* The first player's winnings with hands `x, y` are `sgn(x-y)` after a check, `1` after a bet
  and a fold, `(1+b) sgn(x-y)` after a bet and a call; `W θ b β γ` is their expectation, an
  integral against `h` over `[0,1]²`.

Main facts (valid for every real `θ`, `b`):
* `W_eq_bet`  : `W β γ = W0 + ∫ β Δ_γ` (Lemma `lem:comparisons`(c), first form),
* `W_eq_call` : `W β γ = W β 0 + ∫ γ z_β` (second form, by Fubini's theorem),
* `integral_h_x`, `integral_h_y` : `∫_u^v h(x,y) dx = (v-u) + θ(1-2y)(g v - g u)`, `g t = t(1-t)`.
-/

namespace VNGeneral.FgmDefs

open MeasureTheory Set

noncomputable section

/-- The Farlie–Gumbel–Morgenstern density. -/
def h (θ x y : ℝ) : ℝ := 1 + θ * (1 - 2 * x) * (1 - 2 * y)

/-- `g t = t(1-t)`. -/
def g (t : ℝ) : ℝ := t * (1 - t)

/-- `sgn (x - y)`. -/
def sgn (x y : ℝ) : ℝ := if y < x then 1 else if x < y then -1 else 0

/-- Lebesgue measure on `[0,1]`. -/
def μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsFiniteMeasure μ := by
  unfold μ; infer_instance

/-- A strategy: a measurable function with values in `[0,1]`. -/
def IsStrategy (f : ℝ → ℝ) : Prop := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- The first player's winnings, given the probabilities `β` (bet) and `γ` (call) at the two
hands and `s = sgn(x-y)`. -/
def pay (b β γ s : ℝ) : ℝ := (1 - β) * s + β * ((1 - γ) + γ * ((1 + b) * s))

/-- Expected winnings of the first player. -/
def W (θ b : ℝ) (β γ : ℝ → ℝ) : ℝ :=
  ∫ p, pay b (β p.1) (γ p.2) (sgn p.1 p.2) * h θ p.1 p.2 ∂(μ.prod μ)

/-- `W0 = E sgn(X-Y)`, the winnings if the first player never bets. -/
def W0 (θ : ℝ) : ℝ := ∫ p, sgn p.1 p.2 * h θ p.1 p.2 ∂(μ.prod μ)

/-- What a bet rather than a check with `x` gains against the hand `y` and the strategy `γ`. -/
def betGain (b : ℝ) (γ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 - γ y) + γ y * ((1 + b) * sgn x y) - sgn x y

/-- What a call rather than a fold with `y` gains (for the first player) against the betting
hand `x`. -/
def callGain (b x y : ℝ) : ℝ := (1 + b) * sgn x y - 1

/-- `Δ_γ(x)`: the gain of a bet over a check with the hand `x` against `γ`
(not divided by the marginal density, which is 1). -/
def Δ (θ b : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, betGain b γ x y * h θ x y ∂μ

/-- `z_β(y)`: the change of the first player's winnings when the second player calls rather
than folds with `y`, against `β`. -/
def z (θ b : ℝ) (β : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x, β x * (callGain b x y * h θ x y) ∂μ

/-- `(β, γ)` is an equilibrium: each strategy is a best reply to the other. -/
def IsEquilibrium (θ b : ℝ) (β γ : ℝ → ℝ) : Prop :=
  IsStrategy β ∧ IsStrategy γ ∧ (∀ β', IsStrategy β' → W θ b β' γ ≤ W θ b β γ) ∧
    (∀ γ', IsStrategy γ' → W θ b β γ ≤ W θ b β γ')

/-! ### Measurability and integrability -/

lemma measurable_sgn : Measurable (fun p : ℝ × ℝ => sgn p.1 p.2) := by
  unfold sgn
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

lemma measurable_sgn_left (y : ℝ) : Measurable (fun x : ℝ => sgn x y) :=
  measurable_sgn.comp (measurable_id.prodMk measurable_const)

lemma measurable_sgn_right (x : ℝ) : Measurable (fun y : ℝ => sgn x y) :=
  measurable_sgn.comp (measurable_const.prodMk measurable_id)

lemma abs_sgn_le (x y : ℝ) : |sgn x y| ≤ 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma continuous_h (θ : ℝ) : Continuous (fun p : ℝ × ℝ => h θ p.1 p.2) := by
  unfold h; fun_prop

lemma integrable_h_prod (θ : ℝ) : Integrable (fun p : ℝ × ℝ => h θ p.1 p.2) (μ.prod μ) := by
  have : μ.prod μ = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    unfold μ; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [this]
  exact (continuous_h θ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma integrable_of_bdd_mul_h (θ : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ p, |f p| ≤ C) : Integrable (fun p => f p * h θ p.1 p.2) (μ.prod μ) :=
  (integrable_h_prod θ).bdd_mul hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC p)

lemma abs_pay_le (b β γ s : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) (hs : |s| ≤ 1) :
    |pay b β γ s| ≤ 3 + |b| := by
  unfold pay
  have h1 : |(1 + b) * s| ≤ 1 + |b| := by
    rw [abs_mul]
    calc |1 + b| * |s| ≤ (1 + |b|) * 1 := by
          apply mul_le_mul (by simpa using abs_add_le 1 b) hs (abs_nonneg _) (by positivity)
      _ = 1 + |b| := by ring
  have h2 : |(1 - γ) + γ * ((1 + b) * s)| ≤ 2 + |b| := by
    calc _ ≤ |1 - γ| + |γ * ((1 + b) * s)| := abs_add_le _ _
      _ ≤ 1 + 1 * (1 + |b|) := by
          rw [abs_mul]
          gcongr
          · rw [abs_le]; constructor <;> linarith
          · rw [abs_le]; constructor <;> linarith
      _ = 2 + |b| := by ring
  calc _ ≤ |(1 - β) * s| + |β * ((1 - γ) + γ * ((1 + b) * s))| := abs_add_le _ _
    _ ≤ 1 * 1 + 1 * (2 + |b|) := by
        rw [abs_mul, abs_mul]
        gcongr
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
    _ = 3 + |b| := by ring

lemma integrable_pay (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    Integrable (fun p : ℝ × ℝ => pay b (β p.1) (γ p.2) (sgn p.1 p.2) * h θ p.1 p.2)
      (μ.prod μ) := by
  refine integrable_of_bdd_mul_h θ _ ?_ (3 + |b|) fun p =>
    abs_pay_le b _ _ _ (hβ.2 p.1) (hγ.2 p.2) (abs_sgn_le _ _)
  unfold pay
  have m1 : Measurable fun p : ℝ × ℝ => β p.1 := hβ.1.comp measurable_fst
  have m2 : Measurable fun p : ℝ × ℝ => γ p.2 := hγ.1.comp measurable_snd
  have m3 := measurable_sgn
  exact ((m1.const_sub 1).mul m3).add (m1.mul ((m2.const_sub 1).add (m2.mul (m3.const_mul _))))

lemma isStrategy_zero : IsStrategy (fun _ => 0) := ⟨measurable_const, fun _ => by norm_num⟩

lemma isStrategy_one : IsStrategy (fun _ => 1) := ⟨measurable_const, fun _ => by norm_num⟩

/-! ### The two forms of the expected winnings -/

lemma integrable_sgn_h (θ : ℝ) :
    Integrable (fun p : ℝ × ℝ => sgn p.1 p.2 * h θ p.1 p.2) (μ.prod μ) :=
  integrable_of_bdd_mul_h θ _ measurable_sgn 1 fun _ => abs_sgn_le _ _

lemma integrable_bet_prod (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    Integrable (fun p : ℝ × ℝ => β p.1 * (betGain b γ p.1 p.2 * h θ p.1 p.2)) (μ.prod μ) := by
  have := (integrable_pay θ b hβ hγ).sub (integrable_sgn_h θ)
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, betGain, pay]; ring

lemma integrable_call_prod (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    Integrable (fun p : ℝ × ℝ => γ p.2 * (β p.1 * (callGain b p.1 p.2 * h θ p.1 p.2)))
      (μ.prod μ) := by
  have := (integrable_pay θ b hβ hγ).sub (integrable_pay θ b hβ isStrategy_zero)
  refine this.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, callGain, pay]; ring

/-- `x ↦ β(x) Δ_γ(x)` is integrable. -/
lemma integrable_bet (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    Integrable (fun x => β x * Δ θ b γ x) μ := by
  refine (integrable_bet_prod θ b hβ hγ).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Δ]; rw [← integral_const_mul]

/-- `y ↦ γ(y) z_β(y)` is integrable. -/
lemma integrable_call (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    Integrable (fun y => γ y * z θ b β y) μ := by
  refine (integrable_call_prod θ b hβ hγ).integral_prod_right.congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [z]; rw [← integral_const_mul]

/-- `W(β,γ) = W0 + ∫ β Δ_γ` (Lemma `lem:comparisons`(c)). -/
theorem W_eq_bet (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    W θ b β γ = W0 θ + ∫ x, β x * Δ θ b γ x ∂μ := by
  have i2 := integrable_bet_prod θ b hβ hγ
  unfold W W0
  rw [show (fun p : ℝ × ℝ => pay b (β p.1) (γ p.2) (sgn p.1 p.2) * h θ p.1 p.2) =
      fun p => sgn p.1 p.2 * h θ p.1 p.2 + β p.1 * (betGain b γ p.1 p.2 * h θ p.1 p.2)
      from funext fun p => by unfold pay betGain; ring,
    integral_add (integrable_sgn_h θ) i2, integral_prod _ i2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Δ]
  rw [← integral_const_mul]

/-- `W(β,γ) = W(β,0) + ∫ γ z_β` (Lemma `lem:comparisons`(c), by Fubini's theorem). -/
theorem W_eq_call (θ b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    W θ b β γ = W θ b β (fun _ => 0) + ∫ y, γ y * z θ b β y ∂μ := by
  have i1 := integrable_pay θ b hβ isStrategy_zero
  have i2 := integrable_call_prod θ b hβ hγ
  unfold W
  rw [show (fun p : ℝ × ℝ => pay b (β p.1) (γ p.2) (sgn p.1 p.2) * h θ p.1 p.2) =
      fun p => pay b (β p.1) 0 (sgn p.1 p.2) * h θ p.1 p.2 +
        γ p.2 * (β p.1 * (callGain b p.1 p.2 * h θ p.1 p.2)) from
      funext fun p => by unfold pay callGain; ring,
      integral_add i1 i2, integral_prod_symm _ i2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [z]
  rw [← integral_const_mul]

/-- Comparing two replies of the second player. -/
theorem W_sub_W_call (θ b : ℝ) {β γ γ' : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ)
    (hγ' : IsStrategy γ') :
    W θ b β γ' - W θ b β γ = ∫ y, (γ' y - γ y) * z θ b β y ∂μ := by
  rw [W_eq_call θ b hβ hγ, W_eq_call θ b hβ hγ']
  simp_rw [sub_mul]
  rw [integral_sub (integrable_call θ b hβ hγ') (integrable_call θ b hβ hγ)]
  ring

/-- Comparing two replies of the first player. -/
theorem W_sub_W_bet (θ b : ℝ) {β β' γ : ℝ → ℝ} (hβ : IsStrategy β) (hβ' : IsStrategy β')
    (hγ : IsStrategy γ) :
    W θ b β' γ - W θ b β γ = ∫ x, (β' x - β x) * Δ θ b γ x ∂μ := by
  rw [W_eq_bet θ b hβ hγ, W_eq_bet θ b hβ' hγ]
  simp_rw [sub_mul]
  rw [integral_sub (integrable_bet θ b hβ' hγ) (integrable_bet θ b hβ hγ)]
  ring

/-! ### Integrals of the density -/

lemma integral_μ_eq (f : ℝ → ℝ) : ∫ x, f x ∂μ = ∫ x in (0 : ℝ)..1, f x := by
  unfold μ
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- `∫_u^v h(x,y) dx = (v-u) + θ(1-2y)(g v - g u)`. -/
lemma integral_h_x (θ y u v : ℝ) :
    ∫ x in u..v, h θ x y = (v - u) + θ * (1 - 2 * y) * (g v - g u) := by
  have e : (fun x => h θ x y) = fun x => (1 + θ * (1 - 2 * y)) - (2 * θ * (1 - 2 * y)) * x := by
    funext x; unfold h; ring
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  unfold g; simp only [smul_eq_mul]; ring

/-- `∫_u^v h(x,y) dy = (v-u) + θ(1-2x)(g v - g u)`. -/
lemma integral_h_y (θ x u v : ℝ) :
    ∫ y in u..v, h θ x y = (v - u) + θ * (1 - 2 * x) * (g v - g u) := by
  have := integral_h_x θ x u v
  simp only [h] at this ⊢
  rw [← this]; congr 1; funext y; ring

lemma h_nonneg {θ x y : ℝ} (hθ : |θ| ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ h θ x y := by
  unfold h
  have h1 : |(1 - 2 * x) * (1 - 2 * y)| ≤ 1 := by
    rw [abs_mul]
    have a1 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have a2 : |1 - 2 * y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    nlinarith [abs_nonneg (1 - 2 * x), abs_nonneg (1 - 2 * y)]
  have : |θ * ((1 - 2 * x) * (1 - 2 * y))| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg θ, abs_nonneg ((1 - 2 * x) * (1 - 2 * y))]
  rw [mul_assoc]
  linarith [neg_abs_le (θ * ((1 - 2 * x) * (1 - 2 * y)))]

/-! ### Interval-integral forms of `Δ_γ` and `z_β` -/

lemma intervalIntegral_congr_Ioo {f f' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Ioo u v, f x = f' x) : ∫ x in u..v, f x = ∫ x in u..v, f' x := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hf

lemma intervalIntegrable_bdd_mul {m k : ℝ → ℝ} (hm : Measurable m) (C : ℝ)
    (hC : ∀ x, |m x| ≤ C) (hk : Continuous k) (u v : ℝ) :
    IntervalIntegrable (fun x => m x * k x) volume u v := by
  have := hk.intervalIntegrable (μ := volume) u v
  rw [intervalIntegrable_iff] at this ⊢
  exact this.bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

lemma IsStrategy.abs_le {f : ℝ → ℝ} (hf : IsStrategy f) (x : ℝ) : |f x| ≤ 1 := by
  rw [_root_.abs_le]; constructor <;> linarith [(hf.2 x).1, (hf.2 x).2]

lemma intervalIntegrable_strat_h_x (θ y : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) (u v : ℝ) :
    IntervalIntegrable (fun x => β x * h θ x y) volume u v :=
  intervalIntegrable_bdd_mul hβ.1 1 hβ.abs_le (by unfold h; fun_prop) u v

lemma intervalIntegrable_strat_h_y (θ x : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) (u v : ℝ) :
    IntervalIntegrable (fun y => γ y * h θ x y) volume u v :=
  intervalIntegrable_bdd_mul hγ.1 1 hγ.abs_le (by unfold h; fun_prop) u v

/-- `z_β(y) = b ∫_y^1 β h dx - (b+2) ∫_0^y β h dx`. -/
theorem z_eq (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    z θ b β y = b * (∫ x in y..1, β x * h θ x y) - (b + 2) * ∫ x in (0 : ℝ)..y, β x * h θ x y := by
  have hii : ∀ u v, IntervalIntegrable (fun x => β x * (callGain b x y * h θ x y)) volume u v := by
    intro u v
    have := intervalIntegrable_bdd_mul (m := fun x => β x * callGain b x y)
      (hβ.1.mul ((measurable_sgn_left y).const_mul _ |>.sub_const _)) (2 + |b|) (fun x => by
        have h1 : |callGain b x y| ≤ 2 + |b| := by
          unfold callGain sgn
          split_ifs <;> rw [_root_.abs_le] <;> constructor <;>
            linarith [abs_nonneg b, le_abs_self b, neg_abs_le b]
        rw [abs_mul]
        nlinarith [hβ.abs_le x, abs_nonneg (β x), abs_nonneg (callGain b x y)])
      (k := fun x => h θ x y) (by unfold h; fun_prop) u v
    have e : (fun x => β x * (callGain b x y * h θ x y)) =
        fun x => (β x * callGain b x y) * h θ x y := by funext x; ring
    rw [e]; exact this
  have e1 : ∫ x in (0:ℝ)..y, β x * (callGain b x y * h θ x y) =
      ∫ x in (0:ℝ)..y, -(b + 2) * (β x * h θ x y) := by
    refine intervalIntegral_congr_Ioo hy.1 fun x hx => ?_
    have : ¬ y < x := not_lt.mpr hx.2.le
    simp only [callGain, sgn, this, hx.2, ↓reduceIte]; ring
  have e2 : ∫ x in y..1, β x * (callGain b x y * h θ x y) =
      ∫ x in y..1, b * (β x * h θ x y) := by
    refine intervalIntegral_congr_Ioo hy.2 fun x hx => ?_
    simp only [callGain, sgn, hx.1, ↓reduceIte]; ring
  unfold z
  rw [integral_μ_eq, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 y) (hii y 1),
    e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- `Δ_γ(x) = b ∫_0^x γ h dy + ∫_x^1 (2 - (b+2)γ) h dy`. -/
theorem Δ_eq (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Δ θ b γ x = b * (∫ y in (0 : ℝ)..x, γ y * h θ x y) +
      ∫ y in x..1, (2 - (b + 2) * γ y) * h θ x y := by
  have hii : ∀ u v, IntervalIntegrable (fun y => betGain b γ x y * h θ x y) volume u v := by
    intro u v
    refine intervalIntegrable_bdd_mul (m := fun y => betGain b γ x y)
      (((hγ.1.const_sub 1).add (hγ.1.mul ((measurable_sgn_right x).const_mul _))).sub
        (measurable_sgn_right x)) (4 + 2 * |b|) (fun y => ?_)
      (k := fun y => h θ x y) (by unfold h; fun_prop) u v
    have a0 := (hγ.2 y)
    unfold betGain sgn
    split_ifs <;> rw [_root_.abs_le] <;> constructor <;>
      nlinarith [abs_nonneg b, le_abs_self b, neg_abs_le b]
  have e1 : ∫ y in (0:ℝ)..x, betGain b γ x y * h θ x y =
      ∫ y in (0:ℝ)..x, b * (γ y * h θ x y) := by
    refine intervalIntegral_congr_Ioo hx.1 fun y hy => ?_
    simp only [betGain, sgn, hy.2, ↓reduceIte]; ring
  have e2 : ∫ y in x..1, betGain b γ x y * h θ x y =
      ∫ y in x..1, (2 - (b + 2) * γ y) * h θ x y := by
    refine intervalIntegral_congr_Ioo hx.2 fun y hy => ?_
    have : ¬ y < x := not_lt.mpr hy.1.le
    simp only [betGain, sgn, this, hy.1, ↓reduceIte]; ring
  unfold Δ
  rw [integral_μ_eq, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 x) (hii x 1),
    e1, e2, intervalIntegral.integral_const_mul]

/-- The density is symmetric, so `W0 = E sgn(X-Y) = 0` (for every `θ`). -/
theorem W0_eq_zero (θ : ℝ) : W0 θ = 0 := by
  have inner : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y, sgn x y * h θ x y ∂μ =
      2 * x - 1 + 2 * θ * (1 - 2 * x) * (x * (1 - x)) := by
    intro x hx
    have hii : ∀ u v, IntervalIntegrable (fun y => sgn x y * h θ x y) volume u v :=
      fun u v => intervalIntegrable_bdd_mul (measurable_sgn_right x) 1 (fun y => abs_sgn_le x y)
        (by unfold h; fun_prop) u v
    have e1 : ∫ y in (0:ℝ)..x, sgn x y * h θ x y = ∫ y in (0:ℝ)..x, h θ x y :=
      intervalIntegral_congr_Ioo hx.1 fun y hy => by simp [sgn, hy.2]
    have e2 : ∫ y in x..1, sgn x y * h θ x y = ∫ y in x..1, -h θ x y := by
      refine intervalIntegral_congr_Ioo hx.2 fun y hy => ?_
      have : ¬ y < x := not_lt.mpr hy.1.le
      simp [sgn, this, hy.1]
    rw [integral_μ_eq, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 x) (hii x 1),
      e1, e2, intervalIntegral.integral_neg, integral_h_y, integral_h_y]
    unfold g; ring
  have hder : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 - x + θ * (x * (1 - x)) ^ 2)
      (2 * x - 1 + 2 * θ * (1 - 2 * x) * (x * (1 - x))) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).pow 2
    have h2 := ((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x) |>.add (h1.const_mul θ)
    convert h2 using 1
    · funext y; simp
    · simp; ring
  unfold W0
  rw [integral_prod _ (integrable_sgn_h θ)]
  have : ∫ x, (∫ y, sgn (x, y).1 (x, y).2 * h θ (x, y).1 (x, y).2 ∂μ) ∂μ =
      ∫ x, (2 * x - 1 + 2 * θ * (1 - 2 * x) * (x * (1 - x))) ∂μ := by
    unfold μ
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => inner x hx
  rw [this, integral_μ_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

end

end VNGeneral.FgmDefs
