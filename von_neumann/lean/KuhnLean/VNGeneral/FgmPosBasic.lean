import KuhnLean.VNGeneral.FgmDefs

/-!
# The FGM game: the decomposition `(eq:pos-zd)` and `W0 = 0`

For strategies `β` (a function of the first player's hand `x`) and `γ` (of the second player's
hand `y`) the paper (proof of Theorem `thm:fgmpos`) writes
`u, w, π, χ` for four integrals of the strategies, and shows
`z = u + θ(1-2y) w` and `Δ = A + π + θ(1-2x) χ` on the unit interval (`(eq:pos-zd)`).
Here `z`, `Δ` are those of `VNGeneral.FgmDefs` (integrals against the density `h`).
-/

namespace VNGeneral.FgmPosBasic

open MeasureTheory Set intervalIntegral VNGeneral.FgmDefs

noncomputable section

/-- `A(x) = 2(1-x)(1-θ(1-2x)x) = 2 Pr(Y > x | X = x)`. -/
def A (θ x : ℝ) : ℝ := 2 * (1 - x) * (1 - θ * (1 - 2 * x) * x)

/-- `u(y) = b∫_y^1 β - (b+2)∫_0^y β`. -/
def u (b : ℝ) (β : ℝ → ℝ) (y : ℝ) : ℝ :=
  b * (∫ x in y..1, β x) - (b + 2) * ∫ x in (0:ℝ)..y, β x

/-- `w(y) = b∫_y^1 β(x)(1-2x) dx - (b+2)∫_0^y β(x)(1-2x) dx`. -/
def w (b : ℝ) (β : ℝ → ℝ) (y : ℝ) : ℝ :=
  b * (∫ x in y..1, β x * (1 - 2 * x)) - (b + 2) * ∫ x in (0:ℝ)..y, β x * (1 - 2 * x)

/-- `π(x) = b∫_0^x γ - (b+2)∫_x^1 γ`. -/
def piF (b : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * (∫ y in (0:ℝ)..x, γ y) - (b + 2) * ∫ y in x..1, γ y

/-- `χ(x) = b∫_0^x γ(y)(1-2y) dy - (b+2)∫_x^1 γ(y)(1-2y) dy`. -/
def chi (b : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * (∫ y in (0:ℝ)..x, γ y * (1 - 2 * y)) - (b + 2) * ∫ y in x..1, γ y * (1 - 2 * y)

/-! ### Integrability -/

lemma strat_ii {f : ℝ → ℝ} (hf : IsStrategy f) (a c : ℝ) :
    IntervalIntegrable f volume a c := by
  have key : ∀ p q : ℝ, IntegrableOn f (Ioc p q) volume := fun p q =>
    IntegrableOn.of_bound (by simp) hf.1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hf.2 x])
  exact ⟨key a c, key c a⟩

lemma strat_ii_s {f : ℝ → ℝ} (hf : IsStrategy f) (a c : ℝ) :
    IntervalIntegrable (fun x => f x * (1 - 2 * x)) volume a c :=
  (strat_ii hf a c).mul_continuousOn (by fun_prop)


/-! ### `W0 = 0` -/

lemma sgn_swap (x y : ℝ) : sgn y x = - sgn x y := by
  unfold sgn
  split_ifs <;> first | (exfalso; linarith) | norm_num

lemma h_swap (θ x y : ℝ) : h θ y x = h θ x y := by unfold h; ring

/-- The density is symmetric, so `W0 = E sgn(X - Y) = 0`. -/
theorem W0_eq_zero (θ : ℝ) : W0 θ = 0 := by
  have hs := integral_prod_swap (μ := μ) (ν := μ) (fun p : ℝ × ℝ => sgn p.1 p.2 * h θ p.1 p.2)
  have e : (fun p : ℝ × ℝ => sgn p.swap.1 p.swap.2 * h θ p.swap.1 p.swap.2) =
      fun p => -(sgn p.1 p.2 * h θ p.1 p.2) := by
    funext p; simp only [Prod.fst_swap, Prod.snd_swap]; rw [sgn_swap, h_swap]; ring
  rw [e, MeasureTheory.integral_neg] at hs
  unfold W0; linarith

/-! ### The decompositions `(eq:pos-zd)` -/

lemma ae_ne (x : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
  simp [ae_iff, measure_singleton]

lemma ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) (a c : ℝ) :
    IntervalIntegrable f volume a c := by
  have key : ∀ p q : ℝ, IntegrableOn f (Ioc p q) volume := fun p q =>
    IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  exact ⟨key a c, key c a⟩

lemma betGain_h_ii (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) (x a c : ℝ) :
    IntervalIntegrable (fun y => betGain b γ x y * h θ x y) volume a c := by
  refine (ii_of_bdd (C := 4 + |b|) ?_ ?_ a c).mul_continuousOn (by unfold h; fun_prop)
  · unfold betGain
    have m3 := measurable_sgn_right x
    exact ((hγ.1.const_sub 1).add (hγ.1.mul (m3.const_mul _))).sub m3
  · intro y
    have e : betGain b γ x y = pay b 1 (γ y) (sgn x y) - sgn x y := by
      unfold betGain pay; ring
    rw [e]
    have := abs_pay_le b 1 (γ y) (sgn x y) (by norm_num) (hγ.2 y) (abs_sgn_le x y)
    have := abs_sgn_le x y
    calc _ ≤ |pay b 1 (γ y) (sgn x y)| + |sgn x y| := abs_sub _ _
      _ ≤ 4 + |b| := by linarith

lemma callGain_h_ii (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) (y a c : ℝ) :
    IntervalIntegrable (fun x => β x * (callGain b x y * h θ x y)) volume a c := by
  have : IntervalIntegrable (fun x => (β x * callGain b x y) * h θ x y) volume a c := by
    refine (ii_of_bdd (C := 2 + |b|) ?_ ?_ a c).mul_continuousOn (by unfold h; fun_prop)
    · unfold callGain
      exact hβ.1.mul (((measurable_sgn_left y).const_mul _).sub_const _)
    · intro x
      rw [abs_mul]
      have h1 : |β x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hβ.2 x]
      have h2 : |callGain b x y| ≤ 2 + |b| := by
        unfold callGain
        calc _ ≤ |(1 + b) * sgn x y| + |(1:ℝ)| := abs_sub _ _
          _ ≤ (1 + |b|) * 1 + 1 := by
              rw [abs_mul, abs_one]
              gcongr
              · simpa using abs_add_le 1 b
              · exact abs_sgn_le x y
          _ = 2 + |b| := by ring
      calc _ ≤ 1 * (2 + |b|) := by gcongr
        _ = _ := by ring
  simpa only [mul_assoc] using this

/-- The integral over the hands below `x`. -/
lemma Δ_low (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in (0:ℝ)..x, betGain b γ x y * h θ x y =
      b * (∫ y in (0:ℝ)..x, γ y) + b * θ * (1 - 2 * x) * ∫ y in (0:ℝ)..x, γ y * (1 - 2 * y) := by
  rw [intervalIntegral.integral_congr_ae (g := fun y => b * γ y + (b * θ * (1 - 2 * x)) * (γ y * (1 - 2 * y)))]
  · rw [intervalIntegral.integral_add ((strat_ii hγ _ _).const_mul _)
      ((strat_ii_s hγ _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · filter_upwards [ae_ne x] with y hy hyI
    have : y < x := by
      rw [uIoc_of_le hx] at hyI; exact lt_of_le_of_ne hyI.2 hy
    simp only [betGain, sgn, this, ite_true, h]; ring

/-- The integral over the hands above `x`. -/
lemma Δ_high (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) {x : ℝ} (hx : x ≤ 1) :
    ∫ y in x..1, betGain b γ x y * h θ x y =
      2 * ((1 - x) + θ * (1 - 2 * x) * (g 1 - g x)) - (b + 2) * (∫ y in x..1, γ y)
        - (b + 2) * θ * (1 - 2 * x) * ∫ y in x..1, γ y * (1 - 2 * y) := by
  have ih : IntervalIntegrable (fun y => 2 * h θ x y) volume x 1 :=
    (Continuous.intervalIntegrable (by unfold h; fun_prop) _ _)
  have i1 : IntervalIntegrable (fun y => (b + 2) * γ y) volume x 1 :=
    (strat_ii hγ _ _).const_mul _
  have i2 : IntervalIntegrable (fun y => ((b + 2) * θ * (1 - 2 * x)) * (γ y * (1 - 2 * y)))
      volume x 1 := (strat_ii_s hγ _ _).const_mul _
  rw [intervalIntegral.integral_congr_ae (g := fun y => 2 * h θ x y - (b + 2) * γ y -
      ((b + 2) * θ * (1 - 2 * x)) * (γ y * (1 - 2 * y)))]
  · rw [intervalIntegral.integral_sub (ih.sub i1) i2, intervalIntegral.integral_sub ih i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_h_y]
  · filter_upwards with y hyI
    have : x < y := by rw [uIoc_of_le hx] at hyI; exact hyI.1
    simp only [betGain, sgn, this, not_lt.mpr this.le, ite_false, ite_true, h]; ring

/-- `Δ = A + π + θ(1-2x) χ` on `[0,1]` (`(eq:pos-zd)`). -/
theorem Δ_eq (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Δ θ b γ x = A θ x + piF b γ x + θ * (1 - 2 * x) * chi b γ x := by
  unfold Δ
  rw [integral_μ_eq, ← integral_add_adjacent_intervals (betGain_h_ii θ b hγ x 0 x)
    (betGain_h_ii θ b hγ x x 1), Δ_low θ b hγ hx.1, Δ_high θ b hγ hx.2]
  unfold A piF chi g; ring

/-- The integral over the hands below `y`. -/
lemma z_low (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) {y : ℝ} (hy : 0 ≤ y) :
    ∫ x in (0:ℝ)..y, β x * (callGain b x y * h θ x y) =
      -(b + 2) * (∫ x in (0:ℝ)..y, β x) - (b + 2) * θ * (1 - 2 * y) *
        ∫ x in (0:ℝ)..y, β x * (1 - 2 * x) := by
  rw [intervalIntegral.integral_congr_ae (g := fun x => -(b + 2) * β x - ((b + 2) * θ * (1 - 2 * y)) *
      (β x * (1 - 2 * x)))]
  · rw [intervalIntegral.integral_sub ((strat_ii hβ _ _).const_mul _)
      ((strat_ii_s hβ _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · filter_upwards [ae_ne y] with x hx hxI
    have : x < y := by
      rw [uIoc_of_le hy] at hxI; exact lt_of_le_of_ne hxI.2 hx
    simp only [callGain, sgn, this, not_lt.mpr this.le, ite_true, ite_false, h]; ring

/-- The integral over the hands above `y`. -/
lemma z_high (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) {y : ℝ} (hy : y ≤ 1) :
    ∫ x in y..1, β x * (callGain b x y * h θ x y) =
      b * (∫ x in y..1, β x) + b * θ * (1 - 2 * y) * ∫ x in y..1, β x * (1 - 2 * x) := by
  rw [intervalIntegral.integral_congr_ae (g := fun x => b * β x + (b * θ * (1 - 2 * y)) * (β x * (1 - 2 * x)))]
  · rw [intervalIntegral.integral_add ((strat_ii hβ _ _).const_mul _)
      ((strat_ii_s hβ _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · filter_upwards with x hxI
    have : y < x := by rw [uIoc_of_le hy] at hxI; exact hxI.1
    simp only [callGain, sgn, this, ite_true, h]; ring

/-- `z = u + θ(1-2y) w` on `[0,1]` (`(eq:pos-zd)`). -/
theorem z_eq (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    z θ b β y = u b β y + θ * (1 - 2 * y) * w b β y := by
  unfold z
  rw [integral_μ_eq, ← integral_add_adjacent_intervals (callGain_h_ii θ b hβ y 0 y)
    (callGain_h_ii θ b hβ y y 1), z_low θ b hβ hy.1, z_high θ b hβ hy.2]
  unfold u w; ring

end

end VNGeneral.FgmPosBasic
