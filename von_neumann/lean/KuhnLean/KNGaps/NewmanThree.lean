import KuhnLean.KNGaps.NewmanThreeGains

/-!
# Theorem `thm:three`: the continuous three-player model

*Newman's Poker with Finitely Many Cards, and a Three-Player Model*, Section `sec:three`.
For `b > 0`, with `A(C) = √(((b+3)C² - b)/3)` and `B(C) = (C + √(C² + 3))/3`:

* `root_unique`: the equation `A(C)(2bC + 3C - b) = b(1 - B(C))` has exactly one root `C` in
  `(√(b/(b+3)), 1)`;
* `order`: for it, `0 < A < C < B < 1` (with `A = A(C)`, `B = B(C)`);
* `equilibrium`: betting iff `x < A` or `x > B`, against calling iff the hand exceeds `C` (both
  callers), is an equilibrium among all measurable `[0, 1]`-valued strategies;
* `indifferent`: a caller is indifferent between calling and folding with every hand in `[A, C]`;
* `value`: the first player's expected winnings are `V₃(b)`;
* `thm_three`: all of these together.

The game, the expectations and the gains are in `NewmanThreeGame`, their closed forms against
threshold strategies in `NewmanThreeGains`.
-/

open MeasureTheory Set KNGaps.NewmanThreeBase KNGaps.NewmanThreeGame KNGaps.NewmanThreeGains

noncomputable section

namespace KNGaps.NewmanThree

/-- `A(C) = √(((b+3)C² - b)/3)`. -/
def Af (b C : ℝ) : ℝ := √(((b + 3) * C ^ 2 - b) / 3)

/-- `B(C) = (C + √(C² + 3))/3`. -/
def Bf (C : ℝ) : ℝ := (C + √(C ^ 2 + 3)) / 3

/-- The paper's `V₃(b)`. -/
def V3 (b A B C : ℝ) : ℝ :=
  A * ((b + 3) * C ^ 2 - b - 1) + B ^ 3 - B - A ^ 3 + A + (b + 1) * (1 - B ^ 3) -
    b * C * (1 - B ^ 2) - (b + 1) * (1 - B)

/-- The left side minus the right side of the equation for `C`. -/
def phi (b C : ℝ) : ℝ := Af b C * (2 * b * C + 3 * C - b) - b * (1 - Bf C)

/-- The third player's expected gain from calling rather than folding with the hand `z`. -/
def callGain3 (b : ℝ) (β σ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x, ∫ y, (pay3 b β σ (fun _ => 1) x y z - pay3 b β σ (fun _ => 0) x y z) ∂μ ∂μ

/-- The third player's gain is the second player's with the roles exchanged. -/
lemma callGain3_eq (b : ℝ) (β σ : ℝ → ℝ) (z : ℝ) : callGain3 b β σ z = callGain b β σ z := rfl

/-! ### The root -/

section root

variable {b : ℝ} (hb : 0 < b)
include hb

lemma c0_sq : √(b / (b + 3)) ^ 2 = b / (b + 3) := Real.sq_sqrt (by positivity)

lemma c0_pos : 0 < √(b / (b + 3)) := Real.sqrt_pos.2 (by positivity)

lemma c0_lt_one : √(b / (b + 3)) < 1 :=
  (Real.sqrt_lt' one_pos).2 (by rw [one_pow, div_lt_one (by linarith)]; linarith)

/-- For `C ≥ √(b/(b+3))`: `(b+3)C² ≥ b`. -/
lemma ge_of_c0 {C : ℝ} (hC : √(b / (b + 3)) ≤ C) : b ≤ (b + 3) * C ^ 2 := by
  have h1 : √(b / (b + 3)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (c0_pos hb).le hC 2
  rw [c0_sq hb, div_le_iff₀ (by linarith)] at h1
  linarith

lemma lin_pos {C : ℝ} (hC0 : 0 ≤ C) (h : b ≤ (b + 3) * C ^ 2) : 0 < 2 * b * C + 3 * C - b := by
  by_contra hn
  have h1 : (2 * b + 3) * C ≤ b := by linarith
  have h2 : ((2 * b + 3) * C) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (2 * b + 3)),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ b + 3)]

omit hb in
lemma Bf_lt_one {C : ℝ} (hC : C < 1) : Bf C < 1 := by
  unfold Bf
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C ^ 2 + 3)
  have hs0 := Real.sqrt_nonneg (C ^ 2 + 3)
  nlinarith

omit hb in
lemma Bf_lt {C D : ℝ} (hC : 0 ≤ C) (hCD : C < D) : Bf C < Bf D := by
  unfold Bf
  have : √(C ^ 2 + 3) < √(D ^ 2 + 3) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

lemma Af_le {C D : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D) : Af b C ≤ Af b D := by
  unfold Af
  have h2 := pow_le_pow_left₀ hC hCD 2
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ b + 3)])

lemma phi_lt {C D : ℝ} (hC : √(b / (b + 3)) ≤ C) (hCD : C < D) : phi b C < phi b D := by
  have hC0 : 0 ≤ C := (c0_pos hb).le.trans hC
  have hl := lin_pos hb hC0 (ge_of_c0 hb hC)
  have hA := Af_le hb hC0 hCD.le
  have hA0 : 0 ≤ Af b C := Real.sqrt_nonneg _
  have hB := Bf_lt hC0 hCD
  unfold phi
  have h1 : Af b C * (2 * b * C + 3 * C - b) ≤ Af b D * (2 * b * D + 3 * D - b) :=
    mul_le_mul hA (by nlinarith) hl.le (hA0.trans hA)
  nlinarith

lemma phi_c0 : phi b (√(b / (b + 3))) < 0 := by
  have hA : Af b (√(b / (b + 3))) = 0 := by
    unfold Af
    rw [c0_sq hb, mul_div_cancel₀ _ (by linarith : (b + 3) ≠ 0), sub_self, zero_div,
      Real.sqrt_zero]
  unfold phi
  rw [hA]
  have := Bf_lt_one (c0_lt_one hb)
  nlinarith

lemma phi_one : 0 < phi b 1 := by
  have hA : Af b 1 = 1 := by
    unfold Af
    rw [show ((b + 3) * (1 : ℝ) ^ 2 - b) / 3 = 1 by ring, Real.sqrt_one]
  have hB : Bf 1 = 1 := by
    unfold Bf
    rw [show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  unfold phi
  rw [hA, hB]
  linarith

/-- **The root.** The equation `A(C)(2bC + 3C - b) = b(1 - B(C))` has exactly one root in
`(√(b/(b+3)), 1)`. -/
theorem root_unique : ∃! C, C ∈ Ioo (√(b / (b + 3))) 1 ∧
    Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C) := by
  have hcont : ContinuousOn (phi b) (Icc (√(b / (b + 3))) 1) := by
    unfold phi Af Bf
    fun_prop
  obtain ⟨C, hC, hphi⟩ := intermediate_value_Ioo (c0_lt_one hb).le hcont
    ⟨phi_c0 hb, phi_one hb⟩
  refine ⟨C, ⟨hC, by unfold phi at hphi; linarith⟩, ?_⟩
  rintro D ⟨hD, hDe⟩
  have hphiD : phi b D = 0 := by unfold phi; linarith
  rcases lt_trichotomy D C with h | h | h
  · exact absurd (phi_lt hb hD.1.le h) (by rw [hphi, hphiD]; exact lt_irrefl 0)
  · exact h
  · exact absurd (phi_lt hb hC.1.le h) (by rw [hphi, hphiD]; exact lt_irrefl 0)

end root

/-! ### The thresholds -/

section facts

variable {b C : ℝ} (hb : 0 < b) (hC : C ∈ Ioo (√(b / (b + 3))) 1)
include hb hC

lemma C_pos : 0 < C := (c0_pos hb).trans hC.1

lemma gt_of_c0 : b < (b + 3) * C ^ 2 := by
  have h1 : √(b / (b + 3)) ^ 2 < C ^ 2 := pow_lt_pow_left₀ hC.1 (c0_pos hb).le two_ne_zero
  rw [c0_sq hb, div_lt_iff₀ (by linarith)] at h1
  linarith

lemma A_sq : 3 * Af b C ^ 2 = (b + 3) * C ^ 2 - b := by
  unfold Af
  rw [Real.sq_sqrt (by linarith [gt_of_c0 hb hC])]
  ring

omit hb hC in
lemma B_eq (C : ℝ) : 3 * Bf C ^ 2 - 2 * C * Bf C - 1 = 0 := by
  unfold Bf
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C ^ 2 + 3)
  linear_combination (1 / 3 : ℝ) * hs

/-- `0 < A < C < B < 1`. -/
theorem order : 0 < Af b C ∧ Af b C < C ∧ C < Bf C ∧ Bf C < 1 := by
  have hC0 := C_pos hb hC
  have hA0 : 0 < Af b C := Real.sqrt_pos.2 (by linarith [gt_of_c0 hb hC])
  have hA2 := A_sq hb hC
  refine ⟨hA0, ?_, ?_, Bf_lt_one hC.2⟩
  · have hC2 : C ^ 2 < 1 := by nlinarith [hC.2]
    have h3 : 0 < b * (1 - C ^ 2) := mul_pos hb (by linarith)
    nlinarith
  · unfold Bf
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C ^ 2 + 3)
    have hs0 := Real.sqrt_nonneg (C ^ 2 + 3)
    nlinarith [hC.2]

end facts

/-! ### The signs of the gains -/

section signs

variable {b C : ℝ} (hb : 0 < b) (hC : C ∈ Ioo (√(b / (b + 3))) 1)
  (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C))
include hb hC

lemma sign1 {u x : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    (u - betS (Af b C) (Bf C) x) * gain1 b C x ≤ 0 := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  have hA2 := A_sq hb hC
  have hB2 := B_eq C
  have hC0 := C_pos hb hC
  have g2 : ∀ x, b * (3 * x ^ 2 - 2 * C * x - 1) = b * ((x - Bf C) * (3 * x + 3 * Bf C - 2 * C)) :=
    fun x => by linear_combination b * hB2
  unfold betS gain1
  split_ifs with h1 h2 h3 h2 h3 <;> try rw [g2]
  · have : 0 ≤ (b + 3) * C ^ 2 - b - 3 * x ^ 2 := by nlinarith [hx.1]
    nlinarith
  · linarith
  · linarith
  · have : 0 ≤ b * ((x - Bf C) * (3 * x + 3 * Bf C - 2 * C)) :=
      mul_nonneg hb.le (mul_nonneg (by linarith) (by linarith))
    nlinarith
  · have : (b + 3) * C ^ 2 - b - 3 * x ^ 2 ≤ 0 := by nlinarith [hx.1]
    nlinarith
  · have : b * ((x - Bf C) * (3 * x + 3 * Bf C - 2 * C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb.le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    nlinarith

include he

lemma sign2 {u y : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) :
    (u - callS C y) * (Lb (Af b C) (Bf C) y * Hc b C y -
      b * (Af b C + 1 - Bf C - Lb (Af b C) (Bf C) y)) ≤ 0 := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  have hC0 := C_pos hb hC
  have hl := lin_pos hb hC0.le (gt_of_c0 hb hC).le
  set A := Af b C
  set B := Bf C
  unfold Lb Hc callS
  rcases le_or_gt y A with hyA | hyA
  · rw [min_eq_left hyA, max_eq_right (by linarith), ite_eq_left (show y ≤ C by linarith),
      ite_eq_right (show ¬ C < y by linarith)]
    have : (y + 0) * ((b + 3) * C - b * (1 - C)) - b * (A + 1 - B - (y + 0)) =
        (y - A) * (2 * b * C + 3 * C - b + b) := by linear_combination he
    rw [this]
    have : (y - A) * (2 * b * C + 3 * C - b + b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith
  rcases le_or_gt y C with hyC | hyC
  · rw [min_eq_right hyA.le, max_eq_right (by linarith), ite_eq_left hyC, ite_eq_right (show ¬ C < y by linarith)]
    have : (A + 0) * ((b + 3) * C - b * (1 - C)) - b * (A + 1 - B - (A + 0)) = 0 := by
      linear_combination he
    rw [this]; simp
  rw [min_eq_right hyA.le, ite_eq_right (not_le.2 hyC), ite_eq_left hyC]
  have hH : 0 < (b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y) := by nlinarith
  rcases le_or_gt y B with hyB | hyB
  · rw [max_eq_right (by linarith)]
    have : (A + 0) * ((b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y)) - b * (A + 1 - B - (A + 0)) =
        A * ((3 * b + 3) * (y - C)) := by linear_combination he
    rw [this]
    have : 0 ≤ A * ((3 * b + 3) * (y - C)) :=
      mul_nonneg hA0.le (mul_nonneg (by linarith) (by linarith))
    nlinarith [hu.2]
  · rw [max_eq_left (by linarith)]
    have : (A + (y - B)) * ((b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y)) -
        b * (A + 1 - B - (A + (y - B))) = A * ((3 * b + 3) * (y - C)) +
        (y - B) * ((b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y) + b) := by
      linear_combination he
    rw [this]
    have : 0 ≤ A * ((3 * b + 3) * (y - C)) +
        (y - B) * ((b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y) + b) :=
      add_nonneg (mul_nonneg hA0.le (mul_nonneg (by linarith) (by linarith)))
        (mul_nonneg (by linarith) (by linarith))
    nlinarith [hu.2]

end signs

/-! ### The theorem -/

section main

variable {b C : ℝ} (hb : 0 < b) (hC : C ∈ Ioo (√(b / (b + 3))) 1)
  (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C))
include hb hC

/-- The first player's gain from betting, `(b+3)C² - b - 3x²` for `x ≤ C` and
`b(3x² - 2Cx - 1)` for `x > C`. -/
theorem betGain_closed {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    betGain b (callS C) (callS C) x = gain1 b C x :=
  betGain_eq b (C_pos hb hC) hC.2 hx

/-- The paper's `G(y)`: for `A ≤ y ≤ B`, the second player's gain from calling is
`A((b+3)C + (2b+3)(y-C)⁺ - b(1 - max(y, C))) - b(1 - B)`. -/
theorem callGain_closed {y : ℝ} (hy : y ∈ Icc (Af b C) (Bf C)) :
    callGain b (betS (Af b C) (Bf C)) (callS C) y =
      Af b C * ((b + 3) * C + (2 * b + 3) * max (y - C) 0 - b * (1 - max y C)) -
        b * (1 - Bf C) := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  rw [callGain_eq b hA0.le (hAC.trans hCB).le hB1.le (C_pos hb hC) hC.2
    ⟨hA0.le.trans hy.1, hy.2.trans hB1.le⟩]
  unfold Lb Hc
  rw [min_eq_right hy.1, max_eq_right (by linarith [hy.2])]
  rcases le_or_gt y C with hyC | hyC
  · rw [ite_eq_left hyC, max_eq_right (by linarith), max_eq_right hyC]; ring
  · rw [ite_eq_right (not_le.2 hyC), max_eq_left (by linarith), max_eq_left hyC.le]; ring

include he

/-- **Indifference.** A caller gains nothing by calling rather than folding with every hand in
`[A, C]`. -/
theorem indifferent {y : ℝ} (hy : y ∈ Icc (Af b C) C) :
    callGain b (betS (Af b C) (Bf C)) (callS C) y = 0 := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  rw [callGain_closed hb hC ⟨hy.1, hy.2.trans hCB.le⟩, max_eq_right (by linarith [hy.2]),
    max_eq_right hy.2]
  linear_combination he

/-- **The equilibrium.** -/
theorem equilibrium : IsEquilibrium b (betS (Af b C) (Bf C)) (callS C) (callS C) := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  have hC0 := C_pos hb hC
  have hβ := isStrat_betS (Af b C) (Bf C)
  have hσ := isStrat_callS C
  have dev2 : ∀ σ', IsStrat σ' →
      E2 b (betS (Af b C) (Bf C)) σ' (callS C) ≤ E2 b (betS (Af b C) (Bf C)) (callS C) (callS C) :=
    fun σ' hσ' => E2_dev hb hβ hσ hσ' hσ fun y hy => by
      rw [callGain_eq b hA0.le (hAC.trans hCB).le hB1.le hC0 hC.2 hy]
      exact sign2 hb hC he (hσ'.2 y)
  refine ⟨hβ, hσ, hσ, fun β' hβ' => ?_, dev2, fun τ' hτ' => ?_⟩
  · exact E1_dev hb hβ hβ' hσ hσ fun x hx => by
      rw [betGain_eq b hC0 hC.2 hx]
      exact sign1 hb hC (hβ'.2 x) hx
  · rw [E3_eq hb hβ hσ hτ', E3_eq hb hβ hσ hσ]
    exact dev2 τ' hτ'

omit he in
/-- **The value.** The first player's expected winnings are `V₃(b)`. -/
theorem value : E1 b (betS (Af b C) (Bf C)) (callS C) (callS C) = V3 b (Af b C) (Bf C) C := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := order hb hC
  have hC0 := C_pos hb hC
  set A := Af b C
  set B := Bf C
  have h0 := good_pay1 hb (isStrat_const le_rfl zero_le_one) (isStrat_callS C) (isStrat_callS C)
  have h1 := good_sub (good_pay1 hb (isStrat_const zero_le_one le_rfl) (isStrat_callS C)
    (isStrat_callS C)) h0
  have e : pay1 b (betS A B) (callS C) (callS C) = fun x y z =>
      pay1 b (fun _ => 0) (callS C) (callS C) x y z + betS A B x *
        (pay1 b (fun _ => 1) (callS C) (callS C) x y z -
          pay1 b (fun _ => 0) (callS C) (callS C) x y z) := by
    funext x y z; simp only [pay1]; ring
  unfold E1; rw [e, E_mix h0 h1, intU]
  have hI : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ y, ∫ z, pay1 b (fun _ => 0) (callS C) (callS C) x y z ∂μ ∂μ) +
      betS A B x * ∫ y, ∫ z, (pay1 b (fun _ => 1) (callS C) (callS C) x y z -
        pay1 b (fun _ => 0) (callS C) (callS C) x y z) ∂μ ∂μ =
      3 * x ^ 2 - 1 + betS A B x * gain1 b C x := fun x hx => by
    rw [checkPay_eq b _ _ (Ioo_subset_Icc_self hx)]
    exact congrArg _ (congrArg _ (betGain_eq b hC0 hC.2 (Ioo_subset_Icc_self hx)))
  rw [int3c (g1 := fun _ => (b + 3) * C ^ 2 - (b + 1)) (g2 := fun x => 3 * x ^ 2 - 1)
    (g3 := fun x => (3 * b + 3) * x ^ 2 - 2 * b * C * x - (b + 1))
    hA0.le (hAC.trans hCB).le hB1.le (by fun_prop) (by fun_prop) (by fun_prop)]
  · have i3 : ∫ x in B..1, ((3 * b + 3) * x ^ 2 - 2 * b * C * x - (b + 1)) =
        (b + 1) * (1 - B ^ 3) - b * C * (1 - B ^ 2) - (b + 1) * (1 - B) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => (b + 1) * x ^ 3 - b * C * x ^ 2 - (b + 1) * x)
        (fun x _ => by
          have h := (((hasDerivAt_pow 3 x).const_mul (b + 1)).sub
            ((hasDerivAt_pow 2 x).const_mul (b * C))).sub ((hasDerivAt_id x).const_mul (b + 1))
          convert h using 1
          · funext y; simp only [Pi.sub_apply, id]
          · simp; ring)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [i3]
    simp
    unfold V3
    ring
  · intro x hx
    rw [hI x ⟨hx.1, hx.2.trans (by linarith)⟩]
    unfold betS gain1
    rw [ite_eq_left hx.2, ite_eq_left (by linarith [hx.2])]; ring
  · intro x hx
    rw [hI x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    unfold betS
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2])]; ring
  · intro x hx
    rw [hI x ⟨by linarith [hx.1], hx.2⟩]
    unfold betS gain1
    rw [ite_eq_right (by linarith [hx.1]), ite_eq_left hx.1, ite_eq_right (by linarith [hx.1])]; ring

end main

/-- **Theorem `thm:three`.** For every `b > 0`, the equation `A(C)(2bC + 3C - b) = b(1 - B(C))`
has exactly one root `C` in `(√(b/(b+3)), 1)`; for it, with `A = A(C)` and `B = B(C)`:
`0 < A < C < B < 1`; betting iff `x < A` or `x > B`, against calling iff the hand exceeds `C`
(second and third players), is an equilibrium against all measurable `[0, 1]`-valued
strategies; the first player's gain from betting is `(b+3)C² - b - 3x²` on `[0, C]` and
`b(3x² - 2Cx - 1)` on `(C, 1]`; the second player's gain from calling is the paper's `G(y)` on
`[A, B]` and vanishes on `[A, C]`, as does the third player's (`callGain3`); and the first player's expected winnings are `V₃(b)`. -/
theorem thm_three {b : ℝ} (hb : 0 < b) :
    (∃! C, C ∈ Ioo (√(b / (b + 3))) 1 ∧ Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) ∧
    ∀ C, C ∈ Ioo (√(b / (b + 3))) 1 → Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C) →
      (0 < Af b C ∧ Af b C < C ∧ C < Bf C ∧ Bf C < 1) ∧
      IsEquilibrium b (betS (Af b C) (Bf C)) (callS C) (callS C) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, betGain b (callS C) (callS C) x = gain1 b C x) ∧
      (∀ y ∈ Icc (Af b C) (Bf C), callGain b (betS (Af b C) (Bf C)) (callS C) y =
        Af b C * ((b + 3) * C + (2 * b + 3) * max (y - C) 0 - b * (1 - max y C)) -
          b * (1 - Bf C)) ∧
      (∀ y ∈ Icc (Af b C) C, callGain b (betS (Af b C) (Bf C)) (callS C) y = 0) ∧
      (∀ z ∈ Icc (Af b C) C, callGain3 b (betS (Af b C) (Bf C)) (callS C) z = 0) ∧
      E1 b (betS (Af b C) (Bf C)) (callS C) (callS C) = V3 b (Af b C) (Bf C) C :=
  ⟨root_unique hb, fun _ hC he => ⟨order hb hC, equilibrium hb hC he,
    fun _ hx => betGain_closed hb hC hx, fun _ hy => callGain_closed hb hC hy,
    fun _ hy => indifferent hb hC he hy, fun _ hz => indifferent hb hC he hz, value hb hC⟩⟩

end KNGaps.NewmanThree
