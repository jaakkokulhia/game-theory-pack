import KuhnLean.KNGaps.NewmanThreeGame

/-!
# The continuous three-player model: the gains against threshold strategies

For the threshold profile of Theorem `thm:three` (the first player bets iff `x < A` or `x > B`,
the others call iff their hands exceed `C`) the gains of `NewmanThreeGame` in closed form:

* `checkPay_eq`: checking with the hand `x` wins `3x² - 1` on average.
* `betGain_eq`: betting rather than checking gains `(b+3)C² - b - 3x²` for `x ≤ C` and
  `b(3x² - 2Cx - 1)` for `x ≥ C`.
* `callGain_eq`: calling rather than folding gains `L(y) Hc(y) - b (A + 1 - B - L(y))`, where
  `L(y)` is the probability that the first player bets with a hand below `y` and `Hc(y)` is the
  expected gain from calling against such a hand.
* `E1_eq`: the first player's expected winnings as an integral over the own hand.
-/

open MeasureTheory Set KNGaps.NewmanThreeBase KNGaps.NewmanThreeGame

noncomputable section

namespace KNGaps.NewmanThreeGains

/-- The first player's threshold strategy: bet iff `x < A` or `x > B`. -/
def betS (A B : ℝ) (x : ℝ) : ℝ := if x < A then 1 else if B < x then 1 else 0

/-- The callers' threshold strategy: call iff the hand exceeds `C`. -/
def callS (C : ℝ) (y : ℝ) : ℝ := if C < y then 1 else 0

/-- The probability that the first player bets with a hand below `y`. -/
def Lb (A B y : ℝ) : ℝ := min y A + max (y - B) 0

/-- A caller's expected gain from calling, given that the first player's hand is below `y`
(the third player calling iff `z > C`). -/
def Hc (b C y : ℝ) : ℝ :=
  if y ≤ C then (b + 3) * C - b * (1 - C) else (b + 3) * C + (2 * b + 3) * (y - C) - b * (1 - y)

/-- The first player's gain from betting, in closed form. -/
def gain1 (b C x : ℝ) : ℝ := if x ≤ C then (b + 3) * C ^ 2 - b - 3 * x ^ 2
  else b * (3 * x ^ 2 - 2 * C * x - 1)

lemma isStrat_betS (A B : ℝ) : IsStrat (betS A B) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold betS
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  · unfold betS; split_ifs <;> norm_num

lemma isStrat_callS (C : ℝ) : IsStrat (callS C) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold callS
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · unfold callS; split_ifs <;> norm_num

/-- Pointwise evaluation on a piece: unfold and decide every comparison. -/
macro "pw" : tactic =>
  `(tactic| (simp only [pay1, pay2, chk, one, both, callS, betS]; split_ifs <;>
    (first | (exfalso; linarith) | ring)))

theorem checkPay_eq (b : ℝ) (σ τ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, ∫ z, pay1 b (fun _ => 0) σ τ x y z ∂μ ∂μ = 3 * x ^ 2 - 1 := by
  simp only [intU]
  rw [int2 hx.1 hx.2 (v1 := 2 * x + -1 * (1 - x)) (v2 := -1 * x + -1 * (1 - x))]
  · ring
  · rintro y ⟨hy1, hy2⟩
    rw [int2 hx.1 hx.2 (v1 := 2) (v2 := -1)]
    · rintro z ⟨hz1, hz2⟩; pw
    · rintro z ⟨hz1, hz2⟩; pw
  · rintro y ⟨hy1, hy2⟩
    rw [int2 hx.1 hx.2 (v1 := -1) (v2 := -1)]
    · rintro z ⟨hz1, hz2⟩; pw
    · rintro z ⟨hz1, hz2⟩; pw

theorem betGain_eq (b : ℝ) {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : betGain b (callS C) (callS C) x = gain1 b C x := by
  unfold betGain gain1
  simp only [intU]
  split_ifs with hxC
  · rw [int3 hx.1 hxC hC1.le (v1 := 0 * x + 3 * (C - x) + -b * (1 - C))
      (v2 := 3 * x + 3 * (C - x) + -b * (1 - C)) (v3 := -b * x + -b * (C - x) + -b * (1 - C))]
    · ring
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hx.1 hxC hC1.le (v1 := 0) (v2 := 3) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hx.1 hxC hC1.le (v1 := 3) (v2 := 3) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hx.1 hxC hC1.le (v1 := -b) (v2 := -b) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
  · replace hxC := not_le.mp hxC
    rw [int3 hC0.le hxC.le hx.2 (v1 := 0 * C + b * (x - C) + -b * (1 - x))
      (v2 := b * C + (2 * b) * (x - C) + -b * (1 - x))
      (v3 := -b * C + -b * (x - C) + -b * (1 - x))]
    · ring
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hC0.le hxC.le hx.2 (v1 := 0) (v2 := b) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hC0.le hxC.le hx.2 (v1 := b) (v2 := 2 * b) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
    · rintro y ⟨hy1, hy2⟩
      rw [int3 hC0.le hxC.le hx.2 (v1 := -b) (v2 := -b) (v3 := -b)]
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw
      · rintro z ⟨hz1, hz2⟩; pw

/-- Integrating against the first player's threshold strategy. -/
theorem xint {A B : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (P Q : ℝ) :
    ∫ x in (0 : ℝ)..1, betS A B x * (if x < y then P else Q) =
      Lb A B y * P + (A + 1 - B - Lb A B y) * Q := by
  unfold Lb
  rcases le_or_gt y A with hyA | hyA
  · rw [int4 hy.1 hyA hAB hB1 (v1 := P) (v2 := Q) (v3 := 0) (v4 := Q),
      min_eq_left hyA, max_eq_right (by linarith)]
    · ring
    all_goals (rintro x ⟨hx1, hx2⟩; pw)
  rcases le_or_gt y B with hyB | hyB
  · rw [int3 hA0 hAB hB1 (v1 := P) (v2 := 0) (v3 := Q),
      min_eq_right hyA.le, max_eq_right (by linarith)]
    · ring
    all_goals (rintro x ⟨hx1, hx2⟩; pw)
  · rw [int4 hA0 hAB hyB.le hy.2 (v1 := P) (v2 := 0) (v3 := P) (v4 := Q),
      min_eq_right hyA.le, max_eq_left (by linarith)]
    · ring
    all_goals (rintro x ⟨hx1, hx2⟩; pw)

theorem callGain_eq (b : ℝ) {A B C : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ 1)
    (hC0 : 0 < C) (hC1 : C < 1) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    callGain b (betS A B) (callS C) y =
      Lb A B y * Hc b C y - b * (A + 1 - B - Lb A B y) := by
  have hz : ∀ x, ∫ z, (pay2 b (betS A B) (fun _ => 1) (callS C) x y z -
      pay2 b (betS A B) (fun _ => 0) (callS C) x y z) ∂μ =
      betS A B x * (if x < y then Hc b C y else -b) := by
    intro x
    rw [intU]
    unfold Hc
    rcases le_or_gt y C with hyC | hyC
    · rw [int3 hy.1 hyC hC1.le (v1 := betS A B x * (if x < y then b + 3 else -b))
        (v2 := betS A B x * (if x < y then b + 3 else -b)) (v3 := betS A B x * (-b)),
        ite_eq_left hyC]
      · split_ifs <;> ring
      all_goals (rintro z ⟨hz1, hz2⟩; pw)
    · rw [int3 hC0.le hyC.le hy.2 (v1 := betS A B x * (if x < y then b + 3 else -b))
        (v2 := betS A B x * (if x < y then 2 * b + 3 else -b)) (v3 := betS A B x * (-b)),
        ite_eq_right (not_le.2 hyC)]
      · split_ifs <;> ring
      all_goals (rintro z ⟨hz1, hz2⟩; pw)
  unfold callGain
  simp only [hz]
  rw [intU, xint hA0 hAB hB1 hy]
  ring

end KNGaps.NewmanThreeGains
