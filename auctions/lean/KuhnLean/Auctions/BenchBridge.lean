import KuhnLean.Auctions.Bench
import KuhnLean.Auctions.MixedEq

/-!
# Theorem `mx:thm:cont` for the symmetric equilibrium of the general model

`Auctions.MixedModel` (the model of Section `mx:sec:eq`: behavioural strategies, `expPay`, sorted
strategies, symmetric equilibria `IsSymEq`) and `Auctions.MixedEq` (Theorem `mx:thm:eq`: with ties
lost, the strategies that are symmetric equilibria are those that agree on `X × X` with the sorted
strategy `sigmaStar x` with the numbers of the recursion) are the files of Section `mx:sec:eq`.
This file connects them with `Auctions.BenchModel`:

* `sigma x` is `MixedEq.sigmaStar x`, hence a symmetric equilibrium (`sigma_isSymEq`);
* `payoff x v` is the average of the model's expected payoffs `expPay .N x σ v b` over the bids of
  the value `v` (`payoff_eq_expPay`);
* for every symmetric equilibrium `σ` (ties lost, rational probabilities), the expected payment
  `payment x σ` and the expected payoff before the value is known `payoffBefore x σ`, defined in
  the model, are `E x` and `Pi x`, and the payoff of the value `x` is `payoff x x`; so Theorem
  `mx:thm:cont`(d) holds for "the expected payment of a bidder in this equilibrium" in the sense
  of the model (`thm_cont_d_isSymEq`).
-/

namespace Auctions.BenchBridge

open Auctions.MixedDefs Auctions.BenchBasic Auctions.BenchModel Finset

/-- `σ` is the sorted strategy (`mx:eq:sorted`) of `Auctions.MixedModel` with `G k = H(k - 1)`. -/
theorem sigma_eq_sorted (x : ℕ) : sigma x = MixedModel.sorted (K := ℚ) (Hm x) := by
  funext v k
  rfl

/-- `σ` is the strategy `σ*` of Theorem `mx:thm:eq` in `Auctions.MixedEq`. -/
theorem sigma_eq_sigmaStar (x : ℕ) : sigma x = MixedEq.sigmaStar x := sigma_eq_sorted x

/-- `σ` is a behavioural strategy: every `σ(v)` is a probability vector on `X`. -/
theorem isStrategy_sigma (x : ℕ) : MixedModel.IsStrategy x (sigma x) :=
  fun v hv => ⟨fun b _ => sigma_nonneg x v b, sum_sigma_eq_one hv⟩

/-- `σ` is a symmetric equilibrium when ties are lost (Theorem `mx:thm:eq`, existence, from
`Auctions.MixedEq`). -/
theorem sigma_isSymEq (x : ℕ) : MixedModel.IsSymEq .N x (sigma x) := by
  rw [sigma_eq_sigmaStar]; exact MixedEq.existence x

/-- The count `L(b)` of the model for `σ` is `H(b - 1)`. -/
theorem L_sigma (x b : ℕ) : MixedModel.L x (sigma x) b = Hm x b := by
  unfold MixedModel.L MixedModel.c
  simp_rw [sum_sigma_values]
  exact sum_c_eq x b

/-- The expected payoff of the value `v` that bids `b ≤ x` against `σ`, ties lost, is
`v · win x b - b`. -/
theorem expPay_sigma {x v b : ℕ} (hb : b ≤ x) :
    MixedModel.expPay .N x (sigma x) v b = v * win x b - b := by
  rw [MixedModel.expPay_eq (isStrategy_sigma x) v hb, MixedModel.U_N, L_sigma, win_eq]
  have hS : (x : ℚ) + 1 ≠ 0 := by positivity
  field_simp

/-- `payoff x v = Σ_b σ(v)(b) · expPay .N x σ v b`. -/
theorem payoff_eq_expPay (x v : ℕ) :
    payoff x v = ∑ b ∈ range (x + 1), sigma x v b * MixedModel.expPay .N x (sigma x) v b := by
  unfold payoff
  refine sum_congr rfl (fun b hb => ?_)
  rw [expPay_sigma (Nat.lt_succ_iff.mp (mem_range.mp hb))]

/-- The expected payment of a bidder that uses the strategy `σ`, its value uniform on `X`. -/
def payment (x : ℕ) (σ : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ range (x + 1), ∑ b ∈ range (x + 1), σ v b * b) / (x + 1)

/-- The expected payoff of the value `v` of a bidder that uses `σ` against a rival that uses `σ`,
ties lost. -/
def valuePayoff (x : ℕ) (σ : ℕ → ℕ → ℚ) (v : ℕ) : ℚ :=
  ∑ b ∈ range (x + 1), σ v b * MixedModel.expPay .N x σ v b

/-- The expected payoff of a bidder that uses `σ` against a rival that uses `σ`, ties lost, before
it learns its value. -/
def payoffBefore (x : ℕ) (σ : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ range (x + 1), valuePayoff x σ v) / (x + 1)

theorem payment_sigma (x : ℕ) : payment x (sigma x) = E x := rfl

theorem valuePayoff_sigma (x v : ℕ) : valuePayoff x (sigma x) v = payoff x v :=
  (payoff_eq_expPay x v).symm

theorem payoffBefore_sigma (x : ℕ) : payoffBefore x (sigma x) = Pi x := by
  unfold payoffBefore Pi
  simp_rw [valuePayoff_sigma]

section Equilibrium

variable {x : ℕ} {σ : ℕ → ℕ → ℚ}

theorem agree_of_isSymEq (h : MixedModel.IsSymEq .N x σ) :
    ∀ v ≤ x, ∀ k ≤ x, σ v k = sigma x v k := by
  rw [sigma_eq_sigmaStar]; exact (MixedEq.thm16 x σ).mp h

theorem expPay_of_isSymEq (h : MixedModel.IsSymEq .N x σ) (v b : ℕ) :
    MixedModel.expPay .N x σ v b = MixedModel.expPay .N x (sigma x) v b := by
  have hσ := agree_of_isSymEq h
  unfold MixedModel.expPay
  congr 1
  refine sum_congr rfl fun u hu => sum_congr rfl fun b' hb' => ?_
  rw [hσ u (by have := mem_range.mp hu; omega) b' (by have := mem_range.mp hb'; omega)]

/-- In every symmetric equilibrium (ties lost), the expected payment of a bidder is `E`. -/
theorem payment_of_isSymEq (h : MixedModel.IsSymEq .N x σ) : payment x σ = E x := by
  have hσ := agree_of_isSymEq h
  rw [← payment_sigma]
  unfold payment
  congr 1
  refine sum_congr rfl fun v hv => sum_congr rfl fun b hb => ?_
  rw [hσ v (by have := mem_range.mp hv; omega) b (by have := mem_range.mp hb; omega)]

/-- In every symmetric equilibrium (ties lost), the payoff of the value `v ≤ x` is `payoff x v`. -/
theorem valuePayoff_of_isSymEq (h : MixedModel.IsSymEq .N x σ) {v : ℕ} (hv : v ≤ x) :
    valuePayoff x σ v = payoff x v := by
  have hσ := agree_of_isSymEq h
  rw [← valuePayoff_sigma]
  unfold valuePayoff
  refine sum_congr rfl fun b hb => ?_
  rw [hσ v hv b (by have := mem_range.mp hb; omega), expPay_of_isSymEq h]

/-- In every symmetric equilibrium (ties lost), the expected payoff before the value is known is
`Π`. -/
theorem payoffBefore_of_isSymEq (h : MixedModel.IsSymEq .N x σ) : payoffBefore x σ = Pi x := by
  rw [← payoffBefore_sigma]
  unfold payoffBefore
  congr 1
  refine sum_congr rfl fun v hv => ?_
  rw [valuePayoff_of_isSymEq h (by have := mem_range.mp hv; omega), valuePayoff_sigma]

/-- Theorem `mx:thm:cont`(d) for an arbitrary symmetric equilibrium `σ` of the model (ties lost,
`x ≥ 2`): the expected payment, the expected payoff before the value is known, and the payoff of
the value `x` satisfy the bounds of `Auctions.Bench.thm_cont`. -/
theorem thm_cont_d_isSymEq (hx : 2 ≤ x) (h : MixedModel.IsSymEq .N x σ) :
    ((x : ℝ) / 6 + Real.log x / 4 - 13 / 3 < payment x σ ∧
      (payment x σ : ℝ) < x / 6 + Real.log x / 4 + 25 / 9) ∧
    ((x : ℝ) / 6 - Real.log x / 4 - 71 / 18 < payoffBefore x σ ∧
      (payoffBefore x σ : ℝ) < x / 6 - Real.log x / 4 + 14 / 3) ∧
    ((x : ℝ) - T x - 1 ≤ valuePayoff x σ x ∧ (valuePayoff x σ x : ℝ) < x - T x) := by
  rw [payment_of_isSymEq h, payoffBefore_of_isSymEq h, valuePayoff_of_isSymEq h le_rfl]
  exact ⟨Bench.thm_cont_E hx, Bench.thm_cont_Pi hx, Bench.thm_cont_top hx⟩

end Equilibrium

end Auctions.BenchBridge
