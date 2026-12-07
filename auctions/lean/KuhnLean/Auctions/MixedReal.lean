import KuhnLean.Auctions.MixedEq

/-!
# Theorem `mx:thm:eq` for real-valued behavioural strategies

The paper's strategies are probability distributions with real entries. `MixedEq.thm16` is stated
for rational entries; this file transfers it.

* `isSymEq_ratCast`: a rational strategy is a symmetric equilibrium iff it is one when its entries
  are read in any linearly ordered field `K` (e.g. `ℝ`).
* `thm16_real`: a real-valued strategy is a symmetric equilibrium (ties lost) iff it agrees on
  `X × X` with the sorted strategy `σ*` of the recursion;
* `thm16_existsUnique_real`: exactly one symmetric equilibrium among real-valued strategies on
  `X × X`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Auctions.MixedReal

open Auctions.MixedModel Auctions.MixedEq

section Transfer
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem tieShare_ratCast (r : TieRule) : ((tieShare r : ℚ) : K) = tieShare r := by
  cases r <;> simp [tieShare]

theorem winProb_ratCast (r : TieRule) (b b' : ℕ) :
    ((winProb r b b' : ℚ) : K) = winProb r b b' := by
  unfold winProb
  split_ifs <;> simp [tieShare_ratCast]

theorem pay_ratCast (r : TieRule) (v b b' : ℕ) : ((pay r v b b' : ℚ) : K) = pay r v b b' := by
  unfold pay
  push_cast [winProb_ratCast]
  rfl

theorem expPay_ratCast (r : TieRule) (x : ℕ) (σ : ℕ → ℕ → ℚ) (v b : ℕ) :
    expPay r x (fun v b => (σ v b : K)) v b = ((expPay r x σ v b : ℚ) : K) := by
  unfold expPay
  push_cast [pay_ratCast]
  rfl

theorem isStrategy_ratCast {x : ℕ} {σ : ℕ → ℕ → ℚ} :
    IsStrategy x (fun v b => (σ v b : K)) ↔ IsStrategy x σ := by
  unfold IsStrategy
  refine forall₂_congr fun v _ => and_congr (forall₂_congr fun b _ => Rat.cast_nonneg) ?_
  rw [← Rat.cast_sum, ← Rat.cast_one, Rat.cast_inj]

/-- A rational strategy is a symmetric equilibrium iff it is one with its entries read in `K`. -/
theorem isSymEq_ratCast {r : TieRule} {x : ℕ} {σ : ℕ → ℕ → ℚ} :
    IsSymEq r x (fun v b => (σ v b : K)) ↔ IsSymEq r x σ := by
  unfold IsSymEq
  rw [isStrategy_ratCast]
  refine and_congr Iff.rfl (forall₂_congr fun v _ => forall₂_congr fun b _ => ?_)
  simp only [expPay_ratCast, Rat.cast_le, Rat.cast_pos]

end Transfer

/-- Theorem 16 for real-valued strategies: when ties are lost, a real-valued strategy is a
symmetric equilibrium iff it agrees on `X × X` with `σ*`. -/
theorem thm16_real (x : ℕ) (σ : ℕ → ℕ → ℝ) :
    IsSymEq .N x σ ↔ ∀ v ≤ x, ∀ k ≤ x, σ v k = (sigmaStar x v k : ℝ) := by
  constructor
  · intro h v hv k hk
    exact uniqueness_real h hv hk
  · intro h
    rw [isSymEq_congr (σ' := fun v k => ((sigmaStar x v k : ℚ) : ℝ)) h, isSymEq_ratCast]
    exact existence x

/-- A real function on `X × X`, extended by `0` to `ℕ × ℕ`. -/
def extendR (x : ℕ) (τ : Fin (x + 1) → Fin (x + 1) → ℝ) : ℕ → ℕ → ℝ :=
  fun v b => if h : v < x + 1 ∧ b < x + 1 then τ ⟨v, h.1⟩ ⟨b, h.2⟩ else 0

/-- Theorem 16: for every `x ≥ 0`, exactly one symmetric equilibrium among the real-valued
strategies `X → X → ℝ`. -/
theorem thm16_existsUnique_real (x : ℕ) :
    ∃! τ : Fin (x + 1) → Fin (x + 1) → ℝ, IsSymEq .N x (extendR x τ) := by
  refine ⟨fun v b => (sigmaStar x v b : ℝ), ?_, ?_⟩
  · refine (thm16_real x _).mpr ?_
    intro v hv k hk
    simp [extendR, show v < x + 1 by omega, show k < x + 1 by omega]
  · intro τ hτ
    funext v b
    have := (thm16_real x _).mp hτ v (by omega) b (by omega)
    simpa [extendR, v.isLt, b.isLt] using this

end Auctions.MixedReal
