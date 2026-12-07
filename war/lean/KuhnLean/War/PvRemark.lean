import KuhnLean.War.PvAllSmall
import KuhnLean.War.PvAll5
import KuhnLean.War.PvAll6R
import KuhnLean.War.PvAll6N

/-!
# Private values on a grid: Remark `rem:pvcomp`

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

Remark `rem:pvcomp` reports a computation over the pure equilibria `(β₁, β₂)` in which both bidding
functions are nondecreasing (`MonoEq rule x y`), for `x ≤ 6` and `y ∈ {x, x + 1}`:

* for `y = x` and `x = 1, …, 6` there are `5, 9, 17, 34, 76, 194` of them under rule R
  (`counts_R`) and `5, 10, 24, 60, 160, 418` under rule N (`counts_N`);
* under rule R with `x ≥ 4`, every one of them has a bidder who bids 0 at every value
  (`concede_R`);
* under rule N with `x ≥ 2`, every one of them has a bidder who bids 0 at every value below `x`
  and at most 2 at the value `x` (`concede_N`).

The enumeration `eqPairs` of `War.PvAll` lists every such equilibrium exactly once
(`War.PvAll.mem_eqPairs`, `War.PvAll.nodup_eqPairs`); the numbers come from the kernel
evaluations in `PvAllSmall`, `PvAll5`, `PvAll6R` and `PvAll6N`.
-/

namespace War.PvRemark

open War.PvModel War.PvAll

/-- Remark `rem:pvcomp`, rule R: for `y = x` and `x = 1, …, 6`, the numbers of pure equilibria with
nondecreasing bidding functions are `5, 9, 17, 34, 76, 194`. -/
theorem counts_R :
    [Nat.card (MonoEq .R 1 1), Nat.card (MonoEq .R 2 2), Nat.card (MonoEq .R 3 3),
      Nat.card (MonoEq .R 4 4), Nat.card (MonoEq .R 5 5), Nat.card (MonoEq .R 6 6)] =
      [5, 9, 17, 34, 76, 194] := by
  simp only [card_eq_cntP, PvAllSmall.R11all, PvAllSmall.R22all, PvAllSmall.R33all,
    PvAllSmall.R44all, PvAll5.R55all, PvAll6R.R66all]

/-- Remark `rem:pvcomp`, rule N: for `y = x` and `x = 1, …, 6`, the numbers of pure equilibria with
nondecreasing bidding functions are `5, 10, 24, 60, 160, 418`. -/
theorem counts_N :
    [Nat.card (MonoEq .N 1 1), Nat.card (MonoEq .N 2 2), Nat.card (MonoEq .N 3 3),
      Nat.card (MonoEq .N 4 4), Nat.card (MonoEq .N 5 5), Nat.card (MonoEq .N 6 6)] =
      [5, 10, 24, 60, 160, 418] := by
  simp only [card_eq_cntP, PvAllSmall.N11all, PvAllSmall.N22all, PvAllSmall.N33all,
    PvAllSmall.N44all, PvAll5.N55all, PvAll6N.N66all]

lemma bad_R {x y : ℕ} (hx4 : 4 ≤ x) (hx6 : x ≤ 6) (hy : y = x ∨ y = x + 1) :
    cntP .R y (badP 0) (outer x y) = 0 := by
  interval_cases x <;> rcases hy with rfl | rfl
  exacts [PvAllSmall.R44bad, PvAllSmall.R45bad, PvAll5.R55bad, PvAll5.R56bad, PvAll6R.R66bad,
    PvAll6R.R67bad]

lemma bad_N {x y : ℕ} (hx2 : 2 ≤ x) (hx6 : x ≤ 6) (hy : y = x ∨ y = x + 1) :
    cntP .N y (badP 2) (outer x y) = 0 := by
  interval_cases x <;> rcases hy with rfl | rfl
  exacts [PvAllSmall.N22bad, PvAllSmall.N23bad, PvAllSmall.N33bad, PvAllSmall.N34bad,
    PvAllSmall.N44bad, PvAllSmall.N45bad, PvAll5.N55bad, PvAll5.N56bad, PvAll6N.N66bad,
    PvAll6N.N67bad]

/-- Remark `rem:pvcomp`, rule R: for `4 ≤ x ≤ 6` and `y ∈ {x, x + 1}`, in every pure equilibrium
with nondecreasing bidding functions one bidder bids 0 at every value. -/
theorem concede_R {x y : ℕ} (hx4 : 4 ≤ x) (hx6 : x ≤ 6) (hy : y = x ∨ y = x + 1)
    (β₁ β₂ : Fin (x + 1) → Fin (y + 1)) (h₁ : Monotone β₁) (h₂ : Monotone β₂)
    (he : IsPureEq .R β₁ β₂) :
    (∀ v, (β₁ v : ℕ) = 0) ∨ (∀ v, (β₂ v : ℕ) = 0) := by
  have key : ∀ β : Fin (x + 1) → Fin (y + 1),
      ((∀ v : Fin (x + 1), (v : ℕ) < x → (β v : ℕ) = 0) ∧ (β (Fin.last x) : ℕ) ≤ 0) →
        ∀ v, (β v : ℕ) = 0 := by
    rintro β ⟨h, hl⟩ v
    by_cases hv : (v : ℕ) < x
    · exact h v hv
    · have : v = Fin.last x := Fin.ext (by have := v.2; rw [Fin.val_last]; omega)
      subst this
      omega
  rcases concede_of_cntP .R 0 (bad_R hx4 hx6 hy) β₁ β₂ h₁ h₂ he with h | h
  · exact Or.inl (key β₁ h)
  · exact Or.inr (key β₂ h)

/-- Remark `rem:pvcomp`, rule N: for `2 ≤ x ≤ 6` and `y ∈ {x, x + 1}`, in every pure equilibrium
with nondecreasing bidding functions one bidder bids 0 at every value below `x` and at most 2 at the
value `x`. -/
theorem concede_N {x y : ℕ} (hx2 : 2 ≤ x) (hx6 : x ≤ 6) (hy : y = x ∨ y = x + 1)
    (β₁ β₂ : Fin (x + 1) → Fin (y + 1)) (h₁ : Monotone β₁) (h₂ : Monotone β₂)
    (he : IsPureEq .N β₁ β₂) :
    ((∀ v : Fin (x + 1), (v : ℕ) < x → (β₁ v : ℕ) = 0) ∧ (β₁ (Fin.last x) : ℕ) ≤ 2) ∨
      ((∀ v : Fin (x + 1), (v : ℕ) < x → (β₂ v : ℕ) = 0) ∧ (β₂ (Fin.last x) : ℕ) ≤ 2) :=
  concede_of_cntP .N 2 (bad_N hx2 hx6 hy) β₁ β₂ h₁ h₂ he

end War.PvRemark
