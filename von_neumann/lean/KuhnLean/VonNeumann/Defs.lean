import Mathlib

/-!
# Finite von Neumann poker: the game

The cards are `1, …, n` (with `n ≥ 2`), dealt one to each player; all `n(n-1)` ordered deals are
counted.  The bet is `b > 0`.  The first player checks (and the higher card wins `1`) or bets.
After a bet the second player folds (and the first player wins `1`) or calls (and the higher card
wins `b + 1`).  All amounts are the first player's net winnings, summed over the deals.

A (behaviour) strategy of the first player is a betting probability `β c` for each card `c`; a
strategy of the second player is a calling probability `γ d` for each card `d`.  Strategies are
functions `ℕ → K` into an ordered field `K` (for example `ℚ` or `ℝ`); only their values on the
cards `1, …, n` matter.
-/

namespace VonNeumann

open Finset

section generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `+1` if the first player's card `c` beats the second player's card `d`, otherwise `-1`. -/
def showdown (c d : ℕ) : K := if d < c then 1 else -1

/-- The first player's expected net winnings on the deal `(c, d)` when he bets with probability
`x` and she calls with probability `y`. -/
def dealPayoff (b : K) (c d : ℕ) (x y : K) : K :=
  (1 - x) * showdown c d + x * ((1 - y) * 1 + y * ((b + 1) * showdown c d))

/-- The first player's net winnings, summed over the `n(n-1)` ordered deals. -/
def payoff (n : ℕ) (b : K) (β γ : ℕ → K) : K :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c = d then 0 else dealPayoff b c d (β c) (γ d)

/-- A strategy: a probability in `[0, 1]` for each card. -/
def IsStrategy (n : ℕ) (f : ℕ → K) : Prop :=
  ∀ c ∈ Icc 1 n, 0 ≤ f c ∧ f c ≤ 1

/-- A pure strategy: a probability `0` or `1` for each card. -/
def IsPure (n : ℕ) (f : ℕ → K) : Prop :=
  ∀ c ∈ Icc 1 n, f c = 0 ∨ f c = 1

/-- An equilibrium: each strategy is a best reply to the other, against all (mixed) deviations.
The first player maximises `payoff`, the second minimises it. -/
def IsEquilibrium (n : ℕ) (b : K) (β γ : ℕ → K) : Prop :=
  IsStrategy n β ∧ IsStrategy n γ ∧
  (∀ β', IsStrategy n β' → payoff n b β' γ ≤ payoff n b β γ) ∧
  (∀ γ', IsStrategy n γ' → payoff n b β γ ≤ payoff n b β γ')

/-- The game has an equilibrium in pure strategies. -/
def HasPureEquilibrium (n : ℕ) (b : K) : Prop :=
  ∃ β γ, IsPure n β ∧ IsPure n γ ∧ IsEquilibrium n b β γ

end generic

/-- The period `L = (b+1)(b+4)/gcd(b,2)` for a whole-number bet `b`. -/
def period (b : ℕ) : ℚ := ((b + 1) * (b + 4) : ℚ) / (Nat.gcd b 2 : ℚ)

/-- The condition of Theorem 1(b) for a whole-number bet `b`. -/
def Theorem1bCondition (n b : ℕ) : Prop :=
  (n : ℚ) ≤ 2 + b / 2 ∨
    ∃ s : ℕ, 1 ≤ s ∧ ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧
      period b * s + j * ((b + 2) / 2) ≤ n ∧ (n : ℚ) ≤ period b * s + j * ((b + 2) / 2) + 1

/-! ### A rational bet

Write `b = u/v` in lowest terms (`u = b.num`, `v = b.den`), `h = gcd(u, 2v)`, `p₁ = u/h` and
`t₁ = (u + 2v)/h`, the least whole numbers with `(b+2)p₁ = bt₁`, and `L = p₁ + (b+2)t₁`. -/

/-- `h = gcd(u, 2v)` for `b = u/v`. -/
def ratGcd (b : ℚ) : ℕ := Nat.gcd b.num.toNat (2 * b.den)

/-- `p₁ = u/h` for `b = u/v`. -/
def ratP₁ (b : ℚ) : ℕ := b.num.toNat / ratGcd b

/-- `t₁ = (u + 2v)/h` for `b = u/v`. -/
def ratT₁ (b : ℚ) : ℕ := (b.num.toNat + 2 * b.den) / ratGcd b

/-- The period `L = p₁ + (b+2)t₁` for a rational bet. -/
def ratPeriod (b : ℚ) : ℚ := ratP₁ b + (b + 2) * ratT₁ b

/-- The condition of Theorem 1(b) for a rational bet `b`. -/
def Theorem1bConditionRat (n : ℕ) (b : ℚ) : Prop :=
  (n : ℚ) ≤ 2 + b / 2 ∨
    ∃ s : ℕ, 1 ≤ s ∧ ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧
      ratPeriod b * s + j * ((b + 2) / 2) ≤ n ∧ (n : ℚ) ≤ ratPeriod b * s + j * ((b + 2) / 2) + 1

end VonNeumann
