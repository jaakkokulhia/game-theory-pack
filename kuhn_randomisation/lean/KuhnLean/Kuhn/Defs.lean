import Mathlib

/-!
# Kuhn poker with `n` cards and any bet: the game and the strategies `x_n`, `y_n`

The paper *Kuhn Poker with n Cards and Any Bet Size: The Value and Optimal Play Without
Randomisation*, Sections 2 and 3.  Each player antes one chip and receives one of the cards
`1, …, n`, dealt without replacement; all `n(n-1)` ordered deals count.  The first player checks
or bets `β`.  After a bet the second player folds (he wins her ante) or calls (the higher card wins
`1 + β`).  After a check she checks (the higher card wins one chip) or bets `β`; he then folds
(losing his ante) or calls (the higher card wins `1 + β`).

The bet lies in any ordered field `K`; the floor function (`FloorRing`) is used only in the proofs.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A strategy of the first player: for each card, the probabilities of betting, of checking and
calling a bet, and of checking and folding to a bet. -/
structure First (K : Type*) where
  bet : ℕ → K
  call : ℕ → K
  fold : ℕ → K

/-- A strategy of the second player: for each card, the probability of calling a bet and of
betting after a check. -/
structure Second (K : Type*) where
  call : ℕ → K
  bet : ℕ → K

/-- `+1` if card `c` beats card `d`, `-1` otherwise. -/
def showdown (c d : ℕ) : K := if d < c then 1 else -1

/-- The first player's net winnings on the deal `(c, d)`. -/
def dealPayoff (β : K) (x : First K) (y : Second K) (c d : ℕ) : K :=
  x.bet c * (y.call d * ((1 + β) * showdown c d) + (1 - y.call d)) +
  x.call c * ((1 - y.bet d) * showdown c d + y.bet d * ((1 + β) * showdown c d)) +
  x.fold c * ((1 - y.bet d) * showdown c d - y.bet d)

/-- The first player's winnings summed over the `n(n-1)` ordered deals. -/
def payoff (n : ℕ) (β : K) (x : First K) (y : Second K) : K :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c = d then 0 else dealPayoff β x y c d

/-- A strategy of the first player: non-negative probabilities summing to one on every card. -/
def IsFirst (n : ℕ) (x : First K) : Prop :=
  ∀ c ∈ Icc 1 n, 0 ≤ x.bet c ∧ 0 ≤ x.call c ∧ 0 ≤ x.fold c ∧ x.bet c + x.call c + x.fold c = 1

/-- A strategy of the second player: probabilities in `[0, 1]` on every card. -/
def IsSecond (n : ℕ) (y : Second K) : Prop :=
  ∀ d ∈ Icc 1 n, 0 ≤ y.call d ∧ y.call d ≤ 1 ∧ 0 ≤ y.bet d ∧ y.bet d ≤ 1

/-- The length of the part of card `c`, the interval `[c-1, c]`, that lies in `[a, b]`. -/
def ov (a b : K) (c : ℕ) : K := max 0 (min (c : K) b - max ((c : K) - 1) a)

section strategies

variable [FloorRing K]

/-- `λ = 2(n-1)/(2+β)`, `μ = β(n-1)/((1+β)(2+β))`, `ν = (n-1)/(1+β)`. -/
def lam (n : ℕ) (β : K) : K := 2 * ((n : K) - 1) / (2 + β)
def mu (n : ℕ) (β : K) : K := β * ((n : K) - 1) / ((1 + β) * (2 + β))
def nu (n : ℕ) (β : K) : K := ((n : K) - 1) / (1 + β)

/-- `y_n`: she calls a bet with her `λ` highest cards, and after a check bets with her `μ` lowest
and her `ν` highest cards, a card at the end of a block taking the fractional part. -/
def yn (n : ℕ) (β : K) : Second K where
  call := ov ((n : K) - lam n β) n
  bet := fun d => ov 0 (mu n β) d + ov ((n : K) - nu n β) n d

/-- `d₁ = ⌊μ⌋ + 1` and `d₂ = n - ⌊ν⌋`, as elements of `K`. -/
def d1 (n : ℕ) (β : K) : K := (⌊mu n β⌋ : K) + 1
def d2 (n : ℕ) (β : K) : K := (n : K) - ⌊nu n β⌋

/-- `σ = (2βd₂ + 2d₁ - β)/(2 + 2β)`, `θ = 2d₂ - 1 - σ`, `π = β(n - θ)/(2 + β)`. -/
def sig (n : ℕ) (β : K) : K := (2 * β * d2 n β + 2 * d1 n β - β) / (2 + 2 * β)
def tht (n : ℕ) (β : K) : K := 2 * d2 n β - 1 - sig n β
def piK (n : ℕ) (β : K) : K := β * ((n : K) - tht n β) / (2 + β)

/-- `x_n`: with card `c` the first player bets with probability the length of the part of
`[c-1, c]` in `[0, π]` or `[θ, n]`, checks and folds with that in `[π, σ]`, and checks and calls
with that in `[σ, θ]`. -/
def xn (n : ℕ) (β : K) : First K where
  bet := fun c => ov 0 (piK n β) c + ov (tht n β) n c
  call := ov (sig n β) (tht n β)
  fold := ov (piK n β) (sig n β)

/-- `n(n-1)` times the value in Theorem 1. -/
def valueSum (n : ℕ) (β : K) : K :=
  -(β * ((n : K) - 1) * (β * n + 2)) / ((1 + β) * (2 + β) ^ 2) +
    Int.fract (mu n β) * (1 - Int.fract (mu n β)) +
      β * (Int.fract (nu n β) * (1 - Int.fract (nu n β)))

end strategies

end Kuhn
