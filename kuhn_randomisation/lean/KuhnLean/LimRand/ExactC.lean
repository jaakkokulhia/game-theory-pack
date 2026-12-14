import KuhnLean.LimRand.Second
import KuhnLean.LimRand.Worth
import KuhnLean.KNGaps.KuhnWorth2

/-!
# Proposition `prop:exact`(c): the second player with `k` outcomes

For the bet 1 and `n ∈ {4, 10, 16, 22}`, `n = 6j + 4`:

* even `k`: `V₂(n;k) = V(n)` by Theorem `thm:p2` (`LimRand.Second.thm_p2`);
* odd `k`: `n(n-1)(V₂(n;k) - V(n)) ≥ (2n-5)/(6k)` by the crossing card of the paper. With
  `T(c)` the second player's betting probabilities after a check summed over the cards up to
  `c`, a strategy with `k` outcomes has `T(c) ∈ ℤ/k`, so `|T(c) - (j + 1/2)| ≥ 1/(2k)`. For each
  crossing card `p` a strategy `x_p` of the first player and multipliers `ℓ₁, ℓ₂ ≥ 0` (the
  certificates `certX` of the authors' data file) satisfy
  `P(x_p, y) + ℓ₁(T(p-1) - j - 1/2) + ℓ₂(j + 1/2 - T(p)) ≥ N(n)` for every strategy `y`, as the
  least value of the left side over the box (`boxMin`) is at least `N(n)`;
* odd `k` with `3 ≤ k ≤ 25`: equality, by the stored strategies `eqY` with `k` outcomes, whose
  concessions are evaluated exactly;
* `k = 1`: `(2n+1)/6`, from Theorem 12 of the earlier paper (`KNGaps.KuhnWorth2.thm_worth2`)
  for the lower bound and a pure strategy (`eqY n 1`) for the upper bound.

The data are generated from the authors' file `prop_exact.json` by `limrand/checks/H_gen.py`,
which also checks them in exact arithmetic. All finite checks here are by `decide +kernel` over
`ℚ`, and are carried to real probabilities by casting.
-/

namespace LimRand.ExactC

open Kuhn Finset KNGaps.KuhnWorthBets

/-! ## Strategies from lists of rationals -/

/-- The entry for card `c` of a list of probabilities for the cards `1, …, n`. -/
def ofList (l : List ℚ) (c : ℕ) : ℚ := l.getD (c - 1) 0

/-- The strategy of the first player of a certificate. -/
def firstOf (e : List ℚ × List ℚ × List ℚ × ℚ × ℚ) : First ℚ :=
  ⟨ofList e.1, ofList e.2.1, ofList e.2.2.1⟩

/-- The strategy of the second player given by its calling and betting probabilities. -/
def secondOf (e : List ℚ × List ℚ) : Second ℚ := ⟨ofList e.1, ofList e.2⟩

/-- A strategy of the first player with rational probabilities, read with real ones. -/
def castF (x : First ℚ) : First ℝ := ⟨fun c => x.bet c, fun c => x.call c, fun c => x.fold c⟩

/-- A strategy of the second player with rational probabilities, read with real ones. -/
def castS (y : Second ℚ) : Second ℝ := ⟨fun d => y.call d, fun d => y.bet d⟩

/-- The least value over all `y ∈ [0,1]^(2n)` of
`P(x, y) + ℓ₁(T(p-1) - t) + ℓ₂(t - T(p))`: its constant plus its negative coefficients. -/
def boxMin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n p : ℕ) (x : First K)
    (l1 l2 t : K) : K :=
  payoff n 1 x never - l1 * t + l2 * t +
    ∑ d ∈ Icc 1 n, (min 0 (zz n 1 x d) +
      min 0 (ww n 1 x d + (if d ≤ p - 1 then l1 else 0) - (if d ≤ p then l2 else 0)))

/-! ## The data

`certX n p`: for the crossing card `p`, the first player's betting, checking-and-calling and
checking-and-folding probabilities of `x_p`, and the multipliers `ℓ₁`, `ℓ₂`.
`eqY n k`: a strategy of the second player with `k` outcomes (calling and betting
probabilities) whose concession is `N(n) + (2n-5)/(6k)` (`k` odd, `3 ≤ k ≤ 25`) or
`N(n) + (2n+1)/6` (`k = 1`). -/

def certX : ℕ → ℕ → List ℚ × List ℚ × List ℚ × ℚ × ℚ
  | 4, 1 => ([0, 0, 0, 0],
      [0, 1, 1, 1],
      [1, 0, 0, 0], 0, 3)
  | 4, 2 => ([1/3, 0, 0, 1],
      [0, 0, 1, 0],
      [2/3, 1, 0, 0], 2, 1)
  | 4, 3 => ([1/3, 0, 0, 1],
      [0, 0, 1, 0],
      [2/3, 1, 0, 0], 1, 0)
  | 10, 2 => ([0, 1/3, 0, 0, 0, 0, 0, 0, 1, 0],
      [0, 0, 1, 1, 1, 1, 1, 1, 0, 1],
      [1, 2/3, 0, 0, 0, 0, 0, 0, 0, 0], 0, 7)
  | 10, 3 => ([0, 2/3, 0, 0, 0, 0, 1, 1, 0, 0],
      [0, 0, 0, 1, 1, 1, 0, 0, 1, 1],
      [1, 1/3, 1, 0, 0, 0, 0, 0, 0, 0], 2, 5)
  | 10, 4 => ([0, 1, 0, 0, 0, 0, 1, 1, 1, 0],
      [0, 0, 0, 0, 1, 1, 0, 0, 0, 1],
      [1, 0, 1, 1, 0, 0, 0, 0, 0, 0], 4, 3)
  | 10, 5 => ([1/3, 1, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      [2/3, 0, 1, 1, 1, 0, 0, 0, 0, 0], 6, 1)
  | 10, 6 => ([1/3, 1, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      [2/3, 0, 1, 1, 1, 0, 0, 0, 0, 0], 5, 0)
  | 16, 3 => ([0, 0, 2/3, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1],
      [1, 1, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 11)
  | 16, 4 => ([0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
      [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0],
      [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 2, 9)
  | 16, 5 => ([0, 1/3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
      [1, 2/3, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 4, 7)
  | 16, 6 => ([0, 2/3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      [1, 1/3, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6, 5)
  | 16, 7 => ([0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0],
      [1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], 8, 3)
  | 16, 8 => ([1/3, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      [2/3, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], 10, 1)
  | 16, 9 => ([1/3, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      [2/3, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], 9, 0)
  | 22, 4 => ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
      [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1],
      [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 15)
  | 22, 5 => ([1/3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0],
      [2/3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 2, 13)
  | 22, 6 => ([2/3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0],
      [1/3, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 4, 11)
  | 22, 7 => ([1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0],
      [0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6, 9)
  | 22, 8 => ([1, 0, 1, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      [0, 1, 0, 2/3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 8, 7)
  | 22, 9 => ([1, 2/3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      [0, 1/3, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 10, 5)
  | 22, 10 => ([1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 12, 3)
  | 22, 11 => ([1, 1, 1, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 2/3, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 14, 1)
  | 22, 12 => ([1, 1, 1, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 2/3, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 13, 0)
  | _, _ => ([], [], [], 0, 0)

def eqY : ℕ → ℕ → List ℚ × List ℚ
  | 4, 1 => ([0, 0, 1, 1],
      [0, 0, 0, 0])
  | 4, 3 => ([0, 1/3, 2/3, 1],
      [1/3, 0, 0, 1])
  | 4, 5 => ([0, 2/5, 3/5, 1],
      [2/5, 0, 3/5, 1])
  | 4, 7 => ([0, 0, 1, 1],
      [3/7, 0, 4/7, 1])
  | 4, 9 => ([0, 0, 1, 1],
      [4/9, 0, 5/9, 1])
  | 4, 11 => ([0, 0, 1, 1],
      [5/11, 0, 6/11, 1])
  | 4, 13 => ([0, 0, 1, 1],
      [6/13, 0, 7/13, 1])
  | 4, 15 => ([0, 0, 1, 1],
      [7/15, 0, 8/15, 1])
  | 4, 17 => ([0, 0, 1, 1],
      [8/17, 0, 9/17, 1])
  | 4, 19 => ([0, 0, 1, 1],
      [9/19, 0, 10/19, 1])
  | 4, 21 => ([0, 0, 1, 1],
      [10/21, 0, 11/21, 1])
  | 4, 23 => ([0, 0, 1, 1],
      [11/23, 0, 12/23, 1])
  | 4, 25 => ([0, 0, 1, 1],
      [12/25, 0, 13/25, 1])
  | 10, 1 => ([0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
      [1, 0, 0, 0, 0, 0, 0, 1, 1, 1])
  | 10, 3 => ([0, 0, 1/3, 2/3, 0, 1, 1, 1, 1, 1],
      [1, 1/3, 0, 0, 0, 2/3, 1, 1, 1, 1])
  | 10, 5 => ([0, 0, 2/5, 0, 3/5, 1, 1, 1, 1, 1],
      [1, 2/5, 0, 0, 0, 3/5, 1, 1, 1, 1])
  | 10, 7 => ([0, 0, 2/7, 0, 5/7, 1, 1, 1, 1, 1],
      [1, 3/7, 0, 0, 0, 4/7, 1, 1, 1, 1])
  | 10, 9 => ([0, 0, 1/3, 0, 2/3, 1, 1, 1, 1, 1],
      [1, 4/9, 0, 0, 0, 5/9, 1, 1, 1, 1])
  | 10, 11 => ([0, 0, 4/11, 0, 7/11, 1, 1, 1, 1, 1],
      [1, 5/11, 0, 0, 0, 6/11, 1, 1, 1, 1])
  | 10, 13 => ([0, 0, 4/13, 8/13, 1/13, 1, 1, 1, 1, 1],
      [1, 6/13, 0, 0, 0, 5/13, 1, 1, 1, 1])
  | 10, 15 => ([0, 0, 1/3, 8/15, 2/15, 1, 1, 1, 1, 1],
      [1, 7/15, 0, 0, 0, 8/15, 1, 1, 1, 1])
  | 10, 17 => ([0, 0, 6/17, 0, 11/17, 1, 1, 1, 1, 1],
      [1, 8/17, 0, 0, 0, 8/17, 1, 1, 1, 1])
  | 10, 19 => ([0, 0, 6/19, 11/19, 2/19, 1, 1, 1, 1, 1],
      [1, 9/19, 0, 0, 0, 9/19, 1, 1, 1, 1])
  | 10, 21 => ([0, 0, 1/3, 4/7, 2/21, 1, 1, 1, 1, 1],
      [1, 10/21, 0, 0, 0, 11/21, 1, 1, 1, 1])
  | 10, 23 => ([0, 0, 8/23, 12/23, 3/23, 1, 1, 1, 1, 1],
      [1, 11/23, 0, 0, 0, 11/23, 1, 1, 1, 1])
  | 10, 25 => ([0, 0, 7/25, 16/25, 2/25, 1, 1, 1, 1, 1],
      [1, 12/25, 0, 0, 0, 11/25, 1, 1, 1, 1])
  | 16, 1 => ([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1])
  | 16, 3 => ([0, 0, 0, 0, 1, 1/3, 2/3, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1/3, 0, 0, 0, 0, 0, 2/3, 1, 1, 1, 1, 1, 1, 1])
  | 16, 5 => ([0, 0, 0, 0, 2/5, 1, 0, 3/5, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 2/5, 0, 0, 0, 0, 0, 1/5, 1, 1, 1, 1, 1, 1, 1])
  | 16, 7 => ([0, 0, 0, 0, 1, 0, 1, 2/7, 5/7, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 3/7, 0, 0, 0, 0, 0, 3/7, 1, 1, 1, 1, 1, 1, 1])
  | 16, 9 => ([0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 4/9, 0, 0, 0, 0, 0, 4/9, 1, 1, 1, 1, 1, 1, 1])
  | 16, 11 => ([0, 0, 0, 0, 1, 0, 1, 1/11, 10/11, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 5/11, 0, 0, 0, 0, 0, 6/11, 1, 1, 1, 1, 1, 1, 1])
  | 16, 13 => ([0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 6/13, 0, 0, 0, 0, 0, 7/13, 1, 1, 1, 1, 1, 1, 1])
  | 16, 15 => ([0, 0, 0, 0, 1, 0, 1, 1/3, 2/3, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 7/15, 0, 0, 0, 0, 0, 8/15, 1, 1, 1, 1, 1, 1, 1])
  | 16, 17 => ([0, 0, 0, 0, 1, 0, 11/17, 14/17, 9/17, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 8/17, 0, 0, 0, 0, 0, 7/17, 1, 1, 1, 1, 1, 1, 1])
  | 16, 19 => ([0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 9/19, 0, 0, 0, 0, 0, 9/19, 1, 1, 1, 1, 1, 1, 1])
  | 16, 21 => ([0, 0, 0, 1/21, 20/21, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 10/21, 0, 0, 0, 0, 0, 3/7, 1, 1, 1, 1, 1, 1, 1])
  | 16, 23 => ([0, 0, 0, 0, 1, 0, 1, 8/23, 15/23, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 11/23, 0, 0, 0, 0, 0, 10/23, 1, 1, 1, 1, 1, 1, 1])
  | 16, 25 => ([0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 12/25, 0, 0, 0, 0, 0, 11/25, 1, 1, 1, 1, 1, 1, 1])
  | 22, 1 => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 3 => ([0, 0, 0, 0, 0, 2/3, 0, 1/3, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1/3, 0, 0, 0, 0, 0, 0, 0, 1/3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 5 => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 2/5, 0, 0, 0, 0, 0, 0, 0, 1/5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 7 => ([0, 0, 0, 0, 0, 1, 0, 0, 1/7, 6/7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 3/7, 0, 0, 0, 0, 0, 0, 0, 3/7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 9 => ([0, 0, 0, 0, 0, 1, 1/3, 0, 0, 2/3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 4/9, 0, 0, 0, 0, 0, 0, 0, 4/9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 11 => ([0, 0, 0, 0, 0, 1, 1/11, 0, 0, 10/11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 5/11, 0, 0, 0, 0, 0, 0, 0, 5/11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 13 => ([0, 0, 0, 0, 4/13, 2/13, 0, 1, 1, 0, 7/13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 6/13, 0, 0, 0, 0, 0, 0, 0, 6/13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 15 => ([0, 0, 0, 0, 0, 1, 1/3, 0, 2/3, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 7/15, 0, 0, 0, 0, 0, 0, 0, 8/15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 17 => ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 8/17, 0, 0, 0, 0, 0, 0, 0, 8/17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 19 => ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 9/19, 0, 0, 0, 0, 0, 0, 0, 9/19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 21 => ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 10/21, 0, 0, 0, 0, 0, 0, 0, 3/7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 23 => ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 11/23, 0, 0, 0, 0, 0, 0, 0, 12/23, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 22, 25 => ([0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 12/25, 0, 0, 0, 0, 0, 0, 0, 12/25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | _, _ => ([], [])

/-! ## The finite checks -/

/-- The conditions on the certificate for the crossing card `p` (with `n = 6j + 4`): `x_p` is a
strategy, `ℓ₁, ℓ₂ ≥ 0`, `ℓ₁ + ℓ₂ ≥ 4j + 1`, `ℓ₁ = 0` for `p = d₁`, `ℓ₂ = 0` for `p = d₂`, and the
least value over the box is at least `N(n)`. -/
def CertOK (n j p : ℕ) : Prop :=
  IsFirst n (firstOf (certX n p)) ∧ 0 ≤ (certX n p).2.2.2.1 ∧ 0 ≤ (certX n p).2.2.2.2 ∧
  (4 * j + 1 : ℚ) ≤ (certX n p).2.2.2.1 + (certX n p).2.2.2.2 ∧
  (p = j + 1 → (certX n p).2.2.2.1 = 0) ∧ (p = 3 * j + 3 → (certX n p).2.2.2.2 = 0) ∧
  N1 n ≤ boxMin n p (firstOf (certX n p)) (certX n p).2.2.2.1 (certX n p).2.2.2.2 (j + 1 / 2)

/-- The certificates for all crossing cards `d₁ = j + 1 ≤ p ≤ d₂ = 3j + 3`. -/
def CertAll (n j : ℕ) : Prop := ∀ p ∈ Icc (j + 1) (3 * j + 3), CertOK n j p

/-- `q` is a multiple of `1/k` in `[0, 1]`. -/
def OnGrid (k : ℕ) (q : ℚ) : Prop := 0 ≤ q ∧ q ≤ 1 ∧ (q * k).den = 1

/-- The stored strategy `eqY n k` has `k` outcomes and concedes at most `N(n) + b` over the
deals. -/
def EqOK (n k : ℕ) (b : ℚ) : Prop :=
  (∀ d ∈ Icc 1 n, OnGrid k ((secondOf (eqY n k)).call d) ∧
    OnGrid k ((secondOf (eqY n k)).bet d)) ∧
  ∑ c ∈ Icc 1 n, Mx n 1 (secondOf (eqY n k)) c ≤ N1 n + b

/-- The loss `(2n-5)/(6k)` of the proposition for odd `k`. -/
def bOdd (n k : ℕ) : ℚ := (2 * n - 5) / (6 * k)

/-- The stored strategies for all odd `k` with `3 ≤ k ≤ 25`. -/
def EqAll (n : ℕ) : Prop := ∀ i ∈ range 12, EqOK n (2 * i + 3) (bOdd n (2 * i + 3))

/-- `n(n-1)V₂(n)` for strategies without randomisation, as in Theorem 12 of the earlier paper. -/
def V2c (n : ℕ) : ℤ :=
  -2 * ((n / 6 : ℕ) : ℤ) ^ 2 + KNGaps.KuhnWorth2Arith.eps ((n / 6 : ℕ) : ℤ) (n % 6)

set_option maxRecDepth 100000

lemma cert4 : CertAll 4 0 := by unfold CertAll CertOK IsFirst; decide +kernel
lemma cert10 : CertAll 10 1 := by unfold CertAll CertOK IsFirst; decide +kernel
lemma cert16 : CertAll 16 2 := by unfold CertAll CertOK IsFirst; decide +kernel
lemma cert22 : CertAll 22 3 := by unfold CertAll CertOK IsFirst; decide +kernel

lemma eq4 : EqAll 4 := by unfold EqAll EqOK OnGrid; decide +kernel
lemma eq10 : EqAll 10 := by unfold EqAll EqOK OnGrid; decide +kernel
lemma eq16 : EqAll 16 := by unfold EqAll EqOK OnGrid; decide +kernel
lemma eq22 : EqAll 22 := by unfold EqAll EqOK OnGrid; decide +kernel

lemma one4 : EqOK 4 1 ((2 * 4 + 1) / 6) := by unfold EqOK OnGrid; decide +kernel
lemma one10 : EqOK 10 1 ((2 * 10 + 1) / 6) := by unfold EqOK OnGrid; decide +kernel
lemma one16 : EqOK 16 1 ((2 * 16 + 1) / 6) := by unfold EqOK OnGrid; decide +kernel
lemma one22 : EqOK 22 1 ((2 * 22 + 1) / 6) := by unfold EqOK OnGrid; decide +kernel

lemma w4 : ((V2c 4 : ℤ) : ℚ) = N1 4 + (2 * 4 + 1) / 6 := by decide +kernel
lemma w10 : ((V2c 10 : ℤ) : ℚ) = N1 10 + (2 * 10 + 1) / 6 := by decide +kernel
lemma w16 : ((V2c 16 : ℤ) : ℚ) = N1 16 + (2 * 16 + 1) / 6 := by decide +kernel
lemma w22 : ((V2c 22 : ℤ) : ℚ) = N1 22 + (2 * 22 + 1) / 6 := by decide +kernel

/-! ## From rational to real probabilities -/

lemma cast_payoff (n : ℕ) (x : First ℚ) (y : Second ℚ) :
    ((payoff n 1 x y : ℚ) : ℝ) = payoff n 1 (castF x) (castS y) := by
  simp only [payoff, dealPayoff, showdown, castF, castS]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  rfl

lemma castS_never : castS (never : Second ℚ) = never := by
  simp [castS, never]

lemma cast_boxMin (n p : ℕ) (x : First ℚ) (l1 l2 t : ℚ) :
    ((boxMin n p x l1 l2 t : ℚ) : ℝ) = boxMin n p (castF x) (l1 : ℝ) l2 t := by
  simp only [boxMin]
  rw [← castS_never, ← cast_payoff]
  simp only [zz, ww, hi, lo, castF]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_min]
  rfl

lemma cast_Mx (n : ℕ) (y : Second ℚ) :
    ((∑ c ∈ Icc 1 n, Mx n 1 y c : ℚ) : ℝ) = ∑ c ∈ Icc 1 n, Mx n 1 (castS y) c := by
  simp only [Mx, WB, WK, WF, lo, hi, castS]
  push_cast [Rat.cast_max]
  rfl

lemma cast_kappa {m : ℕ} (hm : m < 6) : ((kappa1 m : ℚ) : ℝ) = kappa1 m := by
  interval_cases m <;> norm_num [kappa1]

lemma cast_N1 (n : ℕ) : ((N1 n : ℚ) : ℝ) = N1 n := by
  unfold N1; push_cast; rw [cast_kappa (Nat.mod_lt _ (by norm_num))]

lemma isFirst_castF {n : ℕ} {x : First ℚ} (hx : IsFirst n x) : IsFirst n (castF x) := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := hx c hc
  refine ⟨by simp only [castF]; exact_mod_cast h1, by simp only [castF]; exact_mod_cast h2,
    by simp only [castF]; exact_mod_cast h3, ?_⟩
  simp only [castF]
  exact_mod_cast h4

lemma onGrid_mem {k : ℕ} (hk : 1 ≤ k) {q : ℚ} (h : OnGrid k q) : ((q : ℚ) : ℝ) ∈ grid k := by
  obtain ⟨h0, h1, hd⟩ := h
  have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
  have e : ((q * k).num : ℚ) = q * k := (Rat.den_eq_one_iff _).1 hd
  have hn : 0 ≤ (q * k).num := by
    have : (0 : ℚ) ≤ (q * k).num := by rw [e]; positivity
    exact_mod_cast this
  refine ⟨(q * k).num.toNat, ?_, ?_⟩
  · have : ((q * k).num : ℚ) ≤ k := by rw [e]; nlinarith
    have : (q * k).num ≤ k := by exact_mod_cast this
    omega
  · have e2 : (((q * k).num.toNat : ℕ) : ℚ) = q * k := by
      rw [← e]; exact_mod_cast Int.toNat_of_nonneg hn
    have e3 : q = (((q * k).num.toNat : ℕ) : ℚ) / k := by
      rw [e2]; field_simp
    have e4 : ((q : ℚ) : ℝ) = ((((q * k).num.toNat : ℕ) : ℚ) / k : ℚ) := by rw [← e3]
    rw [e4]
    push_cast
    rfl

/-! ## The least value over the box -/

/-- For every strategy `y` of the second player,
`P(x, y) + ℓ₁(T(p-1) - t) + ℓ₂(t - T(p)) ≥ boxMin`. -/
lemma box_le (n p : ℕ) (hp : p ≤ n) (x : First ℝ) (l1 l2 t : ℝ) {y : Second ℝ}
    (hy : IsSecond n y) :
    boxMin n p x l1 l2 t ≤ payoff n 1 x y + l1 * (∑ d ∈ Icc 1 (p - 1), y.bet d - t) +
      l2 * (t - ∑ d ∈ Icc 1 p, y.bet d) := by
  have s1 : ∑ d ∈ Icc 1 (p - 1), y.bet d = ∑ d ∈ Icc 1 n, if d ≤ p - 1 then y.bet d else 0 := by
    rw [← sum_filter]; congr 1; ext d; simp only [mem_filter, mem_Icc]; omega
  have s2 : ∑ d ∈ Icc 1 p, y.bet d = ∑ d ∈ Icc 1 n, if d ≤ p then y.bet d else 0 := by
    rw [← sum_filter]; congr 1; ext d; simp only [mem_filter, mem_Icc]; omega
  rw [payoff_eq_zw n 1 x y, s1, s2]
  unfold boxMin
  have key : ∀ d ∈ Icc 1 n, min 0 (zz n 1 x d) +
      min 0 (ww n 1 x d + (if d ≤ p - 1 then l1 else 0) - (if d ≤ p then l2 else 0)) ≤
      y.call d * zz n 1 x d +
        y.bet d * (ww n 1 x d + (if d ≤ p - 1 then l1 else 0) - (if d ≤ p then l2 else 0)) := by
    intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := hy d hd
    have m1 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → min 0 b ≤ a * b := by
      intro a b ha hb
      rcases le_total 0 b with h | h
      · rw [min_eq_left h]; exact mul_nonneg ha h
      · rw [min_eq_right h]; nlinarith
    exact add_le_add (m1 _ _ h1 h2) (m1 _ _ h3 h4)
  have hs := sum_le_sum key
  have e : ∑ d ∈ Icc 1 n, (y.call d * zz n 1 x d +
      y.bet d * (ww n 1 x d + (if d ≤ p - 1 then l1 else 0) - (if d ≤ p then l2 else 0))) =
      ∑ d ∈ Icc 1 n, (y.call d * zz n 1 x d + y.bet d * ww n 1 x d) +
        l1 * ∑ d ∈ Icc 1 n, (if d ≤ p - 1 then y.bet d else 0) -
        l2 * ∑ d ∈ Icc 1 n, (if d ≤ p then y.bet d else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  linarith

/-! ## The crossing card -/

/-- The crossing card: there is `p ∈ [a, a + m]` with `f(p-1) ≤ t` if `p > a` and `f(p) > t` if
`p < a + m`. -/
lemma crossing (f : ℕ → ℝ) (t : ℝ) (m : ℕ) : ∀ a : ℕ, ∃ p, a ≤ p ∧ p ≤ a + m ∧
    (a < p → f (p - 1) ≤ t) ∧ (p < a + m → t < f p) := by
  induction m with
  | zero => exact fun a => ⟨a, le_rfl, by omega, fun h => absurd h (lt_irrefl a),
      fun h => absurd h (by omega)⟩
  | succ m ih =>
    intro a
    by_cases h : t < f a
    · exact ⟨a, le_rfl, by omega, fun h' => absurd h' (lt_irrefl a), fun _ => h⟩
    · obtain ⟨p, h1, h2, h3, h4⟩ := ih (a + 1)
      refine ⟨p, by omega, by omega, fun hp => ?_, fun hp => h4 (by omega)⟩
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e]; simpa using not_lt.1 h
      · exact h3 e

/-- With `k` outcomes, every sum of betting probabilities is a multiple of `1/k`. -/
lemma sum_grid {n k : ℕ} {y : Second ℝ} (hg : Behav2 n (grid k) y) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 n) : ∃ m : ℕ, ∑ d ∈ s, y.bet d = m / k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨i, -, hi⟩ := (hg a (hs (mem_insert_self _ _))).2
    exact ⟨i + m, by rw [sum_insert ha, hm, hi]; push_cast; ring⟩

/-- For odd `k`, a multiple of `1/k` is at least `1/(2k)` away from `j + 1/2`. -/
lemma gap {k j m : ℕ} (hk : k % 2 = 1) {T : ℝ} (hT : T = m / k) :
    (T ≤ j + 1 / 2 → T ≤ j + 1 / 2 - 1 / (2 * k)) ∧
      (j + 1 / 2 < T → j + 1 / 2 + 1 / (2 * k) ≤ T) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨q, hq⟩ : ∃ q, q = k * (2 * j + 1) := ⟨_, rfl⟩
  have hodd : q % 2 = 1 := by rw [hq, Nat.mul_mod, hk]; omega
  have hqr : (q : ℝ) = k * (2 * j + 1) := by rw [hq]; push_cast; ring
  have e : (1 : ℝ) / (2 * k) * k = 1 / 2 := by field_simp
  have e2 : ((j : ℝ) + 1 / 2) * k * 2 = k * (2 * j + 1) := by ring
  subst hT
  constructor
  · intro h
    rw [div_le_iff₀ hk0] at h ⊢
    have h2 : 2 * m ≤ q := by
      have : (2 * m : ℝ) ≤ q := by linarith
      exact_mod_cast this
    have h3 : ((2 * m + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (show 2 * m + 1 ≤ q by omega)
    push_cast at h3
    rw [sub_mul, e]
    linarith
  · intro h
    rw [lt_div_iff₀ hk0] at h
    rw [le_div_iff₀ hk0]
    have h2 : q < 2 * m := by
      have : (q : ℝ) < 2 * m := by linarith
      exact_mod_cast this
    have h3 : (q : ℝ) + 1 ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show q + 1 ≤ 2 * m by omega)
    push_cast at h3
    rw [add_mul, e]
    linarith

/-! ## The lower bound for odd `k` -/

/-- **The crossing-card bound.** For `n = 6j + 4` with the certificates checked, odd `k` and a
strategy `y` of the second player with `k` outcomes, some strategy of the first player wins at
least `N(n) + (4j+1)/(2k)` over the deals against `y`. -/
theorem lower_odd {n j : ℕ} (hnj : n = 6 * j + 4) (hc : CertAll n j) {k : ℕ} (hk : k % 2 = 1)
    {y : Second ℝ} (hy : IsSecond n y) (hg : Behav2 n (grid k) y) :
    ∃ x : First ℝ, IsFirst n x ∧ (N1 n : ℝ) + (4 * j + 1) / (2 * k) ≤ payoff n 1 x y := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨p, hp1, hp2, hlo, hhi⟩ :=
    crossing (fun c => ∑ d ∈ Icc 1 c, y.bet d) ((j : ℝ) + 1 / 2) (2 * j + 2) (j + 1)
  obtain ⟨hx, hl1, hl2, hsum, he1, he2, hbox⟩ := hc p (mem_Icc.2 ⟨hp1, by omega⟩)
  refine ⟨castF (firstOf (certX n p)), isFirst_castF hx, ?_⟩
  have hb := box_le n p (by omega) (castF (firstOf (certX n p))) ((certX n p).2.2.2.1 : ℝ)
    ((certX n p).2.2.2.2 : ℝ) ((j : ℝ) + 1 / 2) hy
  have hN : (N1 n : ℝ) ≤ boxMin n p (castF (firstOf (certX n p))) ((certX n p).2.2.2.1 : ℝ)
      ((certX n p).2.2.2.2 : ℝ) ((j : ℝ) + 1 / 2) := by
    have := cast_boxMin n p (firstOf (certX n p)) (certX n p).2.2.2.1 (certX n p).2.2.2.2
      ((j : ℚ) + 1 / 2)
    push_cast at this
    rw [← this, ← cast_N1]
    exact_mod_cast hbox
  obtain ⟨m1, hm1⟩ := sum_grid hg (Icc 1 (p - 1)) (Icc_subset_Icc le_rfl (by omega))
  obtain ⟨m2, hm2⟩ := sum_grid hg (Icc 1 p) (Icc_subset_Icc le_rfl (by omega))
  have hl1' : (0 : ℝ) ≤ (certX n p).2.2.2.1 := by exact_mod_cast hl1
  have hl2' : (0 : ℝ) ≤ (certX n p).2.2.2.2 := by exact_mod_cast hl2
  have k1 : ((certX n p).2.2.2.1 : ℝ) * (∑ d ∈ Icc 1 (p - 1), y.bet d - (j + 1 / 2)) ≤
      -((certX n p).2.2.2.1 : ℝ) * (1 / (2 * k)) := by
    rcases eq_or_lt_of_le hp1 with h | h
    · rw [he1 h.symm]; simp
    · have := (gap hk hm1).1 (hlo h)
      nlinarith
  have k2 : ((certX n p).2.2.2.2 : ℝ) * ((j + 1 / 2) - ∑ d ∈ Icc 1 p, y.bet d) ≤
      -((certX n p).2.2.2.2 : ℝ) * (1 / (2 * k)) := by
    rcases lt_or_eq_of_le (show p ≤ 3 * j + 3 by omega) with h | h
    · have := (gap hk hm2).2 (hhi (by omega))
      nlinarith
    · rw [he2 h]; simp
  have hs : (4 * j + 1 : ℝ) ≤ (certX n p).2.2.2.1 + (certX n p).2.2.2.2 := by exact_mod_cast hsum
  have h5 : (4 * j + 1 : ℝ) / (2 * k) ≤
      ((certX n p).2.2.2.1 + (certX n p).2.2.2.2) * (1 / (2 * k)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  linarith

/-! ## From payoffs to `V₂(n;k)` and `V(n)` -/

lemma deals_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) * (n - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- A lower bound on what the first player wins against every strategy with `k` outcomes bounds
`n(n-1)V₂(n;k)` from below. -/
lemma le_V2k {n k : ℕ} (hn : 2 ≤ n) {L : ℝ}
    (h : ∀ y : Second ℝ, IsSecond n y → Behav2 n (grid k) y →
      ∃ x, IsFirst n x ∧ L ≤ payoff n 1 x y) :
    L ≤ (n : ℝ) * (n - 1) * V2k n 1 k := by
  obtain ⟨⟨⟨y, hy, hb⟩, e⟩, -⟩ := LimRand.Integrality.V2k_isLeast n 1 k
  simp only at e
  rw [← e]
  obtain ⟨x, hx, hL⟩ := h y hy hb
  have h1 := le_concession (β := 1) hx (y := y)
  unfold perDeal at h1
  rw [div_le_iff₀ (deals_pos hn)] at h1
  linarith

/-- A stored strategy with `k` outcomes bounds `n(n-1)V₂(n;k)` from above. -/
lemma V2k_le_of {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {b : ℚ} (h : EqOK n k b) :
    (n : ℝ) * (n - 1) * V2k n 1 k ≤ N1 n + b := by
  obtain ⟨hg, hs⟩ := h
  have hy : IsSecond n (castS (secondOf (eqY n k))) := by
    intro d hd
    obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩⟩ := hg d hd
    simp only [castS]
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast b1,
      by exact_mod_cast b2⟩
  have hb : Behav2 n (grid k) (castS (secondOf (eqY n k))) := fun d hd =>
    ⟨onGrid_mem hk (hg d hd).1, onGrid_mem hk (hg d hd).2⟩
  have h1 := LimRand.Worth.V2k_le (β := 1) hy hb
  rw [(concession_isGreatest n 1 _).2, le_div_iff₀ (deals_pos hn), ← cast_Mx] at h1
  have h2 : ((∑ c ∈ Icc 1 n, Mx n 1 (secondOf (eqY n k)) c : ℚ) : ℝ) ≤ ((N1 n + b : ℚ) : ℝ) := by
    exact_mod_cast hs
  rw [Rat.cast_add, cast_N1] at h2
  linarith

/-- `n(n-1)V(n) = N(n)` for the bet 1. -/
lemma V_one {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) * (n - 1) * V n 1 = N1 n :=
  (LimRand.Integrality.V_mul' (Or.inr ⟨rfl, hn⟩)).trans (valueSum_one (by omega))

/-- Without randomisation: against every strategy of the second player with one outcome, some
strategy of the first player wins at least `n(n-1)V₂(n)` (Theorem 12 of the earlier paper). -/
lemma lower_one {n : ℕ} (hn : 3 ≤ n) (h8 : n ≠ 8) {y : Second ℝ} (hg : Behav2 n (grid 1) y) :
    ∃ x, IsFirst n x ∧ (((V2c n : ℤ) : ℚ) : ℝ) ≤ payoff n 1 x y := by
  classical
  have h01 : ∀ t : ℝ, t ∈ grid 1 → t = 0 ∨ t = 1 := by
    rintro t ⟨i, hi, rfl⟩
    interval_cases i <;> simp
  let yq : Second ℚ := ⟨fun d => if y.call d = 0 then 0 else 1,
    fun d => if y.bet d = 0 then 0 else 1⟩
  have hp : IsPure2 n yq := by
    intro d _
    simp only [yq]
    constructor <;> split_ifs <;> simp
  obtain ⟨x, hx, hle⟩ := (KNGaps.KuhnWorth2.thm_worth2 hn h8).1 yq hp
  refine ⟨castF x, isFirst_castF hx, ?_⟩
  have e : payoff n 1 (castF x) y = payoff n 1 (castF x) (castS yq) := by
    refine payoff_congr (fun c _ => ⟨rfl, rfl, rfl⟩) fun d hd => ?_
    simp only [castS, yq]
    constructor
    · rcases h01 _ (hg d hd).1 with h | h <;> simp [h]
    · rcases h01 _ (hg d hd).2 with h | h <;> simp [h]
  rw [e, ← cast_payoff]
  exact_mod_cast hle

/-! ## Each deck -/

lemma case_n {n j : ℕ} (hnj : n = 6 * j + 4) (h8 : n ≠ 8) (hc : CertAll n j) (he : EqAll n)
    (h1 : EqOK n 1 ((2 * n + 1) / 6)) (hw : ((V2c n : ℤ) : ℚ) = N1 n + (2 * n + 1) / 6)
    (k : ℕ) (hk : 1 ≤ k) :
    (k % 2 = 1 → (2 * (n : ℝ) - 5) / (6 * k) ≤ (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1)) ∧
    (k % 2 = 1 → 3 ≤ k → k ≤ 25 →
      (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = (2 * n - 5) / (6 * k)) ∧
    (k % 2 = 0 → (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = 0) ∧
    (k = 1 → (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = (2 * n + 1) / 6) := by
  have hn3 : 3 ≤ n := by omega
  have hV := V_one hn3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnr : (n : ℝ) = 6 * j + 4 := by rw [hnj]; push_cast; ring
  have low : k % 2 = 1 →
      (2 * (n : ℝ) - 5) / (6 * k) ≤ (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) := by
    intro hodd
    have h := le_V2k (k := k) (by omega) fun y hy hg => lower_odd hnj hc hodd hy hg
    have e : (2 * (n : ℝ) - 5) / (6 * k) = (4 * j + 1) / (2 * k) := by
      rw [hnr]; field_simp; ring
    rw [mul_sub, hV, e]
    linarith
  refine ⟨low, fun hodd h3 h25 => ?_, fun hev => ?_, fun h1k => ?_⟩
  · refine le_antisymm ?_ (low hodd)
    obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 3 := ⟨(k - 3) / 2, by omega⟩
    have hu := V2k_le_of (by omega) hk (he i (mem_range.2 (by omega)))
    have eb : ((bOdd n (2 * i + 3) : ℚ) : ℝ) =
        (2 * (n : ℝ) - 5) / (6 * ((2 * i + 3 : ℕ) : ℝ)) := by
      simp only [bOdd]; push_cast; ring
    rw [eb] at hu
    rw [mul_sub, hV]
    linarith
  · have e := ((LimRand.Second.thm_p2 n k hn3 hk).1).2 (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [e, sub_self, mul_zero]
  · subst h1k
    have hu := V2k_le_of (by omega) le_rfl h1
    have hl := le_V2k (k := 1) (by omega) fun _ _ hg => lower_one hn3 h8 hg
    have hw' : (((V2c n : ℤ) : ℚ) : ℝ) = N1 n + (2 * n + 1) / 6 := by
      rw [hw]; push_cast; rw [cast_N1]
    rw [hw'] at hl
    push_cast at hu
    rw [mul_sub, hV]
    linarith

/-! ## The proposition -/

/-- **Proposition `prop:exact`(c).** For the bet 1 and `n ∈ {4, 10, 16, 22}`: for every odd `k`,
`n(n-1)(V₂(n;k) - V(n)) ≥ (2n-5)/(6k)`, with equality for `3 ≤ k ≤ 25`; for even `k` the loss is
`0`, and for `k = 1` it is `(2n+1)/6`. -/
theorem prop_exact_c : PropExactC := by
  intro n hn k hk
  rcases hn with rfl | rfl | rfl | rfl
  · exact case_n (j := 0) rfl (by norm_num) cert4 eq4 one4 w4 k hk
  · exact case_n (j := 1) rfl (by norm_num) cert10 eq10 one10 w10 k hk
  · exact case_n (j := 2) rfl (by norm_num) cert16 eq16 one16 w16 k hk
  · exact case_n (j := 3) rfl (by norm_num) cert22 eq22 one22 w22 k hk

end LimRand.ExactC
