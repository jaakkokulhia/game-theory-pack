import KuhnLean.KNGaps.KuhnAll
import KuhnLean.KNGaps.KuhnXhatThm
import KuhnLean.KNGaps.KuhnLemInteger
import KuhnLean.Kuhn.Second1

/-!
# Kuhn poker with `n` cards: optimal play with limited and imperfect randomisation

The definitions of the paper *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect
Randomisation*.

The game and the notation are those of the earlier paper *Kuhn Poker with n Cards and Any Bet
Size* (namespace `Kuhn` and the files `Kuhn*.lean` of `KNGaps`): the strategies `First K` and
`Second K`, the payoff `payoff n β x y` summed over the `n(n-1)` deals, the numbers `mu`, `nu`,
`lam`, `d1`, `d2`, `sig`, `tht`, `piK` (`μ`, `ν`, `λ`, `d₁`, `d₂`, `σ`, `θ`, `π`), the strategies
`xn`, `yn`, the bounds `n0`, `n1`, the functions `zz`, `ww` (`z`, `w`), the value `valueSum` summed
over the deals and the optimal strategies `OptX`, `OptY`. The cards `d₁`, `d₂` as natural numbers
are `KNGaps.KuhnLemHis.dc1`, `dc2`; `b_L`, `b_H` are `KNGaps.KuhnAll.bL`, `bH`; the conditions (i)
and (ii) of Lemma `lem:optimal` are `KNGaps.KuhnAll.CondB`; the guarantee, the concession and the
value per deal are `KNGaps.KuhnWorthBets.guarantee`, `concession`, `V`; for the bet 1, `N(n)` is
`Kuhn.N1 n` and the strategy `x̂_n` is `KNGaps.KuhnXhat.xhat' n`.

Here:
* `grid k`, the multiples of `1/k` in `[0, 1]`, and `coinSet p = {0, p, 1 - p, 1}`;
* `Behav1 n S x`, `Behav2 n S y`: the behavioural probabilities of a strategy lie in `S`; a
  strategy with `k` outcomes is one with probabilities in `grid k`;
* `SumOf S N t`: `t` is a sum of `N` elements of `S`;
* `V1k n β k`, `V2k n β k`: `V₁(n;k)` and `V₂(n;k)`, per deal;
* `Coin`, `CoinFirst`, `CoinSecond` and their strategies `play p` at the bias `p`; `Rob n ε` is
  `R(n;ε)`;
* `xfam`, `xu`: the family `x(u)` of Lemma `lem:families`, and `xuCoin`, its coin strategy.
-/

namespace LimRand

open Kuhn Finset

/-! ## Probabilities in a set -/

/-- The multiples of `1/k` in `[0, 1]`: the probabilities that a device with `k` equally likely
outcomes can give to a single decision. -/
def grid (k : ℕ) : Set ℝ := {t | ∃ j : ℕ, j ≤ k ∧ t = (j : ℝ) / k}

/-- The probabilities `0`, `p`, `1 - p` and `1` of a coin that lands heads with probability `p`. -/
def coinSet (p : ℝ) : Set ℝ := {0, p, 1 - p, 1}

/-- The behavioural probabilities of the first player's strategy `x` lie in `S`: with each card
`c` the strategy bets with a probability `s ∈ S` and, after a check and a bet, calls with a
probability `t ∈ S`, so that `B(c) = s`, `K(c) = (1 - s)t` and `F(c) = (1 - s)(1 - t)`. -/
def Behav1 (n : ℕ) (S : Set ℝ) (x : First ℝ) : Prop :=
  ∀ c ∈ Icc 1 n, ∃ s ∈ S, ∃ t ∈ S,
    x.bet c = s ∧ x.call c = (1 - s) * t ∧ x.fold c = (1 - s) * (1 - t)

/-- The probabilities of the second player's strategy `y` lie in `S`. -/
def Behav2 (n : ℕ) (S : Set ℝ) (y : Second ℝ) : Prop :=
  ∀ d ∈ Icc 1 n, y.call d ∈ S ∧ y.bet d ∈ S

/-- `t` is a sum of `N` elements of `S` (repetitions allowed). -/
def SumOf (S : Set ℝ) (N : ℕ) (t : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ i < N, f i ∈ S) ∧ ∑ i ∈ range N, f i = t

/-! ## What a device with `k` outcomes guarantees -/

open KNGaps.KuhnWorthBets in
/-- `V₁(n;k)`: the most that the first player can guarantee per deal with a strategy with `k`
outcomes. -/
noncomputable def V1k (n : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  ⨆ x : {x : First ℝ // IsFirst n x ∧ Behav1 n (grid k) x}, guarantee n β x.1

open KNGaps.KuhnWorthBets in
/-- `V₂(n;k)`: the least to which the second player can hold the first per deal with a strategy
with `k` outcomes. -/
noncomputable def V2k (n : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  ⨅ y : {y : Second ℝ // IsSecond n y ∧ Behav2 n (grid k) y}, concession n β y.1

/-! ## Coin strategies -/

/-- How a coin strategy takes a decision between two actions: without the coin, never taking the
first action (`zero`) or always taking it (`one`), or by one flip, taking the first action on
heads (`heads`) or on tails (`tails`). For the first player the first action is betting, or, after
a check and a bet, calling; for the second player it is calling a bet, or betting after a check. -/
inductive Coin
  | zero
  | one
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- The probability of the first action when the coin lands heads with probability `p`. -/
def Coin.val {K : Type*} [Field K] (p : K) : Coin → K
  | .zero => 0
  | .one => 1
  | .heads => p
  | .tails => 1 - p

/-- A coin strategy of the first player: for each card, how the first player decides whether to
bet, and, after a check and a bet, whether to call. -/
structure CoinFirst where
  bet : ℕ → Coin
  call : ℕ → Coin

/-- A coin strategy of the second player: for each card, how the second player decides whether to
call a bet, and whether to bet after a check. -/
structure CoinSecond where
  call : ℕ → Coin
  bet : ℕ → Coin

/-- The strategy `x_p` that the coin strategy `x` gives when the coin lands heads with
probability `p`. -/
def CoinFirst.play {K : Type*} [Field K] (x : CoinFirst) (p : K) : First K where
  bet c := (x.bet c).val p
  call c := (1 - (x.bet c).val p) * (x.call c).val p
  fold c := (1 - (x.bet c).val p) * (1 - (x.call c).val p)

/-- The strategy `y_p` that the coin strategy `y` gives when the coin lands heads with
probability `p`. -/
def CoinSecond.play {K : Type*} [Field K] (y : CoinSecond) (p : K) : Second K where
  call d := (y.call d).val p
  bet d := (y.bet d).val p

open KNGaps.KuhnWorthBets in
/-- `R(n;ε)`, for the bet 1: the most that the first player can guarantee per deal with a coin
strategy when the bias of the coin is only known to lie in `[1/2 - ε, 1/2 + ε]`. -/
noncomputable def Rob (n : ℕ) (ε : ℝ) : ℝ :=
  ⨆ x : CoinFirst, ⨅ p : Set.Icc (1 / 2 - ε) (1 / 2 + ε), guarantee n 1 (x.play (p : ℝ))

/-! ## The family `x(u)` of Lemma `lem:families` -/

/-- The strategy with the cards `P < F < Q` and the probability `u`: the first player bets with
the cards below `P`; with `P` bets with probability `u` and otherwise checks and folds; checks and
folds with the cards between `P` and `F`; with `F` checks, and after a bet calls with probability
`u` and folds otherwise; checks and calls with the cards between `F` and `Q`; with each of `Q`,
`Q + 1` and `Q + 2` bets with probability `u` and otherwise checks and calls; and bets with the
cards above `Q + 2`. -/
def xfam {K : Type*} [Field K] (P F Q : ℕ) (u : K) : First K where
  bet c := if c < P then 1 else if c = P then u else if c < Q then 0
    else if c ≤ Q + 2 then u else 1
  call c := if c < F then 0 else if c = F then u else if c < Q then 1
    else if c ≤ Q + 2 then 1 - u else 0
  fold c := if c < P then 0 else if c = P then 1 - u else if c < F then 1
    else if c = F then 1 - u else 0

/-- The family `x(u)` of the paper: for `n = 18ℓ + 15` the cards `P = 2ℓ + 2`, `F = 6ℓ + 6`,
`Q = 12ℓ + 10`, and for `n = 18ℓ + 7` (used for this case) `P = 2ℓ + 1`, `F = 6ℓ + 3`,
`Q = 12ℓ + 5`. -/
def xu {K : Type*} [Field K] (n : ℕ) (u : K) : First K :=
  if n % 18 = 15 then xfam (2 * (n / 18) + 2) (6 * (n / 18) + 6) (12 * (n / 18) + 10) u
  else xfam (2 * (n / 18) + 1) (6 * (n / 18) + 3) (12 * (n / 18) + 5) u

/-- The coin strategy that plays `xfam P F Q` with its four randomised decisions taken by one flip
each, heads giving the bet or the call. -/
def coinFam (P F Q : ℕ) : CoinFirst where
  bet c := if c < P then .one else if c = P then .heads else if c < Q then .zero
    else if c ≤ Q + 2 then .heads else .one
  call c := if c < F then .zero else if c = F then .heads else .one

/-- The coin strategy of Theorem `thm:immune`(a) for `n ≡ 7` and `15 (mod 18)`: it plays `x(p)`
at the bias `p`. -/
def xuCoin (n : ℕ) : CoinFirst :=
  if n % 18 = 15 then coinFam (2 * (n / 18) + 2) (6 * (n / 18) + 6) (12 * (n / 18) + 10)
  else coinFam (2 * (n / 18) + 1) (6 * (n / 18) + 3) (12 * (n / 18) + 5)

end LimRand
