import KuhnLean.LimRand.Statements

/-!
# The strategies of Ganzfried for the bet 1 (Proposition `prop:ganzfried`)

The strategies that Ganzfried (2026, Appendix C) stated for the bet 1 and every `n ≥ 3`, as the
paper describes them (Section `sec:game`) and as its program `check_ganzfried.py` evaluates them.
With `m = n - 1`, floors and fractional parts of `m/k` are written with natural division and
remainder: `⌊m/k⌋ = (n-1)/k` and `{m/k} = ((n-1) mod k)/k`.

* The second player calls a bet with the cards above `⌊m/3⌋ + 2`, and with that card with
  probability `1 - {m/3}`; after a check the second player bets with the cards up to `⌊m/6⌋` and
  above `⌊m/2⌋ + 2`, with card `⌊m/6⌋ + 1` with probability `{m/6}` and with card `⌊m/2⌋ + 2`
  with probability `1 - {m/2}`.
* For odd `n` the first player bets with the cards up to `⌊m/9⌋` and above `⌊2m/3⌋ + 2`, with card
  `⌊m/9⌋ + 1` with probability `{m/9}` and with card `⌊2m/3⌋ + 2` with probability `1 - {2m/3}`,
  and checks with the others. After a check and a bet, with `j = ⌊m/6⌋ + 1`, `q(i)` the probability
  of checking with card `i` and `F = (1/3) Σ_{i > j} q(i)`, the first player folds with the cards
  up to `j` and calls with card `c > j` with probability `(Σ_{j < i ≤ c} q(i) - F)/q(c)` cut to
  `[0, 1]`: the strategy folds with the cards `c` with `Σ_{j < i ≤ c} q(i) < F`, randomises at the
  first card where the sum reaches `F`, and calls above it, so that the folds above `j` take the
  fraction `1/3` of the checking probability there.
* For even `n` the first player bets with the cards below `L = ⌈m/9⌉` and above `H = ⌊2m/3⌋ + 2`,
  with card `L` with probability `p_L` (which depends on `n mod 18`) and with card `H` with
  probability `3/4` if `n ≡ 4 (mod 6)` and `1/4` otherwise, and checks with the others; after a
  check and a bet the first player folds with the cards below `C = ⌈(n+2)/3⌉`, calls with the
  cards above it, and calls with `C` with probability `1/4` if `n ≡ 4 (mod 6)` and `3/4`
  otherwise.
-/

namespace LimRand

open Kuhn Finset

variable {K : Type*} [Field K] [LinearOrder K]

/-- `{t/k}` for a natural number `t`: `(t mod k)/k`. -/
def fr (t k : ℕ) : K := ((t % k : ℕ) : K) / k

/-- Ganzfried's strategy of the second player. -/
def gzSecond (n : ℕ) : Second K where
  call d := if d ≤ (n - 1) / 3 + 1 then 0 else if d = (n - 1) / 3 + 2 then 1 - fr (n - 1) 3 else 1
  bet d := if d ≤ (n - 1) / 6 then 1 else if d = (n - 1) / 6 + 1 then fr (n - 1) 6
    else if d ≤ (n - 1) / 2 + 1 then 0 else if d = (n - 1) / 2 + 2 then 1 - fr (n - 1) 2 else 1

/-- `p_L` for even `n`, by `n mod 18`. -/
def gzPL (r : ℕ) : K :=
  if r = 0 then 3 / 4 else if r = 2 then 1 / 12 else if r = 4 then 1 / 4 else if r = 6 then 5 / 12
  else if r = 8 then 3 / 4 else if r = 10 then 11 / 12 else if r = 12 then 1 / 12
  else if r = 14 then 5 / 12 else 7 / 12

/-- The first player's probability of betting with card `c` in Ganzfried's strategy. -/
def gzBet (n c : ℕ) : K :=
  if n % 2 = 1 then
    (if c ≤ (n - 1) / 9 then 1 else if c = (n - 1) / 9 + 1 then fr (n - 1) 9
      else if c ≤ 2 * (n - 1) / 3 + 1 then 0
      else if c = 2 * (n - 1) / 3 + 2 then 1 - fr (2 * (n - 1)) 3 else 1)
  else
    (if c < (n + 7) / 9 then 1 else if c = (n + 7) / 9 then gzPL (n % 18)
      else if c < 2 * (n - 1) / 3 + 2 then 0
      else if c = 2 * (n - 1) / 3 + 2 then (if n % 6 = 4 then 3 / 4 else 1 / 4) else 1)

/-- The first player's probability of calling with card `c` after a check and a bet in
Ganzfried's strategy. -/
def gzCall (n c : ℕ) : K :=
  if n % 2 = 1 then
    (let j := (n - 1) / 6 + 1
     let F : K := (∑ i ∈ Ioc j n, (1 - gzBet n i)) / 3
     if c ≤ j then 0
     else max 0 (min 1 (((∑ i ∈ Ioc j c, (1 - gzBet n i)) - F) / (1 - gzBet n c))))
  else
    (if c < (n + 4) / 3 then 0 else if c = (n + 4) / 3 then (if n % 6 = 4 then 1 / 4 else 3 / 4)
      else 1)

/-- Ganzfried's strategy of the first player. -/
def gzFirst (n : ℕ) : First K where
  bet c := gzBet n c
  call c := (1 - gzBet n c) * gzCall n c
  fold c := (1 - gzBet n c) * (1 - gzCall n c)

/-- The strategy `x̂_n` of Table 2 of K1 with real probabilities. -/
noncomputable def xhatR (n : ℕ) : First ℝ where
  bet c := ((KNGaps.KuhnXhat.xhat' n).bet c : ℝ)
  call c := ((KNGaps.KuhnXhat.xhat' n).call c : ℝ)
  fold c := ((KNGaps.KuhnXhat.xhat' n).fold c : ℝ)

/-- **Proposition `prop:ganzfried`.** For the bet 1 and every `n ≥ 3`: Ganzfried's strategy of the
second player is `y_n` and is optimal; Ganzfried's strategy of the first player is optimal; it is
`x̂_n` if and only if `n` is even or `n ≡ 1` or `7 (mod 18)`; and it uses no randomisation if and
only if `n ≡ 1 (mod 18)`. -/
def PropGanzfried : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ d ∈ Icc 1 n, (gzSecond n : Second ℝ).call d = (yn n 1).call d ∧
      (gzSecond n : Second ℝ).bet d = (yn n 1).bet d) ∧
    OptY n 1 (gzSecond n : Second ℝ) ∧ OptX n 1 (gzFirst n : First ℝ) ∧
    ((∀ c ∈ Icc 1 n, (gzFirst n : First ℝ).bet c = (xhatR n).bet c ∧
        (gzFirst n : First ℝ).call c = (xhatR n).call c ∧
        (gzFirst n : First ℝ).fold c = (xhatR n).fold c) ↔
      (n % 2 = 0 ∨ n % 18 = 1 ∨ n % 18 = 7)) ∧
    (IsPure1 n (gzFirst n : First ℝ) ↔ n % 18 = 1)

end LimRand
