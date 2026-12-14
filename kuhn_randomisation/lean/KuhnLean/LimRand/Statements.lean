import KuhnLean.LimRand.Defs

/-!
# The statements of the results

Each result of *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect Randomisation* as a
proposition, with the label it has in the paper. The proofs are in the other files of this folder.

Optimality is that of the earlier paper: `OptX n β x` says that `x` is a strategy of the first
player and wins at least `valueSum n β`, `n(n-1)` times the value, against every strategy of the
second player, and `OptY n β y` that `y` is a strategy of the second player and holds the first to
at most `valueSum n β`. Probabilities are real numbers.
-/

namespace LimRand

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis KNGaps.KuhnWorthBets

/-- The decks of Lemma `lem:optimal` and Theorem `thm:first`: `β > 0` and `n ≥ n₀(β)`, or `β = 1`
and `n ∈ {4, 6}`. -/
def Deck0 (n : ℕ) (β : ℝ) : Prop := (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ (n = 4 ∨ n = 6))

/-- The decks of Theorem `thm:second`: `β > 0` and `n ≥ n₁(β)`, or `β = 1` and `n ≥ 3`. -/
def Deck1 (n : ℕ) (β : ℝ) : Prop := (0 < β ∧ n1 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)

/-! ## Section `sec:game` -/

/-- **Lemma `lem:optimal`.** A strategy of the first player is optimal if and only if it satisfies
the conditions (i) and (ii) of the lemma (`CondB`). -/
def LemOptimal : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck0 n β → ∀ x : First ℝ, IsFirst n x → (OptX n β x ↔ CondB n β x)

/-! ## Section `sec:every` -/

/-- **Theorem `thm:second`(a).** Every optimal strategy of the second player bets after a check
with card `d₁` with probability `φ` and with card `d₂` with probability `ψ`; so the second player
has an optimal strategy with probabilities in `S` only if `φ` and `ψ` lie in `S`. -/
def ThmSecondA : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck1 n β →
    (∀ y : Second ℝ, OptY n β y →
      y.bet (dc1 n β) = Int.fract (mu n β) ∧ y.bet (dc2 n β) = Int.fract (nu n β)) ∧
    (∀ S : Set ℝ, (∃ y, Behav2 n S y ∧ OptY n β y) →
      Int.fract (mu n β) ∈ S ∧ Int.fract (nu n β) ∈ S)

/-- **Theorem `thm:second`(b).** The second player has an optimal strategy with `k` outcomes if
and only if `kμ` and `kν` are whole numbers, and `y_n` is then one. -/
def ThmSecondB : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck1 n β → ∀ k : ℕ, 1 ≤ k →
    ((∃ y, Behav2 n (grid k) y ∧ OptY n β y) ↔
      (∃ a : ℤ, (k : ℝ) * mu n β = a) ∧ (∃ b : ℤ, (k : ℝ) * nu n β = b)) ∧
    ((∃ a : ℤ, (k : ℝ) * mu n β = a) → (∃ b : ℤ, (k : ℝ) * nu n β = b) →
      Behav2 n (grid k) (yn n β) ∧ OptY n β (yn n β))

/-- **Theorem `thm:first`(a).** If `φ > 0` and `ψ > 0`, every optimal strategy of the first player
bets with total probability `π` with the cards up to `d₁` and `n - θ` with the cards above `d₂`,
and checks and calls with total probability `d₂ - 1 - σ` with the cards between `d₁` and `d₂`. -/
def ThmFirstA : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck0 n β → 0 < Int.fract (mu n β) → 0 < Int.fract (nu n β) →
    ∀ x : First ℝ, OptX n β x →
      bL n β x = piK n β ∧ bH n β x = (n : ℝ) - tht n β ∧
        ∑ c ∈ Ioo (dc1 n β) (dc2 n β), x.call c = (dc2 n β : ℝ) - 1 - sig n β

/-- **Theorem `thm:first`(b).** If `φ > 0` and `ψ > 0` and `S ⊆ [0, 1]` contains 0 and 1, the
first player has an optimal strategy with probabilities in `S` if and only if `π`, `n - θ` and
`d₂ - 1 - σ` are sums of `d₁`, `T = n - d₂` and `M = d₂ - d₁ - 1` elements of `S`. -/
def ThmFirstB : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck0 n β → 0 < Int.fract (mu n β) → 0 < Int.fract (nu n β) →
    ∀ S : Set ℝ, S ⊆ Set.Icc 0 1 → 0 ∈ S → 1 ∈ S →
      ((∃ x, Behav1 n S x ∧ OptX n β x) ↔
        SumOf S (dc1 n β) (piK n β) ∧ SumOf S (n - dc2 n β) ((n : ℝ) - tht n β) ∧
          SumOf S (dc2 n β - dc1 n β - 1) ((dc2 n β : ℝ) - 1 - sig n β))

/-- **Theorem `thm:first`(c).** If `φ > 0` and `ψ > 0`, the first player has an optimal strategy
with `k` outcomes if and only if `kπ` and `kσ` are whole numbers, and `x_n` is then one. -/
def ThmFirstC : Prop :=
  ∀ (n : ℕ) (β : ℝ), Deck0 n β → 0 < Int.fract (mu n β) → 0 < Int.fract (nu n β) →
    ∀ k : ℕ, 1 ≤ k →
      ((∃ x, Behav1 n (grid k) x ∧ OptX n β x) ↔
        (∃ a : ℤ, (k : ℝ) * piK n β = a) ∧ (∃ b : ℤ, (k : ℝ) * sig n β = b)) ∧
      ((∃ a : ℤ, (k : ℝ) * piK n β = a) → (∃ b : ℤ, (k : ℝ) * sig n β = b) →
        Behav1 n (grid k) (xn n β) ∧ OptX n β (xn n β))

/-- **Lemma `lem:integrality`.** For a bet `β = β₁/β₂`: if the behavioural probabilities of `x`
are multiples of `1/k`, then `β₂k²n(n-1)g(x)` is a whole number; if the probabilities of `y` are,
then `β₂k n(n-1)h(y)` is. Hence `V₁(n;k) = V(n)` requires `β₂k²n(n-1)V(n)`, and `V₂(n;k) = V(n)`
requires `β₂k n(n-1)V(n)`, to be a whole number. -/
def LemIntegrality : Prop :=
  ∀ (β₁ β₂ : ℕ) (β : ℝ), 0 < β₁ → 0 < β₂ → β = (β₁ : ℝ) / β₂ → ∀ n k : ℕ, 1 ≤ k →
    (∀ x : First ℝ, Behav1 n (grid k) x →
      ∃ z : ℤ, (β₂ : ℝ) * k ^ 2 * ((n : ℝ) * (n - 1) * guarantee n β x) = z) ∧
    (∀ y : Second ℝ, Behav2 n (grid k) y →
      ∃ z : ℤ, (β₂ : ℝ) * k * ((n : ℝ) * (n - 1) * concession n β y) = z) ∧
    (V1k n β k = V n β → ∃ z : ℤ, (β₂ : ℝ) * k ^ 2 * ((n : ℝ) * (n - 1) * V n β) = z) ∧
    (V2k n β k = V n β → ∃ z : ℤ, (β₂ : ℝ) * k * ((n : ℝ) * (n - 1) * V n β) = z)

/-- `C₁(β, k) = ((2+β)/2 + βA)/k + ((2+β)²/16 + βA²/4)/k²`, with `A = (β₁+β₂)/gcd(β₁, 2)` for
`β = β₁/β₂` in lowest terms (`KNGaps.KuhnWorthBets.AA`). -/
def C1k (β : ℚ) (k : ℕ) : ℚ :=
  ((2 + β) / 2 + β * AA β) / k + ((2 + β) ^ 2 / 16 + β * AA β ^ 2 / 4) / k ^ 2

/-- **Theorem `thm:worth`(a).** For a rational bet `β > 0`, every `k ≥ 1` and every `n ≥ n₃(β)`,
`n(n-1)(V(n) - V₁(n;k)) ≤ C₁(β, k)`. Here `n₃(β)` is the bound of Theorem 27 of the earlier paper
(`KNGaps.KuhnWorthBets.n3`). -/
def ThmWorthA : Prop :=
  ∀ (β : ℚ), 0 < β → ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, n3 β ≤ n →
    (n : ℝ) * (n - 1) * (V n β - V1k n β k) ≤ C1k β k

/-- The values of `n₃(β)` stated before Theorem `thm:worth`: 93, 49, 37, 51 and 48 for the bets
`1/2`, 1, 2, 3 and 4. -/
def N3Values : Prop :=
  n3 (1 / 2) = 93 ∧ n3 1 = 49 ∧ n3 2 = 37 ∧ n3 3 = 51 ∧ n3 4 = 48

/-- **Theorem `thm:worth`(b).** For every bet `β > 0`, every `k ≥ 1` and every `n ≥ n₀(β)`, and for
the bet 1 and every `n ≥ 3`, `n(n-1)(V₂(n;k) - V(n)) ≤ max(2, β) n/k`. -/
def ThmWorthB : Prop :=
  ∀ (n : ℕ) (β : ℝ) (k : ℕ), 1 ≤ k → ((0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) →
    (n : ℝ) * (n - 1) * (V2k n β k - V n β) ≤ max 2 β * n / k

/-! ## Section `sec:bet1`: the bet 1 -/

/-- The condition of Theorem `thm:p1` on `r = n mod 18` and `k`. -/
def P1cond (r k : ℕ) : Prop :=
  (r = 1 ∨ r = 11 ∨ r = 13) ∨
  ((r = 7 ∨ r = 15) ∧ 2 ≤ k) ∨
  ((r = 3 ∨ r = 5 ∨ r = 9 ∨ r = 17) ∧ 3 ∣ k) ∨
  ((r = 0 ∨ r = 4 ∨ r = 8) ∧ 4 ∣ k) ∨
  ((r = 2 ∨ r = 6 ∨ r = 10 ∨ r = 12 ∨ r = 14 ∨ r = 16) ∧ 12 ∣ k)

/-- **Theorem `thm:p1`.** For the bet 1, `V₁(n;k) = V(n)`, that is, the first player has an
optimal strategy with `k` outcomes, if and only if the condition on `n mod 18` and `k` holds. -/
def ThmP1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
    (V1k n 1 k = V n 1 ↔ P1cond (n % 18) k) ∧
    ((∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) ↔ P1cond (n % 18) k)

/-- **Corollary `cor:p1`.** For the bet 1: the first player can play optimally with a fair coin
(two outcomes) if and only if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`, which holds if and only if
`N(n)` is a whole number; with a die (six outcomes) if and only if `n` is odd; and with twelve
outcomes for every `n`. For even `n`, no odd number of outcomes suffices, and two fair coins (four
outcomes) suffice if and only if `n ≡ 0, 4` or `8 (mod 18)`. -/
def CorP1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((∃ x, Behav1 n (grid 2) x ∧ OptX n 1 x) ↔
      n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15) ∧
    ((n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15) ↔
      ∃ z : ℤ, (N1 n : ℝ) = z) ∧
    ((∃ x, Behav1 n (grid 6) x ∧ OptX n 1 x) ↔ n % 2 = 1) ∧
    (∃ x, Behav1 n (grid 12) x ∧ OptX n 1 x) ∧
    (n % 2 = 0 → ∀ k : ℕ, k % 2 = 1 → ¬ ∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) ∧
    (n % 2 = 0 →
      ((∃ x, Behav1 n (grid 4) x ∧ OptX n 1 x) ↔ n % 18 = 0 ∨ n % 18 = 4 ∨ n % 18 = 8))

/-- The condition of Theorem `thm:p2`: `6/gcd(n-1, 6)` divides `k`. -/
def P2cond (n k : ℕ) : Prop :=
  n % 6 = 1 ∨ (n % 6 = 4 ∧ 2 ∣ k) ∨ ((n % 6 = 3 ∨ n % 6 = 5) ∧ 3 ∣ k) ∨
    ((n % 6 = 0 ∨ n % 6 = 2) ∧ 6 ∣ k)

/-- **Theorem `thm:p2`.** For the bet 1, `V₂(n;k) = V(n)`, that is, the second player has an
optimal strategy with `k` outcomes, if and only if `n ≡ 1 (mod 6)`; or `n ≡ 4 (mod 6)` and `k` is
even; or `n ≡ 3` or `5 (mod 6)` and 3 divides `k`; or `n ≡ 0` or `2 (mod 6)` and 6 divides `k`. -/
def ThmP2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
    (V2k n 1 k = V n 1 ↔ P2cond n k) ∧ ((∃ y, Behav2 n (grid k) y ∧ OptY n 1 y) ↔ P2cond n k)

/-- **Lemma `lem:families`.** For the bet 1: if `n ≡ 15 (mod 18)`, or `n ≡ 7 (mod 18)` and
`n ≥ 25`, then `x(u)` is optimal if and only if `1/4 ≤ u ≤ 3/4`; for `n = 7`, if and only if
`1/3 ≤ u ≤ 3/4`. -/
def LemFamilies : Prop :=
  (∀ n : ℕ, (n % 18 = 15 ∨ (n % 18 = 7 ∧ 25 ≤ n)) → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (OptX n 1 (xu n u) ↔ 1 / 4 ≤ u ∧ u ≤ 3 / 4)) ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → (OptX 7 1 (xu 7 u) ↔ 1 / 3 ≤ u ∧ u ≤ 3 / 4))

/-- **Proposition `prop:exact`(a).** For the bet 1, `n = 3` and every `k` not divisible by 3,
`n(n-1)(V(n) - V₁(n;k)) = (3⌈k/3⌉ - 1)/(3k²)`. -/
def PropExactA : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ 3 ∣ k →
    (3 : ℝ) * (3 - 1) * (V 3 1 - V1k 3 1 k) = (3 * (((k + 2) / 3 : ℕ) : ℝ) - 1) / (3 * k ^ 2)

/-- **Proposition `prop:exact`(b).** For the bet 1 and `n = 4` or `8`, `n(n-1)(V(n) - V₁(n;k))` is
`0` if `4 ∣ k`, and otherwise at least `1/(2k)` for odd `k` and at least `1/k` for
`k ≡ 2 (mod 4)`, with equality for `k ≤ 24` when `n = 4` and for `k ≤ 16` when `n = 8`. -/
def PropExactB : Prop :=
  ∀ n : ℕ, (n = 4 ∨ n = 8) → ∀ k : ℕ, 1 ≤ k →
    (k % 4 = 0 → (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) = 0) ∧
    (k % 2 = 1 → 1 / (2 * (k : ℝ)) ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k)) ∧
    (k % 4 = 2 → 1 / (k : ℝ) ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k)) ∧
    ((n = 4 ∧ k ≤ 24) ∨ (n = 8 ∧ k ≤ 16) →
      (k % 2 = 1 → (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) = 1 / (2 * k)) ∧
      (k % 4 = 2 → (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) = 1 / k))

/-- **Proposition `prop:exact`(c).** For the bet 1 and `n ∈ {4, 10, 16, 22}`: for every odd `k`,
`n(n-1)(V₂(n;k) - V(n)) ≥ (2n-5)/(6k)`, with equality for `3 ≤ k ≤ 25`; for even `k` it is `0`,
and for `k = 1` it is `(2n+1)/6`. -/
def PropExactC : Prop :=
  ∀ n : ℕ, (n = 4 ∨ n = 10 ∨ n = 16 ∨ n = 22) → ∀ k : ℕ, 1 ≤ k →
    (k % 2 = 1 → (2 * (n : ℝ) - 5) / (6 * k) ≤ (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1)) ∧
    (k % 2 = 1 → 3 ≤ k → k ≤ 25 →
      (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = (2 * n - 5) / (6 * k)) ∧
    (k % 2 = 0 → (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = 0) ∧
    (k = 1 → (n : ℝ) * (n - 1) * (V2k n 1 k - V n 1) = (2 * n + 1) / 6)

/-! ## Section `sec:known`: a coin of known bias -/

/-- For the bet 1, the first player can play optimally with a coin that lands heads with
probability `p`: some strategy with probabilities in `{0, p, 1 - p, 1}` is optimal. -/
def Works1 (n : ℕ) (p : ℝ) : Prop := ∃ x, Behav1 n (coinSet p) x ∧ OptX n 1 x

/-- For the bet 1, the second player can play optimally with a coin of bias `p`. -/
def Works2 (n : ℕ) (p : ℝ) : Prop := ∃ y, Behav2 n (coinSet p) y ∧ OptY n 1 y

/-- **Theorem `thm:known`(a).** For the bet 1 and even `n`: `d₁`, `σ` and `π` are as in
`eq:pieven`; the first player can play optimally with a coin of bias `p` if and only if `π`, `3π`
and `n/2 - 1 - 3π` are sums of `d₁`, `(n-2)/2` and `n/2 - d₁` elements of `{0, p, 1 - p, 1}`; a
bias that works for `n` works for `n + 18`; no irrational bias works, nor `p = 1/2`; `p = 1/4`
works if and only if `n ≡ 0, 4` or `8 (mod 18)`; `p = 5/12` works for every even `n` except 4, 6,
8, 10, 12, 20 and 30; and no bias works for `n = 6, 10, 12`. -/
def ThmKnownA : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 →
    (dc1 n (1 : ℝ) = (n + 4) / 6 ∧
      sig n (1 : ℝ) = ((n : ℝ) + 1 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 4 ∧
      piK n (1 : ℝ) = ((n : ℝ) - 3 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 12 ∧
      piK n (1 : ℝ) = (sig n (1 : ℝ) - 1) / 3) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (Works1 n p ↔
        SumOf (coinSet p) (dc1 n (1 : ℝ)) (piK n 1) ∧
        SumOf (coinSet p) ((n - 2) / 2) (3 * piK n 1) ∧
        SumOf (coinSet p) (n / 2 - dc1 n (1 : ℝ)) ((n : ℝ) / 2 - 1 - 3 * piK n 1))) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → Works1 n p → Works1 (n + 18) p) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → Irrational p → ¬ Works1 n p) ∧
    ¬ Works1 n (1 / 2) ∧
    (Works1 n (1 / 4) ↔ n % 18 = 0 ∨ n % 18 = 4 ∨ n % 18 = 8) ∧
    (Works1 n (5 / 12) ↔ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 10 ∧ n ≠ 12 ∧ n ≠ 20 ∧ n ≠ 30) ∧
    ((n = 6 ∨ n = 10 ∨ n = 12) → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ¬ Works1 n p)

/-- **Theorem `thm:known`(b).** For the bet 1 and odd `n`, the first player can play optimally with
a coin of bias `p` if `n ≡ 1, 11` or `13 (mod 18)`, for every `p`; if `n ≡ 3, 5, 9` or
`17 (mod 18)` and `p ∈ {1/3, 2/3}`; and if `n ≡ 7` or `15 (mod 18)` and `1/4 ≤ p ≤ 3/4`. -/
def ThmKnownB : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
    ((n % 18 = 1 ∨ n % 18 = 11 ∨ n % 18 = 13) → ∀ p : ℝ, 0 ≤ p → p ≤ 1 → Works1 n p) ∧
    ((n % 18 = 3 ∨ n % 18 = 5 ∨ n % 18 = 9 ∨ n % 18 = 17) →
      Works1 n (1 / 3) ∧ Works1 n (2 / 3)) ∧
    ((n % 18 = 7 ∨ n % 18 = 15) → ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 → Works1 n p)

/-- **Theorem `thm:known`(c).** For the bet 1, the second player can play optimally with a coin of
bias `p` if and only if `n ≡ 1 (mod 6)`; or `n ≡ 4 (mod 6)` and `p = 1/2`; or `n ≡ 3` or
`5 (mod 6)` and `p ∈ {1/3, 2/3}`. -/
def ThmKnownC : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (Works2 n p ↔ n % 6 = 1 ∨ (n % 6 = 4 ∧ p = 1 / 2) ∨
      ((n % 6 = 3 ∨ n % 6 = 5) ∧ (p = 1 / 3 ∨ p = 2 / 3)))

/-! ## Section `sec:unknown`: a coin of unknown bias -/

/-- **Theorem `thm:immune`(a).** For the bet 1: the first player has a coin strategy that is
optimal for every bias in an interval of positive length if and only if `N(n)` is a whole number,
that is, `n ≡ 1, 7, 11, 13` or `15 (mod 18)`. For `n ≡ 15`, and for `n ≡ 7` with `n ≥ 25`, the
coin strategy that plays `x(u)` with heads giving the bet or the call is optimal for every
`p ∈ [1/4, 3/4]`, so that `R(n;1/4) = V(n)`; for `n = 7` it is optimal for every `p ∈ [1/3, 3/4]`,
so that `R(7;1/6) = V(7)`. For `n ≡ 15 (mod 18)`, no coin strategy is optimal for every
`p ∈ [1/2 - ε, 1/2 + ε]` with `ε > 1/4`. -/
def ThmImmuneA : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((∃ (x : CoinFirst) (a b : ℝ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ p ∈ Set.Icc a b, OptX n 1 (x.play p)) ↔ ∃ z : ℤ, (N1 n : ℝ) = z) ∧
    ((∃ z : ℤ, (N1 n : ℝ) = z) ↔
      n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15) ∧
    ((n % 18 = 15 ∨ (n % 18 = 7 ∧ 25 ≤ n)) →
      (∀ p : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 → OptX n 1 ((xuCoin n).play p)) ∧ Rob n (1 / 4) = V n 1) ∧
    (n = 7 →
      (∀ p : ℝ, 1 / 3 ≤ p → p ≤ 3 / 4 → OptX n 1 ((xuCoin n).play p)) ∧ Rob n (1 / 6) = V n 1) ∧
    (n % 18 = 15 → ∀ (x : CoinFirst) (ε : ℝ), 1 / 4 < ε →
      ¬ ∀ p ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε), OptX n 1 (x.play p))

/-- **Theorem `thm:immune`(b).** For the bet 1, the second player has a coin strategy that is
optimal for every bias in an interval of positive length if and only if `n ≡ 1 (mod 6)`. -/
def ThmImmuneB : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((∃ (y : CoinSecond) (a b : ℝ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ p ∈ Set.Icc a b, OptY n 1 (y.play p)) ↔ n % 6 = 1)

/-- **Theorem `thm:immune`(c).** For the bet 1: for even `n`, every coin strategy of the first
player is optimal for at most one bias; for `n ≡ 3, 5, 9` or `17 (mod 18)`, for at most finitely
many. -/
def ThmImmuneC : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (n % 2 = 0 → ∀ x : CoinFirst, {p : ℝ | OptX n 1 (x.play p)}.Subsingleton) ∧
    ((n % 18 = 3 ∨ n % 18 = 5 ∨ n % 18 = 9 ∨ n % 18 = 17) →
      ∀ x : CoinFirst, {p : ℝ | OptX n 1 (x.play p)}.Finite)

end LimRand
