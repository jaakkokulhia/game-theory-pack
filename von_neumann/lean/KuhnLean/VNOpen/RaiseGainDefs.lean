import KuhnLean.VNOpen.RaiseIdent

/-!
# Alternating bids with any number of raises: the formulas for the gains

Statements used in the proofs of the theorems on alternating bids with raises. A plan `(ℓ, true)` or
`(ℓ, false)` of `RaiseDefs` makes every bet below `ℓ` and calls the `ℓ`th bet, or folds to it. All
comparisons between plans reduce to two: calling against folding at the `ℓ`th bet, and making the
`(ℓ+1)`th bet and folding to the next one against folding to the `ℓ`th bet.

* `GainFormulas K s`: these differences for hands in `[0, 1]`, against any strategy of the other player.
* `WeightFormulas K s`: with which hands the strategies `strat1C`, `strat2C` bet and call.
* `callG`, `betG`, `FiniteFormulas`: the differences for `n` hands dealt with replacement, against the
  strategies with the cut points `A`, `Y`, `C`, `T`.
* `TotalStatement`: the first player's total with replacement.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

/-- The differences between the gains of neighbouring plans, for hands in `[0, 1]`. -/
structure GainFormulas (K : ℕ) (s : ℕ → ℝ) : Prop where
  /-- the first player checks -/
  check : ∀ η : ℝ → Plan2 K → ℝ, IsStrat η → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (game K s).gain1 η (toPlan1 K (0, true)) x = s 0 * (2 * x - 1)
  /-- the first player makes the first bet and folds to the second -/
  first : ∀ η : ℝ → Plan2 K → ℝ, IsStrat η → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (game K s).gain1 η (toPlan1 K (2, false)) x = ∫ y in (0 : ℝ)..1,
      ((1 - call2 η 1 y - bet2 η 2 y) * s 0 + call2 η 1 y * (s 1 * sg x y) - bet2 η 2 y * s 1)
  /-- the first player calls the `ℓ`th bet instead of folding -/
  callD1 : ∀ η : ℝ → Plan2 K → ℝ, IsStrat η → ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ →
    (game K s).gain1 η (toPlan1 K (ℓ, true)) x - (game K s).gain1 η (toPlan1 K (ℓ, false)) x =
      ∫ y in (0 : ℝ)..1, bet2 η ℓ y * (s ℓ * sg x y + s (ℓ - 1))
  /-- the first player makes the `(ℓ+1)`th bet and folds to the next, instead of folding -/
  betD1 : ∀ η : ℝ → Plan2 K → ℝ, IsStrat η → ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ ℓ, 2 ≤ ℓ → ℓ < K → Even ℓ →
    (game K s).gain1 η (toPlan1 K (ℓ + 2, false)) x - (game K s).gain1 η (toPlan1 K (ℓ, false)) x =
      ∫ y in (0 : ℝ)..1, ((bet2 η ℓ y - call2 η (ℓ + 1) y - bet2 η (ℓ + 2) y) * (s ℓ + s (ℓ - 1)) +
        call2 η (ℓ + 1) y * (s (ℓ + 1) * sg x y + s (ℓ - 1)) -
        bet2 η (ℓ + 2) y * (s (ℓ + 1) - s (ℓ - 1)))
  /-- the second player calls the `ℓ`th bet instead of folding -/
  callD2 : ∀ ξ : ℝ → Plan1 K → ℝ, IsStrat ξ → ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ →
    (game K s).gain2 ξ (toPlan2 K (ℓ, false)) y - (game K s).gain2 ξ (toPlan2 K (ℓ, true)) y =
      ∫ x in (0 : ℝ)..1, bet1 ξ ℓ x * (s ℓ * sg y x + s (ℓ - 1))
  /-- the second player makes the `(ℓ+1)`th bet and folds to the next, instead of folding -/
  betD2 : ∀ ξ : ℝ → Plan1 K → ℝ, IsStrat ξ → ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ℓ, 1 ≤ ℓ → ℓ < K → Odd ℓ →
    (game K s).gain2 ξ (toPlan2 K (ℓ, false)) y - (game K s).gain2 ξ (toPlan2 K (ℓ + 2, false)) y =
      ∫ x in (0 : ℝ)..1, ((bet1 ξ ℓ x - call1 ξ (ℓ + 1) x - bet1 ξ (ℓ + 2) x) * (s ℓ + s (ℓ - 1)) +
        call1 ξ (ℓ + 1) x * (s (ℓ + 1) * sg y x + s (ℓ - 1)) -
        bet1 ξ (ℓ + 2) x * (s (ℓ + 1) - s (ℓ - 1)))
  /-- a player who has made the last bet has no decision left -/
  last1 : ∀ (η : ℝ → Plan2 K → ℝ) (x : ℝ), Even (K + 1) →
    (game K s).gain1 η (toPlan1 K (K + 1, true)) x = (game K s).gain1 η (toPlan1 K (K + 1, false)) x
  last2 : ∀ (ξ : ℝ → Plan1 K → ℝ) (y : ℝ), Odd (K + 1) →
    (game K s).gain2 ξ (toPlan2 K (K + 1, true)) y = (game K s).gain2 ξ (toPlan2 K (K + 1, false)) y

/-- With which hands `strat1C` and `strat2C` bet and call. -/
structure WeightFormulas (K : ℕ) (s : ℕ → ℝ) : Prop where
  bet_first : ∀ x ∈ Set.Ico (0 : ℝ) 1, bet1 (pureS (strat1C s K)) 1 x =
    if x < β s K 1 ∨ t s K 1 ≤ x then 1 else 0
  check : ∀ x ∈ Set.Ico (0 : ℝ) 1, call1 (pureS (strat1C s K)) 0 x =
    if β s K 1 ≤ x ∧ x < t s K 1 then 1 else 0
  bet1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ ℓ, 3 ≤ ℓ → ℓ ≤ K → Odd ℓ → bet1 (pureS (strat1C s K)) ℓ x =
    if (y s K ℓ ≤ x ∧ x < c s K (ℓ - 1)) ∨ t s K ℓ ≤ x then 1 else 0
  call1 : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → call1 (pureS (strat1C s K)) ℓ x =
    if c s K ℓ ≤ x ∧ x < t s K (ℓ + 1) then 1 else 0
  bet2 : ∀ z ∈ Set.Ico (0 : ℝ) 1, ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → bet2 (pureS (strat2C s K)) ℓ z =
    if (y s K ℓ ≤ z ∧ z < c s K (ℓ - 1)) ∨ t s K ℓ ≤ z then 1 else 0
  call2 : ∀ z ∈ Set.Ico (0 : ℝ) 1, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ → call2 (pureS (strat2C s K)) ℓ z =
    if c s K ℓ ≤ z ∧ z < t s K (ℓ + 1) then 1 else 0

/-! ## Finitely many hands -/

section finite

variable (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ)

/-- The number (measure) of the bluffs at the `ℓ`th bet above the continuous hand `z`, the hand `j` being
spread over `[j, j + 1)`. -/
def bluffsAbove (ℓ : ℕ) (z : ℝ) : ℝ :=
  max 0 (min (bF A Y C ℓ) ((if ℓ = 1 then (A : ℝ) else C (ℓ - 1)) - z))

/-- What calling the `ℓ`th bet with the continuous hand `z` gains over folding, with replacement. -/
def callG (ℓ : ℕ) (z : ℝ) : ℝ :=
  sig s ℓ * bF A Y C ℓ - d s ℓ * vF n T ℓ + 2 * s ℓ * max 0 (z - T ℓ) -
    2 * s ℓ * bluffsAbove A Y C ℓ z

/-- What making the `(ℓ+1)`th bet and folding to the next one gains over folding to the `ℓ`th bet. -/
def betG (ℓ : ℕ) (z : ℝ) : ℝ :=
  sig s (ℓ + 1) * fF A Y C T (ℓ + 1) - (s (ℓ + 1) - s (ℓ - 1)) * (bF A Y C ℓ + vF n T ℓ) +
    2 * s (ℓ + 1) * max 0 (min z (T (ℓ + 2)) - C (ℓ + 1))

/-- The differences between the totals of neighbouring plans for `n` hands dealt with replacement,
against the strategies with the cut points `A`, `Y`, `C`, `T`. The hand `k` is at `k + 1/2`. -/
structure FiniteFormulas : Prop where
  check : ∀ k < n, (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (0, true)) k =
    2 * ((k : ℝ) + 1 / 2) - n
  first : ∀ k < n, (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (2, false)) k =
    Y 2 - s 1 * ((n : ℝ) - Y 2) + 2 * s 1 * max 0 (min ((k : ℝ) + 1 / 2) (T 2) - C 1)
  callD1 : ∀ k < n, ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ →
    (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (ℓ, true)) k -
      (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (ℓ, false)) k =
      callG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  betD1 : ∀ k < n, ∀ ℓ, 2 ≤ ℓ → ℓ < K → Even ℓ →
    (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (ℓ + 2, false)) k -
      (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (ℓ, false)) k =
      betG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  callD2 : ∀ k < n, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ →
    (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (ℓ, false)) k -
      (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (ℓ, true)) k =
      callG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  betD2 : ∀ k < n, ∀ ℓ, 1 ≤ ℓ → ℓ < K → Odd ℓ →
    (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (ℓ, false)) k -
      (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (ℓ + 2, false)) k =
      betG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  last1 : ∀ k < n, Even (K + 1) →
    (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (K + 1, true)) k =
      (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (K + 1, false)) k
  last2 : ∀ k < n, Odd (K + 1) →
    (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (K + 1, true)) k =
      (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (K + 1, false)) k

/-- The first player's total with replacement, when the conditions common to both ways of dealing hold. -/
def TotalStatement : Prop := Cond K n s A Y C T →
  (game K s).payW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) = totalR K n s A Y C T

end finite

end VNOpen.Raise
