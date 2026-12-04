import KuhnLean.VonNeumann.Defs

/-!
# Brute-force check of the statement of Theorem 1(b)

For small `n` and whole-number `b` we enumerate all pairs of pure strategies, encoded as bit masks,
and test the equilibrium property with the same `payoff` function as in `Defs`, against every pure
deviation of each player.  (Against a fixed opponent, `payoff` is affine in each betting or calling
probability separately, so a pure profile that no pure deviation improves is an equilibrium
against mixed deviations too; this is proved in `Theorem1b` and only used here to make the check
finite.)  The result is compared with a decision procedure for `Theorem1bCondition`.
-/

namespace VonNeumann.Check

open VonNeumann

/-- The pure strategy encoded by the bit mask `m`: card `c` gets `1` iff bit `c - 1` is set. -/
def ofMask (m : ℕ) (c : ℕ) : ℚ := if m.testBit (c - 1) then 1 else 0

/-- Brute force: is there a pure equilibrium with `n` cards and bet `b`? -/
def bruteHasPureEq (n : ℕ) (b : ℚ) : Bool :=
  let masks := List.range (2 ^ n)
  masks.any fun mb => masks.any fun mg =>
    let v := payoff n b (ofMask mb) (ofMask mg)
    masks.all (fun m => payoff n b (ofMask m) (ofMask mg) ≤ v) &&
    masks.all (fun m => v ≤ payoff n b (ofMask mb) (ofMask m))

/-- `Theorem1bCondition n b`, decided (it suffices to try `s ≤ n`). -/
def condition (n b : ℕ) : Bool :=
  decide ((n : ℚ) ≤ 2 + b / 2) ||
    (List.range (n + 1)).any fun s => decide (1 ≤ s) &&
      ([-1, 0, 1] : List ℤ).any fun j =>
        decide (period b * s + j * ((b + 2) / 2) ≤ n ∧
          (n : ℚ) ≤ period b * s + j * ((b + 2) / 2) + 1)

/-- The deck sizes `2 ≤ n ≤ N` where the brute force and the condition disagree. -/
def mismatches (N b : ℕ) : List ℕ :=
  (List.range (N + 1)).filter fun n => 2 ≤ n && bruteHasPureEq n b != condition n b

/-- The deck sizes `2 ≤ n ≤ N` with a pure equilibrium, by brute force. -/
def pureDecks (N b : ℕ) : List ℕ :=
  (List.range (N + 1)).filter fun n => 2 ≤ n && bruteHasPureEq n b

#eval [1, 2, 3, 4, 5].map fun b => (b, pureDecks 6 b, mismatches 6 b)

-- The condition alone, for larger decks (compare Table 1 of the note: for `b = 2`, `L = 9`).
#eval [1, 2, 3, 4].map fun b =>
  (b, period b, (List.range 61).filter fun n => 2 ≤ n && condition n b)

/-- `Theorem1bConditionRat n b`, decided (it suffices to try `s ≤ n`). -/
def conditionRat (n : ℕ) (b : ℚ) : Bool :=
  decide ((n : ℚ) ≤ 2 + b / 2) ||
    (List.range (n + 1)).any fun s => decide (1 ≤ s) &&
      ([-1, 0, 1] : List ℤ).any fun j =>
        decide (ratPeriod b * s + j * ((b + 2) / 2) ≤ n ∧
          (n : ℚ) ≤ ratPeriod b * s + j * ((b + 2) / 2) + 1)

-- Rational bets: brute force against the condition for `n ≤ 6` (expected: no mismatches).
#eval ([1/2, 3/2, 2/3, 5/2] : List ℚ).map fun b =>
  (b, (List.range 7).filter fun n => 2 ≤ n && bruteHasPureEq n b != conditionRat n b)

-- Rational bets: `L` and the deck sizes `n ≤ 40` satisfying the condition.
#eval ([1/2, 3/2, 5/2, 2/3] : List ℚ).map fun b =>
  (b, ratPeriod b, (List.range 41).filter fun n => 2 ≤ n && conditionRat n b)

-- For whole-number bets the two periods agree.
#eval (List.range 12).all fun b => b == 0 || ratPeriod b == period b

end VonNeumann.Check
