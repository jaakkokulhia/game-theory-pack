import KuhnLean.Kuhn.Defs

/-!
# Brute-force check of Theorem 1 of the Kuhn paper (not part of the build)

Run with `lake env lean KuhnLean/Kuhn/CheckValue.lean`.  The payoff is a sum over the cards `c` of
the first player of terms that depend on his strategy only through card `c`, and likewise for the
second player; so the most the first player can win against `y_n` is the sum over his cards of the
best of his three pure actions, and the least he wins with `x_n` is the sum over her cards of the
worst for him of her four pure actions.  Both are computed from `dealPayoff` directly.
-/

namespace Kuhn.Check

open Kuhn

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

def cards (n : ℕ) : List ℕ := (List.range n).map (· + 1)

/-- `n₀(β)`, rounded up. -/
def n0 (β : ℚ) : ℕ := (max (4 + β + 2 / β) (3 + 3 * β / 2 + β ^ 2 / 4)).ceil.toNat

def pureFirst : List (First ℚ) :=
  [⟨fun _ => 1, fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, fun _ => 1, fun _ => 0⟩,
   ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩]

def pureSecond : List (Second ℚ) :=
  [⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => 0, fun _ => 1⟩, ⟨fun _ => 1, fun _ => 0⟩,
   ⟨fun _ => 1, fun _ => 1⟩]

/-- The first player's winnings with card `c` against `y`, summed over her cards. -/
def rowSum (n : ℕ) (β : ℚ) (x : First ℚ) (y : Second ℚ) (c : ℕ) : ℚ :=
  ((cards n).filter (· ≠ c)).foldl (fun s d => s + dealPayoff β x y c d) 0

/-- The first player's winnings against her card `d`, summed over his cards. -/
def colSum (n : ℕ) (β : ℚ) (x : First ℚ) (y : Second ℚ) (d : ℕ) : ℚ :=
  ((cards n).filter (· ≠ d)).foldl (fun s c => s + dealPayoff β x y c d) 0

def most (n : ℕ) (β : ℚ) (y : Second ℚ) : ℚ :=
  (cards n).foldl (fun s c => s + ((pureFirst.map fun x => rowSum n β x y c).foldl max (-10^9))) 0

def least (n : ℕ) (β : ℚ) (x : First ℚ) : ℚ :=
  (cards n).foldl (fun s d => s + ((pureSecond.map fun y => colSum n β x y d).foldl min (10^9))) 0

def strategiesOk (n : ℕ) (β : ℚ) : Bool :=
  (cards n).all fun c =>
    let x := xn n β
    let y := yn n β
    0 ≤ x.bet c && 0 ≤ x.call c && 0 ≤ x.fold c && x.bet c + x.call c + x.fold c == 1 &&
      0 ≤ y.call c && y.call c ≤ 1 && 0 ≤ y.bet c && y.bet c ≤ 1

-- For `n₀(β) ≤ n < n₀(β) + 30`: `x_n` and `y_n` are strategies, the most the first player can
-- win against `y_n` and the least he wins with `x_n` both equal `payoff x_n y_n`, and this is
-- the formula of Theorem 1.  The output lists the failures.
#eval bets.filterMap fun β =>
  let bad := (List.range 30).filter fun i => let n := n0 β + i
    !(strategiesOk n β && most n β (yn n β) == payoff n β (xn n β) (yn n β) &&
      least n β (xn n β) == payoff n β (xn n β) (yn n β) &&
      payoff n β (xn n β) (yn n β) == valueSum n β)
  if bad.isEmpty then none else some (β, bad.map (n0 β + ·))

-- `n₀(β)` for the bets checked.
#eval bets.map fun β => (β, n0 β)

end Kuhn.Check
