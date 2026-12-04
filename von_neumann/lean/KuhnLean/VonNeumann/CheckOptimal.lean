import KuhnLean.VonNeumann.Theorem1b
import KuhnLean.VonNeumann.Value

/-!
# Brute-force checks of Theorem 1(a), 1(c) and Corollary 1 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckOptimal.lean`.  A pure strategy of the first
player is optimal if it guarantees the value `min U_n / (n(n-1))` (Theorem 2).  Its guarantee is
the least payoff over the second player's pure strategies; for `n ≤ 6` this is computed by trying
all of them, and for larger `n` from `payoff = foldTotal + ∑ γ z` (`payoff_eq_callGain`), which
gives the least payoff `foldTotal + ∑ min(z, 0)` because the payoff is affine in each `γ(d)`.
Every `#eval` prints `true` or an empty list of failures.
-/

namespace VonNeumann.CheckOptimal

open VonNeumann

def ofMask (m : ℕ) (c : ℕ) : ℚ := if m.testBit (c - 1) then 1 else 0

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

def sumTo (n : ℕ) (f : ℕ → ℚ) : ℚ := (List.range n).foldl (fun s d => s + f (d + 1)) 0

/-- The least payoff of `β` over the second player's strategies, from `payoff_eq_callGain`. -/
def guarantee (n : ℕ) (b : ℚ) (β : ℕ → ℚ) : ℚ :=
  foldTotal n β + sumTo n fun d => min (callGain n b β d) 0

/-- The least payoff of `β` over all pure strategies of the second player, by brute force. -/
def guaranteeBrute (n : ℕ) (b : ℚ) (β : ℕ → ℚ) : ℚ :=
  (List.range (2 ^ n)).foldl (fun m mg => min m (payoff n b β (ofMask mg)))
    (payoff n b β (ofMask 0))

def breaks (n : ℕ) (b : ℚ) : List ℚ :=
  [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    ((List.range n).filter (fun j => 2 * j + 1 < n)).map (fun j => (2 * j + 1 : ℚ))

/-- `n(n-1)V(n) = min U_n` (Theorem 2). -/
def minU (n : ℕ) (b : ℚ) : ℚ := ((breaks n b).map (Un n b)).foldl min (Un n b 0)

/-- The masks of the optimal pure strategies of the first player. -/
def optimal (n : ℕ) (b : ℚ) : List ℕ :=
  (List.range (2 ^ n)).filter fun m => guarantee n b (ofMask m) == minU n b

/-- The mask of `{1, …, p} ∪ {n-t+1, …, n}`. -/
def blockMask (n p t : ℕ) : ℕ :=
  ((List.range n).filter fun x => x + 1 ≤ p ∨ n - t < x + 1).foldl (fun m x => m + 2 ^ x) 0

/-- `L`, `p_s`, `t_s` for a rational bet. -/
def L (b : ℚ) : ℚ := ratPeriod b

/-- The `s ≥ 1` whose window `[Ls - (b+2)/2, Ls + (b+2)/2 + 1]` contains `n`. -/
def windows (n : ℕ) (b : ℚ) : List ℕ :=
  (List.range (n + 2)).filter fun s => 1 ≤ s &&
    decide (L b * s - (b + 2) / 2 ≤ n ∧ (n : ℚ) ≤ L b * s + (b + 2) / 2 + 1)

/-- Condition (a): `s = 0` (that is `n ≤ 2 + b/2`) or a window `s ≥ 1`. -/
def condA (n : ℕ) (b : ℚ) : Bool := decide ((n : ℚ) ≤ 2 + b / 2) || !(windows n b).isEmpty

-- The guarantee formula agrees with the brute-force minimum for `n ≤ 6`.
#eval bets.all fun b => (List.range 5).all fun i => let n := i + 2
  (List.range (2 ^ n)).all fun m => guarantee n b (ofMask m) == guaranteeBrute n b (ofMask m)

-- Theorem 1(a): an optimal pure strategy exists iff condition (a) holds.
#eval bets.filterMap fun b =>
  let bad := (List.range 13).filterMap fun i => let n := i + 2
    if (optimal n b).isEmpty == !condA n b then none else some n
  if bad.isEmpty then none else some (b, bad)

-- Theorem 1(c): for a window `s ≥ 1` the only optimal pure strategy is the two-block one, with
-- `n(n-1)V = p(2n-1-p) - bt²`; for `n ≤ 2 + b/2` they are `∅` and `{n}`, with `V = 0`.
#eval bets.filterMap fun b =>
  let bad := (List.range 13).filterMap fun i => let n := i + 2
    let ok := match windows n b with
      | [s] =>
        let p := s * ratP₁ b
        let t := s * ratT₁ b
        optimal n b == [blockMask n p t] &&
          minU n b == p * (2 * n - 1 - p) - b * t ^ 2 && !decide ((n : ℚ) ≤ 2 + b / 2)
      | [] => !decide ((n : ℚ) ≤ 2 + b / 2) ||
          (optimal n b == [0, 2 ^ (n - 1)] && minU n b == 0)
      | _ => false
    if ok then none else some n
  if bad.isEmpty then none else some (b, bad)

-- Corollary 1: for `n = Ls` and `n = Ls + 1` with `Ls` whole, `n(n-1)V = b n(n-1)/((b+1)(b+4))`.
#eval bets.map fun b => (b, (List.range 4).all fun i => let s := i + 1
  let x := L b * s
  x.den != 1 || [x.num.toNat, x.num.toNat + 1].all fun n =>
    minU n b == b * n * (n - 1) / ((b + 1) * (b + 4)))

end VonNeumann.CheckOptimal
