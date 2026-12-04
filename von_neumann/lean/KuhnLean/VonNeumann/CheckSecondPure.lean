import KuhnLean.VonNeumann.SecondPure

/-!
# Brute-force checks of Theorems 5 and 8 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckSecondPure.lean` once `SecondPure` is built (or
concatenate it after `SecondPure.lean`); every `#eval` prints `true`, and the last list agrees with
`vn_solve.py 3 31` (worth to the second player, n = 2..31).
-/

namespace VonNeumann.CheckSecondPure

open VonNeumann

def ofMask (m : ℕ) (c : ℕ) : ℚ := if m.testBit (c - 1) then 1 else 0

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

/-- Least of `bestReply` over all pure strategies (brute force). -/
def bruteV2 (n : ℕ) (b : ℚ) : ℚ :=
  (List.range (2 ^ n)).foldl (fun m k => min m (bestReply n b (ofMask k))) (bestReply n b (ofMask 0))

/-- Least of `U_n(0), …, U_n(n)`. -/
def minUnat (n : ℕ) (b : ℚ) : ℚ := (List.range (n + 1)).foldl (fun m C => min m (Un n b C)) (Un n b 0)

def breaks (n : ℕ) (b : ℚ) : List ℚ :=
  [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    (List.range n).map (fun j => (2 * j + 1 : ℚ))

/-- Least of `U_n` on `[0, n]` (at the break points). -/
def minU (n : ℕ) (b : ℚ) : ℚ :=
  (((breaks n b).filter (fun C => C ≤ (n : ℚ))).map (Un n b)).foldl min (Un n b 0)

-- Theorem 5, first part: brute force over all pure strategies.
#eval bets.all fun b => (List.range 8).all fun i => let n := i + 2
  bruteV2 n b == minUnat n b

-- Theorem 8: the closed form.
#eval bets.all fun b => (List.range 59).all fun i => let n := i + 2
  minUnat n b == min (baseTerm n b + mu2 n b) (b * ((C0 n b ^ 2 / 4 : ℕ) : ℚ))

def worth (n : ℕ) (b : ℚ) : ℚ := minUnat n b - minU n b

-- Theorem 5, second part: monotone for every n ≥ 2, equal for (b+2)² ≤ 2n.
#eval (List.range 5).all fun i => let B := i + 1; let L := kappaPeriod B
  (List.range 40).all fun j => let n := j + 2
    decide (worth n B ≤ worth (n + L) B) &&
      (!decide ((B + 2) ^ 2 ≤ 2 * n) || worth n B == worth (n + L) B)

-- Symmetry r ↔ 1 - r for large n.
#eval (List.range 4).all fun i => let B := i + 1; let L := kappaPeriod B
  let n0 := (B + 2) ^ 2
  (List.range L).all fun r => let n := n0 * L + r; let n' := (n0 + 2) * L + 1 - n
    worth n B == worth n' B

-- Values of the worth for b = 3 (compare `vn_solve.py 3 40`).
#eval (List.range 30).map fun i => worth (i + 2) 3

end VonNeumann.CheckSecondPure
