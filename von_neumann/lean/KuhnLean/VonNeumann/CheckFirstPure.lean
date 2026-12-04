import KuhnLean.VonNeumann.FirstPure
import KuhnLean.VonNeumann.Shape

/-!
# Brute-force checks of the statements of Theorem 9 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckFirstPure.lean`.  Every `#eval` below prints
`true` or an empty list of failures.
-/

namespace VonNeumann.CheckFirstPure

open VonNeumann VonNeumann.FirstPure

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

/-- The pure strategy encoded by the bit mask `m`. -/
def ofMask (m : ℕ) (c : ℕ) : ℚ := if m.testBit (c - 1) then 1 else 0

/-- The guarantee of the two-block strategy `(p, t)`, by brute force over all pure replies. -/
def bruteGuarantee (n : ℕ) (b : ℚ) (p t : ℕ) : ℚ :=
  ((List.range (2 ^ n)).map fun m => payoff n b (block n p t) (ofMask m)).foldl min 1000000

/- Lemma 9: the formula `twoBlockGuarantee` is the guarantee against all pure replies. -/
#eval (bets.flatMap fun b => (List.range 6).flatMap fun n => (List.range (n + 3)).flatMap
  fun p => (List.range (n + 3)).filterMap fun t =>
    if p + t ≤ n + 2 ∧ twoBlockGuarantee (n + 2) b p t ≠ bruteGuarantee (n + 2) b p t then
      some (b, n + 2, p, t) else none)

/- `n*(b)` for `b = 1, …, 12` (the note: 2, 2, 99, 14, 461, 89, 1366, 191, 3317, 349, 6572, 575). -/
#eval (List.range 12).map fun b => nStar (b + 1)

/- Theorem 9(a) for `b = 1, 2, 3, 4, 6`: equality from `n*(b)` on (checked up to `n*(b) + 12`
for `b = 3, 6` and to 60 otherwise), and failure at `n*(b) - 1`. -/
#eval ([1, 2, 4].flatMap fun b => (List.range 59).filterMap fun k =>
  if bestTwoBlock (k + 2) ((b : ℕ) : ℚ) ≠ lambdaN (k + 2) b ∧ nStar b ≤ k + 2 then some (b, k + 2)
  else none)

#eval ([3, 6].flatMap fun b => (List.range 13).filterMap fun k =>
  if bestTwoBlock (nStar b + k) ((b : ℕ) : ℚ) ≠ lambdaN (nStar b + k) b then some (b, k) else none)

#eval [3, 4, 6].map fun b => decide (lambdaN (nStar b - 1) b < bestTwoBlock (nStar b - 1) (b : ℚ))

/- `lambdaRat` agrees with `lambdaN` for whole-number bets. -/
#eval ((List.range 6).flatMap fun b => (List.range 40).filterMap fun n =>
  if lambdaRat (n + 1) ((b + 1 : ℕ) : ℚ) ≠ lambdaN (n + 1) (b + 1) then some (b + 1, n + 1)
  else none)

/- Theorem 9(b) for `b = 1/2, 3/2, 2/3, 5/2`: the lower bound for `n ≤ 40`, and equality at the
bound and a few deck sizes above it. -/
#eval ([1/2, 3/2, 2/3, 5/2] : List ℚ).flatMap fun b => (List.range 40).filterMap fun n =>
  if lambdaRat (n + 1) b ≤ bestTwoBlock (n + 1) b then none else some (b, n + 1)

def ratBound (b : ℚ) : ℕ :=
  let L := ratPeriod b; let v : ℚ := b.den
  max ⌈v * (L ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2))⌉₊
    ⌈b * v * L ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * v) + 1 / 2⌉₊

#eval ([1/2, 2/3] : List ℚ).map fun b => (b, ratBound b)

#eval ([1/2, 2/3] : List ℚ).flatMap fun b => (List.range 4).filterMap fun k =>
  if bestTwoBlock (ratBound b + k) b = lambdaRat (ratBound b + k) b then none
  else some (b, ratBound b + k)

end VonNeumann.CheckFirstPure
