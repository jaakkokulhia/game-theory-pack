import KuhnLean.VonNeumann.Closed

/-!
# Checks of Proposition 1, Theorem 7 and Corollary 2 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckClosed.lean`; every `#eval` prints `true`.
-/

namespace VonNeumann.CheckClosed

open VonNeumann VonNeumann.Closed

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

/-- The least value of `U_n` on `[0, n]`, over the break points (Theorem 2). -/
def minU (n : ℕ) (b : ℚ) : ℚ :=
  let pts : List ℚ := [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    (List.range n).map (fun j => 2 * (j : ℚ) + 1)
  let pts := pts.filter (fun C => 0 ≤ C ∧ C ≤ (n : ℚ))
  pts.foldl (fun m C => min m (Un n b C)) (Un n b 0)

/-- `M_n` over `|t|, |p| ≤ R`. -/
def Mn (n : ℕ) (b : ℚ) (R : ℕ) : ℚ :=
  let ks : List ℤ := (List.range (2 * R + 1)).map (fun k => (k : ℤ) - R)
  ks.foldl (fun m k => min m (min (hT n b k) (vP n b k))) (hT n b 0)

-- `U_n = halfSum (n-1) x + b halfSum n y`
#eval bets.all fun b => (List.range 8).all fun n => (List.range 30).all fun i =>
  let C : ℚ := i / 5
  Un n b C == halfSum (n - 1) ((n : ℚ) - 1/2 - (b + 2) * C / 2) + b * halfSum n (C / 2)

-- Proposition 1
#eval bets.all fun b => (List.range 30).all fun i => let n := i + 2
  minU n b ≤ b * (2 * n - 1) ^ 2 / (4 * ((b + 1) * (b + 4)))

-- Theorem 7, both parts (the four candidates only for `b ≥ 1`)
#eval bets.all fun b => (List.range 40).all fun i => let n := i + 1
  let c : ℚ := n - 1/2
  let D := (b + 1) * (b + 4)
  let M := Mn n b 200
  let t₁ := ⌊(b + 2) * c / D⌋
  let p₁ := ⌊b * c / D⌋
  let M4 := min (min (hT n b t₁) (hT n b (t₁ + 1))) (min (vP n b p₁) (vP n b (p₁ + 1)))
  (decide ((n : ℚ) ≤ 2 + b / 2) || minU n b == (b * c ^ 2 - M) / D) &&
    (decide (b < 1) || M4 == M)

-- Corollary 2: `κ_b(r) = (b/4 - M_n)/D` for every `n ≡ r`, the bounds, and the equality cases
#eval (List.range 5).all fun i => let b := i + 1
  let L := kappaPeriod b
  let D : ℚ := (b + 1) * (b + 4)
  (List.range L).all fun r =>
    let N := r + 3 * L
    let κ := minU N b - b * N * (N - 1) / D
    (List.range 3).all (fun s => κ == ((b : ℚ) / 4 - Mn (r + s * L) b 200) / D) &&
    (r == 0 || r == 1 ||
      (κ ≤ -((b : ℚ) + 1) / D && (b % 2 == 1 || κ ≤ -(2 * (b : ℚ)) / D))) &&
    (!(b % 2 == 0 && r == 2) || κ == -(2 * (b : ℚ)) / D) &&
    (!(b % 2 == 1 && r == (b + 1) * (b + 3) / 2) || κ == -((b : ℚ) + 1) / D)

end VonNeumann.CheckClosed
