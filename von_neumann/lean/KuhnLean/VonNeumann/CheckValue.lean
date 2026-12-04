import KuhnLean.VonNeumann.Value

/-!
# Brute-force checks of the statements of Theorem 2 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckValue.lean`.  Every `#eval` below prints `true`
or an empty list of failures; the last one prints the least values of `U_n`, which
`check_value.py` compares with the certified values in `poker_notes/data/`.
-/

namespace VonNeumann.CheckValue

open VonNeumann

/-- The pure strategy encoded by the bit mask `m`. -/
def ofMask (m : ℕ) (c : ℕ) : ℚ := if m.testBit (c - 1) then 1 else 0

/-- Some mixed strategies of the second player. -/
def mixed (r : ℕ) (d : ℕ) : ℚ := ((d * 7 + r) % 5 : ℕ) / 4

/-- Test strategies of the second player: all pure ones and five mixed ones. -/
def gammas (n : ℕ) : List (ℕ → ℚ) :=
  (List.range (2 ^ n)).map ofMask ++ (List.range 5).map mixed

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

/-- The total `∑_d γ(d)`. -/
def total (n : ℕ) (γ : ℕ → ℚ) : ℚ := (List.range n).foldl (fun s d => s + γ (d + 1)) 0

/-- `C = k + θ` with `k < n` and `0 ≤ θ ≤ 1`. -/
def split (n : ℕ) (C : ℚ) : ℕ × ℚ :=
  let k := min C.floor.toNat (n - 1)
  (k, C - k)

-- `bestReply` is the most the first player can win (over all pure replies), and `bestBet`
-- attains it.
#eval bets.all fun b => (List.range 5).all fun i => let n := i + 2
  (gammas n).all fun γ =>
    let v := (List.range (2 ^ n)).foldl (fun m mb => max m (payoff n b (ofMask mb) γ))
      (payoff n b (ofMask 0) γ)
    v == bestReply n b γ && payoff n b (bestBet n b γ) γ == v

-- Lemma 5: `Δ` against `γ_C` is at most `Δ` against `γ`, card by card.
#eval bets.all fun b => (List.range 6).all fun i => let n := i + 2
  (gammas n).all fun γ =>
    let (k, θ) := split n (total n γ)
    (List.range n).all fun c => betGain n b (gammaC n k θ) (c + 1) ≤ betGain n b γ (c + 1)

-- Lemma 6: `bestReply(γ_C) = U_n(C)` for `C = k + θ`.
#eval bets.all fun b => (List.range 8).all fun i => let n := i + 2
  (List.range n).all fun k => ([0, 1/3, 1/2, 4/5, 1] : List ℚ).all fun θ =>
    bestReply n b (gammaC n k θ) == Un n b (k + θ)

/-- The break points of `U_n` in `[0, n]`, with `0` and `n`. -/
def breaks (n : ℕ) (b : ℚ) : List ℚ :=
  [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    ((List.range n).filter (fun j => 2 * j + 1 < n)).map (fun j => (2 * j + 1 : ℚ))

def minU (n : ℕ) (b : ℚ) : ℚ := ((breaks n b).map (Un n b)).foldl min (Un n b 0)

-- The least value of `U_n` over a fine grid of `[0, n]` is not below the least value at the
-- break points.
#eval bets.all fun b => (List.range 10).all fun i => let n := i + 2
  (List.range (60 * n + 1)).all fun m => minU n b ≤ Un n b (m / 60)

/-- `g = gcd(b,2)`, `δ_p = b/g`, `δ_t = (b+2)/g`, `L = (b+1)(b+4)/g` for a whole bet. -/
def dp (b : ℕ) : ℕ := b / Nat.gcd b 2
def dt (b : ℕ) : ℕ := (b + 2) / Nat.gcd b 2
def per (b : ℕ) : ℕ := (b + 1) * (b + 4) / Nat.gcd b 2

-- The shift identity: `U_{n+L}(C + 2δ_t) = U_n(C) + δ_p(2n + δ_p - 1) + bδ_t²` for
-- `0 ≤ C ≤ 2n/(b+2)`.
#eval (List.range 4).all fun i => let b := i + 1
  (List.range 12).all fun j => let n := j + 1
    (List.range 41).all fun m =>
      let C : ℚ := (2 * n / (b + 2)) * m / 40
      Un (n + per b) (b : ℚ) (C + 2 * dt b) ==
        Un n (b : ℚ) C + dp b * (2 * n + dp b - 1) + b * (dt b) ^ 2

/-- `κ(n) = min U_n - b n(n-1)/((b+1)(b+4))`. -/
def kappa (n b : ℕ) : ℚ := minU n b - b * n * (n - 1) / ((b + 1) * (b + 4))

-- `κ(n + L) = κ(n)` for `n > 2 + b/2`, and `κ(Ls) = κ(Ls + 1) = 0`.
#eval (List.range 4).map fun i => let b := i + 1
  (b, (List.range (2 * per b)).all (fun n =>
      decide ((n : ℚ) ≤ 2 + b / 2) || kappa (n + per b) b == kappa n b),
    [per b, per b + 1, 2 * per b, 2 * per b + 1].all fun n => kappa n b == 0)

-- The least values of `U_n` divided by `n(n-1)`, for comparison with the certified data.
#eval (([1, 2, 3, 4, 1/2, 3/2, 5/2] : List ℚ).map fun b =>
  (b, (List.range 39).map fun i => let n := i + 2; (n, minU n b / (n * (n - 1)))))

end VonNeumann.CheckValue
