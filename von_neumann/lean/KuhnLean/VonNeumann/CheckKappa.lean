import KuhnLean.VonNeumann.Value

/-!
# Brute-force checks of Theorem 4 and Proposition 2 (not part of the build)

Run with `lake env lean KuhnLean/VonNeumann/CheckKappa.lean`; every `#eval` prints `true`.
`Kappa.lean` has no compiled object file outside a build, so its computable definitions are
repeated here verbatim (over `ℚ`).
-/

namespace VonNeumann.CheckKappa

open VonNeumann

def qf (b x y : ℚ) : ℚ := x ^ 2 + b * y ^ 2
def dsq (b x y : ℚ) : ℚ := (x - round x) ^ 2 + b * (y - round y) ^ 2
def Dq (b : ℚ) : ℚ := (b + 1) * (b + 4)
def Pn (n : ℕ) (b : ℚ) : ℚ × ℚ := ((n - 1 / 2) * b / Dq b, (n - 1 / 2) * (b + 2) / Dq b)
def Fpt (n : ℕ) (b : ℚ) (P : ℚ × ℚ) : ℚ :=
  qf b (P.1 - (Pn n b).1) (P.2 - (Pn n b).2) - dsq b P.1 P.2
def lineX (n : ℕ) (b C : ℚ) : ℚ := n - 1 / 2 - (b + 2) / 2 * C
def hT (b : ℚ) (n : ℕ) (t : ℤ) : ℚ :=
  b * ((n : ℚ) - 1 / 2 - t * Dq b / (b + 2)) ^ 2 +
    Dq b * Int.fract (b * t / (b + 2)) * (1 - Int.fract (b * t / (b + 2)))
def vP (b : ℚ) (n : ℕ) (p : ℤ) : ℚ :=
  b * ((n : ℚ) - 1 / 2 - p * Dq b / b) ^ 2 +
    b * Dq b * Int.fract (2 * p / b) * (1 - Int.fract (2 * p / b))

/-- `F_n` at `P(C)`. -/
def FC (n : ℕ) (b C : ℚ) : ℚ := Fpt n b (lineX n b C, C / 2)

/-- Least value of `U_n` on `[0, n]` from the break points (Theorem 2). -/
def minU (n : ℕ) (b : ℚ) : ℚ :=
  let pts : List ℚ := [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    (List.range n).map (fun j => (2 * j + 1 : ℚ))
  ((pts.filter (fun C => C ≤ (n : ℚ))).map (Un n b)).foldl min (Un n b 0)

/-- Break points of `C ↦ F_n(P(C))` near `C_n` (where `x` or `y` is a half-integer). -/
def brk (n : ℕ) (b : ℚ) : List ℚ :=
  let Cn := (b + 2) * (2 * n - 1) / Dq b
  let m := (Cn.floor : ℤ)
  ((List.range 9).map fun i => ((m + i - 4 : ℤ) : ℚ)) ++
    ((List.range (4 * (n + 4))).map fun j => 2 * ((n : ℚ) - 1 - ((j : ℤ) - 2 * (n + 4) : ℤ)) / (b + 2))
      |>.filter fun C => Cn - 3 ≤ C ∧ C ≤ Cn + 3

def minF (n : ℕ) (b : ℚ) : ℚ := ((brk n b).map (FC n b)).foldl min (FC n b ((brk n b).head!))

def bets : List ℚ := [1, 2, 3, 4, 5, 6, 1/2, 3/2, 2/3, 5/2]

-- `isLeast_Un_iff_line`: `min U_n = b(n-1/2)²/D + min_{ℓ_n} F_n` for every `n ≥ 1`, and `F_n` on a
-- grid is never below that minimum.
#eval bets.all fun b => (List.range 40).all fun i => let n := i + 1
  minU n b == b * (n - 1 / 2) ^ 2 / Dq b + minF n b &&
    (List.range 200).all fun m => minF n b ≤ FC n b ((m : ℚ) / 20 - 2)

def per (b : ℕ) : ℕ := (b + 1) * (b + 4) / Nat.gcd b 2
def kap (n b : ℕ) : ℚ := minU n b - b * n * (n - 1) / ((b + 1) * (b + 4))

-- `minU_eq_kappa`: `κ(n + L) = κ(n)` for every `n ≥ 1` (not only `n > 2 + b/2`).
#eval (List.range 6).all fun i => let b := i + 1
  (List.range (per b + 2)).all fun j => let n := j + 1; kap (n + per b) b == kap n b

-- Theorem 4(b): `κ ≤ b/(4D) - d(P_n)² ≤ -1/D` for `n ≢ 0, 1`; Theorem 4(c): `κ(n) = κ(1-n)`.
#eval (List.range 6).all fun i => let b := i + 1
  (List.range (per b)).all fun j => let n := j + 1; let D := Dq b
    (n % per b == 0 || n % per b == 1 ||
      (kap n b ≤ b / (4 * D) - dsq b (Pn n b).1 (Pn n b).2 &&
        b / (4 * D) - dsq b (Pn n b).1 (Pn n b).2 ≤ -1 / D)) &&
    kap n b == kap (per b + 1 - n % per b + per b) b

/-- `M_n` over a window of `t` and `p`. -/
def Mn (n : ℕ) (b : ℚ) : ℚ :=
  let ts := (List.range (2 * n + 20)).map fun i => (i : ℤ) - 10
  min ((ts.map (hT b n)).foldl min (hT b n 0)) ((ts.map (vP b n)).foldl min (vP b n 0))
def minH (n : ℕ) (b : ℚ) : ℚ :=
  ((((List.range (2 * n + 20)).map fun i => (i : ℤ) - 10)).map (hT b n)).foldl min (hT b n 0)

-- `isLeast_Mn`: `M_n = -D min F_n` for every `n ≥ 1` and every bet (also non-integral).
#eval bets.all fun b => (List.range 40).all fun i => let n := i + 1
  Mn n b == -Dq b * minF n b

-- Proposition 2: even `b`, `M_n = min h_t`; odd `b`, all `h_t > M_n` exactly on the family.
#eval (List.range 7).all fun i => let b := i + 1
  (List.range (per b)).all fun j => let n := j + 1
    if b % 2 == 0 then minH n b == Mn n b
    else decide (Mn n b < minH n b) == (List.range (b - 1)).any fun k =>
      n % per b == ((k + 2) * ((b + 3) / 2) + (k + 1) * (per b / 2)) % per b

end VonNeumann.CheckKappa
