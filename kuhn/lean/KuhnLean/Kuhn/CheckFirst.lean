import KuhnLean.Kuhn.Periodic
open Kuhn

/-! Checks, outside the build: `D₂`, `L` and `n₂` against Table 1 of the paper, and the condition of
Theorem 3(a) (a Boolean copy of `Good`) evaluated for `n` from `n₂` to `n₂ + 2L - 1`, giving the
remainders mod `L` of the table. -/

def bets : List ℚ := [1/2, 1, 2, 3, 4]

#eval bets.map fun b => (D2 b, Lper b, (n2 b).ceil)
-- expected: (15, 75, 48), (6, 18, 27), (6, 12, 25), (20, 100, 39), (15, 45, 55)

def critB (β φ ψ : ℚ) (fM kM kH : ℕ) (a1 a2 : Act) : Bool :=
  let i : ℕ → ℚ := fun k => ipos k
  let w1 : ℚ := β * (kM + (a2.ind .K : ℚ) + kH) - 2 * (fM + (a2.ind .F : ℚ))
  let w2 : ℚ := β * (kH - kM - (a1.ind .K : ℚ))
  decide (w1 - 2 * (a1.ind .F : ℚ) + β * (a1.ind .K : ℚ) ≤ 0) &&
  decide (w2 - β * ((a2.ind .K : ℚ) + i kH) ≤ 0) &&
  decide (0 ≤ w1 + 2 * i fM - β * ((a1.ind .K : ℚ) + (1 - i fM))) &&
  decide (0 ≤ w2 - 2 * (a2.ind .F : ℚ) + β * (i kM + (a2.ind .K : ℚ))) &&
  (decide (0 < φ) → decide (w1 = 0)) && (decide (φ = 0) → decide (0 ≤ w1)) &&
  (decide (0 < ψ) → decide (w2 = 0)) && (decide (ψ = 0) → decide (0 ≤ w2))

def acts : List Act := [.B, .K, .F]

def pureB (n : ℕ) (β : ℚ) : Bool :=
  let X := ⌊mu n β⌋₊; let Y := ⌊nu n β⌋₊
  let φ := mu n β - X; let ψ := nu n β - Y
  let M := n - Y - X - 2
  (List.range (X + 2)).any fun bL =>
    let q : ℚ := (2 + β) * bL / β
    let bH := q.floor.toNat
    decide (q = bH) && (List.range (M + 1)).any fun kM => acts.any fun a1 => acts.any fun a2 =>
      decide (1 ≤ X ∧ 1 ≤ Y ∧ X + Y + 3 ≤ n ∧ bL ≤ X + a1.ind .B ∧ a1.ind .B ≤ bL ∧
        kM + X + Y + 2 ≤ n ∧ bH ≤ Y ∧ a2 ≠ .B) &&
      (decide (a1 = .K) → decide (φ = 0)) && (decide (a2 = .F) → decide (ψ = 0)) &&
      decide (β * bH = (2 + β) * bL) && critB β φ ψ (n - Y - X - 2 - kM) kM (Y - bH) a1 a2

def residues (β : ℚ) : List ℕ :=
  let L := Lper β; let lo := (n2 β).ceil.toNat
  (((List.range (2 * L)).map (· + lo)).filter (pureB · β)).map (· % L) |>.dedup |>.mergeSort

def periodicB (β : ℚ) : Bool :=
  let L := Lper β; let lo := (n2 β).ceil.toNat
  (List.range L).all fun i => pureB (lo + i) β == pureB (lo + i + L) β

#eval bets.map fun b => (residues b, periodicB b)
-- expected residues: [1, 31, 58], [1, 11, 13], [1, 3, 7, 10], [1, 53], [1, 4, 11, 42]
