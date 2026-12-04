import KuhnLean.VonNeumann.Theorem3
open VonNeumann

/-- Whole minimiser of `U_n` exists, by direct minimisation over the breaks. -/
def wholeMin (n : ℕ) (b : ℚ) : Bool :=
  let br : List ℚ := [0, (n : ℚ)] ++ (List.range n).map (fun i => 2 * (i : ℚ) / (b + 2)) ++
    (List.range n).map (fun j => 2 * (j : ℚ) + 1)
  let br := br.filter (fun c : ℚ => 0 ≤ c ∧ c ≤ (n : ℚ))
  let m := (br.map (Un n b)).foldl min (Un n b 0)
  (List.range (n + 1)).any (fun C => Un n b (C : ℚ) = m)

def crit (n : ℕ) (b : ℚ) : Bool :=
  !((List.range (n + 2)).any fun k => 1 ≤ k &&
    decide (((⌊(b + 2) * k / 2⌋₊ : ℚ) + 1 + b * ⌈(k : ℚ) / 2⌉₊ / (b + 2) < n) ∧
      ((n : ℚ) < ⌈(b + 2) * ((k : ℚ) + 1) / 2⌉₊ + b * ⌈(k : ℚ) / 2⌉₊ / (b + 2))))

#eval ([1, 2, 3, 4, 5, 6, 1/2, 3/2, 2/3, 5/2, 7/3] : List ℚ).map fun b =>
  ((List.range 60).filter (fun n => 2 ≤ n && wholeMin n b != crit n b)).length
#eval (List.range 40).filter (fun n => 2 ≤ n && crit n 1)
