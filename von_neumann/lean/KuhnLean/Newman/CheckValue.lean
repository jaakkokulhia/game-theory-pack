import KuhnLean.Newman.Limits
open Newman

-- `BR` against `gamM n m` equals `W_{n,b}(m)` (Theorem 1), for a grid of `m`.
#eval (([1, 2, 3, 4] : List ℕ).map fun b => ((List.range 7).map (· + 2)).all fun n =>
  ((List.range (6 * n + 1)).map (fun i => (i : ℚ) / 2)).all fun m =>
    BR n b (gamM n m) == Wn n b m)

-- `W_{n,b}` minimised over its breaks, against `newman_check.py`: b = 2, n = 2..8.
def breaks (n b : ℕ) : List ℚ :=
  [0, 3 * (n : ℚ)] ++ (List.range n).flatMap fun k =>
    [2 * (k : ℚ), 6 * k + 3] ++ (List.range b).map fun s => (2 * k + 1) * (s + 2) * (s + 3) / 2
def minW (n b : ℕ) : ℚ :=
  ((breaks n b).filter (fun m : ℚ => 0 ≤ m ∧ m ≤ 3 * (n : ℚ))).foldl (fun a m => min a (Wn n b m)) (Wn n b 0)
#eval ((List.range 7).map (· + 2)).map fun n => minW n 2
-- the upper bound `V_b (2n-1)²/4` of `Wn_opt_le`
#eval ((List.range 7).map (· + 2)).all fun n =>
  ([1, 2, 3, 4, 5] : List ℕ).all fun b => decide (minW n b ≤ aC b * (2 * n - 1) ^ 2 / 4)
