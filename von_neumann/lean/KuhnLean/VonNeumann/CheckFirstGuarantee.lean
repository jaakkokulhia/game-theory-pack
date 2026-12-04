import KuhnLean.VonNeumann.FirstGuarantee

/-! Brute-force checks for `FirstGuarantee.lean` (not imported anywhere). -/

namespace VonNeumann

open Finset

def bets : List ℚ := [1, 2, 3, 4, 5, 1/2, 3/2, 2/3, 5/2]

def bestBlock (n : ℕ) (b : ℚ) : ℚ :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun x => x.1 + x.2 ≤ n) |>.sup'
    ⟨(0, 0), by simp⟩ fun x => blockGuarantee n b x.1 x.2

-- Lemma 8 + Lemma 9: V1 (all 2^n pure strategies, mixed-free guarantee) = best block formula
#eval bets.all fun b => (List.range 7).all fun i => V1 (i + 2) b == bestBlock (i + 2) b

-- Lemma 9: guarantee of each block = blockGuarantee
#eval bets.all fun b => (List.range 7).all fun i =>
  let n := i + 2
  (List.range (n + 1)).all fun p => (List.range (n + 1 - p)).all fun t =>
    guarantee n b (block n p t) == blockGuarantee n b p t

-- Theorem 6: lower bound and equality for whole-number bets
def s0 (n b : ℕ) : ℤ := ((2 * n - 1 + kappaPeriod b) / (2 * kappaPeriod b) : ℕ)
def cond (n b : ℕ) : Bool :=
  (b : ℚ) * (kappaPeriod b : ℚ) ^ 2 / 2 + ((b : ℚ) + 2) ^ 2 / (2 * b) ≤ ((b : ℚ) + 2) * (2 * n - 1)

#eval (List.range 5).all fun i => let b := i + 1
  (List.range 28).all fun j => let n := j + 2
    lam (K := ℚ) n b (s0 n b) ≤ bestBlock n b &&
      (!cond n b || lam (K := ℚ) n b (s0 n b) == bestBlock n b)

-- the condition holds for b = 1, 2 from n = 10, 12; deck sizes ≤ 29 where V1 ≠ Λ (b = 1, 2)
#eval (List.range 2).map fun i => let b := i + 1
  (((List.range 28).filter (fun j => cond (j + 2) b)).head?.map (· + 2),
   (List.range 28).filter (fun j =>
    lam (K := ℚ) (j + 2) b (s0 (j + 2) b) != bestBlock (j + 2) b) |>.map (· + 2))

end VonNeumann
