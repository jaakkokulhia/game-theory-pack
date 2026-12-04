import KuhnLean.VNGeneral.BetsDeck

/-!
# Several bet sizes: the numbers of Table `tab:bets`, by kernel computation

`Kq`, `wholeAtQ` and `leastN` compute, in exact rational arithmetic, the sum `K`, the integrality
condition of Theorem `thm:bets` (c) and the least `N`; the rows of Table `tab:bets` are checked
with `decide +kernel`.  For the bets `1, 2` the real-number statement is derived as well:
`K = 5/36`, `V = 5/41`, the condition holds at `N = 41` and at no smaller positive `N`, and the
decks of `41m` and `41m + 1` cards have equilibria in pure strategies with total
`(5/41) n(n-1)`.
-/

namespace VNGeneral.BetsDeckExamples

open Finset VNGeneral.BetsCommon VNGeneral.BetsDeck

/-- `K` for the bets `l` following `p`, in rational arithmetic. -/
def KqAux : ℚ → List ℚ → ℚ
  | _, [] => 0
  | p, x :: xs => 4 * (x - p) / ((x + 2) ^ 2 * (p + 2) ^ 2) + KqAux x xs

/-- `K` for the bets `l = [b_1, …, b_k]`. -/
def Kq (l : List ℚ) : ℚ := KqAux 0 l

/-- A non-negative integer. -/
def isWholeQ (q : ℚ) : Bool := q.den == 1 && decide (0 ≤ q)

/-- The bet `b_i` (`b_0 = 0`), and `c_i` with `c_{k+1} = 0`. -/
def bq (l : List ℚ) (i : ℕ) : ℚ := if i = 0 then 0 else l.getD (i - 1) 0
def cq (l : List ℚ) (i : ℕ) : ℚ := if i ≤ l.length then 1 / (bq l i + 2) else 0

/-- The integrality condition of Theorem `thm:bets` (c) at `N`. -/
def wholeAtQ (l : List ℚ) (N : ℕ) : Bool :=
  let u := 1 / (1 + Kq l)
  let lam := 2 * N * u
  let V := fun i => lam * cq l i * cq l (i - 1)
  isWholeQ (N * u) &&
    (List.range l.length).all fun i0 =>
      let i := i0 + 1
      isWholeQ (lam * cq l i) && isWholeQ (V i) && isWholeQ (bq l i * cq l i * (V i - V (i + 1)))

/-- The least `N ≥ 1` below `bound` with the condition. -/
def leastN (l : List ℚ) (bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun N => decide (1 ≤ N) && wholeAtQ l N

/-- The rows of Table `tab:bets`: bets, `K`, `V = K/(1+K)` and `N`. -/
def rows : List (List ℚ × ℚ × ℚ × ℕ) :=
  [([1, 2], 5/36, 5/41, 41), ([1, 3], 11/75, 11/86, 86), ([2, 4], 5/36, 5/41, 41),
   ([1/2, 2], 7/50, 7/57, 57), ([1, 2, 3], 67/450, 67/517, 517), ([2, 6], 9/64, 9/73, 73),
   ([1, 2, 4], 11/72, 11/83, 83), ([1/2, 1, 2], 43/300, 43/343, 343)]

/-- All rows of Table `tab:bets` are correct (exact arithmetic, kernel computation). -/
theorem table_rows :
    rows.all (fun r => Kq r.1 == r.2.1 && Kq r.1 / (1 + Kq r.1) == r.2.2.1 &&
      leastN r.1 600 == some r.2.2.2) = true := by
  decide +kernel

/-! ### The bets `1, 2` in the real-number statement -/

/-- The bets `b_1 = 1`, `b_2 = 2` (with `b_0 = 0`). -/
noncomputable def b12 (i : ℕ) : ℝ := if i = 1 then 1 else if i = 2 then 2 else 0

lemma isBets_b12 : IsBets 2 b12 := by
  refine ⟨by simp [b12], fun i hi => ?_⟩
  interval_cases i <;> norm_num [b12]

lemma Ksum_b12 : Ksum 2 b12 = 5 / 36 := by
  rw [Ksum, sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton]
  norm_num [b12]

lemma uu_b12 : uu 2 b12 = 36 / 41 := by rw [uu, Ksum_b12]; norm_num

/-- For the bets `1, 2`: `K = 5/36` and `V = K/(1+K) = 5/41`. -/
theorem value_b12 : Ksum 2 b12 = 5 / 36 ∧ Ksum 2 b12 / (1 + Ksum 2 b12) = 5 / 41 := by
  rw [Ksum_b12]; norm_num

lemma cc_b12 : cc 2 b12 0 = 1 / 2 ∧ cc 2 b12 1 = 1 / 3 ∧ cc 2 b12 2 = 1 / 4 ∧ cc 2 b12 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [cc, b12]

/-- For the bets `1, 2` the condition holds at `N = 41`. -/
theorem wholeAt_b12 : WholeAt 2 b12 41 := by
  obtain ⟨h0, h1, h2, h3⟩ := cc_b12
  refine ⟨⟨36, by rw [uu_b12]; norm_num⟩, fun i hi => ?_⟩
  rw [mem_Icc] at hi
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl
  · refine ⟨⟨24, ?_⟩, ⟨12, ?_⟩, ⟨2, ?_⟩⟩ <;>
      norm_num [Cv, Vv, Tv, lamOf, uu_b12, h0, h1, h2, h3, b12]
  · refine ⟨⟨18, ?_⟩, ⟨6, ?_⟩, ⟨3, ?_⟩⟩ <;>
      norm_num [Cv, Vv, Tv, lamOf, uu_b12, h0, h1, h2, h3, b12]

/-- ... and at no smaller positive `N`, so `N = 41`. -/
theorem not_wholeAt_b12 {N : ℕ} (h1 : 1 ≤ N) (h2 : N < 41) : ¬ WholeAt 2 b12 N := by
  rintro ⟨⟨m, hm⟩, -⟩
  rw [uu_b12] at hm
  have : (41 * m : ℝ) = 36 * N := by rw [hm]; ring
  have h : 41 * m = 36 * N := by exact_mod_cast this
  omega

/-- For the bets `1, 2` and every `m`, the decks of `n = 41m` and `n = 41m + 1` cards have
equilibria in pure strategies with total `(5/41) n(n-1)`, for every arrangement of the bluffs. -/
theorem deck_b12 (m n : ℕ) (hn : n = 41 * m ∨ n = 41 * m + 1) (σ : ℕ → ℕ)
    (hσ : ∀ j : ℕ, j ∈ range n → (n : ℝ) - (41 * m : ℕ) * (1 - uu 2 b12) ≤ (j : ℝ) → σ j ∈ Icc 1 2)
    (hcount : ∀ i ∈ Icc 1 2,
      ((((range n).filter (fun j : ℕ => (n : ℝ) - (41 * m : ℕ) * (1 - uu 2 b12) ≤ (j : ℝ) ∧
        σ j = i)).card : ℕ) : ℝ) = Tv 2 b12 (41 * m) i) :
    IsEquilibrium n 2 b12 (betEq n 2 b12 (41 * m) σ) (callEq 2 b12 (41 * m)) ∧
      IsPure n 2 (betEq n 2 b12 (41 * m) σ) ∧ IsPure n 2 (callEq 2 b12 (41 * m)) ∧
      payoff n 2 b12 (betEq n 2 b12 (41 * m) σ) (callEq 2 b12 (41 * m)) = 5 / 41 * (n * ((n : ℝ) - 1)) := by
  have h := deck_pure_multiple isBets_b12 (by norm_num) wholeAt_b12 (dvd_mul_right 41 m) hn σ hσ hcount
  rw [(value_b12).2] at h
  exact h

end VNGeneral.BetsDeckExamples
