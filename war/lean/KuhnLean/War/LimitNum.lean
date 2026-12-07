import KuhnLean.War.Limit

/-!
# The numbers after Proposition `prop:limit`

*Equilibria of the Finite War of Attrition*, the paragraph after Proposition `prop:limit`. For
`α = 1/2` it quotes the stationary hazard `h` and the stationary payoff `αVh`, rounded to four
decimals (`nums.tex`: `\HazardHalfOne`, `\PayoffHalfOne`, `\HazardHalfTen`, `\PayoffHalfTen`,
written by `make_nums.py` from the output of `woa_complete.py`): `h = 0.5858` and `αVh = 0.2929` for
`V = 1`, and `h = 0.0950` and `αVh = 0.4751` for `V = 10`. Each is proved here with an error below
`0.00005`, from the closed forms `h(1, 1/2) = 2 − √2` and `h(10, 1/2) = 2/(11 + √101)`.

The paragraph adds that the continuous war of attrition, with hazard `1/V` and payoff zero, is the
limit of a fine grid (Proposition `prop:limit`, `War.Limit.tendsto_hazard_fine` and
`War.Limit.tendsto_payoff_fine`) and not of a long horizon: the stationary hazard `h` is below
`1/V` (`h_lt_inv`), and for `α > 0` the stationary payoff `αVh` is positive (`payoff_pos`).
-/

namespace War.LimitNum

open War.Limit

/-- `h(1, 1/2) = 2 − √2`. -/
theorem h_one_half : h 1 (1 / 2) = 2 - √2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 + √2 := by positivity
  unfold h
  norm_num
  rw [div_eq_iff hpos.ne']
  linear_combination hs

/-- `h(10, 1/2) = 2/(11 + √101)`. -/
theorem h_ten_half : h 10 (1 / 2) = 2 / (11 + √101) := by
  unfold h
  norm_num

/-- For `α = 1/2` and `V = 1` the stationary hazard is `h = 0.5858` to four decimals. -/
theorem hazard_one : |h 1 (1 / 2) - 0.5858| < 0.00005 := by
  rw [h_one_half]
  have s1 : (1.41415 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s2 : √2 < (1.41425 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For `α = 1/2` and `V = 1` the stationary payoff is `αVh = 0.2929` to four decimals. -/
theorem payoff_one : |1 / 2 * 1 * h 1 (1 / 2) - 0.2929| < 0.00005 := by
  rw [h_one_half]
  have s1 : (1.4141 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s2 : √2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `0.095012 < h(10, 1/2) < 0.095017`. -/
theorem h_ten_bounds : 0.095012 < h 10 (1 / 2) ∧ h 10 (1 / 2) < 0.095017 := by
  rw [h_ten_half]
  have s1 : (10.049 : ℝ) < √101 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s2 : √101 < (10.0499 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpos : (0 : ℝ) < 11 + √101 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    norm_num
    linarith
  · rw [div_lt_iff₀ hpos]
    norm_num
    linarith

/-- For `α = 1/2` and `V = 10` the stationary hazard is `h = 0.0950` to four decimals. -/
theorem hazard_ten : |h 10 (1 / 2) - 0.0950| < 0.00005 := by
  obtain ⟨h1, h2⟩ := h_ten_bounds
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- For `α = 1/2` and `V = 10` the stationary payoff is `αVh = 0.4751` to four decimals. -/
theorem payoff_ten : |1 / 2 * 10 * h 10 (1 / 2) - 0.4751| < 0.00005 := by
  obtain ⟨h1, h2⟩ := h_ten_bounds
  rw [abs_sub_lt_iff]
  constructor <;> linarith

variable {V α : ℝ}

/-- The stationary hazard `h` is below the hazard `1/V` of the continuous war of attrition, for
every `V > 0` and `0 ≤ α ≤ 1/2`: a long horizon does not give the continuous limit. -/
theorem h_lt_inv (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) : h V α < 1 / V := by
  have h2 := (h_bounds hV hα0 hα1).2
  have : 2 / (2 * V + 1) < 1 / V := by
    rw [div_lt_div_iff₀ (by linarith) hV]
    linarith
  linarith

/-- For `α > 0` the stationary payoff `αVh` is positive, unlike the payoff zero of the continuous
war of attrition. -/
theorem payoff_pos (hV : 0 < V) (hα : 0 < α) : 0 < α * V * h V α :=
  mul_pos (mul_pos hα hV) (h_pos hV)

end War.LimitNum
