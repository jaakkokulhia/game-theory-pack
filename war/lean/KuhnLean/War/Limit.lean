import Mathlib

/-!
# The limits of the symmetric equilibrium: Proposition `prop:limit`

*Equilibria of the Finite War of Attrition*, Section `sec:sym`,
Proposition `prop:limit`.

## The model and the recursion

The game `Γ(V, x, α)` of Section `sec:model` has a prize `V > 0`, the times `X = {0, …, x}` with an
integer `x ≥ 1`, and the tie share `α` with `0 ≤ α ≤ 1/2`; `k = ⌊αV⌋` and `f = αV − k`.  For
`αV < x`, Theorem `thm:sym`(b) describes the symmetric equilibrium `(p, p)` by the numbers
`r_m, r_{m−1}, …, r_0`, where `m = x − 1 − k`, of the recursion `eq:rec`:
`r_m = (1−α)V / ((1−α)V + 1 − f)`, `r_t = φ(r_{t+1})`, `φ(r) = (1−α)V / ((1−2α)V + 1 + αVr)`.
The number `r_t` is the probability that a player who is still in at time `t` stays to `t + 1`, and
the equilibrium payoff is `αV(1 − r_0)`.  Neither `r_m` nor `φ` depends on `x`, so
`r_t = φ^[m − t](r_m)`; this is the definition `r` below, and `r_last`, `r_rec` and `eq_r_of_rec`
show that it is the recursion `eq:rec`.  Theorem `thm:sym` itself (that `p` is the symmetric
equilibrium and that `αV(1 − r_0)` is its payoff) is proved elsewhere and is not used here.

## Results

* `tendsto_one_sub_r`: for fixed `V`, `α` and `t`, `1 − r_t → h` as `x → ∞`, where
  `h = 2 / (V + 1 + √((V + 1)² − 4αV))`;
* `tendsto_payoff`: `αV(1 − r_0) → αVh` as `x → ∞`;
* `tendsto_hazard_fine`, `tendsto_payoff_fine`: with `V = v/δ`, as `δ → 0⁺`, `h/δ → 1/v` and
  `δαVh → 0` (for every real `α`; the paper's range `0 ≤ α ≤ 1/2` is not needed here);
* `prop_limit`: the proposition, all parts together;
* `tendsto_of_rec`: the limits as `x → ∞` for every family of numbers `ρ x t` that satisfies the
  recursion `eq:rec`, written out in full, for every `x > αV`.

The steps of the paper's proof: `φ_mem` (`φ` maps `[r̲, 1]` into `[r̲, 1)`), `φ_sub` and `φ_lip`
(`φ` is a contraction on `[r̲, 1]` with constant `φ(r̲)² < 1`), `hasDerivAt_φ` (the formula for
`φ'`), `φ_fix` and `fixed_point_eq` (`λ = 1 − h` is the fixed point of `φ` in `[r̲, 1]`),
`fix_iff_quad_lam`, `fix_iff_quad`, `h_quad` and `root_eq_h` (`h` is the root in `[0, 1]` of
`αVε² − (V+1)ε + 1 = 0`), `h_bounds` and `h_sub_le` (`h = 1/(V+1) + O(V⁻²)`).  The numbers
quoted after the proposition are in `War.LimitNum`.
-/

namespace War.Limit

open Filter Topology

/-! ### Definitions -/

/-- `k = ⌊αV⌋`, the integer part of `αV` (Section `sec:model`; `αV ≥ 0`). -/
noncomputable def k (V α : ℝ) : ℕ := ⌊α * V⌋₊

/-- `f = αV − k`, the fractional part of `αV` (Section `sec:model`). -/
noncomputable def f (V α : ℝ) : ℝ := α * V - k V α

/-- `m = x − 1 − k` (Theorem `thm:sym`(b)).  For `αV < x` the subtraction in `ℕ` is exact
(`m_add`). -/
noncomputable def m (V α : ℝ) (x : ℕ) : ℕ := x - 1 - k V α

/-- The map `φ(r) = (1−α)V / ((1−2α)V + 1 + αVr)` of the recursion `eq:rec`. -/
noncomputable def φ (V α r : ℝ) : ℝ := (1 - α) * V / ((1 - 2 * α) * V + 1 + α * V * r)

/-- `r_m = (1−α)V / ((1−α)V + 1 − f)`, the start of the recursion `eq:rec`; it does not depend on
`x`. -/
noncomputable def rLast (V α : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V + 1 - f V α)

/-- `r_t = r_t(x)` of the recursion `eq:rec` (Theorem `thm:sym`(b)), for `t ≤ m = x − 1 − k`:
the map `φ` applied `m − t` times to `r_m` (`r_last`, `r_rec`, `eq_r_of_rec`).  Only the values
with `αV < x` and `t ≤ m` are those of the paper. -/
noncomputable def r (V α : ℝ) (x t : ℕ) : ℝ := (φ V α)^[m V α x - t] (rLast V α)

/-- `r̲ = (1−α)V / ((1−α)V + 1)` (Theorem `thm:sym`(b)). -/
noncomputable def rLow (V α : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V + 1)

/-- The stationary hazard `h = 2 / (V + 1 + √((V + 1)² − 4αV))` of Proposition `prop:limit`. -/
noncomputable def h (V α : ℝ) : ℝ := 2 / (V + 1 + √((V + 1) ^ 2 - 4 * α * V))

/-! ### The recursion `eq:rec` -/

/-- `r_m` is the start of the recursion. -/
theorem r_last (V α : ℝ) (x : ℕ) : r V α x (m V α x) = rLast V α := by
  simp [r]

/-- `r_t = φ(r_{t+1})` for `t < m`. -/
theorem r_rec (V α : ℝ) (x : ℕ) {t : ℕ} (ht : t < m V α x) :
    r V α x t = φ V α (r V α x (t + 1)) := by
  unfold r
  rw [show m V α x - t = (m V α x - (t + 1)) + 1 by omega, Function.iterate_succ_apply']

/-- The recursion `eq:rec` determines `r_m, …, r_0`: every sequence that satisfies it agrees with
`r` at the times `t ≤ m`. -/
theorem eq_r_of_rec (V α : ℝ) (x : ℕ) (s : ℕ → ℝ) (hlast : s (m V α x) = rLast V α)
    (hrec : ∀ t < m V α x, s t = φ V α (s (t + 1))) {t : ℕ} (ht : t ≤ m V α x) :
    s t = r V α x t := by
  have key : ∀ n t, t + n = m V α x → s t = r V α x t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [Nat.add_zero] at ht
      subst ht
      rw [hlast, r_last]
    | succ n ih =>
      intro t ht
      rw [hrec t (by omega), r_rec V α x (by omega), ih (t + 1) (by omega)]
  exact key (m V α x - t) t (by omega)

variable {V α : ℝ}

/-! ### Elementary bounds -/

theorem k_le (hV : 0 < V) (hα0 : 0 ≤ α) : (k V α : ℝ) ≤ α * V :=
  Nat.floor_le (mul_nonneg hα0 hV.le)

theorem f_nonneg (hV : 0 < V) (hα0 : 0 ≤ α) : 0 ≤ f V α := by
  unfold f
  linarith [k_le hV hα0]

theorem f_lt_one (V α : ℝ) : f V α < 1 := by
  unfold f k
  linarith [Nat.lt_floor_add_one (α * V)]

/-- For `αV < x`, `m + 1 + k = x`: the subtraction `m = x − 1 − k` is exact. -/
theorem m_add (hV : 0 < V) (hα0 : 0 ≤ α) {x : ℕ} (hx : α * V < x) :
    m V α x + 1 + k V α = x := by
  have h1 : (k V α : ℝ) < x := (k_le hV hα0).trans_lt hx
  have h2 : k V α < x := by exact_mod_cast h1
  unfold m
  omega

/-- The denominator of `φ` is at least one on `[0, ∞)`. -/
theorem one_le_den (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 ≤ (1 - 2 * α) * V + 1 + α * V * ρ := by
  have h1 : 0 ≤ (1 - 2 * α) * V := mul_nonneg (by linarith) hV.le
  have h2 : 0 ≤ α * V * ρ := mul_nonneg (mul_nonneg hα0 hV.le) hρ
  linarith

theorem den_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (1 - 2 * α) * V + 1 + α * V * ρ :=
  lt_of_lt_of_le one_pos (one_le_den hV hα0 hα1 hρ)

theorem num_pos (hV : 0 < V) (hα1 : α ≤ 1 / 2) : 0 < (1 - α) * V :=
  mul_pos (by linarith) hV

theorem φ_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < φ V α ρ :=
  div_pos (num_pos hV hα1) (den_pos hV hα0 hα1 hρ)

/-- `φ` is decreasing on `[0, ∞)`. -/
theorem φ_anti (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hρσ : ρ ≤ σ) : φ V α σ ≤ φ V α ρ := by
  unfold φ
  apply div_le_div_of_nonneg_left (num_pos hV hα1).le (den_pos hV hα0 hα1 hρ)
  have : α * V * ρ ≤ α * V * σ := mul_le_mul_of_nonneg_left hρσ (mul_nonneg hα0 hV.le)
  linarith

theorem rLow_pos (hV : 0 < V) (hα1 : α ≤ 1 / 2) : 0 < rLow V α :=
  div_pos (num_pos hV hα1) (by linarith [num_pos hV hα1])

theorem rLow_lt_one (hV : 0 < V) (hα1 : α ≤ 1 / 2) : rLow V α < 1 := by
  unfold rLow
  rw [div_lt_one (by linarith [num_pos hV hα1])]
  linarith

/-- `φ(1) = r̲`. -/
theorem φ_one (V α : ℝ) : φ V α 1 = rLow V α := by
  unfold φ rLow
  congr 1
  ring

/-- `φ(r̲) < 1`: equivalently `αV(1 − r̲) < 1`, which holds because `α ≤ 1/2`. -/
theorem φ_rLow_lt_one (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    φ V α (rLow V α) < 1 := by
  have ha := num_pos hV hα1
  have hD := den_pos hV hα0 hα1 (rLow_pos hV hα1).le
  unfold φ
  rw [div_lt_one hD]
  have hne : (1 - α) * V + 1 ≠ 0 := by linarith
  have e : α * V * rLow V α = α * V - α * V / ((1 - α) * V + 1) := by
    unfold rLow
    rw [mul_div_assoc', eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
    ring
  have hlt : α * V / ((1 - α) * V + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  rw [e]
  linarith

/-- On `[r̲, 1]` the map `φ` takes values in `[r̲, 1)`. -/
theorem φ_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (h1 : rLow V α ≤ ρ)
    (h2 : ρ ≤ 1) : rLow V α ≤ φ V α ρ ∧ φ V α ρ < 1 := by
  have h0 : 0 ≤ ρ := (rLow_pos hV hα1).le.trans h1
  constructor
  · rw [← φ_one]
    exact φ_anti hV hα0 hα1 h0 h2
  · exact (φ_anti hV hα0 hα1 (rLow_pos hV hα1).le h1).trans_lt (φ_rLow_lt_one hV hα0 hα1)

/-- `r̲ ≤ r_m < 1`. -/
theorem rLast_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    rLow V α ≤ rLast V α ∧ rLast V α < 1 := by
  have ha := num_pos hV hα1
  have hf0 := f_nonneg hV hα0
  have hf1 := f_lt_one V α
  constructor
  · exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
  · unfold rLast
    rw [div_lt_one (by linarith)]
    linarith

/-! ### `φ` is a contraction on `[r̲, 1]` -/

/-- The difference identity `(1 − α)(φ(ρ) − φ(σ)) = α φ(ρ) φ(σ) (σ − ρ)`. -/
theorem φ_sub (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) :
    (1 - α) * (φ V α ρ - φ V α σ) = α * φ V α ρ * φ V α σ * (σ - ρ) := by
  have hDρ := (den_pos hV hα0 hα1 hρ).ne'
  have hDσ := (den_pos hV hα0 hα1 hσ).ne'
  have e : ((1 - 2 * α) * V + 1 + α * V * σ) - ((1 - 2 * α) * V + 1 + α * V * ρ) =
      α * V * (σ - ρ) := by ring
  unfold φ
  generalize (1 - 2 * α) * V + 1 + α * V * ρ = D1 at *
  generalize (1 - 2 * α) * V + 1 + α * V * σ = D2 at *
  field_simp
  linear_combination (1 - α) ^ 2 * e

/-- The derivative of `φ` on `[0, ∞)`: `φ'(ρ) = −α φ(ρ)² / (1 − α)`, so that
`|φ'(ρ)| = α φ(ρ)² / (1 − α)`, as in the proof of Proposition `prop:limit`. -/
theorem hasDerivAt_φ (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasDerivAt (φ V α) (-(α * φ V α ρ ^ 2 / (1 - α))) ρ := by
  have hD := (den_pos hV hα0 hα1 hρ).ne'
  have h1α : (1 - α) ≠ 0 := by linarith
  have hd : HasDerivAt (fun σ : ℝ => (1 - 2 * α) * V + 1 + α * V * σ) (α * V) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul (α * V)).const_add ((1 - 2 * α) * V + 1)
  refine ((hasDerivAt_const ρ ((1 - α) * V)).div hd hD).congr_deriv ?_
  unfold φ
  generalize (1 - 2 * α) * V + 1 + α * V * ρ = D at *
  field_simp
  ring

/-- `φ` is Lipschitz on `[r̲, ∞)` with the constant `φ(r̲)² < 1` (`φ_rLow_lt_one`); with `φ_mem`,
it is a contraction of `[r̲, 1]`. -/
theorem φ_lip (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ σ : ℝ} (hρ1 : rLow V α ≤ ρ)
    (hσ1 : rLow V α ≤ σ) :
    |φ V α ρ - φ V α σ| ≤ φ V α (rLow V α) ^ 2 * |ρ - σ| := by
  have hL := rLow_pos hV hα1
  have hρ0 : 0 ≤ ρ := hL.le.trans hρ1
  have hσ0 : 0 ≤ σ := hL.le.trans hσ1
  have hφρ := (φ_pos hV hα0 hα1 hρ0).le
  have hφσ := (φ_pos hV hα0 hα1 hσ0).le
  have hφρ' : φ V α ρ ≤ φ V α (rLow V α) := φ_anti hV hα0 hα1 hL.le hρ1
  have hφσ' : φ V α σ ≤ φ V α (rLow V α) := φ_anti hV hα0 hα1 hL.le hσ1
  have h1α : 0 < 1 - α := by linarith
  have habs : (1 - α) * |φ V α ρ - φ V α σ| = α * (φ V α ρ * φ V α σ) * |ρ - σ| := by
    rw [← abs_of_pos h1α, ← abs_mul, φ_sub hV hα0 hα1 hρ0 hσ0, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hα0, abs_of_nonneg hφρ, abs_of_nonneg hφσ, abs_sub_comm]
    ring
  have hprod : φ V α ρ * φ V α σ ≤ φ V α (rLow V α) ^ 2 := by
    rw [sq]
    exact mul_le_mul hφρ' hφσ' hφσ (hφρ.trans hφρ')
  have h3 : α * (φ V α ρ * φ V α σ) ≤ (1 - α) * φ V α (rLow V α) ^ 2 :=
    mul_le_mul (by linarith) hprod (mul_nonneg hφρ hφσ) h1α.le
  have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (ρ - σ))
  apply le_of_mul_le_mul_left _ h1α
  rw [habs]
  linarith

/-! ### The stationary hazard `h` -/

/-- The discriminant `(V + 1)² − 4αV` is at least `V² + 1`. -/
theorem disc_ge (hV : 0 < V) (hα1 : α ≤ 1 / 2) : V ^ 2 + 1 ≤ (V + 1) ^ 2 - 4 * α * V := by
  nlinarith

theorem sq_sqrt_disc (hV : 0 < V) (hα1 : α ≤ 1 / 2) :
    √((V + 1) ^ 2 - 4 * α * V) ^ 2 = (V + 1) ^ 2 - 4 * α * V :=
  Real.sq_sqrt (by nlinarith [disc_ge hV hα1])

theorem lt_sqrt_disc (hV : 0 < V) (hα1 : α ≤ 1 / 2) : V < √((V + 1) ^ 2 - 4 * α * V) := by
  rw [Real.lt_sqrt hV.le]
  nlinarith [disc_ge hV hα1]

theorem sqrt_disc_le (hV : 0 < V) (hα0 : 0 ≤ α) : √((V + 1) ^ 2 - 4 * α * V) ≤ V + 1 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem den_h_pos (hV : 0 < V) : 0 < V + 1 + √((V + 1) ^ 2 - 4 * α * V) := by
  have := Real.sqrt_nonneg ((V + 1) ^ 2 - 4 * α * V)
  linarith

theorem h_pos (hV : 0 < V) : 0 < h V α :=
  div_pos two_pos (den_h_pos hV)

/-- `h` solves `αVε² − (V+1)ε + 1 = 0`. -/
theorem h_quad (hV : 0 < V) (hα1 : α ≤ 1 / 2) :
    α * V * h V α ^ 2 - (V + 1) * h V α + 1 = 0 := by
  have hs := sq_sqrt_disc hV hα1
  have hd := (den_h_pos (α := α) hV).ne'
  unfold h
  generalize √((V + 1) ^ 2 - 4 * α * V) = s at *
  field_simp
  linear_combination hs

/-- `1/(V+1) ≤ h < 2/(2V+1)`. -/
theorem h_bounds (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    1 / (V + 1) ≤ h V α ∧ h V α < 2 / (2 * V + 1) := by
  have hs1 := lt_sqrt_disc hV hα1
  have hs2 := sqrt_disc_le hV hα0
  have hd := den_h_pos (α := α) hV
  unfold h
  constructor
  · rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  · rw [div_lt_div_iff₀ hd (by linarith)]
    linarith

/-- `h = 1/(V+1) + O(V⁻²)`: `0 ≤ h − 1/(V+1) ≤ 1/((2V+1)(V+1))`. -/
theorem h_sub_le (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    0 ≤ h V α - 1 / (V + 1) ∧ h V α - 1 / (V + 1) ≤ 1 / ((2 * V + 1) * (V + 1)) := by
  obtain ⟨h1, h2⟩ := h_bounds hV hα0 hα1
  refine ⟨by linarith, ?_⟩
  have e : 2 / (2 * V + 1) - 1 / (V + 1) = 1 / ((2 * V + 1) * (V + 1)) := by
    field_simp
    ring
  linarith

theorem h_lt_one (hV : 0 < V) (hα1 : α ≤ 1 / 2) : h V α < 1 := by
  have hs := Real.sqrt_nonneg ((V + 1) ^ 2 - 4 * α * V)
  have hd := den_h_pos (α := α) hV
  have hD := disc_ge hV hα1
  have hs1 : 1 ≤ √((V + 1) ^ 2 - 4 * α * V) := by
    rw [Real.le_sqrt zero_le_one (by nlinarith)]
    nlinarith
  unfold h
  rw [div_lt_one hd]
  linarith

/-- `h ≤ 1 − r̲ = 1/((1−α)V + 1)`, so that `λ = 1 − h ∈ [r̲, 1]`. -/
theorem h_le (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    h V α ≤ 1 / ((1 - α) * V + 1) := by
  have ha := num_pos hV hα1
  have hd := den_h_pos (α := α) hV
  have hs : (1 - 2 * α) * V + 1 ≤ √((V + 1) ^ 2 - 4 * α * V) := by
    rw [Real.le_sqrt (by nlinarith) (by nlinarith [disc_ge hV hα1])]
    nlinarith [mul_nonneg (mul_nonneg hα0 (by linarith : (0:ℝ) ≤ 1 - α)) (sq_nonneg V)]
  unfold h
  rw [div_le_div_iff₀ hd (by linarith)]
  linarith

theorem rLow_le_one_sub_h (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    rLow V α ≤ 1 - h V α := by
  have ha := num_pos hV hα1
  have hne : (1 - α) * V + 1 ≠ 0 := by linarith
  have e : rLow V α = 1 - 1 / ((1 - α) * V + 1) := by
    unfold rLow
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]
  rw [e]
  linarith [h_le hV hα0 hα1]

/-- A point `λ ∈ [0, ∞)` is a fixed point of `φ` if and only if
`αVλ² + ((1−2α)V+1)λ − (1−α)V = 0`. -/
theorem fix_iff_quad_lam (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    φ V α ρ = ρ ↔ α * V * ρ ^ 2 + ((1 - 2 * α) * V + 1) * ρ - (1 - α) * V = 0 := by
  have hD := (den_pos hV hα0 hα1 hρ).ne'
  unfold φ
  rw [div_eq_iff hD]
  constructor
  · intro e
    linear_combination -e
  · intro e
    linear_combination -e

/-- With `λ = 1 − ε`, the fixed-point equation becomes `αVε² − (V+1)ε + 1 = 0`. -/
theorem fix_iff_quad (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    φ V α ρ = ρ ↔ α * V * (1 - ρ) ^ 2 - (V + 1) * (1 - ρ) + 1 = 0 := by
  rw [fix_iff_quad_lam hV hα0 hα1 hρ]
  constructor
  · intro e
    linear_combination e
  · intro e
    linear_combination e

/-- `λ = 1 − h` is a fixed point of `φ`. -/
theorem φ_fix (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    φ V α (1 - h V α) = 1 - h V α := by
  have hρ : 0 ≤ 1 - h V α := by linarith [h_lt_one (α := α) hV hα1]
  rw [fix_iff_quad hV hα0 hα1 hρ, sub_sub_cancel]
  exact h_quad hV hα1

/-- `h` is the only root in `[0, 1]` of `αVε² − (V+1)ε + 1 = 0`. -/
theorem root_eq_h (hV : 0 < V) (hα1 : α ≤ 1 / 2) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hq : α * V * ε ^ 2 - (V + 1) * ε + 1 = 0) : ε = h V α := by
  have hq' := h_quad hV hα1
  have h0 := (h_pos (α := α) hV).le
  have h1 := (h_lt_one (α := α) hV hα1).le
  have e : (ε - h V α) * (α * V * (ε + h V α) - (V + 1)) = 0 := by
    linear_combination hq - hq'
  have hne : α * V * (ε + h V α) - (V + 1) ≠ 0 := by
    have : α * V * (ε + h V α) ≤ V := by
      have : α * V ≤ V / 2 := by nlinarith
      nlinarith
    linarith
  have := (mul_eq_zero.1 e).resolve_right hne
  linarith

/-- `λ = 1 − h` is the only fixed point of `φ` in `[r̲, 1]` (indeed in `[0, 1]`). -/
theorem fixed_point_eq (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hfix : φ V α ρ = ρ) : ρ = 1 - h V α := by
  have := root_eq_h hV hα1 (by linarith) (by linarith)
    ((fix_iff_quad hV hα0 hα1 hρ0).1 hfix)
  linarith

/-! ### The limit as `x → ∞` -/

/-- The iterates of `φ` from a point of `[r̲, 1]` stay in `[r̲, 1]` and approach a fixed point
`λ ∈ [r̲, 1]` geometrically. -/
theorem iterate_mem_dist (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ lam : ℝ}
    (hρ1 : rLow V α ≤ ρ) (hρ2 : ρ ≤ 1) (hlam : rLow V α ≤ lam) (hfix : φ V α lam = lam)
    (n : ℕ) :
    (rLow V α ≤ (φ V α)^[n] ρ ∧ (φ V α)^[n] ρ ≤ 1) ∧
      |(φ V α)^[n] ρ - lam| ≤ (φ V α (rLow V α) ^ 2) ^ n * |ρ - lam| := by
  induction n with
  | zero => simp [hρ1, hρ2]
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    have hm := φ_mem hV hα0 hα1 h1 h2
    refine ⟨⟨hm.1, hm.2.le⟩, ?_⟩
    calc |φ V α ((φ V α)^[n] ρ) - lam| = |φ V α ((φ V α)^[n] ρ) - φ V α lam| := by rw [hfix]
      _ ≤ φ V α (rLow V α) ^ 2 * |(φ V α)^[n] ρ - lam| := φ_lip hV hα0 hα1 h1 hlam
      _ ≤ φ V α (rLow V α) ^ 2 * ((φ V α (rLow V α) ^ 2) ^ n * |ρ - lam|) := by gcongr
      _ = (φ V α (rLow V α) ^ 2) ^ (n + 1) * |ρ - lam| := by ring

/-- Theorem `thm:sym`(b), first claim (proved again here so that this file stands alone):
`r̲ ≤ r_t < 1`.  (For `t > m` the definition gives `r_t = r_m`.) -/
theorem r_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x t : ℕ) :
    rLow V α ≤ r V α x t ∧ r V α x t < 1 := by
  obtain ⟨hl1, hl2⟩ := rLast_mem hV hα0 hα1
  unfold r
  rcases Nat.eq_zero_or_eq_succ_pred (m V α x - t) with hn | hn
  · rw [hn]
    exact ⟨hl1, hl2⟩
  · rw [hn, Function.iterate_succ_apply']
    obtain ⟨⟨h1, h2⟩, -⟩ := iterate_mem_dist hV hα0 hα1 hl1 hl2.le
      (rLow_le_one_sub_h hV hα0 hα1) (φ_fix hV hα0 hα1) (m V α x - t).pred
    exact φ_mem hV hα0 hα1 h1 h2

/-- The error bound behind the limit: `|(1 − r_t) − h| ≤ K^(m−t) |r_m − (1 − h)|` with
`K = φ(r̲)² < 1`. -/
theorem abs_sub_h_le (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x t : ℕ) :
    |(1 - r V α x t) - h V α| ≤
      (φ V α (rLow V α) ^ 2) ^ (m V α x - t) * |rLast V α - (1 - h V α)| := by
  obtain ⟨hl1, hl2⟩ := rLast_mem hV hα0 hα1
  have := (iterate_mem_dist hV hα0 hα1 hl1 hl2.le (rLow_le_one_sub_h hV hα0 hα1)
    (φ_fix hV hα0 hα1) (m V α x - t)).2
  rw [show (1 - r V α x t) - h V α = -(r V α x t - (1 - h V α)) by ring, abs_neg]
  exact this

/-- **Proposition `prop:limit`, first part.**  For fixed `V > 0`, `0 ≤ α ≤ 1/2` and every fixed
time `t`, the number `1 − r_t` (by Theorem `thm:sym`, the probability of quitting at `t` when still
in at `t`) converges to `h = 2 / (V + 1 + √((V + 1)² − 4αV))` as the horizon `x → ∞`. -/
theorem tendsto_one_sub_r (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (t : ℕ) :
    Tendsto (fun x : ℕ => 1 - r V α x t) atTop (𝓝 (h V α)) := by
  have hK1 : φ V α (rLow V α) ^ 2 < 1 := by
    have := φ_rLow_lt_one hV hα0 hα1
    have := (φ_pos hV hα0 hα1 (rLow_pos hV hα1).le).le
    nlinarith
  have hpow : Tendsto (fun n : ℕ => (φ V α (rLow V α) ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hK1
  have hmt : Tendsto (fun x : ℕ => m V α x - t) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1 + k V α + t, fun x hx => ?_⟩
    unfold m
    omega
  have hlim := (hpow.comp hmt).mul_const |rLast V α - (1 - h V α)|
  rw [zero_mul] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_sub_h_le hV hα0 hα1 x t

/-- **Proposition `prop:limit`, the payoff.**  For fixed `V > 0` and `0 ≤ α ≤ 1/2`, the number
`αV(1 − r_0)` converges to `αVh` as `x → ∞`.  By Theorem `thm:sym`(b), for `αV < x` (so for all
large `x`) the number `αV(1 − r_0)` is the equilibrium payoff of `Γ(V, x, α)`; Theorem `thm:sym` is
proved elsewhere and is not used here. -/
theorem tendsto_payoff (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    Tendsto (fun x : ℕ => α * V * (1 - r V α x 0)) atTop (𝓝 (α * V * h V α)) :=
  (tendsto_one_sub_r hV hα0 hα1 0).const_mul (α * V)

/-! ### The limit of a fine grid -/

/-- With `V = v/δ`: `h/δ = 2 / (v + δ + √((v + δ)² − 4αvδ))` for `δ > 0`. -/
theorem h_div_eq {v δ : ℝ} (α : ℝ) (hδ : 0 < δ) :
    h (v / δ) α / δ = 2 / (v + δ + √((v + δ) ^ 2 - 4 * α * v * δ)) := by
  have hδ' := hδ.ne'
  have hsq : √((v / δ + 1) ^ 2 - 4 * α * (v / δ)) = √((v + δ) ^ 2 - 4 * α * v * δ) / δ := by
    rw [show (v / δ + 1) ^ 2 - 4 * α * (v / δ) = ((v + δ) ^ 2 - 4 * α * v * δ) / δ ^ 2 by
      field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le]
  unfold h
  rw [hsq]
  rw [show v / δ + 1 + √((v + δ) ^ 2 - 4 * α * v * δ) / δ =
      (v + δ + √((v + δ) ^ 2 - 4 * α * v * δ)) / δ by field_simp]
  rw [div_div_eq_mul_div, div_div, mul_div_mul_right _ _ hδ']

/-- **Proposition `prop:limit`, the hazard on a fine grid.**  If a period has length `δ` and the
prize is `V = v/δ` (`v > 0`) in units of the cost of a period, the hazard per unit of time `h/δ`
converges to `1/v` as `δ → 0⁺`.  This holds for every real `α`. -/
theorem tendsto_hazard_fine {v : ℝ} (hv : 0 < v) (α : ℝ) :
    Tendsto (fun δ : ℝ => h (v / δ) α / δ) (𝓝[>] 0) (𝓝 (1 / v)) := by
  have hcont : Continuous fun δ : ℝ => v + δ + √((v + δ) ^ 2 - 4 * α * v * δ) := by
    fun_prop
  have h0 : v + 0 + √((v + 0) ^ 2 - 4 * α * v * 0) = 2 * v := by
    rw [add_zero, mul_zero, sub_zero, Real.sqrt_sq hv.le]
    ring
  have hden := hcont.tendsto 0
  rw [h0] at hden
  have hlim : Tendsto (fun δ : ℝ => 2 / (v + δ + √((v + δ) ^ 2 - 4 * α * v * δ))) (𝓝 0)
      (𝓝 (1 / v)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).div hden (by positivity)
    rwa [show (2 : ℝ) / (2 * v) = 1 / v by field_simp] at this
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h_div_eq α hδ).symm

/-- **Proposition `prop:limit`, the payoff on a fine grid.**  With `V = v/δ` (`v > 0`), the
stationary payoff in units of time, `δαVh`, converges to `0` as `δ → 0⁺`.  This holds for every
real `α`. -/
theorem tendsto_payoff_fine {v : ℝ} (hv : 0 < v) (α : ℝ) :
    Tendsto (fun δ : ℝ => δ * α * (v / δ) * h (v / δ) α) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_hazard_fine hv α
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := (h2.mul h1).const_mul (α * v)
  rw [zero_mul, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have : δ ≠ 0 := (Set.mem_Ioi.1 hδ).ne'
  field_simp

/-! ### Proposition `prop:limit` -/

/-- **Proposition `prop:limit`.**  Let `0 ≤ α ≤ 1/2` and `h = 2 / (V + 1 + √((V + 1)² − 4αV))`.
* For every `V > 0`, as `x → ∞`, `1 − r_t → h` for every fixed `t`, and `αV(1 − r_0) → αVh`;
  by Theorem `thm:sym`(b) (proved elsewhere), `1 − r_t` is the probability of quitting at `t` when
  still in at `t`, and `αV(1 − r_0)` is the equilibrium payoff of `Γ(V, x, α)` once `x > αV`.
* For every `v > 0`, with `V = v/δ`, as `δ → 0⁺`, `h/δ → 1/v` and `δαVh → 0`. -/
theorem prop_limit (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (∀ V : ℝ, 0 < V →
      (∀ t : ℕ, Tendsto (fun x : ℕ => 1 - r V α x t) atTop (𝓝 (h V α))) ∧
        Tendsto (fun x : ℕ => α * V * (1 - r V α x 0)) atTop (𝓝 (α * V * h V α))) ∧
    ∀ v : ℝ, 0 < v →
      Tendsto (fun δ : ℝ => h (v / δ) α / δ) (𝓝[>] 0) (𝓝 (1 / v)) ∧
        Tendsto (fun δ : ℝ => δ * α * (v / δ) * h (v / δ) α) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ hV => ⟨tendsto_one_sub_r hV hα0 hα1, tendsto_payoff hV hα0 hα1⟩,
    fun _ hv => ⟨tendsto_hazard_fine hv α, tendsto_payoff_fine hv α⟩⟩

/-- **Proposition `prop:limit` for the recursion as written.**  Let `ρ x t` be any numbers that,
for every horizon `x > αV`, satisfy the recursion `eq:rec` with `k = ⌊αV⌋`, `f = αV − k` and
`m = x − 1 − k`:
`ρ x m = (1−α)V / ((1−α)V + 1 − f)` and `ρ x t = (1−α)V / ((1−2α)V + 1 + αV ρ x (t+1))` for
`t < m`.  Then `1 − ρ x t → h` for every fixed `t` and `αV(1 − ρ x 0) → αVh` as `x → ∞`. -/
theorem tendsto_of_rec (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (ρ : ℕ → ℕ → ℝ)
    (hlast : ∀ x : ℕ, α * V < x →
      ρ x (x - 1 - ⌊α * V⌋₊) = (1 - α) * V / ((1 - α) * V + 1 - (α * V - ⌊α * V⌋₊)))
    (hrec : ∀ x : ℕ, α * V < x → ∀ t : ℕ, t < x - 1 - ⌊α * V⌋₊ →
      ρ x t = (1 - α) * V / ((1 - 2 * α) * V + 1 + α * V * ρ x (t + 1))) :
    (∀ t : ℕ, Tendsto (fun x : ℕ => 1 - ρ x t) atTop (𝓝 (h V α))) ∧
      Tendsto (fun x : ℕ => α * V * (1 - ρ x 0)) atTop (𝓝 (α * V * h V α)) := by
  have hev : ∀ t : ℕ, ∀ᶠ x : ℕ in atTop, 1 - r V α x t = 1 - ρ x t := by
    intro t
    refine eventually_atTop.2 ⟨k V α + 1 + t, fun x hx => ?_⟩
    have hx' : α * V < x := by
      have h1 := Nat.lt_floor_add_one (α * V)
      have h2 : ((k V α + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : k V α + 1 ≤ x)
      push_cast at h2
      unfold k at h2
      linarith
    have ht : t ≤ m V α x := by
      unfold m
      omega
    rw [eq_r_of_rec V α x (ρ x) (hlast x hx') (fun t ht => hrec x hx' t ht) ht]
  have hlim : ∀ t : ℕ, Tendsto (fun x : ℕ => 1 - ρ x t) atTop (𝓝 (h V α)) :=
    fun t => (tendsto_one_sub_r hV hα0 hα1 t).congr' (hev t)
  exact ⟨hlim, (hlim 0).const_mul (α * V)⟩

end War.Limit
