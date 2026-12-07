import KuhnLean.War.SymDefs

/-!
# The recursion `eq:rec` of Theorem `thm:sym`(b)

Standing hypotheses `V > 0`, `0 ≤ α ≤ 1/2`.

* `r_m_eq`, `r_succ`: the numbers `r_t = r V α x t` satisfy the recursion `eq:rec`,
  `r_m = (1-α)V / ((1-α)V + 1 - f)` and `r_t = φ(r_{t+1})` for `t < m`.
* `rlow_le_phi`, `phi_lt_one`: `φ(r) ≥ r̲` for `0 ≤ r ≤ 1`, and `φ(r) < 1` for `r ≥ r̲`
  (the paper: `φ` is decreasing with `φ(1) = r̲`, and `φ(r) < 1` iff `αV(1-r) < 1`).
* `rBack_mem`, `r_mem`: `r̲ ≤ r_t < 1` (for every `t`, in particular for `t ≤ m`); `r_pos`.
* `phi_identity`: `(1-α)V(1-φ(r)) + αVφ(r)(1-r) - φ(r) = 0`, the equation `U_p(t+1) = U_p(t)` for
  `t ≤ m - 1` in the proof of the theorem; `rBack_zero_identity`: `(1-α)V(1-r_m) = (1-f)r_m`, the
  equation `(1-α)Vp_m = (1-f)p_x`.
-/

namespace War.SymRec

open Finset War.SymDefs

variable {V α : ℝ}

theorem one_sub_mul_pos (hV : 0 < V) (hα1 : α ≤ 1 / 2) : 0 < (1 - α) * V :=
  mul_pos (by linarith) hV

theorem rlow_pos (hV : 0 < V) (hα1 : α ≤ 1 / 2) : 0 < rlow V α := by
  unfold rlow
  have := one_sub_mul_pos hV hα1
  positivity

theorem rlow_lt_one (hV : 0 < V) (hα1 : α ≤ 1 / 2) : rlow V α < 1 := by
  unfold rlow
  have := one_sub_mul_pos hV hα1
  rw [div_lt_one (by linarith)]
  linarith

/-- The denominator of `φ(r)` is positive for `r ≥ 0`. -/
theorem phi_den_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (1 - 2 * α) * V + 1 + α * V * ρ := by
  have h1 : 0 ≤ (1 - 2 * α) * V := mul_nonneg (by linarith) hV.le
  have h2 : 0 ≤ α * V * ρ := mul_nonneg (mul_nonneg hα0 hV.le) hρ
  linarith

/-- `φ(1) = r̲`. -/
theorem phi_one : φ V α 1 = rlow V α := by
  unfold φ rlow
  congr 1
  ring

/-- `φ(r) ≥ r̲` for `0 ≤ r ≤ 1`. -/
theorem rlow_le_phi (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : rlow V α ≤ φ V α ρ := by
  unfold rlow φ
  apply div_le_div_of_nonneg_left (one_sub_mul_pos hV hα1).le (phi_den_pos hV hα0 hα1 hρ0)
  nlinarith [mul_nonneg (mul_nonneg hα0 hV.le) (sub_nonneg.mpr hρ1)]

/-- The arithmetic behind `φ(r) < 1`: with `a = αV`, `b = (1-α)V`, `0 ≤ a ≤ b`, and
`r ≥ r̲ = b/(b+1)`, one has `a(1-r) < 1`. -/
theorem aux_lt_one {a b ρ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hρ : b ≤ ρ * (b + 1)) :
    a * (1 - ρ) < 1 := by
  have hb1 : 0 < b + 1 := by linarith
  have h1 : a * ((1 - ρ) * (b + 1)) ≤ a * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith) ha
  nlinarith

/-- `φ(r) < 1` for `r ≥ r̲`. -/
theorem phi_lt_one (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : rlow V α ≤ ρ) :
    φ V α ρ < 1 := by
  have hρ0 : 0 ≤ ρ := (rlow_pos hV hα1).le.trans hρ
  have hb := one_sub_mul_pos hV hα1
  unfold φ
  rw [div_lt_one (phi_den_pos hV hα0 hα1 hρ0)]
  unfold rlow at hρ
  rw [div_le_iff₀ (by linarith)] at hρ
  have hab : α * V ≤ (1 - α) * V := by nlinarith
  have := aux_lt_one (mul_nonneg hα0 hV.le) hab hρ
  nlinarith

theorem rBack_zero_eq (V α : ℝ) : rBack V α 0 = (1 - α) * V / ((1 - α) * V + 1 - f V α) := rfl

theorem rBack_succ (V α : ℝ) (n : ℕ) : rBack V α (n + 1) = φ V α (rBack V α n) := rfl

/-- `r̲ ≤ r_m < 1`. -/
theorem rBack_zero_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    rlow V α ≤ rBack V α 0 ∧ rBack V α 0 < 1 := by
  have hb := one_sub_mul_pos hV hα1
  have hf0 := f_nonneg (mul_nonneg hα0 hV.le)
  have hf1 := f_lt_one V α
  rw [rBack_zero_eq]
  constructor
  · unfold rlow
    exact div_le_div_of_nonneg_left hb.le (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- `r̲ ≤ r_{m-n} < 1` for every `n`. -/
theorem rBack_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (n : ℕ) :
    rlow V α ≤ rBack V α n ∧ rBack V α n < 1 := by
  induction n with
  | zero => exact rBack_zero_mem hV hα0 hα1
  | succ n ih =>
    rw [rBack_succ]
    exact ⟨rlow_le_phi hV hα0 hα1 ((rlow_pos hV hα1).le.trans ih.1) ih.2.le,
      phi_lt_one hV hα0 hα1 ih.1⟩

/-- The recursion `eq:rec`, start: `r_m = (1-α)V / ((1-α)V + 1 - f)`. -/
theorem r_m_eq (V α : ℝ) (x : ℕ) :
    r V α x (m V α x) = (1 - α) * V / ((1 - α) * V + 1 - f V α) := by
  unfold r
  rw [Nat.sub_self]
  rfl

/-- The recursion `eq:rec`, step: `r_t = φ(r_{t+1})` for `t < m`. -/
theorem r_succ (V α : ℝ) (x : ℕ) {t : ℕ} (ht : t < m V α x) :
    r V α x t = φ V α (r V α x (t + 1)) := by
  unfold r
  have h : m V α x - t = (m V α x - (t + 1)) + 1 := by omega
  rw [h]
  rfl

/-- `r̲ ≤ r_t < 1` (for every `t`; the paper states it for `t ≤ m`). -/
theorem r_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x t : ℕ) :
    rlow V α ≤ r V α x t ∧ r V α x t < 1 :=
  rBack_mem hV hα0 hα1 _

theorem r_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x t : ℕ) : 0 < r V α x t :=
  (rlow_pos hV hα1).trans_le (r_mem hV hα0 hα1 x t).1

/-- The indifference equation behind `U_p(t+1) = U_p(t)`, `t ≤ m - 1`:
`(1-α)V(1 - φ(r)) + αVφ(r)(1 - r) - φ(r) = 0`. -/
theorem phi_identity (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 - α) * V * (1 - φ V α ρ) + α * V * φ V α ρ * (1 - ρ) - φ V α ρ = 0 := by
  have hD := (phi_den_pos hV hα0 hα1 hρ).ne'
  have h : φ V α ρ * ((1 - 2 * α) * V + 1 + α * V * ρ) = (1 - α) * V := by
    unfold φ
    exact div_mul_cancel₀ _ hD
  linear_combination -h

/-- The definition of `r_m` as the equation `(1-α)V(1 - r_m) = (1 - f) r_m`. -/
theorem rBack_zero_identity (hV : 0 < V) (hα1 : α ≤ 1 / 2) :
    (1 - α) * V * (1 - rBack V α 0) = (1 - f V α) * rBack V α 0 := by
  have hb := one_sub_mul_pos hV hα1
  have hf1 := f_lt_one V α
  have hD : (1 - α) * V + 1 - f V α ≠ 0 := by linarith
  rw [rBack_zero_eq]
  field_simp
  ring

end War.SymRec
