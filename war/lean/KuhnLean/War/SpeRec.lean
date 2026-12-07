import Mathlib

/-!
# The recursion `eq:rec` and the symmetric equilibrium formula of Theorem `thm:sym` (b)

Section `sec:sym` of *Equilibria of the Finite War of Attrition*, as far as Theorem `thm:spe`
needs it (this file does not prove that the formula is an equilibrium of `Γ(V, x, α)`, which is
Theorem `thm:sym`).

* `k V α = ⌊αV⌋` (as a natural number, `αV ≥ 0`) and `f V α = αV - k`; `m V α x = x - 1 - k`
  (meaningful when `αV < x`, that is `k < x`: `lt_iff_k_lt`).
* `phi V α r = (1 - α) V / ((1 - 2α) V + 1 + αV r)`, `rTop V α = (1 - α) V / ((1 - α) V + 1 - f)`,
  `rLow V α = (1 - α) V / ((1 - α) V + 1)` (the paper's `r̲`).
* `r V α x t`: the numbers `r_m = rTop`, `r_t = phi (r_{t + 1})` of equation `eq:rec`
  (`r_m`, `r_succ`); they are defined as `rIter (m - t)`, the `(m - t)`-th iterate of `phi` from
  `rTop`.
* `r_mem`: `r̲ ≤ r_t < 1` for every `t` (the first step of the proof of `thm:sym` (b)).
* `pSym V α x t`: the formula of Theorem `thm:sym` (b): `(1 - r_t) r_0 ⋯ r_{t-1}` for `t ≤ m`,
  `0` for `m < t < x`, `r_0 ⋯ r_m` for `t = x`.

Standing assumptions: `0 < V`, `0 ≤ α ≤ 1/2`.
-/

open Finset

namespace War.SpeRec

/-- `k = ⌊αV⌋`. -/
noncomputable def k (V α : ℝ) : ℕ := ⌊α * V⌋₊

/-- `f = αV - k`, the fractional part of `αV`. -/
noncomputable def f (V α : ℝ) : ℝ := α * V - k V α

/-- `m = x - 1 - k`, the last time `< x` of the support of the symmetric equilibrium (when
`αV < x`). -/
noncomputable def m (V α : ℝ) (x : ℕ) : ℕ := x - 1 - k V α

/-- The map `φ` of equation `eq:rec`. -/
noncomputable def phi (V α r : ℝ) : ℝ := (1 - α) * V / ((1 - 2 * α) * V + 1 + α * V * r)

/-- The lower bound `r̲ = (1 - α) V / ((1 - α) V + 1)`. -/
noncomputable def rLow (V α : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V + 1)

/-- `r_m = (1 - α) V / ((1 - α) V + 1 - f)`. -/
noncomputable def rTop (V α : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V + 1 - f V α)

/-- The iterates `rTop, φ(rTop), φ(φ(rTop)), …`; `rIter n = r_{m - n}`. -/
noncomputable def rIter (V α : ℝ) : ℕ → ℝ
  | 0 => rTop V α
  | n + 1 => phi V α (rIter V α n)

/-- The numbers `r_m, r_{m-1}, …, r_0` of equation `eq:rec`: `r_t = rIter (m - t)`. -/
noncomputable def r (V α : ℝ) (x t : ℕ) : ℝ := rIter V α (m V α x - t)

/-- The formula of Theorem `thm:sym` (b) (for `αV < x` and `t ≤ x`). -/
noncomputable def pSym (V α : ℝ) (x t : ℕ) : ℝ :=
  if t ≤ m V α x then (1 - r V α x t) * ∏ v ∈ range t, r V α x v
  else if t < x then 0 else ∏ v ∈ range (m V α x + 1), r V α x v

section

variable {V α : ℝ}

theorem aV_nonneg (hV : 0 < V) (hα0 : 0 ≤ α) : 0 ≤ α * V := mul_nonneg hα0 hV.le

theorem k_le (hV : 0 < V) (hα0 : 0 ≤ α) : (k V α : ℝ) ≤ α * V :=
  Nat.floor_le (aV_nonneg hV hα0)

theorem lt_k_add_one (V α : ℝ) : α * V < k V α + 1 := Nat.lt_floor_add_one _

theorem f_nonneg (hV : 0 < V) (hα0 : 0 ≤ α) : 0 ≤ f V α := by
  unfold f; linarith [k_le hV hα0]

theorem f_lt_one (V α : ℝ) : f V α < 1 := by
  unfold f; linarith [lt_k_add_one V α]

/-- `αV < x` iff `k < x`. -/
theorem lt_iff_k_lt (hV : 0 < V) (hα0 : 0 ≤ α) (x : ℕ) : α * V < x ↔ k V α < x :=
  (Nat.floor_lt (aV_nonneg hV hα0)).symm

/-- `k` is the integer part `⌊αV⌋`. -/
theorem k_eq_floor (hV : 0 < V) (hα0 : 0 ≤ α) : (k V α : ℤ) = ⌊α * V⌋ :=
  Int.natCast_floor_eq_floor (aV_nonneg hV hα0)

/-- If `αV` is not an integer, then `f ≠ 0`, so `k < αV`. -/
theorem k_lt_of_not_int (hV : 0 < V) (hα0 : 0 ≤ α) (hnot : ∀ n : ℤ, α * V ≠ n) :
    (k V α : ℝ) < α * V ∧ f V α ≠ 0 := by
  have h := hnot (k V α)
  have hk : (((k V α : ℕ) : ℤ) : ℝ) = (k V α : ℝ) := by push_cast; rfl
  rw [hk] at h
  have hle := k_le hV hα0
  refine ⟨lt_of_le_of_ne hle (Ne.symm h), ?_⟩
  unfold f; intro h0; apply h; linarith

theorem one_sub_alpha_V_pos (hV : 0 < V) (hα : α ≤ 1 / 2) : 0 < (1 - α) * V := by nlinarith

theorem rLow_pos (hV : 0 < V) (hα : α ≤ 1 / 2) : 0 < rLow V α := by
  have := one_sub_alpha_V_pos hV hα
  unfold rLow; positivity

theorem rLow_lt_one (hV : 0 < V) (hα : α ≤ 1 / 2) : rLow V α < 1 := by
  have := one_sub_alpha_V_pos hV hα
  unfold rLow; rw [div_lt_one (by linarith)]; linarith

/-- `αV (1 - r̲) < 1`, because `αV < (1 - α) V + 1` for `α ≤ 1/2`. -/
theorem aV_one_sub_rLow (hV : 0 < V) (hα : α ≤ 1 / 2) :
    α * V * (1 - rLow V α) < 1 := by
  have hc := one_sub_alpha_V_pos hV hα
  have hd : (0 : ℝ) < (1 - α) * V + 1 := by linarith
  have e : α * V * (1 - rLow V α) = α * V / ((1 - α) * V + 1) := by
    unfold rLow
    rw [eq_div_iff hd.ne', mul_assoc, sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [e, div_lt_one hd]
  nlinarith

/-- `αV (1 - r) < 1` for every `r ≥ r̲`. -/
theorem aV_one_sub_lt (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {ρ : ℝ} (hρ : rLow V α ≤ ρ) :
    α * V * (1 - ρ) < 1 := by
  have h1 := aV_one_sub_rLow hV hα
  have h2 : α * V * (1 - ρ) ≤ α * V * (1 - rLow V α) :=
    mul_le_mul_of_nonneg_left (by linarith) (aV_nonneg hV hα0)
  linarith

theorem phi_denom_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (1 - 2 * α) * V + 1 + α * V * ρ := by
  have : 0 ≤ (1 - 2 * α) * V := mul_nonneg (by linarith) hV.le
  have : 0 ≤ α * V * ρ := mul_nonneg (aV_nonneg hV hα0) hρ
  linarith

/-- `φ(r) ≥ r̲` for `0 ≤ r ≤ 1`: `φ` is decreasing and `φ(1) = r̲`. -/
theorem rLow_le_phi (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) : rLow V α ≤ phi V α ρ := by
  have hc := one_sub_alpha_V_pos hV hα
  have hd := phi_denom_pos hV hα0 hα hρ0
  unfold rLow phi
  rw [div_le_div_iff₀ (by linarith) hd]
  have : α * V * ρ ≤ α * V := by
    have := aV_nonneg hV hα0
    nlinarith
  nlinarith

/-- `φ(r) < 1` for `r ≥ r̲` (with `r ≥ 0`). -/
theorem phi_lt_one (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {ρ : ℝ} (hρ : rLow V α ≤ ρ) :
    phi V α ρ < 1 := by
  have hρ0 : 0 ≤ ρ := le_trans (rLow_pos hV hα).le hρ
  have hd := phi_denom_pos hV hα0 hα hρ0
  have h := aV_one_sub_lt hV hα0 hα hρ
  unfold phi
  rw [div_lt_one hd]
  nlinarith

theorem rTop_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    rLow V α ≤ rTop V α ∧ rTop V α < 1 := by
  have hc := one_sub_alpha_V_pos hV hα
  have hf0 := f_nonneg hV hα0
  have hf1 := f_lt_one V α
  have hd : 0 < (1 - α) * V + 1 - f V α := by linarith
  constructor
  · unfold rLow rTop
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith
  · unfold rTop
    rw [div_lt_one hd]
    linarith

/-- `r̲ ≤ rIter n < 1` for every `n`. -/
theorem rIter_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (n : ℕ) :
    rLow V α ≤ rIter V α n ∧ rIter V α n < 1 := by
  induction n with
  | zero => exact rTop_mem hV hα0 hα
  | succ n ih =>
    have h0 : 0 ≤ rIter V α n := le_trans (rLow_pos hV hα).le ih.1
    exact ⟨rLow_le_phi hV hα0 hα h0 ih.2.le, phi_lt_one hV hα0 hα ih.1⟩

/-- **`r̲ ≤ r_t < 1`** for every `t` (Theorem `thm:sym` (b)). -/
theorem r_mem (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x t : ℕ) :
    rLow V α ≤ r V α x t ∧ r V α x t < 1 :=
  rIter_mem hV hα0 hα _

theorem r_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x t : ℕ) : 0 < r V α x t :=
  lt_of_lt_of_le (rLow_pos hV hα) (r_mem hV hα0 hα x t).1

/-- `r_m = (1 - α) V / ((1 - α) V + 1 - f)`. -/
theorem r_m (V α : ℝ) (x : ℕ) : r V α x (m V α x) = rTop V α := by
  unfold r; rw [Nat.sub_self]; rfl

/-- `r_t = φ(r_{t + 1})` for `t < m`. -/
theorem r_succ (V α : ℝ) {x t : ℕ} (ht : t < m V α x) :
    r V α x t = phi V α (r V α x (t + 1)) := by
  unfold r
  have : m V α x - t = (m V α x - (t + 1)) + 1 := by omega
  rw [this]; rfl

end

end War.SpeRec
