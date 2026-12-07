import KuhnLean.War.SymThm

/-!
# Corollary `cor:sym`

Standing hypotheses `V > 0`, `0 ≤ α ≤ 1/2`, `x ≥ 1`; `p` is the symmetric equilibrium.

* (a) `cor_sym_a`: if `α = 0`, then `p_t = V^t/(1+V)^{t+1}` for `t < x`, `p_x = (V/(1+V))^x`, the
  hazard `p_t / Q_t` is `1/(1+V)` for every `t < x` (with `Q_t > 0`), and the equilibrium payoff
  is zero.
* (b) If `α > 0`, the equilibrium payoff is positive when `αV ≠ x` (`cor_sym_b`) and zero when
  `αV = x` (`cor_sym_b_boundary`): then the equilibrium is the pure time `x` of Theorem
  `thm:sym`(a), with payoff `αV - x = 0`. `cor_sym_b_counterexample` gives the instance `V = 2`,
  `α = 1/2`, `x = 1`, and `cor_sym_b_false` shows that the exception `αV = x` is needed. The
  payoff is nonnegative for every `α > 0` (`cor_sym_b_nonneg`).
* (c) `cor_sym_c`: if `1 ≤ αV < x`, then `p_t = 0` for `x - k ≤ t ≤ x - 1`, and a player who is
  still in at `x - k` stays to the horizon: `Q_{x-k} = p_x > 0`, so `p_x / Q_{x-k} = 1`.
  `cor_sym_c_general` proves the same for every `αV < x`; the hypothesis `1 ≤ αV` only excludes
  the case `k = 0`, in which the statement is empty.
-/

namespace War.SymCor

open Finset War.SymDefs War.SymLemmas War.SymRec War.SymThm

variable {V α : ℝ} {x : ℕ}

/-! ### Part (a) -/

theorem k_alpha_zero (V : ℝ) : k V 0 = 0 := by simp [k]

theorem f_alpha_zero (V : ℝ) : f V 0 = 0 := by simp [f, k_alpha_zero]

theorem m_alpha_zero (V : ℝ) (x : ℕ) : m V 0 x = x - 1 := by simp [m, k_alpha_zero]

/-- For `α = 0`, `r_m = φ(r) = V/(1+V)`. -/
theorem rBack_alpha_zero (V : ℝ) (n : ℕ) : rBack V 0 n = V / (1 + V) := by
  cases n with
  | zero =>
    rw [rBack_zero_eq, f_alpha_zero]
    ring
  | succ n =>
    rw [rBack_succ]
    unfold φ
    ring

theorem r_alpha_zero (V : ℝ) (x t : ℕ) : r V 0 x t = V / (1 + V) := rBack_alpha_zero V _

/-- **Corollary `cor:sym`(a).** If `α = 0`, then `p_t = V^t/(1+V)^{t+1}` for `t < x` and
`p_x = (V/(1+V))^x`: the quitting time is geometric with the hazard `1/(1+V)` (for `t < x`,
`Q_t > 0` and `p_t = Q_t/(1+V)`), with an atom at the horizon; the equilibrium payoff is zero. -/
theorem cor_sym_a (hV : 0 < V) (hx : 1 ≤ x) {p : ℕ → ℝ} (hp : IsSymEq V 0 x p) :
    (∀ t < x, p t = V ^ t / (1 + V) ^ (t + 1)) ∧
    p x = (V / (1 + V)) ^ x ∧
    (∀ t < x, 0 < Q x p t ∧ p t = Q x p t / (1 + V)) ∧
    pay₁ V 0 x p p = 0 := by
  have hb : (0 : ℝ) * V < x := by
    rw [zero_mul]
    exact_mod_cast (by omega : 0 < x)
  obtain ⟨-, -, hform, -, hpx, -, -, -, -, hpay, -⟩ :=
    thm_sym_b hV le_rfl (by norm_num) hx hb hp
  have hm := m_alpha_zero V x
  have hr := r_alpha_zero V x
  have h1V : (1 + V) ≠ 0 := by linarith
  have h1 : 1 - V / (1 + V) = 1 / (1 + V) := by
    rw [eq_div_iff h1V, sub_mul, div_mul_cancel₀ _ h1V]
    ring
  refine ⟨fun t ht => ?_, ?_, fun t ht => ?_, ?_⟩
  · rw [hform t (by omega), hr, Finset.prod_congr rfl (fun i _ => hr i), Finset.prod_const,
      Finset.card_range, div_pow, pow_succ, h1, div_mul_div_comm, one_mul, mul_comm ((1 : ℝ) + V)]
  · rw [hpx, hm, Nat.sub_add_cancel hx, Finset.prod_congr rfl (fun i _ => hr i),
      Finset.prod_const, Finset.card_range]
  · have hpe := (isSymEq_iff_eq_pSym hV le_rfl (by norm_num)).mp hp
    subst hpe
    have htm : t ≤ m V 0 x := by rw [hm]; omega
    rw [Q_low hV le_rfl hb (by omega), pSym_of_le hb htm, hr, h1]
    refine ⟨P_pos hV le_rfl (by norm_num) t, ?_⟩
    ring
  · rw [hpay]
    ring

/-! ### Part (b) -/

/-- **Corollary `cor:sym`(b) with the missing hypothesis `αV ≠ x`.** If `α > 0` and `αV ≠ x`, the
equilibrium payoff is positive. -/
theorem cor_sym_b (hV : 0 < V) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x) (hne : α * V ≠ x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) : 0 < pay₁ V α x p p := by
  rcases lt_or_gt_of_ne hne with hb | ha
  · obtain ⟨-, -, -, -, -, -, -, -, -, hpay, -⟩ := thm_sym_b hV hα0.le hα1 hx hb hp
    rw [hpay]
    have h1 := (r_mem hV hα0.le hα1 x 0).2
    exact mul_pos (mul_pos hα0 hV) (by linarith)
  · obtain ⟨-, hpay⟩ := thm_sym_a hV hα0.le hα1 hx ha.le hp
    rw [hpay]
    linarith

/-- For `α > 0` the equilibrium payoff is nonnegative. -/
theorem cor_sym_b_nonneg (hV : 0 < V) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) : 0 ≤ pay₁ V α x p p := by
  by_cases hne : α * V = x
  · obtain ⟨-, hpay⟩ := thm_sym_a hV hα0.le hα1 hx hne.ge hp
    rw [hpay, hne, sub_self]
  · exact (cor_sym_b hV hα0 hα1 hx hne hp).le

/-- The exception in part (b): if `α > 0` and `αV = x`, the equilibrium payoff is zero. -/
theorem cor_sym_b_boundary (hV : 0 < V) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x)
    (heq : α * V = x) {p : ℕ → ℝ} (hp : IsSymEq V α x p) : pay₁ V α x p p = 0 := by
  obtain ⟨-, hpay⟩ := thm_sym_a hV hα0.le hα1 hx heq.ge hp
  rw [hpay, heq, sub_self]

/-- The instance `V = 2`, `α = 1/2`, `x = 1` of the exception: the symmetric equilibrium is the
pure time 1, and its payoff is `0`. -/
theorem cor_sym_b_counterexample :
    IsSymEq 2 (1 / 2) 1 (pureAt 1) ∧ pay₁ 2 (1 / 2) 1 (pureAt 1) (pureAt 1) = 0 := by
  have hpe : pSym 2 (1 / 2) 1 = pureAt 1 := pSym_a (by norm_num)
  have hp : IsSymEq 2 (1 / 2) 1 (pureAt 1) :=
    hpe ▸ isSymEq_pSym (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hp, cor_sym_b_boundary (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) hp⟩

/-- Without the exception `αV = x`, Corollary `cor:sym`(b) would be false. -/
theorem cor_sym_b_false :
    ¬ ∀ (V α : ℝ) (x : ℕ) (p : ℕ → ℝ), 0 < V → 0 < α → α ≤ 1 / 2 → 1 ≤ x →
      IsSymEq V α x p → 0 < pay₁ V α x p p := by
  intro h
  have h1 := h 2 (1 / 2) 1 (pureAt 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
    cor_sym_b_counterexample.1
  rw [cor_sym_b_counterexample.2] at h1
  exact lt_irrefl 0 h1

/-! ### Part (c) -/

/-- Part (c) for every `αV < x`. -/
theorem cor_sym_c_general (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    (∀ t, x - k V α ≤ t → t ≤ x - 1 → p t = 0) ∧ Q x p (x - k V α) = p x ∧ 0 < p x ∧
      p x / Q x p (x - k V α) = 1 := by
  have hmx := m_add hV hα0 hb
  have hpe := (isSymEq_iff_eq_pSym hV hα0 hα1).mp hp
  subst hpe
  have hxk : x - k V α = m V α x + 1 := by omega
  have hpx := pSym_x hV hα0 hb
  have hpos := P_pos hV hα0 hα1 (x := x) (m V α x + 1)
  have hQ : Q x (pSym V α x) (x - k V α) = pSym V α x x := by
    rw [hxk, Q_high hV hα0 hb le_rfl (by omega), hpx]
  refine ⟨fun t h2 h3 => pSym_of_gt hb (by omega) (by omega), hQ, hpx ▸ hpos, ?_⟩
  rw [hQ, hpx, div_self hpos.ne']

/-- **Corollary `cor:sym`(c).** If `1 ≤ αV < x`, no player quits at the times `x - k, …, x - 1`,
and a player who is still in at time `x - k` stays to the horizon: `Q_{x-k} = p_x > 0`, so the
probability `p_x / Q_{x-k}` of staying to the horizon, given that the player is still in at `x - k`,
is 1. -/
theorem cor_sym_c (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (_hx : 1 ≤ x)
    (_h1 : 1 ≤ α * V) (hb : α * V < x) {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    (∀ t, x - k V α ≤ t → t ≤ x - 1 → p t = 0) ∧ Q x p (x - k V α) = p x ∧ 0 < p x ∧
      p x / Q x p (x - k V α) = 1 :=
  cor_sym_c_general hV hα0 hα1 hb hp

/-- If `1 ≤ αV`, then `k ≥ 1`, so the times `x - k, …, x - 1` of part (c) exist. -/
theorem one_le_k (h1 : 1 ≤ α * V) : 1 ≤ k V α := Nat.le_floor (by exact_mod_cast h1)

end War.SymCor
