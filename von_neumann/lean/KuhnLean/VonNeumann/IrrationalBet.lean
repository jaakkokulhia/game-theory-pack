import KuhnLean.VonNeumann.Equilibria

/-!
# Theorem 1(b) for an irrational bet

For an irrational bet `b > 0` only the first condition remains: the game with `n ≥ 2` cards has an
equilibrium in pure strategies if and only if `n ≤ 2 + b/2`.  Indeed, by
`hasPureEquilibrium_iff` (over the ordered field `ℝ`) any other pure equilibrium needs whole
numbers `p ≥ 1` and `t` with `(b+2)p = bt`; then `t ≠ p` and `b = 2p/(t-p)` is rational.
-/

namespace VonNeumann

/-- If `(b+2)p = bt` for whole numbers `p ≥ 1` and `t`, then `b = 2p/(t-p)` is rational. -/
lemma not_irrational_of_eq {b : ℝ} {p t : ℕ} (hp : 1 ≤ p) (hpt : (b + 2) * p = b * t) :
    ¬ Irrational b := by
  intro hirr
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have htp : (t : ℝ) - p ≠ 0 := by
    intro h
    have ht : (t : ℝ) = p := by linarith
    rw [ht] at hpt
    have : (2 : ℝ) * p = 0 := by linear_combination hpt
    linarith
  apply hirr.ne_rat ((2 * p : ℚ) / ((t : ℚ) - p))
  push_cast
  rw [eq_div_iff htp]
  linear_combination -hpt

/-- **Theorem 1(b) for an irrational bet**: if `b > 0` is irrational and `n ≥ 2`, the game has
an equilibrium in pure strategies if and only if `n ≤ 2 + b/2`. -/
theorem theorem1b_irrational (b : ℝ) (n : ℕ) (hirr : Irrational b) (hb : 0 < b) (hn : 2 ≤ n) :
    HasPureEquilibrium n b ↔ (n : ℝ) ≤ 2 + b / 2 := by
  rw [hasPureEquilibrium_iff hb hn]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨p, t, C, hp, hpt, -⟩
  exact not_irrational_of_eq hp hpt hirr

end VonNeumann
