import KuhnLean.KNGaps.NewmanValue
import KuhnLean.KNGaps.NewmanPeriodCheck
import KuhnLean.KNGaps.NewmanContEq

/-!
# Newman's poker: Theorem `thm:period` in value form

`KNGaps.NewmanPeriod.thm_period_general` and `KNGaps.NewmanPeriodCheck.thm_period_small` define
`κ_b(n) = Tval n b - n(n-1)V_b` with `Tval n b` the least value of `W_{n,b}` on `[0, 3n]`, the upper
value of Theorem `thm:value`.  By `KNGaps.NewmanValue.isTotalValue_iff` this least value is the
total value of the game, so here the statements are restated with the value of the game:

* `Vval n b`, the value per deal, `n(n-1) Vval n b` being the total value (`Vval_isValue`; every
  total value equals it, `eq_Vval`); `kappaV b n = n(n-1)(V(n,b) - V_b)` (`kappaV_eq`).
* `thm_period_value`, `thm_period_small_value`: Theorem `thm:period` for `kappaV`.
* `period_certificate`, `zeros_certificate`, `small_certificate`: the same statements for any
  numbers `v` that are total values in the certificate sense (`IsTotalValue`), without `Vval`.
* `aC_eq_cont`: `V_b = aC b = 1 - u_b` is the value `1 - u_b` of the continuous game of
  `KNGaps.NewmanContEq.thm_cont`.
-/

namespace KNGaps.NewmanValuePeriod

open Finset Newman KNGaps.NewmanValue KNGaps.NewmanPeriod KNGaps.NewmanPeriodCheck

variable {n b : ℕ}

/-- For `b ≥ 1`, the least value `Tval n b` of `W_{n,b}` on `[0, 3n]` is the total value. -/
lemma isTotalValue_Tval (hb : 1 ≤ b) (n : ℕ) : IsTotalValue n b (Tval n b) :=
  (isTotalValue_iff hb _).2 (Tval_isLeast n b)

lemma Tval_eq_of_isTotalValue (hb : 1 ≤ b) {v : ℚ} (hv : IsTotalValue n b v) : Tval n b = v :=
  (isTotalValue_Tval hb n).unique hv

/-- `V(n,b)`, the value of the game per deal: the total value divided by the number `n(n-1)` of
deals. -/
noncomputable def Vval (n b : ℕ) : ℚ := Tval n b / ((n : ℚ) * (n - 1))

lemma total_Vval (hn : 2 ≤ n) : (n : ℚ) * (n - 1) * Vval n b = Tval n b := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have : (n : ℚ) * (n - 1) ≠ 0 := by nlinarith
  unfold Vval; rw [mul_div_cancel₀ _ this]

/-- `V(n,b)` is the value of the game per deal (`n ≥ 2`, `b ≥ 1`): the first player has a
strategy that wins at least `n(n-1)V(n,b)` against every strategy of the second player, summed
over the deals, and the second player has one that concedes at most that much. -/
theorem Vval_isValue (hb : 1 ≤ b) (hn : 2 ≤ n) :
    IsTotalValue n b ((n : ℚ) * (n - 1) * Vval n b) := by
  rw [total_Vval hn]; exact isTotalValue_Tval hb n

/-- Every total value is `n(n-1)V(n,b)`. -/
lemma eq_Vval (hb : 1 ≤ b) (hn : 2 ≤ n) {v : ℚ} (hv : IsTotalValue n b v) :
    v = (n : ℚ) * (n - 1) * Vval n b := by
  rw [total_Vval hn]; exact (Tval_eq_of_isTotalValue hb hv).symm

/-- `κ_b(n) = n(n-1)(V(n,b) - V_b)`, with `V(n,b)` the value of the game with `n` cards and
`V_b = aC b = 1 - u_b`. -/
noncomputable def kappaV (b n : ℕ) : ℚ := (n : ℚ) * (n - 1) * (Vval n b - aC b)

lemma kappaV_eq (hn : 2 ≤ n) : kappaV b n = kappa b n := by
  unfold kappaV kappa; rw [mul_sub, total_Vval hn]

/-- `V_b = aC b` is the value of the continuous game with the bets `1, …, b`
(`KNGaps.NewmanContEq.thm_cont`, value `1 - u_b`). -/
lemma aC_eq_cont (b : ℕ) : ((aC b : ℚ) : ℝ) = 1 - KNGaps.NewmanContNum.u (b : ℕ∞) := by
  unfold aC Newman.u uInv KNGaps.NewmanContNum.u
  rw [KNGaps.NewmanContNum.invU_coe]
  push_cast
  rw [one_div]

/-- **Theorem `thm:period`**, general part, in value form.  Let `b ≥ 2`.  For every `n ≥ 2` the
game has the value `V(n,b)` per deal, and `κ_b(n) = n(n-1)(V(n,b) - V_b)` satisfies
`κ_b(n + L_b) = κ_b(n)`, and `κ_b(n) = 0` if `n ≡ 0` or `1 (mod L_b)`. -/
theorem thm_period_value (hb : 2 ≤ b) :
    (∀ n, 2 ≤ n → IsTotalValue n b ((n : ℚ) * (n - 1) * Vval n b)) ∧
      (∀ n, 2 ≤ n → kappaV b (n + Lb b) = kappaV b n) ∧
      (∀ n, 2 ≤ n → (n % Lb b = 0 ∨ n % Lb b = 1) → kappaV b n = 0) := by
  obtain ⟨h1, h2⟩ := thm_period_general hb
  refine ⟨fun n hn => Vval_isValue (by omega) hn, fun n hn => ?_, fun n hn h => ?_⟩
  · rw [kappaV_eq hn, kappaV_eq (by omega)]; exact h1 n hn
  · rw [kappaV_eq hn]; exact h2 n hn h

/-- **Theorem `thm:period`** for `b = 2, 3, 4`, in value form: `L_2, L_3, L_4 = 41, 517, 173`,
`κ_b(n) < 0` if `n ≢ 0, 1 (mod L_b)`, and `κ_b(n) = κ_b(n')` whenever `n + n' ≡ 1 (mod L_b)`. -/
theorem thm_period_small_value :
    Lb 2 = 41 ∧ Lb 3 = 517 ∧ Lb 4 = 173 ∧
    ∀ b, (b = 2 ∨ b = 3 ∨ b = 4) →
      (∀ n, 2 ≤ n → n % Lb b ≠ 0 → n % Lb b ≠ 1 → kappaV b n < 0) ∧
      (∀ n n', 2 ≤ n → 2 ≤ n' → (n + n') % Lb b = 1 → kappaV b n = kappaV b n') := by
  obtain ⟨h2, h3, h4, h⟩ := thm_period_small
  refine ⟨h2, h3, h4, fun b hb => ?_⟩
  obtain ⟨hneg, hsym⟩ := h b hb
  refine ⟨fun n hn h0 h1 => ?_, fun n n' hn hn' hs => ?_⟩
  · rw [kappaV_eq hn]; exact hneg n hn h0 h1
  · rw [kappaV_eq hn, kappaV_eq hn']; exact hsym n n' hn hn' hs

/-! ### Certificate forms -/

/-- The period for any total values: if `v` and `v'` are total values of the games with `n` and
`n + L_b` cards, then `v' - (n+L_b)(n+L_b-1)V_b = v - n(n-1)V_b`. -/
theorem period_certificate (hb : 2 ≤ b) {n : ℕ} {v v' : ℚ} (hv : IsTotalValue n b v)
    (hv' : IsTotalValue (n + Lb b) b v') :
    v' - ((n + Lb b : ℕ) : ℚ) * ((n + Lb b : ℕ) - 1) * aC b = v - (n : ℚ) * (n - 1) * aC b := by
  have h := kappa_shift hb n
  unfold kappa at h
  rw [Tval_eq_of_isTotalValue (by omega) hv, Tval_eq_of_isTotalValue (by omega) hv'] at h
  exact h

/-- The zeros for any total value: if `n ≡ 0` or `1 (mod L_b)`, the total value is
`n(n-1)V_b`. -/
theorem zeros_certificate (hb : 2 ≤ b) {n : ℕ} (hn : 2 ≤ n) (h : n % Lb b = 0 ∨ n % Lb b = 1)
    {v : ℚ} (hv : IsTotalValue n b v) : v = (n : ℚ) * (n - 1) * aC b := by
  have h0 := (thm_period_general hb).2 n hn h
  unfold kappa at h0
  rw [Tval_eq_of_isTotalValue (by omega) hv] at h0
  linarith

/-- For `b = 2, 3, 4` and any total values: the total value is less than `n(n-1)V_b` if
`n ≢ 0, 1 (mod L_b)`, and `v - n(n-1)V_b = v' - n'(n'-1)V_b` if `n + n' ≡ 1 (mod L_b)`. -/
theorem small_certificate {b : ℕ} (hb : b = 2 ∨ b = 3 ∨ b = 4) :
    (∀ n, 2 ≤ n → n % Lb b ≠ 0 → n % Lb b ≠ 1 → ∀ v, IsTotalValue n b v →
        v < (n : ℚ) * (n - 1) * aC b) ∧
      (∀ n n', 2 ≤ n → 2 ≤ n' → (n + n') % Lb b = 1 → ∀ v v', IsTotalValue n b v →
        IsTotalValue n' b v' → v - (n : ℚ) * (n - 1) * aC b = v' - (n' : ℚ) * (n' - 1) * aC b) := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨-, -, -, h⟩ := thm_period_small
  obtain ⟨hneg, hsym⟩ := h b hb
  refine ⟨fun n hn h0 h1 v hv => ?_, fun n n' hn hn' hs v v' hv hv' => ?_⟩
  · have := hneg n hn h0 h1
    unfold kappa at this
    rw [Tval_eq_of_isTotalValue hb1 hv] at this
    linarith
  · have := hsym n n' hn hn' hs
    unfold kappa at this
    rw [Tval_eq_of_isTotalValue hb1 hv, Tval_eq_of_isTotalValue hb1 hv'] at this
    exact this

end KNGaps.NewmanValuePeriod
