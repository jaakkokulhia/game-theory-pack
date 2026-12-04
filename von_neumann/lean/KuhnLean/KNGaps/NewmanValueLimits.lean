import KuhnLean.KNGaps.NewmanValuePeriod
import KuhnLean.KNGaps.NewmanLimitsC

/-!
# Newman's poker: Theorem `thm:limits` in value form

`KuhnLean/Newman/Limits.lean`, `KNGaps.NewmanLimits` and `KNGaps.NewmanLimitsC` prove the bounds
of Theorem `thm:limits` as certificates (strategies that guarantee, or hold the other player to,
the bounds).  With the value of the game (`KNGaps.NewmanValue.thm_value`, `IsTotalValue`;
`V(n,b)` is `KNGaps.NewmanValuePeriod.Vval n b`) they become statements about the value:

* `limits_a_certificate`, `thm_limits_a`: (a), `n²V_b - (b+1)n ≤ n(n-1)V(n,b) ≤ n²V_b + b(b+3)/8`,
  and the sharper upper bound `V_b(2n-1)²/4` of `Newman.thm3a_upper`.
* `limits_b_certificate`, `thm_limits_b`: (b), if `(b+1)(b+2) ≥ 6n` then `V(n,b') = V(n,b)` for
  every `b' ≥ b`.
* `VnInf n`, the common value `V(n,b)` for `(b+1)(b+2) ≥ 6n` (`Vval_eq_VnInf`), and the game with
  unlimited bets: `IsTotalValueU n v` says that `v` is its total value, the first player using
  finitely many bets (a strategy of some game with the bets `1, …, B`) and the second player
  having a calling probability for every bet.  `isTotalValueU_iff`: its total values are those of
  the game with any bet limit `b ≥ 1` with `(b+1)(b+2) ≥ 6n`; `VnInf_isValueU`: `VnInf n` is the
  value per deal of the game with unlimited bets.
* `thm_limits_c`, `tendsto_VnInf`: (c), `-6n^{-3/4} ≤ V(n,∞) - V_∞ ≤ (3 + ln n)/(n-1)` for
  `n ≥ 2`, and `V(n,∞) → V_∞` (`VInf`, `= (4π² - 39)/(4π² - 36)` by
  `KNGaps.NewmanLimitsC.VInf_eq`); `VInf_eq_cont`, `VInf_bounds`: `V_∞` is the value `1 - u_∞` of
  the continuous game with unlimited bets, and `0.137538 < V_∞ < 0.137539`.
-/

namespace KNGaps.NewmanValueLimits

open Finset Newman KNGaps.NewmanValue KNGaps.NewmanValuePeriod KNGaps.NewmanPeriod Filter Topology

variable {n b : ℕ}

/-! ### Bounds on a total value from certificates -/

/-- A strategy that guarantees `L` bounds every total value from below. -/
lemma le_of_guarantee {v L : ℚ} (hv : IsTotalValue n b v) {σ : ℕ → ℕ → ℚ} (hσ : IsStrat1 n b σ)
    (h : ∀ γ, IsStrat2 n b γ → L ≤ payoff n b σ γ) : L ≤ v := by
  obtain ⟨-, γ, hγ, hγv⟩ := hv
  exact (h γ hγ).trans (hγv σ hσ)

/-- A strategy that holds the first player to `U` bounds every total value from above. -/
lemma le_of_hold {v U : ℚ} (hv : IsTotalValue n b v) {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ)
    (h : ∀ σ, IsStrat1 n b σ → payoff n b σ γ ≤ U) : v ≤ U := by
  obtain ⟨⟨σ, hσ, hσv⟩, -⟩ := hv
  exact (hσv γ hγ).trans (h σ hσ)

/-! ### (a) -/

/-- **Theorem `thm:limits`(a)** for any total value `v` (`n ≥ 1`, `b ≥ 1`):
`n²V_b - (b+1)n ≤ v ≤ V_b(2n-1)²/4 ≤ n²V_b + b(b+3)/8`. -/
theorem limits_a_certificate (hb : 1 ≤ b) (hn : 1 ≤ n) {v : ℚ} (hv : IsTotalValue n b v) :
    (n : ℚ) ^ 2 * aC b - (b + 1) * n ≤ v ∧ v ≤ aC b * (2 * n - 1) ^ 2 / 4 ∧
      v ≤ n ^ 2 * aC b + b * (b + 3) / 8 := by
  obtain ⟨hσ, hlow⟩ := KNGaps.NewmanLimits.thm3a_lower hb hn
  obtain ⟨γ, hγ, h1, h2⟩ := thm3a_upper hb hn
  exact ⟨le_of_guarantee hv hσ hlow, le_of_hold hv hγ fun σ hσ => (payoff_le_BR γ hσ).trans h1,
    le_of_hold hv hγ fun σ hσ => (payoff_le_BR γ hσ).trans h2⟩

/-- **Theorem `thm:limits`(a)**: for `n ≥ 2` and `b ≥ 1`,
`n²V_b - (b+1)n ≤ n(n-1)V(n,b) ≤ n²V_b + b(b+3)/8`, and also `n(n-1)V(n,b) ≤ V_b(2n-1)²/4`. -/
theorem thm_limits_a (hb : 1 ≤ b) (hn : 2 ≤ n) :
    (n : ℚ) ^ 2 * aC b - (b + 1) * n ≤ n * (n - 1) * Vval n b ∧
      (n : ℚ) * (n - 1) * Vval n b ≤ n ^ 2 * aC b + b * (b + 3) / 8 ∧
      (n : ℚ) * (n - 1) * Vval n b ≤ aC b * (2 * n - 1) ^ 2 / 4 := by
  obtain ⟨h1, h2, h3⟩ := limits_a_certificate hb (by omega) (Vval_isValue hb hn)
  exact ⟨h1, h3, h2⟩

/-! ### (b) -/

lemma Tval_sat (hb : 1 ≤ b) {b' : ℕ} (hbb : b ≤ b') (h6 : 6 * n ≤ (b + 1) * (b + 2)) :
    Tval n b' = Tval n b := by
  have h := Tval_isLeast n b'
  rw [Set.image_congr fun m hm => Wn_sat hb hbb h6 (Set.mem_Icc.1 hm).2] at h
  exact h.unique (Tval_isLeast n b)

/-- **Theorem `thm:limits`(b)**: if `(b+1)(b+2) ≥ 6n`, then `V(n,b') = V(n,b)` for every
`b' ≥ b`. -/
theorem thm_limits_b (hb : 1 ≤ b) {b' : ℕ} (hbb : b ≤ b') (h6 : 6 * n ≤ (b + 1) * (b + 2)) :
    Vval n b' = Vval n b := by
  unfold Vval; rw [Tval_sat hb hbb h6]

/-- **Theorem `thm:limits`(b)** for any total values: if `(b+1)(b+2) ≥ 6n` and `b ≤ b'`, the
total values of the games with the bet limits `b` and `b'` are equal. -/
theorem limits_b_certificate (hb : 1 ≤ b) {b' : ℕ} (hbb : b ≤ b')
    (h6 : 6 * n ≤ (b + 1) * (b + 2)) {v v' : ℚ} (hv : IsTotalValue n b v)
    (hv' : IsTotalValue n b' v') : v' = v := by
  rw [← Tval_eq_of_isTotalValue (by omega) hv', ← Tval_eq_of_isTotalValue hb hv]
  exact Tval_sat hb hbb h6

/-! ### `V(n, ∞)` and the game with unlimited bets -/

/-- `V(n,∞)`: the value per deal for the bet limit `3n + 1`, which satisfies
`(b+1)(b+2) ≥ 6n`. -/
noncomputable def VnInf (n : ℕ) : ℚ := Vval n (3 * n + 1)

lemma sat_bound (n : ℕ) : 6 * n ≤ (3 * n + 1 + 1) * (3 * n + 1 + 2) := by nlinarith

/-- `V(n,b) = V(n,∞)` for every `b ≥ 1` with `(b+1)(b+2) ≥ 6n`. -/
theorem Vval_eq_VnInf (hb : 1 ≤ b) (h6 : 6 * n ≤ (b + 1) * (b + 2)) : Vval n b = VnInf n := by
  unfold VnInf
  rcases le_total b (3 * n + 1) with h | h
  · exact (thm_limits_b hb h h6).symm
  · exact thm_limits_b (by omega) h (sat_bound n)

/-- A strategy of the second player in the game with unlimited bets: a calling probability for
every bet `s ≥ 1` and every card. -/
def IsStrat2U (n : ℕ) (γ : ℕ → ℕ → ℚ) : Prop :=
  ∀ s, 1 ≤ s → ∀ j ∈ Icc 1 n, 0 ≤ γ s j ∧ γ s j ≤ 1

lemma IsStrat2U.strat2 {γ : ℕ → ℕ → ℚ} (h : IsStrat2U n γ) (b : ℕ) : IsStrat2 n b γ :=
  fun s hs j hj => h s (mem_Icc.1 hs).1 j hj

/-- `v` is the total value of the game with unlimited bets: the first player has a strategy that
uses only the bets up to some `B` and wins at least `v` against every strategy of the second
player, summed over the deals, and the second player has a strategy that concedes at most `v`
against every strategy of the first player that uses finitely many bets. -/
def IsTotalValueU (n : ℕ) (v : ℚ) : Prop :=
  (∃ B σ, IsStrat1 n B σ ∧ ∀ γ, IsStrat2U n γ → v ≤ payoff n B σ γ) ∧
    ∃ γ, IsStrat2U n γ ∧ ∀ B σ, IsStrat1 n B σ → payoff n B σ γ ≤ v

lemma IsTotalValueU.unique {v v' : ℚ} (h : IsTotalValueU n v) (h' : IsTotalValueU n v') :
    v = v' := by
  obtain ⟨⟨B, σ, hσ, hσv⟩, γ, hγ, hγv⟩ := h
  obtain ⟨⟨B', σ', hσ', hσv'⟩, γ', hγ', hγv'⟩ := h'
  exact le_antisymm ((hσv γ' hγ').trans (hγv' B σ hσ)) ((hσv' γ hγ).trans (hγv B' σ' hσ'))

/-- For a bet limit `b ≥ 1` with `(b+1)(b+2) ≥ 6n`, the least value of `W_{n,b}` is the total
value of the game with unlimited bets: the first player's optimal strategy `sigOpt` of
`thm_value` uses the bets up to `b`, and `gamM n m₀`, defined for every bet, concedes at most
`W_{n,b}(m₀)` whatever bets the first player uses. -/
theorem isTotalValueU_Tval (hb : 1 ≤ b) (h6 : 6 * n ≤ (b + 1) * (b + 2)) :
    IsTotalValueU n (Tval n b) := by
  obtain ⟨m₀, hm₀, hmin, hσ, hguar, -, -⟩ := thm_value (n := n) hb
  have hT : Wn n b m₀ = Tval n b := hmin.unique (Tval_isLeast n b)
  refine ⟨⟨b, sigOpt n b m₀, hσ, fun γ hγ => ?_⟩, gamM n m₀,
    fun s hs j hj => gamM_strat (n := n) (b := s) m₀ s (mem_Icc.2 ⟨hs, le_rfl⟩) j hj,
    fun B σ hσB => ?_⟩
  · rw [← hT]; exact hguar γ (hγ.strat2 b)
  · rw [← KNGaps.NewmanLimitsC.payoff_extend (le_max_left B b) σ (gamM n m₀)]
    refine (payoff_le_BR _ (KNGaps.NewmanLimitsC.extend_strat (le_max_left B b) hσB)).trans
      (le_of_eq ?_)
    rw [BR_gamM (by omega) hm₀.1 hm₀.2, Wn_sat hb (le_max_right B b) h6 hm₀.2, hT]

/-- The total values of the game with unlimited bets are those of the game with the bet limit
`b`, for every `b ≥ 1` with `(b+1)(b+2) ≥ 6n`. -/
theorem isTotalValueU_iff (hb : 1 ≤ b) (h6 : 6 * n ≤ (b + 1) * (b + 2)) (v : ℚ) :
    IsTotalValueU n v ↔ IsTotalValue n b v := by
  constructor
  · intro h; rw [← (isTotalValueU_Tval hb h6).unique h]; exact isTotalValue_Tval hb n
  · intro h; rw [← Tval_eq_of_isTotalValue hb h]; exact isTotalValueU_Tval hb h6

/-- `V(n,∞)` is the value per deal of the game with unlimited bets (`n ≥ 2`). -/
theorem VnInf_isValueU (hn : 2 ≤ n) : IsTotalValueU n ((n : ℚ) * (n - 1) * VnInf n) := by
  unfold VnInf
  rw [isTotalValueU_iff (by omega) (sat_bound n)]
  exact Vval_isValue (by omega) hn

/-! ### (c) -/

/-- **Theorem `thm:limits`(c)**: for `n ≥ 2`,
`-6n^{-3/4} ≤ V(n,∞) - V_∞ ≤ (3 + ln n)/(n-1)`. -/
theorem thm_limits_c (hn : 2 ≤ n) :
    -6 * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ (VnInf n : ℝ) - KNGaps.NewmanLimitsC.VInf ∧
      (VnInf n : ℝ) - KNGaps.NewmanLimitsC.VInf ≤ (3 + Real.log n) / (n - 1) := by
  have h6 := sat_bound n
  have hv := Vval_isValue (n := n) (b := 3 * n + 1) (by omega) hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (0 : ℝ) < n * (n - 1) := by nlinarith
  obtain ⟨σ, hσ, hlow⟩ := KNGaps.NewmanLimitsC.thm3c_lower hn h6
  obtain ⟨γ, hγ, hup⟩ := KNGaps.NewmanLimitsC.thm3c_upper (b := 3 * n + 1) (by omega) hn
  obtain ⟨⟨σ₀, hσ₀, hσ₀v⟩, γ₀, hγ₀, hγ₀v⟩ := hv
  have L : (n : ℝ) * (n - 1) * (KNGaps.NewmanLimitsC.VInf - 6 * (n : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      (n : ℝ) * (n - 1) * (VnInf n : ℝ) := by
    have h1 := hlow γ₀ hγ₀
    have h2 : ((payoff n (3 * n + 1) σ γ₀ : ℚ) : ℝ) ≤
        (((n : ℚ) * (n - 1) * Vval n (3 * n + 1) : ℚ) : ℝ) := by
      exact_mod_cast hγ₀v σ hσ
    unfold VnInf; push_cast at h2 ⊢; linarith
  have U : (n : ℝ) * (n - 1) * (VnInf n : ℝ) ≤
      n * (n - 1) * (KNGaps.NewmanLimitsC.VInf + (3 + Real.log n) / (n - 1)) := by
    have h1 := (hup σ₀ hσ₀).2
    have h2 : (((n : ℚ) * (n - 1) * Vval n (3 * n + 1) : ℚ) : ℝ) ≤
        ((payoff n (3 * n + 1) σ₀ γ : ℚ) : ℝ) := by
      exact_mod_cast hσ₀v γ hγ
    unfold VnInf; push_cast at h2 ⊢; linarith
  constructor
  · have := le_of_mul_le_mul_left L hnn; linarith
  · have := le_of_mul_le_mul_left U hnn; linarith

/-- **Theorem `thm:limits`(c)**, the limit: `V(n,∞) → V_∞`. -/
theorem tendsto_VnInf :
    Tendsto (fun n : ℕ => (VnInf n : ℝ)) atTop (𝓝 KNGaps.NewmanLimitsC.VInf) := by
  set V := KNGaps.NewmanLimitsC.VInf
  have hlo : Tendsto (fun n : ℕ => V + -6 * (n : ℝ) ^ (-(3 : ℝ) / 4)) atTop (𝓝 V) := by
    have e : (-(3 : ℝ) / 4) = -(3 / 4) := by ring
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ) / 4)) atTop (𝓝 0) := by
      rw [e]
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop
    simpa using (h0.const_mul (-6)).const_add V
  have hhi : Tendsto (fun n : ℕ => V + (3 + Real.log n) / (n - 1)) atTop (𝓝 V) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + -1)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => 3 / (1 * x + -1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ (-1) (Filter.Tendsto.const_mul_atTop one_pos tendsto_id)
    have h3 := ((h2.add h1).comp tendsto_natCast_atTop_atTop).const_add V
    refine h3.congr' (Eventually.of_forall fun n => ?_) |>.trans ?_
    · simp only [Function.comp, pow_one, one_mul]
      rw [← sub_eq_add_neg, ← add_div]
    · simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := (thm_limits_c hn).1; linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := (thm_limits_c hn).2; linarith

/-- `V_∞` (`KNGaps.NewmanLimitsC.VInf`) is the value `1 - u_∞` of the continuous game with the bets
`1, 2, …` (`KNGaps.NewmanContEq.thm_cont` for `b = ∞`). -/
theorem VInf_eq_cont : KNGaps.NewmanLimitsC.VInf = 1 - KNGaps.NewmanContNum.u ⊤ := by
  rw [KNGaps.NewmanLimitsC.VInf_eq, KNGaps.NewmanContNum.V_top]

/-- `V_∞ ≈ 0.1375`: `0.137538 < V_∞ < 0.137539`. -/
theorem VInf_bounds :
    0.137538 < KNGaps.NewmanLimitsC.VInf ∧ KNGaps.NewmanLimitsC.VInf < 0.137539 := by
  rw [VInf_eq_cont]; exact KNGaps.NewmanContNum.V_top_bounds

end KNGaps.NewmanValueLimits
