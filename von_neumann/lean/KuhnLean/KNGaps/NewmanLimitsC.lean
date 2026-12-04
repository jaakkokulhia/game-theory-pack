import KuhnLean.KNGaps.NewmanLimits

/-!
# Newman's poker: Theorem `thm:limits`(c)

`V_∞` (`VInf`) is defined as `1 - u_∞` with `1/u_∞ = 10/9 + 4 ∑_{s ≥ 1} ((s+2)(s+3))⁻²`, the case
`b = ∞` of the definition of `u_b` in Theorem `thm:cont` (`uInvInf`, a convergent series in `ℝ`);
`VInf_eq` shows `V_∞ = (4π² - 39)/(4π² - 36)`.  `V_b ≤ V_∞` and
`V_∞ - V_β ≤ 4/(3(β+1)³)` (`aC_le_VInf`, `VInf_sub_le`).

`V(n, ∞)` is the value with unlimited bets, which by Theorem `thm:limits`(b) is the value for every
bet limit `b` with `(b+1)(b+2) ≥ 6n`.  Both bounds are certificates, in the form "the second player
can hold the first player to" and "the first player can guarantee", summed over the deals:

* `thm3c_upper`: for every `b ≥ 1` and `n ≥ 2` the second player can hold the first to
  `V_∞(n(n-1) + 1/4) ≤ n(n-1)(V_∞ + (3 + ln n)/(n-1))` (sharper than the paper's bound);
* `thm3c_lower`: for `n ≥ 2` and every `b` with `(b+1)(b+2) ≥ 6n`, the first player can guarantee
  `n(n-1)(V_∞ - 6n^{-3/4})`, by the binned strategy of `thm3a_lower` with the bets up to
  `β = ⌈n^{1/4}⌉ - 1`.
-/

namespace KNGaps.NewmanLimitsC

open Finset Newman KNGaps.NewmanLimits Real

/-! ### `u_∞` and `V_∞` -/

/-- The terms `((s+3)(s+4))⁻²`, `s ≥ 0`: the series of `1/u_b` from its second term on. -/
noncomputable def g (s : ℕ) : ℝ := 1 / (((s : ℝ) + 3) ^ 2 * ((s : ℝ) + 4) ^ 2)

lemma g_nonneg (s : ℕ) : 0 ≤ g s := by unfold g; positivity

lemma g_le (s : ℕ) : g s ≤ (1 / ((s : ℝ) + 3) ^ 3 - 1 / ((s : ℝ) + 4) ^ 3) / 3 := by
  unfold g
  have ha : (0 : ℝ) < s + 3 := by positivity
  have e : (1 / ((s : ℝ) + 3) ^ 3 - 1 / ((s : ℝ) + 4) ^ 3) / 3 -
      1 / (((s : ℝ) + 3) ^ 2 * ((s : ℝ) + 4) ^ 2) =
      1 / (3 * ((s : ℝ) + 3) ^ 3 * ((s : ℝ) + 4) ^ 3) := by
    field_simp; ring
  have : 0 < 1 / (3 * ((s : ℝ) + 3) ^ 3 * ((s : ℝ) + 4) ^ 3) := by positivity
  linarith

lemma sum_g_le (k N : ℕ) : ∑ i ∈ range N, g (i + k) ≤ 1 / (3 * ((k : ℝ) + 3) ^ 3) := by
  have h : ∀ N : ℕ, ∑ i ∈ range N, g (i + k) ≤
      1 / (3 * ((k : ℝ) + 3) ^ 3) - 1 / (3 * ((k : ℝ) + N + 3) ^ 3) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have := g_le (N + k)
      push_cast at this ⊢
      have e1 : (1 / ((N : ℝ) + k + 3) ^ 3 - 1 / ((N : ℝ) + k + 4) ^ 3) / 3 =
          1 / (3 * ((k : ℝ) + N + 3) ^ 3) - 1 / (3 * ((k : ℝ) + (N + 1) + 3) ^ 3) := by
        field_simp; ring
      linarith
  have := h N
  have : 0 ≤ 1 / (3 * ((k : ℝ) + N + 3) ^ 3) := by positivity
  linarith

lemma g_summable : Summable g :=
  summable_of_sum_range_le g_nonneg (fun N => by simpa using sum_g_le 0 N)

lemma tail_le (k : ℕ) : ∑' i, g (i + k) ≤ 1 / (3 * ((k : ℝ) + 3) ^ 3) :=
  Real.tsum_le_of_sum_range_le (fun _ => g_nonneg _) (sum_g_le k)

/-- `1/u_∞ = 10/9 + 4 ∑_{s ≥ 1} ((s+2)(s+3))⁻²`. -/
noncomputable def uInvInf : ℝ := 10 / 9 + 4 * ∑' s, g s

/-- `V_∞ = 1 - u_∞`. -/
noncomputable def VInf : ℝ := 1 - 1 / uInvInf

lemma uInv_cast (b : ℕ) : (uInv b : ℝ) = 10 / 9 + 4 * ∑ i ∈ range (b - 1), g i := by
  unfold uInv
  rw [sum_Ico_eq_sum_range]
  push_cast
  congr 2
  refine sum_congr rfl fun i _ => ?_
  unfold g; ring_nf

lemma uInvInf_sub (b : ℕ) :
    uInvInf - (uInv b : ℝ) = 4 * ∑' i, g (i + (b - 1)) := by
  rw [uInv_cast b, uInvInf, ← g_summable.sum_add_tsum_nat_add (b - 1)]
  ring

lemma uInv_le_uInvInf (b : ℕ) : (uInv b : ℝ) ≤ uInvInf := by
  have := uInvInf_sub b
  have : 0 ≤ ∑' i, g (i + (b - 1)) := tsum_nonneg fun i => g_nonneg _
  linarith

lemma one_le_uInv_real (b : ℕ) : (1 : ℝ) ≤ uInv b := by exact_mod_cast one_le_uInv b

lemma aC_real (b : ℕ) : (aC b : ℝ) = 1 - 1 / (uInv b : ℝ) := by
  unfold aC u; push_cast; ring

/-- `V_b ≤ V_∞`. -/
lemma aC_le_VInf (b : ℕ) : (aC b : ℝ) ≤ VInf := by
  rw [aC_real, VInf]
  have h1 := one_le_uInv_real b
  have h2 := uInv_le_uInvInf b
  have : 1 / uInvInf ≤ 1 / (uInv b : ℝ) := one_div_le_one_div_of_le (by linarith) h2
  linarith

lemma VInf_lt_one : VInf < 1 := by
  have h1 := one_le_uInv_real 1
  have h2 := uInv_le_uInvInf 1
  unfold VInf
  have : 0 < 1 / uInvInf := by apply div_pos one_pos; linarith
  linarith

/-- `V_∞ - V_β ≤ 4/(3(β+1)³)`. -/
lemma VInf_sub_le {β : ℕ} (hβ : 1 ≤ β) : VInf - (aC β : ℝ) ≤ 4 / (3 * ((β : ℝ) + 1) ^ 3) := by
  rw [aC_real, VInf]
  have h1 := one_le_uInv_real β
  have h2 := uInv_le_uInvInf β
  have hs := uInvInf_sub β
  have ht := tail_le (β - 1)
  have hc : ((β - 1 : ℕ) : ℝ) = β - 1 := by rw [Nat.cast_sub hβ]; simp
  rw [hc] at ht
  have hI : uInvInf ≠ 0 := (by linarith : (0 : ℝ) < uInvInf).ne'
  have hU : (uInv β : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < uInv β).ne'
  have e : 1 - 1 / uInvInf - (1 - 1 / (uInv β : ℝ)) =
      (uInvInf - uInv β) / ((uInv β : ℝ) * uInvInf) := by
    field_simp; ring
  rw [e]
  have hprod : 1 ≤ (uInv β : ℝ) * uInvInf := by nlinarith
  have hd : 0 ≤ uInvInf - (uInv β : ℝ) := by linarith
  calc (uInvInf - uInv β) / ((uInv β : ℝ) * uInvInf) ≤ uInvInf - uInv β :=
        div_le_self hd hprod
    _ = 4 * ∑' i, g (i + (β - 1)) := hs
    _ ≤ 4 * (1 / (3 * ((β : ℝ) - 1 + 3) ^ 3)) := by linarith
    _ ≤ 4 / (3 * ((β : ℝ) + 1) ^ 3) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (0 : ℝ) ≤ β := Nat.cast_nonneg β
        have : ((β : ℝ) + 1) ^ 3 ≤ ((β : ℝ) - 1 + 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        linarith

/-! ### The upper bound -/

/-- **Theorem `thm:limits`(c), upper bound**: for every bet limit `b ≥ 1` and `n ≥ 2`, the second
player can hold the first player to `V_∞(n(n-1) + 1/4) ≤ n(n-1)(V_∞ + (3 + ln n)/(n-1))`, summed
over the deals. -/
theorem thm3c_upper {n b : ℕ} (hb : 1 ≤ b) (hn : 2 ≤ n) :
    ∃ γ, IsStrat2 n b γ ∧ ∀ σ, IsStrat1 n b σ →
      (payoff n b σ γ : ℝ) ≤ VInf * (n * (n - 1) + 1 / 4) ∧
      (payoff n b σ γ : ℝ) ≤ n * (n - 1) * (VInf + (3 + Real.log n) / (n - 1)) := by
  obtain ⟨γ, hγ, hup, -⟩ := thm3a_upper hb (by omega : 1 ≤ n)
  refine ⟨γ, hγ, fun σ hσ => ?_⟩
  have h1 : (payoff n b σ γ : ℝ) ≤ (aC b : ℝ) * (2 * n - 1) ^ 2 / 4 := by
    exact_mod_cast (payoff_le_BR γ hσ).trans hup
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n * (n - 1) + 1 / 4 := by nlinarith
  have ha := aC_le_VInf b
  have h2 : (payoff n b σ γ : ℝ) ≤ VInf * (n * (n - 1) + 1 / 4) := by
    have e : (aC b : ℝ) * (2 * n - 1) ^ 2 / 4 = (aC b : ℝ) * (n * (n - 1) + 1 / 4) := by ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ha hpos)
  refine ⟨h2, h2.trans ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hV := VInf_lt_one
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have e : (n : ℝ) * (n - 1) * (VInf + (3 + Real.log n) / (n - 1)) =
      VInf * (n * (n - 1)) + n * (3 + Real.log n) := by
    field_simp
  rw [e]
  have hV0 : VInf ≤ 4 * (n * (3 + Real.log n)) := by nlinarith
  nlinarith

/-! ### The lower bound -/

/-- A strategy using only the bets up to `β`, as a strategy with the bets up to `b ≥ β`. -/
def extend (β : ℕ) (σ : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ := fun c o => if o ≤ β then σ c o else 0

lemma extend_strat {n β b : ℕ} (hβb : β ≤ b) {σ : ℕ → ℕ → ℚ} (hσ : IsStrat1 n β σ) :
    IsStrat1 n b (extend β σ) := by
  intro c hc
  refine ⟨fun o _ => ?_, ?_⟩
  · unfold extend; split_ifs with h
    · exact (hσ c hc).1 o (mem_range.2 (by omega))
    · exact le_rfl
  · rw [← sum_subset (show range (β + 1) ⊆ range (b + 1) from fun o ho => by
      simp only [mem_range] at ho ⊢; omega)
      (fun o _ ho => by unfold extend; rw [ite_F (by simp at ho; omega)])]
    rw [← (hσ c hc).2]
    exact sum_congr rfl fun o ho => by unfold extend; rw [ite_T (by simp at ho; omega)]

lemma payoff_extend {n β b : ℕ} (hβb : β ≤ b) (σ γ : ℕ → ℕ → ℚ) :
    payoff n b (extend β σ) γ = payoff n β σ γ := by
  unfold payoff
  refine sum_congr rfl fun c _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · rw [← sum_subset (show range (β + 1) ⊆ range (b + 1) from fun o ho => by
      simp only [mem_range] at ho ⊢; omega)
      (fun o _ ho => by unfold extend; rw [ite_F (by simp at ho; omega), zero_mul])]
    exact sum_congr rfl fun o ho => by unfold extend; rw [ite_T (by simp at ho; omega)]

lemma rpow_quarter_pow {n : ℕ} : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- **Theorem `thm:limits`(c), lower bound**: for `n ≥ 2` and every bet limit `b` with
`(b+1)(b+2) ≥ 6n` (so that the value is `V(n, ∞)`), the first player can guarantee
`n(n-1)(V_∞ - 6n^{-3/4})`, summed over the deals. -/
theorem thm3c_lower {n b : ℕ} (hn : 2 ≤ n) (h6 : 6 * n ≤ (b + 1) * (b + 2)) :
    ∃ σ, IsStrat1 n b σ ∧ ∀ γ, IsStrat2 n b γ →
      (n : ℝ) * (n - 1) * (VInf - 6 * (n : ℝ) ^ (-(3 : ℝ) / 4)) ≤ payoff n b σ γ := by
  set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with hx
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx4 : x ^ 4 = n := rpow_quarter_pow
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hx1 : 1 < x := by
    by_contra h
    push Not at h
    have : x ^ 4 ≤ 1 := pow_le_one₀ hx0 h
    linarith
  set β := ⌈x⌉₊ - 1 with hβ
  have hc1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hc2' : 2 ≤ ⌈x⌉₊ := by
    have : (1 : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hx1 hc1
    exact_mod_cast this
  have hβ1 : 1 ≤ β := by omega
  have hβc : (β : ℝ) + 1 = ⌈x⌉₊ := by rw [hβ, Nat.cast_sub (by omega)]; simp
  -- `β ≤ b`
  have hβb : β ≤ b := by
    by_contra h
    push Not at h
    have hβx : (β : ℝ) < x := by linarith
    have hβ4 : (β : ℝ) ^ 4 < n := by
      rw [← hx4]; exact pow_lt_pow_left₀ hβx (Nat.cast_nonneg β) (by norm_num)
    have h6' : (6 : ℝ) * n ≤ ((b : ℝ) + 1) * ((b : ℝ) + 2) := by exact_mod_cast h6
    have hbb : (b : ℝ) + 1 ≤ β := by exact_mod_cast h
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hβ1' : (1 : ℝ) ≤ β := by exact_mod_cast hβ1
    have k1 : ((b : ℝ) + 1) * ((b : ℝ) + 2) ≤ (β : ℝ) * ((β : ℝ) + 1) :=
      mul_le_mul hbb (by linarith) (by positivity) (by positivity)
    have k2 : (β : ℝ) * ((β : ℝ) + 1) ≤ 2 * (β : ℝ) ^ 4 := by
      have : (β : ℝ) + 1 ≤ 2 * (β : ℝ) ^ 3 := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨hσ, hlow⟩ := thm3a_lower (n := n) hβ1 (by omega)
  refine ⟨extend β (sigBin n β), extend_strat hβb hσ, fun γ hγ => ?_⟩
  have hγ' : IsStrat2 n β γ := fun s hs j hj =>
    hγ s (mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hβb⟩) j hj
  rw [payoff_extend hβb]
  have hl := hlow γ hγ'
  have hl' : (n : ℝ) ^ 2 * (aC β : ℝ) - ((β : ℝ) + 1) * n ≤ payoff n β (sigBin n β) γ := by
    exact_mod_cast hl
  refine le_trans ?_ hl'
  -- the arithmetic
  have hneg : (n : ℝ) ^ (-(3 : ℝ) / 4) = 1 / x ^ 3 := by
    rw [show (-(3 : ℝ) / 4) = -((1 / 4) * ((3 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
      hx]
    norm_num
  rw [hneg]
  have hVβ := VInf_sub_le hβ1
  have ha0 : (0 : ℝ) ≤ aC β := by exact_mod_cast aC_nonneg β
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (β : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hB] at hl' hVβ ⊢
  have hBx : x ≤ B := by rw [hB, hβc]; exact hc1
  have hBx' : B < x + 1 := by rw [hB, hβc]; exact hc2
  have hx3 : 0 < x ^ 3 := by positivity
  have hB3 : x ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hx0 hBx 3
  have hfrac : 4 / (3 * B ^ 3) ≤ 4 / (3 * x ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  -- `n(n-1)(4/(3x³)) + (x+1)n ≤ 6n(n-1)/x³`
  have key : (x + 1) * x ^ 3 ≤ 14 / 3 * (x ^ 4 - 1) := by nlinarith
  have hn1 : (0 : ℝ) ≤ n - 1 := by linarith
  have hnn : (0 : ℝ) ≤ n * (n - 1) := by positivity
  have k2 : B ≤ 14 / 3 * (n - 1) / x ^ 3 := by
    rw [le_div_iff₀ hx3, ← hx4]; nlinarith
  have k3 : (n : ℝ) * (n - 1) * (VInf - 6 * (1 / x ^ 3)) ≤
      n * (n - 1) * (aC β : ℝ) - B * n := by
    have e1 : VInf ≤ (aC β : ℝ) + 4 / (3 * x ^ 3) := by linarith
    have e2 : (n : ℝ) * (n - 1) * (VInf - 6 * (1 / x ^ 3)) ≤
        n * (n - 1) * ((aC β : ℝ) + 4 / (3 * x ^ 3) - 6 * (1 / x ^ 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    have e3 : (n : ℝ) * (n - 1) * ((aC β : ℝ) + 4 / (3 * x ^ 3) - 6 * (1 / x ^ 3)) =
        n * (n - 1) * (aC β : ℝ) - n * (14 / 3 * (n - 1) / x ^ 3) := by
      field_simp; ring
    have e4 : B * n ≤ n * (14 / 3 * (n - 1) / x ^ 3) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left k2 (by linarith)
    linarith
  have k4 : (n : ℝ) * (n - 1) * (aC β : ℝ) ≤ n ^ 2 * (aC β : ℝ) := by
    have : (n : ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this ha0
  linarith

/-! ### The closed form of `V_∞` -/

lemma hasSum_shift_sq (k : ℕ) :
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + k) ^ 2) (π ^ 2 / 6 - ∑ i ∈ range k, 1 / (i : ℝ) ^ 2) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) k).2 hasSum_zeta_two
  convert h using 2 with s
  push_cast; ring

lemma hasSum_tele :
    HasSum (fun s : ℕ => 1 / ((s : ℝ) + 3) - 1 / ((s : ℝ) + 4)) (1 / 3) := by
  have hnn : ∀ s : ℕ, 0 ≤ 1 / ((s : ℝ) + 3) - 1 / ((s : ℝ) + 4) := fun s => by
    rw [sub_nonneg]; apply one_div_le_one_div_of_le (by positivity); linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ s ∈ range N, (1 / ((s : ℝ) + 3) - 1 / ((s : ℝ) + 4)) =
      1 / 3 - 1 / ((N : ℝ) + 3) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  simp_rw [hpart]
  have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 3)) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    refine this.congr fun N => ?_
    simp only [Function.comp]; push_cast; ring
  simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub h0

/-- `∑_{s ≥ 1} ((s+2)(s+3))⁻² = π²/3 - 59/18`. -/
lemma hasSum_g : HasSum g (π ^ 2 / 3 - 59 / 18) := by
  have h3 := hasSum_shift_sq 3
  have h4 := hasSum_shift_sq 4
  have ht := hasSum_tele
  have h := (h3.add h4).sub (ht.mul_left 2)
  convert h using 1
  · funext s
    unfold g
    have : (0 : ℝ) < s + 3 := by positivity
    push_cast
    field_simp
    ring
  · simp [sum_range_succ]; ring

/-- `1/u_∞ = 4π²/3 - 12`. -/
lemma uInvInf_eq : uInvInf = 4 * π ^ 2 / 3 - 12 := by
  rw [uInvInf, hasSum_g.tsum_eq]; ring

/-- **`V_∞ = (4π² - 39)/(4π² - 36)`**. -/
theorem VInf_eq : VInf = (4 * π ^ 2 - 39) / (4 * π ^ 2 - 36) := by
  have hπ := Real.pi_gt_three
  have h : 0 < 4 * π ^ 2 - 36 := by nlinarith
  have h' : 4 * π ^ 2 - 36 ≠ 0 := h.ne'
  have e : 4 * π ^ 2 / 3 - 12 = (4 * π ^ 2 - 36) / 3 := by ring
  rw [VInf, uInvInf_eq, e, one_div_div, eq_div_iff h']
  field_simp
  ring

end KNGaps.NewmanLimitsC
