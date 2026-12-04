import Mathlib

/-!
# Newman's continuous model with whole-number bets: the numbers of Theorem `thm:cont`

Paper: *Newman's Poker with Finitely Many Cards, and a Three-Player Model*, Theorem `thm:cont`.
The bet limit is `b : ℕ∞` (`b = ⊤` is the case `b = ∞`, every positive whole number may be bet).
With `e_s = 2/((s+2)(s+3))` for `s < b` and `e_s = 0` for `s ≥ b`:

* `1/u_b = 10/9 + ∑_{s ≥ 1} e_s^2` (`= 10/9 + 4 ∑_{s=1}^{b-1} 1/((s+2)^2 (s+3)^2)`);
* `ε_s = u_b e_s`, so `ε_0 = u/3`, `ε_s = 2u/((s+2)(s+3))` for `1 ≤ s < b`, `ε_s = 0` for `s ≥ b`;
* `v_s = 1 - ε_s` (`v_0 = c`, `v_b = 1`), `w_s = v_s - v_{s-1}`, `β_s = s w_s/(s+2)`;
* `a = 1 - u`, `c = 1 - u/3`, `t_s = 1 - 2u/(s+2)`, and `p_s = β_1 + ⋯ + β_s`.

Main facts: `hasSum_bet` (the `β_s` add up to `a`; the identity `1 + K_b = 1/u_b` of the paper),
`hasSum_T` with `value_identity` (the integral of the first player's best payoff is `1 - u`),
`invU_coe` / `invU_top` (the paper's formula for `1/u_b`), `invU_top_eq` (`1/u_∞ = 4π²/3 - 12`),
`V_top` (`V_∞ = (4π²-39)/(4π²-36)`), `V_top_bounds` (`0.137538 < V_∞ < 0.137539`).
-/

open Finset Filter Topology Real

noncomputable section

namespace KNGaps.NewmanContNum

/-- `e_s = 2/((s+2)(s+3))` if `s < b`, else `0`. -/
def e (b : ℕ∞) (s : ℕ) : ℝ := if (s : ℕ∞) < b then 2 / (((s : ℝ) + 2) * ((s : ℝ) + 3)) else 0

/-- `1/u_b = 10/9 + ∑_{s ≥ 1} e_s²`. -/
def invU (b : ℕ∞) : ℝ := 10 / 9 + ∑' s : ℕ, e b (s + 1) ^ 2

/-- `u_b`. -/
def u (b : ℕ∞) : ℝ := (invU b)⁻¹

/-- `ε_s = 1 - v_s`. -/
def eps (b : ℕ∞) (s : ℕ) : ℝ := u b * e b s

/-- `v_s = 1 - ε_s` (`v_0 = c`, `v_s = 1 - 2u/((s+2)(s+3))` for `1 ≤ s < b`, `v_s = 1` for `s ≥ b`). -/
def v (b : ℕ∞) (s : ℕ) : ℝ := 1 - eps b s

/-- `w_s = v_s - v_{s-1}` (and `w_0 = 0`). -/
def w (b : ℕ∞) (s : ℕ) : ℝ := eps b (s - 1) - eps b s

/-- `β_s = s w_s / (s+2)`. -/
def bet (b : ℕ∞) (s : ℕ) : ℝ := (s : ℝ) * w b s / ((s : ℝ) + 2)

/-- `p_s = β_1 + ⋯ + β_s` (`p_0 = 0`). -/
def p (b : ℕ∞) (s : ℕ) : ℝ := ∑ r ∈ range (s + 1), bet b r

/-- `a = 1 - u`. -/
def aa (b : ℕ∞) : ℝ := 1 - u b

/-- `c = 1 - u/3`. -/
def cc (b : ℕ∞) : ℝ := 1 - u b / 3

/-- `t_s = 1 - 2u/(s+2)`. -/
def tt (b : ℕ∞) (s : ℕ) : ℝ := 1 - 2 * u b / ((s : ℝ) + 2)

variable {b : ℕ∞}

/-! ### The numbers `e_s` -/

lemma e_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ e b s := by
  unfold e; split_ifs <;> positivity

lemma e_le (b : ℕ∞) (s : ℕ) : e b s ≤ 2 / (((s : ℝ) + 2) * ((s : ℝ) + 3)) := by
  unfold e; split_ifs
  · exact le_rfl
  · positivity

lemma e_sq (b : ℕ∞) (s : ℕ) : e b s ^ 2 = e b s * (2 / (((s : ℝ) + 2) * ((s : ℝ) + 3))) := by
  unfold e; split_ifs <;> ring

lemma e_zero (hb : 1 ≤ b) : e b 0 = 1 / 3 := by
  have : ((0 : ℕ) : ℕ∞) < b := lt_of_lt_of_le (by norm_num) hb
  simp only [e, this, ite_true]; norm_num

lemma e_of_ge {s : ℕ} (hs : b ≤ (s : ℕ∞)) : e b s = 0 := by
  simp [e, not_lt.2 hs]

lemma e_of_lt {s : ℕ} (hs : (s : ℕ∞) < b) : e b s = 2 / (((s : ℝ) + 2) * ((s : ℝ) + 3)) := by
  simp [e, hs]

lemma e_succ_le (b : ℕ∞) (s : ℕ) : e b (s + 1) ≤ e b s := by
  by_cases h : ((s + 1 : ℕ) : ℕ∞) < b
  · have h' : (s : ℕ∞) < b := lt_of_le_of_lt (by exact_mod_cast Nat.le_succ s) h
    rw [e_of_lt h, e_of_lt h']
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  · rw [e_of_ge (not_lt.1 h)]; exact e_nonneg b s

lemma e_anti (b : ℕ∞) : Antitone (e b) := antitone_nat_of_succ_le (e_succ_le b)

lemma e_le_inv (b : ℕ∞) (s : ℕ) : e b s ≤ 1 / ((s : ℝ) + 1) := by
  refine (e_le b s).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma e_le_third (hb : 1 ≤ b) (s : ℕ) : e b s ≤ 1 / 3 := (e_anti b (Nat.zero_le s)).trans (e_zero hb).le

lemma e_succ_le_sq (b : ℕ∞) (s : ℕ) : e b (s + 1) ≤ 2 / ((s : ℝ) + 1) ^ 2 := by
  refine (e_le b (s + 1)).trans ?_
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma summable_inv_sq : Summable (fun s : ℕ => 2 / ((s : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  have := h.mul_left 2
  refine this.congr fun s => ?_
  push_cast; ring

lemma summable_e_succ (b : ℕ∞) : Summable (fun s => e b (s + 1)) :=
  Summable.of_nonneg_of_le (fun s => e_nonneg b _) (e_succ_le_sq b) summable_inv_sq

lemma summable_e_sq (b : ℕ∞) : Summable (fun s => e b (s + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_) (summable_e_succ b)
  have h0 := e_nonneg b (s + 1)
  have h1 : e b (s + 1) ≤ 1 := (e_le_inv b (s + 1)).trans (by
    rw [div_le_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
  nlinarith

lemma tendsto_e (b : ℕ∞) : Tendsto (e b) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℕ => 1 / ((s : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (e_nonneg b) (e_le_inv b) h

/-- `(s+1) e_s² ≤ e_s`. -/
lemma mul_e_sq_le (b : ℕ∞) (s : ℕ) : ((s : ℝ) + 1) * e b s ^ 2 ≤ e b s := by
  have h0 := e_nonneg b s
  have h1 := e_le_inv b s
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hs] at h1
  nlinarith

/-! ### `u` -/

lemma S_nonneg (b : ℕ∞) : 0 ≤ ∑' s : ℕ, e b (s + 1) ^ 2 := tsum_nonneg fun s => by positivity

lemma invU_ge (b : ℕ∞) : 10 / 9 ≤ invU b := by
  unfold invU; linarith [S_nonneg b]

lemma invU_pos (b : ℕ∞) : 0 < invU b := by linarith [invU_ge b]

lemma u_pos (b : ℕ∞) : 0 < u b := inv_pos.2 (invU_pos b)

lemma u_le (b : ℕ∞) : u b ≤ 9 / 10 := by
  unfold u
  rw [inv_le_comm₀ (invU_pos b) (by norm_num)]
  linarith [invU_ge b]

lemma u_mul_invU (b : ℕ∞) : u b * invU b = 1 := inv_mul_cancel₀ (invU_pos b).ne'

/-! ### `ε`, `v`, `w`, `β` -/

lemma eps_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ eps b s := mul_nonneg (u_pos b).le (e_nonneg b s)

lemma eps_zero (hb : 1 ≤ b) : eps b 0 = u b / 3 := by
  rw [eps, e_zero hb]; ring

lemma eps_anti (b : ℕ∞) : Antitone (eps b) := fun i j h =>
  mul_le_mul_of_nonneg_left (e_anti b h) (u_pos b).le

lemma eps_le (b : ℕ∞) (s : ℕ) : eps b s ≤ 2 * u b / (((s : ℝ) + 2) * ((s : ℝ) + 3)) := by
  unfold eps
  have := mul_le_mul_of_nonneg_left (e_le b s) (u_pos b).le
  calc u b * e b s ≤ u b * (2 / (((s : ℝ) + 2) * ((s : ℝ) + 3))) := this
    _ = _ := by ring

lemma w_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ w b s := by
  unfold w; linarith [eps_anti b (Nat.sub_le s 1)]

lemma w_zero (b : ℕ∞) : w b 0 = 0 := by simp [w]

lemma bet_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ bet b s := by
  unfold bet; have := w_nonneg b s; positivity

lemma bet_zero (b : ℕ∞) : bet b 0 = 0 := by simp [bet]

lemma bet_le_w (b : ℕ∞) (s : ℕ) : bet b s ≤ w b s := by
  unfold bet
  rw [div_le_iff₀ (by positivity)]
  nlinarith [w_nonneg b s]

/-- `(s+2) β_s = s w_s`. -/
lemma bet_mul (b : ℕ∞) (s : ℕ) : ((s : ℝ) + 2) * bet b s = s * w b s := by
  unfold bet; field_simp

lemma v_zero (hb : 1 ≤ b) : v b 0 = cc b := by rw [v, eps_zero hb, cc]

lemma v_mono (b : ℕ∞) : Monotone (v b) := fun i j h => by
  unfold v; linarith [eps_anti b h]

lemma v_le_one (b : ℕ∞) (s : ℕ) : v b s ≤ 1 := by unfold v; linarith [eps_nonneg b s]

lemma v_sub_v (b : ℕ∞) (s : ℕ) : v b s - v b (s - 1) = w b s := by unfold v w; ring

lemma cc_le_v (hb : 1 ≤ b) (s : ℕ) : cc b ≤ v b s := (v_zero hb).symm.le.trans (v_mono b (Nat.zero_le s))

lemma tendsto_v (b : ℕ∞) : Tendsto (v b) atTop (𝓝 1) := by
  have h : Tendsto (eps b) atTop (𝓝 0) := by
    have := (tendsto_e b).const_mul (u b); rw [mul_zero] at this; exact this
  have := h.const_sub 1
  rw [sub_zero] at this; exact this

lemma exists_le_v {x : ℝ} (hx : x < 1) : ∃ r, x ≤ v b r := by
  obtain ⟨r, hr⟩ := ((tendsto_v b).eventually (lt_mem_nhds hx)).exists
  exact ⟨r, hr.le⟩

/-- For `s ≥ 1`, `ε_{s-1} ≤ 2u/((s+1)(s+2))`. -/
lemma eps_pred_le (b : ℕ∞) {s : ℕ} (hs : 1 ≤ s) :
    eps b (s - 1) ≤ 2 * u b / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
  have h := eps_le b (s - 1)
  have hc : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
  rw [hc] at h
  convert h using 3 <;> ring

/-- A bet beyond the limit is never used: `w_s = β_s = 0` for `s > b`. -/
lemma w_of_gt {s : ℕ} (hs : b < (s : ℕ∞)) : w b s = 0 := by
  have h1 : b ≤ ((s - 1 : ℕ) : ℕ∞) := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hs
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast at hs
      exact Order.le_of_lt_add_one hs
  have h2 : b ≤ (s : ℕ∞) := hs.le
  simp [w, eps, e_of_ge h1, e_of_ge h2]

lemma bet_of_gt {s : ℕ} (hs : b < (s : ℕ∞)) : bet b s = 0 := by simp [bet, w_of_gt hs]

/-! ### The sum of the `β_s`: `1 + K_b = 1/u_b` -/

/-- The partial sums of `K = ∑ s/(s+2) (e_{s-1} - e_s)`. -/
lemma K_partial (hb : 1 ≤ b) (N : ℕ) :
    ∑ s ∈ range (N + 2), ((s : ℝ) / ((s : ℝ) + 2)) * (e b (s - 1) - e b s) =
      1 / 9 + ∑ s ∈ range N, e b (s + 1) ^ 2 - ((N : ℝ) + 1) / ((N : ℝ) + 3) * e b (N + 1) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ, e_zero hb]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hsq := e_sq b (N + 1)
    rw [show N + 2 - 1 = N + 1 by omega, hsq]
    push_cast
    field_simp
    ring

lemma bet_eq (b : ℕ∞) (s : ℕ) :
    bet b s = u b * (((s : ℝ) / ((s : ℝ) + 2)) * (e b (s - 1) - e b s)) := by
  unfold bet w eps; field_simp

lemma p_succ_eq (hb : 1 ≤ b) (N : ℕ) :
    p b (N + 1) = u b * (1 / 9 + ∑ s ∈ range N, e b (s + 1) ^ 2 -
      ((N : ℝ) + 1) / ((N : ℝ) + 3) * e b (N + 1)) := by
  rw [p, ← K_partial hb N, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => bet_eq b s

/-- **The `β_s` add up to `a`** (`∑ β_s = u K_b = u (1/u - 1) = a`). -/
theorem hasSum_bet (hb : 1 ≤ b) : HasSum (bet b) (aa b) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (bet_nonneg b)]
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hS := (summable_e_sq b).hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / ((N : ℝ) + 3) * e b (N + 1)) atTop (𝓝 0) := by
    have hb1 : ∀ N : ℕ, ((N : ℝ) + 1) / ((N : ℝ) + 3) ≤ 1 := fun N => by
      rw [div_le_one (by positivity)]; linarith
    have he := (tendsto_e b).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun N => by have := e_nonneg b (N + 1); positivity) (fun N => ?_) he
    have := e_nonneg b (N + 1)
    simpa using mul_le_of_le_one_left this (hb1 N)
  have h2 := ((tendsto_const_nhds (x := (1 / 9 : ℝ))).add hS).sub h1
  have h3 := h2.const_mul (u b)
  have hlim : u b * (1 / 9 + ∑' s, e b (s + 1) ^ 2 - 0) = aa b := by
    have := u_mul_invU b
    unfold invU at this; unfold aa; linarith
  rw [hlim] at h3
  refine h3.congr fun N => ?_
  rw [← p_succ_eq hb N]; rfl

lemma p_mono (b : ℕ∞) : Monotone (p b) := by
  refine monotone_nat_of_le_succ fun s => ?_
  rw [p, p, Finset.sum_range_succ _ (s + 1)]
  linarith [bet_nonneg b (s + 1)]

lemma p_zero (b : ℕ∞) : p b 0 = 0 := by simp [p, bet_zero]

lemma p_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ p b s := (p_zero b).symm.le.trans (p_mono b (Nat.zero_le s))

lemma p_le_aa (hb : 1 ≤ b) (s : ℕ) : p b s ≤ aa b :=
  sum_le_hasSum _ (fun i _ => bet_nonneg b i) (hasSum_bet hb)

lemma p_sub_p {s : ℕ} (hs : 1 ≤ s) : p b s - p b (s - 1) = bet b s := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  simp [p, Finset.sum_range_succ _ (r + 1)]

lemma exists_lt_p (hb : 1 ≤ b) {x : ℝ} (hx : x < aa b) : ∃ s, x < p b s := by
  have h := (hasSum_bet hb).tendsto_sum_nat
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds hx)).exists
  exact ⟨n, (show x < ∑ i ∈ range n, bet b i from hn).trans_le (by
    rw [p]; exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      (fun i _ _ => bet_nonneg b i))⟩

/-! ### Order of the thresholds -/

lemma aa_pos (b : ℕ∞) : 0 < aa b := by unfold aa; linarith [u_le b]

lemma aa_lt_cc (b : ℕ∞) : aa b < cc b := by unfold aa cc; linarith [u_pos b]

lemma cc_lt_one (b : ℕ∞) : cc b < 1 := by unfold cc; linarith [u_pos b]

lemma aa_lt_tt (b : ℕ∞) {s : ℕ} (hs : 1 ≤ s) : aa b < tt b s := by
  unfold aa tt
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hu := u_pos b
  have : 2 * u b / ((s : ℝ) + 2) < u b := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma tt_le_one (b : ℕ∞) (s : ℕ) : tt b s ≤ 1 := by
  unfold tt; have := u_pos b; have : 0 ≤ 2 * u b / ((s : ℝ) + 2) := by positivity
  linarith

lemma tt_nonneg (b : ℕ∞) (s : ℕ) : 0 ≤ tt b s := by
  unfold tt
  have hu := u_le b
  have : 2 * u b / ((s : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [u_pos b, (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  linarith

/-- `t_s ≤ v_{s-1}` for `s ≥ 1`. -/
lemma tt_le_v (b : ℕ∞) {s : ℕ} (hs : 1 ≤ s) : tt b s ≤ v b (s - 1) := by
  unfold tt v
  have h := eps_pred_le b hs
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hu := u_pos b
  have : 2 * u b / (((s : ℝ) + 1) * ((s : ℝ) + 2)) ≤ 2 * u b / ((s : ℝ) + 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
  linarith

lemma two_tt (b : ℕ∞) (s : ℕ) : ((s : ℝ) + 2) * tt b s = s + 2 - 2 * u b := by
  unfold tt; field_simp

/-! ### The value: `∫ φ = 1 - u` -/

/-- Summation by parts: `∑_{s=1}^{N+1} (s+k)(x_{s-1} - x_s) = (1+k)x_0 + ∑_{j=1}^N x_j - (N+1+k)x_{N+1}`. -/
lemma weighted_partial (x : ℕ → ℝ) (k : ℝ) (N : ℕ) :
    ∑ s ∈ range (N + 2), ((s : ℝ) + k) * (x (s - 1) - x s) =
      (1 + k) * x 0 + ∑ j ∈ range N, x (j + 1) - ((N : ℝ) + 1 + k) * x (N + 1) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [show N + 1 + 1 - 1 = N + 1 by omega]
    push_cast; ring

lemma hasSum_of_partial {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) {l : ℝ}
    (h : Tendsto (fun N => ∑ s ∈ range (N + 2), f s) atTop (𝓝 l)) : HasSum f l := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf, ← Filter.tendsto_add_atTop_iff_nat 2]; exact h

lemma hasSum_w (hb : 1 ≤ b) : HasSum (w b) (u b / 3) := by
  refine hasSum_of_partial (w_nonneg b) ?_
  have h : ∀ N, ∑ s ∈ range (N + 2), w b s = eps b 0 - eps b (N + 1) := fun N => by
    induction N with
    | zero => simp [Finset.sum_range_succ, w]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [w, show N + 1 + 1 - 1 = N + 1 by omega]
      ring
  have he : Tendsto (fun N => eps b (N + 1)) atTop (𝓝 0) := by
    have := ((tendsto_e b).comp (tendsto_add_atTop_nat 1)).const_mul (u b)
    simpa [eps] using this
  have := he.const_sub (eps b 0)
  rw [sub_zero] at this
  rw [← eps_zero hb]
  exact this.congr fun N => (h N).symm

/-- `∑_{s ≥ 1} (s+1)(ε_{s-1}² - ε_s²) = 2ε_0² + ∑_{s ≥ 1} ε_s²`. -/
lemma hasSum_sq (hb : 1 ≤ b) :
    HasSum (fun s : ℕ => ((s : ℝ) + 1) * (eps b (s - 1) ^ 2 - eps b s ^ 2))
      (2 * (u b / 3) ^ 2 + u b ^ 2 * ∑' s : ℕ, e b (s + 1) ^ 2) := by
  refine hasSum_of_partial (fun s => ?_) ?_
  · have h1 := eps_anti b (Nat.sub_le s 1)
    have h2 := eps_nonneg b s
    have : eps b s ^ 2 ≤ eps b (s - 1) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    nlinarith
  · have hpart := fun N => weighted_partial (fun s => eps b s ^ 2) 1 N
    have hS := ((summable_e_sq b).hasSum.tendsto_sum_nat).const_mul (u b ^ 2)
    have hlast : Tendsto (fun N : ℕ => ((N : ℝ) + 1 + 1) * eps b (N + 1) ^ 2) atTop (𝓝 0) := by
      have he := ((tendsto_e b).comp (tendsto_add_atTop_nat 1)).const_mul (u b ^ 2)
      rw [mul_zero] at he
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) he
      have := mul_e_sq_le b (N + 1)
      simp only [Function.comp, eps]
      push_cast at this
      have hu : 0 ≤ u b ^ 2 := by positivity
      calc ((N : ℝ) + 1 + 1) * (u b * e b (N + 1)) ^ 2
          = u b ^ 2 * (((N : ℝ) + 1 + 1) * e b (N + 1) ^ 2) := by ring
        _ ≤ u b ^ 2 * e b (N + 1) := mul_le_mul_of_nonneg_left this hu
    have h := ((tendsto_const_nhds (x := (1 + 1) * eps b 0 ^ 2)).add hS).sub hlast
    rw [sub_zero, eps_zero hb] at h
    convert h using 1
    · funext N
      rw [hpart N, Finset.mul_sum]
      simp only [eps, e_zero hb]; push_cast; ring_nf
    · ring

/-- `∑ (s+2) w_s < ∞` (each bet's hands carry a summable stake). -/
lemma summable_w_mul (hb : 1 ≤ b) : Summable (fun s : ℕ => ((s : ℝ) + 2) * w b s) := by
  have hpos : ∀ s : ℕ, 0 ≤ ((s : ℝ) + 2) * w b s := fun s => mul_nonneg (by positivity) (w_nonneg b s)
  have hse : Summable (fun j => eps b (j + 1)) := (summable_e_succ b).mul_left (u b)
  refine summable_of_sum_range_le hpos (c := 3 * eps b 0 + ∑' j, eps b (j + 1)) fun n => ?_
  have hle : ∑ s ∈ range n, ((s : ℝ) + 2) * w b s ≤ ∑ s ∈ range (n + 2), ((s : ℝ) + 2) * w b s :=
    Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun i _ _ => hpos i
  refine hle.trans ?_
  have := weighted_partial (eps b) 2 n
  simp only [w] at this ⊢
  rw [this]
  have h1 : ∑ j ∈ range n, eps b (j + 1) ≤ ∑' j, eps b (j + 1) :=
    hse.sum_le_tsum _ (fun j _ => eps_nonneg b (j + 1))
  have h2 : 0 ≤ ((n : ℝ) + 1 + 2) * eps b (n + 1) := mul_nonneg (by positivity) (eps_nonneg b _)
  linarith

lemma summable_bet_mul (hb : 1 ≤ b) : Summable (fun s : ℕ => ((s : ℝ) + 2) * bet b s) :=
  Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (bet_nonneg b s))
    (fun s => mul_le_mul_of_nonneg_left (bet_le_w b s) (by positivity)) (summable_w_mul hb)

/-- The term `T_s = β_s + w_s - (1+s)(ε_{s-1}² - ε_s²)`: what the hands that bet `s` win
against the second player's strategy (`∫_{bluffs} (1-2u) + ∫_{v_{s-1}}^{v_s} L_s`). -/
def T (b : ℕ∞) (s : ℕ) : ℝ := bet b s + w b s - ((s : ℝ) + 1) * (eps b (s - 1) ^ 2 - eps b s ^ 2)

theorem hasSum_T (hb : 1 ≤ b) :
    HasSum (T b) (aa b + u b / 3 - (2 * (u b / 3) ^ 2 + u b ^ 2 * ∑' s : ℕ, e b (s + 1) ^ 2)) :=
  ((hasSum_bet hb).add (hasSum_w hb)).sub (hasSum_sq hb)

/-- Adding the checking hands: `∫_a^c (2x-1) dx = (c-a)(c+a-1)`, the total is `1 - u`. -/
theorem value_identity (b : ℕ∞) :
    (aa b + u b / 3 - (2 * (u b / 3) ^ 2 + u b ^ 2 * ∑' s : ℕ, e b (s + 1) ^ 2)) +
      (cc b - aa b) * (cc b + aa b - 1) = 1 - u b := by
  have h := u_mul_invU b
  unfold invU at h
  unfold aa cc
  have : u b ^ 2 * ∑' s : ℕ, e b (s + 1) ^ 2 = u b - 10 / 9 * u b ^ 2 := by
    have : u b * (u b * (10 / 9 + ∑' s : ℕ, e b (s + 1) ^ 2)) = u b := by rw [h, mul_one]
    nlinarith
  rw [this]; ring

/-! ### The paper's formula for `1/u_b` -/

/-- **Finite `b`**: `1/u_b = 10/9 + 4 ∑_{s=1}^{b-1} 1/((s+2)²(s+3)²)`. -/
theorem invU_coe (n : ℕ) :
    invU n = 10 / 9 + 4 * ∑ s ∈ Finset.Ico 1 n, 1 / (((s : ℝ) + 2) ^ 2 * ((s : ℝ) + 3) ^ 2) := by
  unfold invU
  congr 1
  rw [tsum_eq_sum (s := range (n - 1))]
  · rw [Finset.mul_sum]
    rw [Finset.sum_Ico_eq_sum_range]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    refine Finset.sum_congr (by congr 1) fun s hs => ?_
    have hlt : ((s + 1 : ℕ) : ℕ∞) < n := by
      simp at hs; exact_mod_cast (by omega : s + 1 < n)
    rw [e_of_lt hlt, add_comm 1 s]
    push_cast
    field_simp; ring
  · intro s hs
    simp at hs
    rw [e_of_ge (by exact_mod_cast (by omega : n ≤ s + 1))]; simp

/-- **`b = ∞`**: `1/u_∞ = 10/9 + 4 ∑_{s ≥ 1} 1/((s+2)²(s+3)²)`. -/
theorem invU_top :
    invU ⊤ = 10 / 9 + 4 * ∑' s : ℕ, 1 / (((s : ℝ) + 3) ^ 2 * ((s : ℝ) + 4) ^ 2) := by
  unfold invU
  congr 1
  rw [← tsum_mul_left]
  congr 1; funext s
  rw [e_of_lt (ENat.natCast_lt_top (s + 1))]
  push_cast
  field_simp; ring

/-- `∑_{s ≥ 0} (1/(s+3) - 1/(s+4)) = 1/3`. -/
lemma hasSum_telescope : HasSum (fun s : ℕ => 1 / ((s : ℝ) + 3) - 1 / ((s : ℝ) + 4)) (1 / 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h : ∀ n : ℕ, ∑ s ∈ range n, (1 / ((s : ℝ) + 3) - 1 / ((s : ℝ) + 4)) =
        1 / 3 - 1 / ((n : ℝ) + 3) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp only [h]
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h0.comp (tendsto_add_atTop_nat 2)
      refine this.congr fun n => ?_
      simp [Function.comp]; ring_nf
    simpa using this.const_sub (1 / 3 : ℝ)
  · intro s
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity); linarith

/-- The Basel sum gives `∑_{s ≥ 1} 1/((s+2)²(s+3)²) = π²/3 - 59/18`. -/
theorem hasSum_basel :
    HasSum (fun s : ℕ => 1 / (((s : ℝ) + 3) ^ 2 * ((s : ℝ) + 4) ^ 2)) (π ^ 2 / 3 - 59 / 18) := by
  have hz := hasSum_zeta_two
  have h3 : HasSum (fun s : ℕ => 1 / ((s : ℝ) + 3) ^ 2) (π ^ 2 / 6 - 5 / 4) := by
    have := (hasSum_nat_add_iff' 3).2 hz
    convert this using 1
    · funext s; push_cast; ring
    · simp [Finset.sum_range_succ]; norm_num
  have h4 : HasSum (fun s : ℕ => 1 / ((s : ℝ) + 4) ^ 2) (π ^ 2 / 6 - 5 / 4 - 1 / 9) := by
    have := (hasSum_nat_add_iff' 4).2 hz
    convert this using 1
    · funext s; push_cast; ring
    · simp [Finset.sum_range_succ]; norm_num; ring
  have := (h3.add h4).sub (hasSum_telescope.mul_left 2)
  convert this using 1
  · funext s
    field_simp; ring
  · ring

/-- `1/u_∞ = 4π²/3 - 12`. -/
theorem invU_top_eq : invU ⊤ = 4 * π ^ 2 / 3 - 12 := by
  rw [invU_top, hasSum_basel.tsum_eq]; ring

/-- **`V_∞ = 1 - u_∞ = (4π² - 39)/(4π² - 36)`.** -/
theorem V_top : 1 - u ⊤ = (4 * π ^ 2 - 39) / (4 * π ^ 2 - 36) := by
  have hpos : 0 < 4 * π ^ 2 - 36 := by nlinarith [pi_gt_d2]
  have h3 : (4 * π ^ 2 / 3 - 12)⁻¹ = 3 / (4 * π ^ 2 - 36) := by
    rw [inv_eq_one_div, div_eq_div_iff (by linarith) hpos.ne']; ring
  rw [u, invU_top_eq, h3, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']; ring

/-- The decimal `V_∞ = 0.137538…` (`\VinfLong`), from `π`'s first 20 decimals. -/
theorem V_top_bounds : 0.137538 < 1 - u ⊤ ∧ 1 - u ⊤ < 0.137539 := by
  rw [V_top]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hpos : 0 < 4 * π ^ 2 - 36 := by nlinarith [pi_gt_d2]
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end KNGaps.NewmanContNum
