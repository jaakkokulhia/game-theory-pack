import KuhnLean.Auctions.BenchBasic

/-!
# Theorem `mx:thm:cont`, parts (a), (b) and (c)

`gq x k = H(k)²/S` (the `g_k` of the proof), a rational number. The inequalities
(`mx:eq:low`) and (`mx:eq:up`) of the proof are `low_step` and `up_step`; the sums are added in
`ℚ`, and the logarithms enter through Mathlib's bounds `log (n + 1) ≤ h_n ≤ 1 + log n` on the
harmonic numbers and `log y ≤ y - 1`.

Part (c) is proved for every `x ≥ 2` by the argument of the paper; the paper reads the cases
`2 ≤ x ≤ 9` off the table, but the argument covers them too (it needs `T - 1 ≥ x/10`, which holds
for `x ≤ 10` because `T ≥ 2` there, and `log 10 < 7/3`).
-/

namespace Auctions.BenchBounds

open Auctions.MixedDefs Auctions.BenchBasic Finset Real

/-- `g_k = H(k)²/S`. -/
def gq (x k : ℕ) : ℚ := H x k ^ 2 / ((x : ℚ) + 1)

theorem H_pos_of_lt_T {x k : ℕ} (hk : k < T x) : 0 < H x k :=
  lt_of_le_of_lt (Hm_nonneg x k) (Hm_lt_H_of_le_T x hk.le)

theorem gq_pos {x k : ℕ} (hk : k < T x) : 0 < gq x k := by
  unfold gq
  have := H_pos_of_lt_T hk
  positivity

/-! ## Part (a) -/

/-- Theorem `mx:thm:cont`(a), in `ℚ`: `S ≤ H(0)² ≤ S + H(0)`. -/
theorem part_a_q {x : ℕ} (hx : 2 ≤ x) :
    (x : ℚ) + 1 ≤ H x 0 ^ 2 ∧ H x 0 ^ 2 ≤ ((x : ℚ) + 1) + H x 0 := by
  have hT := one_le_T hx
  have h1 := two_lower x (show 0 < T x by omega)
  have h2 := two_upper x (show 0 < T x by omega)
  rw [c_zero] at h1 h2
  constructor <;> nlinarith

theorem one_le_gq_zero {x : ℕ} (hx : 2 ≤ x) : 1 ≤ gq x 0 := by
  unfold gq
  rw [le_div_iff₀ (by positivity)]
  linarith [(part_a_q hx).1]

theorem gq_zero_le {x : ℕ} (hx : 2 ≤ x) : gq x 0 ≤ 1 + H x 0 / ((x : ℚ) + 1) := by
  unfold gq
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  rw [div_le_iff₀ hS, add_mul, div_mul_cancel₀ _ hS.ne']
  linarith [(part_a_q hx).2]

/-! ## The inequalities (`mx:eq:low`) and (`mx:eq:up`) -/

/-- (`mx:eq:low`): `g_{k+1} ≥ g_k + 2 - 1/g_k` if `g_k ≥ 1`, for `k + 1 < T`. -/
theorem low_step {x k : ℕ} (hk : k + 1 < T x) (hg : 1 ≤ gq x k) :
    gq x k + 2 - 1 / gq x k ≤ gq x (k + 1) := by
  have hFa := two_lower x hk
  have hc1 := one_lt_c x hk
  rw [c_succ] at hFa hc1
  unfold gq at hg ⊢
  set s : ℚ := (x : ℚ) + 1 with hs_def
  set a := H x k with ha_def
  set F := H x (k + 1) with hF_def
  have hs : 0 < s := by positivity
  have ha2 : s ≤ a ^ 2 := by rw [le_div_iff₀ hs] at hg; linarith
  have ha0 : 0 ≤ a := H_nonneg x k
  have ha : 0 < a := by nlinarith
  set t := a + s / a - s ^ 2 / a ^ 3 with ht
  have hta : a ≤ t := by
    have : s ^ 2 / a ^ 3 ≤ s / a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [mul_nonneg (mul_pos hs ha).le (sub_nonneg.mpr ha2)]
    linarith
  have htt : t * (t - a) ≤ s := by
    have e : t * (t - a) - s = s ^ 3 * (s - 2 * a ^ 2) / a ^ 6 := by
      rw [ht]; field_simp; ring
    have : s ^ 3 * (s - 2 * a ^ 2) / a ^ 6 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      linarith
    linarith
  have hFt : t ≤ F := by
    by_contra hlt
    rw [not_le] at hlt
    have : F * (F - a) < t * (t - a) :=
      mul_lt_mul'' hlt (by linarith) (by linarith) (by linarith)
    linarith
  have hF2 : a * t + s ≤ F ^ 2 := by nlinarith
  have e2 : a * t + s = a ^ 2 + 2 * s - s ^ 2 / a ^ 2 := by rw [ht]; field_simp; ring
  have e3 : a ^ 2 / s + 2 - 1 / (a ^ 2 / s) = (a ^ 2 + 2 * s - s ^ 2 / a ^ 2) / s := by
    field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- (`mx:eq:up`): `g_{k+1} ≤ g_k + 2 + 2 c(k+1)/S - 1/g_{k+1}` for `k + 1 < T`. -/
theorem up_step {x k : ℕ} (hk : k + 1 < T x) :
    gq x (k + 1) ≤ gq x k + 2 + 2 * c x (k + 1) / ((x : ℚ) + 1) - 1 / gq x (k + 1) := by
  have hlow := two_lower x hk
  have hup := two_upper x hk
  have hc1 := one_lt_c x hk
  have hcdef := c_succ x k
  unfold gq
  set s : ℚ := (x : ℚ) + 1 with hs_def
  set a := H x k with ha_def
  set F := H x (k + 1) with hF_def
  set cc := c x (k + 1) with hcc_def
  have hs : 0 < s := by positivity
  have ha0 : 0 ≤ a := H_nonneg x k
  have hF : 0 < F := by linarith
  have hcc : s / F ≤ cc := by rw [div_le_iff₀ hF]; linarith
  have hcc2 : s ^ 2 / F ^ 2 ≤ cc ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hcc 2
  have key : F ^ 2 ≤ a ^ 2 + 2 * s + 2 * cc - s ^ 2 / F ^ 2 := by
    have e : F ^ 2 - a ^ 2 = 2 * cc * (F - 1) + 2 * cc - cc ^ 2 := by rw [hcdef]; ring
    nlinarith
  have e3 : a ^ 2 / s + 2 + 2 * cc / s - 1 / (F ^ 2 / s) =
      (a ^ 2 + 2 * s + 2 * cc - s ^ 2 / F ^ 2) / s := by
    field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right key hs.le

/-! ## Part (b), lower bound -/

theorem gq_ge_succ {x : ℕ} (hx : 2 ≤ x) : ∀ k, k < T x → (k : ℚ) + 1 ≤ gq x k := by
  intro k
  induction k with
  | zero => intro _; simpa using one_le_gq_zero hx
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h2 := low_step hk (by linarith)
    have hg : 0 < gq x k := by linarith
    have h3 : 1 / gq x k ≤ 1 := by
      rw [div_le_one hg]; linarith
    push_cast
    linarith

theorem gq_ge_tel {x : ℕ} (hx : 2 ≤ x) :
    ∀ k, k < T x → gq x 0 + 2 * k - ∑ j ∈ range k, 1 / gq x j ≤ gq x k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hg := gq_ge_succ hx k (by omega)
    have h0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h2 := low_step hk (by linarith)
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- `γ_k = 2k + 1 - h_k`, `h_k` the `k`-th harmonic number. -/
def gam (k : ℕ) : ℚ := 2 * k + 1 - harmonic k

theorem harmonic_le_self (k : ℕ) : harmonic k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ]
    have : ((↑(k + 1) : ℚ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
    push_cast at this ⊢
    linarith

theorem one_le_harmonic {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harmonic k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [harmonic_succ]
    have : (0 : ℚ) ≤ ((↑(k + 1) : ℚ))⁻¹ := by positivity
    linarith

theorem gam_ge (k : ℕ) : (k : ℚ) + 1 ≤ gam k := by
  unfold gam; linarith [harmonic_le_self k]

theorem gam_pos (k : ℕ) : 0 < gam k := by
  have := gam_ge k; have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith

theorem sum_inv_succ (k : ℕ) : ∑ j ∈ range k, 1 / ((j : ℚ) + 1) = harmonic k := by
  unfold harmonic
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast; rw [one_div]

/-- `g_k ≥ γ_k` for `k < T`. -/
theorem gam_le_gq {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : k < T x) : gam k ≤ gq x k := by
  have h1 := gq_ge_tel hx k hk
  have h0 := one_le_gq_zero hx
  have h2 : ∑ j ∈ range k, 1 / gq x j ≤ ∑ j ∈ range k, 1 / ((j : ℚ) + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < T x := lt_trans (Finset.mem_range.mp hj) hk
    have := gq_ge_succ hx j hj'
    exact one_div_le_one_div_of_le (by positivity) this
  rw [sum_inv_succ] at h2
  unfold gam
  linarith

/-- `g_k ≥ 2k + 1 - Σ_{j<k} 1/γ_j` for `k < T`. -/
theorem gq_ge_gam_sum {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : k < T x) :
    2 * k + 1 - ∑ j ∈ range k, 1 / gam j ≤ gq x k := by
  have h1 := gq_ge_tel hx k hk
  have h0 := one_le_gq_zero hx
  have h2 : ∑ j ∈ range k, 1 / gq x j ≤ ∑ j ∈ range k, 1 / gam j := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < T x := lt_trans (Finset.mem_range.mp hj) hk
    exact one_div_le_one_div_of_le (gam_pos j) (gam_le_gq hx hj')
  linarith

/-- The step of the bound on `Σ 1/γ_j`. -/
theorem inv_gam_step (n : ℕ) :
    1 / gam (n + 1) ≤ (harmonic (n + 1) / 2 - harmonic n / 2) +
      (harmonic (n + 1) / (2 * ((n : ℚ) + 1)) - harmonic (n + 2) / (2 * ((n : ℚ) + 2))) := by
  have hm : (1 : ℚ) ≤ (n : ℚ) + 1 := by have : (0 : ℚ) ≤ n := Nat.cast_nonneg n; linarith
  set m : ℚ := (n : ℚ) + 1 with hm_def
  set h := harmonic (n + 1) with hh_def
  have hn : harmonic n = h - 1 / m := by
    rw [hh_def, harmonic_succ]; push_cast; rw [hm_def, one_div]; ring
  have hn2 : harmonic (n + 2) = h + 1 / (m + 1) := by
    rw [show n + 2 = (n + 1) + 1 by ring, harmonic_succ, ← hh_def]; push_cast; rw [hm_def, one_div]
  have hgam : gam (n + 1) = 2 * m + 1 - h := by
    unfold gam; rw [← hh_def, hm_def]; push_cast; ring
  have h1 : 1 ≤ h := one_le_harmonic (by omega)
  have h2 : h ≤ m := by have := harmonic_le_self (n + 1); rw [← hh_def] at this; push_cast at this; linarith
  rw [hn, hn2, hgam, show (n : ℚ) + 2 = m + 1 by rw [hm_def]; ring]
  have hpos : 0 < 2 * m + 1 - h := by linarith
  have hm0 : 0 < m := by linarith
  have key : (h / 2 - (h - 1 / m) / 2 + (h / (2 * m) - (h + 1 / (m + 1)) / (2 * (m + 1)))) -
      1 / (2 * m + 1 - h) =
      (h - 1) * (m - h) / (2 * m * (m + 1) * (2 * m + 1 - h)) + 1 / (2 * m * (m + 1) ^ 2) := by
    field_simp; ring
  have p1 : 0 ≤ (h - 1) * (m - h) / (2 * m * (m + 1) * (2 * m + 1 - h)) := by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)); positivity
  have p2 : 0 ≤ 1 / (2 * m * (m + 1) ^ 2) := by positivity
  linarith

theorem sum_inv_gam_succ (n : ℕ) :
    ∑ j ∈ range n, 1 / gam (j + 1) ≤
      harmonic n / 2 + 1 / 2 - harmonic (n + 1) / (2 * ((n : ℚ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := inv_gam_step n
    push_cast
    have e : ((n : ℚ) + 1 + 1) = (n : ℚ) + 2 := by ring
    rw [e]
    linarith

/-- `Σ_{j<k} 1/γ_j < 2 + (1/2) log k` for `k ≥ 1`. -/
theorem sum_inv_gam_lt {k : ℕ} (hk : 1 ≤ k) :
    ((∑ j ∈ range k, 1 / gam j : ℚ) : ℝ) < 2 + Real.log k / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hg0 : gam 0 = 1 := by simp [gam]
  rw [Finset.sum_range_succ', hg0, div_one]
  have h1 := sum_inv_gam_succ n
  have hpos : 0 < harmonic (n + 1) := by
    have := one_le_harmonic (show 1 ≤ n + 1 by omega); linarith
  have h2 : 0 < harmonic (n + 1) / (2 * ((n : ℚ) + 1)) := by positivity
  have h3 : ∑ j ∈ range n, 1 / gam (j + 1) + 1 < 3 / 2 + harmonic n / 2 := by linarith
  have h3' := (Rat.cast_lt (K := ℝ)).mpr h3
  rw [Rat.cast_add (∑ j ∈ range n, 1 / gam (j + 1)) 1] at h3'
  push_cast at h3'
  have h4 := harmonic_le_one_add_log n
  have h5 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  push_cast at h5 ⊢
  linarith

/-- Theorem `mx:thm:cont`(b), lower bound, strict: `H(k)²/S > 2k - (1/2) log k - 1`. -/
theorem part_b_lower {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < T x) :
    2 * (k : ℝ) - Real.log k / 2 - 1 < (gq x k : ℝ) := by
  have h1 := gq_ge_gam_sum hx hk
  have h1' : ((2 * k + 1 - ∑ j ∈ range k, 1 / gam j : ℚ) : ℝ) ≤ (gq x k : ℝ) := by
    exact_mod_cast h1
  have h2 := sum_inv_gam_lt hk1
  push_cast at h1' h2
  linarith

/-! ## Part (b), upper bound -/

theorem gq_le_tel {x : ℕ} :
    ∀ k, k < T x → gq x k ≤ gq x 0 + 2 * k + 2 * (H x k - H x 0) / ((x : ℚ) + 1) -
      ∑ j ∈ range k, 1 / gq x (j + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := up_step hk
    rw [c_succ] at h2
    rw [Finset.sum_range_succ]
    have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
    have e : 2 * (H x (k + 1) - H x 0) / ((x : ℚ) + 1) =
        2 * (H x k - H x 0) / ((x : ℚ) + 1) + 2 * (H x (k + 1) - H x k) / ((x : ℚ) + 1) := by
      field_simp; ring
    push_cast
    linarith

/-- `g_k < 2k + 3 - Σ_{j=1}^{k} 1/g_j` for `k < T`. -/
theorem gq_lt_tel {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : k < T x) :
    gq x k < 2 * k + 3 - ∑ j ∈ range k, 1 / gq x (j + 1) := by
  have h1 := gq_le_tel k hk
  have h0 := gq_zero_le hx
  have hHk := H_lt_of_lt_T hk
  have hT1 := one_le_T hx
  have hH0 := H_pos_of_lt_T (show 0 < T x by omega)
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have e : 2 * (H x k - H x 0) / ((x : ℚ) + 1) = 2 * H x k / ((x : ℚ) + 1) -
      2 * (H x 0 / ((x : ℚ) + 1)) := by field_simp
  have e2 : 2 * H x k / ((x : ℚ) + 1) < 2 := by
    rw [div_lt_iff₀ hS]; linarith
  have e3 : 0 < H x 0 / ((x : ℚ) + 1) := by positivity
  linarith

theorem gq_lt {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : k < T x) : gq x k < 2 * k + 3 := by
  have h1 := gq_lt_tel hx hk
  have h2 : 0 ≤ ∑ j ∈ range k, 1 / gq x (j + 1) := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' : j + 1 < T x := by have := Finset.mem_range.mp hj; omega
    exact (one_div_pos.mpr (gq_pos hj')).le
  linarith

theorem sum_inv_lin_le {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : k < T x) :
    ∑ j ∈ range k, 1 / (2 * (j : ℚ) + 5) ≤ ∑ j ∈ range k, 1 / gq x (j + 1) := by
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j + 1 < T x := by have := Finset.mem_range.mp hj; omega
  have h := gq_lt hx hj'
  push_cast at h
  exact one_div_le_one_div_of_le (gq_pos hj') (by linarith)

/-- `Σ_{j<k} 1/(2j + 5) ≥ (1/2) (log (2k + 5) - log 5)`. -/
theorem sum_inv_lin_ge_log (k : ℕ) :
    (Real.log (2 * k + 5) - Real.log 5) / 2 ≤ ((∑ j ∈ range k, 1 / (2 * (j : ℚ) + 5) : ℚ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have hpos : (0 : ℝ) < 2 * k + 5 := by positivity
    have hstep : Real.log (2 * ((k : ℝ) + 1) + 5) - Real.log (2 * k + 5) ≤ 2 / (2 * k + 5) := by
      rw [← Real.log_div (by positivity) hpos.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * ((k : ℝ) + 1) + 5) / (2 * k + 5) by
        positivity)
      have e : (2 * ((k : ℝ) + 1) + 5) / (2 * k + 5) - 1 = 2 / (2 * k + 5) := by
        field_simp; ring
      linarith
    have e2 : (1 : ℝ) / (2 * k + 5) = (2 / (2 * k + 5)) / 2 := by ring
    linarith

theorem log_five_halves_lt_one : Real.log (5 / 2) < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

/-- Theorem `mx:thm:cont`(b), upper bound, strict: `H(k)²/S < 2k - (1/2) log k + 7/2`. -/
theorem part_b_upper {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < T x) :
    (gq x k : ℝ) < 2 * (k : ℝ) - Real.log k / 2 + 7 / 2 := by
  have h1 := gq_lt_tel hx hk
  have h2 := sum_inv_lin_le hx hk
  have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  have h3 := sum_inv_lin_ge_log k
  push_cast at h1' h2' h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h4 : Real.log (2 * k) ≤ Real.log (2 * k + 5) :=
    Real.log_le_log (by positivity) (by linarith)
  have h5 : Real.log (2 * k) = Real.log 2 + Real.log k := Real.log_mul (by norm_num) hk0.ne'
  have h6 : Real.log (5 / 2) = Real.log 5 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have h7 := log_five_halves_lt_one
  linarith

/-! ## Part (c) -/

theorem gq_lt_S {x k : ℕ} (hk : k < T x) : gq x k < (x : ℚ) + 1 := by
  unfold gq
  have h1 := H_lt_of_lt_T hk
  have h0 := H_nonneg x k
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  rw [div_lt_iff₀ hS]
  nlinarith

/-- `log 10 < 7/3`. -/
theorem log_ten_lt : Real.log 10 < 7 / 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 7 = Real.exp (7 / 3) ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h3 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h4 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  by_contra hcon
  rw [not_lt] at hcon
  have h5 : Real.exp (7 / 3) ^ 3 ≤ (10 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hcon 3
  norm_num at h4 h5
  linarith

/-- Theorem `mx:thm:cont`(c), upper bound: `T < x/2 + (1/4) log x + 2`. -/
theorem part_c_upper {x : ℕ} (hx : 2 ≤ x) : (T x : ℝ) < x / 2 + Real.log x / 4 + 2 := by
  have hT1 := one_le_T hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rcases Nat.lt_or_ge (T x) 2 with hT | hT
  · have : T x = 1 := by omega
    rw [this]; push_cast; linarith
  · obtain ⟨k, hk⟩ : ∃ k, T x = k + 1 := ⟨T x - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkT : k < T x := by omega
    have h1 := part_b_lower hx hk1 hkT
    have h2 : (gq x k : ℝ) < (x : ℝ) + 1 := by exact_mod_cast gq_lt_S hkT
    have hkx : (k : ℝ) ≤ x := by
      have := T_le x; exact_mod_cast (by omega : k ≤ x)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h3 : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkx
    rw [hk]; push_cast
    linarith

/-- `H(T - 1)²/S > x - 1 - 1/S`. -/
theorem gq_T_sub_one_gt {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk : T x = k + 1) :
    (x : ℚ) - 1 - 1 / ((x : ℚ) + 1) < gq x k := by
  have h := Hm_T_lower x
  rw [hk, Hm_succ] at h
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have h0 := H_nonneg x k
  have hsq : ((x : ℚ) ^ 2 - 1) ^ 2 ≤ ((x : ℚ) * H x k) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) h 2
  have hH2 : (x : ℚ) ^ 2 - 2 < H x k ^ 2 := by nlinarith
  unfold gq
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have e : (x : ℚ) - 1 - 1 / ((x : ℚ) + 1) = ((x : ℚ) ^ 2 - 2) / ((x : ℚ) + 1) := by
    field_simp; ring
  rw [e]
  exact div_lt_div_of_pos_right hH2 hS

/-- Theorem `mx:thm:cont`(c), lower bound: `T > x/2 + (1/4) log x - 2`. -/
theorem part_c_lower {x : ℕ} (hx : 2 ≤ x) : (x : ℝ) / 2 + Real.log x / 4 - 2 < T x := by
  have hT1 := one_le_T hx
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hS : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  rcases Nat.lt_or_ge (T x) 2 with hT | hT
  · -- `T = 1`: then `x = 2`
    have hT1' : T x = 1 := by omega
    have hx2 : x = 2 := by
      have h := Hm_T_lower x
      rw [hT1', Hm_one] at h
      have ha := (part_a_q hx).2
      have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx
      have h0 : 0 ≤ H x 0 := H_nonneg x 0
      by_contra hne
      have hx3 : (3 : ℚ) ≤ x := by
        have : 3 ≤ x := by omega
        exact_mod_cast this
      nlinarith
    rw [hT1', hx2]
    push_cast
    have := Real.log_two_lt_d9
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, T x = k + 1 := ⟨T x - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hkT : k < T x := by omega
    have h1 := part_b_upper hx hk1 hkT
    have h2 := gq_T_sub_one_gt hx hk
    have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
    push_cast at h2'
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
    have hinvS : 1 / ((x : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hS (by norm_num)]; linarith
    -- `k ≥ x/10`
    have hk10 : (x : ℝ) / 10 ≤ k := by
      rcases le_or_gt (x : ℝ) 10 with hx10 | hx10
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      · linarith
    have hlog : Real.log x - Real.log 10 ≤ Real.log k := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) hk10
    have h10 := log_ten_lt
    rw [hk]; push_cast
    linarith

end Auctions.BenchBounds
