import KuhnLean.VNOpen.RaiseCor

/-!
# Limit betting and pot-limit betting: the remarks after the corollaries

The paragraphs after the corollaries `oq:cor:limit` and `oq:cor:pot` of the paper *Solutions to
twenty-eight problems on von Neumann poker*.

* `numbers_limit_one`, `numbers_limit_two`, `numbers_pot`: the values with `k = 0, 1, 2, 3` raises.
* `approx_limit_one`, `approx_limit_two`: `V_∞(1) ≈ 0.08893` and `V_∞(2) ≈ 0.10021`.
* `rate_limit`: the errors `V_k - V_∞` of limit betting shrink asymptotically by the factor
  `-(3 - 2√2)`, for every size `B > 0` of the bets.
* `fixed_points`: this factor is the ratio of the two fixed points of `g ↦ (1/4) / (1 + g)`, and
  `3 - 2√2 ≈ 0.1716`.
* `observed_factor`: at `k = 11` the factor is `-0.1629` for `B = 2`.
* `pot_one_raise`: the value with one pot-limit raise by the formula of the game with one raise.

The proof of `rate_limit`: by the continuants `den` of the continued fraction, the ratio of two
consecutive differences of the approximants is `-α_{m+2} / (r_m r_{m+1})`, where the ratios `r_m` of
the denominators satisfy `r_{m+1} = 1 + α_{m+2} / r_m` and tend to `(1 + √2) / 2` (`ratio_cf`,
`abs_rr_sub`); and the ratio of consecutive errors has the same limit as that of consecutive
differences (`tendsto_ratio_error`).
-/

open Filter Topology

noncomputable section

namespace VNOpen.RaiseCor

open VNOpen.Raise

variable {B : ℝ}

/-! ## The numbers -/

/-- The values of limit betting with `B = 1` and `k = 0, 1, 2, 3` raises. -/
theorem numbers_limit_one : limitV 1 0 = 1 / 10 ∧ limitV 1 1 = 25 / 286 ∧
    limitV 1 2 = 725 / 8132 ∧ limitV 1 3 = 68525 / 770804 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [limitV, limitG, cf, limitA]

/-- The values of limit betting with `B = 2` and `k = 0, 1, 2, 3` raises. -/
theorem numbers_limit_two : limitV 2 0 = 1 / 9 ∧ limitV 2 1 = 8 / 81 ∧
    limitV 2 2 = 169 / 1683 ∧ limitV 2 3 = 5032 / 50229 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [limitV, limitG, cf, limitA]

/-- The values of pot-limit betting with `k = 0, 1, 2, 3` raises. -/
theorem numbers_pot : 1 / (9 + 8 * potG 0) = 1 / 9 ∧ 1 / (9 + 8 * potG 1) = 2 / 21 ∧
    1 / (9 + 8 * potG 2) = 19 / 195 ∧ 1 / (9 + 8 * potG 3) = 44 / 453 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [potG]

/-- The limit lies between the values with odd and with even numbers of raises. -/
lemma limit_bounds (hB : 0 < B) {Vinf : ℝ} (hV : Tendsto (limitV B) atTop (𝓝 Vinf)) (j k : ℕ) :
    limitV B (2 * j + 1) < Vinf ∧ Vinf < limitV B (2 * k) := by
  obtain ⟨V', hV', -, -, o3, o4⟩ := order_limit hB
  have hVV : V' = Vinf := tendsto_nhds_unique hV' hV
  rw [hVV] at o3 o4
  exact ⟨o3 j, o4 k⟩

/-- `V_∞(1) ≈ 0.08893`. -/
theorem approx_limit_one {Vinf : ℝ} (hV : Tendsto (limitV 1) atTop (𝓝 Vinf)) :
    |Vinf - 0.08893| < 0.000005 := by
  obtain ⟨h1, h2⟩ := limit_bounds one_pos hV 2 3
  have e1 : 0.088925 < limitV 1 (2 * 2 + 1) := by norm_num [limitV, limitG, cf, limitA]
  have e2 : limitV 1 (2 * 3) < 0.088935 := by norm_num [limitV, limitG, cf, limitA]
  rw [abs_lt]; constructor <;> linarith

/-- `V_∞(2) ≈ 0.10021`. -/
theorem approx_limit_two {Vinf : ℝ} (hV : Tendsto (limitV 2) atTop (𝓝 Vinf)) :
    |Vinf - 0.10021| < 0.000005 := by
  obtain ⟨h1, h2⟩ := limit_bounds two_pos hV 2 3
  have e1 : 0.100205 < limitV 2 (2 * 2 + 1) := by norm_num [limitV, limitG, cf, limitA]
  have e2 : limitV 2 (2 * 3) < 0.100215 := by norm_num [limitV, limitG, cf, limitA]
  rw [abs_lt]; constructor <;> linarith

/-- At `k = 11` the factor `(V_{k+1} - V_∞) / (V_k - V_∞)` is `-0.1629` for `B = 2`. -/
theorem observed_factor {Vinf : ℝ} (hV : Tendsto (limitV 2) atTop (𝓝 Vinf)) :
    |(limitV 2 12 - Vinf) / (limitV 2 11 - Vinf) - -0.1629| < 0.00005 := by
  obtain ⟨h1, h2⟩ := limit_bounds two_pos hV 8 9
  obtain ⟨h3, -⟩ := limit_bounds two_pos hV 5 0
  norm_num at h1 h2 h3
  have hneg : limitV 2 11 - Vinf < 0 := by linarith
  have e1 : limitV 2 12 + 0.16295 * limitV 2 11 < 1.16295 * limitV 2 17 := by
    norm_num [limitV, limitG, cf, limitA]
  have e2 : 1.16285 * limitV 2 18 < limitV 2 12 + 0.16285 * limitV 2 11 := by
    norm_num [limitV, limitG, cf, limitA]
  have l1 : -0.16295 < (limitV 2 12 - Vinf) / (limitV 2 11 - Vinf) := by
    rw [lt_div_iff_of_neg hneg]; linarith
  have l2 : (limitV 2 12 - Vinf) / (limitV 2 11 - Vinf) < -0.16285 := by
    rw [div_lt_iff_of_neg hneg]; linarith
  rw [abs_lt]; constructor <;> linarith

/-- With one raise the value of pot-limit betting is that of the formula `B² P² / ((1 + B) Θ)` with
`P = 2 + 2 B + R` and `Θ = B (4 + B) P² + (1 + B) (2 + B)² R` for a pot-sized bet `B = 2` and a
pot-sized raise `R = 6`. -/
theorem pot_one_raise : 1 / (9 + 8 * potG 1) =
    2 ^ 2 * (2 + 2 * 2 + 6) ^ 2 /
      ((1 + 2) * (2 * (4 + 2) * (2 + 2 * 2 + 6) ^ 2 + (1 + 2) * (2 + 2) ^ 2 * 6)) := by
  norm_num [potG]

/-! ## Ratios of errors and ratios of differences -/

/-- If `x_m → L` and the ratios of consecutive differences of `x` tend to `q`, `|q| < 1`, then the
ratios of the consecutive errors `x_m - L` tend to `q`. -/
lemma tendsto_ratio_error {x : ℕ → ℝ} {L q : ℝ} (hq : |q| < 1) (hx : Tendsto x atTop (𝓝 L))
    (hL : ∀ m, x m ≠ L) (hd : ∀ m, x (m + 1) ≠ x m)
    (hr : Tendsto (fun m => (x (m + 2) - x (m + 1)) / (x (m + 1) - x m)) atTop (𝓝 q)) :
    Tendsto (fun m => (x (m + 1) - L) / (x m - L)) atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ |q| + 2 * κ = 1 := ⟨(1 - |q|) / 2, by linarith, by ring⟩
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ κ / 2 ∧ 8 * δ ≤ ε * κ :=
    ⟨min (κ / 2) (ε * κ / 8), lt_min (by positivity) (by positivity), min_le_left _ _, by
      have := min_le_right (κ / 2) (ε * κ / 8); linarith⟩
  rw [Metric.tendsto_atTop] at hr
  obtain ⟨M, hM⟩ := hr δ hδ0
  refine ⟨M, fun m hm => ?_⟩
  -- differences
  have hdd : ∀ j, m ≤ j → |(x (j + 2) - x (j + 1)) - q * (x (j + 1) - x j)| ≤
      δ * |x (j + 1) - x j| := by
    intro j hj
    have h1 := hM j (hm.trans hj)
    rw [Real.dist_eq] at h1
    have h2 : x (j + 1) - x j ≠ 0 := sub_ne_zero.2 (hd j)
    have e : (x (j + 2) - x (j + 1)) - q * (x (j + 1) - x j) =
        ((x (j + 2) - x (j + 1)) / (x (j + 1) - x j) - q) * (x (j + 1) - x j) := by
      field_simp
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have hθ : ∀ j, m ≤ j → |x (j + 2) - x (j + 1)| ≤ (1 - κ) * |x (j + 1) - x j| := by
    intro j hj
    have h1 := hdd j hj
    have h2 : |x (j + 2) - x (j + 1)| ≤
        |(x (j + 2) - x (j + 1)) - q * (x (j + 1) - x j)| + |q * (x (j + 1) - x j)| := by
      have := abs_add_le ((x (j + 2) - x (j + 1)) - q * (x (j + 1) - x j)) (q * (x (j + 1) - x j))
      rwa [sub_add_cancel] at this
    rw [abs_mul] at h2
    have h3 : (δ + |q|) * |x (j + 1) - x j| ≤ (1 - κ) * |x (j + 1) - x j| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hgeo : ∀ n, |x (m + n + 1) - x (m + n)| ≤ |x (m + 1) - x m| * (1 - κ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hθ (m + n) (by omega)
      calc |x (m + (n + 1) + 1) - x (m + (n + 1))| = |x (m + n + 2) - x (m + n + 1)| := rfl
        _ ≤ (1 - κ) * |x (m + n + 1) - x (m + n)| := h1
        _ ≤ (1 - κ) * (|x (m + 1) - x m| * (1 - κ) ^ n) :=
            mul_le_mul_of_nonneg_left ih (by linarith [abs_nonneg q])
        _ = _ := by ring
  -- `y_j = (x_{j+1} - L) - q (x_j - L)`
  have hy : |(x (m + 1) - L) - q * (x m - L)| ≤ δ * |x (m + 1) - x m| / κ := by
    let y : ℕ → ℝ := fun n => (x (m + n + 1) - L) - q * (x (m + n) - L)
    have hyt : Tendsto y atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => x (m + n + 1)) atTop (𝓝 L) :=
        hx.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ m + n + 1)) tendsto_id)
      have h2 : Tendsto (fun n => x (m + n)) atTop (𝓝 L) :=
        hx.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ m + n)) tendsto_id)
      have h3 := (h1.sub_const L).sub ((h2.sub_const L).const_mul q)
      simpa using h3
    have hyd : ∀ n, dist (y n) (y (n + 1)) ≤ δ * |x (m + 1) - x m| * (1 - κ) ^ n := by
      intro n
      rw [dist_comm, Real.dist_eq]
      have e : y (n + 1) - y n =
          (x (m + n + 2) - x (m + n + 1)) - q * (x (m + n + 1) - x (m + n)) := by
        simp only [y]
        rw [show m + (n + 1) + 1 = m + n + 2 by omega, show m + (n + 1) = m + n + 1 by omega]
        ring
      rw [e]
      calc _ ≤ δ * |x (m + n + 1) - x (m + n)| := hdd (m + n) (by omega)
        _ ≤ δ * (|x (m + 1) - x m| * (1 - κ) ^ n) := mul_le_mul_of_nonneg_left (hgeo n) hδ0.le
        _ = _ := by ring
    have h := dist_le_of_le_geometric_of_tendsto₀ (1 - κ) (δ * |x (m + 1) - x m|) (by linarith) hyd
      hyt
    rw [Real.dist_eq, sub_zero, sub_sub_cancel] at h
    exact h
  have hxL : 0 < |x m - L| := abs_pos.2 (sub_ne_zero.2 (hL m))
  have hdm : |x (m + 1) - x m| ≤ 4 * |x m - L| := by
    have e : x (m + 1) - x m = ((x (m + 1) - L) - q * (x m - L)) + (q - 1) * (x m - L) := by ring
    have h1 : |x (m + 1) - x m| ≤
        |(x (m + 1) - L) - q * (x m - L)| + |(q - 1) * (x m - L)| := by
      conv_lhs => rw [e]
      exact abs_add_le _ _
    rw [abs_mul] at h1
    have h2 : |q - 1| ≤ 2 := by
      have := abs_lt.1 hq
      rw [abs_le]; constructor <;> linarith
    have h3 : δ * |x (m + 1) - x m| / κ ≤ 1 / 2 * |x (m + 1) - x m| := by
      rw [div_le_iff₀ hκ0]
      have := mul_le_mul_of_nonneg_right hδ1 (abs_nonneg (x (m + 1) - x m))
      linarith
    have h4 : |q - 1| * |x m - L| ≤ 2 * |x m - L| := mul_le_mul_of_nonneg_right h2 hxL.le
    linarith
  rw [Real.dist_eq]
  have e : (x (m + 1) - L) / (x m - L) - q = ((x (m + 1) - L) - q * (x m - L)) / (x m - L) := by
    have : x m - L ≠ 0 := sub_ne_zero.2 (hL m)
    field_simp
  rw [e, abs_div, div_lt_iff₀ hxL]
  calc |(x (m + 1) - L) - q * (x m - L)| ≤ δ * |x (m + 1) - x m| / κ := hy
    _ ≤ δ * (4 * |x m - L|) / κ := by gcongr
    _ < ε * |x m - L| := by
      rw [div_lt_iff₀ hκ0]
      have h1 : 8 * δ * |x m - L| ≤ ε * κ * |x m - L| := mul_le_mul_of_nonneg_right hδ2 hxL.le
      have h2 : 0 < δ * |x m - L| := mul_pos hδ0 hxL
      linarith

/-! ## Continuants -/

/-- The denominators of the approximants: `den α m i` is the continuant of
`α_{i+1}, …, α_{i+m-1}`. -/
def den (α : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, i => den α (m + 1) (i + 1) + α (i + 1) * den α m (i + 2)

lemma den_two (α : ℕ → ℝ) (m i : ℕ) :
    den α (m + 2) i = den α (m + 1) (i + 1) + α (i + 1) * den α m (i + 2) := rfl

lemma den_pos {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i) (m i : ℕ) : 0 < den α m i := by
  induction m using Nat.twoStepInduction generalizing i with
  | zero => exact one_pos
  | one => exact one_pos
  | more m ih1 ih2 =>
    rw [den_two]
    exact add_pos (ih2 _) (mul_pos (h0 _ (by omega)) (ih1 _))

/-- `1 + α_{i+1} / (1 + ⋯)` as a quotient of continuants. -/
lemma one_add_cf {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i) (m i : ℕ) :
    1 + cf α m (i + 1) = den α (m + 1) i / den α m (i + 1) := by
  induction m generalizing i with
  | zero => rw [cf_zero]; simp [den]
  | succ m ih =>
    rw [cf_succ, ih, den_two]
    have h1 := (den_pos h0 (m + 1) (i + 1)).ne'
    have h2 := (den_pos h0 m (i + 2)).ne'
    rw [show i + 1 + 1 = i + 2 from rfl]
    field_simp

/-- The recursion of the continuants at the other end. -/
lemma den_back (α : ℕ → ℝ) (m i : ℕ) :
    den α (m + 2) i = den α (m + 1) i + α (i + m + 1) * den α m i := by
  induction m using Nat.twoStepInduction generalizing i with
  | zero => simp [den]
  | one => simp [den, show i + 1 + 1 = i + 2 from rfl]; ring
  | more m ih1 ih2 =>
    rw [den_two α (m + 2) i, ih2 (i + 1), ih1 (i + 2), den_two α (m + 1) i, den_two α m i,
      show i + 1 + (m + 1) + 1 = i + (m + 2) + 1 by omega,
      show i + 2 + m + 1 = i + (m + 2) + 1 by omega]
    ring

/-- The differences of the approximants times the denominators. -/
def dif (α : ℕ → ℝ) (m i : ℕ) : ℝ :=
  (cf α (m + 1) i - cf α m i) * (den α m i * den α (m + 1) i)

lemma dif_zero (α : ℕ → ℝ) (i : ℕ) : dif α 0 i = α i := by
  simp [dif, den, cf]

lemma dif_succ {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i) (m i : ℕ) :
    dif α (m + 1) i = -α i * dif α m (i + 1) := by
  unfold dif
  have h1 := one_add_cf h0 m i
  have h2 := one_add_cf h0 (m + 1) i
  rw [cf_succ α (m + 1) i, cf_succ α m i]
  have d0 := (den_pos h0 m (i + 1)).ne'
  have d1 := (den_pos h0 (m + 1) (i + 1)).ne'
  have d2 := (den_pos h0 (m + 1) i).ne'
  have d3 := (den_pos h0 (m + 2) i).ne'
  have e1 : cf α m (i + 1) = den α (m + 1) i / den α m (i + 1) - 1 := by linarith
  have e2 : cf α (m + 1) (i + 1) = den α (m + 2) i / den α (m + 1) (i + 1) - 1 := by linarith
  rw [h1, h2, e1, e2]
  field_simp
  ring

lemma dif_back {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i) (m i : ℕ) :
    dif α (m + 1) i = -α (i + m + 1) * dif α m i := by
  induction m generalizing i with
  | zero => rw [dif_succ h0, dif_zero, dif_zero]; simp; ring
  | succ m ih =>
    rw [dif_succ h0 (m + 1) i, ih (i + 1), dif_succ h0 m i,
      show i + 1 + m + 1 = i + (m + 1) + 1 by omega]
    ring

/-- The ratio of consecutive differences of the approximants. -/
lemma ratio_cf {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i) (m i : ℕ) (hi : 1 ≤ i) :
    (cf α (m + 2) i - cf α (m + 1) i) / (cf α (m + 1) i - cf α m i) =
      -α (i + m + 1) / (den α (m + 1) i / den α m i * (den α (m + 2) i / den α (m + 1) i)) := by
  have d0 := (den_pos h0 m i).ne'
  have d1 := (den_pos h0 (m + 1) i).ne'
  have d2 := (den_pos h0 (m + 2) i).ne'
  have h := dif_back h0 m i
  have hne : cf α (m + 1) i - cf α m i ≠ 0 := by
    intro h1
    have h2 : dif α m i = 0 := by unfold dif; rw [h1, zero_mul]
    have h3 : ∀ m i, 1 ≤ i → dif α m i ≠ 0 := by
      intro m
      induction m with
      | zero => intro i hi; rw [dif_zero]; exact (h0 i hi).ne'
      | succ m ih =>
        intro i hi
        rw [dif_back h0]
        exact mul_ne_zero (neg_ne_zero.2 (h0 _ (by omega)).ne') (ih i hi)
    exact h3 m i hi h2
  unfold dif at h
  rw [div_eq_div_iff hne (by positivity)]
  have e : den α (m + 1) i / den α m i * (den α (m + 2) i / den α (m + 1) i) =
      den α (m + 2) i / den α m i := by field_simp
  rw [e]
  field_simp
  have h' : (cf α (m + 2) i - cf α (m + 1) i) * den α (m + 2) i * den α (m + 1) i =
      -(α (i + m + 1) * (cf α (m + 1) i - cf α m i) * den α m i) * den α (m + 1) i := by
    linear_combination h
  have := mul_right_cancel₀ d1 h'
  linarith

/-! ## The asymptotic factor of limit betting -/

/-- `|a_ℓ - 1/4| ≤ 1 / (4 ℓ + 2)`. -/
lemma abs_limitA_sub (hB : 0 < B) (ℓ : ℕ) : |limitA B ℓ - 1 / 4| ≤ 1 / (4 * ℓ + 2) := by
  have h1 : 0 < 2 + (2 * (ℓ : ℝ) + 1) * B := by positivity
  have h2 := limitA_lt hB ℓ
  have hℓ : (0 : ℝ) < 4 * ℓ + 2 := by positivity
  rw [abs_of_neg (by linarith)]
  unfold limitA
  set x := (1 + ℓ * B) / (2 + (2 * (ℓ : ℝ) + 1) * B) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x < 1 / 2 := by
    rw [hx, div_lt_div_iff₀ h1 (by norm_num)]; linarith
  have hx2 : 1 / 2 - x ≤ 1 / (4 * ℓ + 2) := by
    have e : 1 / 2 - x = B / (2 * (2 + (2 * (ℓ : ℝ) + 1) * B)) := by
      rw [hx]; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hℓ]
    nlinarith
  nlinarith

/-- The ratios of consecutive denominators of the approximants. -/
def rr (B : ℝ) (m : ℕ) : ℝ := den (limitA B) (m + 1) 1 / den (limitA B) m 1

lemma rr_zero (B : ℝ) : rr B 0 = 1 := by simp [rr, den]

lemma rr_succ (hB : 0 < B) (m : ℕ) : rr B (m + 1) = 1 + limitA B (m + 2) / rr B m := by
  have h0 : ∀ i, 1 ≤ i → 0 < limitA B i := fun i _ => limitA_pos hB i
  have d0 := (den_pos h0 m 1).ne'
  have d1 := (den_pos h0 (m + 1) 1).ne'
  unfold rr
  rw [den_back, show 1 + m + 1 = m + 2 by omega]
  field_simp

lemma one_le_rr (hB : 0 < B) (m : ℕ) : 1 ≤ rr B m := by
  induction m with
  | zero => rw [rr_zero]
  | succ m ih =>
    rw [rr_succ hB]
    have : 0 ≤ limitA B (m + 2) / rr B m := div_nonneg (limitA_pos hB _).le (by linarith)
    linarith

lemma sqrt_two_bounds : 1.41 < √2 ∧ √2 < 1.42 ∧ √2 * √2 = 2 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The ratios of the denominators tend to `(1 + √2) / 2`. -/
lemma abs_rr_sub (hB : 0 < B) (m : ℕ) : |rr B m - (1 + √2) / 2| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  induction m with
  | zero =>
    rw [rr_zero, abs_le]
    constructor <;> norm_num <;> linarith
  | succ m ih =>
    rw [rr_succ hB]
    set ρ := (1 + √2) / 2 with hρ
    have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith
    have hρ0 : ρ ≠ 0 := by linarith
    have hρ2 : ρ = 1 + 1 / 4 / ρ := by
      field_simp
      rw [hρ]
      linear_combination s3
    have hr1 := one_le_rr hB m
    have hr0 : rr B m ≠ 0 := by linarith
    have e : 1 + limitA B (m + 2) / rr B m - ρ =
        (limitA B (m + 2) - 1 / 4) / rr B m + 1 / 4 * ((ρ - rr B m) / (rr B m * ρ)) := by
      have : 1 + limitA B (m + 2) / rr B m - ρ = limitA B (m + 2) / rr B m - 1 / 4 / ρ := by
        linarith
      rw [this]
      field_simp
      ring
    have h1 : |(limitA B (m + 2) - 1 / 4) / rr B m| ≤ 1 / (4 * ((m : ℝ) + 1)) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < rr B m)]
      calc |limitA B (m + 2) - 1 / 4| / rr B m ≤ |limitA B (m + 2) - 1 / 4| :=
            div_le_self (abs_nonneg _) hr1
        _ ≤ 1 / (4 * ((m + 2 : ℕ) : ℝ) + 2) := abs_limitA_sub hB (m + 2)
        _ ≤ 1 / (4 * ((m : ℝ) + 1)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            push_cast; linarith
    have h2 : |1 / 4 * ((ρ - rr B m) / (rr B m * ρ))| ≤ 1 / (4 * ((m : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_sub_comm,
        abs_of_pos (by positivity : 0 < rr B m * ρ)]
      calc 1 / 4 * (|rr B m - ρ| / (rr B m * ρ)) ≤ 1 / 4 * |rr B m - ρ| := by
            refine mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) ?_) (by norm_num)
            nlinarith
        _ ≤ 1 / 4 * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 1 / (4 * ((m : ℝ) + 1)) := by rw [div_mul_div_comm, one_mul]
    rw [e]
    calc _ ≤ 1 / (4 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have e2 : 1 / (4 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) =
              1 / (2 * ((m : ℝ) + 1)) := by
            field_simp; norm_num
          rw [e2]
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith

lemma tendsto_one_div : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_rr (hB : 0 < B) : Tendsto (rr B) atTop (𝓝 ((1 + √2) / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun m => norm_nonneg _) (fun m => abs_rr_sub hB m) tendsto_one_div

lemma tendsto_limitA (hB : 0 < B) : Tendsto (limitA B) atTop (𝓝 (1 / 4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => (abs_limitA_sub hB m).trans ?_)
    tendsto_one_div
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The ratios of the consecutive differences of the continued fractions. -/
lemma tendsto_ratio_limitG (hB : 0 < B) :
    Tendsto (fun m => (limitG B (m + 2) - limitG B (m + 1)) / (limitG B (m + 1) - limitG B m)) atTop
      (𝓝 (-(3 - 2 * √2))) := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  have h0 : ∀ i, 1 ≤ i → 0 < limitA B i := fun i _ => limitA_pos hB i
  have e : ∀ m, (limitG B (m + 2) - limitG B (m + 1)) / (limitG B (m + 1) - limitG B m) =
      -limitA B (m + 2) / (rr B m * rr B (m + 1)) := by
    intro m
    have := ratio_cf h0 m 1 le_rfl
    rw [show 1 + m + 1 = m + 2 by omega] at this
    exact this
  simp_rw [e]
  have hq : -(3 - 2 * √2) = -(1 / 4) / ((1 + √2) / 2 * ((1 + √2) / 2)) := by
    have : (1 + √2) / 2 * ((1 + √2) / 2) ≠ 0 := by positivity
    rw [eq_div_iff this]
    linear_combination (1 / 4 + √2 / 2) * s3
  rw [hq]
  have hA : Tendsto (fun m => -limitA B (m + 2)) atTop (𝓝 (-(1 / 4))) :=
    ((tendsto_limitA hB).comp (tendsto_add_atTop_nat 2)).neg
  have hr1 : Tendsto (fun m => rr B (m + 1)) atTop (𝓝 ((1 + √2) / 2)) :=
    (tendsto_rr hB).comp (tendsto_add_atTop_nat 1)
  exact hA.div ((tendsto_rr hB).mul hr1) (by positivity)

/-- **The asymptotic factor.** The errors `V_k - V_∞` of limit betting shrink asymptotically by the
factor `-(3 - 2√2)`. -/
theorem rate_limit (hB : 0 < B) {Vinf : ℝ} (hV : Tendsto (limitV B) atTop (𝓝 Vinf)) :
    Tendsto (fun k => (limitV B (k + 1) - Vinf) / (limitV B k - Vinf)) atTop
      (𝓝 (-(3 - 2 * √2))) := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  obtain ⟨V', hV', -, -, o3, o4⟩ := order_limit hB
  have hVV : V' = Vinf := tendsto_nhds_unique hV' hV
  rw [hVV] at o3 o4
  have hL : ∀ m, limitV B m ≠ Vinf := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact (o4 k).ne'
    · exact (o3 k).ne
  have hd : ∀ m, limitV B (m + 1) ≠ limitV B m := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ((o3 k).trans (o4 k)).ne
    · exact ((o3 k).trans (o4 (k + 1))).ne'
  have hq : |-(3 - 2 * √2)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  refine tendsto_ratio_error hq hV hL hd ?_
  -- the ratios of the differences of the values
  have h0 : ∀ i, 1 ≤ i → 0 < limitA B i := fun i _ => limitA_pos hB i
  have h4 : ∀ i, 1 ≤ i → limitA B i ≤ 1 / 4 := fun i _ => (limitA_lt hB i).le
  obtain ⟨L, hL0, hLt⟩ := cf_tendsto h0 h4
  let N : ℝ → ℝ := fun g => (2 + B) ^ 2 * (1 + g) + B
  have hg0 : ∀ m, 0 ≤ limitG B m := fun m => cf_nonneg h0 m le_rfl
  have hN : ∀ g, 0 ≤ g → 0 < N g := fun g hg => by simp only [N]; positivity
  have hVN : ∀ m, limitV B m = B / N (limitG B m) := fun m => rfl
  have hdiff : ∀ m n, limitV B m - limitV B n =
      B * (2 + B) ^ 2 * (limitG B n - limitG B m) / (N (limitG B m) * N (limitG B n)) := by
    intro m n
    rw [hVN, hVN]
    have h1 := (hN _ (hg0 m)).ne'
    have h2 := (hN _ (hg0 n)).ne'
    rw [div_sub_div _ _ h1 h2]
    congr 1
    simp only [N]
    ring
  have e : ∀ m, (limitV B (m + 2) - limitV B (m + 1)) / (limitV B (m + 1) - limitV B m) =
      (limitG B (m + 2) - limitG B (m + 1)) / (limitG B (m + 1) - limitG B m) *
        (N (limitG B m) / N (limitG B (m + 2))) := by
    intro m
    have hne : limitG B (m + 1) - limitG B m ≠ 0 := by
      intro h
      refine hd m ?_
      rw [hVN, hVN, sub_eq_zero.1 h]
    have hne' : limitG B m - limitG B (m + 1) ≠ 0 := by
      rw [← neg_sub]; exact neg_ne_zero.2 hne
    rw [hdiff, hdiff]
    have n0 := (hN _ (hg0 m)).ne'
    have n1 := (hN _ (hg0 (m + 1))).ne'
    have n2 := (hN _ (hg0 (m + 2))).ne'
    have hB0 := hB.ne'
    have hB2 : (2 + B) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [e]
  have hNt : Tendsto (fun m => N (limitG B m)) atTop (𝓝 (N L)) := by
    have hc : Continuous N := by simp only [N]; fun_prop
    exact (hc.tendsto L).comp hLt
  have hNt2 : Tendsto (fun m => N (limitG B (m + 2))) atTop (𝓝 (N L)) :=
    hNt.comp (tendsto_add_atTop_nat 2)
  have h := (tendsto_ratio_limitG hB).mul (hNt.div hNt2 (hN L hL0).ne')
  rwa [div_self (hN L hL0).ne', mul_one] at h

/-- The map `g ↦ (1/4) / (1 + g)` has the fixed points `(√2 - 1) / 2` and `-(√2 + 1) / 2`, and
`-(3 - 2√2)` is their ratio; `3 - 2√2 ≈ 0.1716`. -/
theorem fixed_points :
    (∀ x : ℝ, 1 + x ≠ 0 → (1 / 4 / (1 + x) = x ↔ x = (√2 - 1) / 2 ∨ x = -(√2 + 1) / 2)) ∧
    (√2 - 1) / 2 / (-(√2 + 1) / 2) = -(3 - 2 * √2) ∧ |3 - 2 * √2 - 0.1716| < 0.00005 := by
  obtain ⟨s1, s2, s3⟩ := sqrt_two_bounds
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [div_eq_iff hx]
    have e : 1 / 4 = x * (1 + x) ↔ (x - (√2 - 1) / 2) * (x - -(√2 + 1) / 2) = 0 := by
      constructor
      · intro h; linear_combination -h - 1 / 4 * s3
      · intro h; linear_combination -h - 1 / 4 * s3
    rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have : -(√2 + 1) / 2 ≠ 0 := by
      have : 0 < √2 + 1 := by positivity
      intro h; linarith
    rw [div_eq_iff this]
    linear_combination s3
  · have h1 : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : √2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith

end VNOpen.RaiseCor
