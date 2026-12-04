import KuhnLean.VNGeneral.FgmPosBasic

/-!
# Lemma `lem:fgm-flat`

Let `0 < θ`, `b > 0`, write `s = 1 - 2t`, `g = t(1-t)` and `R = √(1 + θ s²)` for a hand `t`,
and let `J = [p, q] ⊆ [0,1]` be an interval of hands.

(a) `z_β = 0` on `J` iff there is `λ` with `u = λ s / R` and `w = -λ/(θ R)` on `J`; then
    `β = λ R⁻³/(b+1)` almost everywhere on `J`.
(b) `Δ_γ = 0` on `J` iff there is `μ` with `π = μ s/R - (1+s)` and `χ = 2g - μ/(θ R)` on `J`;
    then `γ = (1 - μ R⁻³)/(b+1)` almost everywhere on `J`.

The proof follows the paper: by the Lebesgue differentiation theorem the four functions
`u, w, π, χ` have the derivatives `-(2b+2)β`, `-(2b+2)β s`, `(2b+2)γ`, `(2b+2)γ s` almost
everywhere; `w R` (resp. `(χ - 2g) R`) is absolutely continuous with derivative 0 almost
everywhere on `J`, hence constant (`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`).
-/

namespace VNGeneral.FgmPosFlat

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmPosBasic

noncomputable section

/-- `R(t) = √(1 + θ(1-2t)²)`. -/
def R (θ t : ℝ) : ℝ := Real.sqrt (1 + θ * (1 - 2 * t) ^ 2)

lemma R_sq {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) : R θ t ^ 2 = 1 + θ * (1 - 2 * t) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma R_pos {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) : 0 < R θ t := Real.sqrt_pos.2 (by positivity)

lemma one_le_R {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) : 1 ≤ R θ t := by
  unfold R; rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (1 - 2 * t)]

lemma hasDerivAt_R {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    HasDerivAt (R θ) (-2 * θ * (1 - 2 * t) / R θ t) t := by
  have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    have := ((hasDerivAt_id t).const_mul 2).const_sub 1; simpa using this
  have h1 : HasDerivAt (fun t : ℝ => 1 + θ * (1 - 2 * t) ^ 2) (θ * (2 * (1 - 2 * t) * (-2))) t := by
    have := (h2.pow 2).const_mul θ |>.const_add 1
    convert this using 1; push_cast; ring
  have := h1.sqrt (by positivity)
  unfold R
  convert this using 1
  field_simp

lemma continuous_R (θ : ℝ) : Continuous (R θ) := by unfold R; fun_prop

/-- `u(t) = b∫_0^1 β - (2b+2)∫_0^t β`. -/
lemma u_eq_prim (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) (t : ℝ) :
    u b β t = b * (∫ x in (0:ℝ)..1, β x) - (2 * b + 2) * ∫ x in (0:ℝ)..t, β x := by
  unfold u
  rw [← intervalIntegral.integral_interval_sub_left (strat_ii hβ 0 1) (strat_ii hβ 0 t)]
  ring

lemma w_eq_prim (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) (t : ℝ) :
    w b β t = b * (∫ x in (0:ℝ)..1, β x * (1 - 2 * x)) -
      (2 * b + 2) * ∫ x in (0:ℝ)..t, β x * (1 - 2 * x) := by
  unfold w
  rw [← intervalIntegral.integral_interval_sub_left (strat_ii_s hβ 0 1) (strat_ii_s hβ 0 t)]
  ring

lemma piF_eq_prim (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) (t : ℝ) :
    piF b γ t = (2 * b + 2) * (∫ y in (0:ℝ)..t, γ y) - (b + 2) * ∫ y in (0:ℝ)..1, γ y := by
  unfold piF
  rw [← intervalIntegral.integral_interval_sub_left (strat_ii hγ 0 1) (strat_ii hγ 0 t)]
  ring

lemma chi_eq_prim (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) (t : ℝ) :
    chi b γ t = (2 * b + 2) * (∫ y in (0:ℝ)..t, γ y * (1 - 2 * y)) -
      (b + 2) * ∫ y in (0:ℝ)..1, γ y * (1 - 2 * y) := by
  unfold chi
  rw [← intervalIntegral.integral_interval_sub_left (strat_ii_s hγ 0 1) (strat_ii_s hγ 0 t)]
  ring

/-- Absolute continuity of `t ↦ c + k ∫_p^t f`. -/
lemma ac_prim {f : ℝ → ℝ} (hf : ∀ a c, IntervalIntegrable f volume a c) (c0 k p q : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => c0 + k * ∫ x in p..t, f x) p q := by
  have h1 : AbsolutelyContinuousOnInterval (fun t => ∫ x in p..t, f x) p q :=
    (hf p q).absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c0) p q :=
    (LipschitzWith.const (α := ℝ) c0).lipschitzOnWith.absolutelyContinuousOnInterval
  exact h0.add (h1.const_mul k)

lemma ac_of_eq {F G : ℝ → ℝ} {p q : ℝ} (hG : AbsolutelyContinuousOnInterval G p q)
    (h : ∀ t, F t = G t) : AbsolutelyContinuousOnInterval F p q := by
  have : F = G := funext h
  rw [this]; exact hG

/-- A function absolutely continuous on `[p,q]` with derivative 0 almost everywhere on `(p,q)` is
constant on `[p,q]`. -/
lemma const_of_ae {F : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hF : AbsolutelyContinuousOnInterval F p q)
    (hd : ∀ᵐ y, y ∈ Ioo p q → HasDerivAt F 0 y) : ∃ C, ∀ y ∈ Icc p q, F y = C := by
  have := hF.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hd, ae_ne p, ae_ne q] with y h1 h2 h3 hy
    rw [uIcc_of_le hpq] at hy
    exact h1 ⟨lt_of_le_of_ne hy.1 (Ne.symm h2), lt_of_le_of_ne hy.2 h3⟩)
  rwa [uIcc_of_le hpq] at this

lemma ae_deriv_prim {f : ℝ → ℝ} (hf : ∀ a c, IntervalIntegrable f volume a c) :
    ∀ᵐ y, y ∈ Icc (0:ℝ) 1 → HasDerivAt (fun t => ∫ x in (0:ℝ)..t, f x) (f y) y := by
  filter_upwards [(hf 0 1).ae_hasDerivAt_integral] with y hy hy01
  rw [uIcc_of_le zero_le_one] at hy
  exact hy hy01 0 (by simp)

/-- Lemma `lem:fgm-flat`(a), the substantial direction. -/
theorem flat_a_of_zero {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hz : ∀ y ∈ Icc p q, z θ b β y = 0) :
    ∃ l : ℝ, (∀ y ∈ Icc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) ∧
      ∀ᵐ y, y ∈ Icc p q → β y = l / R θ y ^ 3 / (b + 1) := by
  rcases lt_or_ge q p with hqp | hpq
  · refine ⟨0, fun y hy => absurd (hy.1.trans hy.2) (not_le.2 hqp), ?_⟩
    exact Eventually.of_forall fun y hy => absurd (hy.1.trans hy.2) (not_le.2 hqp)
  have hθ0 := hθ.le
  -- derivatives almost everywhere on the interior
  have key : ∀ᵐ y, y ∈ Ioo p q →
      β y = -(2 * θ * w b β y) / ((2 * b + 2) * R θ y ^ 2) ∧
      HasDerivAt (w b β) (-(2 * b + 2) * (β y * (1 - 2 * y))) y := by
    filter_upwards [ae_deriv_prim (strat_ii hβ), ae_deriv_prim (strat_ii_s hβ)]
      with y hU hS hy
    have hy01 : y ∈ Icc (0:ℝ) 1 := ⟨hp.trans hy.1.le, hy.2.le.trans hq⟩
    have hu : HasDerivAt (u b β) (-(2 * b + 2) * β y) y := by
      have := ((hU hy01).const_mul (2 * b + 2)).const_sub (b * ∫ x in (0:ℝ)..1, β x)
      convert this using 1
      · funext t; exact u_eq_prim b hβ t
      · ring
    have hw : HasDerivAt (w b β) (-(2 * b + 2) * (β y * (1 - 2 * y))) y := by
      have := ((hS hy01).const_mul (2 * b + 2)).const_sub
        (b * ∫ x in (0:ℝ)..1, β x * (1 - 2 * x))
      convert this using 1
      · funext t; exact w_eq_prim b hβ t
      · ring
    have hs : HasDerivAt (fun t : ℝ => θ * (1 - 2 * t)) (θ * (-2)) y := by
      have := ((hasDerivAt_id y).const_mul 2).const_sub 1 |>.const_mul θ
      simpa using this
    have hF := hu.add (hs.mul hw)
    have hF0 : (fun t => u b β t + θ * (1 - 2 * t) * w b β t) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨hp.trans ht.1.le, ht.2.le.trans hq⟩
      rw [← FgmPosBasic.z_eq θ b hβ ht01]; exact hz t (Ioo_subset_Icc_self ht)
    have h0 := hF.unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hF0)
    refine ⟨?_, hw⟩
    have hR := R_sq hθ0 y
    have hRp := R_pos hθ0 y
    rw [eq_div_iff (by positivity), hR]
    linear_combination (-1) * h0
  -- `w R` is constant
  set G := fun t => w b β t * R θ t with hGdef
  have hGac : AbsolutelyContinuousOnInterval G p q := by
    have hw : AbsolutelyContinuousOnInterval (w b β) p q :=
      ac_of_eq (ac_prim (strat_ii_s hβ) (w b β p) (-(2 * b + 2)) p q) (fun t => by
        rw [w_eq_prim b hβ t, w_eq_prim b hβ p,
          ← intervalIntegral.integral_add_adjacent_intervals (strat_ii_s hβ 0 p)
            (strat_ii_s hβ p t)]
        ring)
    have hR : AbsolutelyContinuousOnInterval (R θ) p q :=
      ContDiffOn.absolutelyContinuousOnInterval (by
        unfold R
        exact ((by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 1 + θ * (1 - 2 * t) ^ 2)).sqrt
          (fun t => ne_of_gt (by positivity))).contDiffOn)
    exact hw.mul hR
  have hGd : ∀ᵐ y, y ∈ Ioo p q → HasDerivAt G 0 y := by
    filter_upwards [key] with y hk hy
    obtain ⟨hβy, hw⟩ := hk hy
    have := hw.mul (hasDerivAt_R hθ0 y)
    convert this using 1
    have hR := R_sq hθ0 y
    have hRp := R_pos hθ0 y
    rw [hβy]
    field_simp
    ring
  obtain ⟨C, hC⟩ := const_of_ae hpq hGac hGd
  have hwC : ∀ y ∈ Icc p q, w b β y = -(-θ * C) / (θ * R θ y) := by
    intro y hy
    have := hC y hy
    have hRp := R_pos hθ0 y
    simp only [hGdef] at this
    field_simp
    linear_combination this
  refine ⟨-θ * C, fun y hy => ⟨?_, hwC y hy⟩, ?_⟩
  · have hy01 : y ∈ Icc (0:ℝ) 1 := ⟨hp.trans hy.1, hy.2.trans hq⟩
    have h1 := hz y hy
    rw [FgmPosBasic.z_eq θ b hβ hy01, hwC y hy] at h1
    have hRp := R_pos hθ0 y
    field_simp at h1 ⊢
    linear_combination h1
  · filter_upwards [key, ae_ne p, ae_ne q] with y hk h1 h2 hy
    obtain ⟨hβy, -⟩ := hk ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩
    rw [hβy, hwC y hy]
    have hR := R_sq hθ0 y
    have hRp := R_pos hθ0 y
    field_simp

/-- The derivative of `A`. -/
lemma hasDerivAt_A (θ x : ℝ) :
    HasDerivAt (A θ) (-2 - 2 * θ * ((1 - 2 * x) ^ 2 - 2 * (x * (1 - x)))) x := by
  have e1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have e0 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
    have := ((hasDerivAt_id x).const_mul 2).const_sub 1; simpa using this
  have e2 := ((e0.mul (hasDerivAt_id x)).const_mul θ).const_sub 1
  have := (e1.const_mul 2).mul e2
  unfold A
  convert this using 1 <;> first
    | (funext t; simp only [Pi.mul_apply, id]; ring)
    | (simp only [Pi.mul_apply, id]; ring)

lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (1 - 2 * x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * x) x := by
    have := (hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)
    convert this using 1; norm_num
  have e : g = fun t : ℝ => t - t ^ 2 := by funext t; unfold g; ring
  rw [e]; exact h1

/-- Lemma `lem:fgm-flat`(b), the substantial direction. -/
theorem flat_b_of_zero {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hΔ : ∀ x ∈ Icc p q, Δ θ b γ x = 0) :
    ∃ m : ℝ, (∀ x ∈ Icc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
      ∀ᵐ x, x ∈ Icc p q → γ x = (1 - m / R θ x ^ 3) / (b + 1) := by
  rcases lt_or_ge q p with hqp | hpq
  · refine ⟨0, fun y hy => absurd (hy.1.trans hy.2) (not_le.2 hqp), ?_⟩
    exact Eventually.of_forall fun y hy => absurd (hy.1.trans hy.2) (not_le.2 hqp)
  have hθ0 := hθ.le
  have key : ∀ᵐ x, x ∈ Ioo p q →
      γ x = (2 * θ * chi b γ x - (-2 - 2 * θ * ((1 - 2 * x) ^ 2 - 2 * (x * (1 - x))))) /
        ((2 * b + 2) * R θ x ^ 2) ∧
      HasDerivAt (chi b γ) ((2 * b + 2) * (γ x * (1 - 2 * x))) x := by
    filter_upwards [ae_deriv_prim (strat_ii hγ), ae_deriv_prim (strat_ii_s hγ)]
      with x hP hQ hx
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hp.trans hx.1.le, hx.2.le.trans hq⟩
    have hpi : HasDerivAt (piF b γ) ((2 * b + 2) * γ x) x := by
      have := ((hP hx01).const_mul (2 * b + 2)).sub_const ((b + 2) * ∫ y in (0:ℝ)..1, γ y)
      convert this using 1
      funext t; exact piF_eq_prim b hγ t
    have hchi : HasDerivAt (chi b γ) ((2 * b + 2) * (γ x * (1 - 2 * x))) x := by
      have := ((hQ hx01).const_mul (2 * b + 2)).sub_const
        ((b + 2) * ∫ y in (0:ℝ)..1, γ y * (1 - 2 * y))
      convert this using 1
      funext t; exact chi_eq_prim b hγ t
    have hs : HasDerivAt (fun t : ℝ => θ * (1 - 2 * t)) (θ * (-2)) x := by
      have := ((hasDerivAt_id x).const_mul 2).const_sub 1 |>.const_mul θ
      simpa using this
    have hF := ((hasDerivAt_A θ x).add hpi).add (hs.mul hchi)
    have hF0 : (fun t => A θ t + piF b γ t + θ * (1 - 2 * t) * chi b γ t) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨hp.trans ht.1.le, ht.2.le.trans hq⟩
      rw [← FgmPosBasic.Δ_eq θ b hγ ht01]; exact hΔ t (Ioo_subset_Icc_self ht)
    have h0 := hF.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hF0)
    refine ⟨?_, hchi⟩
    have hR := R_sq hθ0 x
    have hRp := R_pos hθ0 x
    rw [eq_div_iff (by positivity), hR]
    linear_combination h0
  set G := fun t => (chi b γ t - 2 * g t) * R θ t with hGdef
  have hGac : AbsolutelyContinuousOnInterval G p q := by
    have hc : AbsolutelyContinuousOnInterval (chi b γ) p q :=
      ac_of_eq (ac_prim (strat_ii_s hγ) (chi b γ p) (2 * b + 2) p q) (fun t => by
        rw [chi_eq_prim b hγ t, chi_eq_prim b hγ p,
          ← intervalIntegral.integral_add_adjacent_intervals (strat_ii_s hγ 0 p)
            (strat_ii_s hγ p t)]
        ring)
    have hg : AbsolutelyContinuousOnInterval (fun t => 2 * g t) p q :=
      ContDiffOn.absolutelyContinuousOnInterval (by unfold g; fun_prop)
    have hR : AbsolutelyContinuousOnInterval (R θ) p q :=
      ContDiffOn.absolutelyContinuousOnInterval (by
        unfold R
        exact ((by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 1 + θ * (1 - 2 * t) ^ 2)).sqrt
          (fun t => ne_of_gt (by positivity))).contDiffOn)
    exact (hc.sub hg).mul hR
  have hGd : ∀ᵐ x, x ∈ Ioo p q → HasDerivAt G 0 x := by
    filter_upwards [key] with x hk hx
    obtain ⟨hγx, hchi⟩ := hk hx
    have := (hchi.sub ((hasDerivAt_g x).const_mul 2)).mul (hasDerivAt_R hθ0 x)
    convert this using 1
    have hR := R_sq hθ0 x
    have hRp := R_pos hθ0 x
    simp only [Pi.sub_apply]
    rw [hγx]
    field_simp
    rw [hR]
    unfold g
    ring
  obtain ⟨C, hC⟩ := const_of_ae hpq hGac hGd
  have hchiC : ∀ x ∈ Icc p q, chi b γ x = 2 * g x - (-θ * C) / (θ * R θ x) := by
    intro x hx
    have := hC x hx
    have hRp := R_pos hθ0 x
    simp only [hGdef] at this
    field_simp
    linear_combination this
  refine ⟨-θ * C, fun x hx => ⟨?_, hchiC x hx⟩, ?_⟩
  · have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hp.trans hx.1, hx.2.trans hq⟩
    have h1 := hΔ x hx
    rw [FgmPosBasic.Δ_eq θ b hγ hx01, hchiC x hx] at h1
    have hRp := R_pos hθ0 x
    unfold A g at h1
    field_simp at h1 ⊢
    linear_combination h1
  · filter_upwards [key, ae_ne p, ae_ne q] with x hk h1 h2 hx
    obtain ⟨hγx, -⟩ := hk ⟨lt_of_le_of_ne hx.1 (Ne.symm h1), lt_of_le_of_ne hx.2 h2⟩
    rw [hγx, hchiC x hx]
    have hR := R_sq hθ0 x
    have hRp := R_pos hθ0 x
    unfold g
    field_simp
    rw [show R θ x ^ 3 = R θ x * R θ x ^ 2 by ring, hR]
    ring

/-- **Lemma `lem:fgm-flat`(a)**: `z_β = 0` on `J = [p,q] ⊆ [0,1]` iff `u = λ s/R` and
`w = -λ/(θR)` on `J` for some `λ`. -/
theorem lem_fgm_flat_a {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    (∀ y ∈ Icc p q, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ Icc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y) := by
  constructor
  · intro hz
    obtain ⟨l, hl, -⟩ := flat_a_of_zero hθ hb hβ hp hq hz
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩ y hy
    have hy01 : y ∈ Icc (0:ℝ) 1 := ⟨hp.trans hy.1, hy.2.trans hq⟩
    rw [FgmPosBasic.z_eq θ b hβ hy01, (hl y hy).1, (hl y hy).2]
    have hRp := R_pos hθ.le y
    field_simp
    ring

/-- **Lemma `lem:fgm-flat`(b)**: `Δ_γ = 0` on `J = [p,q] ⊆ [0,1]` iff `π = μ s/R - (1+s)` and
`χ = 2g - μ/(θR)` on `J` for some `μ`. -/
theorem lem_fgm_flat_b {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    (∀ x ∈ Icc p q, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ Icc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x) := by
  constructor
  · intro hΔ
    obtain ⟨m, hm, -⟩ := flat_b_of_zero hθ hb hγ hp hq hΔ
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩ x hx
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hp.trans hx.1, hx.2.trans hq⟩
    rw [FgmPosBasic.Δ_eq θ b hγ hx01, (hm x hx).1, (hm x hx).2]
    have hRp := R_pos hθ.le x
    unfold A g
    field_simp
    ring

end

end VNGeneral.FgmPosFlat
