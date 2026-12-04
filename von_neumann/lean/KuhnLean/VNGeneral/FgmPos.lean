import KuhnLean.VNGeneral.FgmPosEq

/-!
# Theorem `thm:fgmpos`: uniqueness, (a), (c), (e)

Positive dependence `0 < θ ≤ 1`, bet `b > 0`, FGM density `h(x,y) = 1 + θ(1-2x)(1-2y)`.

* `thm_fgmpos_b_unique` : every equilibrium equals `(β*, γ*)` almost everywhere on `[0,1]`
  (Theorem `thm:fgmpos`(b), uniqueness); with `FgmPosEq.thm_fgmpos_b_exists` this is (b).
* `thm_fgmpos_a` : `(eq:pos)` has exactly one solution with `0 < m₁ < 1/2 < m₂ < 1`
  (existence under the Poincaré–Miranda theorem, an explicit hypothesis `H_PoincareMiranda`).
* `thm_fgmpos_c` : no optimal strategy of either player is pure, and no equilibrium is pure.
* `thm_fgmpos_e` : the limit `θ → 0`.
-/

namespace VNGeneral.FgmPos

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmPosBasic
  VNGeneral.FgmPosFlat VNGeneral.FgmPosEq

noncomputable section

lemma ae_mu_iff {P : ℝ → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → P x := by
  unfold μ; exact ae_restrict_iff' measurableSet_Icc

lemma cont_prim {f : ℝ → ℝ} (hf : IsStrategy f) : Continuous fun t => ∫ x in (0:ℝ)..t, f x :=
  intervalIntegral.continuous_primitive (strat_ii hf) 0

lemma cont_prim_s {f : ℝ → ℝ} (hf : IsStrategy f) :
    Continuous fun t => ∫ x in (0:ℝ)..t, f x * (1 - 2 * x) :=
  intervalIntegral.continuous_primitive (strat_ii_s hf) 0

lemma integral_s (a c : ℝ) : ∫ x in a..c, (1 - 2 * x) = g c - g a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_g x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- If `σ` is a strategy strictly between 0 and 1 on `[p,q]` and no strategy `τ` gains
`∫ (τ - σ) f > 0`, then `f = 0` on `[p,q]` (for `f` continuous there). -/
lemma zero_of_perturb {σ f F : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hσ : IsStrategy σ) (hσm : ∀ x ∈ Ioo p q, 0 < σ x ∧ σ x < 1) (hF : Continuous F)
    (hFf : ∀ x ∈ Icc (0:ℝ) 1, F x = f x)
    (hint : ∀ τ, IsStrategy τ → Integrable (fun x => τ x * f x) μ)
    (hle : ∀ τ, IsStrategy τ → ∫ x, (τ x - σ x) * f x ∂μ ≤ 0) :
    ∀ x ∈ Icc p q, f x = 0 := by
  set τ : ℝ → ℝ := fun x => if x ∈ Icc p q then (if 0 < F x then 1 else if F x < 0 then 0
    else σ x) else σ x with hτdef
  have hτ : IsStrategy τ := by
    refine ⟨Measurable.ite measurableSet_Icc (Measurable.ite
      (measurableSet_lt measurable_const hF.measurable) measurable_const
      (Measurable.ite (measurableSet_lt hF.measurable measurable_const) measurable_const hσ.1))
      hσ.1, fun x => ?_⟩
    have := hσ.2 x
    simp only [hτdef]; split_ifs <;> constructor <;> linarith
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (τ x - σ x) * f x := by
    intro x hx
    rw [← hFf x hx]
    simp only [hτdef]
    split_ifs with h1 h2 h3
    · have := (hσ.2 x).2; exact mul_nonneg (by linarith) h2.le
    · have := (hσ.2 x).1; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h3.le
    · simp
    · simp
  have h0 : ∫ x, (τ x - σ x) * f x ∂μ = 0 :=
    le_antisymm (hle τ hτ) (integral_nonneg_of_ae (ae_mu_iff.2 (Eventually.of_forall hnn)))
  have hi : Integrable (fun x => (τ x - σ x) * f x) μ :=
    ((hint τ hτ).sub (hint σ hσ)).congr (Eventually.of_forall fun x => by simp; ring)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_mu_iff.2 (Eventually.of_forall hnn)) hi).1 h0
  have hF0 : F =ᵐ[volume.restrict (Icc p q)] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have := ae_mu_iff.1 hz
    filter_upwards [this, ae_ne p, ae_ne q] with x hx hnp hnq hxM
    have hxO : x ∈ Ioo p q := ⟨lt_of_le_of_ne hxM.1 (Ne.symm hnp), lt_of_le_of_ne hxM.2 hnq⟩
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hp.trans hxM.1, hxM.2.trans hq⟩
    have hx' := hx hx01
    simp only [Pi.zero_apply, hτdef, if_pos hxM] at hx'
    rw [← hFf x hx01] at hx'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h] at hx'
      have := (hσm x hxO).1
      have : (0 - σ x) * F x ≠ 0 := mul_ne_zero (by linarith) h.ne
      exact this hx'
    · rw [if_pos h] at hx'
      have := (hσm x hxO).2
      have : (1 - σ x) * F x ≠ 0 := mul_ne_zero (by linarith) h.ne'
      exact this hx'
  intro x hx
  have := Measure.eqOn_Icc_of_ae_eq volume hpq.ne hF0 hF.continuousOn continuousOn_const hx
  rw [← hFf x ⟨hp.trans hx.1, hx.2.trans hq⟩]; exact this


section unique

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2) (He : EqPos θ b m1 m2)
include H He

/-- In an equilibrium all the relevant payoffs equal `V`. -/
lemma eq_values {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    W θ b β (gammaS θ b m1 m2) = W θ b β γ ∧ W θ b (betaS θ b m1 m2) γ = W θ b β γ ∧
    W θ b β γ = Vpos θ b m1 m2 := by
  obtain ⟨hβ, hγ, h1, h2⟩ := hE
  obtain ⟨-, -, -, -, c1, c2, -, -⟩ := thm_fgmpos_b_exists H He
  have a1 := c1 γ hγ; have a2 := c2 β hβ
  have a3 := h1 _ (isStrategy_betaS H); have a4 := h2 _ (isStrategy_gammaS H)
  refine ⟨by linarith, by linarith, by linarith⟩

lemma off_middle_beta {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    ∀ᵐ x ∂μ, (x < m1 ∨ m2 < x) → β x = 1 := by
  obtain ⟨e1, -, e3⟩ := eq_values H He hE
  have hβ := hE.1
  have hd := W_sub_W_bet θ b (isStrategy_betaS H) hβ (isStrategy_gammaS H)
  rw [e1, e3, ← W_star_eq H He] at hd
  have hnn : ∀ x ∈ Icc (0:ℝ) 1,
      0 ≤ -((β x - betaS θ b m1 m2 x) * Δ θ b (gammaS θ b m1 m2) x) :=
    fun x hx => neg_nonneg.2 (bet_pointwise H He hβ hx)
  have hi : Integrable (fun x => -((β x - betaS θ b m1 m2 x) * Δ θ b (gammaS θ b m1 m2) x)) μ :=
    ((integrable_bet θ b hβ (isStrategy_gammaS H)).sub
      (integrable_bet θ b (isStrategy_betaS H) (isStrategy_gammaS H))).neg.congr
      (Eventually.of_forall fun x => by simp; ring)
  have h0 : ∫ x, -((β x - betaS θ b m1 m2 x) * Δ θ b (gammaS θ b m1 m2) x) ∂μ = 0 := by
    rw [integral_neg]; linarith
  have hz := ae_mu_iff.1
    ((integral_eq_zero_iff_of_nonneg_ae (ae_mu_iff.2 (Eventually.of_forall hnn)) hi).1 h0)
  rw [ae_mu_iff]
  filter_upwards [hz] with x hx hx01 hout
  have hx' := hx hx01
  simp only [Pi.zero_apply, neg_eq_zero] at hx'
  rcases hout with h | h
  · have hp := (Δ_low_pos H He ⟨hx01.1, h.le⟩).2 h
    have : β x - betaS θ b m1 m2 x = 0 := (mul_eq_zero.1 hx').resolve_right hp.ne'
    simp only [betaS, if_pos h] at this; linarith
  · have hp := (Δ_high_pos H He ⟨h.le, hx01.2⟩).2 h
    have : β x - betaS θ b m1 m2 x = 0 := (mul_eq_zero.1 hx').resolve_right hp.ne'
    simp only [betaS, if_neg (by linarith [hm12 H] : ¬ x < m1), if_neg (not_lt.2 h.le)] at this
    linarith

lemma off_middle_gamma {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    ∀ᵐ y ∂μ, (y < m1 → γ y = 0) ∧ (m2 < y → γ y = 1) := by
  obtain ⟨-, e2, e3⟩ := eq_values H He hE
  have hγ := hE.2.1
  have hd := W_sub_W_call θ b (isStrategy_betaS H) (isStrategy_gammaS H) hγ
  rw [e2, e3, ← W_star_eq H He] at hd
  have hnn : ∀ y ∈ Icc (0:ℝ) 1,
      0 ≤ (γ y - gammaS θ b m1 m2 y) * z θ b (betaS θ b m1 m2) y :=
    fun y hy => call_pointwise H He hγ hy
  have hi : Integrable (fun y => (γ y - gammaS θ b m1 m2 y) * z θ b (betaS θ b m1 m2) y) μ :=
    ((integrable_call θ b (isStrategy_betaS H) hγ).sub
      (integrable_call θ b (isStrategy_betaS H) (isStrategy_gammaS H))).congr
      (Eventually.of_forall fun x => by simp; ring)
  have h0 : ∫ y, (γ y - gammaS θ b m1 m2 y) * z θ b (betaS θ b m1 m2) y ∂μ = 0 := by linarith
  have hz := ae_mu_iff.1
    ((integral_eq_zero_iff_of_nonneg_ae (ae_mu_iff.2 (Eventually.of_forall hnn)) hi).1 h0)
  rw [ae_mu_iff]
  filter_upwards [hz] with y hy hy01
  have hy' := hy hy01
  simp only [Pi.zero_apply] at hy'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := (z_low_pos H He ⟨hy01.1, h.le⟩).2 h
    have : γ y - gammaS θ b m1 m2 y = 0 := (mul_eq_zero.1 hy').resolve_right hp.ne'
    simp only [gammaS, if_pos h] at this; linarith
  · have hp := (z_high_neg H He ⟨h.le, hy01.2⟩).2 h
    have : γ y - gammaS θ b m1 m2 y = 0 := (mul_eq_zero.1 hy').resolve_right hp.ne
    simp only [gammaS, if_neg (by linarith [hm12 H] : ¬ y < m1), if_neg (not_lt.2 h.le)] at this
    linarith

omit He in
lemma integral_one_low {β : ℝ → ℝ} (hβ1 : ∀ᵐ x ∂μ, (x < m1 ∨ m2 < x) → β x = 1) :
    ∫ x in (0:ℝ)..m1, β x * (1 - 2 * x) = g m1 ∧
      ∫ x in m2..1, β x * (1 - 2 * x) = -g m2 := by
  have h := ae_mu_iff.1 hβ1
  constructor
  · rw [intervalIntegral.integral_congr_ae (g := fun x => 1 - 2 * x), integral_s]
    · unfold g; ring
    · filter_upwards [h, ae_ne m1] with x hx hne hxI
      rw [uIoc_of_le H.h1.le] at hxI
      rw [hx ⟨hxI.1.le, by linarith [hxI.2, H.h12]⟩
        (Or.inl (lt_of_le_of_ne hxI.2 hne)), one_mul]
  · rw [intervalIntegral.integral_congr_ae (g := fun x => 1 - 2 * x), integral_s]
    · unfold g; ring
    · filter_upwards [h] with x hx hxI
      rw [uIoc_of_le H.h21.le] at hxI
      rw [hx ⟨by linarith [hxI.1, H.h2], hxI.2⟩ (Or.inr hxI.1), one_mul]

/-- **Theorem `thm:fgmpos`(b), uniqueness, first player**. -/
theorem unique_beta {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    ∀ᵐ x ∂μ, β x = betaS θ b m1 m2 x := by
  obtain ⟨e1, -, e3⟩ := eq_values H He hE
  have hβ := hE.1
  have hoff := off_middle_beta H He hE
  have hθ0 := H.hθ.le
  -- `z_β = 0` on the middle interval
  have hz0 : ∀ y ∈ Icc m1 m2, z θ b β y = 0 := by
    have := zero_of_perturb (σ := gammaS θ b m1 m2) (f := fun y => -z θ b β y)
      (F := fun y => -(u b β y + θ * (1 - 2 * y) * w b β y)) (by linarith [H.h12, H.h2])
      H.h1.le H.h21.le (isStrategy_gammaS H)
      (fun x hx => by
        have := gammaMid_mem H x
        simp only [gammaS, if_neg (not_lt.2 hx.1.le), if_pos hx.2]
        exact this)
      (by
        have cu : Continuous (u b β) := by
          rw [show u b β = _ from funext (u_eq_prim b hβ)]
          exact continuous_const.sub (continuous_const.mul (cont_prim hβ))
        have cw : Continuous (w b β) := by
          rw [show w b β = _ from funext (w_eq_prim b hβ)]
          exact continuous_const.sub (continuous_const.mul (cont_prim_s hβ))
        exact (cu.add ((by fun_prop : Continuous fun y : ℝ => θ * (1 - 2 * y)).mul cw)).neg)
      (fun x hx => by simp only [FgmPosBasic.z_eq θ b hβ hx])
      (fun τ hτ => (integrable_call θ b hβ hτ).neg.congr
        (Eventually.of_forall fun x => by simp))
      (fun τ hτ => by
        have h1 := W_sub_W_call θ b hβ (isStrategy_gammaS H) hτ
        have h2 := hE.2.2.2 τ hτ
        have : ∫ x, (τ x - gammaS θ b m1 m2 x) * -z θ b β x ∂μ =
            -∫ x, (τ x - gammaS θ b m1 m2 x) * z θ b β x ∂μ := by
          rw [← integral_neg]; congr 1; funext x; ring
        rw [this]; linarith)
    intro y hy; have := this y hy; linarith
  obtain ⟨l, hl, hβae⟩ := flat_a_of_zero H.hθ H.hb hβ H.h1.le H.h21.le hz0
  -- identify `l = λ`
  obtain ⟨i1, i2⟩ := integral_one_low H hoff
  have hT := intervalIntegral.integral_add_adjacent_intervals (strat_ii_s hβ 0 m2)
    (strat_ii_s hβ m2 1)
  set T1 := ∫ x in (0:ℝ)..1, β x * (1 - 2 * x)
  have w1 := (hl m1 ⟨le_rfl, hm12 H⟩).2
  have w2 := (hl m2 ⟨hm12 H, le_rfl⟩).2
  rw [w_eq_prim b hβ, i1] at w1
  rw [w_eq_prim b hβ] at w2
  have hr1 := r1_pos H; have hr2 := r2_pos H; have := H.hθ; have := H.hb
  have q1 : l / R θ m1 = -θ * (b * T1 - (2 * b + 2) * g m1) := by
    rw [w1]; field_simp
  have q2 : l / R θ m2 = -θ * (b * T1 - (2 * b + 2) * (T1 + g m2)) := by
    have : ∫ x in (0:ℝ)..m2, β x * (1 - 2 * x) = T1 + g m2 := by linarith
    rw [this] at w2
    rw [w2]; field_simp
  have hl_eq : l = lam θ b m1 m2 := by
    unfold lam
    rw [eq_div_iff (by positivity)]
    have : l * ((b + 2) / R θ m1 + b / R θ m2) = (b + 2) * (l / R θ m1) + b * (l / R θ m2) := by
      ring
    rw [this, q1, q2]; ring
  -- conclude
  have hβae' : ∀ᵐ x ∂μ, x ∈ Icc m1 m2 → β x = lam θ b m1 m2 / R θ x ^ 3 / (b + 1) := by
    rw [← hl_eq]; exact ae_restrict_of_ae hβae
  filter_upwards [hoff, hβae', ae_restrict_of_ae (ae_ne m2)] with x h1 h2 h3
  by_cases a : x < m1
  · simp only [betaS, if_pos a]; exact h1 (Or.inl a)
  by_cases c : x < m2
  · simp only [betaS, if_neg a, if_pos c]; exact h2 ⟨not_lt.1 a, c.le⟩
  · simp only [betaS, if_neg a, if_neg c]
    exact h1 (Or.inr (lt_of_le_of_ne (not_lt.1 c) (Ne.symm h3)))

omit He in
lemma integral_gamma_off {γ : ℝ → ℝ} (hγ0 : ∀ᵐ y ∂μ, (y < m1 → γ y = 0) ∧ (m2 < y → γ y = 1)) :
    ∫ y in (0:ℝ)..m1, γ y * (1 - 2 * y) = 0 ∧
      ∫ y in m2..1, γ y * (1 - 2 * y) = -g m2 := by
  have h := ae_mu_iff.1 hγ0
  constructor
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    filter_upwards [h, ae_ne m1] with x hx hne hxI
    rw [uIoc_of_le H.h1.le] at hxI
    rw [(hx ⟨hxI.1.le, by linarith [hxI.2, H.h12]⟩).1 (lt_of_le_of_ne hxI.2 hne), zero_mul]
  · rw [intervalIntegral.integral_congr_ae (g := fun x => 1 - 2 * x), integral_s]
    · unfold g; ring
    · filter_upwards [h] with x hx hxI
      rw [uIoc_of_le H.h21.le] at hxI
      rw [(hx ⟨by linarith [hxI.1, H.h2], hxI.2⟩).2 hxI.1, one_mul]

/-- **Theorem `thm:fgmpos`(b), uniqueness, second player**. -/
theorem unique_gamma {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    ∀ᵐ y ∂μ, γ y = gammaS θ b m1 m2 y := by
  obtain ⟨-, e2, -⟩ := eq_values H He hE
  have hγ := hE.2.1
  have hoff := off_middle_gamma H He hE
  have hΔ0 : ∀ x ∈ Icc m1 m2, Δ θ b γ x = 0 := by
    refine zero_of_perturb (σ := betaS θ b m1 m2) (f := Δ θ b γ)
      (F := fun x => A θ x + piF b γ x + θ * (1 - 2 * x) * chi b γ x) (by linarith [H.h12, H.h2])
      H.h1.le H.h21.le (isStrategy_betaS H)
      (fun x hx => by
        have := betaMid_mem H x
        simp only [betaS, if_neg (not_lt.2 hx.1.le), if_pos hx.2]
        exact this)
      (by
        have cp : Continuous (piF b γ) := by
          rw [show piF b γ = _ from funext (piF_eq_prim b hγ)]
          exact (continuous_const.mul (cont_prim hγ)).sub continuous_const
        have cc : Continuous (chi b γ) := by
          rw [show chi b γ = _ from funext (chi_eq_prim b hγ)]
          exact (continuous_const.mul (cont_prim_s hγ)).sub continuous_const
        have cA : Continuous (A θ) := by unfold A; fun_prop
        exact (cA.add cp).add ((by fun_prop : Continuous fun y : ℝ => θ * (1 - 2 * y)).mul cc))
      (fun x hx => (FgmPosBasic.Δ_eq θ b hγ hx).symm)
      (fun τ hτ => integrable_bet θ b hτ hγ)
      (fun τ hτ => by
        have h1 := W_sub_W_bet θ b (isStrategy_betaS H) hτ hγ
        have h2 := hE.2.2.1 τ hτ
        linarith)
  obtain ⟨m', hm', hγae⟩ := flat_b_of_zero H.hθ H.hb hγ H.h1.le H.h21.le hΔ0
  obtain ⟨i1, i2⟩ := integral_gamma_off H hoff
  have hT := intervalIntegral.integral_add_adjacent_intervals (strat_ii_s hγ 0 m2)
    (strat_ii_s hγ m2 1)
  set G1 := ∫ y in (0:ℝ)..1, γ y * (1 - 2 * y)
  have c1 := (hm' m1 ⟨le_rfl, hm12 H⟩).2
  have c2 := (hm' m2 ⟨hm12 H, le_rfl⟩).2
  rw [chi_eq_prim b hγ, i1] at c1
  rw [chi_eq_prim b hγ] at c2
  have hr1 := r1_pos H; have hr2 := r2_pos H; have := H.hθ; have := H.hb
  have q1 : m' / R θ m1 = θ * (2 * g m1 - ((2 * b + 2) * 0 - (b + 2) * G1)) := by
    rw [c1]; field_simp; ring
  have q2 : m' / R θ m2 = θ * (2 * g m2 - ((2 * b + 2) * (G1 + g m2) - (b + 2) * G1)) := by
    have : ∫ y in (0:ℝ)..m2, γ y * (1 - 2 * y) = G1 + g m2 := by linarith
    rw [this] at c2
    rw [c2]; field_simp; ring
  have hm_eq : m' = mu θ b m1 m2 := by
    unfold mu
    rw [eq_div_iff (by positivity)]
    have : m' * (b / R θ m1 + (b + 2) / R θ m2) = b * (m' / R θ m1) + (b + 2) * (m' / R θ m2) := by
      ring
    rw [this, q1, q2]; ring
  have hγae' : ∀ᵐ x ∂μ, x ∈ Icc m1 m2 → γ x = (1 - mu θ b m1 m2 / R θ x ^ 3) / (b + 1) := by
    rw [← hm_eq]; exact ae_restrict_of_ae hγae
  filter_upwards [hoff, hγae', ae_restrict_of_ae (ae_ne m2)] with x h1 h2 h3
  by_cases a : x < m1
  · simp only [gammaS, if_pos a]; exact h1.1 a
  by_cases c : x < m2
  · simp only [gammaS, if_neg a, if_pos c]; exact h2 ⟨not_lt.1 a, c.le⟩
  · simp only [gammaS, if_neg a, if_neg c]
    exact h1.2 (lt_of_le_of_ne (not_lt.1 c) (Ne.symm h3))

/-- **Theorem `thm:fgmpos`(b), uniqueness**: every equilibrium coincides with `(β*, γ*)`
almost everywhere on `[0,1]`. -/
theorem thm_fgmpos_b_unique {β γ : ℝ → ℝ} (hE : IsEquilibrium θ b β γ) :
    (∀ᵐ x ∂μ, β x = betaS θ b m1 m2 x) ∧ ∀ᵐ y ∂μ, γ y = gammaS θ b m1 m2 y :=
  ⟨unique_beta H He hE, unique_gamma H He hE⟩

end unique


/-! ### (c): no pure optimal strategies -/

/-- A strategy without randomisation. -/
def IsPure (f : ℝ → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

/-- Two strategies equal almost everywhere on `[0,1]` cannot differ on a nonempty open
subinterval of `[0,1]`. -/
lemma false_of_ae_eq {f f' : ℝ → ℝ} {a c : ℝ} (hac : a < c) (ha : 0 ≤ a) (hc : c ≤ 1)
    (hae : ∀ᵐ x ∂μ, f x = f' x) (hne : ∀ x ∈ Ioo a c, f x ≠ f' x) : False := by
  have h := ae_mu_iff.1 hae
  have h0 : volume (Ioo a c) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with x hx hxI
    exact hne x hxI (hx ⟨ha.trans hxI.1.le, hxI.2.le.trans hc⟩)
  rw [Real.volume_Ioo] at h0
  simp at h0
  linarith

section partc

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2) (He : EqPos θ b m1 m2)
include H He

omit H He in
lemma false_of_ae_notMem {a c : ℝ} (hac : a < c) (ha : 0 ≤ a) (hc : c ≤ 1)
    (h : ∀ᵐ x ∂μ, x ∉ Ioo a c) : False := by
  have h' := ae_mu_iff.1 h
  have h0 : volume (Ioo a c) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h'] with x hx hxI
    exact hx ⟨ha.trans hxI.1.le, hxI.2.le.trans hc⟩ hxI
  rw [Real.volume_Ioo] at h0
  simp at h0
  linarith

omit He in
/-- A strategy equal to `β*` almost everywhere is not pure, not even almost everywhere. -/
lemma not_pure_of_ae_beta {β : ℝ → ℝ} (hae : ∀ᵐ x ∂μ, β x = betaS θ b m1 m2 x) :
    ¬ ∀ᵐ x ∂μ, β x = 0 ∨ β x = 1 := by
  intro hp
  refine false_of_ae_notMem (a := m1) (c := m2) (by linarith [H.h12, H.h2]) H.h1.le H.h21.le ?_
  filter_upwards [hae, hp] with x h1 h2 hx
  have hm := betaMid_mem H x
  rw [h1] at h2
  simp only [betaS, if_neg (not_lt.2 hx.1.le), if_pos hx.2] at h2
  rcases h2 with h | h <;> linarith [hm.1, hm.2]

omit He in
lemma not_pure_of_ae_gamma {γ : ℝ → ℝ} (hae : ∀ᵐ x ∂μ, γ x = gammaS θ b m1 m2 x) :
    ¬ ∀ᵐ x ∂μ, γ x = 0 ∨ γ x = 1 := by
  intro hp
  refine false_of_ae_notMem (a := m1) (c := m2) (by linarith [H.h12, H.h2]) H.h1.le H.h21.le ?_
  filter_upwards [hae, hp] with x h1 h2 hx
  have hm := gammaMid_mem H x
  rw [h1] at h2
  simp only [gammaS, if_neg (not_lt.2 hx.1.le), if_pos hx.2] at h2
  rcases h2 with h | h <;> linarith [hm.1, hm.2]

omit H He in
/-- Pure strategies are pure almost everywhere. -/
lemma IsPure.ae {f : ℝ → ℝ} (hf : IsPure f) : ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1 :=
  Eventually.of_forall hf

/-- **Theorem `thm:fgmpos`(c)**: no strategy without randomisation (even only almost everywhere
on `[0,1]`; `IsPure.ae`) guarantees the value `V` to the first player, none holds the second
player to `V`, and in no equilibrium is the first player's strategy pure. -/
theorem thm_fgmpos_c :
    (¬ ∃ β, IsStrategy β ∧ (∀ᵐ x ∂μ, β x = 0 ∨ β x = 1) ∧
      ∀ γ, IsStrategy γ → Vpos θ b m1 m2 ≤ W θ b β γ) ∧
    (¬ ∃ γ, IsStrategy γ ∧ (∀ᵐ y ∂μ, γ y = 0 ∨ γ y = 1) ∧
      ∀ β, IsStrategy β → W θ b β γ ≤ Vpos θ b m1 m2) ∧
    (¬ ∃ β γ, (∀ᵐ x ∂μ, β x = 0 ∨ β x = 1) ∧ IsEquilibrium θ b β γ) := by
  obtain ⟨hbs, hgs, -, -, c1, c2, hV, -⟩ := thm_fgmpos_b_exists H He
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨β, hβ, hp, hopt⟩
    have hE : IsEquilibrium θ b β (gammaS θ b m1 m2) := by
      have := hopt _ hgs; have := c2 β hβ
      refine ⟨hβ, hgs, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
      · have := c2 β' hβ'; linarith
      · have := hopt γ' hγ'; linarith
    exact not_pure_of_ae_beta H (unique_beta H He hE) hp
  · rintro ⟨γ, hγ, hp, hopt⟩
    have hE : IsEquilibrium θ b (betaS θ b m1 m2) γ := by
      have := hopt _ hbs; have := c1 γ hγ
      refine ⟨hbs, hγ, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
      · have := hopt β' hβ'; linarith
      · have := c1 γ' hγ'; linarith
    exact not_pure_of_ae_gamma H (unique_gamma H He hE) hp
  · rintro ⟨β, γ, hp, hE⟩
    exact not_pure_of_ae_beta H (unique_beta H He hE) hp

end partc


/-! ### (a): exactly one solution of `(eq:pos)` -/

section parta

/-- Two solutions of `(eq:pos)` in the open rectangle coincide (Theorem `thm:fgmpos`(a),
uniqueness): their equilibria would differ on a set of positive probability. -/
theorem eqPos_unique {θ b m1 m2 n1 n2 : ℝ} (Hm : Hyp θ b m1 m2) (Hem : EqPos θ b m1 m2)
    (Hn : Hyp θ b n1 n2) (Hen : EqPos θ b n1 n2) : m1 = n1 ∧ m2 = n2 := by
  have hEm := (thm_fgmpos_b_exists Hm Hem).2.2.2.2.2.2.2
  have hEn := (thm_fgmpos_b_exists Hn Hen).2.2.2.2.2.2.2
  have a1 : ∀ᵐ x ∂μ, betaS θ b m1 m2 x = betaS θ b n1 n2 x := unique_beta Hn Hen hEm
  have a2 : ∀ᵐ x ∂μ, betaS θ b n1 n2 x = betaS θ b m1 m2 x := unique_beta Hm Hem hEn
  -- the first cut points
  have k1 : ∀ {p1 p2 q1 q2 : ℝ}, Hyp θ b p1 p2 → Hyp θ b q1 q2 →
      (∀ᵐ x ∂μ, betaS θ b p1 p2 x = betaS θ b q1 q2 x) → ¬ p1 < q1 := by
    intro p1 p2 q1 q2 Hp Hq hae hlt
    refine false_of_ae_eq (a := p1) (c := min q1 p2) (lt_min hlt (by linarith [Hp.h12, Hp.h2]))
      Hp.h1.le ((min_le_right _ _).trans Hp.h21.le) hae ?_
    intro x hx
    have hm := betaMid_mem Hp x
    have hx2 : x < p2 := hx.2.trans_le (min_le_right _ _)
    have hx3 : x < q1 := hx.2.trans_le (min_le_left _ _)
    simp only [betaS, if_neg (not_lt.2 hx.1.le), if_pos hx2, if_pos hx3]
    linarith [hm.2]
  have e1 : m1 = n1 := le_antisymm (not_lt.1 (k1 Hn Hm a2)) (not_lt.1 (k1 Hm Hn a1))
  subst e1
  have k2 : ∀ {p2 q2 : ℝ}, Hyp θ b m1 p2 → Hyp θ b m1 q2 →
      (∀ᵐ x ∂μ, betaS θ b m1 p2 x = betaS θ b m1 q2 x) → ¬ p2 < q2 := by
    intro p2 q2 Hp Hq hae hlt
    refine false_of_ae_eq (a := p2) (c := q2) hlt (by linarith [Hp.h2]) Hq.h21.le hae ?_
    intro x hx
    have hm := betaMid_mem Hq x
    have hx1 : ¬ x < m1 := by linarith [hx.1, Hp.h12, Hp.h2]
    simp only [betaS, if_neg hx1, if_neg (not_lt.2 hx.1.le), if_pos hx.2]
    linarith [hm.2]
  exact ⟨rfl, le_antisymm (not_lt.1 (k2 Hn Hm a2)) (not_lt.1 (k2 Hm Hn a1))⟩

/-- The Poincaré–Miranda theorem in dimension two (see Kulpa 1997), not in Mathlib: two
continuous functions on a rectangle, the first nonpositive on the left side and nonnegative on
the right side, the second nonpositive on the bottom side and nonnegative on the top side,
have a common zero in the rectangle. -/
def H_PoincareMiranda : Prop :=
  ∀ (f₁ f₂ : ℝ × ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ), a₁ ≤ b₁ → a₂ ≤ b₂ →
    ContinuousOn f₁ (Icc a₁ b₁ ×ˢ Icc a₂ b₂) → ContinuousOn f₂ (Icc a₁ b₁ ×ˢ Icc a₂ b₂) →
    (∀ y ∈ Icc a₂ b₂, f₁ (a₁, y) ≤ 0 ∧ 0 ≤ f₁ (b₁, y)) →
    (∀ x ∈ Icc a₁ b₁, f₂ (x, a₂) ≤ 0 ∧ 0 ≤ f₂ (x, b₂)) →
    ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, f₁ p = 0 ∧ f₂ p = 0

variable {θ b : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
include hθ hθ1 hb

lemma lam_bounds_gen {m1 m2 : ℝ} (h1 : m1 ∈ Icc (0:ℝ) 1) (h2 : m2 ∈ Icc (0:ℝ) 1) :
    0 ≤ lam θ b m1 m2 ∧ lam θ b m1 m2 ≤ b + 1 := by
  have r1 := R_pos hθ.le m1; have r2 := R_pos hθ.le m2
  have g1 : 0 ≤ g m1 := by unfold g; nlinarith [h1.1, h1.2]
  have g2 : 0 ≤ g m2 := by unfold g; nlinarith [h2.1, h2.2]
  have t1 : 2 * θ * g m1 < 1 / R θ m1 := by
    rw [lt_div_iff₀ r1]; exact two_θgR_lt hθ hθ1 h1.1 h1.2
  have t2 : 2 * θ * g m2 < 1 / R θ m2 := by
    rw [lt_div_iff₀ r2]; exact two_θgR_lt hθ hθ1 h2.1 h2.2
  unfold lam
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have e1 : (b + 2) / R θ m1 = (b + 2) * (1 / R θ m1) := by ring
  have e2 : b / R θ m2 = b * (1 / R θ m2) := by ring
  rw [e1, e2]
  have k1 : (b + 2) * (2 * θ * g m1) ≤ (b + 2) * (1 / R θ m1) :=
    mul_le_mul_of_nonneg_left t1.le (by linarith)
  have k2 : b * (2 * θ * g m2) ≤ b * (1 / R θ m2) := mul_le_mul_of_nonneg_left t2.le hb.le
  have : 2 * θ * ((b + 2) * g m1 + b * g m2) ≤ (b + 2) * (1 / R θ m1) + b * (1 / R θ m2) := by
    linarith
  nlinarith

omit hθ1 hb in
lemma s_div_R_ge {t : ℝ} (ht : 1 / 2 ≤ t) : 1 - 2 * t ≤ (1 - 2 * t) / R θ t := by
  have hR := one_le_R hθ.le t
  rw [le_div_iff₀ (by linarith)]; nlinarith

omit hθ1 hb in
lemma s_div_R_le {t : ℝ} (ht : t ≤ 1 / 2) : (1 - 2 * t) / R θ t ≤ 1 - 2 * t := by
  have hR := one_le_R hθ.le t
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- `E₁ ≤ 0` on the side `m₁ = 0`, with equality only at `m₂ = 1`. -/
lemma E1_side0 {m2 : ℝ} (h2 : m2 ∈ Icc (1/2:ℝ) 1) :
    E1 θ b 0 m2 ≤ 0 ∧ (E1 θ b 0 m2 = 0 → m2 = 1) := by
  have r0 := R_pos hθ.le 0; have r2 := R_pos hθ.le m2
  have hl := (lam_bounds_gen hθ hθ1 hb (m1 := 0) (m2 := m2) ⟨le_rfl, zero_le_one⟩
    ⟨by linarith [h2.1], h2.2⟩).1
  set D := (b + 2) / R θ 0 + b / R θ m2 with hD
  have hDp : 0 < D := by positivity
  have hlD : lam θ b 0 m2 * D = 2 * θ * (b + 1) * (b * g m2) := by
    unfold lam; rw [← hD]; field_simp; unfold g; ring
  have hle : lam θ b 0 m2 * ((b + 2) * (1 - 2 * 0) / R θ 0 + b * (1 - 2 * m2) / R θ m2) ≤
      lam θ b 0 m2 * D := by
    apply mul_le_mul_of_nonneg_left _ hl
    rw [hD]
    have : b * (1 - 2 * m2) / R θ m2 ≤ b / R θ m2 :=
      div_le_div_of_nonneg_right (by nlinarith [h2.1]) r2.le
    have e : (b + 2) * (1 - 2 * 0) / R θ 0 = (b + 2) / R θ 0 := by ring
    linarith
  have hE : E1 θ b 0 m2 ≤ 2 * (b + 1) * b * ((1 - m2) * (θ * m2 - 1)) := by
    unfold E1; rw [hlD] at hle; unfold g at hle; nlinarith
  have hneg : (1 - m2) * (θ * m2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [h2.2]) (by nlinarith [h2.2])
  have hc : 0 < 2 * (b + 1) * b := by positivity
  refine ⟨le_trans hE (mul_nonpos_of_nonneg_of_nonpos hc.le hneg), fun h0 => ?_⟩
  by_contra hne
  have hlt : m2 < 1 := lt_of_le_of_ne h2.2 hne
  have : (1 - m2) * (θ * m2 - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  have := mul_neg_of_pos_of_neg hc this
  linarith

/-- `E₁ > 0` on the side `m₁ = 1/2`. -/
lemma E1_side1 {m2 : ℝ} (h2 : m2 ∈ Icc (1/2:ℝ) 1) : 0 < E1 θ b (1/2) m2 := by
  have r2 := R_pos hθ.le m2
  obtain ⟨hl0, hl1⟩ := lam_bounds_gen hθ hθ1 hb (m1 := 1/2) (m2 := m2) ⟨by norm_num, by norm_num⟩
    ⟨by linarith [h2.1], h2.2⟩
  have hs := s_div_R_ge hθ h2.1
  have hs0 : (1 - 2 * m2) / R θ m2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [h2.1]) r2.le
  have e : lam θ b (1/2) m2 * ((b + 2) * (1 - 2 * (1/2)) / R θ (1/2) + b * (1 - 2 * m2) / R θ m2)
      = (lam θ b (1/2) m2 * b) * ((1 - 2 * m2) / R θ m2) := by ring
  unfold E1; rw [e]
  have k : (b + 1) * b * ((1 - 2 * m2) / R θ m2) ≤ (lam θ b (1/2) m2 * b) * ((1 - 2 * m2) / R θ m2) :=
    mul_le_mul_of_nonpos_right (by nlinarith) hs0
  have k2 : (b + 1) * b * (1 - 2 * m2) ≤ (b + 1) * b * ((1 - 2 * m2) / R θ m2) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-- `E₂ < 0` on the side `m₂ = 1`. -/
lemma E2_side1 {m1 : ℝ} (h1 : m1 ∈ Icc (0:ℝ) (1/2)) : E2 θ b m1 1 < 0 := by
  have r1 := R_pos hθ.le m1; have r' := R_pos hθ.le 1
  set D := b / R θ m1 + (b + 2) / R θ 1 with hD
  have hDp : 0 < D := by positivity
  have g1 : 0 ≤ g m1 := by unfold g; nlinarith [h1.1, h1.2]
  have hmD : mu θ b m1 1 * D = 2 * θ * b * g m1 := by
    unfold mu; rw [← hD]; field_simp; unfold g; ring
  have hm0 : 0 ≤ mu θ b m1 1 := by
    have : 0 * D ≤ mu θ b m1 1 * D := by
      rw [hmD, zero_mul]; exact mul_nonneg (by positivity) g1
    exact le_of_mul_le_mul_right this hDp
  have t1 : 2 * θ * g m1 * R θ m1 < 1 := two_θgR_lt hθ hθ1 h1.1 (by linarith [h1.2])
  have hR1 := one_le_R hθ.le m1
  have hs1 : 0 ≤ 1 - 2 * m1 := by linarith [h1.2]
  -- `μ b s₁/R₁ ≤ μ D s₁ = 2θ b g₁ s₁ ≤ b s₁`
  have k1 : mu θ b m1 1 * (b * (1 - 2 * m1) / R θ m1) ≤ mu θ b m1 1 * (D * (1 - 2 * m1)) := by
    apply mul_le_mul_of_nonneg_left _ hm0
    rw [hD]
    have : b * (1 - 2 * m1) / R θ m1 = b / R θ m1 * (1 - 2 * m1) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hs1
    have : 0 ≤ (b + 2) / R θ 1 := by positivity
    linarith
  have k2 : 2 * θ * b * g m1 ≤ b := by
    have : 2 * θ * g m1 ≤ 1 := by nlinarith
    nlinarith
  have k3 : mu θ b m1 1 * ((b + 2) * (1 - 2 * 1) / R θ 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm0 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) r'.le)
  unfold E2
  have : mu θ b m1 1 * (D * (1 - 2 * m1)) ≤ b * (1 - 2 * m1) := by
    rw [← mul_assoc, hmD]; exact mul_le_mul_of_nonneg_right k2 hs1
  nlinarith

/-- `E₂ > 0` on the side `m₂ = 1/2`. -/
lemma E2_side0 {m1 : ℝ} (h1 : m1 ∈ Icc (0:ℝ) (1/2)) : 0 < E2 θ b m1 (1/2) := by
  have r1 := R_pos hθ.le m1
  have hRh : R θ (1/2) = 1 := by unfold R; norm_num
  set D := b / R θ m1 + (b + 2) / R θ (1/2) with hD
  have hDp : 0 < D := by positivity
  have hD2 : b + 2 ≤ D := by rw [hD, hRh]; have : 0 ≤ b / R θ m1 := by positivity
                             linarith
  have g1 : 0 ≤ g m1 := by unfold g; nlinarith [h1.1, h1.2]
  have hmD : mu θ b m1 (1/2) * D = 2 * θ * b * (g m1 - (b + 2) * g (1/2)) := by
    unfold mu; rw [← hD]; field_simp
  have hgh : g (1/2) = 1 / 4 := by unfold g; norm_num
  have hm : -(b / 2) ≤ mu θ b m1 (1/2) := by
    have : -(b / 2) * D ≤ mu θ b m1 (1/2) * D := by
      rw [hmD, hgh]
      have k1 : θ * (b * (b + 2)) ≤ 1 * (b * (b + 2)) :=
        mul_le_mul_of_nonneg_right hθ1 (by positivity)
      have k2 : b * (b + 2) ≤ b * D := mul_le_mul_of_nonneg_left hD2 hb.le
      have k3 : 0 ≤ θ * b * g m1 := mul_nonneg (by positivity) g1
      nlinarith
    exact le_of_mul_le_mul_right this hDp
  have hs1 : 0 ≤ 1 - 2 * m1 := by linarith [h1.2]
  have hX0 : 0 ≤ b * (1 - 2 * m1) / R θ m1 := by positivity
  have hX1 : b * (1 - 2 * m1) / R θ m1 ≤ b * (1 - 2 * m1) := by
    have := s_div_R_le hθ h1.2
    have e : b * (1 - 2 * m1) / R θ m1 = b * ((1 - 2 * m1) / R θ m1) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this hb.le
  have k1 : -(b / 2) * (b * (1 - 2 * m1) / R θ m1) ≤
      mu θ b m1 (1/2) * (b * (1 - 2 * m1) / R θ m1) := mul_le_mul_of_nonneg_right hm hX0
  have k4 : b / 2 * (b * (1 - 2 * m1) / R θ m1) ≤ b / 2 * (b * (1 - 2 * m1)) :=
    mul_le_mul_of_nonneg_left hX1 (by positivity)
  have k5 : 0 ≤ b * b * m1 := mul_nonneg (by positivity) h1.1
  have k6 : 0 < b * b := by positivity
  unfold E2
  rw [hRh]
  norm_num at k1 ⊢
  nlinarith

omit hθ hθ1 hb in
lemma cont_E (hθ0 : 0 ≤ θ) (hb0 : 0 < b) :
    Continuous (fun p : ℝ × ℝ => E1 θ b p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => E2 θ b p.1 p.2) := by
  have c1 : Continuous fun p : ℝ × ℝ => R θ p.1 := (continuous_R θ).comp continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ => R θ p.2 := (continuous_R θ).comp continuous_snd
  have n1 : ∀ p : ℝ × ℝ, R θ p.1 ≠ 0 := fun p => (R_pos hθ0 _).ne'
  have n2 : ∀ p : ℝ × ℝ, R θ p.2 ≠ 0 := fun p => (R_pos hθ0 _).ne'
  have i1 : Continuous fun p : ℝ × ℝ => (R θ p.1)⁻¹ := c1.inv₀ n1
  have i2 : Continuous fun p : ℝ × ℝ => (R θ p.2)⁻¹ := c2.inv₀ n2
  have dl : ∀ p : ℝ × ℝ, (b + 2) / R θ p.1 + b / R θ p.2 ≠ 0 := fun p => by
    have := R_pos hθ0 p.1; have := R_pos hθ0 p.2; positivity
  have dm : ∀ p : ℝ × ℝ, b / R θ p.1 + (b + 2) / R θ p.2 ≠ 0 := fun p => by
    have := R_pos hθ0 p.1; have := R_pos hθ0 p.2; positivity
  have cl : Continuous fun p : ℝ × ℝ => lam θ b p.1 p.2 := by
    unfold lam g; simp only [div_eq_mul_inv] at dl ⊢
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      2 * θ * (b + 1) * ((b + 2) * (p.1 * (1 - p.1)) + b * (p.2 * (1 - p.2)))).mul
      (((continuous_const.mul i1).add (continuous_const.mul i2)).inv₀ dl)
  have cm : Continuous fun p : ℝ × ℝ => mu θ b p.1 p.2 := by
    unfold mu g; simp only [div_eq_mul_inv] at dm ⊢
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      2 * θ * b * (p.1 * (1 - p.1) - (b + 2) * (p.2 * (1 - p.2)))).mul
      (((continuous_const.mul i1).add (continuous_const.mul i2)).inv₀ dm)
  constructor
  · unfold E1; simp only [div_eq_mul_inv]
    exact (cl.mul (((by fun_prop : Continuous fun p : ℝ × ℝ => (b + 2) * (1 - 2 * p.1)).mul i1).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ => b * (1 - 2 * p.2)).mul i2))).sub (by fun_prop)
  · unfold E2; simp only [div_eq_mul_inv]
    exact (cm.mul (((by fun_prop : Continuous fun p : ℝ × ℝ => b * (1 - 2 * p.1)).mul i1).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ => (b + 2) * (1 - 2 * p.2)).mul i2))).sub
      (by fun_prop)

/-- **Theorem `thm:fgmpos`(a)**: under the Poincaré–Miranda theorem, `(eq:pos)` has exactly one
solution with `0 < m₁ < 1/2 < m₂ < 1`. -/
theorem thm_fgmpos_a (hPM : H_PoincareMiranda) :
    ∃! p : ℝ × ℝ, Hyp θ b p.1 p.2 ∧ EqPos θ b p.1 p.2 := by
  obtain ⟨cE1, cE2⟩ := cont_E hθ.le hb
  obtain ⟨p, hp, h1, h2⟩ := hPM (fun p => E1 θ b p.1 p.2) (fun p => -E2 θ b p.1 p.2) 0 (1/2)
    (1/2) 1 (by norm_num) (by norm_num) cE1.continuousOn cE2.neg.continuousOn
    (fun y hy => ⟨(E1_side0 hθ hθ1 hb hy).1, (E1_side1 hθ hθ1 hb hy).le⟩)
    (fun x hx => ⟨by simpa using (E2_side0 hθ hθ1 hb hx).le,
      by simpa using (E2_side1 hθ hθ1 hb hx).le⟩)
  simp only [neg_eq_zero] at h2
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hp
  have q1 : p.1 ≠ 1/2 := fun h => by
    have := E1_side1 hθ hθ1 hb (m2 := p.2) ⟨b0, b1⟩; rw [← h] at this; linarith
  have q2 : p.2 ≠ 1/2 := fun h => by
    have := E2_side0 hθ hθ1 hb (m1 := p.1) ⟨a0, a1⟩; rw [← h] at this; linarith
  have q3 : p.2 ≠ 1 := fun h => by
    have := E2_side1 hθ hθ1 hb (m1 := p.1) ⟨a0, a1⟩; rw [← h] at this; linarith
  have q0 : p.1 ≠ 0 := fun h => by
    have h1' := h1; rw [h] at h1'
    exact q3 ((E1_side0 hθ hθ1 hb (m2 := p.2) ⟨b0, b1⟩).2 h1')
  have H : Hyp θ b p.1 p.2 := ⟨hθ, hθ1, hb, lt_of_le_of_ne a0 (Ne.symm q0),
    lt_of_le_of_ne a1 q1, lt_of_le_of_ne b0 (Ne.symm q2), lt_of_le_of_ne b1 q3⟩
  refine ⟨p, ⟨H, h1, h2⟩, fun p' ⟨H', He'⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := eqPos_unique H' He' H ⟨h1, h2⟩
  exact Prod.ext e1 e2

end parta


/-! ### (e): the limit `θ → 0` -/

section parte

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2)
include H

lemma R_le_two (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : R θ t ≤ 2 := by
  have hR := R_sq H.hθ.le t
  have := R_pos H.hθ.le t
  have : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
  nlinarith [H.hθ1]

lemma half_le_inv_R (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 / 2 ≤ 1 / R θ t :=
  one_div_le_one_div_of_le (R_pos H.hθ.le t) (R_le_two H t h0 h1)

lemma abs_s_div_R_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |(1 - 2 * t) / R θ t| ≤ 1 := by
  have := one_le_R H.hθ.le t
  rw [abs_div, abs_of_pos (R_pos H.hθ.le t), div_le_one (R_pos H.hθ.le t), abs_le]
  constructor <;> nlinarith

lemma lam_small : lam θ b m1 m2 ≤ θ * (b + 1) := by
  have := H.hb; have := H.hθ
  have i1 := half_le_inv_R H m1 H.h1.le (by linarith [H.h12])
  have i2 := half_le_inv_R H m2 (by linarith [H.h2]) H.h21.le
  have r1 := r1_pos H; have r2 := r2_pos H
  set D := (b + 2) / R θ m1 + b / R θ m2 with hD
  have hD1 : b + 1 ≤ D := by
    have e1 : (b + 2) / R θ m1 = (b + 2) * (1 / R θ m1) := by ring
    have e2 : b / R θ m2 = b * (1 / R θ m2) := by ring
    rw [hD, e1, e2]; nlinarith
  have hlD : lam θ b m1 m2 * D = 2 * θ * (b + 1) * ((b + 2) * g m1 + b * g m2) := by
    unfold lam; rw [← hD, div_mul_cancel₀ _ (by linarith : (0:ℝ) < D).ne']
  have g1 := g_le m1; have g2 := g_le m2
  have hN : 2 * θ * (b + 1) * ((b + 2) * g m1 + b * g m2) ≤ θ * (b + 1) * (b + 1) := by
    have : (b + 2) * g m1 + b * g m2 ≤ (b + 1) / 2 := by nlinarith
    have : 0 ≤ 2 * θ * (b + 1) := by positivity
    nlinarith
  have hl := lam_pos H
  have : lam θ b m1 m2 * (b + 1) ≤ θ * (b + 1) * (b + 1) := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) (by linarith : (0:ℝ) < b + 1)

lemma mu_small : |mu θ b m1 m2| * (b + 1) ≤ θ * b * (b + 2) / 2 := by
  have := H.hb; have := H.hθ
  have i1 := half_le_inv_R H m1 H.h1.le (by linarith [H.h12])
  have i2 := half_le_inv_R H m2 (by linarith [H.h2]) H.h21.le
  have r1 := r1_pos H; have r2 := r2_pos H
  set D := b / R θ m1 + (b + 2) / R θ m2 with hD
  have hD1 : b + 1 ≤ D := by
    have e1 : b / R θ m1 = b * (1 / R θ m1) := by ring
    have e2 : (b + 2) / R θ m2 = (b + 2) * (1 / R θ m2) := by ring
    rw [hD, e1, e2]; nlinarith
  have hmD : mu θ b m1 m2 * D = 2 * θ * b * (g m1 - (b + 2) * g m2) := by
    unfold mu; rw [← hD, div_mul_cancel₀ _ (by linarith : (0:ℝ) < D).ne']
  have g1 := g_le m1; have g2 := g_le m2
  have g1' := (g1_pos H).le; have g2' := (g2_pos H).le
  have habs : |g m1 - (b + 2) * g m2| ≤ (b + 2) / 4 := by
    rw [abs_le]; constructor <;> nlinarith
  have : |mu θ b m1 m2| * D = 2 * θ * b * |g m1 - (b + 2) * g m2| := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < D), ← abs_mul, hmD, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * θ * b)]
  have k : |mu θ b m1 m2| * (b + 1) ≤ |mu θ b m1 m2| * D :=
    mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
  have k2 : 2 * θ * b * |g m1 - (b + 2) * g m2| ≤ 2 * θ * b * ((b + 2) / 4) :=
    mul_le_mul_of_nonneg_left habs (by positivity)
  nlinarith

variable (He : EqPos θ b m1 m2)
include He

lemma e1_small : |b * (1 - m2) - (b + 2) * m1| ≤ θ * (b + 1) := by
  have := H.hb; have := H.hθ
  have a1 := abs_s_div_R_le H m1 H.h1.le (by linarith [H.h12])
  have a2 := abs_s_div_R_le H m2 (by linarith [H.h2]) H.h21.le
  set B := (b + 2) * (1 - 2 * m1) / R θ m1 + b * (1 - 2 * m2) / R θ m2 with hB
  have hBb : |B| ≤ 2 * b + 2 := by
    have e : B = (b + 2) * ((1 - 2 * m1) / R θ m1) + b * ((1 - 2 * m2) / R θ m2) := by
      rw [hB]; ring
    rw [e]
    calc _ ≤ |(b + 2) * ((1 - 2 * m1) / R θ m1)| + |b * ((1 - 2 * m2) / R θ m2)| :=
          abs_add_le _ _
      _ ≤ (b + 2) * 1 + b * 1 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < b + 2), abs_of_pos H.hb]
          gcongr
      _ = 2 * b + 2 := by ring
  have hE : 2 * (b + 1) * (b * (1 - m2) - (b + 2) * m1) = lam θ b m1 m2 * B := by
    have := He.1; unfold E1 at this; rw [← hB] at this; linarith
  have hl := lam_small H; have hl0 := (lam_pos H).le
  have : 2 * (b + 1) * |b * (1 - m2) - (b + 2) * m1| ≤ θ * (b + 1) * (2 * b + 2) := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < 2 * (b + 1)), ← abs_mul, hE, abs_mul,
      abs_of_nonneg hl0]
    exact mul_le_mul hl hBb (abs_nonneg _) (by positivity)
  nlinarith

lemma e2_small : |(1 - m1) - (b + 2) * (1 - m2)| ≤ θ * (b + 2) / 2 := by
  have := H.hb; have := H.hθ
  have a1 := abs_s_div_R_le H m1 H.h1.le (by linarith [H.h12])
  have a2 := abs_s_div_R_le H m2 (by linarith [H.h2]) H.h21.le
  set B := b * (1 - 2 * m1) / R θ m1 + (b + 2) * (1 - 2 * m2) / R θ m2 with hB
  have hBb : |B| ≤ 2 * b + 2 := by
    have e : B = b * ((1 - 2 * m1) / R θ m1) + (b + 2) * ((1 - 2 * m2) / R θ m2) := by
      rw [hB]; ring
    rw [e]
    calc _ ≤ |b * ((1 - 2 * m1) / R θ m1)| + |(b + 2) * ((1 - 2 * m2) / R θ m2)| :=
          abs_add_le _ _
      _ ≤ b * 1 + (b + 2) * 1 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < b + 2), abs_of_pos H.hb]
          gcongr
      _ = 2 * b + 2 := by ring
  have hE : 2 * b * ((1 - m1) - (b + 2) * (1 - m2)) = mu θ b m1 m2 * B := by
    have := He.2; unfold E2 at this; rw [← hB] at this; linarith
  have hm := mu_small H
  have key : 2 * b * |(1 - m1) - (b + 2) * (1 - m2)| = |mu θ b m1 m2| * |B| := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < 2 * b), ← abs_mul, hE, abs_mul]
  have : 2 * b * |(1 - m1) - (b + 2) * (1 - m2)| ≤ |mu θ b m1 m2| * (2 * b + 2) := by
    rw [key]; exact mul_le_mul_of_nonneg_left hBb (abs_nonneg _)
  nlinarith

end parte

/-- **Theorem `thm:fgmpos`(e)**: for any choice of solutions `(m₁(θ), m₂(θ))` of `(eq:pos)`
with `0 < m₁ < 1/2 < m₂ < 1` for `0 < θ ≤ 1` (by (a) there is exactly one), as `θ → 0⁺`,
`m₁ → b/((b+1)(b+4))`, `m₂ → 1 - (b+2)/((b+1)(b+4))`, `λ → 0` and `μ → 0`. -/
theorem thm_fgmpos_e {b : ℝ} (hb : 0 < b) (m1 m2 : ℝ → ℝ)
    (hsol : ∀ θ ∈ Ioc (0:ℝ) 1, Hyp θ b (m1 θ) (m2 θ) ∧ EqPos θ b (m1 θ) (m2 θ)) :
    Tendsto m1 (𝓝[>] 0) (𝓝 (b / ((b + 1) * (b + 4)))) ∧
    Tendsto m2 (𝓝[>] 0) (𝓝 (1 - (b + 2) / ((b + 1) * (b + 4)))) ∧
    Tendsto (fun θ => lam θ b (m1 θ) (m2 θ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun θ => mu θ b (m1 θ) (m2 θ)) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with θ hθ using ⟨hθ.1, hθ.2.le⟩
  have hlin : ∀ c : ℝ, Tendsto (fun θ : ℝ => θ * c) (𝓝[>] 0) (𝓝 0) := fun c => by
    have : Tendsto (fun θ : ℝ => θ * c) (𝓝 0) (𝓝 (0 * c)) := tendsto_id.mul_const c
    rw [zero_mul] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  set e1 := fun θ => b * (1 - m2 θ) - (b + 2) * m1 θ with he1
  set e2 := fun θ => (1 - m1 θ) - (b + 2) * (1 - m2 θ) with he2
  have t1 : Tendsto e1 (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlin (b + 1))
    filter_upwards [hev] with θ hθ
    obtain ⟨H, He⟩ := hsol θ hθ
    simpa [he1, Real.norm_eq_abs] using e1_small H He
  have t2 : Tendsto e2 (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlin ((b + 2) / 2))
    filter_upwards [hev] with θ hθ
    obtain ⟨H, He⟩ := hsol θ hθ
    have := e2_small H He
    simp only [he2, Real.norm_eq_abs]; linarith
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  have em1 : m1 = fun θ => 1 - (b + 2) * ((e1 θ + (b + 2) * (1 - e2 θ)) / ((b + 1) * (b + 4)))
      - e2 θ := by
    funext θ; simp only [he1, he2]; field_simp; ring
  have em2 : m2 = fun θ => 1 - (e1 θ + (b + 2) * (1 - e2 θ)) / ((b + 1) * (b + 4)) := by
    funext θ; simp only [he1, he2]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [em1]
    have := (((tendsto_const_nhds (x := (1:ℝ))).sub (((t1.add (((tendsto_const_nhds
      (x := (1:ℝ))).sub t2).const_mul (b + 2))).div_const ((b + 1) * (b + 4))).const_mul
      (b + 2))).sub t2)
    convert this using 2
    field_simp; ring
  · rw [em2]
    have := (tendsto_const_nhds (x := (1:ℝ))).sub ((t1.add (((tendsto_const_nhds
      (x := (1:ℝ))).sub t2).const_mul (b + 2))).div_const ((b + 1) * (b + 4)))
    convert this using 2
    field_simp; ring
  · refine squeeze_zero_norm' ?_ (hlin (b + 1))
    filter_upwards [hev] with θ hθ
    obtain ⟨H, He⟩ := hsol θ hθ
    rw [Real.norm_eq_abs, abs_of_pos (lam_pos H)]; exact lam_small H
  · refine squeeze_zero_norm' ?_ (hlin (b * (b + 2) / (2 * (b + 1))))
    filter_upwards [hev] with θ hθ
    obtain ⟨H, He⟩ := hsol θ hθ
    have := mu_small H
    rw [Real.norm_eq_abs, show θ * (b * (b + 2) / (2 * (b + 1))) = (θ * b * (b + 2) / 2) / (b + 1)
      by field_simp, le_div_iff₀ (by linarith)]
    exact this

end

end VNGeneral.FgmPos
