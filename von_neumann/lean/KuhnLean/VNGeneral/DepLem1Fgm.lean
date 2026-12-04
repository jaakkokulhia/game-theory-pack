import KuhnLean.VNGeneral.DepLem1
import KuhnLean.VNGeneral.FgmDefs

/-!
# Lemma 1 for the Farlie–Gumbel–Morgenstern density

For `|θ| ≤ 1` the density `h(x,y) = 1 + θ(1-2x)(1-2y)` of `VNGeneral.FgmDefs` is a joint density
in the sense of `VNGeneral.DepLem1` (`isJointDensity_h`), both marginal densities are `1`, and the
distributions of the hands are uniform on `[0,1]` (`lawX_h`, `lawY_h`). The objects of the files
on this density are those of Lemma 1: the expected winnings (`W_h`, `W0_h`), the equilibria
(`isEquilibrium_h_iff`), and the comparisons `FgmDefs.Δ` and `FgmDefs.z`, which are the
conditional expectations `Δ_γ` and `z_β` of Lemma 1 (`Delta_h`, `zeta_h`). So Lemma 1(d) holds for
this density with the comparisons of those files, almost everywhere on `[0,1]` (`fgm_lemma1_d`).
-/

namespace VNGeneral.DepLem1Fgm

open MeasureTheory Set Function Filter VNGeneral.DepLem1
open VNGeneral.SharesGame (sg pay dpay IsStrat)

noncomputable section

lemma μ_eq : FgmDefs.μ = μI := rfl

lemma integral_h_dy (θ x : ℝ) : ∫ y, FgmDefs.h θ x y ∂μI = 1 := by
  rw [← μ_eq, FgmDefs.integral_μ_eq, FgmDefs.integral_h_y]
  unfold FgmDefs.g; ring

lemma integral_h_dx (θ y : ℝ) : ∫ x, FgmDefs.h θ x y ∂μI = 1 := by
  rw [← μ_eq, FgmDefs.integral_μ_eq, FgmDefs.integral_h_x]
  unfold FgmDefs.g; ring

/-- For `|θ| ≤ 1` the Farlie–Gumbel–Morgenstern density is a joint density on the unit square. -/
theorem isJointDensity_h {θ : ℝ} (hθ : |θ| ≤ 1) : IsJointDensity (FgmDefs.h θ) where
  meas := (FgmDefs.continuous_h θ).measurable
  nonneg := fun _ hx _ hy => FgmDefs.h_nonneg hθ hx hy
  intg := FgmDefs.integrable_h_prod θ
  total := by
    have hi : Integrable (fun p : ℝ × ℝ => FgmDefs.h θ p.1 p.2) (μI.prod μI) :=
      FgmDefs.integrable_h_prod θ
    rw [integral_prod _ hi]
    simp only [integral_h_dy]
    simp

lemma fX_h (θ x : ℝ) : fX (FgmDefs.h θ) x = 1 := integral_h_dy θ x

lemma fY_h (θ y : ℝ) : fY (FgmDefs.h θ) y = 1 := integral_h_dx θ y

/-- The comparison `FgmDefs.Δ` of the files on this density is `Δ_γ` of Lemma 1. -/
theorem Delta_h (θ b : ℝ) (γ : ℝ → ℝ) (x : ℝ) :
    Delta (FgmDefs.h θ) b γ x = FgmDefs.Δ θ b γ x := by
  rw [Delta_eq_condX]
  unfold condX
  rw [fX_h, ite_eq_left one_pos, div_one]
  unfold FgmDefs.Δ
  rw [μ_eq]
  refine integral_congr_ae ?_
  have h : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae h] with y hy
  have e : FgmDefs.betGain b γ x y = dpay b (γ y) x y := rfl
  rw [e, dpay_eq_betInt b γ (Ne.symm hy), mul_comm]

/-- The comparison `FgmDefs.z` of the files on this density is `z_β` of Lemma 1. -/
theorem zeta_h (θ b : ℝ) (β : ℝ → ℝ) (y : ℝ) :
    zeta (FgmDefs.h θ) b β y = FgmDefs.z θ b β y := by
  rw [zeta_eq_condY]
  unfold condY
  rw [fY_h, ite_eq_left one_pos, div_one]
  unfold FgmDefs.z
  rw [μ_eq]
  refine integral_congr_ae ?_
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae h] with x hx
  have e : β x * FgmDefs.callGain b x y = pay b (β x) 1 x y - pay b (β x) 0 x y := by
    unfold FgmDefs.callGain pay; ring_nf; rfl
  rw [← pay_call_sub_fold b β hx, ← e]
  ring

/-- The expected winnings of the files on this density are those of Lemma 1. -/
theorem W_h {θ : ℝ} (hθ : |θ| ≤ 1) (b : ℝ) (β γ : ℝ → ℝ) :
    W (FgmDefs.h θ) b β γ = FgmDefs.W θ b β γ := by
  unfold W FgmDefs.W
  rw [integral_law (isJointDensity_h hθ), μ_eq]
  congr 1
  funext p
  unfold pay FgmDefs.pay
  rw [mul_comm]
  rfl

theorem W0_h {θ : ℝ} (hθ : |θ| ≤ 1) : W0 (FgmDefs.h θ) = FgmDefs.W0 θ := by
  unfold W0 FgmDefs.W0
  rw [integral_law (isJointDensity_h hθ), μ_eq]
  congr 1
  funext p
  rw [mul_comm]
  rfl

/-- The equilibria of the files on this density are those of Lemma 1. -/
theorem isEquilibrium_h_iff {θ : ℝ} (hθ : |θ| ≤ 1) (b : ℝ) (β γ : ℝ → ℝ) :
    FgmDefs.IsEquilibrium θ b β γ ↔ IsEquilibrium (FgmDefs.h θ) b β γ := by
  unfold FgmDefs.IsEquilibrium IsEquilibrium
  simp only [← W_h hθ]
  rfl

/-- The distribution of the first player's hand is uniform on `[0,1]`. -/
theorem lawX_h {θ : ℝ} (hθ : |θ| ≤ 1) : lawX (FgmDefs.h θ) = μI := by
  have hf := isJointDensity_h hθ
  have := isFiniteMeasure_law hf
  ext A hA
  have hφ : Measurable (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hA
  have key : (lawX (FgmDefs.h θ)).real A = μI.real A := by
    rw [← integral_indicator_one hA, ← integral_indicator_one hA]
    rw [show (A.indicator 1 : ℝ → ℝ) = A.indicator (fun _ => (1:ℝ)) from rfl,
      integral_lawX hφ, integral_law hf]
    have i : Integrable (fun p : ℝ × ℝ => FgmDefs.h θ p.1 p.2 *
        A.indicator (fun _ => (1:ℝ)) p.1) (μI.prod μI) :=
      hf.intg.mul_bdd (hφ.comp measurable_fst).aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun p => by
          by_cases h : p.1 ∈ A <;> simp [h])
    rw [integral_prod _ i]
    congr 1
    funext x
    show ∫ y, FgmDefs.h θ x y * A.indicator (fun _ => (1:ℝ)) x ∂μI = A.indicator (fun _ => (1:ℝ)) x
    rw [integral_mul_const, integral_h_dy, one_mul]
  have h1 : lawX (FgmDefs.h θ) A ≠ ⊤ := by
    unfold lawX; exact measure_ne_top _ _
  have h2 : μI A ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).1 key

/-- The distribution of the second player's hand is uniform on `[0,1]`. -/
theorem lawY_h {θ : ℝ} (hθ : |θ| ≤ 1) : lawY (FgmDefs.h θ) = μI := by
  have hf := isJointDensity_h hθ
  have := isFiniteMeasure_law hf
  ext A hA
  have hφ : Measurable (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hA
  have key : (lawY (FgmDefs.h θ)).real A = μI.real A := by
    rw [← integral_indicator_one hA, ← integral_indicator_one hA]
    rw [show (A.indicator 1 : ℝ → ℝ) = A.indicator (fun _ => (1:ℝ)) from rfl,
      integral_lawY hφ, integral_law hf]
    have i : Integrable (fun p : ℝ × ℝ => FgmDefs.h θ p.1 p.2 *
        A.indicator (fun _ => (1:ℝ)) p.2) (μI.prod μI) :=
      hf.intg.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun p => by
          by_cases h : p.2 ∈ A <;> simp [h])
    rw [integral_prod_symm _ i]
    congr 1
    funext y
    show ∫ x, FgmDefs.h θ x y * A.indicator (fun _ => (1:ℝ)) y ∂μI = A.indicator (fun _ => (1:ℝ)) y
    rw [integral_mul_const, integral_h_dx, one_mul]
  have h1 : lawY (FgmDefs.h θ) A ≠ ⊤ := by
    unfold lawY; exact measure_ne_top _ _
  have h2 : μI A ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' h1 h2).1 key

/-- **Lemma 1(d) for the Farlie–Gumbel–Morgenstern density** (`|θ| ≤ 1`), with the comparisons
`FgmDefs.Δ` and `FgmDefs.z` of the files on this density: `β, γ` form an equilibrium iff
`β = 1` where `Δ_γ > 0`, `β = 0` where `Δ_γ < 0`, `γ = 1` where `z_β < 0` and `γ = 0` where
`z_β > 0`, for almost every hand in `[0,1]`. -/
theorem fgm_lemma1_d {θ : ℝ} (hθ : |θ| ≤ 1) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) :
    FgmDefs.IsEquilibrium θ b β γ ↔
      (∀ᵐ x ∂μI, (0 < FgmDefs.Δ θ b γ x → β x = 1) ∧ (FgmDefs.Δ θ b γ x < 0 → β x = 0)) ∧
      (∀ᵐ y ∂μI, (FgmDefs.z θ b β y < 0 → γ y = 1) ∧ (0 < FgmDefs.z θ b β y → γ y = 0)) := by
  rw [isEquilibrium_h_iff hθ, lemma1_d (isJointDensity_h hθ) b hβ hγ, lawX_h hθ, lawY_h hθ]
  simp only [Delta_h, zeta_h]

end

end VNGeneral.DepLem1Fgm
