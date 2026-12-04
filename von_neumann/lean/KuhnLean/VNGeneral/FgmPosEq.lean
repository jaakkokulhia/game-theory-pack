import KuhnLean.VNGeneral.FgmPosFlat

/-!
# Theorem `thm:fgmpos`(b) (existence) and (d): the equilibrium and the value

Positive dependence `0 < θ ≤ 1`, bet `b > 0`, FGM density `h(x,y) = 1 + θ(1-2x)(1-2y)`.
For `0 < m₁ < 1/2 < m₂ < 1` solving `(eq:pos)` the strategies

* `β*` : bet below `m₁` and above `m₂`, bet with probability `λ R(x)⁻³/(b+1)` in between,
* `γ*` : fold below `m₁`, call above `m₂`, call with probability `(1 - μ R(x)⁻³)/(b+1)` between,

form an equilibrium, certified by the value `V` of (d): `β*` guarantees at least `V` against
every strategy of the second player and `γ*` concedes at most `V` against every strategy of
the first player (`thm_fgmpos_b_exists`).
-/

namespace VNGeneral.FgmPosEq

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmPosBasic
  VNGeneral.FgmPosFlat

noncomputable section

/-- `λ` of the paper. -/
def lam (θ b m1 m2 : ℝ) : ℝ :=
  2 * θ * (b + 1) * ((b + 2) * g m1 + b * g m2) / ((b + 2) / R θ m1 + b / R θ m2)

/-- `μ` of the paper. -/
def mu (θ b m1 m2 : ℝ) : ℝ :=
  2 * θ * b * (g m1 - (b + 2) * g m2) / (b / R θ m1 + (b + 2) / R θ m2)

/-- Left side less right side of the first equation of `(eq:pos)`. -/
def E1 (θ b m1 m2 : ℝ) : ℝ :=
  lam θ b m1 m2 * ((b + 2) * (1 - 2 * m1) / R θ m1 + b * (1 - 2 * m2) / R θ m2) -
    2 * (b + 1) * (b * (1 - m2) - (b + 2) * m1)

/-- Left side less right side of the second equation of `(eq:pos)`. -/
def E2 (θ b m1 m2 : ℝ) : ℝ :=
  mu θ b m1 m2 * (b * (1 - 2 * m1) / R θ m1 + (b + 2) * (1 - 2 * m2) / R θ m2) -
    2 * b * ((1 - m1) - (b + 2) * (1 - m2))

/-- The equations `(eq:pos)`. -/
def EqPos (θ b m1 m2 : ℝ) : Prop := E1 θ b m1 m2 = 0 ∧ E2 θ b m1 m2 = 0

/-- The first player's strategy of Theorem `thm:fgmpos`(b). -/
def betaS (θ b m1 m2 : ℝ) (x : ℝ) : ℝ :=
  if x < m1 then 1 else if x < m2 then lam θ b m1 m2 / R θ x ^ 3 / (b + 1) else 1

/-- The second player's strategy of Theorem `thm:fgmpos`(b). -/
def gammaS (θ b m1 m2 : ℝ) (y : ℝ) : ℝ :=
  if y < m1 then 0 else if y < m2 then (1 - mu θ b m1 m2 / R θ y ^ 3) / (b + 1) else 1

/-- The value of Theorem `thm:fgmpos`(d). -/
def Vpos (θ b m1 m2 : ℝ) : ℝ :=
  m1 ^ 2 * (1 + θ * (1 - m1) ^ 2 - mu θ b m1 m2 / R θ m1) +
    (1 - m2) ^ 2 * (b + θ * b * m2 ^ 2 + mu θ b m1 m2 / R θ m2)

/-- The standing hypotheses. -/
structure Hyp (θ b m1 m2 : ℝ) : Prop where
  hθ : 0 < θ
  hθ1 : θ ≤ 1
  hb : 0 < b
  h1 : 0 < m1
  h12 : m1 < 1 / 2
  h2 : 1 / 2 < m2
  h21 : m2 < 1

/-! ### Bounds on `λ` and `μ` -/

lemma g_le (t : ℝ) : g t ≤ 1 / 4 := by unfold g; nlinarith [sq_nonneg (t - 1 / 2)]

lemma g_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < g t := by unfold g; nlinarith

lemma two_θgR_lt {θ t : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * θ * g t * R θ t < 1 := by
  have hR := R_sq hθ.le t
  have hRp := R_pos hθ.le t
  have hg0 : 0 ≤ g t := by unfold g; nlinarith
  have hg := g_le t
  have hs : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
  have hR2 : R θ t ^ 2 ≤ 2 := by rw [hR]; nlinarith
  have hX0 : 0 ≤ 2 * θ * g t * R θ t := by positivity
  have hX : (2 * θ * g t * R θ t) ^ 2 ≤ 1 / 2 := by
    have e : (2 * θ * g t * R θ t) ^ 2 = 4 * (θ ^ 2 * (g t ^ 2 * R θ t ^ 2)) := by ring
    rw [e]
    have a1 : θ ^ 2 ≤ 1 := by nlinarith
    have a2 : g t ^ 2 ≤ 1 / 16 := by nlinarith
    have a3 : g t ^ 2 * R θ t ^ 2 ≤ 1 / 16 * 2 :=
      mul_le_mul a2 hR2 (by positivity) (by norm_num)
    have a4 : θ ^ 2 * (g t ^ 2 * R θ t ^ 2) ≤ 1 * (1 / 16 * 2) :=
      mul_le_mul a1 a3 (by positivity) (by norm_num)
    linarith
  nlinarith

section bounds

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2)
include H

lemma r1_pos : 0 < R θ m1 := R_pos H.hθ.le m1
lemma r2_pos : 0 < R θ m2 := R_pos H.hθ.le m2
lemma g1_pos : 0 < g m1 := g_pos H.h1 (by linarith [H.h12])
lemma g2_pos : 0 < g m2 := g_pos (by linarith [H.h2]) H.h21

lemma tg1 : 2 * θ * g m1 < 1 / R θ m1 := by
  rw [lt_div_iff₀ (r1_pos H)]
  exact two_θgR_lt H.hθ H.hθ1 H.h1.le (by linarith [H.h12])

lemma tg2 : 2 * θ * g m2 < 1 / R θ m2 := by
  rw [lt_div_iff₀ (r2_pos H)]
  exact two_θgR_lt H.hθ H.hθ1 (by linarith [H.h2]) H.h21.le

lemma lam_pos : 0 < lam θ b m1 m2 := by
  have := r1_pos H; have := r2_pos H; have := g1_pos H; have := g2_pos H
  have := H.hθ; have := H.hb
  unfold lam; positivity

lemma lam_lt : lam θ b m1 m2 < b + 1 := by
  have := r1_pos H; have := r2_pos H; have := H.hθ; have := H.hb
  have t1 := tg1 H; have t2 := tg2 H
  unfold lam
  rw [div_lt_iff₀ (by positivity)]
  have : 2 * θ * ((b + 2) * g m1 + b * g m2) < (b + 2) / R θ m1 + b / R θ m2 := by
    have e1 : (b + 2) / R θ m1 = (b + 2) * (1 / R θ m1) := by ring
    have e2 : b / R θ m2 = b * (1 / R θ m2) := by ring
    rw [e1, e2]
    nlinarith
  nlinarith

lemma mu_lt_one : mu θ b m1 m2 < 1 := by
  have := r1_pos H; have := r2_pos H; have := H.hθ; have := H.hb
  have t1 := tg1 H; have := g2_pos H
  unfold mu
  rw [div_lt_iff₀ (by positivity)]
  have e1 : b / R θ m1 = b * (1 / R θ m1) := by ring
  have : 0 < (b + 2) / R θ m2 := by positivity
  rw [e1]
  have k1 : b * (2 * θ * g m1) < b * (1 / R θ m1) := mul_lt_mul_of_pos_left t1 H.hb
  have k2 : 0 ≤ 2 * θ * b * (b + 2) * g m2 := by positivity
  linarith

lemma neg_b_lt_mu : -b < mu θ b m1 m2 := by
  have := r1_pos H; have := r2_pos H; have := H.hθ; have := H.hb
  have t2 := tg2 H; have := g1_pos H
  unfold mu
  rw [lt_div_iff₀ (by positivity)]
  have e1 : (b + 2) / R θ m2 = (b + 2) * (1 / R θ m2) := by ring
  have : 0 < b / R θ m1 := by positivity
  rw [e1]
  have k1 : (b * (b + 2)) * (2 * θ * g m2) < (b * (b + 2)) * (1 / R θ m2) :=
    mul_lt_mul_of_pos_left t2 (by positivity)
  have k2 : 0 ≤ 2 * θ * b * g m1 := by positivity
  have k3 : 0 < b * (b / R θ m1) := by positivity
  linarith

lemma betaMid_mem (x : ℝ) :
    0 < lam θ b m1 m2 / R θ x ^ 3 / (b + 1) ∧ lam θ b m1 m2 / R θ x ^ 3 / (b + 1) < 1 := by
  have hl := lam_pos H; have hl2 := lam_lt H; have := H.hb
  have hR := one_le_R H.hθ.le x
  have hR3 : 1 ≤ R θ x ^ 3 := one_le_pow₀ hR
  constructor
  · positivity
  · rw [div_div, div_lt_one (by positivity)]
    nlinarith

lemma gammaMid_mem (x : ℝ) :
    0 < (1 - mu θ b m1 m2 / R θ x ^ 3) / (b + 1) ∧
      (1 - mu θ b m1 m2 / R θ x ^ 3) / (b + 1) < 1 := by
  have h1 := mu_lt_one H; have h2 := neg_b_lt_mu H; have := H.hb
  have hR := one_le_R H.hθ.le x
  have hR3 : 1 ≤ R θ x ^ 3 := one_le_pow₀ hR
  have hR3p : 0 < R θ x ^ 3 := by positivity
  have k1 : mu θ b m1 m2 / R θ x ^ 3 < 1 := by
    rw [div_lt_one hR3p]; nlinarith
  have k2 : -b < mu θ b m1 m2 / R θ x ^ 3 := by
    rw [lt_div_iff₀ hR3p]; nlinarith
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

lemma isStrategy_betaS : IsStrategy (betaS θ b m1 m2) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold betaS
    refine Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio ?_ measurable_const)
    unfold R; fun_prop
  · unfold betaS
    have := betaMid_mem H x
    split_ifs <;> constructor <;> linarith

lemma isStrategy_gammaS : IsStrategy (gammaS θ b m1 m2) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold gammaS
    refine Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio ?_ measurable_const)
    unfold R; fun_prop
  · unfold gammaS
    have := gammaMid_mem H x
    split_ifs <;> constructor <;> linarith

end bounds

/-! ### Primitives -/

lemma hasDerivAt_sR {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    HasDerivAt (fun t => (1 - 2 * t) / R θ t) (-2 / R θ t ^ 3) t := by
  have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    have := ((hasDerivAt_id t).const_mul 2).const_sub 1; simpa using this
  have := h2.div (hasDerivAt_R hθ t) (R_pos hθ t).ne'
  convert this using 1
  have hR := R_sq hθ t
  have hRp := R_pos hθ t
  field_simp
  rw [hR]; ring

lemma hasDerivAt_invR {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    HasDerivAt (fun t => 1 / R θ t) (2 * θ * (1 - 2 * t) / R θ t ^ 3) t := by
  have := (hasDerivAt_R hθ t).inv (R_pos hθ t).ne'
  convert this using 1
  · funext t; simp
  · have hRp := R_pos hθ t
    field_simp

/-- A piecewise function with three continuous pieces, integrated through primitives. -/
lemma pw_integral {m1 m2 : ℝ} (hm : m1 ≤ m2) {flo fm fhi Flo Fm Fhi : ℝ → ℝ}
    (hlo : ∀ t, HasDerivAt Flo (flo t) t) (hmid : ∀ t, HasDerivAt Fm (fm t) t)
    (hhi : ∀ t, HasDerivAt Fhi (fhi t) t)
    (clo : Continuous flo) (cm : Continuous fm) (chi : Continuous fhi) (a c : ℝ) :
    ∫ x in a..c, (if x < m1 then flo x else if x < m2 then fm x else fhi x) =
      (Flo (min c m1) + Fm (max m1 (min c m2)) + Fhi (max c m2)) -
        (Flo (min a m1) + Fm (max m1 (min a m2)) + Fhi (max a m2)) := by
  have cFlo : Continuous Flo := continuous_iff_continuousAt.2 fun t => (hlo t).continuousAt
  have cFm : Continuous Fm := continuous_iff_continuousAt.2 fun t => (hmid t).continuousAt
  have cFhi : Continuous Fhi := continuous_iff_continuousAt.2 fun t => (hhi t).continuousAt
  set P := fun x => Flo (min x m1) + Fm (max m1 (min x m2)) + Fhi (max x m2) with hP
  have hcount : ({m1, m2} : Set ℝ).Countable := (Set.toFinite _).countable
  refine integral_eq_of_hasDerivAt_off_countable P _ hcount
    (by rw [hP]; fun_prop) ?_ ?_
  · intro x hx
    have hx1 : x ≠ m1 := fun h => hx.2 (by simp [h])
    have hx2 : x ≠ m2 := fun h => hx.2 (by simp [h])
    rcases lt_or_gt_of_ne hx1 with h1 | h1
    · have e : P =ᶠ[𝓝 x] fun t => Flo t + Fm m1 + Fhi m2 := by
        filter_upwards [Iio_mem_nhds h1] with t ht
        have ht : t < m1 := ht
        simp only [hP]
        rw [min_eq_left ht.le, min_eq_left (ht.le.trans hm), max_eq_left (ht.le),
          max_eq_right (ht.le.trans hm)]
      have := ((hlo x).add_const (Fm m1)).add_const (Fhi m2)
      rw [if_pos h1]
      exact this.congr_of_eventuallyEq e
    rcases lt_or_gt_of_ne hx2 with h2 | h2
    · have e : P =ᶠ[𝓝 x] fun t => Flo m1 + Fm t + Fhi m2 := by
        filter_upwards [Ioo_mem_nhds h1 h2] with t ht
        simp only [hP]
        rw [min_eq_right ht.1.le, min_eq_left ht.2.le, max_eq_right ht.1.le,
          max_eq_right ht.2.le]
      have := ((hmid x).const_add (Flo m1)).add_const (Fhi m2)
      rw [if_neg (not_lt.2 h1.le), if_pos h2]
      exact this.congr_of_eventuallyEq e
    · have e : P =ᶠ[𝓝 x] fun t => Flo m1 + Fm m2 + Fhi t := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        have ht : m2 < t := ht
        simp only [hP]
        rw [min_eq_right (hm.trans ht.le), min_eq_right ht.le, max_eq_right hm,
          max_eq_left ht.le]
      have := (hhi x).const_add (Flo m1 + Fm m2)
      rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le)]
      exact this.congr_of_eventuallyEq e
  · have hd : IntervalIntegrable (fun x => |flo x| + |fm x| + |fhi x|) volume a c :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hd.mono_fun ?_ ?_
    · exact (Measurable.ite measurableSet_Iio clo.measurable
        (Measurable.ite measurableSet_Iio cm.measurable chi.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs]
      have := abs_nonneg (flo x); have := abs_nonneg (fm x); have := abs_nonneg (fhi x)
      rw [abs_of_nonneg (by positivity : 0 ≤ |flo x| + |fm x| + |fhi x|)]
      split_ifs <;> linarith

/-- Primitive of the middle piece of `γ*`. -/
def Fg0 (θ b m1 m2 t : ℝ) : ℝ := (t + mu θ b m1 m2 / 2 * ((1 - 2 * t) / R θ t)) / (b + 1)
/-- Primitive of the middle piece of `γ*(y)(1-2y)`. -/
def Fg1 (θ b m1 m2 t : ℝ) : ℝ := (g t - mu θ b m1 m2 / (2 * θ) * (1 / R θ t)) / (b + 1)
/-- Primitive of the middle piece of `β*`. -/
def Fb0 (θ b m1 m2 t : ℝ) : ℝ := -(lam θ b m1 m2 / 2) * ((1 - 2 * t) / R θ t) / (b + 1)
/-- Primitive of the middle piece of `β*(x)(1-2x)`. -/
def Fb1 (θ b m1 m2 t : ℝ) : ℝ := lam θ b m1 m2 / (2 * θ) * (1 / R θ t) / (b + 1)

section prim

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2)
include H

lemma hm12 : m1 ≤ m2 := by linarith [H.h12, H.h2]

lemma hd_Fg0 (t : ℝ) : HasDerivAt (Fg0 θ b m1 m2) ((1 - mu θ b m1 m2 / R θ t ^ 3) / (b + 1)) t := by
  have := (((hasDerivAt_id' t).add ((hasDerivAt_sR H.hθ.le t).const_mul (mu θ b m1 m2 / 2))).div_const
    (b + 1))
  unfold Fg0
  convert this using 1
  ring

lemma hd_Fg1 (t : ℝ) :
    HasDerivAt (Fg1 θ b m1 m2) ((1 - mu θ b m1 m2 / R θ t ^ 3) / (b + 1) * (1 - 2 * t)) t := by
  have := (((hasDerivAt_g t).sub ((hasDerivAt_invR H.hθ.le t).const_mul
    (mu θ b m1 m2 / (2 * θ)))).div_const (b + 1))
  unfold Fg1
  convert this using 1
  have := H.hb; have := H.hθ
  have := R_pos H.hθ.le t
  field_simp

lemma hd_Fb0 (t : ℝ) : HasDerivAt (Fb0 θ b m1 m2) (lam θ b m1 m2 / R θ t ^ 3 / (b + 1)) t := by
  have := ((hasDerivAt_sR H.hθ.le t).const_mul (-(lam θ b m1 m2 / 2))).div_const (b + 1)
  unfold Fb0
  convert this using 1
  have := H.hb
  have := R_pos H.hθ.le t
  field_simp

lemma hd_Fb1 (t : ℝ) :
    HasDerivAt (Fb1 θ b m1 m2) (lam θ b m1 m2 / R θ t ^ 3 / (b + 1) * (1 - 2 * t)) t := by
  have := ((hasDerivAt_invR H.hθ.le t).const_mul (lam θ b m1 m2 / (2 * θ))).div_const (b + 1)
  unfold Fb1
  convert this using 1
  have := H.hb; have := H.hθ
  have := R_pos H.hθ.le t
  field_simp

lemma cont_Rinv3 : Continuous fun t => 1 / R θ t ^ 3 := by
  have := fun t => (R_pos H.hθ.le t).ne'
  exact continuous_const.div ((continuous_R θ).pow 3) (fun t => pow_ne_zero 3 (this t))

lemma cont_gmid : Continuous fun t => (1 - mu θ b m1 m2 / R θ t ^ 3) / (b + 1) :=
  (continuous_const.sub (continuous_const.div ((continuous_R θ).pow 3)
    (fun t => pow_ne_zero 3 (R_pos H.hθ.le t).ne'))).div_const _

lemma cont_bmid : Continuous fun t => lam θ b m1 m2 / R θ t ^ 3 / (b + 1) :=
  (continuous_const.div ((continuous_R θ).pow 3)
    (fun t => pow_ne_zero 3 (R_pos H.hθ.le t).ne')).div_const _

lemma int_gammaS (x : ℝ) : ∫ y in (0:ℝ)..x, gammaS θ b m1 m2 y =
    (Fg0 θ b m1 m2 (max m1 (min x m2)) + max x m2) - (Fg0 θ b m1 m2 m1 + m2) := by
  have e : gammaS θ b m1 m2 = fun y => if y < m1 then (0:ℝ) else if y < m2 then
      (1 - mu θ b m1 m2 / R θ y ^ 3) / (b + 1) else 1 := rfl
  have hc := cont_Rinv3 H
  rw [e, pw_integral (hm12 H) (Flo := fun _ => 0) (Fhi := id) (fun t => hasDerivAt_const t 0)
    (hd_Fg0 H) (hasDerivAt_id) continuous_const (cont_gmid H) continuous_const]
  simp only [id]
  rw [min_eq_left (by linarith [H.h2] : (0:ℝ) ≤ m2), max_eq_left (H.h1.le),
    max_eq_right (by linarith [H.h2] : (0:ℝ) ≤ m2)]
  ring

lemma int_gammaS_s (x : ℝ) : ∫ y in (0:ℝ)..x, gammaS θ b m1 m2 y * (1 - 2 * y) =
    (Fg1 θ b m1 m2 (max m1 (min x m2)) + g (max x m2)) - (Fg1 θ b m1 m2 m1 + g m2) := by
  have e : (fun y => gammaS θ b m1 m2 y * (1 - 2 * y)) = fun y => if y < m1 then (0:ℝ) else
      if y < m2 then (1 - mu θ b m1 m2 / R θ y ^ 3) / (b + 1) * (1 - 2 * y) else 1 - 2 * y := by
    funext y; unfold gammaS; split_ifs <;> ring
  rw [e, pw_integral (hm12 H) (Flo := fun _ => 0) (Fhi := g) (fun t => hasDerivAt_const t 0)
    (hd_Fg1 H) hasDerivAt_g continuous_const ((cont_gmid H).mul (by fun_prop)) (by fun_prop)]
  rw [min_eq_left (by linarith [H.h2] : (0:ℝ) ≤ m2), max_eq_left (H.h1.le),
    max_eq_right (by linarith [H.h2] : (0:ℝ) ≤ m2)]
  ring

lemma int_betaS (x : ℝ) : ∫ y in (0:ℝ)..x, betaS θ b m1 m2 y =
    (min x m1 + Fb0 θ b m1 m2 (max m1 (min x m2)) + max x m2) - (Fb0 θ b m1 m2 m1 + m2) := by
  have e : betaS θ b m1 m2 = fun y => if y < m1 then (1:ℝ) else if y < m2 then
      lam θ b m1 m2 / R θ y ^ 3 / (b + 1) else 1 := rfl
  rw [e, pw_integral (hm12 H) (Flo := id) (Fhi := id) hasDerivAt_id
    (hd_Fb0 H) hasDerivAt_id continuous_const (cont_bmid H) continuous_const]
  simp only [id]
  rw [min_eq_left H.h1.le, min_eq_left (by linarith [H.h2] : (0:ℝ) ≤ m2), max_eq_left (H.h1.le),
    max_eq_right (by linarith [H.h2] : (0:ℝ) ≤ m2)]
  ring

lemma int_betaS_s (x : ℝ) : ∫ y in (0:ℝ)..x, betaS θ b m1 m2 y * (1 - 2 * y) =
    (g (min x m1) + Fb1 θ b m1 m2 (max m1 (min x m2)) + g (max x m2)) -
      (Fb1 θ b m1 m2 m1 + g m2) := by
  have e : (fun y => betaS θ b m1 m2 y * (1 - 2 * y)) = fun y => if y < m1 then 1 - 2 * y else
      if y < m2 then lam θ b m1 m2 / R θ y ^ 3 / (b + 1) * (1 - 2 * y) else 1 - 2 * y := by
    funext y; unfold betaS; split_ifs <;> ring
  rw [e, pw_integral (hm12 H) (Flo := g) (Fhi := g) hasDerivAt_g
    (hd_Fb1 H) hasDerivAt_g (by fun_prop) ((cont_bmid H).mul (by fun_prop)) (by fun_prop)]
  rw [min_eq_left H.h1.le, min_eq_left (by linarith [H.h2] : (0:ℝ) ≤ m2), max_eq_left (H.h1.le),
    max_eq_right (by linarith [H.h2] : (0:ℝ) ≤ m2)]
  unfold g; ring

/-! ### The relations given by `(eq:pos)` and the definitions of `λ` and `μ` -/

lemma K1 (He : EqPos θ b m1 m2) :
    -(b + 2) * ((Fg0 θ b m1 m2 m2 + 1) - (Fg0 θ b m1 m2 m1 + m2)) =
      mu θ b m1 m2 * (1 - 2 * m1) / R θ m1 - (1 + (1 - 2 * m1)) := by
  have := H.hb; have := r1_pos H; have := r2_pos H
  have h : -(b + 2) * ((Fg0 θ b m1 m2 m2 + 1) - (Fg0 θ b m1 m2 m1 + m2)) -
      (mu θ b m1 m2 * (1 - 2 * m1) / R θ m1 - (1 + (1 - 2 * m1))) =
      -(1 / (2 * (b + 1))) * E2 θ b m1 m2 := by
    unfold E2 Fg0; field_simp; ring
  rw [He.2] at h; linarith

lemma K2 : -(b + 2) * θ * ((Fg1 θ b m1 m2 m2 + g 1) - (Fg1 θ b m1 m2 m1 + g m2)) =
    2 * θ * g m1 - mu θ b m1 m2 / R θ m1 := by
  have := H.hb; have := r1_pos H; have := r2_pos H; have := H.hθ
  unfold Fg1 mu; field_simp; unfold g; ring

lemma K3 (He : EqPos θ b m1 m2) :
    b * ((m1 + Fb0 θ b m1 m2 m2 + 1) - (Fb0 θ b m1 m2 m1 + m2)) - (2 * b + 2) * m1 =
      lam θ b m1 m2 * (1 - 2 * m1) / R θ m1 := by
  have := H.hb; have := r1_pos H; have := r2_pos H
  have h : b * ((m1 + Fb0 θ b m1 m2 m2 + 1) - (Fb0 θ b m1 m2 m1 + m2)) - (2 * b + 2) * m1 -
      lam θ b m1 m2 * (1 - 2 * m1) / R θ m1 = -(1 / (2 * (b + 1))) * E1 θ b m1 m2 := by
    unfold E1 Fb0; field_simp; ring
  rw [He.1] at h; linarith

lemma K4 : b * θ * ((g m1 + Fb1 θ b m1 m2 m2 + g 1) - (Fb1 θ b m1 m2 m1 + g m2)) -
    (2 * b + 2) * θ * g m1 = -lam θ b m1 m2 / R θ m1 := by
  have := H.hb; have := r1_pos H; have := r2_pos H; have := H.hθ
  unfold Fb1 lam; field_simp; unfold g; ring

end prim

/-! ### The comparisons against the two strategies, region by region -/

section regions

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2) (He : EqPos θ b m1 m2)
include H He

omit He in
lemma at_one : max m1 (min 1 m2) = m2 ∧ max 1 m2 = 1 ∧ min 1 m1 = m1 :=
  ⟨by rw [min_eq_right H.h21.le, max_eq_right (hm12 H)], max_eq_left H.h21.le,
    min_eq_right (by linarith [H.h12])⟩

lemma Δ_low {x : ℝ} (hx : x ∈ Icc 0 m1) :
    Δ θ b (gammaS θ b m1 m2) x = ((1 - 2 * x) - (1 - 2 * m1)) * (1 - mu θ b m1 m2 / R θ m1) +
      2 * θ * (1 - 2 * x) * (g m1 - g x) := by
  have hg := isStrategy_gammaS H
  have hm := hm12 H
  rw [FgmPosBasic.Δ_eq θ b hg ⟨hx.1, by linarith [hx.2, H.h12]⟩, piF_eq_prim b hg,
    chi_eq_prim b hg, int_gammaS H, int_gammaS H, int_gammaS_s H, int_gammaS_s H]
  obtain ⟨o1, o2, -⟩ := at_one H
  rw [o1, o2, min_eq_left (hx.2.trans hm), max_eq_left hx.2, max_eq_right (hx.2.trans hm)]
  have k1 := K1 H He; have k2 := K2 H
  unfold g at k2 ⊢; unfold A
  linear_combination k1 + (1 - 2 * x) * k2

lemma Δ_mid {x : ℝ} (hx : x ∈ Icc m1 m2) : Δ θ b (gammaS θ b m1 m2) x = 0 := by
  have hg := isStrategy_gammaS H
  rw [FgmPosBasic.Δ_eq θ b hg ⟨by linarith [hx.1, H.h1], by linarith [hx.2, H.h21]⟩,
    piF_eq_prim b hg, chi_eq_prim b hg, int_gammaS H, int_gammaS H, int_gammaS_s H,
    int_gammaS_s H]
  obtain ⟨o1, o2, -⟩ := at_one H
  rw [o1, o2, min_eq_left hx.2, max_eq_right hx.1, max_eq_right hx.2]
  have k1 := K1 H He; have k2 := K2 H
  have := H.hb; have := H.hθ; have := R_pos H.hθ.le x; have := r1_pos H
  linear_combination (norm := skip) k1 + (1 - 2 * x) * k2
  unfold A Fg0 Fg1 g
  field_simp
  ring

lemma Δ_high {x : ℝ} (hx : x ∈ Icc m2 1) :
    Δ θ b (gammaS θ b m1 m2) x = ((1 - 2 * m2) - (1 - 2 * x)) * (b + mu θ b m1 m2 / R θ m2) +
      2 * b * θ * (1 - 2 * x) * (g x - g m2) := by
  have hg := isStrategy_gammaS H
  have hm := hm12 H
  rw [FgmPosBasic.Δ_eq θ b hg ⟨by linarith [hx.1, H.h2], hx.2⟩,
    piF_eq_prim b hg, chi_eq_prim b hg, int_gammaS H, int_gammaS H, int_gammaS_s H,
    int_gammaS_s H]
  obtain ⟨o1, o2, -⟩ := at_one H
  rw [o1, o2, min_eq_right hx.1, max_eq_right hm, max_eq_left hx.1]
  have k1 := K1 H He; have k2 := K2 H
  have := H.hb; have := H.hθ; have := r2_pos H; have := r1_pos H
  linear_combination (norm := skip) k1 + (1 - 2 * x) * k2
  unfold A Fg0 Fg1 g
  field_simp
  ring

lemma z_low {y : ℝ} (hy : y ∈ Icc 0 m1) :
    z θ b (betaS θ b m1 m2) y = ((1 - 2 * y) - (1 - 2 * m1)) * (b + 1 - lam θ b m1 m2 / R θ m1) +
      2 * (b + 1) * θ * (1 - 2 * y) * (g m1 - g y) := by
  have hβ := isStrategy_betaS H
  have hm := hm12 H
  rw [FgmPosBasic.z_eq θ b hβ ⟨hy.1, by linarith [hy.2, H.h12]⟩, u_eq_prim b hβ,
    w_eq_prim b hβ, int_betaS H, int_betaS H, int_betaS_s H, int_betaS_s H]
  obtain ⟨o1, o2, o3⟩ := at_one H
  rw [o1, o2, o3, min_eq_left hy.2, min_eq_left (hy.2.trans hm), max_eq_left hy.2,
    max_eq_right (hy.2.trans hm)]
  have k3 := K3 H He; have k4 := K4 H
  unfold g at k4 ⊢
  linear_combination k3 + (1 - 2 * y) * k4

lemma z_mid {y : ℝ} (hy : y ∈ Icc m1 m2) : z θ b (betaS θ b m1 m2) y = 0 := by
  have hβ := isStrategy_betaS H
  rw [FgmPosBasic.z_eq θ b hβ ⟨by linarith [hy.1, H.h1], by linarith [hy.2, H.h21]⟩,
    u_eq_prim b hβ, w_eq_prim b hβ, int_betaS H, int_betaS H, int_betaS_s H, int_betaS_s H]
  obtain ⟨o1, o2, o3⟩ := at_one H
  rw [o1, o2, o3, min_eq_right hy.1, min_eq_left hy.2, max_eq_right hy.1, max_eq_right hy.2]
  have k3 := K3 H He; have k4 := K4 H
  have := H.hb; have := H.hθ; have := R_pos H.hθ.le y; have := r1_pos H
  linear_combination (norm := skip) k3 + (1 - 2 * y) * k4
  unfold Fb0 Fb1 g
  field_simp
  ring

lemma z_high {y : ℝ} (hy : y ∈ Icc m2 1) :
    z θ b (betaS θ b m1 m2) y = -(((1 - 2 * m2) - (1 - 2 * y)) * (b + 1 - lam θ b m1 m2 / R θ m2)) -
      2 * (b + 1) * θ * (1 - 2 * y) * (g y - g m2) := by
  have hβ := isStrategy_betaS H
  have hm := hm12 H
  rw [FgmPosBasic.z_eq θ b hβ ⟨by linarith [hy.1, H.h2], hy.2⟩, u_eq_prim b hβ,
    w_eq_prim b hβ, int_betaS H, int_betaS H, int_betaS_s H, int_betaS_s H]
  obtain ⟨o1, o2, o3⟩ := at_one H
  rw [o1, o2, o3, min_eq_right (hm.trans hy.1), min_eq_right hy.1, max_eq_right hm,
    max_eq_left hy.1]
  have k3 := K3 H He; have k4 := K4 H
  have := H.hb; have := H.hθ; have := r2_pos H; have := r1_pos H
  linear_combination (norm := skip) k3 + (1 - 2 * y) * k4
  unfold Fb0 Fb1 g
  field_simp
  ring

end regions

/-! ### Signs -/

section signs

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2)
include H

lemma one_sub_mu_div_pos : 0 < 1 - mu θ b m1 m2 / R θ m1 := by
  have := mu_lt_one H; have := one_le_R H.hθ.le m1; have := r1_pos H
  have : mu θ b m1 m2 / R θ m1 < 1 := by rw [div_lt_one (r1_pos H)]; linarith
  linarith

lemma b_add_mu_div_pos : 0 < b + mu θ b m1 m2 / R θ m2 := by
  have := neg_b_lt_mu H; have := one_le_R H.hθ.le m2; have := r2_pos H; have := H.hb
  have : -b < mu θ b m1 m2 / R θ m2 := by rw [lt_div_iff₀ (r2_pos H)]; nlinarith
  linarith

lemma K_sub_lam_div_pos {r : ℝ} (hr : 1 ≤ r) : 0 < b + 1 - lam θ b m1 m2 / r := by
  have := lam_lt H; have := lam_pos H; have := H.hb
  have : lam θ b m1 m2 / r < b + 1 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

lemma g_diff_low {x : ℝ} (hx : x ∈ Icc 0 m1) : 0 ≤ g m1 - g x ∧ (x < m1 → 0 < g m1 - g x) := by
  have e : g m1 - g x = (m1 - x) * (1 - m1 - x) := by unfold g; ring
  rw [e]
  have := H.h12
  exact ⟨mul_nonneg (by linarith [hx.2]) (by linarith [hx.2]),
    fun h => mul_pos (by linarith) (by linarith [hx.2])⟩

lemma g_diff_high {x : ℝ} (hx : x ∈ Icc m2 1) :
    0 ≤ (1 - 2 * x) * (g x - g m2) ∧ (m2 < x → 0 < (1 - 2 * x) * (g x - g m2)) := by
  have e : (1 - 2 * x) * (g x - g m2) = (2 * x - 1) * ((x - m2) * (x + m2 - 1)) := by
    unfold g; ring
  rw [e]
  have := H.h2
  exact ⟨mul_nonneg (by linarith [hx.1]) (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])),
    fun h => mul_pos (by linarith) (mul_pos (by linarith) (by linarith [hx.1]))⟩

variable (He : EqPos θ b m1 m2)
include He

lemma Δ_low_pos {x : ℝ} (hx : x ∈ Icc 0 m1) :
    0 ≤ Δ θ b (gammaS θ b m1 m2) x ∧ (x < m1 → 0 < Δ θ b (gammaS θ b m1 m2) x) := by
  rw [Δ_low H He hx]
  have a := one_sub_mu_div_pos H
  obtain ⟨g1, g2⟩ := g_diff_low H hx
  have := H.hθ; have := H.h12
  have hs : 0 ≤ 1 - 2 * x := by linarith [hx.2]
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ 2 * θ * (1 - 2 * x) * (g m1 - g x) := by positivity
    have : 0 ≤ ((1 - 2 * x) - (1 - 2 * m1)) * (1 - mu θ b m1 m2 / R θ m1) :=
      mul_nonneg (by linarith [hx.2]) a.le
    linarith
  · have : 0 ≤ 2 * θ * (1 - 2 * x) * (g m1 - g x) := by positivity
    have : 0 < ((1 - 2 * x) - (1 - 2 * m1)) * (1 - mu θ b m1 m2 / R θ m1) :=
      mul_pos (by linarith) a
    linarith

lemma Δ_high_pos {x : ℝ} (hx : x ∈ Icc m2 1) :
    0 ≤ Δ θ b (gammaS θ b m1 m2) x ∧ (m2 < x → 0 < Δ θ b (gammaS θ b m1 m2) x) := by
  rw [Δ_high H He hx]
  have a := b_add_mu_div_pos H
  obtain ⟨g1, g2⟩ := g_diff_high H hx
  have := H.hθ; have := H.hb
  have e : 2 * b * θ * (1 - 2 * x) * (g x - g m2) = 2 * b * θ * ((1 - 2 * x) * (g x - g m2)) := by
    ring
  rw [e]
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ 2 * b * θ * ((1 - 2 * x) * (g x - g m2)) := by positivity
    have : 0 ≤ ((1 - 2 * m2) - (1 - 2 * x)) * (b + mu θ b m1 m2 / R θ m2) :=
      mul_nonneg (by linarith [hx.1]) a.le
    linarith
  · have : 0 ≤ 2 * b * θ * ((1 - 2 * x) * (g x - g m2)) := by positivity
    have : 0 < ((1 - 2 * m2) - (1 - 2 * x)) * (b + mu θ b m1 m2 / R θ m2) :=
      mul_pos (by linarith) a
    linarith

lemma z_low_pos {y : ℝ} (hy : y ∈ Icc 0 m1) :
    0 ≤ z θ b (betaS θ b m1 m2) y ∧ (y < m1 → 0 < z θ b (betaS θ b m1 m2) y) := by
  rw [z_low H He hy]
  have a := K_sub_lam_div_pos H (one_le_R H.hθ.le m1)
  obtain ⟨g1, g2⟩ := g_diff_low H hy
  have := H.hθ; have := H.h12; have := H.hb
  have hs : 0 ≤ 1 - 2 * y := by linarith [hy.2]
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ 2 * (b + 1) * θ * (1 - 2 * y) * (g m1 - g y) := by positivity
    have : 0 ≤ ((1 - 2 * y) - (1 - 2 * m1)) * (b + 1 - lam θ b m1 m2 / R θ m1) :=
      mul_nonneg (by linarith [hy.2]) a.le
    linarith
  · have : 0 ≤ 2 * (b + 1) * θ * (1 - 2 * y) * (g m1 - g y) := by positivity
    have : 0 < ((1 - 2 * y) - (1 - 2 * m1)) * (b + 1 - lam θ b m1 m2 / R θ m1) :=
      mul_pos (by linarith) a
    linarith

lemma z_high_neg {y : ℝ} (hy : y ∈ Icc m2 1) :
    z θ b (betaS θ b m1 m2) y ≤ 0 ∧ (m2 < y → z θ b (betaS θ b m1 m2) y < 0) := by
  rw [z_high H He hy]
  have a := K_sub_lam_div_pos H (one_le_R H.hθ.le m2)
  obtain ⟨g1, g2⟩ := g_diff_high H hy
  have := H.hθ; have := H.hb
  have e : 2 * (b + 1) * θ * (1 - 2 * y) * (g y - g m2) =
      2 * (b + 1) * θ * ((1 - 2 * y) * (g y - g m2)) := by ring
  rw [e]
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ 2 * (b + 1) * θ * ((1 - 2 * y) * (g y - g m2)) := by positivity
    have : 0 ≤ ((1 - 2 * m2) - (1 - 2 * y)) * (b + 1 - lam θ b m1 m2 / R θ m2) :=
      mul_nonneg (by linarith [hy.1]) a.le
    linarith
  · have : 0 ≤ 2 * (b + 1) * θ * ((1 - 2 * y) * (g y - g m2)) := by positivity
    have : 0 < ((1 - 2 * m2) - (1 - 2 * y)) * (b + 1 - lam θ b m1 m2 / R θ m2) :=
      mul_pos (by linarith) a
    linarith

end signs

/-! ### The certificate and the value -/

section cert

variable {θ b m1 m2 : ℝ} (H : Hyp θ b m1 m2) (He : EqPos θ b m1 m2)
include H He

/-- `(β(x) - β*(x)) Δ_{γ*}(x) ≤ 0` on `[0,1]`. -/
lemma bet_pointwise {β : ℝ → ℝ} (hβ : IsStrategy β) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (β x - betaS θ b m1 m2 x) * Δ θ b (gammaS θ b m1 m2) x ≤ 0 := by
  have hb1 := (hβ.2 x).2
  by_cases h1 : x < m1
  · have := (Δ_low_pos H He ⟨hx.1, h1.le⟩).1
    simp only [betaS, if_pos h1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this
  by_cases h2 : x ≤ m2
  · rw [Δ_mid H He ⟨not_lt.1 h1, h2⟩, mul_zero]
  · have := (Δ_high_pos H He ⟨(not_le.1 h2).le, hx.2⟩).1
    simp only [betaS, if_neg h1, if_neg (by linarith : ¬ x < m2)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) this

/-- `(γ(y) - γ*(y)) z_{β*}(y) ≥ 0` on `[0,1]`. -/
lemma call_pointwise {γ : ℝ → ℝ} (hγ : IsStrategy γ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ (γ y - gammaS θ b m1 m2 y) * z θ b (betaS θ b m1 m2) y := by
  have hg := hγ.2 y
  by_cases h1 : y < m1
  · have := (z_low_pos H He ⟨hy.1, h1.le⟩).1
    simp only [gammaS, if_pos h1]
    exact mul_nonneg (by linarith) this
  by_cases h2 : y ≤ m2
  · rw [z_mid H He ⟨not_lt.1 h1, h2⟩, mul_zero]
  · have := (z_high_neg H He ⟨(not_le.1 h2).le, hy.2⟩).1
    simp only [gammaS, if_neg h1, if_neg (by linarith : ¬ y < m2)]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this

omit H He in
lemma ae_unit {p : ℝ → Prop} (hp : ∀ x ∈ Icc (0:ℝ) 1, p x) : ∀ᵐ x ∂μ, p x := by
  unfold μ
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall hp

/-- `γ*` concedes at most `W(β*, γ*)`. -/
theorem W_le_star {β : ℝ → ℝ} (hβ : IsStrategy β) :
    W θ b β (gammaS θ b m1 m2) ≤ W θ b (betaS θ b m1 m2) (gammaS θ b m1 m2) := by
  have := W_sub_W_bet θ b (isStrategy_betaS H) hβ (isStrategy_gammaS H)
  have hle : ∫ x, (β x - betaS θ b m1 m2 x) * Δ θ b (gammaS θ b m1 m2) x ∂μ ≤ 0 :=
    integral_nonpos_of_ae (ae_unit fun x hx => bet_pointwise H He hβ hx)
  linarith

/-- `β*` guarantees at least `W(β*, γ*)`. -/
theorem star_le_W {γ : ℝ → ℝ} (hγ : IsStrategy γ) :
    W θ b (betaS θ b m1 m2) (gammaS θ b m1 m2) ≤ W θ b (betaS θ b m1 m2) γ := by
  have := W_sub_W_call θ b (isStrategy_betaS H) (isStrategy_gammaS H) hγ
  have hle : 0 ≤ ∫ y, (γ y - gammaS θ b m1 m2 y) * z θ b (betaS θ b m1 m2) y ∂μ :=
    integral_nonneg_of_ae (ae_unit fun y hy => call_pointwise H He hγ hy)
  linarith

omit H He in
lemma hd_Flo : ∀ t, HasDerivAt (fun x => -(m1 - x) ^ 2 * (1 - mu θ b m1 m2 / R θ m1) +
    2 * θ * (g m1 * g x - g x ^ 2 / 2))
    (((1 - 2 * t) - (1 - 2 * m1)) * (1 - mu θ b m1 m2 / R θ m1) +
      2 * θ * (1 - 2 * t) * (g m1 - g t)) t := by
  intro t
  have h1 := ((((hasDerivAt_id' t).const_sub m1).pow 2).neg).mul_const
    (1 - mu θ b m1 m2 / R θ m1)
  have h2 := (((hasDerivAt_g t).const_mul (g m1)).sub ((hasDerivAt_g t).pow 2 |>.div_const 2))
    |>.const_mul (2 * θ)
  convert h1.add h2 using 1
  push_cast; ring

omit H He in
lemma hd_Fhi : ∀ t, HasDerivAt (fun x => (x - m2) ^ 2 * (b + mu θ b m1 m2 / R θ m2) +
    2 * b * θ * (g x ^ 2 / 2 - g m2 * g x))
    (((1 - 2 * m2) - (1 - 2 * t)) * (b + mu θ b m1 m2 / R θ m2) +
      2 * b * θ * (1 - 2 * t) * (g t - g m2)) t := by
  intro t
  have h1 := (((hasDerivAt_id' t).sub_const m2).pow 2).mul_const (b + mu θ b m1 m2 / R θ m2)
  have h2 := (((hasDerivAt_g t).pow 2 |>.div_const 2).sub ((hasDerivAt_g t).const_mul (g m2)))
    |>.const_mul (2 * b * θ)
  convert h1.add h2 using 1
  push_cast; ring

/-- **Theorem `thm:fgmpos`(d)**: `W(β*, γ*) = V`. -/
theorem W_star_eq : W θ b (betaS θ b m1 m2) (gammaS θ b m1 m2) = Vpos θ b m1 m2 := by
  rw [W_eq_bet θ b (isStrategy_betaS H) (isStrategy_gammaS H), FgmPosBasic.W0_eq_zero, zero_add,
    integral_μ_eq]
  have hm := hm12 H
  set Dlo := fun t => ((1 - 2 * t) - (1 - 2 * m1)) * (1 - mu θ b m1 m2 / R θ m1) +
      2 * θ * (1 - 2 * t) * (g m1 - g t) with hDlo
  set Dhi := fun t => ((1 - 2 * m2) - (1 - 2 * t)) * (b + mu θ b m1 m2 / R θ m2) +
      2 * b * θ * (1 - 2 * t) * (g t - g m2) with hDhi
  rw [intervalIntegral.integral_congr (g := fun x => if x < m1 then Dlo x else
      if x < m2 then (fun _ => (0:ℝ)) x else Dhi x)]
  · rw [pw_integral hm hd_Flo (fun t => hasDerivAt_const t (0:ℝ)) hd_Fhi
      (by unfold g; fun_prop) continuous_const (by unfold g; fun_prop)]
    obtain ⟨o1, o2, o3⟩ := at_one H
    rw [o2, o3, min_eq_left H.h1.le, max_eq_right (by linarith [H.h2] : (0:ℝ) ≤ m2)]
    unfold Vpos g; ring
  · intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    by_cases h1 : x < m1
    · simp only [betaS, if_pos h1, one_mul]
      rw [Δ_low H He ⟨hx.1, h1.le⟩]
    by_cases h2 : x < m2
    · simp only [if_neg h1, if_pos h2]
      rw [Δ_mid H He ⟨not_lt.1 h1, h2.le⟩, mul_zero]
    · simp only [betaS, if_neg h1, if_neg h2, one_mul]
      rw [Δ_high H He ⟨not_lt.1 h2, hx.2⟩]

/-- **Theorem `thm:fgmpos`(b), existence, and (d)**, as a certificate: for a solution
`0 < m₁ < 1/2 < m₂ < 1` of `(eq:pos)`, the strategies `β*` and `γ*` are strategies whose
probabilities in the middle interval lie strictly between 0 and 1; `β*` guarantees at least
`V` against every strategy of the second player, `γ*` concedes at most `V` against every
strategy of the first, `W(β*,γ*) = V`, and the pair is an equilibrium. -/
theorem thm_fgmpos_b_exists :
    IsStrategy (betaS θ b m1 m2) ∧ IsStrategy (gammaS θ b m1 m2) ∧
    (∀ x, 0 < lam θ b m1 m2 / R θ x ^ 3 / (b + 1) ∧ lam θ b m1 m2 / R θ x ^ 3 / (b + 1) < 1) ∧
    (∀ x, 0 < (1 - mu θ b m1 m2 / R θ x ^ 3) / (b + 1) ∧
      (1 - mu θ b m1 m2 / R θ x ^ 3) / (b + 1) < 1) ∧
    (∀ γ, IsStrategy γ → Vpos θ b m1 m2 ≤ W θ b (betaS θ b m1 m2) γ) ∧
    (∀ β, IsStrategy β → W θ b β (gammaS θ b m1 m2) ≤ Vpos θ b m1 m2) ∧
    W θ b (betaS θ b m1 m2) (gammaS θ b m1 m2) = Vpos θ b m1 m2 ∧
    IsEquilibrium θ b (betaS θ b m1 m2) (gammaS θ b m1 m2) := by
  have hV := W_star_eq H He
  refine ⟨isStrategy_betaS H, isStrategy_gammaS H, betaMid_mem H, gammaMid_mem H,
    fun γ hγ => hV ▸ star_le_W H He hγ, fun β hβ => hV ▸ W_le_star H He hβ, hV,
    isStrategy_betaS H, isStrategy_gammaS H, fun β hβ => W_le_star H He hβ,
    fun γ hγ => star_le_W H He hγ⟩

end cert

end

end VNGeneral.FgmPosEq
