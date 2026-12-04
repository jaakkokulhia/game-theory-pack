import Mathlib

/-!
# The continuous three-player model: integrals over the unit cube

Infrastructure for `NewmanThree.lean` (Theorem `thm:three` of *Newman's Poker with Finitely Many
Cards, and a Three-Player Model*). The first part follows the (unbuilt) file
`KuhnLean/Newman/Three.lean`: the hands are independent and uniform on `[0, 1]`, and an
expectation is the iterated integral over the three hands (`E`), which for a bounded measurable
integrand is the integral over the cube by Fubini's theorem.

* `μ`: the uniform law on `[0, 1]`; `Good3`: jointly measurable and bounded.
* `E_swap12`, `E_swap23`: exchanging the order of integration.
* `IsStrat`: a measurable function with values in `[0, 1]`.
* `E_mix`, `E_dev`: the expectation when the outermost player mixes two actions hand by hand,
  and the resulting best-reply criterion through the pointwise gain.
* `piece`, `int2`, `int3`, `int4`: integrals over `[0, 1]` of functions that are constant on the
  open pieces of a partition; `int_eqOn`: integrals of a function equal to a continuous one on an
  open interval.
-/

open MeasureTheory Set

noncomputable section

namespace KNGaps.NewmanThreeBase

/-- The uniform distribution on `[0, 1]`. -/
abbrev μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ := ⟨by simp [Measure.restrict_apply]⟩

/-- A function of three hands that is jointly measurable and bounded. -/
def Good3 (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun w : ℝ × ℝ × ℝ => F w.1 w.2.1 w.2.2) ∧ ∃ M, ∀ x y z, |F x y z| ≤ M

/-- The expectation over three independent uniform hands, as an iterated integral. -/
def E (F : ℝ → ℝ → ℝ → ℝ) : ℝ := ∫ x, ∫ y, ∫ z, F x y z ∂μ ∂μ ∂μ

section good

variable {F G : ℝ → ℝ → ℝ → ℝ}

lemma bound_int {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := M) (Filter.Eventually.of_forall
    (fun x => (Real.norm_eq_abs (f x)).symm ▸ h x))
  simpa using this

lemma int_of_bound {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    simpa using h x)

lemma meas_pair (hF : Good3 F) :
    Measurable (fun p : ℝ × ℝ => ∫ z, F p.1 p.2 z ∂μ) := by
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2) :=
    hF.1.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma int_z (hF : Good3 F) (x y : ℝ) : Integrable (fun z => F x y z) μ := by
  obtain ⟨M, hM⟩ := hF.2
  exact int_of_bound (hF.1.comp (f := fun z : ℝ => (x, y, z)) (by fun_prop)) (hM x y)

lemma int_y (hF : Good3 F) (x : ℝ) : Integrable (fun y => ∫ z, F x y z ∂μ) μ := by
  obtain ⟨M, hM⟩ := hF.2
  exact int_of_bound ((meas_pair hF).comp (f := fun y : ℝ => (x, y)) (by fun_prop))
    fun y => bound_int (hM x y)

lemma int_x (hF : Good3 F) : Integrable (fun x => ∫ y, ∫ z, F x y z ∂μ ∂μ) μ := by
  obtain ⟨M, hM⟩ := hF.2
  have h : Measurable (fun x => ∫ y, ∫ z, F x y z ∂μ ∂μ) :=
    ((meas_pair hF).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  exact int_of_bound h fun x => bound_int fun y => bound_int (hM x y)

/-- Exchanging the two outer integrals. -/
lemma E_swap12 (hF : Good3 F) : E F = E (fun y x z => F x y z) := by
  obtain ⟨M, hM⟩ := hF.2
  unfold E
  refine integral_integral_swap ?_
  refine Integrable.of_bound (meas_pair hF).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => ?_)
  simpa [Function.uncurry] using bound_int (hM p.1 p.2)

/-- Exchanging the two inner integrals. -/
lemma E_swap23 (hF : Good3 F) : E F = E (fun x z y => F x y z) := by
  obtain ⟨M, hM⟩ := hF.2
  unfold E
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_integral_swap ?_
  refine Integrable.of_bound
    (hF.1.comp (f := fun p : ℝ × ℝ => (x, p.1, p.2)) (by fun_prop)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => ?_)
  simpa [Function.uncurry] using hM x p.1 p.2

end good

/-- A strategy: the probability of betting, or of calling, with each hand; measurable, with
values in `[0, 1]`. -/
def IsStrat (s : ℝ → ℝ) : Prop := Measurable s ∧ ∀ x, 0 ≤ s x ∧ s x ≤ 1

section deviation

variable {F0 F1 : ℝ → ℝ → ℝ → ℝ}

/-- With a hand-by-hand mixture of two actions, the expectation is the integral over the player's
own hand of the expectation of the first action plus the probability of the second times the
gain from it. -/
lemma E_mix (h0 : Good3 F0) (h1 : Good3 F1) (s : ℝ → ℝ) :
    E (fun t y z => F0 t y z + s t * F1 t y z) =
      ∫ t, (∫ y, ∫ z, F0 t y z ∂μ ∂μ) + s t * ∫ y, ∫ z, F1 t y z ∂μ ∂μ ∂μ := by
  unfold E
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have e : ∀ y, ∫ z, F0 t y z + s t * F1 t y z ∂μ = ∫ z, F0 t y z ∂μ + s t * ∫ z, F1 t y z ∂μ :=
    fun y => by rw [integral_add (int_z h0 t y) ((int_z h1 t y).const_mul _), integral_const_mul]
  simp only [e]
  rw [integral_add (int_y h0 t) ((int_y h1 t).const_mul _), integral_const_mul]

/-- **No profitable deviation.** If, at every hand, the second action gains where `s` plays it
and loses where `s` avoids it, no strategy `s'` does better than `s`. -/
lemma E_dev (h0 : Good3 F0) (h1 : Good3 F1) {s s' : ℝ → ℝ} (hs : IsStrat s) (hs' : IsStrat s')
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, (s' t - s t) * ∫ y, ∫ z, F1 t y z ∂μ ∂μ ≤ 0) :
    E (fun t y z => F0 t y z + s' t * F1 t y z) ≤ E (fun t y z => F0 t y z + s t * F1 t y z) := by
  rw [E_mix h0 h1, E_mix h0 h1]
  have hQ1 := int_x h1
  have i1 : ∀ u : ℝ → ℝ, IsStrat u →
      Integrable (fun t => u t * ∫ y, ∫ z, F1 t y z ∂μ ∂μ) μ := fun u hu =>
    hQ1.bdd_mul (c := 1) hu.1.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.2 t])
  have i2 : ∀ u : ℝ → ℝ, IsStrat u → Integrable (fun t => (∫ y, ∫ z, F0 t y z ∂μ ∂μ) +
      u t * ∫ y, ∫ z, F1 t y z ∂μ ∂μ) μ := fun u hu => (int_x h0).add (i1 u hu)
  rw [← sub_nonpos, ← integral_sub (i2 s' hs') (i2 s hs)]
  refine integral_nonpos_of_ae ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht => ?_
  have := hD t ht
  simp only [Pi.zero_apply]
  linarith

end deviation

/-! ### Piecewise constant integrands -/

lemma intU (f : ℝ → ℝ) : ∫ z, f z ∂μ = ∫ z in (0 : ℝ)..1, f z := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- A function equal to a continuous one on an open interval: integrable, with the same
integral. -/
lemma int_eqOn {f g : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hg : Continuous g)
    (h : ∀ z ∈ Ioo a c, f z = g z) :
    IntervalIntegrable f volume a c ∧ ∫ z in a..c, f z = ∫ z in a..c, g z := by
  have hio : IntegrableOn f (Ioo a c) :=
    ((hg.integrableOn_Icc (a := a) (b := c)).mono_set Ioo_subset_Icc_self).congr_fun
      (fun z hz => (h z hz).symm) measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hac).2 hio, ?_⟩
  rw [intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hac,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- A function constant on an open interval. -/
lemma piece {f : ℝ → ℝ} {a c v : ℝ} (hac : a ≤ c) (h : ∀ z ∈ Ioo a c, f z = v) :
    IntervalIntegrable f volume a c ∧ ∫ z in a..c, f z = v * (c - a) := by
  obtain ⟨i, e⟩ := int_eqOn hac (continuous_const (y := v)) h
  refine ⟨i, ?_⟩
  rw [e]; simp; ring

lemma int2 {f : ℝ → ℝ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {v1 v2 : ℝ}
    (e1 : ∀ z ∈ Ioo 0 p, f z = v1) (e2 : ∀ z ∈ Ioo p 1, f z = v2) :
    ∫ z in (0 : ℝ)..1, f z = v1 * p + v2 * (1 - p) := by
  obtain ⟨i1, j1⟩ := piece h0 e1
  obtain ⟨i2, j2⟩ := piece h1 e2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, j1, j2]; ring

lemma int3 {f : ℝ → ℝ} {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) {v1 v2 v3 : ℝ}
    (e1 : ∀ z ∈ Ioo 0 p, f z = v1) (e2 : ∀ z ∈ Ioo p q, f z = v2)
    (e3 : ∀ z ∈ Ioo q 1, f z = v3) :
    ∫ z in (0 : ℝ)..1, f z = v1 * p + v2 * (q - p) + v3 * (1 - q) := by
  obtain ⟨i1, j1⟩ := piece h0 e1
  obtain ⟨i2, j2⟩ := piece hpq e2
  obtain ⟨i3, j3⟩ := piece h1 e3
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3, j1, j2, j3]; ring

lemma int4 {f : ℝ → ℝ} {p q r : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (h1 : r ≤ 1)
    {v1 v2 v3 v4 : ℝ}
    (e1 : ∀ z ∈ Ioo 0 p, f z = v1) (e2 : ∀ z ∈ Ioo p q, f z = v2)
    (e3 : ∀ z ∈ Ioo q r, f z = v3) (e4 : ∀ z ∈ Ioo r 1, f z = v4) :
    ∫ z in (0 : ℝ)..1, f z = v1 * p + v2 * (q - p) + v3 * (r - q) + v4 * (1 - r) := by
  obtain ⟨i1, j1⟩ := piece h0 e1
  obtain ⟨i2, j2⟩ := piece hpq e2
  obtain ⟨i3, j3⟩ := piece hqr e3
  obtain ⟨i4, j4⟩ := piece h1 e4
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 ((i2.trans i3).trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i2 (i3.trans i4),
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4, j1, j2, j3, j4]; ring

/-- Three pieces with continuous representatives. -/
lemma int3c {f g1 g2 g3 : ℝ → ℝ} {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1)
    (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3)
    (e1 : ∀ z ∈ Ioo 0 p, f z = g1 z) (e2 : ∀ z ∈ Ioo p q, f z = g2 z)
    (e3 : ∀ z ∈ Ioo q 1, f z = g3 z) :
    ∫ z in (0 : ℝ)..1, f z =
      (∫ z in (0 : ℝ)..p, g1 z) + (∫ z in p..q, g2 z) + ∫ z in q..1, g3 z := by
  obtain ⟨i1, j1⟩ := int_eqOn h0 c1 e1
  obtain ⟨i2, j2⟩ := int_eqOn hpq c2 e2
  obtain ⟨i3, j3⟩ := int_eqOn h1 c3 e3
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3, j1, j2, j3, add_assoc]

end KNGaps.NewmanThreeBase
