import KuhnLean.VNGeneral.BetsPit

/-!
# Theorem `thm:bets` (b) for identically distributed hands

If `F = G` and `G` has no atoms, then `S = s(X)` is uniform on `[0, 1]`, `W₀ = 0`,
`Ũ(λ) = 1 - λ + (1 + K) λ²/4` on `[0, 2]`, the minimiser is `λ* = 2/(1 + K)` and
`W₀ + Ũ(λ*) = K/(1 + K)`.
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon VNGeneral.Bets VNGeneral.BetsB VNGeneral.BetsPit

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.BetsBEqual

variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] {k : ℕ} {b : ℕ → ℝ}

lemma Ksum_pos (hb : IsBets k b) (hk : 1 ≤ k) : 0 < Ksum k b := by
  unfold Ksum
  refine Finset.sum_pos' (fun i hi => ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩, ?_⟩
  · have hi' := Finset.mem_Icc.1 hi
    have h1 := hb.le_of_le (show i - 1 ≤ i by omega) hi'.2
    have h2 := hb.nonneg (show i - 1 ≤ k by omega)
    positivity
  · have h1 := hb.pos le_rfl hk
    rw [show 1 - 1 = 0 by rfl, hb.1]
    positivity

/-- `Pr(X = Y) = 0` when `F = G` has no atoms. -/
lemma ties_self : (G.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  rw [Measure.prod_apply hD]
  have : ∀ x : ℝ, G (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp only [mem_preimage, mem_setOf_eq, mem_singleton_iff]; exact eq_comm
    rw [e]; exact measure_singleton x
  simp [this]

lemma measurableSet_lt' : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
  measurableSet_lt measurable_fst measurable_snd

lemma measurableSet_gt' : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
  measurableSet_lt measurable_snd measurable_fst

lemma prod_gt_eq_lt : (G.prod G).real {p : ℝ × ℝ | p.2 < p.1} =
    (G.prod G).real {p : ℝ × ℝ | p.1 < p.2} := by
  unfold Measure.real
  congr 1
  conv_lhs => rw [← Measure.prod_swap (μ := G) (ν := G)]
  rw [Measure.map_apply measurable_swap measurableSet_gt']
  rfl

lemma prod_lt_half : (G.prod G).real {p : ℝ × ℝ | p.1 < p.2} = 1 / 2 := by
  have hu : {p : ℝ × ℝ | p.1 < p.2} ∪ {p : ℝ × ℝ | p.2 < p.1} ∪ {p : ℝ × ℝ | p.1 = p.2} = univ := by
    ext p; simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have h := congrArg (G.prod G).real hu
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  rw [probReal_univ, measureReal_union _ hD,
    measureReal_union _ measurableSet_gt', prod_gt_eq_lt] at h
  · have : (G.prod G).real {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      simp [Measure.real, ties_self]
    linarith
  · rw [Set.disjoint_iff]; rintro p ⟨h1, h2⟩
    simp only [mem_setOf_eq] at h1 h2; linarith
  · rw [Set.disjoint_iff]; rintro p ⟨h1, h2⟩
    simp only [mem_union, mem_setOf_eq] at h1 h2
    rcases h1 with h1 | h1 <;> linarith

/-- `E s(X) = 1/2` when `F = G`. -/
lemma integral_sG : ∫ x, sG G x ∂G = 1 / 2 := by
  have hD := measurableSet_lt'
  have hi : Integrable ({p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ)) (G.prod G) :=
    (integrable_const (1 : ℝ)).indicator hD
  have h := integral_prod _ hi
  rw [integral_indicator_one hD, prod_lt_half] at h
  rw [h]
  congr 1; funext x
  have e : (fun y => {p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
      (Ioi x).indicator (1 : ℝ → ℝ) := by
    funext y; simp [indicator, mem_Ioi]
  rw [e, integral_indicator_one measurableSet_Ioi]; rfl

/-- `W₀ = 0` when `F = G`. -/
lemma W0_self : W0 G G = 0 := by
  have hD := measurableSet_lt'
  have hD' := measurableSet_gt'
  have e : (fun p : ℝ × ℝ => sgn (p.1 - p.2)) = fun p =>
      {p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ) p -
        {p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ) p := by
    funext p
    unfold sgn
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [indicator, h, not_lt.2 h.le, sub_neg.2 h, not_lt.2 (sub_nonpos.2 h.le)]
    · simp [indicator, h]
    · simp [indicator, h, not_lt.2 h.le, sub_pos.2 h]
  unfold W0
  have i1 : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ)) (G.prod G) :=
    (integrable_const (1 : ℝ)).indicator hD'
  have i2 : Integrable ({p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ)) (G.prod G) :=
    (integrable_const (1 : ℝ)).indicator hD
  rw [e, integral_sub i1 i2, integral_indicator_one hD',
    integral_indicator_one hD, prod_gt_eq_lt, sub_self]

/-- The second sum of `Ũ'`: `∑ (b_i/(b_i+2)) Pr(v_{i+1} < S < v_i) = λK/2` for `0 ≤ λ ≤ b_1+2`. -/
lemma sum_part (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) (b 1 + 2)) :
    ∑ i ∈ Finset.Icc 1 k, b i / (b i + 2) * PS G G (Ioo (vv k b lam (i + 1)) (vv k b lam i)) =
      lam * Ksum k b / 2 := by
  have hb1 := hb.nonneg hk
  have hv1 : vv k b lam 1 ≤ 1 := by
    have e : vv k b lam 1 = lam / (b 1 + 2) * (1 / 2) := by
      unfold vv; rw [show 1 - 1 = 0 by rfl, cc_zero hb, cc_of_le hk]; ring
    rw [e]
    have : lam / (b 1 + 2) ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam.2
    have : 0 ≤ lam / (b 1 + 2) := div_nonneg hlam.1 (by linarith)
    nlinarith
  have hterm : ∀ i ∈ Finset.Icc 1 k, b i / (b i + 2) *
      PS G G (Ioo (vv k b lam (i + 1)) (vv k b lam i)) =
      lam * (b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1))) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    unfold PS
    rw [real_Ioo (vv_nonneg hb hlam.1 _) (vv_anti hb hlam.1 (Nat.le_succ i))
      (le_trans (vv_anti hb hlam.1 hi'.1) hv1), div_eq_mul_cc hi'.2]
    unfold vv
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sums_one hb]
  ring

/-- `Ũ'(λ) = -1 + (1 + K)λ/2` on `[0, 2]` when `F = G`. -/
lemma Dfun_self (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 2) :
    Dfun G G k b lam = -1 + (1 + Ksum k b) * lam / 2 := by
  have hb1 := hb.nonneg hk
  unfold Dfun
  rw [sum_part hb hk ⟨hlam.1, by linarith [hlam.2]⟩]
  unfold PS
  rw [real_Ioi ⟨by linarith [hlam.1], by linarith [hlam.2]⟩]
  ring

lemma hfun_zero {s : ℝ} (hs : 0 ≤ s) (hb : IsBets k b) : hfun k b 0 s = 2 * s := by
  unfold hfun
  refine bestOf_eq_of (by rw [sub_zero, max_eq_right (by linarith)]) (fun i hi => ?_)
    (Or.inl (by rw [sub_zero, max_eq_right (by linarith)]))
  have := hb.nonneg (Finset.mem_Icc.1 hi).2
  rw [zero_div, zero_sub]
  nlinarith

lemma Ut_zero (hb : IsBets k b) : Ut G G k b 0 = 1 := by
  unfold Ut
  rw [Uint_eq_hfun]
  have : (fun x => hfun k b 0 (sG G x)) = fun x => 2 * sG G x := by
    funext x; exact hfun_zero (sG_nonneg x) hb
  rw [this, integral_const_mul, integral_sG]
  norm_num

/-- `Ũ(λ) = 1 - λ + (1 + K)λ²/4` on `[0, 2]` when `F = G`. -/
theorem Ut_self (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 2) :
    Ut G G k b lam = 1 - lam + (1 + Ksum k b) * lam ^ 2 / 4 := by
  set f : ℝ → ℝ := fun l => Ut G G k b l - (1 - l + (1 + Ksum k b) * l ^ 2 / 4) with hf
  have hcont : ContinuousOn f (Icc 0 2) :=
    ((continuous_Ut hb).sub (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 2, HasDerivWithinAt f 0 (Ici x) x := by
    intro x hx
    have h1 := hasDerivAt_Ut (F := G) (G := G) atomless hb hk hx.1
    rw [Dfun_self hb hk ⟨hx.1, hx.2.le⟩] at h1
    have h2 := ((hasDerivAt_id x).const_sub 1).add
      (((hasDerivAt_pow 2 x).const_mul (1 + Ksum k b)).div_const 4)
    have h3 := (h1.sub h2).congr_deriv (show -1 + (1 + Ksum k b) * x / 2 -
      (-1 + (1 + Ksum k b) * ((2 : ℕ) * x ^ (2 - 1)) / 4) = 0 by push_cast; ring)
    exact h3.hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero hcont hderiv lam hlam
  simp only [hf, Ut_zero hb] at h
  linarith

/-- **Theorem `thm:bets` (b), `F = G`.**  If both hands have the distribution `G` without atoms,
then every minimiser of `Ũ` on `[0, b_1 + 2]` is `λ* = 2/(1 + K)`, and `W₀ + Ũ(λ*) = K/(1 + K)`;
also the hypotheses of part (b) hold (`Pr(X = Y) = 0`, `S` has no atoms). -/
theorem thm_bets_b_equal (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut G G k b) (Icc 0 (b 1 + 2)) lamStar) :
    (G.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧ (∀ t, G (sG G ⁻¹' {t}) = 0) ∧
    W0 G G = 0 ∧ lamStar = 2 / (1 + Ksum k b) ∧
    W0 G G + Ut G G k b lamStar = Ksum k b / (1 + Ksum k b) := by
  have hK := Ksum_pos hb hk
  obtain ⟨hpos, hroot⟩ := minimiser_root ties_self atomless hb hk hls hmin
  rw [sum_part hb hk hls] at hroot
  have hle : lamStar ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : PS G G (Ioi (lamStar / 2)) = 0 := by
      unfold PS
      have : sG G ⁻¹' Ioi (lamStar / 2) = ∅ := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        have := sG_le_one (G := G) x; linarith
      rw [this]; simp
    rw [this] at hroot
    have : 0 < lamStar * Ksum k b / 2 := by positivity
    linarith
  rw [PS, real_Ioi ⟨by linarith, by linarith⟩] at hroot
  have hl : lamStar = 2 / (1 + Ksum k b) := by
    field_simp; linarith
  refine ⟨ties_self, atomless, W0_self, hl, ?_⟩
  rw [W0_self, Ut_self hb hk ⟨hls.1, hle⟩, hl]
  field_simp
  ring

end VNGeneral.BetsBEqual
