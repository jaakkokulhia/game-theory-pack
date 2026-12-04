import KuhnLean.VNGeneral.FgmPos

/-!
# Theorem `thm:fgmpos`(a) without the Poincaré–Miranda theorem

For `0 < θ ≤ 1` and `b > 0` the system `(eq:pos)` has exactly one solution with
`0 < m₁ < 1/2 < m₂ < 1`.  Route: for each `m₂ ∈ [1/2, 1]` the function `m₁ ↦ E₁(m₁, m₂)` is
strictly increasing on `[0, 1/2]` (its derivative is positive), nonpositive at `0` and positive
at `1/2`, so it has exactly one root `r(m₂)`; the root depends continuously on `m₂`; and
`m₂ ↦ E₂(r(m₂), m₂)` is positive at `1/2` and negative at `1`, so it has a zero by the
intermediate value theorem.  Uniqueness is `FgmPos.eqPos_unique`.
-/

namespace VNGeneral.FgmPosExist

open Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmPosBasic VNGeneral.FgmPosFlat
  VNGeneral.FgmPosEq VNGeneral.FgmPos

noncomputable section

/-- The algebraic core of the monotonicity: with `x = (b+2)/R₁`, `y = b/R₂`, `D = x + y`,
`S = x s + y s₂`, `N = (b+2) g₁ + b g₂`, `xp = 2θ(b+2)s/R₁³ ≥ 0`, the derivative of `E₁` in `m₁`
is `2(b+1)(θ Q / D² + (b+2))` with `Q` as below, and `θ Q + (b+2) D² > 0`. -/
lemma key_pos {θ b s s2 x y xp N g2 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs20 : -1 ≤ s2) (hs21 : s2 ≤ 0) (hx : 0 < x) (hy : 0 < y)
    (hxp : 0 ≤ xp) (hg20 : 0 ≤ g2) (hg21 : g2 ≤ 1 / 4)
    (hN : N = (b + 2) * ((1 - s ^ 2) / 4) + b * g2) :
    0 < θ * ((b + 2) * s * (x * s + y * s2) * (x + y) +
      N * (xp * (s * (x + y) - (x * s + y * s2)) - 2 * x * (x + y))) + (b + 2) * (x + y) ^ 2 := by
  set D := x + y with hD
  set S := x * s + y * s2 with hS
  have hDp : 0 < D := by positivity
  have hN0 : 0 ≤ N := by
    have : 0 ≤ 1 - s ^ 2 := by nlinarith
    rw [hN]; positivity
  have hsD : s * D - S = y * (s - s2) := by rw [hD, hS]; ring
  have t1 : 0 ≤ N * (xp * (s * D - S)) := by rw [hsD]; exact mul_nonneg hN0 (mul_nonneg hxp
    (mul_nonneg hy.le (by linarith)))
  set Q := (b + 2) * s * S * D + N * (xp * (s * D - S) - 2 * x * D) with hQ
  set Q0 := (b + 2) * s * S * D - 2 * N * x * D with hQ0
  have hQQ0 : Q0 ≤ Q := by rw [hQ, hQ0]; nlinarith
  have hSlow : s * (x * s - y) ≤ s * S := by
    apply mul_le_mul_of_nonneg_left _ hs0; rw [hS]; nlinarith
  have hNx : 2 * N * x ≤ x * ((b + 2) * (1 - s ^ 2) / 2 + b / 2) := by
    rw [hN]
    have : 2 * (b * g2) * x ≤ 2 * (b * (1 / 4)) * x :=
      mul_le_mul_of_nonneg_right (by nlinarith) hx.le
    nlinarith
  have hin : 0 < (b + 2) * s * S - 2 * N * x + (b + 2) * D := by
    have e : 0 < 3 / 2 * (b + 2) * x * s ^ 2 + x + (b + 2) * y * (1 - s) := by
      have : 0 ≤ (b + 2) * y * (1 - s) := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ 3 / 2 * (b + 2) * x * s ^ 2 := by positivity
      linarith
    have h2 : (b + 2) * (s * (x * s - y)) ≤ (b + 2) * (s * S) :=
      mul_le_mul_of_nonneg_left hSlow (by linarith)
    rw [hD]; nlinarith
  have hQ0D : 0 < Q0 + (b + 2) * D ^ 2 := by
    have : Q0 + (b + 2) * D ^ 2 = D * ((b + 2) * s * S - 2 * N * x + (b + 2) * D) := by
      rw [hQ0]; ring
    rw [this]; exact mul_pos hDp hin
  show 0 < θ * Q + (b + 2) * D ^ 2
  rcases le_or_gt 0 Q with hq | hq
  · have : 0 < (b + 2) * D ^ 2 := by positivity
    nlinarith
  · have : Q ≤ θ * Q := by nlinarith
    linarith

/-- The derivative of `m₁ ↦ E₁(m₁, m₂)`. -/
lemma hasDerivAt_E1 {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) (m2 a : ℝ) :
    HasDerivAt (fun a => E1 θ b a m2)
      (2 * (b + 1) * (θ * ((b + 2) * (1 - 2 * a) *
        ((b + 2) / R θ a * (1 - 2 * a) + b / R θ m2 * (1 - 2 * m2)) *
          ((b + 2) / R θ a + b / R θ m2) +
        ((b + 2) * g a + b * g m2) *
          (2 * θ * (b + 2) * (1 - 2 * a) / R θ a ^ 3 *
            ((1 - 2 * a) * ((b + 2) / R θ a + b / R θ m2) -
              ((b + 2) / R θ a * (1 - 2 * a) + b / R θ m2 * (1 - 2 * m2))) -
          2 * ((b + 2) / R θ a) * ((b + 2) / R θ a + b / R θ m2))) /
        ((b + 2) / R θ a + b / R θ m2) ^ 2 + (b + 2))) a := by
  have r0 := R_pos hθ a; have r2 := R_pos hθ m2
  have hR := hasDerivAt_R hθ a
  have hlin : HasDerivAt (fun a : ℝ => 1 - 2 * a) (-2) a := by
    simpa using ((hasDerivAt_id a).const_mul 2).const_sub 1
  have hx := (hasDerivAt_const a (b + 2)).div hR r0.ne'
  have hD := hx.add_const (b / R θ m2)
  have hg : HasDerivAt (fun a : ℝ => g a) (1 - 2 * a) a := by
    unfold g
    have := (hasDerivAt_id' a).mul ((hasDerivAt_id' a).const_sub 1)
    convert this using 1; ring
  have hN := ((hg.const_mul (b + 2)).add_const (b * g m2)).const_mul (2 * θ * (b + 1))
  have hDne : (b + 2) / R θ a + b / R θ m2 ≠ 0 := by positivity
  have hlam := hN.div hD hDne
  have hS := ((hlin.const_mul (b + 2)).div hR r0.ne').add_const (b * (1 - 2 * m2) / R θ m2)
  have hL : HasDerivAt (fun a : ℝ => 2 * (b + 1) * (b * (1 - m2) - (b + 2) * a))
      (2 * (b + 1) * (-(b + 2))) a := by
    have := ((hasDerivAt_id a).const_mul (b + 2)).const_sub (b * (1 - m2)) |>.const_mul (2 * (b + 1))
    simpa using this
  have hE := (hlam.mul hS).sub hL
  unfold E1 lam
  convert hE using 1
  simp only [Pi.div_apply]
  field_simp
  ring

variable {θ b : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b)
include hθ hθ1 hb

/-- For `m₂ ∈ [1/2, 1]` the derivative of `m₁ ↦ E₁(m₁, m₂)` is positive on `[0, 1/2]`. -/
lemma deriv_E1_pos {m2 a : ℝ} (h2 : m2 ∈ Icc (1/2:ℝ) 1) (ha : a ∈ Icc (0:ℝ) (1/2)) :
    0 < deriv (fun a => E1 θ b a m2) a := by
  rw [(hasDerivAt_E1 hθ.le hb m2 a).deriv]
  have r0 := R_pos hθ.le a; have r2 := R_pos hθ.le m2
  have hk := key_pos (s := 1 - 2 * a) (s2 := 1 - 2 * m2) (x := (b + 2) / R θ a)
    (y := b / R θ m2) (xp := 2 * θ * (b + 2) * (1 - 2 * a) / R θ a ^ 3)
    (N := (b + 2) * g a + b * g m2) (g2 := g m2) hθ hθ1 hb (by linarith [ha.2])
    (by linarith [ha.1]) (by linarith [h2.2]) (by linarith [h2.1]) (by positivity)
    (by positivity) (by have : 0 ≤ 1 - 2 * a := by linarith [ha.2]
                        positivity)
    (by unfold g; nlinarith [h2.1, h2.2]) (by unfold g; nlinarith [sq_nonneg (m2 - 1/2)])
    (by unfold g; ring)
  have hD : 0 < (b + 2) / R θ a + b / R θ m2 := by positivity
  set D := (b + 2) / R θ a + b / R θ m2
  set Q := (b + 2) * (1 - 2 * a) * ((b + 2) / R θ a * (1 - 2 * a) + b / R θ m2 * (1 - 2 * m2)) * D +
    ((b + 2) * g a + b * g m2) *
      (2 * θ * (b + 2) * (1 - 2 * a) / R θ a ^ 3 *
        ((1 - 2 * a) * D - ((b + 2) / R θ a * (1 - 2 * a) + b / R θ m2 * (1 - 2 * m2))) -
        2 * ((b + 2) / R θ a) * D)
  have e : θ * Q / D ^ 2 + (b + 2) = (θ * Q + (b + 2) * D ^ 2) / D ^ 2 := by
    field_simp
  rw [e]
  exact mul_pos (by positivity) (div_pos hk (by positivity))

/-- For `m₂ ∈ [1/2, 1]`, `m₁ ↦ E₁(m₁, m₂)` is strictly increasing on `[0, 1/2]`. -/
lemma E1_strictMonoOn {m2 : ℝ} (h2 : m2 ∈ Icc (1/2:ℝ) 1) :
    StrictMonoOn (fun a => E1 θ b a m2) (Icc (0:ℝ) (1/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun a ha => ?_
  · exact (continuous_iff_continuousAt.2 fun a =>
      (hasDerivAt_E1 hθ.le hb m2 a).continuousAt).continuousOn
  · rw [interior_Icc] at ha
    exact deriv_E1_pos hθ hθ1 hb h2 (Ioo_subset_Icc_self ha)

/-- **Theorem `thm:fgmpos`(a), existence, unconditional**: `(eq:pos)` has a solution with
`0 < m₁ < 1/2 < m₂ < 1`. -/
theorem eqPos_exists : ∃ p : ℝ × ℝ, Hyp θ b p.1 p.2 ∧ EqPos θ b p.1 p.2 := by
  obtain ⟨cE1, cE2⟩ := cont_E hθ.le hb
  have cE1' : ∀ m1, Continuous fun m2 => E1 θ b m1 m2 := fun m1 =>
    cE1.comp (f := fun m2 : ℝ => ((m1, m2) : ℝ × ℝ)) (by fun_prop)
  -- the root `r(m₂)` of `E₁(·, m₂)`
  have hex : ∀ m2 ∈ Icc (1/2:ℝ) 1, ∃ a ∈ Icc (0:ℝ) (1/2), E1 θ b a m2 = 0 := by
    intro m2 h2
    have hc : ContinuousOn (fun a => E1 θ b a m2) (Icc (0:ℝ) (1/2)) :=
      (cE1.comp (f := fun a : ℝ => ((a, m2) : ℝ × ℝ)) (by fun_prop)).continuousOn
    exact intermediate_value_Icc (by norm_num) hc
      ⟨(E1_side0 hθ hθ1 hb h2).1, (E1_side1 hθ hθ1 hb h2).le⟩
  choose! r hr using hex
  have r_lt : ∀ m2 ∈ Icc (1/2:ℝ) 1, r m2 < 1/2 := fun m2 h2 => by
    rcases (hr m2 h2).1.2.lt_or_eq with h | h
    · exact h
    · have := E1_side1 hθ hθ1 hb h2; rw [← h, (hr m2 h2).2] at this; exact absurd this (lt_irrefl 0)
  -- the root is a continuous function of `m₂`
  have rcont : ContinuousOn r (Icc (1/2:ℝ) 1) := by
    intro c hc
    have hmono := E1_strictMonoOn hθ hθ1 hb hc
    refine tendsto_order.2 ⟨fun p hp => ?_, fun q hq => ?_⟩
    · rcases lt_or_ge p 0 with hp0 | hp0
      · exact eventually_nhdsWithin_of_forall fun m2 h2 => hp0.trans_le (hr m2 h2).1.1
      have hpI : p ∈ Icc (0:ℝ) (1/2) := ⟨hp0, hp.le.trans (hr c hc).1.2⟩
      have hneg : E1 θ b p c < 0 := by
        have := hmono hpI (hr c hc).1 hp; simp only at this; rw [(hr c hc).2] at this; exact this
      have hev : ∀ᶠ m2 in 𝓝[Icc (1/2:ℝ) 1] c, E1 θ b p m2 < 0 :=
        nhdsWithin_le_nhds (((cE1' p).tendsto c).eventually (gt_mem_nhds hneg))
      filter_upwards [hev, self_mem_nhdsWithin] with m2 h1 h2
      have hm := E1_strictMonoOn hθ hθ1 hb h2
      by_contra hle; rw [not_lt] at hle
      have := hm.monotoneOn (hr m2 h2).1 hpI hle
      rw [(hr m2 h2).2] at this; linarith
    · rcases lt_or_ge (1/2 : ℝ) q with hq1 | hq1
      · exact eventually_nhdsWithin_of_forall fun m2 h2 => (hr m2 h2).1.2.trans_lt hq1
      have hqI : q ∈ Icc (0:ℝ) (1/2) := ⟨(hr c hc).1.1.trans hq.le, hq1⟩
      have hpos : 0 < E1 θ b q c := by
        have := hmono (hr c hc).1 hqI hq; simp only at this; rw [(hr c hc).2] at this; exact this
      have hev : ∀ᶠ m2 in 𝓝[Icc (1/2:ℝ) 1] c, 0 < E1 θ b q m2 :=
        nhdsWithin_le_nhds (((cE1' q).tendsto c).eventually (lt_mem_nhds hpos))
      filter_upwards [hev, self_mem_nhdsWithin] with m2 h1 h2
      have hm := E1_strictMonoOn hθ hθ1 hb h2
      by_contra hle; rw [not_lt] at hle
      have := hm.monotoneOn hqI (hr m2 h2).1 hle
      rw [(hr m2 h2).2] at this; linarith
  -- `E₂` along the curve changes sign
  have hφ : ContinuousOn (fun m2 => E2 θ b (r m2) m2) (Icc (1/2:ℝ) 1) :=
    cE2.comp_continuousOn (f := fun m2 : ℝ => ((r m2, m2) : ℝ × ℝ)) (rcont.prodMk continuousOn_id)
  have h12 : (1/2 : ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num) hφ
    ⟨(E2_side1 hθ hθ1 hb (hr 1 h1).1).le, (E2_side0 hθ hθ1 hb (hr (1/2) h12).1).le⟩
  simp only at hc0
  obtain ⟨⟨a0, a1⟩, hE1⟩ := hr c hc
  have q2 : c ≠ 1/2 := fun h => by
    have := E2_side0 hθ hθ1 hb (m1 := r c) ⟨a0, a1⟩; rw [← h] at this; linarith
  have q3 : c ≠ 1 := fun h => by
    have := E2_side1 hθ hθ1 hb (m1 := r c) ⟨a0, a1⟩; rw [← h] at this; linarith
  have q0 : r c ≠ 0 := fun h => by
    have h1' := hE1; rw [h] at h1'
    exact q3 ((E1_side0 hθ hθ1 hb hc).2 h1')
  exact ⟨(r c, c), ⟨hθ, hθ1, hb, lt_of_le_of_ne a0 (Ne.symm q0), r_lt c hc,
    lt_of_le_of_ne hc.1 (Ne.symm q2), lt_of_le_of_ne hc.2 q3⟩, hE1, hc0⟩

/-- **Theorem `thm:fgmpos`(a)**, without the Poincaré–Miranda hypothesis: for `0 < θ ≤ 1` and
`b > 0`, `(eq:pos)` has exactly one solution with `0 < m₁ < 1/2 < m₂ < 1`. -/
theorem thm_fgmpos_a_uncond : ∃! p : ℝ × ℝ, Hyp θ b p.1 p.2 ∧ EqPos θ b p.1 p.2 := by
  obtain ⟨p, H, He⟩ := eqPos_exists hθ hθ1 hb
  refine ⟨p, ⟨H, He⟩, fun p' ⟨H', He'⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := eqPos_unique H' He' H He
  exact Prod.ext e1 e2

end

end VNGeneral.FgmPosExist
