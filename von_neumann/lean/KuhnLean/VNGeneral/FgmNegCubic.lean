import KuhnLean.VNGeneral.FgmNegReply

/-!
# Theorem `thm:fgm`(a): the first player's best reply to a calling level `d`

Elementary facts on real cubic polynomials (no four distinct roots, the sum of three roots,
signs far out), and the shape of the sets `{x < d : Δ_d(x) > 0}` and `{x > d : Δ_d(x) > 0}`.
-/

namespace VNGeneral.FgmNegCubic

open MeasureTheory Set VNGeneral.FgmDefs VNGeneral.FgmNegReply

noncomputable section

/-! ### Real cubic polynomials -/

/-- The cubic polynomial `c₃ x³ + c₂ x² + c₁ x + c₀`. -/
def cub (c₃ c₂ c₁ c₀ x : ℝ) : ℝ := c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀

lemma continuous_cub (c₃ c₂ c₁ c₀ : ℝ) : Continuous (cub c₃ c₂ c₁ c₀) := by
  unfold cub; fun_prop

lemma cub_quot_two {c₃ c₂ c₁ c₀ r₁ r₂ : ℝ} (h₁ : cub c₃ c₂ c₁ c₀ r₁ = 0)
    (h₂ : cub c₃ c₂ c₁ c₀ r₂ = 0) (h₁₂ : r₁ ≠ r₂) :
    c₃ * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + c₂ * (r₁ + r₂) + c₁ = 0 := by
  have e : cub c₃ c₂ c₁ c₀ r₂ - cub c₃ c₂ c₁ c₀ r₁ =
      (r₂ - r₁) * (c₃ * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + c₂ * (r₁ + r₂) + c₁) := by
    unfold cub; ring
  rw [h₁, h₂, sub_zero] at e
  rcases mul_eq_zero.mp e.symm with h | h
  · exact absurd (sub_eq_zero.mp h) (Ne.symm h₁₂)
  · exact h

/-- Three distinct roots of a cubic add up to `-c₂/c₃`. -/
lemma cub_vieta {c₃ c₂ c₁ c₀ r₁ r₂ r₃ : ℝ} (h₁ : cub c₃ c₂ c₁ c₀ r₁ = 0)
    (h₂ : cub c₃ c₂ c₁ c₀ r₂ = 0) (h₃ : cub c₃ c₂ c₁ c₀ r₃ = 0) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃)
    (h₂₃ : r₂ ≠ r₃) : c₃ * (r₁ + r₂ + r₃) + c₂ = 0 := by
  have q₁₂ := cub_quot_two h₁ h₂ h₁₂
  have q₁₃ := cub_quot_two h₁ h₃ h₁₃
  have e : (c₃ * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + c₂ * (r₁ + r₂) + c₁) -
      (c₃ * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2) + c₂ * (r₁ + r₃) + c₁) =
      (r₂ - r₃) * (c₃ * (r₁ + r₂ + r₃) + c₂) := by ring
  rw [q₁₂, q₁₃, sub_zero] at e
  rcases mul_eq_zero.mp e.symm with h | h
  · exact absurd (sub_eq_zero.mp h) h₂₃
  · exact h

/-- A cubic with `c₃ ≠ 0` has no four distinct roots. -/
lemma cub_no_four {c₃ c₂ c₁ c₀ r₁ r₂ r₃ r₄ : ℝ} (hc : c₃ ≠ 0) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₃₄ : r₃ < r₄) (h₁ : cub c₃ c₂ c₁ c₀ r₁ = 0) (h₂ : cub c₃ c₂ c₁ c₀ r₂ = 0)
    (h₃ : cub c₃ c₂ c₁ c₀ r₃ = 0) (h₄ : cub c₃ c₂ c₁ c₀ r₄ = 0) : False := by
  have v₁ := cub_vieta h₁ h₂ h₃ h₁₂.ne (by linarith : r₁ ≠ r₃).symm.symm h₂₃.ne
  have v₂ := cub_vieta h₁ h₂ h₄ h₁₂.ne (by linarith : r₁ < r₄).ne (by linarith : r₂ < r₄).ne
  have : c₃ * (r₃ - r₄) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hc h
  · linarith

lemma cub_large {c₃ c₂ c₁ c₀ : ℝ} (hc : 0 < c₃) (B : ℝ) :
    ∃ x, B < x ∧ 0 < cub c₃ c₂ c₁ c₀ x := by
  set K := |c₂| + |c₁| + |c₀| with hK
  have hK0 : 0 ≤ K := by positivity
  have hKc : 0 ≤ K / c₃ := div_nonneg hK0 hc.le
  refine ⟨|B| + 1 + K / c₃, by linarith [le_abs_self B], ?_⟩
  set x := |B| + 1 + K / c₃ with hx
  have hx1 : 1 ≤ x := by linarith [abs_nonneg B]
  have hcx : c₃ + K ≤ c₃ * x := by
    have : c₃ * (K / c₃) = K := by field_simp
    nlinarith [abs_nonneg B]
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have e2 : -|c₂| * x ^ 2 ≤ c₂ * x ^ 2 := by nlinarith [neg_abs_le c₂, sq_nonneg x]
  have e1 : -|c₁| * x ^ 2 ≤ c₁ * x := by
    have : -|c₁| * x ≤ c₁ * x := by nlinarith [neg_abs_le c₁]
    nlinarith [abs_nonneg c₁]
  have e0 : -|c₀| * x ^ 2 ≤ c₀ := by nlinarith [neg_abs_le c₀, abs_nonneg c₀]
  have : c₃ * x ^ 3 ≥ (c₃ + K) * x ^ 2 := by
    have : c₃ * x ^ 3 = (c₃ * x) * x ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcx (sq_nonneg x)
  unfold cub
  nlinarith [sq_nonneg x]

lemma cub_small {c₃ c₂ c₁ c₀ : ℝ} (hc : 0 < c₃) (B : ℝ) :
    ∃ x, x < B ∧ cub c₃ c₂ c₁ c₀ x < 0 := by
  obtain ⟨x, hx, hpos⟩ := cub_large (c₂ := -c₂) (c₁ := c₁) (c₀ := -c₀) hc (-B)
  refine ⟨-x, by linarith, ?_⟩
  have : cub c₃ c₂ c₁ c₀ (-x) = -cub c₃ (-c₂) c₁ (-c₀) x := by unfold cub; ring
  linarith

lemma exists_root {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (huv : u ≤ v)
    (h : (f u ≤ 0 ∧ 0 ≤ f v) ∨ (0 ≤ f u ∧ f v ≤ 0)) : ∃ c ∈ Icc u v, f c = 0 := by
  rcases h with h | h
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc huv hf.continuousOn
      (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨h.1, h.2⟩)
    exact ⟨c, hc, hfc⟩
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' huv hf.continuousOn
      (show (0:ℝ) ∈ Icc (f v) (f u) from ⟨h.2, h.1⟩)
    exact ⟨c, hc, hfc⟩

/-- Shape of the positive set of a cubic with positive leading coefficient below a point `d`
at which it is negative. -/
lemma cub_pos_interval {c₃ c₂ c₁ c₀ d : ℝ} (hc : 0 < c₃) (hd : 0 < d)
    (hfd : cub c₃ c₂ c₁ c₀ d < 0) :
    ∃ a₀ a, 0 ≤ a₀ ∧ a₀ ≤ a ∧ a < d ∧ (a₀ = a → a₀ = 0) ∧
      (∀ x, 0 < x → x < d → (0 < cub c₃ c₂ c₁ c₀ x ↔ a₀ < x ∧ x < a)) ∧
      (a₀ < a → cub c₃ c₂ c₁ c₀ a = 0 ∧ (0 ≤ cub c₃ c₂ c₁ c₀ 0 → a₀ = 0) ∧
        (cub c₃ c₂ c₁ c₀ 0 < 0 → 0 < a₀ ∧ cub c₃ c₂ c₁ c₀ a₀ = 0 ∧
          ∃ r₃, d < r₃ ∧ c₃ * (a₀ + a + r₃) + c₂ = 0)) := by
  set f := cub c₃ c₂ c₁ c₀ with hf_def
  have hcont : Continuous f := continuous_cub _ _ _ _
  have hc0 : c₃ ≠ 0 := hc.ne'
  -- a root above `d`
  obtain ⟨M, hM, hfM⟩ := cub_large (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) hc d
  obtain ⟨r₃, hr₃, hfr₃⟩ := exists_root hcont hM.le (Or.inl ⟨hfd.le, hfM.le⟩)
  have hdr₃ : d < r₃ := lt_of_le_of_ne hr₃.1 (fun h => by rw [← h] at hfr₃; linarith)
  obtain ⟨m, hm, hfm⟩ := cub_small (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) hc 0
  by_cases hex : ∃ x₀, 0 < x₀ ∧ x₀ < d ∧ 0 < f x₀
  · obtain ⟨x₀, hx₀, hx₀d, hfx₀⟩ := hex
    obtain ⟨r₂, hr₂, hfr₂⟩ := exists_root hcont hx₀d.le (Or.inr ⟨hfx₀.le, hfd.le⟩)
    have hx₀r₂ : x₀ < r₂ := lt_of_le_of_ne hr₂.1 (fun h => by rw [← h] at hfr₂; linarith)
    have hr₂d : r₂ < d := lt_of_le_of_ne hr₂.2 (fun h => by rw [h] at hfr₂; linarith)
    -- the left end
    have hleft : ∃ a₀ s₀, 0 ≤ a₀ ∧ a₀ < x₀ ∧ s₀ ≤ a₀ ∧ f s₀ = 0 ∧ (0 ≤ f 0 → a₀ = 0) ∧
        (f 0 < 0 → 0 < a₀ ∧ f a₀ = 0) ∧ (∀ x, 0 < x → x ≤ a₀ → f x ≤ 0) := by
      by_cases h0 : 0 ≤ f 0
      · obtain ⟨s₀, hs₀, hfs₀⟩ := exists_root hcont hm.le (Or.inl ⟨hfm.le, h0⟩)
        exact ⟨0, s₀, le_rfl, hx₀, hs₀.2, hfs₀, fun _ => rfl, fun h => absurd h (not_lt.mpr h0),
          fun x hx hx0 => absurd hx (not_lt.mpr hx0)⟩
      · push Not at h0
        obtain ⟨r₁, hr₁, hfr₁⟩ := exists_root hcont hx₀.le (Or.inl ⟨h0.le, hfx₀.le⟩)
        have h0r₁ : 0 < r₁ := lt_of_le_of_ne hr₁.1 (fun h => by rw [← h] at hfr₁; linarith)
        have hr₁x₀ : r₁ < x₀ := lt_of_le_of_ne hr₁.2 (fun h => by rw [h] at hfr₁; linarith)
        refine ⟨r₁, r₁, h0r₁.le, hr₁x₀, le_rfl, hfr₁, fun h => absurd h (not_le.mpr h0),
          fun _ => ⟨h0r₁, hfr₁⟩, fun x hx hxr => ?_⟩
        by_contra hfx
        push Not at hfx
        have hxr' : x < r₁ := lt_of_le_of_ne hxr (fun h => by rw [h] at hfx; linarith)
        obtain ⟨u, hu, hfu⟩ := exists_root hcont hx.le (Or.inl ⟨h0.le, hfx.le⟩)
        have hux : u < x := lt_of_le_of_ne hu.2 (fun h => by rw [h] at hfu; linarith)
        exact cub_no_four hc0 (by linarith) (by linarith) (by linarith) hfu hfr₁ hfr₂ hfr₃
    obtain ⟨a₀, s₀, ha₀, ha₀x₀, hs₀, hfs₀, hz1, hz2, hle⟩ := hleft
    refine ⟨a₀, r₂, ha₀, by linarith, hr₂d, fun h => absurd h (by linarith), fun x hx hxd => ⟨fun hfx => ?_, fun hx' => ?_⟩,
      fun _ => ⟨hfr₂, hz1, fun h => ⟨(hz2 h).1, (hz2 h).2, r₃, hdr₃, ?_⟩⟩⟩
    · refine ⟨lt_of_not_ge fun h => absurd (hle x hx h) (not_le.mpr hfx), ?_⟩
      by_contra hxr
      push Not at hxr
      have hxr' : r₂ < x := lt_of_le_of_ne hxr (fun h => by rw [← h] at hfx; linarith)
      obtain ⟨w, hw, hfw⟩ := exists_root hcont hxd.le (Or.inr ⟨hfx.le, hfd.le⟩)
      have hxw : x < w := lt_of_le_of_ne hw.1 (fun h => by rw [← h] at hfw; linarith)
      have hwd : w < d := lt_of_le_of_ne hw.2 (fun h => by rw [h] at hfw; linarith)
      exact cub_no_four hc0 (by linarith) (by linarith) (by linarith) hfs₀ hfr₂ hfw hfr₃
    · by_contra hfx
      push Not at hfx
      rcases le_or_gt x x₀ with hxx₀ | hxx₀
      · obtain ⟨t, ht, hft⟩ := exists_root hcont hxx₀ (Or.inl ⟨hfx, hfx₀.le⟩)
        have htx₀ : t < x₀ := lt_of_le_of_ne ht.2 (fun h => by rw [h] at hft; linarith)
        exact cub_no_four hc0 (by linarith [ht.1, hx'.1]) (by linarith) (by linarith)
          hfs₀ hft hfr₂ hfr₃
      · obtain ⟨t, ht, hft⟩ := exists_root hcont hxx₀.le (Or.inr ⟨hfx₀.le, hfx⟩)
        have htx₀ : x₀ < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h] at hft; linarith)
        exact cub_no_four hc0 (by linarith) (by linarith [ht.2, hx'.2]) (by linarith)
          hfs₀ hft hfr₂ hfr₃
    · have h0r₂ : a₀ ≠ r₂ := by linarith
      exact cub_vieta (hz2 h).2 hfr₂ hfr₃ h0r₂ (by linarith) (by linarith)
  · push Not at hex
    refine ⟨0, 0, le_rfl, le_rfl, hd, fun _ => rfl, fun x hx hxd => ⟨fun hfx => ?_, fun h => ?_⟩,
      fun h => absurd h (lt_irrefl 0)⟩
    · exact absurd (hex x hx hxd) (not_le.mpr hfx)
    · linarith [h.1, h.2]

/-- Shape of the negative set of a cubic with positive leading coefficient on `(d,1]`, when it is
positive at `d` and negative at `1`. -/
lemma cub_neg_tail {c₃ c₂ c₁ c₀ d : ℝ} (hc : 0 < c₃) (hd : d < 1)
    (hfd : 0 < cub c₃ c₂ c₁ c₀ d) (hf1 : cub c₃ c₂ c₁ c₀ 1 < 0) :
    ∃ κ, d < κ ∧ κ < 1 ∧ cub c₃ c₂ c₁ c₀ κ = 0 ∧
      ∀ x, d < x → x ≤ 1 → (cub c₃ c₂ c₁ c₀ x < 0 ↔ κ < x) := by
  set f := cub c₃ c₂ c₁ c₀ with hf_def
  have hcont : Continuous f := continuous_cub _ _ _ _
  have hc0 : c₃ ≠ 0 := hc.ne'
  obtain ⟨κ, hκ, hfκ⟩ := exists_root hcont hd.le (Or.inr ⟨hfd.le, hf1.le⟩)
  have hdκ : d < κ := lt_of_le_of_ne hκ.1 (fun h => by rw [← h] at hfκ; linarith)
  have hκ1 : κ < 1 := lt_of_le_of_ne hκ.2 (fun h => by rw [h] at hfκ; linarith)
  obtain ⟨m, hm, hfm⟩ := cub_small (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) hc d
  obtain ⟨s, hs, hfs⟩ := exists_root hcont hm.le (Or.inl ⟨hfm.le, hfd.le⟩)
  have hsd : s < d := lt_of_le_of_ne hs.2 (fun h => by rw [h] at hfs; linarith)
  obtain ⟨M, hM, hfM⟩ := cub_large (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) hc 1
  obtain ⟨t, ht, hft⟩ := exists_root hcont hM.le (Or.inl ⟨hf1.le, hfM.le⟩)
  have h1t : 1 < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h] at hft; linarith)
  refine ⟨κ, hdκ, hκ1, hfκ, fun x hdx hx1 => ⟨fun hfx => ?_, fun hκx => ?_⟩⟩
  · by_contra hxκ
    push Not at hxκ
    have hxκ' : x < κ := lt_of_le_of_ne hxκ (fun h => by rw [h] at hfx; linarith)
    obtain ⟨u, hu, hfu⟩ := exists_root hcont hdx.le (Or.inr ⟨hfd.le, hfx.le⟩)
    have hdu : d < u := lt_of_le_of_ne hu.1 (fun h => by rw [← h] at hfu; linarith)
    exact cub_no_four hc0 (by linarith) (by linarith [hu.2]) (by linarith) hfs hfu hfκ hft
  · by_contra hfx
    push Not at hfx
    have hx1' : x < 1 := lt_of_le_of_ne hx1 (fun h => by rw [h] at hfx; linarith)
    obtain ⟨w, hw, hfw⟩ := exists_root hcont hx1'.le (Or.inr ⟨hfx, hf1.le⟩)
    have hw1 : w < 1 := lt_of_le_of_ne hw.2 (fun h => by rw [h] at hfw; linarith)
    exact cub_no_four hc0 (by linarith) (by linarith [hw.1]) (by linarith) hfs hfκ hfw hft

/-! ### The gain of a bet against calling above `d` -/

/-- `A(x) = 2(1-x)(1-θ(1-2x)x) = 2 Pr(Y>x | X=x)`. -/
def A (θ x : ℝ) : ℝ := 2 * (1 - x) * (1 - θ * (1 - 2 * x) * x)

/-- `C_d(x) = (1-d)(1-θ(1-2x)d) = Pr(Y>d | X=x)`. -/
def C (θ d x : ℝ) : ℝ := (1 - d) * (1 - θ * (1 - 2 * x) * d)

/-- `p = A - (b+2) C_d`, the gain below `d`. -/
def pfun (θ b d x : ℝ) : ℝ := A θ x - (b + 2) * C θ d x

/-- `q = b (C_d - A)`, the gain above `d`. -/
def qfun (θ b d x : ℝ) : ℝ := b * (C θ d x - A θ x)

/-- `Δ_d(x)`: what a bet with the hand `x` gains when the second player calls exactly with the
hands above `d` (the value at `x = d` is immaterial). -/
def Δd (θ b d x : ℝ) : ℝ := if x < d then pfun θ b d x else qfun θ b d x

lemma pfun_eq_cub (θ b d x : ℝ) : pfun θ b d x = cub (-4 * θ) (6 * θ)
    (-2 * (1 + θ) - (b + 2) * (1 - d) * (2 * θ * d)) (2 - (b + 2) * (1 - d) * (1 - θ * d)) x := by
  unfold pfun A C cub; ring

lemma neg_qfun_eq_cub (θ b d x : ℝ) : -qfun θ b d x = cub (-4 * b * θ) (6 * b * θ)
    (b * (-2 * (1 + θ)) - b * (1 - d) * (2 * θ * d)) (b * (2 - (1 - d) * (1 - θ * d))) x := by
  unfold qfun A C cub; ring

lemma C_self_pos {θ d : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hd0 : 0 < d) (hd1 : d < 1) :
    0 < C θ d d := by
  unfold C
  apply mul_pos (by linarith)
  have h1 : |1 - 2 * d| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |θ * (1 - 2 * d) * d| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hd0]
    have : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |θ| * |1 - 2 * d| * d ≤ 1 * |1 - 2 * d| * d := by gcongr
      _ < 1 * 1 * 1 := by
        have := abs_nonneg (1 - 2 * d)
        rw [one_mul, one_mul, one_mul]
        nlinarith
      _ = 1 := by norm_num
  linarith [le_abs_self (θ * (1 - 2 * d) * d)]

/-- The rational inputs of Theorem `thm:fgm`(a) for a level `d`: the hands below `d` with
`Δ_d > 0` are `(a₀,a)` and those above `d` are `(κ,1]`. (At the hand `0` the description is
up to one point: if `a₀ = 0` and `Δ_d(0) > 0`, the hand `0` also gains by betting.) -/
def RootSpec (θ b d a₀ a κ : ℝ) : Prop :=
  0 ≤ a₀ ∧ a₀ ≤ a ∧ a < d ∧ a₀ + a ≤ 1 ∧
  (∀ x, 0 < x → x < d → (0 < Δd θ b d x ↔ a₀ < x ∧ x < a)) ∧
  max d (1 / 2) < κ ∧ κ < 1 ∧
  (∀ x, d < x → x ≤ 1 → (0 < Δd θ b d x ↔ κ < x))

/-- **Theorem `thm:fgm`(a).** Let `-1 ≤ θ < 0`, `b > 0` and `0 < d < 1`. The hands below `d`
with `Δ_d > 0` form an interval `(a₀,a)`, `0 ≤ a₀ ≤ a < d`, `a₀ + a ≤ 1`, possibly empty; the
hands above `d` with `Δ_d > 0` form `(κ,1]` with `κ > max(d, 1/2)`. Here `a` and `a₀`
(if positive) are roots of the cubic `p = A - (b+2)C_d`, and `κ` is a root of the cubic
`q = b(C_d - A)`; if the interval is not empty, `a₀ = 0` iff `(b+2)(1-d)(1-θd) ≤ 2`. -/
theorem fgm_a {θ b d : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) (hd0 : 0 < d)
    (hd1 : d < 1) :
    ∃ a₀ a κ, RootSpec θ b d a₀ a κ ∧
      (a₀ < a → pfun θ b d a = 0 ∧ (a₀ = 0 ∨ pfun θ b d a₀ = 0)) ∧ qfun θ b d κ = 0 ∧
      (a₀ < a → (a₀ = 0 ↔ (b + 2) * (1 - d) * (1 - θ * d) ≤ 2)) := by
  have hCd := C_self_pos hθ hθ0 hd0 hd1
  -- below `d`
  have hpd : pfun θ b d d < 0 := by
    have : pfun θ b d d = -b * C θ d d := by unfold pfun A C; ring
    rw [this]; nlinarith
  rw [pfun_eq_cub] at hpd
  obtain ⟨a₀, a, ha₀, ha₀a, had, hempty, hiff, hroots⟩ :=
    cub_pos_interval (by linarith : (0:ℝ) < -4 * θ) hd0 hpd
  -- above `d`
  have hqd : 0 < -qfun θ b d d := by
    have : -qfun θ b d d = b * C θ d d := by unfold qfun A C; ring
    rw [this]; positivity
  have hq1 : -qfun θ b d 1 < 0 := by
    have : -qfun θ b d 1 = -(b * ((1 - d) * (1 + θ * d))) := by unfold qfun A C; ring
    rw [this]
    have : 0 < 1 + θ * d := by nlinarith
    have : 0 < b * ((1 - d) * (1 + θ * d)) := by
      apply mul_pos hb; apply mul_pos (by linarith) this
    linarith
  rw [neg_qfun_eq_cub] at hqd hq1
  obtain ⟨κ, hdκ, hκ1, hqκ, hκiff⟩ :=
    cub_neg_tail (by nlinarith : (0:ℝ) < -4 * b * θ) hd1 hqd hq1
  have hp0 : pfun θ b d 0 = 2 - (b + 2) * (1 - d) * (1 - θ * d) := by unfold pfun A C; ring
  refine ⟨a₀, a, κ, ⟨ha₀, ha₀a, had, ?_, ?_, ?_, hκ1, ?_⟩, ?_, ?_, ?_⟩
  · -- `a₀ + a ≤ 1`
    rcases eq_or_lt_of_le ha₀ with h | h
    · rw [← h]; linarith
    · have hlt : a₀ < a := lt_of_le_of_ne ha₀a (fun h' => by linarith [hempty h'])
      obtain ⟨_, hz1, hz2⟩ := hroots hlt
      have hf0 : cub (-4 * θ) (6 * θ) (-2 * (1 + θ) - (b + 2) * (1 - d) * (2 * θ * d))
          (2 - (b + 2) * (1 - d) * (1 - θ * d)) 0 < 0 := by
        by_contra hn; push Not at hn; linarith [hz1 hn]
      obtain ⟨_, _, r₃, hdr₃, hv⟩ := hz2 hf0
      have hs : a₀ + a + r₃ = 3 / 2 := by
        have : θ * (6 - 4 * (a₀ + a + r₃)) = 0 := by linarith [hv]
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      rcases le_or_gt d (1/2) with hd2 | hd2 <;> linarith
  · intro x hx hxd
    simp only [Δd, hxd, ↓reduceIte, pfun_eq_cub]
    exact hiff x hx hxd
  · -- `κ > max(d, 1/2)`
    refine max_lt hdκ ?_
    rcases le_or_gt (1/2) d with hd2 | hd2
    · linarith
    · by_contra hκ2
      push Not at hκ2
      have hq2 : -qfun θ b d (1/2) = b * d := by unfold qfun A C; ring
      have hlt : -qfun θ b d (1/2) < 0 := by
        rw [neg_qfun_eq_cub]
        refine (hκiff (1/2) hd2 (by norm_num)).mpr ?_
        refine lt_of_le_of_ne hκ2 (fun h => ?_)
        rw [← neg_qfun_eq_cub, h] at hqκ
        rw [hq2] at hqκ
        exact absurd hqκ (by positivity)
      rw [hq2] at hlt
      linarith [mul_pos hb hd0]
  · intro x hdx hx1
    have hnx : ¬ x < d := not_lt.mpr hdx.le
    simp only [Δd, hnx, ↓reduceIte]
    rw [← hκiff x hdx hx1, ← neg_qfun_eq_cub]
    constructor <;> intro h <;> linarith
  · intro hlt
    obtain ⟨hpa, hz1, hz2⟩ := hroots hlt
    refine ⟨by rw [pfun_eq_cub]; exact hpa, ?_⟩
    by_cases h0 : 0 ≤ cub (-4 * θ) (6 * θ) (-2 * (1 + θ) - (b + 2) * (1 - d) * (2 * θ * d))
      (2 - (b + 2) * (1 - d) * (1 - θ * d)) 0
    · exact Or.inl (hz1 h0)
    · push Not at h0
      exact Or.inr (by rw [pfun_eq_cub]; exact (hz2 h0).2.1)
  · have : -qfun θ b d κ = 0 := by rw [neg_qfun_eq_cub]; exact hqκ
    linarith
  · intro hlt
    obtain ⟨_, hz1, hz2⟩ := hroots hlt
    rw [← pfun_eq_cub, hp0] at hz1 hz2
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have := (hz2 (by linarith)).1
      linarith
    · intro h
      exact hz1 (by linarith)

/-- Against calling exactly above `d`, the gain of a bet with `x ≠ d` is `Δ_d(x)`. -/
theorem Δ_callAbove (θ b : ℝ) {d x : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) (hxd : x ≠ d) :
    Δ θ b (callAbove d) x = Δd θ b d x := by
  have hC := isStrategy_callAbove d
  have hs : ∀ t, 0 ≤ t → ∫ y in (0:ℝ)..t, callAbove d y * h θ x y = P θ x d (max d t) := by
    intro t ht
    rw [← integral_ind_Ioi θ x hd0 ht]
    congr 1; funext y
    unfold callAbove h
    simp only [mem_Ioi]
    split_ifs <;> ring
  have hii := intervalIntegrable_strat_h_y θ x hC
  have hh : ∀ u v, ∫ y in u..v, h θ x y = P θ x u v := fun u v => integral_h_y θ x u v
  have e : ∫ y in x..1, (2 - (b + 2) * callAbove d y) * h θ x y =
      2 * P θ x x 1 - (b + 2) * (P θ x d (max d 1) - P θ x d (max d x)) := by
    have : (fun y => (2 - (b + 2) * callAbove d y) * h θ x y) =
        fun y => 2 * h θ x y - (b + 2) * (callAbove d y * h θ x y) := by funext y; ring
    rw [this, intervalIntegral.integral_sub
      ((by unfold h; fun_prop : Continuous fun y => h θ x y).intervalIntegrable _ _ |>.const_mul 2)
      ((hii x 1).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hh,
      ← intervalIntegral.integral_interval_sub_left (hii 0 1) (hii 0 x), hs 1 zero_le_one,
      hs x hx.1]
  rw [Δ_eq θ b hC hx, e, hs x hx.1]
  rcases lt_or_gt_of_ne hxd with hlt | hgt
  · rw [max_eq_left hlt.le, max_eq_right hd1]
    simp only [Δd, hlt, ↓reduceIte, pfun, A, C, P, g]
    ring
  · have hnx : ¬ x < d := not_lt.mpr hgt.le
    simp only [Δd, hnx, ↓reduceIte, qfun, A, C, P, g]
    rw [max_eq_right hgt.le, max_eq_right hd1]
    ring

end

end VNGeneral.FgmNegCubic
