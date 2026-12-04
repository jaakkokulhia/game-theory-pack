import KuhnLean.VNGeneral.Laws

/-!
# Generalised von Neumann poker: Theorem `thm:laws`

Independent hands with arbitrary distributions `F`, `G` on `ℝ`, bet `b > 0`.  The value is
`V = W₀ + min_{[0,1]} U`, certified by explicit optimal strategies of both players.
-/

open MeasureTheory Set Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.LawsThm

open VNGeneral.Laws

/-! ### One-variable calculus -/

lemma nonneg_of_isMinOn_right {f : ℝ → ℝ} {C d : ℝ} (hmin : IsMinOn f (Icc 0 1) C)
    (hC : C ∈ Icc (0 : ℝ) 1) (hC1 : C < 1) (hd : HasDerivWithinAt f d (Ici C) C) : 0 ≤ d := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hC1] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmin ⟨by linarith [hC.1, ht.1], ht.2.le⟩)) (by linarith [ht.1])

lemma nonpos_of_isMinOn_left {f : ℝ → ℝ} {C d : ℝ} (hmin : IsMinOn f (Icc 0 1) C)
    (hC : C ∈ Icc (0 : ℝ) 1) (hC0 : 0 < C) (hd : HasDerivWithinAt f d (Iic C) C) : d ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsLT hC0] with t ht
  rw [slope_def_field]
  have h1 : f C ≤ f t := hmin ⟨ht.1.le, by linarith [hC.2, ht.2]⟩
  have h2 : t - C < 0 := by linarith [ht.2]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) h2.le

lemma le_of_convex_right {f : ℝ → ℝ} {C d : ℝ} (hf : ConvexOn ℝ univ f)
    (hd : HasDerivWithinAt f d (Ici C) C) (hd0 : 0 ≤ d) {t : ℝ} (ht : C ≤ t) : f C ≤ f t := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  have h : d ≤ (f t - f C) / (t - C) := by
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu
    rw [slope_def_field]
    exact hf.secant_mono (mem_univ _) (mem_univ _) (mem_univ _) hu.1.ne' ht.ne' hu.2.le
  have h2 : 0 ≤ (f t - f C) / (t - C) := hd0.trans h
  have h3 : 0 < t - C := by linarith
  have := (div_nonneg_iff.1 h2)
  rcases this with ⟨h4, _⟩ | ⟨_, h5⟩
  · linarith
  · linarith

lemma le_of_convex_left {f : ℝ → ℝ} {C d : ℝ} (hf : ConvexOn ℝ univ f)
    (hd : HasDerivWithinAt f d (Iic C) C) (hd0 : d ≤ 0) {t : ℝ} (ht : t ≤ C) : f C ≤ f t := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hd
  have h : (f t - f C) / (t - C) ≤ d := by
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    rw [slope_def_field]
    exact hf.secant_mono (mem_univ _) (mem_univ _) (mem_univ _) ht.ne hu.2.ne hu.1.le
  have h2 : (f t - f C) / (t - C) ≤ 0 := h.trans hd0
  have h3 : t - C < 0 := by linarith
  by_contra hcon; push_neg at hcon
  have : 0 < (f t - f C) / (t - C) := div_pos_of_neg_of_neg (by linarith) h3
  linarith

/-! ### The positive part and the one-sided derivatives of `U` -/

lemma max_mul_nonneg_left {d l : ℝ} (hd : 0 ≤ d) : max (d * l) 0 = d * max l 0 := by
  rcases le_or_gt l 0 with hl | hl
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd hl), max_eq_right hl, mul_zero]
  · rw [max_eq_left (mul_nonneg hd hl.le), max_eq_left hl.le]

lemma max_mul_nonpos_left {d l : ℝ} (hd : d ≤ 0) : max (d * l) 0 = d * min l 0 := by
  rcases le_or_gt l 0 with hl | hl
  · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hd hl), min_eq_left hl]
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hd hl.le), min_eq_right hl.le, mul_zero]

lemma pos_part_eventually_right {f : ℝ → ℝ} {C l K : ℝ} (hK : 0 < K) (hl : |l| ≤ K)
    (h : ∀ᶠ t in 𝓝[>] C, f t = f C + (t - C) * l) :
    ∀ᶠ t in 𝓝[>] C, max (f t) 0 = max (f C) 0 +
      (t - C) * (if 0 < f C then l else if f C = 0 then max l 0 else 0) := by
  have hl1 := le_abs_self l
  have hl2 := neg_abs_le l
  rcases lt_trichotomy (f C) 0 with hneg | hzero | hpos
  · have hδ : C < C + (-f C) / K := by have : 0 < (-f C) / K := div_pos (by linarith) hK
                                       linarith
    filter_upwards [h, Ioo_mem_nhdsGT hδ] with t ht hI
    have h1 : 0 < t - C := by linarith [hI.1]
    have h2 : (t - C) * K < -f C := by
      have := hI.2; rw [← lt_div_iff₀ hK]; linarith
    have h3 : (t - C) * l ≤ (t - C) * K := mul_le_mul_of_nonneg_left (hl1.trans hl) h1.le
    rw [ht, if_neg (by linarith), if_neg hneg.ne, max_eq_right (by linarith),
      max_eq_right hneg.le]; ring
  · filter_upwards [h, self_mem_nhdsWithin] with t ht hI
    have h1 : 0 ≤ t - C := by linarith [show C < t from hI]
    rw [ht, hzero, if_neg (lt_irrefl 0), if_pos rfl, zero_add, max_self, zero_add,
      max_mul_nonneg_left h1]
  · have hδ : C < C + f C / K := by have : 0 < f C / K := div_pos hpos hK
                                    linarith
    filter_upwards [h, Ioo_mem_nhdsGT hδ] with t ht hI
    have h1 : 0 < t - C := by linarith [hI.1]
    have h2 : (t - C) * K < f C := by
      have := hI.2; rw [← lt_div_iff₀ hK]; linarith
    have h3 : -((t - C) * K) ≤ (t - C) * l := by
      have := mul_le_mul_of_nonneg_left (show -K ≤ l by linarith) h1.le; linarith
    rw [ht, if_pos hpos, max_eq_left (by linarith), max_eq_left hpos.le]

lemma pos_part_eventually_left {f : ℝ → ℝ} {C l K : ℝ} (hK : 0 < K) (hl : |l| ≤ K)
    (h : ∀ᶠ t in 𝓝[<] C, f t = f C + (t - C) * l) :
    ∀ᶠ t in 𝓝[<] C, max (f t) 0 = max (f C) 0 +
      (t - C) * (if 0 < f C then l else if f C = 0 then min l 0 else 0) := by
  have hl1 := le_abs_self l
  have hl2 := neg_abs_le l
  rcases lt_trichotomy (f C) 0 with hneg | hzero | hpos
  · have hδ : C - (-f C) / K < C := by have : 0 < (-f C) / K := div_pos (by linarith) hK
                                       linarith
    filter_upwards [h, Ioo_mem_nhdsLT hδ] with t ht hI
    have h1 : 0 < C - t := by linarith [hI.2]
    have h2 : (C - t) * K < -f C := by
      have := hI.1; rw [← lt_div_iff₀ hK]; linarith
    have h3 : (C - t) * (-l) ≤ (C - t) * K := mul_le_mul_of_nonneg_left (by linarith) h1.le
    rw [ht, if_neg (by linarith), if_neg hneg.ne, max_eq_right (by nlinarith),
      max_eq_right hneg.le]; ring
  · filter_upwards [h, self_mem_nhdsWithin] with t ht hI
    have h1 : t - C ≤ 0 := by linarith [show t < C from hI]
    rw [ht, hzero, if_neg (lt_irrefl 0), if_pos rfl, zero_add, max_self, zero_add,
      max_mul_nonpos_left h1]
  · have hδ : C - f C / K < C := by have : 0 < f C / K := div_pos hpos hK
                                    linarith
    filter_upwards [h, Ioo_mem_nhdsLT hδ] with t ht hI
    have h1 : 0 < C - t := by linarith [hI.2]
    have h2 : (C - t) * K < f C := by
      have := hI.1; rw [← lt_div_iff₀ hK]; linarith
    have h3 : (C - t) * l ≤ (C - t) * K := mul_le_mul_of_nonneg_left (hl1.trans hl) h1.le
    rw [ht, if_pos hpos, max_eq_left (by nlinarith), max_eq_left hpos.le]

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {b : ℝ}

section RhoDef
variable (G) (b)

/-- The right-hand derivative of `C ↦ Δ_C(x)⁺`. -/
def rhoR (C x : ℝ) : ℝ :=
  if 0 < DeltaC G b C x then lamR G b C x
  else if DeltaC G b C x = 0 then max (lamR G b C x) 0 else 0

/-- The left-hand derivative of `C ↦ Δ_C(x)⁺`. -/
def rhoL (C x : ℝ) : ℝ :=
  if 0 < DeltaC G b C x then lamL G b C x
  else if DeltaC G b C x = 0 then min (lamL G b C x) 0 else 0

end RhoDef

lemma pos_lip (hb : 0 < b) (t C x : ℝ) :
    |max (DeltaC G b t x) 0 - max (DeltaC G b C x) 0| ≤ (b + 2) * |t - C| :=
  (abs_max_sub_max_le_abs _ _ _).trans (DeltaC_lip hb t C x)

theorem U_convex (hb : 0 < b) : ConvexOn ℝ univ (U F G b) :=
  convexOn_integral (fun x => (DeltaC_convex hb x).sup (convexOn_const 0 convex_univ))
    (integrable_DeltaC_pos hb)

theorem U_lip (hb : 0 < b) (t C : ℝ) : |U F G b t - U F G b C| ≤ (b + 2) * |t - C| := by
  unfold U
  rw [← integral_sub (integrable_DeltaC_pos hb t) (integrable_DeltaC_pos hb C)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc (∫ x, |max (DeltaC G b t x) 0 - max (DeltaC G b C x) 0| ∂F)
      ≤ ∫ _, (b + 2) * |t - C| ∂F :=
        integral_mono (((integrable_DeltaC_pos hb t).sub (integrable_DeltaC_pos hb C)).abs)
          (integrable_const _) fun x => pos_lip hb t C x
    _ = (b + 2) * |t - C| := by simp

theorem U_continuous (hb : 0 < b) : Continuous (U F G b) := by
  have hK : 0 ≤ b + 2 := by linarith
  refine (LipschitzWith.of_dist_le_mul (K := ⟨b + 2, hK⟩) fun t C => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]; exact U_lip hb t C

theorem U_hasDerivWithinAt_right (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (U F G b) (∫ x, rhoR G b C x ∂F) (Ici C) C := by
  refine hasDerivWithinAt_integral_right (K := b + 2)
    (fun t => (measurable_DeltaC hb t).max measurable_const) (integrable_DeltaC_pos hb)
    (fun t x => pos_lip hb t C x) fun x => ?_
  have h := eventually_right_of_delta (DeltaC_right (G := G) (b := b) C x)
  exact pos_part_eventually_right (f := fun t => DeltaC G b t x) (by linarith)
    (lamR_bound hb C x) h

theorem U_hasDerivWithinAt_left (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (U F G b) (∫ x, rhoL G b C x ∂F) (Iic C) C := by
  refine hasDerivWithinAt_integral_left (K := b + 2)
    (fun t => (measurable_DeltaC hb t).max measurable_const) (integrable_DeltaC_pos hb)
    (fun t x => pos_lip hb t C x) fun x => ?_
  have h := eventually_left_of_delta (DeltaC_left (G := G) (b := b) C x)
  exact pos_part_eventually_left (f := fun t => DeltaC G b t x) (by linarith)
    (lamL_bound hb C x) h

/-! ### Certificates -/

section Cert
variable (F G b)

/-- The strategy `β` of the first player guarantees the first player at least `v`. -/
def Guarantees (β : ℝ → ℝ) (v : ℝ) : Prop :=
  IsStrategy β ∧ ∀ γ, IsStrategy γ → v ≤ W F G b β γ

/-- The strategy `γ` of the second player concedes at most `v`. -/
def Concedes (γ : ℝ → ℝ) (v : ℝ) : Prop :=
  IsStrategy γ ∧ ∀ β, IsStrategy β → W F G b β γ ≤ v

/-- The conditions of Theorem `thm:laws`(c) at `C*` (with "almost everywhere" w.r.t. `F`). -/
def CondC (Cs : ℝ) (β : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂F, 0 < DeltaC G b Cs x → β x = 1) ∧ (∀ᵐ x ∂F, DeltaC G b Cs x < 0 → β x = 0) ∧
  (0 < Cs → ∫ x, β x * lamL G b Cs x ∂F ≤ 0) ∧ (Cs < 1 → 0 ≤ ∫ x, β x * lamR G b Cs x ∂F)

end Cert

lemma mul_DeltaC_le_pos {β : ℝ → ℝ} (hβ : IsStrategy β) (C x : ℝ) :
    β x * DeltaC G b C x ≤ max (DeltaC G b C x) 0 := by
  have h := hβ.2 x
  rcases le_or_gt 0 (DeltaC G b C x) with hd | hd
  · rw [max_eq_left hd]; nlinarith [h.1, h.2]
  · rw [max_eq_right hd.le]; nlinarith [h.1, h.2]

lemma Phi_le_U {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) (C : ℝ) :
    Phi F G b β C ≤ U F G b C :=
  integral_mono (integrable_mul_DeltaC hβ hb C) (integrable_DeltaC_pos hb C)
    (mul_DeltaC_le_pos hβ C)

/-- Every strategy `γ_C` concedes at most `W₀ + U(C)`. -/
theorem concedes_gammaC (hb : 0 < b) {C : ℝ} {γ : ℝ → ℝ} (h : IsGammaC G C γ) :
    Concedes F G b γ (W0 F G + U F G b C) :=
  ⟨h.1, fun β hβ => by rw [W_gammaC (F := F) hβ h]; linarith [Phi_le_U (F := F) (G := G) hβ hb C]⟩

lemma exists_gammaC {C : ℝ} (hC : C ∈ Icc (0 : ℝ) 1) :
    ∃ γ, IsGammaC G C γ ∧ ∀ y, γ y ≠ 0 → γ y ≠ 1 → G {y} ≠ 0 :=
  exists_upperThreshold G hC.1 (by simpa using hC.2)

/-- If `β = 1` where `Δ_{C*} > 0` and `β = 0` where `Δ_{C*} < 0` (a.e.), then `Φ_β(C*) = U(C*)`. -/
lemma Phi_eq_U_of_ae {β : ℝ → ℝ} {Cs : ℝ}
    (h1 : ∀ᵐ x ∂F, 0 < DeltaC G b Cs x → β x = 1)
    (h2 : ∀ᵐ x ∂F, DeltaC G b Cs x < 0 → β x = 0) :
    Phi F G b β Cs = U F G b Cs := by
  unfold Phi U
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x hx1 hx2
  rcases lt_trichotomy (DeltaC G b Cs x) 0 with h | h | h
  · rw [hx2 h, max_eq_right h.le]; ring
  · rw [h]; simp
  · rw [hx1 h, max_eq_left h.le]; ring

/-- **Theorem `thm:laws`(c), the characterisation.** At a minimiser `C*` of `U` on `[0,1]`, a
strategy `β` guarantees `W₀ + U(C*)` if and only if it satisfies the conditions of (c). -/
theorem guarantees_iff (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) {β : ℝ → ℝ} (hβ : IsStrategy β) :
    Guarantees F G b β (W0 F G + U F G b Cs) ↔ CondC F G b Cs β := by
  constructor
  · rintro ⟨-, hg⟩
    obtain ⟨γs, hγs, -⟩ := exists_gammaC (G := G) hCs
    have hle := hg γs hγs.1
    rw [W_gammaC (F := F) hβ hγs] at hle
    have hPU := Phi_le_U (F := F) (G := G) hβ hb Cs
    -- `∫ (Δ⁺ - β Δ) = 0`
    have hint : Integrable (fun x => max (DeltaC G b Cs x) 0 - β x * DeltaC G b Cs x) F :=
      (integrable_DeltaC_pos hb Cs).sub (integrable_mul_DeltaC hβ hb Cs)
    have hnn : 0 ≤ fun x => max (DeltaC G b Cs x) 0 - β x * DeltaC G b Cs x :=
      fun x => sub_nonneg.2 (mul_DeltaC_le_pos hβ Cs x)
    have h0 : ∫ x, (max (DeltaC G b Cs x) 0 - β x * DeltaC G b Cs x) ∂F = 0 := by
      rw [integral_sub (integrable_DeltaC_pos hb Cs) (integrable_mul_DeltaC hβ hb Cs)]
      unfold U Phi at *; linarith
    have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0
    have hc1 : ∀ᵐ x ∂F, 0 < DeltaC G b Cs x → β x = 1 := by
      filter_upwards [hae] with x hx hpos
      simp only [Pi.zero_apply, max_eq_left hpos.le] at hx
      have : DeltaC G b Cs x * (1 - β x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have hc2 : ∀ᵐ x ∂F, DeltaC G b Cs x < 0 → β x = 0 := by
      filter_upwards [hae] with x hx hneg
      simp only [Pi.zero_apply, max_eq_right hneg.le] at hx
      have : β x * DeltaC G b Cs x = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    -- `C*` minimises `Φ_β` on `[0,1]`
    have hPhi : Phi F G b β Cs = U F G b Cs := Phi_eq_U_of_ae hc1 hc2
    have hminΦ : IsMinOn (Phi F G b β) (Icc 0 1) Cs := by
      intro C hC
      obtain ⟨γ, hγ, -⟩ := exists_gammaC (G := G) hC
      have := hg γ hγ.1
      rw [W_gammaC (F := F) hβ hγ] at this
      show Phi F G b β Cs ≤ Phi F G b β C
      linarith
    exact ⟨hc1, hc2, fun h => nonpos_of_isMinOn_left hminΦ hCs h
      (phi_hasDerivWithinAt_left hβ hb Cs),
      fun h => nonneg_of_isMinOn_right hminΦ hCs h (phi_hasDerivWithinAt_right hβ hb Cs)⟩
  · rintro ⟨hc1, hc2, hl, hr⟩
    refine ⟨hβ, fun γ hγ => ?_⟩
    obtain ⟨-, -, -, -, C0, hC0, -, hleast⟩ := phi (F := F) (G := G) hβ hb
    have hW := hleast.2 ⟨γ, hγ, rfl⟩
    refine le_trans ?_ hW
    rw [← Phi_eq_U_of_ae hc1 hc2]
    gcongr ?_ + ?_
    · rfl
    have hconv := phi_convex (F := F) (G := G) hβ hb
    rcases le_total Cs C0 with h | h
    · rcases hCs.2.eq_or_lt with h1 | h1
      · have : C0 = Cs := le_antisymm (h1 ▸ hC0.2) h
        rw [this]
      · exact le_of_convex_right hconv (phi_hasDerivWithinAt_right hβ hb Cs) (hr h1) h
    · rcases hCs.1.eq_or_lt with h1 | h1
      · have : C0 = Cs := le_antisymm h (h1 ▸ hC0.1)
        rw [this]
      · exact le_of_convex_left hconv (phi_hasDerivWithinAt_left hβ hb Cs) (hl h1) h

/-! ### The construction of an optimal strategy of the first player -/

/-- A strategy of the shape `γ_C` takes a value other than `0` or `1` at no more than one point. -/
lemma upperThreshold_single {μ : Measure ℝ} {c : ℝ} {φ : ℝ → ℝ} (h : IsUpperThreshold μ c φ) :
    ∃ q, ∀ x, φ x ≠ 0 → φ x ≠ 1 → x = q := by
  obtain ⟨-, -, h0 | h1 | ⟨q, θ, -, hq⟩⟩ := h
  · exact ⟨0, fun x hx _ => absurd (h0 x) hx⟩
  · exact ⟨0, fun x _ hx => absurd (h1 x) hx⟩
  · refine ⟨q, fun x hx hx' => ?_⟩
    by_contra hne
    rw [hq x] at hx hx'
    split_ifs at hx hx' with h2
    · exact hx' rfl
    · exact hx rfl

/-- Filling a set `Zs` from the top, weighted by `w ≥ 0`, up to the amount `c`. -/
lemma adjust {Zs : Set ℝ} (hZ : MeasurableSet Zs) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {K : ℝ} (hwK : ∀ x, w x ≤ K) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ ∫ x in Zs, w x ∂F) :
    ∃ φ, IsStrategy φ ∧ ∫ x in Zs, φ x * w x ∂F = c ∧
      (∃ q, ∀ x, φ x ≠ 0 → φ x ≠ 1 → x = q) ∧ ∀ x, φ x ≠ 0 → φ x ≠ 1 → F {x} ≠ 0 := by
  have hwi : Integrable w (F.restrict Zs) :=
    integrable_of_bdd hw K fun x => by rw [abs_of_nonneg (hw0 x)]; exact hwK x
  set ν := (F.restrict Zs).withDensity (fun x => ENNReal.ofReal (w x)) with hν
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hwi.2
  have key : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = ∫ x in Zs, w x * g x ∂F := by
    intro g
    have := integral_withDensity_eq_integral_smul (μ := F.restrict Zs)
      (f := fun x => (w x).toNNReal) hw.real_toNNReal g
    simp only [hν]
    change ∫ x, g x ∂(F.restrict Zs).withDensity (fun x => (((w x).toNNReal : NNReal) : ENNReal))
      = _
    rw [this]
    congr 1; funext x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw0 x)]
  have htot : ν.real univ = ∫ x in Zs, w x ∂F := by
    have := key (fun _ => 1)
    simpa using this
  obtain ⟨φ, hφ, hatom⟩ := exists_upperThreshold ν hc0 (htot ▸ hc1)
  refine ⟨φ, hφ.1, ?_, upperThreshold_single hφ, fun x hx hx' => ?_⟩
  · rw [← hφ.2.1, key]; congr 1; funext x; ring
  · have := hatom x hx hx'
    intro hF
    apply this
    have h1 : (F.restrict Zs) {x} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hF.le)
    exact withDensity_absolutelyContinuous _ _ h1

/-- The construction behind Theorem `thm:laws`(c), for abstract `Δ = D`, `λ⁺ = lR`, `λ⁻ = lL`. -/
lemma construct_aux (hb : 0 < b) {D lR lL : ℝ → ℝ} (hDm : Measurable D) (hlRm : Measurable lR)
    (hlLm : Measurable lL) (hlRb : ∀ x, |lR x| ≤ b + 2) (hlLb : ∀ x, |lL x| ≤ b + 2)
    (hlLR : ∀ x, lL x ≤ lR x) {Cs : ℝ}
    (hMR : Cs < 1 → 0 ≤ (∫ x, {x | 0 < D x}.indicator 1 x * lR x ∂F) +
      ∫ x in {x | D x = 0 ∧ 0 < lR x}, max (lR x) 0 ∂F)
    (hML : 0 < Cs → (∫ x, {x | 0 < D x}.indicator 1 x * lL x ∂F) -
      ∫ x in {x | D x = 0 ∧ lL x < 0}, max (-lL x) 0 ∂F ≤ 0) :
    ∃ β, IsStrategy β ∧ (∀ x, 0 < D x → β x = 1) ∧ (∀ x, D x < 0 → β x = 0) ∧
      (0 < Cs → ∫ x, β x * lL x ∂F ≤ 0) ∧ (Cs < 1 → 0 ≤ ∫ x, β x * lR x ∂F) ∧
      (∃ q, ∀ x, β x ≠ 0 → β x ≠ 1 → x = q) ∧ (∀ x, β x ≠ 0 → β x ≠ 1 → F {x} ≠ 0) := by
  set P := {x | 0 < D x} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const hDm
  set Zp := {x | D x = 0 ∧ 0 < lR x} with hZp
  have hZpm : MeasurableSet Zp := by
    show MeasurableSet ({x | D x = 0} ∩ {x | 0 < lR x})
    exact (measurableSet_eq_fun hDm (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hlRm)
  set Zm := {x | D x = 0 ∧ lL x < 0} with hZm
  have hZmm : MeasurableSet Zm := by
    show MeasurableSet ({x | D x = 0} ∩ {x | lL x < 0})
    exact (measurableSet_eq_fun hDm (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_lt hlLm (measurable_const (a := (0 : ℝ))))
  have hPZp : Disjoint P Zp := by
    rw [Set.disjoint_left]; rintro x hx ⟨hx2, -⟩; simp only [hP, mem_setOf_eq] at hx; linarith
  have hPZm : Disjoint P Zm := by
    rw [Set.disjoint_left]; rintro x hx ⟨hx2, -⟩; simp only [hP, mem_setOf_eq] at hx; linarith
  set wR : ℝ → ℝ := fun x => max (lR x) 0
  set wL : ℝ → ℝ := fun x => max (-lL x) 0
  have hwRm : Measurable wR := hlRm.max measurable_const
  have hwLm : Measurable wL := hlLm.neg.max measurable_const
  have hwRK : ∀ x, wR x ≤ b + 2 := fun x =>
    max_le ((le_abs_self _).trans (hlRb x)) (by linarith)
  have hwLK : ∀ x, wL x ≤ b + 2 := fun x =>
    max_le ((neg_le_abs _).trans (hlLb x)) (by linarith)
  set IR := ∫ x, P.indicator 1 x * lR x ∂F
  set IL := ∫ x, P.indicator 1 x * lL x ∂F
  -- the general shape `β = 1_P + 1_Z φ`
  have shape : ∀ (Z : Set ℝ), MeasurableSet Z → Disjoint P Z → (∀ x ∈ Z, D x = 0) →
      ∀ φ : ℝ → ℝ, IsStrategy φ →
      IsStrategy (fun x => P.indicator 1 x + Z.indicator φ x) ∧
      (∀ x, 0 < D x → P.indicator 1 x + Z.indicator φ x = 1) ∧
      (∀ x, D x < 0 → P.indicator 1 x + Z.indicator φ x = 0) ∧
      (∀ l : ℝ → ℝ, Measurable l → (∀ x, |l x| ≤ b + 2) →
        ∫ x, (P.indicator 1 x + Z.indicator φ x) * l x ∂F =
          (∫ x, P.indicator 1 x * l x ∂F) + ∫ x in Z, φ x * l x ∂F) := by
    intro Z hZ hPZ hZ0 φ hφ
    refine ⟨⟨(measurable_one.indicator hPm).add (hφ.1.indicator hZ), fun x => ?_⟩, ?_, ?_, ?_⟩
    · dsimp only
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx, indicator_of_notMem (Set.disjoint_left.1 hPZ hx)]; simp
      · rw [indicator_of_notMem hx]
        by_cases hz : x ∈ Z
        · rw [indicator_of_mem hz]; simpa using hφ.2 x
        · rw [indicator_of_notMem hz]; simp
    · intro x hx
      rw [indicator_of_mem (show x ∈ P from hx),
        indicator_of_notMem (Set.disjoint_left.1 hPZ (show x ∈ P from hx))]; simp
    · intro x hx
      rw [indicator_of_notMem (show x ∉ P from fun h => by
          simp only [hP, mem_setOf_eq] at h; linarith),
        indicator_of_notMem (fun h => by have := hZ0 x h; linarith)]; simp
    · intro l hl hlb
      have il : Integrable l F := integrable_of_bdd hl _ hlb
      have i1 : Integrable (fun x => P.indicator 1 x * l x) F := by
        have : (fun x => P.indicator 1 x * l x) = P.indicator l := by
          funext x; by_cases hx : x ∈ P <;> simp [hx]
        rw [this]; exact il.indicator hPm
      have i2 : Integrable (fun x => φ x * l x) F :=
        integrable_of_bdd (hφ.1.mul hl) (b + 2) fun x => by
          rw [abs_mul]
          calc |φ x| * |l x| ≤ 1 * (b + 2) := by gcongr; exacts [hφ.abs_le x, hlb x]
            _ = _ := one_mul _
      have : (fun x => (P.indicator 1 x + Z.indicator φ x) * l x) =
          fun x => P.indicator 1 x * l x + Z.indicator (fun x => φ x * l x) x := by
        funext x; by_cases hz : x ∈ Z <;> simp [hz, add_mul]
      rw [this, integral_add i1 (i2.indicator hZ), integral_indicator hZ]
  by_cases hA : Cs < 1 ∧ IR < 0
  · -- add hands of `Z⁺` from the top until `∫ β λ⁺ = 0`
    obtain ⟨φ, hφ, hφint, hq, hat⟩ := adjust (F := F) hZpm hwRm (fun x => le_max_right _ _)
      hwRK (c := -IR) (by linarith [hA.2]) (by linarith [hMR hA.1])
    obtain ⟨hs, h1, h0, hl⟩ := shape Zp hZpm hPZp (fun x hx => hx.1) φ hφ
    have hR : ∫ x, (P.indicator 1 x + Zp.indicator φ x) * lR x ∂F = 0 := by
      rw [hl lR hlRm hlRb]
      have : ∫ x in Zp, φ x * lR x ∂F = ∫ x in Zp, φ x * wR x ∂F := by
        refine setIntegral_congr_fun hZpm fun x hx => ?_
        simp only [wR, max_eq_left hx.2.le]
      rw [this, hφint]; ring
    have hLR : ∫ x, (P.indicator 1 x + Zp.indicator φ x) * lL x ∂F ≤
        ∫ x, (P.indicator 1 x + Zp.indicator φ x) * lR x ∂F := by
      refine integral_mono ?_ ?_ fun x => mul_le_mul_of_nonneg_left (hlLR x) (hs.2 x).1
      · exact integrable_of_bdd (hs.1.mul hlLm) (b + 2) fun x => by
          rw [abs_mul]; calc _ ≤ 1 * (b + 2) := by gcongr; exacts [hs.abs_le x, hlLb x]
            _ = _ := one_mul _
      · exact integrable_of_bdd (hs.1.mul hlRm) (b + 2) fun x => by
          rw [abs_mul]; calc _ ≤ 1 * (b + 2) := by gcongr; exacts [hs.abs_le x, hlRb x]
            _ = _ := one_mul _
    refine ⟨_, hs, h1, h0, fun _ => hLR.trans hR.le, fun _ => hR.ge, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hq
      refine ⟨q, fun x hx hx' => hq x ?_ ?_⟩
      · intro hφx; apply hx
        by_cases hp : x ∈ P
        · exact absurd (h1 x hp) hx'
        · by_cases hz : x ∈ Zp
          · simp [indicator_of_notMem hp, indicator_of_mem hz, hφx]
          · simp [indicator_of_notMem hp, indicator_of_notMem hz]
      · intro hφx; apply hx'
        by_cases hp : x ∈ P
        · exact h1 x hp
        · by_cases hz : x ∈ Zp
          · simp [indicator_of_notMem hp, indicator_of_mem hz, hφx]
          · exact absurd (by simp [indicator_of_notMem hp, indicator_of_notMem hz]) hx
    · intro x hx hx'
      by_cases hp : x ∈ P
      · exact absurd (h1 x hp) hx'
      · by_cases hz : x ∈ Zp
        · simp only [indicator_of_notMem hp, indicator_of_mem hz, zero_add] at hx hx'
          exact hat x hx hx'
        · exact absurd (by simp [indicator_of_notMem hp, indicator_of_notMem hz]) hx
  by_cases hB : 0 < Cs ∧ 0 < IL
  · -- add hands of `Z⁻` until `∫ β λ⁻ = 0`
    obtain ⟨φ, hφ, hφint, hq, hat⟩ := adjust (F := F) hZmm hwLm (fun x => le_max_right _ _)
      hwLK (c := IL) hB.2.le (by linarith [hML hB.1])
    obtain ⟨hs, h1, h0, hl⟩ := shape Zm hZmm hPZm (fun x hx => hx.1) φ hφ
    have hL : ∫ x, (P.indicator 1 x + Zm.indicator φ x) * lL x ∂F = 0 := by
      rw [hl lL hlLm hlLb]
      have : ∫ x in Zm, φ x * lL x ∂F = -∫ x in Zm, φ x * wL x ∂F := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hZmm fun x hx => ?_
        simp only [wL, max_eq_left (show 0 ≤ -lL x by linarith [hx.2])]; ring
      rw [this, hφint]; ring
    have hLR : ∫ x, (P.indicator 1 x + Zm.indicator φ x) * lL x ∂F ≤
        ∫ x, (P.indicator 1 x + Zm.indicator φ x) * lR x ∂F := by
      refine integral_mono ?_ ?_ fun x => mul_le_mul_of_nonneg_left (hlLR x) (hs.2 x).1
      · exact integrable_of_bdd (hs.1.mul hlLm) (b + 2) fun x => by
          rw [abs_mul]; calc _ ≤ 1 * (b + 2) := by gcongr; exacts [hs.abs_le x, hlLb x]
            _ = _ := one_mul _
      · exact integrable_of_bdd (hs.1.mul hlRm) (b + 2) fun x => by
          rw [abs_mul]; calc _ ≤ 1 * (b + 2) := by gcongr; exacts [hs.abs_le x, hlRb x]
            _ = _ := one_mul _
    refine ⟨_, hs, h1, h0, fun _ => hL.le, fun _ => hL.symm.le.trans hLR, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hq
      refine ⟨q, fun x hx hx' => hq x ?_ ?_⟩
      · intro hφx; apply hx
        by_cases hp : x ∈ P
        · exact absurd (h1 x hp) hx'
        · by_cases hz : x ∈ Zm
          · simp [indicator_of_notMem hp, indicator_of_mem hz, hφx]
          · simp [indicator_of_notMem hp, indicator_of_notMem hz]
      · intro hφx; apply hx'
        by_cases hp : x ∈ P
        · exact h1 x hp
        · by_cases hz : x ∈ Zm
          · simp [indicator_of_notMem hp, indicator_of_mem hz, hφx]
          · exact absurd (by simp [indicator_of_notMem hp, indicator_of_notMem hz]) hx
    · intro x hx hx'
      by_cases hp : x ∈ P
      · exact absurd (h1 x hp) hx'
      · by_cases hz : x ∈ Zm
        · simp only [indicator_of_notMem hp, indicator_of_mem hz, zero_add] at hx hx'
          exact hat x hx hx'
        · exact absurd (by simp [indicator_of_notMem hp, indicator_of_notMem hz]) hx
  · -- the indicator of `P` itself
    have hs := isStrategy_indicator hPm
    refine ⟨P.indicator 1, hs, fun x hx => by simp [indicator_of_mem (show x ∈ P from hx)],
      fun x hx => by
        rw [indicator_of_notMem (show x ∉ P from fun h => by
          simp only [hP, mem_setOf_eq] at h; linarith)],
      fun h => by have := not_and.1 hB h; linarith,
      fun h => by have := not_and.1 hA h; linarith, ⟨0, fun x hx hx' => ?_⟩,
      fun x hx hx' => ?_⟩
    · by_cases hp : x ∈ P
      · exact absurd (by simp [indicator_of_mem hp]) hx'
      · exact absurd (by simp [indicator_of_notMem hp]) hx
    · by_cases hp : x ∈ P
      · exact absurd (by simp [indicator_of_mem hp]) hx'
      · exact absurd (by simp [indicator_of_notMem hp]) hx

/-- **Theorem `thm:laws`(c), existence.** At a minimiser `C*` of `U` on `[0,1]` there is a
strategy satisfying the conditions of (c) (pointwise), which takes a value other than `0` or `1`
at no more than one hand, and only at an atom of `F`. -/
theorem exists_condC (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    ∃ β, IsStrategy β ∧ (∀ x, 0 < DeltaC G b Cs x → β x = 1) ∧
      (∀ x, DeltaC G b Cs x < 0 → β x = 0) ∧
      (0 < Cs → ∫ x, β x * lamL G b Cs x ∂F ≤ 0) ∧ (Cs < 1 → 0 ≤ ∫ x, β x * lamR G b Cs x ∂F) ∧
      (∃ q, ∀ x, β x ≠ 0 → β x ≠ 1 → x = q) ∧ (∀ x, β x ≠ 0 → β x ≠ 1 → F {x} ≠ 0) := by
  have hDm : Measurable (DeltaC G b Cs) := measurable_DeltaC hb Cs
  have hlRm : Measurable (lamR G b Cs) := measurable_lamR Cs
  have hlLm : Measurable (lamL G b Cs) := measurable_lamL Cs
  have hlRb := lamR_bound (G := G) hb Cs
  have hlLb := lamL_bound (G := G) hb Cs
  have hPm : MeasurableSet {x | 0 < DeltaC G b Cs x} := measurableSet_lt measurable_const hDm
  have hZpm : MeasurableSet {x | DeltaC G b Cs x = 0 ∧ 0 < lamR G b Cs x} := by
    show MeasurableSet ({x | DeltaC G b Cs x = 0} ∩ {x | 0 < lamR G b Cs x})
    exact (measurableSet_eq_fun hDm (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) hlRm)
  have hZmm : MeasurableSet {x | DeltaC G b Cs x = 0 ∧ lamL G b Cs x < 0} := by
    show MeasurableSet ({x | DeltaC G b Cs x = 0} ∩ {x | lamL G b Cs x < 0})
    exact (measurableSet_eq_fun hDm (measurable_const (a := (0 : ℝ)))).inter
      (measurableSet_lt hlLm (measurable_const (a := (0 : ℝ))))
  have hrhoR : ∀ x, rhoR G b Cs x = {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamR G b Cs x +
      {x | DeltaC G b Cs x = 0 ∧ 0 < lamR G b Cs x}.indicator
        (fun x => max (lamR G b Cs x) 0) x := by
    intro x
    unfold rhoR
    simp only [indicator, mem_setOf_eq, Pi.one_apply]
    split_ifs <;> first | (simp; done) | (exfalso; linarith) | skip
    all_goals first
      | (rw [max_eq_right (by push_neg at *; linarith)]; ring)
      | (simp_all)
  have hrhoL : ∀ x, rhoL G b Cs x = {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamL G b Cs x -
      {x | DeltaC G b Cs x = 0 ∧ lamL G b Cs x < 0}.indicator
        (fun x => max (-lamL G b Cs x) 0) x := by
    intro x
    unfold rhoL
    simp only [indicator, mem_setOf_eq, Pi.one_apply]
    split_ifs <;> first | (simp; done) | (exfalso; linarith) | skip
    all_goals first
      | (rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring)
      | (rw [min_eq_right (by push_neg at *; linarith)]; ring)
      | (simp_all)
  have ilR : Integrable (lamR G b Cs) F := integrable_of_bdd hlRm _ hlRb
  have ilL : Integrable (lamL G b Cs) F := integrable_of_bdd hlLm _ hlLb
  have iPR : Integrable (fun x => {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamR G b Cs x) F := by
    have : (fun x => {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamR G b Cs x) =
        {x | 0 < DeltaC G b Cs x}.indicator (lamR G b Cs) := by
      funext x; by_cases hx : x ∈ {x | 0 < DeltaC G b Cs x} <;> simp [hx]
    rw [this]; exact ilR.indicator hPm
  have iPL : Integrable (fun x => {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamL G b Cs x) F := by
    have : (fun x => {x | 0 < DeltaC G b Cs x}.indicator 1 x * lamL G b Cs x) =
        {x | 0 < DeltaC G b Cs x}.indicator (lamL G b Cs) := by
      funext x; by_cases hx : x ∈ {x | 0 < DeltaC G b Cs x} <;> simp [hx]
    rw [this]; exact ilL.indicator hPm
  have iwR : Integrable (fun x => max (lamR G b Cs x) 0) F :=
    integrable_of_bdd (hlRm.max measurable_const) (b + 2) fun x => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hlRb x)) (by linarith)
  have iwL : Integrable (fun x => max (-lamL G b Cs x) 0) F :=
    integrable_of_bdd (hlLm.neg.max measurable_const) (b + 2) fun x => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (hlLb x)) (by linarith)
  refine construct_aux hb hDm hlRm hlLm hlRb hlLb (lamL_le_lamR hb Cs) ?_ ?_
  · intro h
    have := nonneg_of_isMinOn_right hmin hCs h (U_hasDerivWithinAt_right (F := F) hb Cs)
    simp_rw [hrhoR] at this
    rwa [integral_add iPR (iwR.indicator hZpm), integral_indicator hZpm] at this
  · intro h
    have := nonpos_of_isMinOn_left hmin hCs h (U_hasDerivWithinAt_left (F := F) hb Cs)
    simp_rw [hrhoL] at this
    rwa [integral_sub iPL (iwL.indicator hZmm), integral_indicator hZmm] at this

/-! ### Theorem `thm:laws` -/

/-- The strategy constructed in `exists_condC` guarantees `W₀ + U(C*)`. -/
theorem exists_guarantees (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    ∃ β, Guarantees F G b β (W0 F G + U F G b Cs) ∧
      (∃ q, ∀ x, β x ≠ 0 → β x ≠ 1 → x = q) ∧ (∀ x, β x ≠ 0 → β x ≠ 1 → F {x} ≠ 0) := by
  obtain ⟨β, hβ, h1, h0, hl, hr, hq, hat⟩ := exists_condC (F := F) (G := G) hb hCs hmin
  exact ⟨β, (guarantees_iff hb hCs hmin hβ).2
    ⟨ae_of_all _ h1, ae_of_all _ h0, hl, hr⟩, hq, hat⟩

/-- **Theorem `thm:laws`(a).** `U` is convex and continuous on `[0,1]`, it attains its minimum
at some `C*`, and for every such `C*` the value of the game is `V = W₀ + U(C*)`, certified by a
strategy `β*` of the first player that wins at least `V` against every strategy of the second
player and a strategy `γ*` of the second player that concedes at most `V` against every strategy
of the first player. -/
theorem laws_a (hb : 0 < b) :
    ConvexOn ℝ (Icc 0 1) (U F G b) ∧ ContinuousOn (U F G b) (Icc 0 1) ∧
    (∃ Cs ∈ Icc (0 : ℝ) 1, IsMinOn (U F G b) (Icc 0 1) Cs) ∧
    ∀ Cs ∈ Icc (0 : ℝ) 1, IsMinOn (U F G b) (Icc 0 1) Cs →
      ∃ βs γs, Guarantees F G b βs (W0 F G + U F G b Cs) ∧
        Concedes F G b γs (W0 F G + U F G b Cs) := by
  refine ⟨(U_convex hb).subset (subset_univ _) (convex_Icc 0 1),
    (U_continuous hb).continuousOn, ?_, fun Cs hCs hmin => ?_⟩
  · exact isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (U_continuous hb).continuousOn
  · obtain ⟨βs, hβs, -⟩ := exists_guarantees (F := F) (G := G) hb hCs hmin
    obtain ⟨γs, hγs, -⟩ := exists_gammaC (G := G) hCs
    exact ⟨βs, γs, hβs, concedes_gammaC hb hγs⟩

/-- A certificate pins down the value: if `β` guarantees `v` and `γ` concedes `v'`, then
`v ≤ W(β, γ) ≤ v'`. In particular `V = W₀ + U(C*)` is the same for all minimisers. -/
theorem value_unique {β γ : ℝ → ℝ} {v v' : ℝ} (hβ : Guarantees F G b β v)
    (hγ : Concedes F G b γ v') : v ≤ v' :=
  (hβ.2 γ hγ.1).trans (hγ.2 β hβ.1)

/-- **Theorem `thm:laws`(b).** For every minimiser `C*`, every strategy `γ_{C*}` is optimal for
the second player: it concedes at most `V = W₀ + U(C*)`. -/
theorem laws_b (hb : 0 < b) {Cs : ℝ} (_hCs : Cs ∈ Icc (0 : ℝ) 1)
    (_hmin : IsMinOn (U F G b) (Icc 0 1) Cs) {γ : ℝ → ℝ} (hγ : IsGammaC G Cs γ) :
    Concedes F G b γ (W0 F G + U F G b Cs) :=
  concedes_gammaC hb hγ

/-- **Theorem `thm:laws`(c).** At a minimiser `C*`, a strategy of the first player is optimal
(guarantees `V`) if and only if it satisfies the conditions `CondC`; and there is such a strategy
that takes a value other than `0` or `1` at no more than one hand, and only at an atom of `F`. -/
theorem laws_c (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    (∀ β, IsStrategy β → (Guarantees F G b β (W0 F G + U F G b Cs) ↔ CondC F G b Cs β)) ∧
    ∃ β, IsStrategy β ∧ CondC F G b Cs β ∧
      (∃ q, ∀ x, β x ≠ 0 → β x ≠ 1 → x = q) ∧ (∀ x, β x ≠ 0 → β x ≠ 1 → F {x} ≠ 0) := by
  refine ⟨fun β hβ => guarantees_iff hb hCs hmin hβ, ?_⟩
  obtain ⟨β, hβ, h1, h0, hl, hr, hq, hat⟩ := exists_condC (F := F) (G := G) hb hCs hmin
  exact ⟨β, hβ, ⟨ae_of_all _ h1, ae_of_all _ h0, hl, hr⟩, hq, hat⟩

/-- A strategy without randomisation. -/
def IsPure (σ : ℝ → ℝ) : Prop := ∀ x, σ x = 0 ∨ σ x = 1

/-- **Theorem `thm:laws`(d).** If `G` has no atoms, the second player has an optimal strategy
without randomisation; if `F` has no atoms, the first player has one. (No assumption on the other
distribution.) -/
theorem laws_d (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    ((∀ y, G {y} = 0) → ∃ γ, IsPure γ ∧ Concedes F G b γ (W0 F G + U F G b Cs)) ∧
    ((∀ x, F {x} = 0) → ∃ β, IsPure β ∧ Guarantees F G b β (W0 F G + U F G b Cs)) := by
  constructor
  · intro hG
    obtain ⟨γ, hγ, hat⟩ := exists_gammaC (G := G) hCs
    refine ⟨γ, fun y => ?_, concedes_gammaC hb hγ⟩
    by_contra h; push_neg at h
    exact hat y h.1 h.2 (hG y)
  · intro hF
    obtain ⟨β, hβ, -, hat⟩ := exists_guarantees (F := F) (G := G) hb hCs hmin
    refine ⟨β, fun x => ?_, hβ⟩
    by_contra h; push_neg at h
    exact hat x h.1 h.2 (hF x)

end VNGeneral.LawsThm
