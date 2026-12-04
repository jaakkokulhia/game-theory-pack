import KuhnLean.VNGeneral.LawsThm

/-!
# Generalised von Neumann poker: Corollary `cor:continuous`

`G` has no atoms; `S = s(X)` with `X ~ F` is the probability that the second player's hand is
higher than the first player's.  Probabilities `Pr(S ∈ A)` are written `F.real {x | s G x ∈ A}`
and expectations `E h(S)` as `∫ h(s G x) dF(x)`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.LawsCor

open VNGeneral.Laws VNGeneral.LawsThm

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {b : ℝ}

/-! ### The probability integral transform -/

lemma s_eq_one_sub (y : ℝ) : s G y = 1 - G.real (Iic y) := by
  unfold s; rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma s_le_one (y : ℝ) : s G y ≤ 1 := by
  linarith [s_add_e_le (G := G) y, e_nonneg (G := G) y]

lemma exists_s_lt {t : ℝ} (ht : 0 < t) : ∃ y, s G y < t := by
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top G univ)).comp (tendsto_measure_Iic_atTop G)
  have : ∀ᶠ y in atTop, 1 - t < G.real (Iic y) := by
    refine h2.eventually (lt_mem_nhds ?_)
    simp only [measure_univ, ENNReal.toReal_one]; linarith
  obtain ⟨y, hy⟩ := this.exists
  exact ⟨y, by rw [s_eq_one_sub]; linarith⟩

lemma exists_lt_s {t : ℝ} (ht : t < 1) : ∃ y0, ∀ y ≤ y0, t < s G y := by
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top G univ)).comp (tendsto_measure_Ici_atBot G)
  have : ∀ᶠ y in atBot, t < G.real (Ici y) := by
    refine h2.eventually (lt_mem_nhds ?_)
    simp only [measure_univ, ENNReal.toReal_one]; linarith
  obtain ⟨y1, hy1⟩ := this.exists
  refine ⟨y1 - 1, fun y hy => ?_⟩
  have : G.real (Ici y1) ≤ s G y := measureReal_mono (Ici_subset_Ioi.2 (by linarith))
  exact lt_of_lt_of_le hy1 this

/-- An upper set `A` with `s ≤ t` on `A` and `s ≥ t` off `A` has probability `t`, if `G` has
no atoms. -/
lemma real_upper_eq (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {A : Set ℝ}
    (hA : MeasurableSet A) (hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A)
    (hin : ∀ y ∈ A, s G y ≤ t) (hout : ∀ y ∉ A, t ≤ s G y)
    (hmem : ∀ y, s G y < t → y ∈ A) (hnot : ∀ y, t < s G y → y ∉ A) :
    G.real A = t := by
  obtain ⟨y1, hy1⟩ := exists_s_lt (G := G) ht0
  obtain ⟨y0, hy0⟩ := exists_lt_s (G := G) ht1
  have hne : A.Nonempty := ⟨y1, hmem y1 hy1⟩
  have hbdd : BddBelow A := ⟨y0, fun y hy => by
    by_contra h; push_neg at h; exact hnot y (hy0 y h.le) hy⟩
  set a := sInf A
  have hIoi : Ioi a ⊆ A := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
    exact hup z hz y hzy.le
  have hIci : A ⊆ Ici a := fun y hy => csInf_le hbdd hy
  have h1 : G.real (Ioi a) ≤ t := real_Ioi_le_of_forall_gt G fun y hy => hin y (hIoi hy)
  have h2 : t ≤ G.real (Ici a) := le_real_Ici_of_forall_lt G fun y hy =>
    hout y (fun h => absurd (hIci h) (not_le.2 hy))
  have h3 : G.real (Ici a) = G.real (Ioi a) := by
    rw [real_Ici]; simp [measureReal_def, hG a]
  have h4 := measureReal_mono (μ := G) hIoi
  have h5 := measureReal_mono (μ := G) hIci
  linarith

lemma real_s_lt (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G.real {y | s G y < t} = t :=
  real_upper_eq hG ht0 ht1 (measurableSet_lt measurable_s measurable_const)
    (fun y hy y' h => lt_of_le_of_lt (antitone_s h) hy) (fun y hy => le_of_lt hy)
    (fun y hy => not_lt.1 hy) (fun y hy => hy) (fun y hy h => absurd h (not_lt.2 hy.le))

lemma real_s_le (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G.real {y | s G y ≤ t} = t :=
  real_upper_eq hG ht0 ht1 (measurableSet_le measurable_s measurable_const)
    (fun y hy y' h => le_trans (antitone_s h) hy) (fun y hy => hy)
    (fun y hy => (not_le.1 hy).le) (fun y hy => le_of_lt hy) (fun y hy h => absurd h (not_le.2 hy))

/-! ### The formula for `U` -/

section UcorDef
variable (F G b)

/-- `E (2S - (b+2)C)⁺ + b E (C - 2S)⁺`. -/
def Ucor (C : ℝ) : ℝ :=
  ∫ x, (max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0) ∂F

/-- The right-hand derivative of `Ucor` at `C`, pointwise. -/
def dR (C x : ℝ) : ℝ :=
  -(b + 2) * {x | (b + 2) * C / 2 < s G x}.indicator 1 x + b * {x | s G x ≤ C / 2}.indicator 1 x

/-- The left-hand derivative of `Ucor` at `C`, pointwise. -/
def dL (C x : ℝ) : ℝ :=
  -(b + 2) * {x | (b + 2) * C / 2 ≤ s G x}.indicator 1 x + b * {x | s G x < C / 2}.indicator 1 x

end UcorDef

lemma e_eq_zero (hG : ∀ y, G {y} = 0) (x : ℝ) : e G x = 0 := by
  unfold e; simp [measureReal_def, hG x]

lemma pos_DeltaC_atomless (hG : ∀ y, G {y} = 0) (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    max (DeltaC G b C x) 0 = max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0 := by
  have he := e_eq_zero hG x
  have hs := s_nonneg (G := G) x
  unfold DeltaC m
  rw [he]
  split_ifs with h1 h2
  · rw [max_eq_right (show C - 2 * s G x ≤ 0 by linarith)]; ring_nf
  · exfalso; linarith
  · push_neg at h1
    rw [max_eq_right (show 2 * s G x - (b + 2) * C ≤ 0 by nlinarith), zero_add]
    rcases le_or_gt (C - 2 * s G x) 0 with h | h
    · rw [max_eq_right (by nlinarith), max_eq_right h, mul_zero]
    · rw [max_eq_left (by simp only [add_zero]; nlinarith), max_eq_left h.le]; ring

/-- **Corollary `cor:continuous`, the formula.** If `G` has no atoms, then
`U(C) = E (2S - (b+2)C)⁺ + b E (C - 2S)⁺` for `C ≥ 0`. -/
theorem U_eq_Ucor (hG : ∀ y, G {y} = 0) (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) :
    U F G b C = Ucor F G b C := by
  unfold U Ucor; congr 1; funext x; exact pos_DeltaC_atomless hG hb hC x

lemma measurable_g (C : ℝ) :
    Measurable fun x => max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0 :=
  (((measurable_s.const_mul 2).sub_const _).max measurable_const).add
    ((measurable_const.sub (measurable_s.const_mul 2)).max measurable_const |>.const_mul b)

lemma abs_g_le (hb : 0 < b) (C x : ℝ) :
    |max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0| ≤
      2 + (b + 2) * |C| + b * (|C| + 2) := by
  have hs := s_nonneg (G := G) x
  have hs1 := s_le_one (G := G) x
  have hC := abs_nonneg C
  have hC1 := le_abs_self C
  have hC2 := neg_abs_le C
  have a1 : 0 ≤ max (2 * s G x - (b + 2) * C) 0 := le_max_right _ _
  have a2 : max (2 * s G x - (b + 2) * C) 0 ≤ 2 + (b + 2) * |C| :=
    max_le (by nlinarith) (by nlinarith)
  have a3 : 0 ≤ max (C - 2 * s G x) 0 := le_max_right _ _
  have a4 : max (C - 2 * s G x) 0 ≤ |C| + 2 := max_le (by linarith) (by linarith)
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

lemma integrable_g (hb : 0 < b) (C : ℝ) :
    Integrable (fun x => max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0) F :=
  integrable_of_bdd (measurable_g C) _ (abs_g_le hb C)

theorem Ucor_convex (hb : 0 < b) : ConvexOn ℝ univ (Ucor F G b) := by
  refine convexOn_integral (fun x => ?_) (integrable_g hb)
  have h1 : ConvexOn ℝ univ fun C : ℝ => max (2 * s G x + (-(b + 2)) * C) 0 :=
    (convexOn_affine _ _).sup (convexOn_const 0 convex_univ)
  have h2 : ConvexOn ℝ univ fun C : ℝ => max (-(2 * s G x) + 1 * C) 0 :=
    (convexOn_affine _ _).sup (convexOn_const 0 convex_univ)
  have := h1.add (h2.smul hb.le)
  convert this using 2 with C
  simp only [Pi.add_apply, smul_eq_mul]
  congr 2 <;> ring

lemma g_lip (hb : 0 < b) (t C x : ℝ) :
    |(max (2 * s G x - (b + 2) * t) 0 + b * max (t - 2 * s G x) 0) -
      (max (2 * s G x - (b + 2) * C) 0 + b * max (C - 2 * s G x) 0)| ≤ (2 * b + 2) * |t - C| := by
  have h1 := abs_max_sub_max_le_abs (2 * s G x - (b + 2) * t) (2 * s G x - (b + 2) * C) 0
  have h2 := abs_max_sub_max_le_abs (t - 2 * s G x) (C - 2 * s G x) 0
  rw [show 2 * s G x - (b + 2) * t - (2 * s G x - (b + 2) * C) = -(b + 2) * (t - C) by ring,
    abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < b + 2)] at h1
  rw [show t - 2 * s G x - (C - 2 * s G x) = t - C by ring] at h2
  calc _ = |(max (2 * s G x - (b + 2) * t) 0 - max (2 * s G x - (b + 2) * C) 0) +
        b * (max (t - 2 * s G x) 0 - max (C - 2 * s G x) 0)| := by ring_nf
    _ ≤ |max (2 * s G x - (b + 2) * t) 0 - max (2 * s G x - (b + 2) * C) 0| +
        |b * (max (t - 2 * s G x) 0 - max (C - 2 * s G x) 0)| := abs_add_le _ _
    _ ≤ (b + 2) * |t - C| + b * |t - C| := by
        rw [abs_mul, abs_of_pos hb]; gcongr
    _ = _ := by ring

lemma integral_dR (C : ℝ) :
    ∫ x, dR G b C x ∂F = -(b + 2) * F.real {x | (b + 2) * C / 2 < s G x} +
      b * F.real {x | s G x ≤ C / 2} := by
  have m1 : MeasurableSet {x | (b + 2) * C / 2 < s G x} := measurableSet_lt measurable_const
    measurable_s
  have m2 : MeasurableSet {x | s G x ≤ C / 2} := measurableSet_le measurable_s measurable_const
  unfold dR
  rw [integral_add, integral_const_mul, integral_const_mul, integral_indicator_one m1,
    integral_indicator_one m2]
  · exact ((integrable_const (1 : ℝ)).indicator m1).const_mul _
  · exact ((integrable_const (1 : ℝ)).indicator m2).const_mul _

lemma integral_dL (C : ℝ) :
    ∫ x, dL G b C x ∂F = -(b + 2) * F.real {x | (b + 2) * C / 2 ≤ s G x} +
      b * F.real {x | s G x < C / 2} := by
  have m1 : MeasurableSet {x | (b + 2) * C / 2 ≤ s G x} := measurableSet_le measurable_const
    measurable_s
  have m2 : MeasurableSet {x | s G x < C / 2} := measurableSet_lt measurable_s measurable_const
  unfold dL
  rw [integral_add, integral_const_mul, integral_const_mul, integral_indicator_one m1,
    integral_indicator_one m2]
  · exact ((integrable_const (1 : ℝ)).indicator m1).const_mul _
  · exact ((integrable_const (1 : ℝ)).indicator m2).const_mul _

lemma coef1 {a l : ℝ} (hl : l ≤ 0) :
    (if 0 < a then l else if a = 0 then max l 0 else 0) = if 0 < a then l else 0 := by
  split_ifs <;> simp [max_eq_right hl]

lemma coef2 {c : ℝ} :
    (if 0 < c then (1 : ℝ) else if c = 0 then max 1 0 else 0) = if 0 ≤ c then 1 else 0 := by
  by_cases h1 : 0 < c
  · simp [h1, h1.le]
  by_cases h2 : c = 0
  · simp [h2]
  have : c < 0 := lt_of_le_of_ne (not_lt.1 h1) h2
  simp [h1, h2, not_le.2 this]

lemma coef1L {a l : ℝ} (hl : l ≤ 0) :
    (if 0 < a then l else if a = 0 then min l 0 else 0) = if 0 ≤ a then l else 0 := by
  by_cases h1 : 0 < a
  · simp [h1, h1.le]
  by_cases h2 : a = 0
  · simp [h2, min_eq_left hl]
  have : a < 0 := lt_of_le_of_ne (not_lt.1 h1) h2
  simp [h1, h2, not_le.2 this]

lemma coef2L {c : ℝ} :
    (if 0 < c then (1 : ℝ) else if c = 0 then min 1 0 else 0) = if 0 < c then 1 else 0 := by
  split_ifs <;> simp

theorem Ucor_hasDerivWithinAt_right (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (Ucor F G b)
      (-(b + 2) * F.real {x | (b + 2) * C / 2 < s G x} + b * F.real {x | s G x ≤ C / 2})
      (Ici C) C := by
  rw [← integral_dR]
  refine hasDerivWithinAt_integral_right (K := 2 * b + 2) (fun t => measurable_g t)
    (integrable_g hb) (fun t x => g_lip hb t C x) fun x => ?_
  have e1 := pos_part_eventually_right (f := fun t => 2 * s G x - (b + 2) * t) (C := C)
    (l := -(b + 2)) (K := b + 2) (by linarith) (by rw [abs_neg, abs_of_pos (by linarith)])
    (Eventually.of_forall fun t => by ring)
  have e2 := pos_part_eventually_right (f := fun t => t - 2 * s G x) (C := C)
    (l := 1) (K := b + 2) (by linarith) (by rw [abs_one]; linarith)
    (Eventually.of_forall fun t => by ring)
  filter_upwards [e1, e2] with t h1 h2
  try simp only at h1 h2
  rw [h1, h2, coef1 (by linarith), coef2]
  unfold dR
  simp only [indicator, mem_setOf_eq, Pi.one_apply]
  have c1 : (0 < 2 * s G x - (b + 2) * C) ↔ (b + 2) * C / 2 < s G x := by
    constructor <;> intro h <;> linarith
  have c2 : (0 ≤ C - 2 * s G x) ↔ s G x ≤ C / 2 := by constructor <;> intro h <;> linarith
  simp only [c1, c2]
  split_ifs <;> ring

theorem Ucor_hasDerivWithinAt_left (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (Ucor F G b)
      (-(b + 2) * F.real {x | (b + 2) * C / 2 ≤ s G x} + b * F.real {x | s G x < C / 2})
      (Iic C) C := by
  rw [← integral_dL]
  refine hasDerivWithinAt_integral_left (K := 2 * b + 2) (fun t => measurable_g t)
    (integrable_g hb) (fun t x => g_lip hb t C x) fun x => ?_
  have e1 := pos_part_eventually_left (f := fun t => 2 * s G x - (b + 2) * t) (C := C)
    (l := -(b + 2)) (K := b + 2) (by linarith) (by rw [abs_neg, abs_of_pos (by linarith)])
    (Eventually.of_forall fun t => by ring)
  have e2 := pos_part_eventually_left (f := fun t => t - 2 * s G x) (C := C)
    (l := 1) (K := b + 2) (by linarith) (by rw [abs_one]; linarith)
    (Eventually.of_forall fun t => by ring)
  filter_upwards [e1, e2] with t h1 h2
  try simp only at h1 h2
  rw [h1, h2, coef1L (by linarith), coef2L]
  unfold dL
  simp only [indicator, mem_setOf_eq, Pi.one_apply]
  have c1 : (0 ≤ 2 * s G x - (b + 2) * C) ↔ (b + 2) * C / 2 ≤ s G x := by
    constructor <;> intro h <;> linarith
  have c2 : (0 < C - 2 * s G x) ↔ s G x < C / 2 := by constructor <;> intro h <;> linarith
  simp only [c1, c2]
  split_ifs <;> ring

/-! ### The minimisers of `U` -/

lemma isMinOn_U_iff_Ucor (hG : ∀ y, G {y} = 0) (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1) :
    IsMinOn (U F G b) (Icc 0 1) Cs ↔ IsMinOn (Ucor F G b) (Icc 0 1) Cs := by
  constructor
  · intro h C hC
    have : U F G b Cs ≤ U F G b C := h hC
    show Ucor F G b Cs ≤ Ucor F G b C
    rwa [U_eq_Ucor hG hb hC.1, U_eq_Ucor hG hb hCs.1] at this
  · intro h C hC
    have : Ucor F G b Cs ≤ Ucor F G b C := h hC
    show U F G b Cs ≤ U F G b C
    rwa [U_eq_Ucor hG hb hC.1, U_eq_Ucor hG hb hCs.1]

/-- **Corollary `cor:continuous`, the minimisers.** If `G` has no atoms, a number `C*` in
`(0,1)` minimises `U` on `[0,1]` if and only if
`(b+2) Pr(S > (b+2)C*/2) ≤ b Pr(S ≤ C*/2)` and `(b+2) Pr(S ≥ (b+2)C*/2) ≥ b Pr(S < C*/2)`. -/
theorem cor_minimiser_iff (hG : ∀ y, G {y} = 0) (hb : 0 < b) {Cs : ℝ} (h0 : 0 < Cs)
    (h1 : Cs < 1) :
    IsMinOn (U F G b) (Icc 0 1) Cs ↔
      ((b + 2) * F.real {x | (b + 2) * Cs / 2 < s G x} ≤ b * F.real {x | s G x ≤ Cs / 2} ∧
       b * F.real {x | s G x < Cs / 2} ≤ (b + 2) * F.real {x | (b + 2) * Cs / 2 ≤ s G x}) := by
  have hCs : Cs ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  rw [isMinOn_U_iff_Ucor hG hb hCs]
  constructor
  · intro hmin
    have hr := nonneg_of_isMinOn_right hmin hCs h1 (Ucor_hasDerivWithinAt_right (F := F) hb Cs)
    have hl := nonpos_of_isMinOn_left hmin hCs h0 (Ucor_hasDerivWithinAt_left (F := F) hb Cs)
    constructor <;> linarith
  · rintro ⟨hr, hl⟩ C hC
    show Ucor F G b Cs ≤ Ucor F G b C
    rcases le_total Cs C with h | h
    · exact le_of_convex_right (Ucor_convex hb) (Ucor_hasDerivWithinAt_right (F := F) hb Cs)
        (by linarith) h
    · exact le_of_convex_left (Ucor_convex hb) (Ucor_hasDerivWithinAt_left (F := F) hb Cs)
        (by linarith) h

/-- `G(s(Y) < 1) = 1` if `G` has no atoms. -/
lemma real_s_lt_one (hG : ∀ y, G {y} = 0) : G.real {y | s G y < 1} = 1 := by
  set L := {y | 1 ≤ s G y} with hL
  have hLm : MeasurableSet L := measurableSet_le measurable_const measurable_s
  have hcompl : {y | s G y < 1} = Lᶜ := by ext y; simp [hL]
  suffices G.real L = 0 by rw [hcompl, probReal_compl_eq_one_sub hLm, this]; ring
  rcases L.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨y1, hy1⟩ := exists_s_lt (G := G) one_pos
  have hbdd : BddAbove L := ⟨y1, fun y hy => by
    by_contra h; push_neg at h
    have : s G y ≤ s G y1 := antitone_s h.le
    have : 1 ≤ s G y := hy
    linarith⟩
  set a := sSup L
  have hIio : ∀ y, y < a → 1 ≤ s G y := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hne hy
    exact le_trans hz (antitone_s hyz.le)
  have hsub : L ⊆ Iic a := fun y hy => le_csSup hbdd hy
  have h1 : 1 ≤ G.real (Ici a) := le_real_Ici_of_forall_lt G hIio
  have h2 : G.real (Iio a) = 0 := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
    have : G.real (Ici a) ≤ 1 := by
      have := measureReal_mono (μ := G) (subset_univ (Ici a)); simpa using this
    linarith
  have h3 : G.real (Iic a) = 0 := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton a), h2]
    simp [measureReal_def, hG a]
  have := measureReal_mono (μ := G) hsub
  linarith [measureReal_nonneg (μ := G) (s := L)]

/-- `G(s(Y) < t) = t` for every `t ∈ [0,1]` if `G` has no atoms. -/
lemma real_s_lt' (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.real {y | s G y < t} = t := by
  rcases ht0.eq_or_lt with h | h
  · subst h
    have : {y | s G y < 0} = ∅ := by
      ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact s_nonneg y
    rw [this]; simp
  rcases ht1.eq_or_lt with h' | h'
  · subst h'; exact real_s_lt_one hG
  · exact real_s_lt hG h h'

/-- **Corollary `cor:continuous`, the second player.** If `G` has no atoms and `C* ∈ [0,1]`,
the strategy that calls exactly with the hands `y` with `G((y,∞)) < C*` concedes at most
`W₀ + U(C*)`; at a minimiser `C*` it is optimal. -/
theorem cor_calls (hG : ∀ y, G {y} = 0) (hb : 0 < b) {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1) :
    Concedes F G b ({y | s G y < Cs}.indicator 1) (W0 F G + U F G b Cs) := by
  set A := {y | s G y < Cs}
  have hA : MeasurableSet A := measurableSet_lt measurable_s measurable_const
  have hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A := fun y hy y' h =>
    lt_of_le_of_lt (antitone_s h) hy
  have hGA : G.real A = Cs := real_s_lt' hG hCs.1 hCs.2
  have hγ := isStrategy_indicator hA
  refine ⟨hγ, fun β hβ => ?_⟩
  rw [(comparisons_c hβ hγ).1]
  have : ∫ x, β x * DeltaG G b (A.indicator 1) x ∂F = Phi F G b β Cs := by
    unfold Phi; congr 1; funext x
    rw [DeltaG_eq_DeltaC_of_attains hγ ((integral_indicator_one hA).trans hGA)
      (hGA ▸ attainsBounds_indicator_upper G hA hup)]
  rw [this]
  linarith [Phi_le_U (F := F) (G := G) hβ hb Cs]

/-! ### Distribution of `S` without atoms -/

lemma real_le_eq_lt (hS : ∀ τ, F {x | s G x = τ} = 0) (τ : ℝ) :
    F.real {x | τ ≤ s G x} = F.real {x | τ < s G x} := by
  have h1 : {x | τ ≤ s G x} = {x | τ < s G x} ∪ {x | s G x = τ} := by
    ext x; simp only [mem_setOf_eq, mem_union]; constructor
    · intro h; rcases h.lt_or_eq with h | h
      · left; exact h
      · right; exact h.symm
    · rintro (h | h); exacts [h.le, h.symm.le]
  have h2 : F.real {x | s G x = τ} = 0 := by simp [measureReal_def, hS τ]
  have := measureReal_union_le (μ := F) {x | τ < s G x} {x | s G x = τ}
  have := measureReal_mono (μ := F) (show {x | τ < s G x} ⊆ {x | τ ≤ s G x} from
    fun x (hx : τ < s G x) => show τ ≤ s G x from le_of_lt hx)
  rw [h1] at *; linarith

lemma real_le_eq_lt' (hS : ∀ τ, F {x | s G x = τ} = 0) (τ : ℝ) :
    F.real {x | s G x ≤ τ} = F.real {x | s G x < τ} := by
  have h1 : {x | s G x ≤ τ} = {x | s G x < τ} ∪ {x | s G x = τ} := by
    ext x; simp only [mem_setOf_eq, mem_union]; constructor
    · intro h; rcases h.lt_or_eq with h | h
      · left; exact h
      · right; exact h
    · rintro (h | h); exacts [h.le, h.le]
  have h2 : F.real {x | s G x = τ} = 0 := by simp [measureReal_def, hS τ]
  have := measureReal_union_le (μ := F) {x | s G x < τ} {x | s G x = τ}
  have := measureReal_mono (μ := F) (show {x | s G x < τ} ⊆ {x | s G x ≤ τ} from
    fun x (hx : s G x < τ) => show s G x ≤ τ from le_of_lt hx)
  rw [h1] at *; linarith

/-- **Corollary `cor:continuous`, the root.** If `G` has no atoms and the distribution of `S`
has no atoms either, every minimiser `C*` of `U` on `[0,1]` is positive and is a root of
`(b+2) Pr(S > (b+2)C/2) = b Pr(S < C/2)`. -/
theorem cor_root (hG : ∀ y, G {y} = 0) (hS : ∀ τ, F {x | s G x = τ} = 0) (hb : 0 < b)
    {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1) (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    0 < Cs ∧ (b + 2) * F.real {x | (b + 2) * Cs / 2 < s G x} =
      b * F.real {x | s G x < Cs / 2} := by
  have hmin' := (isMinOn_U_iff_Ucor hG hb hCs).1 hmin
  have hpos : 0 < Cs := by
    rcases hCs.1.eq_or_lt with h | h
    · exfalso
      subst h
      have hr := nonneg_of_isMinOn_right hmin' hCs zero_lt_one
        (Ucor_hasDerivWithinAt_right (F := F) hb 0)
      have e1 : {x | (b + 2) * 0 / 2 < s G x} = {x | s G x ≤ 0}ᶜ := by
        ext x; simp
      have e2 : F.real {x | s G x ≤ 0} = 0 := by
        rw [real_le_eq_lt' hS]
        have : {x | s G x < 0} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
          exact s_nonneg x
        rw [this]; simp
      rw [e1, probReal_compl_eq_one_sub (measurableSet_le measurable_s measurable_const), e2]
        at hr
      simp only [zero_div] at hr
      rw [e2] at hr
      linarith
    · exact h
  refine ⟨hpos, ?_⟩
  have hl := nonpos_of_isMinOn_left hmin' hCs hpos (Ucor_hasDerivWithinAt_left (F := F) hb Cs)
  rw [real_le_eq_lt hS] at hl
  rcases hCs.2.lt_or_eq with h1 | h1
  · have hr := nonneg_of_isMinOn_right hmin' hCs h1 (Ucor_hasDerivWithinAt_right (F := F) hb Cs)
    rw [real_le_eq_lt' hS] at hr
    linarith
  · subst h1
    have e : {x | (b + 2) * 1 / 2 < s G x} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [s_le_one (G := G) x]
    rw [e] at hl ⊢
    simp only [measureReal_empty, mul_zero, zero_add] at hl ⊢
    have := measureReal_nonneg (μ := F) (s := {x | s G x < 1 / 2})
    nlinarith

/-! ### The equilibrium in pure strategies -/

lemma integral_bet_lam (hb : 0 < b) {Cs : ℝ} (hC : 0 < Cs) {l : ℝ → ℝ}
    (h1 : ∀ x, (b + 2) * Cs / 2 < s G x → l x = -(b + 2))
    (h2 : ∀ x, s G x < Cs / 2 → l x = b) :
    ∫ x, ({x | (b + 2) * Cs / 2 < s G x} ∪ {x | s G x < Cs / 2}).indicator 1 x * l x ∂F =
      -(b + 2) * F.real {x | (b + 2) * Cs / 2 < s G x} + b * F.real {x | s G x < Cs / 2} := by
  have m1 : MeasurableSet {x | (b + 2) * Cs / 2 < s G x} :=
    measurableSet_lt measurable_const measurable_s
  have m2 : MeasurableSet {x | s G x < Cs / 2} := measurableSet_lt measurable_s measurable_const
  have hfun : (fun x => ({x | (b + 2) * Cs / 2 < s G x} ∪ {x | s G x < Cs / 2}).indicator 1 x
      * l x) = fun x => -(b + 2) * {x | (b + 2) * Cs / 2 < s G x}.indicator 1 x +
        b * {x | s G x < Cs / 2}.indicator 1 x := by
    funext x
    simp only [indicator, mem_union, mem_setOf_eq, Pi.one_apply]
    by_cases a1 : (b + 2) * Cs / 2 < s G x
    · have a2 : ¬ s G x < Cs / 2 := by intro h; nlinarith
      simp [a1, a2, h1 x a1]
    · by_cases a2 : s G x < Cs / 2
      · simp [a1, a2, h2 x a2]
      · simp [a1, a2]
  rw [hfun, integral_add, integral_const_mul, integral_const_mul, integral_indicator_one m1,
    integral_indicator_one m2]
  · exact ((integrable_const (1 : ℝ)).indicator m1).const_mul _
  · exact ((integrable_const (1 : ℝ)).indicator m2).const_mul _

/-- **Corollary `cor:continuous`, the equilibrium.** If neither `G` nor the distribution of `S`
has atoms and `C*` minimises `U` on `[0,1]`, the first player's strategy that bets exactly with
the hands `x` with `s(x) > (b+2)C*/2` (bluffs) or `s(x) < C*/2`, and the second player's strategy
that calls exactly with the hands `y` with `G((y,∞)) < C*`, are optimal: the first guarantees and
the second concedes `V = W₀ + U(C*)`; they form an equilibrium in pure strategies. -/
theorem cor_equilibrium (hG : ∀ y, G {y} = 0) (hS : ∀ τ, F {x | s G x = τ} = 0) (hb : 0 < b)
    {Cs : ℝ} (hCs : Cs ∈ Icc (0 : ℝ) 1) (hmin : IsMinOn (U F G b) (Icc 0 1) Cs) :
    Guarantees F G b (({x | (b + 2) * Cs / 2 < s G x} ∪ {x | s G x < Cs / 2}).indicator 1)
      (W0 F G + U F G b Cs) ∧
    Concedes F G b ({y | s G y < Cs}.indicator 1) (W0 F G + U F G b Cs) := by
  obtain ⟨hpos, hroot⟩ := cor_root hG hS hb hCs hmin
  refine ⟨?_, cor_calls hG hb hCs⟩
  set B := {x | (b + 2) * Cs / 2 < s G x} ∪ {x | s G x < Cs / 2}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_s).union
    (measurableSet_lt measurable_s measurable_const)
  have hβ := isStrategy_indicator hB
  rw [guarantees_iff hb hCs hmin hβ]
  have hD : ∀ x, DeltaC G b Cs x =
      if Cs ≤ s G x then 2 * s G x - (b + 2) * Cs else b * (Cs - 2 * s G x) := by
    intro x
    unfold DeltaC m
    rw [e_eq_zero hG x]
    simp only [add_zero]
    split_ifs <;> first | rfl | (exfalso; linarith)
  have hlR : ∀ x, lamR G b Cs x = if Cs < s G x then -(b + 2) else b := by
    intro x; unfold lamR; rw [e_eq_zero hG x]; simp only [add_zero]
    split_ifs <;> first | rfl | (exfalso; linarith)
  have hlL : ∀ x, lamL G b Cs x = if Cs ≤ s G x then -(b + 2) else b := by
    intro x; unfold lamL; rw [e_eq_zero hG x]; simp only [add_zero]
    split_ifs <;> first | rfl | (exfalso; linarith)
  have hint : ∀ l : ℝ → ℝ, (∀ x, (b + 2) * Cs / 2 < s G x → l x = -(b + 2)) →
      (∀ x, s G x < Cs / 2 → l x = b) → ∫ x, B.indicator 1 x * l x ∂F = 0 := by
    intro l h1 h2
    rw [integral_bet_lam hb hpos h1 h2]; linarith
  refine ⟨ae_of_all _ fun x hx => ?_, ae_of_all _ fun x hx => ?_, fun _ => (hint _ ?_ ?_).le,
    fun _ => (hint _ ?_ ?_).ge⟩
  · rw [hD] at hx
    have : x ∈ B := by
      split_ifs at hx with h
      · left; show (b + 2) * Cs / 2 < s G x; linarith
      · right; show s G x < Cs / 2; nlinarith
    simp [indicator_of_mem this]
  · rw [hD] at hx
    have : x ∉ B := by
      rintro (h | h)
      · have h' : (b + 2) * Cs / 2 < s G x := h
        split_ifs at hx with h2
        · linarith
        · nlinarith
      · have h' : s G x < Cs / 2 := h
        split_ifs at hx with h2
        · linarith
        · nlinarith
    simp [indicator_of_notMem this]
  · intro x hx; rw [hlL, if_pos (by nlinarith)]
  · intro x hx; rw [hlL, if_neg (by linarith)]
  · intro x hx; rw [hlR, if_pos (by nlinarith)]
  · intro x hx; rw [hlR, if_neg (by linarith)]

/-! ### Identically distributed hands: von Neumann's solution -/

lemma real_lt_s (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G.real {y | t < s G y} = 1 - t := by
  have : {y | t < s G y} = {y | s G y ≤ t}ᶜ := by ext y; simp
  rw [this, probReal_compl_eq_one_sub (measurableSet_le measurable_s measurable_const),
    real_s_le hG ht0 ht1]

lemma real_le_s (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G.real {y | t ≤ s G y} = 1 - t := by
  have : {y | t ≤ s G y} = {y | s G y < t}ᶜ := by ext y; simp
  rw [this, probReal_compl_eq_one_sub (measurableSet_lt measurable_s measurable_const),
    real_s_lt hG ht0 ht1]

/-- **Corollary `cor:continuous`, `F = G`.** If both hands have the same distribution `G`
without atoms, then `S` is uniform,
`C* = 2(b+2)/((b+1)(b+4))` is the unique minimiser of `U` on `[0,1]`, the first player bluffs
with probability `b/((b+1)(b+4))` (the hands with `s > (b+2)C*/2`) and bets for value with
probability `(b+2)/((b+1)(b+4))` (the hands with `s < C*/2`), and the second player calls with
probability `C*` (the hands with `s < C*`), as in von Neumann's model. -/
theorem cor_vonNeumann (hG : ∀ y, G {y} = 0) (hb : 0 < b) :
    let C0 := 2 * (b + 2) / ((b + 1) * (b + 4))
    C0 ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (U G G b) (Icc 0 1) C0 ∧
    (∀ C ∈ Icc (0 : ℝ) 1, IsMinOn (U G G b) (Icc 0 1) C → C = C0) ∧
    G.real {x | (b + 2) * C0 / 2 < s G x} = b / ((b + 1) * (b + 4)) ∧
    G.real {x | s G x < C0 / 2} = (b + 2) / ((b + 1) * (b + 4)) ∧
    G.real {y | s G y < C0} = C0 := by
  intro C0
  have hd : 0 < (b + 1) * (b + 4) := by positivity
  have hC0pos : 0 < C0 := by positivity
  have hC0lt : C0 < 1 := by rw [div_lt_one hd]; nlinarith
  have haC0pos : 0 < (b + 2) * C0 / 2 := by positivity
  have haC0lt : (b + 2) * C0 / 2 < 1 := by
    show (b + 2) * (2 * (b + 2) / ((b + 1) * (b + 4))) / 2 < 1
    rw [mul_div_assoc', div_div, div_lt_one (by positivity)]; nlinarith
  have hkey : (b + 2) * (1 - (b + 2) * C0 / 2) = b * (C0 / 2) := by
    show (b + 2) * (1 - (b + 2) * (2 * (b + 2) / ((b + 1) * (b + 4))) / 2) =
      b * (2 * (b + 2) / ((b + 1) * (b + 4)) / 2)
    field_simp; ring
  have hC0I : C0 ∈ Icc (0 : ℝ) 1 := ⟨hC0pos.le, hC0lt.le⟩
  refine ⟨hC0I, ?_, ?_, ?_, ?_, real_s_lt hG hC0pos hC0lt⟩
  · rw [cor_minimiser_iff hG hb hC0pos hC0lt, real_lt_s hG haC0pos haC0lt,
      real_s_le hG (by positivity) (by linarith), real_s_lt hG (by positivity) (by linarith),
      real_le_s hG haC0pos haC0lt]
    constructor <;> linarith
  · intro C hC hmin
    have hmin' := (isMinOn_U_iff_Ucor hG hb hC).1 hmin
    have hpos : 0 < C := by
      rcases hC.1.eq_or_lt with h | h
      · exfalso; subst h
        have hr := nonneg_of_isMinOn_right hmin' hC zero_lt_one
          (Ucor_hasDerivWithinAt_right (F := G) hb 0)
        have m1 : G.real {x | (1 : ℝ) / 4 < s G x} ≤ G.real {x | (b + 2) * 0 / 2 < s G x} :=
          measureReal_mono fun x (hx : 1 / 4 < s G x) => show (b + 2) * 0 / 2 < s G x by linarith
        have m2 : G.real {x | s G x ≤ 0 / 2} ≤ G.real {x | s G x ≤ (1 : ℝ) / 4} :=
          measureReal_mono fun x (hx : s G x ≤ 0 / 2) => show s G x ≤ 1 / 4 by linarith
        rw [real_lt_s hG (t := 1 / 4) (by norm_num) (by norm_num)] at m1
        rw [real_s_le hG (t := 1 / 4) (by norm_num) (by norm_num)] at m2
        nlinarith
      · exact h
    have hlt : C < 1 := by
      rcases hC.2.lt_or_eq with h | h
      · exact h
      · exfalso; subst h
        have hl := nonpos_of_isMinOn_left hmin' hC one_pos
          (Ucor_hasDerivWithinAt_left (F := G) hb 1)
        have e : {x | (b + 2) * 1 / 2 ≤ s G x} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
          linarith [s_le_one (G := G) x]
        rw [e, real_s_lt hG (by norm_num) (by norm_num)] at hl
        simp only [measureReal_empty, mul_zero, zero_add] at hl
        linarith
    obtain ⟨h1, h2⟩ := (cor_minimiser_iff hG hb hpos hlt).1 hmin
    rw [real_s_le hG (by positivity) (by linarith)] at h1
    rw [real_s_lt hG (by positivity) (by linarith)] at h2
    rcases lt_or_ge ((b + 2) * C / 2) 1 with ha | ha
    · rw [real_lt_s hG (by positivity) ha] at h1
      rw [real_le_s hG (by positivity) ha] at h2
      have heq : C * ((b + 1) * (b + 4)) = 2 * (b + 2) := by nlinarith
      show C = 2 * (b + 2) / ((b + 1) * (b + 4))
      rw [eq_div_iff hd.ne']; exact heq
    · exfalso
      have m : G.real {x | (b + 2) * C / 2 ≤ s G x} ≤ G.real {x | 1 ≤ s G x} :=
        measureReal_mono fun x (hx : (b + 2) * C / 2 ≤ s G x) => show 1 ≤ s G x by linarith
      have e : G.real {x | 1 ≤ s G x} = 0 := by
        have : {x | 1 ≤ s G x} = {x | s G x < 1}ᶜ := by ext x; simp
        rw [this, probReal_compl_eq_one_sub (measurableSet_lt measurable_s measurable_const),
          real_s_lt_one hG]; ring
      nlinarith
  · rw [real_lt_s hG haC0pos haC0lt]
    show 1 - (b + 2) * (2 * (b + 2) / ((b + 1) * (b + 4))) / 2 = b / ((b + 1) * (b + 4))
    field_simp; ring
  · rw [real_s_lt hG (by positivity) (by linarith)]
    show 2 * (b + 2) / ((b + 1) * (b + 4)) / 2 = (b + 2) / ((b + 1) * (b + 4))
    field_simp

/-! ### The value of von Neumann's model -/

lemma real_s_le' (hG : ∀ y, G {y} = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.real {y | s G y ≤ t} = t := by
  rcases ht1.lt_or_eq with ht1 | ht1
  · rcases ht0.lt_or_eq with ht0 | ht0
    · exact real_s_le hG ht0 ht1
    · subst ht0
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hcon; push_neg at hcon
      set p := G.real {y | s G y ≤ 0}
      have hε : 0 < min (p / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      have h1 : p ≤ G.real {y | s G y ≤ min (p / 2) (1 / 2)} :=
        measureReal_mono fun y (hy : s G y ≤ 0) => show s G y ≤ min (p / 2) (1 / 2) by linarith
      rw [real_s_le hG hε (lt_of_le_of_lt (min_le_right _ _) (by norm_num))] at h1
      linarith [min_le_left (p / 2) (1 / 2)]
  · subst ht1
    have : {y | s G y ≤ 1} = univ := by ext y; simp [s_le_one]
    rw [this]; simp

/-- If `G` has no atoms, `S = s(Y)` with `Y ~ G` is uniform on `[0,1]`. -/
lemma map_s (hG : ∀ y, G {y} = 0) : G.map (s G) = volume.restrict (Icc 0 1) := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply measurable_s measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have e1 : s G ⁻¹' Iic a = ∅ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [s_nonneg (G := G) y]
    have e2 : Iic a ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h1; linarith [h1.1, h1.2.1]
    rw [e1, e2]; simp
  rcases le_or_gt a 1 with ha1 | ha1
  · have e2 : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [e2, Real.volume_Icc, sub_zero, ← ofReal_measureReal]
    congr 1
    exact real_s_le' hG ha ha1
  · have e1 : s G ⁻¹' Iic a = univ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      linarith [s_le_one (G := G) y]
    have e2 : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨by linarith [h.2], h⟩
    rw [e1, e2, Real.volume_Icc]; simp

lemma integral_comp_s (hG : ∀ y, G {y} = 0) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x, h (s G x) ∂G = ∫ u in (0 : ℝ)..1, h u := by
  rw [← integral_map measurable_s.aemeasurable hh.aestronglyMeasurable, map_s hG,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma interval_pos1 {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 2) :
    ∫ u in (0 : ℝ)..1, max (2 * u - k) 0 = (1 - k / 2) ^ 2 := by
  have hc : Continuous fun u : ℝ => max (2 * u - k) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := k / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ u in (0 : ℝ)..k / 2, max (2 * u - k) 0 = ∫ u in (0 : ℝ)..k / 2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_right (by linarith [hu.2])]
  have e2 : ∫ u in k / 2..1, max (2 * u - k) 0 = ∫ u in k / 2..1, (2 * u - k) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_left (by linarith [hu.1])]
  rw [e1, e2, intervalIntegral.integral_sub (f := fun u : ℝ => 2 * u)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp; ring

lemma interval_pos2 {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 2) :
    ∫ u in (0 : ℝ)..1, max (C - 2 * u) 0 = C ^ 2 / 4 := by
  have hc : Continuous fun u : ℝ => max (C - 2 * u) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := C / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ u in (0 : ℝ)..C / 2, max (C - 2 * u) 0 = ∫ u in (0 : ℝ)..C / 2, (C - 2 * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_left (by linarith [hu.2])]
  have e2 : ∫ u in C / 2..1, max (C - 2 * u) 0 = ∫ u in C / 2..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_right (by linarith [hu.1])]
  rw [e1, e2, intervalIntegral.integral_sub (g := fun u : ℝ => 2 * u) intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp; ring

lemma sgn_neg (t : ℝ) : sgn (-t) = -sgn t := by
  unfold sgn
  rcases lt_trichotomy t 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith), if_pos h]; ring
  · subst h; simp
  · rw [if_neg (by linarith), if_pos (by linarith), if_pos h]

/-- With identically distributed hands, `W₀ = 0`. -/
lemma W0_self : W0 G G = 0 := by
  have h := integral_prod_swap (μ := G) (ν := G) (fun p : ℝ × ℝ => sgn (p.1 - p.2))
  have h2 : (fun z : ℝ × ℝ => sgn (z.swap.1 - z.swap.2)) = fun z => -sgn (z.1 - z.2) := by
    funext z; simp only [Prod.fst_swap, Prod.snd_swap]; rw [← sgn_neg]; ring_nf
  rw [h2, integral_neg] at h
  unfold W0; linarith

/-- **Corollary `cor:continuous`, the value for `F = G`.** If both hands have the same
distribution without atoms, the value is von Neumann's `b/((b+1)(b+4))`. -/
theorem cor_vonNeumann_value (hG : ∀ y, G {y} = 0) (hb : 0 < b) :
    W0 G G = 0 ∧
    W0 G G + U G G b (2 * (b + 2) / ((b + 1) * (b + 4))) = b / ((b + 1) * (b + 4)) := by
  refine ⟨W0_self, ?_⟩
  set C0 := 2 * (b + 2) / ((b + 1) * (b + 4)) with hC0
  have hd : 0 < (b + 1) * (b + 4) := by positivity
  have hC0pos : 0 < C0 := by positivity
  have hC0lt : C0 < 1 := by rw [hC0, div_lt_one hd]; nlinarith
  have hk : (b + 2) * C0 ≤ 2 := by
    rw [hC0, mul_div_assoc', div_le_iff₀ hd]; nlinarith
  rw [W0_self, zero_add, U_eq_Ucor hG hb hC0pos.le]
  unfold Ucor
  rw [integral_comp_s hG (h := fun u => max (2 * u - (b + 2) * C0) 0 + b * max (C0 - 2 * u) 0)
    (by fun_prop)]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun u : ℝ =>
      max (2 * u - (b + 2) * C0) 0).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => b * max (C0 - 2 * u) 0).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, interval_pos1 (by positivity) hk,
    interval_pos2 hC0pos.le (by linarith)]
  rw [hC0]; field_simp; ring

end VNGeneral.LawsCor
