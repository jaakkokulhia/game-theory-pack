import Mathlib

/-!
# Generalised von Neumann poker: independent hands with arbitrary distributions

Section 2 (Lemma `lem:comparisons`) and the first part of Section 4 of the paper
"Von Neumann Poker with Arbitrary Hands, Decks, Bets and Dependence".

The hands `X ~ F` and `Y ~ G` are independent, `F` and `G` are arbitrary probability measures on
`ℝ` (atoms and ties allowed), the bet is `b > 0`, and strategies are measurable functions
`β, γ : ℝ → [0,1]`.  The payoff `W β γ` is the integral over `F ⊗ G` of the first player's
winnings: `sgn (x - y)` after a check, `1` after a bet and a fold, `(1 + b) sgn (x - y)` after a
bet and a call.
-/

open MeasureTheory Set Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.Laws

/-- The sign function. -/
def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

/-- The first player's expected winnings with the hands `x`, `y`, when the first player bets with
probability `β` and the second player calls a bet with probability `γ`. -/
def payoff (b x y β γ : ℝ) : ℝ :=
  (1 - β) * sgn (x - y) + β * ((1 - γ) * 1 + γ * ((1 + b) * sgn (x - y)))

/-- A strategy: a measurable function with values in `[0,1]`. -/
def IsStrategy (σ : ℝ → ℝ) : Prop := Measurable σ ∧ ∀ x, σ x ∈ Icc (0 : ℝ) 1

section Defs

variable (F G : Measure ℝ) (b : ℝ)

/-- The first player's expected winnings `W(β, γ)`. -/
def W (β γ : ℝ → ℝ) : ℝ := ∫ p, payoff b p.1 p.2 (β p.1) (γ p.2) ∂(F.prod G)

/-- `W₀ = E sgn (X - Y)`, the first player's winnings if the first player never bets. -/
def W0 : ℝ := ∫ p, sgn (p.1 - p.2) ∂(F.prod G)

/-- `s(x) = G((x, ∞))`. -/
def s (x : ℝ) : ℝ := G.real (Ioi x)

/-- `e(x) = G({x})`. -/
def e (x : ℝ) : ℝ := G.real {x}

/-- `m(x) = 2 s(x) + e(x)`. -/
def m (x : ℝ) : ℝ := 2 * s G x + e G x

/-- `B(A) = ∫_A β dF`. -/
def Bm (β : ℝ → ℝ) (A : Set ℝ) : ℝ := ∫ x in A, β x ∂F

/-- `Γ(A) = ∫_A γ dG`. -/
def Gm (γ : ℝ → ℝ) (A : Set ℝ) : ℝ := ∫ y in A, γ y ∂G

/-- `Δ_γ(x)`, the gain of betting over checking with the hand `x` against `γ`. -/
def DeltaG (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  m G x + b * Gm G γ (Iio x) - Gm G γ {x} - (b + 2) * Gm G γ (Ioi x)

/-- `z_β(y)`, the gain of calling over folding with the hand `y` against `β`. -/
def z (β : ℝ → ℝ) (y : ℝ) : ℝ :=
  b * Bm F β (Ioi y) - (b + 2) * Bm F β (Iio y) - Bm F β {y}

end Defs

/-! ### Basic facts -/

lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  refine Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma abs_sgn_le (t : ℝ) : |sgn t| ≤ 1 := by
  unfold sgn; split_ifs <;> simp

lemma sgn_cases (x y : ℝ) :
    (y < x ∧ sgn (x - y) = 1) ∨ (x = y ∧ sgn (x - y) = 0) ∨ (x < y ∧ sgn (x - y) = -1) := by
  unfold sgn
  rcases lt_trichotomy x y with h | h | h
  · right; right; refine ⟨h, ?_⟩; rw [if_neg (by linarith), if_pos (by linarith)]
  · right; left; subst h; simp
  · left; refine ⟨h, ?_⟩; rw [if_pos (by linarith)]

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using h x)

lemma IsStrategy.abs_le {σ : ℝ → ℝ} (h : IsStrategy σ) (x : ℝ) : |σ x| ≤ 1 := by
  have := h.2 x; rw [_root_.abs_le]; constructor <;> linarith [this.1, this.2]

lemma IsStrategy.integrable {σ : ℝ → ℝ} (h : IsStrategy σ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable σ μ := integrable_of_bdd h.1 1 h.abs_le

/-- `∫ (A.indicator σ) = ∫_A σ` as used for `B` and `Γ`. -/
lemma split_three (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : Integrable σ μ) (x : ℝ) :
    (∫ y in Iio x, σ y ∂μ) + (∫ y in ({x} : Set ℝ), σ y ∂μ) + (∫ y in Ioi x, σ y ∂μ) =
      ∫ y, σ y ∂μ := by
  have h1 : (∫ y in Iio x, σ y ∂μ) + (∫ y in ({x} : Set ℝ), σ y ∂μ) = ∫ y in Iic x, σ y ∂μ := by
    rw [← Iio_union_right, setIntegral_union (by simp) (measurableSet_singleton x)
      hσ.integrableOn hσ.integrableOn]
  rw [h1, ← integral_add_compl measurableSet_Iic hσ, compl_Iic]

lemma split_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : Integrable σ μ) (x : ℝ) :
    (∫ y in Ici x, σ y ∂μ) = (∫ y in ({x} : Set ℝ), σ y ∂μ) + (∫ y in Ioi x, σ y ∂μ) := by
  rw [← insert_Ioi, ← singleton_union, setIntegral_union (by simp) measurableSet_Ioi
      hσ.integrableOn hσ.integrableOn]

lemma real_split_three (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    μ.real (Iio x) + μ.real {x} + μ.real (Ioi x) = μ.real univ := by
  have := split_three μ (integrable_const (1 : ℝ)) x
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
  exact this

lemma real_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    μ.real (Ici x) = μ.real {x} + μ.real (Ioi x) := by
  have := split_Ici μ (integrable_const (1 : ℝ)) x
  simp only [setIntegral_const, smul_eq_mul, mul_one] at this
  exact this

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {b : ℝ}

lemma s_nonneg (x : ℝ) : 0 ≤ s G x := measureReal_nonneg
lemma e_nonneg (x : ℝ) : 0 ≤ e G x := measureReal_nonneg

lemma s_add_e_le (x : ℝ) : s G x + e G x ≤ 1 := by
  have := real_split_three G x
  simp only [probReal_univ] at this
  unfold s e; linarith [measureReal_nonneg (μ := G) (s := Iio x)]

lemma antitone_s : Antitone (s G) := fun x y h => by
  unfold s; exact measureReal_mono (Ioi_subset_Ioi h)

/-- `m(x) = 1 - G((-∞, x)) + G((x, ∞))`, which shows that `m` is measurable. -/
lemma m_eq (x : ℝ) : m G x = 1 - G.real (Iio x) + s G x := by
  have := real_split_three G x
  simp only [probReal_univ] at this
  unfold m e s; linarith

lemma measurable_s : Measurable (s G) := antitone_s.measurable

lemma measurable_m : Measurable (m G) := by
  have hm : Monotone fun x => G.real (Iio x) := fun x y h => measureReal_mono (Iio_subset_Iio h)
  have : m G = fun x => 1 - G.real (Iio x) + s G x := funext m_eq
  rw [this]; exact (measurable_const.sub hm.measurable).add measurable_s

lemma m_nonneg (x : ℝ) : 0 ≤ m G x := by
  unfold m; linarith [s_nonneg (G := G) x, e_nonneg (G := G) x]

lemma m_le (x : ℝ) : m G x ≤ 2 := by
  unfold m; linarith [s_nonneg (G := G) x, e_nonneg (G := G) x, s_add_e_le (G := G) x]

/-! ### Lemma `lem:comparisons` -/

/-- The payoff decomposes as chec((1 + b) * sgn (p.1 - p.2) - 1)ayoff plus the two gains. -/
lemma payoff_eq (x y β γ : ℝ) :
    payoff b x y β γ = sgn (x - y) + β * (1 - sgn (x - y)) +
      β * γ * ((1 + b) * sgn (x - y) - 1) := by
  unfold payoff; ring

/-- Pointwise form of the showdown term. -/
lemma one_sub_sgn (x y : ℝ) :
    1 - sgn (x - y) = 2 * (Ioi x).indicator 1 y + ({x} : Set ℝ).indicator 1 y := by
  rcases sgn_cases x y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h', indicator_of_notMem (by simp; linarith), indicator_of_notMem (by simp; linarith)]
    simp
  · subst h; rw [h', indicator_of_notMem (by simp), indicator_of_mem (by simp)]; simp
  · rw [h', indicator_of_mem (by simpa using h), indicator_of_notMem (by simp; linarith)]
    simp; norm_num

/-- Pointwise form of the call term, integrated in `y`. -/
lemma call_term_y (γ : ℝ → ℝ) (x y : ℝ) :
    γ y * ((1 + b) * sgn (x - y) - 1) =
      b * (Iio x).indicator γ y - ({x} : Set ℝ).indicator γ y - (b + 2) * (Ioi x).indicator γ y := by
  rcases sgn_cases x y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h', indicator_of_mem (by simpa using h), indicator_of_notMem (by simp; linarith),
      indicator_of_notMem (by simp; linarith)]; ring
  · subst h; rw [h', indicator_of_notMem (by simp), indicator_of_mem (by simp),
      indicator_of_notMem (by simp)]; ring
  · rw [h', indicator_of_notMem (by simp; linarith), indicator_of_notMem (by simp; linarith),
      indicator_of_mem (by simpa using h)]; ring

/-- Pointwise form of the call term, integrated in `x`. -/
lemma call_term_x (β : ℝ → ℝ) (x y : ℝ) :
    β x * ((1 + b) * sgn (x - y) - 1) =
      b * (Ioi y).indicator β x - (b + 2) * (Iio y).indicator β x - ({y} : Set ℝ).indicator β x := by
  rcases sgn_cases x y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h', indicator_of_mem (by simpa using h), indicator_of_notMem (by simp; linarith),
      indicator_of_notMem (by simp; linarith)]; ring
  · subst h; rw [h', indicator_of_notMem (by simp), indicator_of_notMem (by simp),
      indicator_of_mem (by simp)]; ring
  · rw [h', indicator_of_notMem (by simp; linarith), indicator_of_mem (by simpa using h),
      indicator_of_notMem (by simp; linarith)]; ring

lemma integral_one_sub_sgn (x : ℝ) : ∫ y, (1 - sgn (x - y)) ∂G = m G x := by
  simp_rw [one_sub_sgn x]
  rw [integral_add, integral_const_mul, integral_indicator_one measurableSet_Ioi,
    integral_indicator_one (measurableSet_singleton x)]
  · rfl
  · exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul 2
  · exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)

lemma integral_call_y {γ : ℝ → ℝ} (hγ : IsStrategy γ) (x : ℝ) :
    ∫ y, γ y * ((1 + b) * sgn (x - y) - 1) ∂G =
      b * Gm G γ (Iio x) - Gm G γ {x} - (b + 2) * Gm G γ (Ioi x) := by
  have hi := hγ.integrable G
  simp_rw [call_term_y (b := b) γ x]
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Iio, integral_indicator (measurableSet_singleton x),
    integral_indicator measurableSet_Ioi]
  · rfl
  · exact (hi.indicator measurableSet_Iio).const_mul b
  · exact hi.indicator (measurableSet_singleton x)
  · exact ((hi.indicator measurableSet_Iio).const_mul b).sub
      (hi.indicator (measurableSet_singleton x))
  · exact (hi.indicator measurableSet_Ioi).const_mul _

lemma integral_call_x {β : ℝ → ℝ} (hβ : IsStrategy β) (y : ℝ) :
    ∫ x, β x * ((1 + b) * sgn (x - y) - 1) ∂F = z F b β y := by
  have hi := hβ.integrable F
  simp_rw [call_term_x (b := b) β _ y]
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Iio, integral_indicator (measurableSet_singleton y),
    integral_indicator measurableSet_Ioi]
  · rfl
  · exact (hi.indicator measurableSet_Ioi).const_mul b
  · exact (hi.indicator measurableSet_Iio).const_mul _
  · exact ((hi.indicator measurableSet_Ioi).const_mul b).sub
      ((hi.indicator measurableSet_Iio).const_mul _)
  · exact hi.indicator (measurableSet_singleton y)

/-- `Γ` of a lower ray is monotone, of an upper ray antitone. -/
lemma monotone_Gm_Iio (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : IsStrategy σ) :
    Monotone fun x => ∫ y in Iio x, σ y ∂μ := fun _ _ h =>
  setIntegral_mono_set (hσ.integrable μ).integrableOn
    (ae_of_all _ fun y => (hσ.2 y).1) (ae_of_all _ (Iio_subset_Iio h))

lemma antitone_Gm_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : IsStrategy σ) :
    Antitone fun x => ∫ y in Ioi x, σ y ∂μ := fun _ _ h =>
  setIntegral_mono_set (hσ.integrable μ).integrableOn
    (ae_of_all _ fun y => (hσ.2 y).1) (ae_of_all _ (Ioi_subset_Ioi h))

lemma antitone_Gm_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : IsStrategy σ) :
    Antitone fun x => ∫ y in Ici x, σ y ∂μ := fun _ _ h =>
  setIntegral_mono_set (hσ.integrable μ).integrableOn
    (ae_of_all _ fun y => (hσ.2 y).1) (ae_of_all _ (Ici_subset_Ici.2 h))

lemma monotone_Gm_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : IsStrategy σ) :
    Monotone fun x => ∫ y in Iic x, σ y ∂μ := fun _ _ h =>
  setIntegral_mono_set (hσ.integrable μ).integrableOn
    (ae_of_all _ fun y => (hσ.2 y).1) (ae_of_all _ (Iic_subset_Iic.2 h))

lemma measurable_Gm_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ}
    (hσ : IsStrategy σ) : Measurable fun x => ∫ y in ({x} : Set ℝ), σ y ∂μ := by
  have : (fun x => ∫ y in ({x} : Set ℝ), σ y ∂μ) =
      fun x => (∫ y, σ y ∂μ) - (∫ y in Iio x, σ y ∂μ) - (∫ y in Ioi x, σ y ∂μ) := by
    funext x; have := split_three μ (hσ.integrable μ) x; linarith
  rw [this]
  exact (measurable_const.sub (monotone_Gm_Iio μ hσ).measurable).sub
    (antitone_Gm_Ioi μ hσ).measurable

lemma setIntegral_strategy_mem (μ : Measure ℝ) [IsFiniteMeasure μ] {σ : ℝ → ℝ}
    (hσ : IsStrategy σ) (A : Set ℝ) : 0 ≤ ∫ y in A, σ y ∂μ ∧ ∫ y in A, σ y ∂μ ≤ μ.real A := by
  constructor
  · exact setIntegral_nonneg_of_ae (ae_of_all _ fun y => (hσ.2 y).1)
  · have := setIntegral_mono (s := A) (hσ.integrable μ).integrableOn
      (integrable_const (1 : ℝ)).integrableOn (fun y => (hσ.2 y).2)
    simpa [setIntegral_const] using this

lemma measurable_DeltaG {γ : ℝ → ℝ} (hγ : IsStrategy γ) : Measurable (DeltaG G b γ) := by
  unfold DeltaG Gm
  exact ((measurable_m.add (measurable_const.mul (monotone_Gm_Iio G hγ).measurable)).sub
    (measurable_Gm_singleton G hγ)).sub (measurable_const.mul (antitone_Gm_Ioi G hγ).measurable)

/-- **Lemma `lem:comparisons`(a).** Against `γ`, betting rather than checking with the hand `x`
changes the first player's expected winnings by `Δ_γ(x)`. -/
theorem comparisons_a {γ : ℝ → ℝ} (hγ : IsStrategy γ) (x : ℝ) :
    ∫ y, (payoff b x y 1 (γ y) - payoff b x y 0 (γ y)) ∂G = DeltaG G b γ x := by
  have h : ∀ y, payoff b x y 1 (γ y) - payoff b x y 0 (γ y) =
      (1 - sgn (x - y)) + γ y * ((1 + b) * sgn (x - y) - 1) := fun y => by
    simp only [payoff_eq]; ring
  simp_rw [h]
  rw [integral_add, integral_one_sub_sgn, integral_call_y hγ]
  · unfold DeltaG; ring
  · exact integrable_of_bdd (measurable_const.sub (measurable_sgn.comp
      (measurable_const.sub measurable_id))) 2 fun y => by
        have := abs_sgn_le (x - y); rw [_root_.abs_le] at this ⊢; constructor <;> linarith
  · refine integrable_of_bdd (hγ.1.mul (measurable_const.mul (measurable_sgn.comp
      (measurable_const.sub measurable_id)) |>.sub measurable_const)) (|1 + b| + 1) fun y => ?_
    rw [abs_mul]
    have h1 := hγ.abs_le y
    have h2 : |(1 + b) * sgn (x - y) - 1| ≤ |1 + b| + 1 := by
      calc _ ≤ |(1 + b) * sgn (x - y)| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ |1 + b| + 1 := by
          rw [abs_mul, abs_one]
          gcongr
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sgn_le _))
    calc |γ y| * |(1 + b) * sgn (x - y) - 1| ≤ 1 * (|1 + b| + 1) := by
          gcongr
      _ = _ := one_mul _

/-- **Lemma `lem:comparisons`(b).** Against `β`, calling rather than folding with the hand `y`
changes the first player's expected winnings by `z_β(y)`. -/
theorem comparisons_b {β : ℝ → ℝ} (hβ : IsStrategy β) (y : ℝ) :
    ∫ x, (payoff b x y (β x) 1 - payoff b x y (β x) 0) ∂F = z F b β y := by
  have h : ∀ x, payoff b x y (β x) 1 - payoff b x y (β x) 0 =
      β x * ((1 + b) * sgn (x - y) - 1) := fun x => by simp only [payoff_eq]; ring
  simp_rw [h]
  exact integral_call_x hβ y

/-- `z_β = b B(ℝ) - (b+1) (B((-∞, y)) + B((-∞, y]))`. -/
lemma z_eq {β : ℝ → ℝ} (hβ : IsStrategy β) (y : ℝ) :
    z F b β y = b * (∫ x, β x ∂F) - (b + 1) * ((∫ x in Iio y, β x ∂F) + ∫ x in Iic y, β x ∂F) := by
  have h3 := split_three F (hβ.integrable F) y
  have h2 : (∫ x in Iic y, β x ∂F) = (∫ x in Iio y, β x ∂F) + ∫ x in ({y} : Set ℝ), β x ∂F := by
    rw [← Iio_union_right, setIntegral_union (by simp) (measurableSet_singleton y)
      (hβ.integrable F).integrableOn (hβ.integrable F).integrableOn]
  have h4 : (∫ x in Ioi y, β x ∂F) = (∫ x, β x ∂F) - (∫ x in Iio y, β x ∂F) -
      ∫ x in ({y} : Set ℝ), β x ∂F := by linarith
  unfold z Bm; rw [h2, h4]; ring

/-- **Lemma `lem:comparisons`(b), monotonicity.** `z_β` is non-increasing. -/
theorem antitone_z {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) : Antitone (z F b β) := by
  intro y y' h
  rw [z_eq hβ, z_eq hβ]
  have h1 := monotone_Gm_Iio F hβ h
  have h2 := monotone_Gm_Iic F hβ h
  have : 0 ≤ b + 1 := by linarith
  nlinarith

lemma measurable_z {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) : Measurable (z F b β) :=
  (antitone_z hβ hb).measurable

lemma integrable_prod_bdd {f : ℝ × ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ p, |f p| ≤ C) :
    Integrable f (F.prod G) := integrable_of_bdd hf C h

lemma abs_call_le (x y : ℝ) : |(1 + b) * sgn (x - y) - 1| ≤ |1 + b| + 1 := by
  calc _ ≤ |(1 + b) * sgn (x - y)| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ |1 + b| + 1 := by
      rw [abs_mul, abs_one]
      gcongr
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sgn_le _))

lemma measurable_sgn_sub : Measurable fun p : ℝ × ℝ => sgn (p.1 - p.2) :=
  measurable_sgn.comp (measurable_fst.sub measurable_snd)

/-- **Lemma `lem:comparisons`(c).** `W(β, γ) = W₀ + ∫ β Δ_γ dF = W₀ + ∫ β m dF + ∫ γ z_β dG`. -/
theorem comparisons_c {β γ : ℝ → ℝ} (hβ : IsStrategy β) (hγ : IsStrategy γ) :
    W F G b β γ = W0 F G + ∫ x, β x * DeltaG G b γ x ∂F ∧
    W F G b β γ = W0 F G + (∫ x, β x * m G x ∂F) + ∫ y, γ y * z F b β y ∂G := by
  have hkm : Measurable fun p : ℝ × ℝ => (1 + b) * sgn (p.1 - p.2) - 1 :=
    (measurable_const.mul measurable_sgn_sub).sub measurable_const
  have i1 : Integrable (fun p : ℝ × ℝ => sgn (p.1 - p.2)) (F.prod G) :=
    integrable_prod_bdd measurable_sgn_sub 1 fun p => abs_sgn_le _
  have i2 : Integrable (fun p : ℝ × ℝ => β p.1 * (1 - sgn (p.1 - p.2))) (F.prod G) := by
    refine integrable_prod_bdd ((hβ.1.comp measurable_fst).mul
      (measurable_const.sub measurable_sgn_sub)) 2 fun p => ?_
    rw [abs_mul]
    have h1 := hβ.abs_le p.1
    have h2 : |1 - sgn (p.1 - p.2)| ≤ 2 := by
      have := abs_sgn_le (p.1 - p.2); rw [_root_.abs_le] at this ⊢; constructor <;> linarith
    calc |β p.1| * |1 - sgn (p.1 - p.2)| ≤ 1 * 2 := by gcongr
      _ = 2 := one_mul _
  have i3 : Integrable (fun p : ℝ × ℝ => β p.1 * γ p.2 * ((1 + b) * sgn (p.1 - p.2) - 1)) (F.prod G) := by
    refine integrable_prod_bdd (((hβ.1.comp measurable_fst).mul (hγ.1.comp measurable_snd)).mul
      hkm) (|1 + b| + 1) fun p => ?_
    rw [abs_mul, abs_mul]
    have h1 := hβ.abs_le p.1
    have h2 := hγ.abs_le p.2
    calc |β p.1| * |γ p.2| * |(1 + b) * sgn (p.1 - p.2) - 1| ≤ 1 * 1 * (|1 + b| + 1) := by
          gcongr; exact abs_call_le p.1 p.2
      _ = _ := by ring
  have hW : W F G b β γ = W0 F G + (∫ p, β p.1 * (1 - sgn (p.1 - p.2)) ∂(F.prod G)) +
      ∫ p, β p.1 * γ p.2 * ((1 + b) * sgn (p.1 - p.2) - 1) ∂(F.prod G) := by
    unfold W W0
    simp_rw [payoff_eq]
    have := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at this
    rw [this, integral_add i1 i2]
  have hI2 : (∫ p, β p.1 * (1 - sgn (p.1 - p.2)) ∂(F.prod G)) = ∫ x, β x * m G x ∂F := by
    rw [integral_prod _ i2]
    congr 1; funext x
    simp only
    rw [integral_const_mul, integral_one_sub_sgn]
  have hI3a : (∫ p, β p.1 * γ p.2 * ((1 + b) * sgn (p.1 - p.2) - 1) ∂(F.prod G)) =
      ∫ x, β x * (DeltaG G b γ x - m G x) ∂F := by
    rw [integral_prod _ i3]
    congr 1; funext x
    simp only [mul_assoc]
    rw [integral_const_mul, integral_call_y hγ]
    unfold DeltaG; ring
  have hI3b : (∫ p, β p.1 * γ p.2 * ((1 + b) * sgn (p.1 - p.2) - 1) ∂(F.prod G)) = ∫ y, γ y * z F b β y ∂G := by
    rw [integral_prod_symm _ i3]
    congr 1; funext y
    have : ∀ x, β x * γ y * ((1 + b) * sgn (x - y) - 1) =
        γ y * (β x * ((1 + b) * sgn (x - y) - 1)) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul, integral_call_x hβ]
  refine ⟨?_, by rw [hW, hI2, hI3b]⟩
  rw [hW, hI2, hI3a, add_assoc, ← integral_add]
  · congr 1; congr 1; funext x; ring
  · exact integrable_of_bdd (hβ.1.mul measurable_m) 2 fun x => by
      rw [abs_mul]
      have h1 := hβ.abs_le x
      have h2 : |m G x| ≤ 2 := by
        rw [abs_of_nonneg (m_nonneg x)]; exact m_le x
      calc |β x| * |m G x| ≤ 1 * 2 := by gcongr
        _ = 2 := one_mul _
  · rw [← hI3a] at *
    have := i3.integral_prod_left
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul, integral_call_y hγ]
    unfold DeltaG; ring

/-! ### The strategies `γ_C` -/

/-- A strategy of the shape of `γ_C` for the measure `μ` and the total `c`: it calls with every
hand above a level `q`, with no hand below `q`, and with the hand `q` with probability `θ`, and
`∫ φ dμ = c`.  The levels `q = +∞` and `q = -∞` are the strategies `0` and `1`. -/
def IsUpperThreshold (μ : Measure ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsStrategy φ ∧ ∫ y, φ y ∂μ = c ∧
    ((∀ y, φ y = 0) ∨ (∀ y, φ y = 1) ∨
      ∃ q θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ ∀ y, φ y = if q < y then 1 else if y = q then θ else 0)

/-- `γ` is a strategy `γ_C` of the second player (paper, after Lemma `lem:comparisons`). -/
def IsGammaC (G : Measure ℝ) (C : ℝ) (γ : ℝ → ℝ) : Prop := IsUpperThreshold G C γ

/-- The two bounds of Lemma `lem:threshold`, attained: `Γ((x,∞)) = min(C, s(x))` and
`Γ([x,∞)) = min(C, s(x) + e(x))` for every `x`. -/
def AttainsBounds (μ : Measure ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x, (∫ y in Ioi x, φ y ∂μ) = min c (μ.real (Ioi x)) ∧
    (∫ y in Ici x, φ y ∂μ) = min c (μ.real (Ici x))

/-- Continuity from below of `y ↦ μ((y, ∞))`. -/
lemma real_Ioi_le_of_forall_gt (μ : Measure ℝ) [IsFiniteMeasure μ] {a c : ℝ}
    (h : ∀ y, a < y → μ.real (Ioi y) ≤ c) : μ.real (Ioi a) ≤ c := by
  have hc : 0 ≤ c := measureReal_nonneg.trans (h (a + 1) (by linarith))
  have hU : Ioi a = ⋃ n : ℕ, Ioi (a + 1 / ((n : ℝ) + 1)) := by
    ext y; simp only [mem_Ioi, mem_iUnion]; constructor
    · intro hy; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy); exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => Ioi (a + 1 / ((n : ℝ) + 1)) := by
    intro n n' hn; apply Ioi_subset_Ioi
    have : (n : ℝ) ≤ n' := by exact_mod_cast hn
    gcongr
  have : μ (Ioi a) ≤ ENNReal.ofReal c := by
    rw [hU, hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have := h (a + 1 / ((n : ℝ) + 1)) (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                          linarith)
    rw [measureReal_def] at this
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).2 this
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hc this

/-- Continuity from above of `y ↦ μ((y, ∞))` at `a`, giving `μ([a, ∞))`. -/
lemma le_real_Ici_of_forall_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {a c : ℝ}
    (h : ∀ y, y < a → c ≤ μ.real (Ioi y)) : c ≤ μ.real (Ici a) := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans measureReal_nonneg
  have hI : Ici a = ⋂ n : ℕ, Ioi (a - 1 / ((n : ℝ) + 1)) := by
    ext y; simp only [mem_Ici, mem_Ioi, mem_iInter]; constructor
    · intro hy n; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy; by_contra hlt; push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [hy n]
  have hanti : Antitone fun n : ℕ => Ioi (a - 1 / ((n : ℝ) + 1)) := by
    intro n n' hn; apply Ioi_subset_Ioi
    have : (n : ℝ) ≤ n' := by exact_mod_cast hn
    gcongr
  have : ENNReal.ofReal c ≤ μ (Ici a) := by
    rw [hI, hanti.measure_iInter (fun n => measurableSet_Ioi.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    have := h (a - 1 / ((n : ℝ) + 1)) (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                          linarith)
    rw [measureReal_def] at this
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 this
  rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this

/-- Set integrals of a threshold function. -/
lemma setIntegral_thr (μ : Measure ℝ) [IsFiniteMeasure μ] (q θ : ℝ) (A : Set ℝ) :
    ∫ y in A, (if q < y then (1 : ℝ) else if y = q then θ else 0) ∂μ =
      μ.real (A ∩ Ioi q) + θ * μ.real (A ∩ {q}) := by
  have h : (fun y : ℝ => if q < y then (1 : ℝ) else if y = q then θ else 0) =
      fun y => (Ioi q).indicator 1 y + ({q} : Set ℝ).indicator (fun _ => θ) y := by
    funext y
    by_cases h1 : q < y
    · rw [if_pos h1, indicator_of_mem (by simpa using h1),
        indicator_of_notMem (by simp; intro h; linarith)]; simp
    · rw [if_neg h1]
      by_cases h2 : y = q
      · subst h2; simp
      · rw [if_neg h2, indicator_of_notMem (by simpa using h1),
          indicator_of_notMem (by simpa using h2)]; simp
  rw [h, integral_add, setIntegral_indicator measurableSet_Ioi,
    setIntegral_indicator (measurableSet_singleton q)]
  · simp [setIntegral_const, mul_comm]
  · exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).integrableOn
  · exact ((integrable_const θ).indicator (measurableSet_singleton q)).integrableOn

lemma integrable_thr (μ : Measure ℝ) [IsFiniteMeasure μ] (q θ : ℝ) :
    Integrable (fun y : ℝ => if q < y then (1 : ℝ) else if y = q then θ else 0) μ := by
  refine integrable_of_bdd ?_ (1 + |θ|) fun y => ?_
  · exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton q) measurable_const measurable_const)
  · split_ifs <;> simp <;> linarith [abs_nonneg θ]

/-- A strategy of the shape `γ_C` attains both bounds of Lemma `lem:threshold`. -/
theorem attainsBounds_of_upperThreshold (μ : Measure ℝ) [IsFiniteMeasure μ] {c : ℝ}
    {φ : ℝ → ℝ} (h : IsUpperThreshold μ c φ) : AttainsBounds μ c φ := by
  obtain ⟨hs, hint, h0 | h1 | ⟨q, θ, hθ, hq⟩⟩ := h
  · have hφ : φ = fun _ => 0 := funext h0
    subst hφ; simp at hint; subst hint
    intro x; simp [measureReal_nonneg]
  · have hφ : φ = fun _ => 1 := funext h1
    subst hφ; simp at hint; subst hint
    intro x; simp only [setIntegral_const, smul_eq_mul, mul_one]
    exact ⟨(min_eq_right (measureReal_mono (subset_univ _))).symm,
      (min_eq_right (measureReal_mono (subset_univ _))).symm⟩
  · have hφ : φ = fun y => if q < y then 1 else if y = q then θ else 0 := funext hq
    subst hφ
    have hc : c = μ.real (Ioi q) + θ * μ.real {q} := by
      rw [← hint, ← setIntegral_univ, setIntegral_thr]; simp
    have hIci := real_Ici μ q
    have hθ0 : 0 ≤ θ * μ.real {q} := mul_nonneg hθ.1 measureReal_nonneg
    have hθ1 : θ * μ.real {q} ≤ μ.real {q} :=
      mul_le_of_le_one_left measureReal_nonneg hθ.2
    intro x
    rw [setIntegral_thr, setIntegral_thr]
    rcases lt_trichotomy x q with hx | hx | hx
    · have e1 : Ioi x ∩ Ioi q = Ioi q := inter_eq_right.2 (Ioi_subset_Ioi hx.le)
      have e2 : Ioi x ∩ {q} = {q} := inter_eq_right.2 (by simpa using hx)
      have e3 : Ici x ∩ Ioi q = Ioi q := inter_eq_right.2 (Ioi_subset_Ici hx.le)
      have e4 : Ici x ∩ {q} = {q} := inter_eq_right.2 (by simpa using hx.le)
      have m1 : μ.real (Ici q) ≤ μ.real (Ioi x) := measureReal_mono (Ici_subset_Ioi.2 hx)
      have m2 : μ.real (Ici q) ≤ μ.real (Ici x) := measureReal_mono (Ici_subset_Ici.2 hx.le)
      rw [e1, e2, e3, e4, ← hc]
      exact ⟨(min_eq_left (by linarith)).symm, (min_eq_left (by linarith)).symm⟩
    · subst hx
      have e1 : Ioi x ∩ Ioi x = Ioi x := inter_self _
      have e2 : Ioi x ∩ {x} = ∅ := by ext; simp
      have e3 : Ici x ∩ Ioi x = Ioi x := inter_eq_right.2 Ioi_subset_Ici_self
      have e4 : Ici x ∩ {x} = {x} := inter_eq_right.2 (by simp)
      rw [e1, e2, e3, e4, ← hc]
      exact ⟨by simp only [measureReal_empty, mul_zero, add_zero]
                exact (min_eq_right (by linarith)).symm,
        (min_eq_left (by linarith)).symm⟩
    · have e1 : Ioi x ∩ Ioi q = Ioi x := inter_eq_left.2 (Ioi_subset_Ioi hx.le)
      have e2 : Ioi x ∩ {q} = ∅ := by ext y; simp; intro h1 h2; linarith
      have e3 : Ici x ∩ Ioi q = Ici x := inter_eq_left.2 (Ici_subset_Ioi.2 hx)
      have e4 : Ici x ∩ {q} = ∅ := by ext y; simp; intro h1 h2; linarith
      have m1 : μ.real (Ioi x) ≤ μ.real (Ioi q) := measureReal_mono (Ioi_subset_Ioi hx.le)
      have m2 : μ.real (Ici x) ≤ μ.real (Ioi q) := measureReal_mono (Ici_subset_Ioi.2 hx)
      rw [e1, e2, e3, e4]
      simp only [measureReal_empty, mul_zero, add_zero]
      exact ⟨(min_eq_right (by linarith)).symm, (min_eq_right (by linarith)).symm⟩

/-- For every `0 ≤ c ≤ μ(ℝ)` there is a strategy of the shape `γ_C` with total `c`; it takes a
value other than `0` or `1` only at an atom of `μ`. -/
theorem exists_upperThreshold (μ : Measure ℝ) [IsFiniteMeasure μ] {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ μ.real univ) :
    ∃ φ, IsUpperThreshold μ c φ ∧ ∀ y, φ y ≠ 0 → φ y ≠ 1 → μ {y} ≠ 0 := by
  rcases h0.eq_or_lt with hc0 | hc0
  · subst hc0
    refine ⟨fun _ => 0, ⟨⟨measurable_const, fun _ => by simp⟩, by simp, Or.inl fun _ => rfl⟩,
      fun y h => absurd rfl h⟩
  rcases h1.eq_or_lt with hc1 | hc1
  · subst hc1
    refine ⟨fun _ => 1, ⟨⟨measurable_const, fun _ => by simp⟩, by simp, Or.inr (Or.inl
      fun _ => rfl)⟩, fun y _ h => absurd rfl h⟩
  -- the level `q`
  set S := {y : ℝ | μ.real (Ioi y) ≤ c} with hS
  have hne : S.Nonempty := by
    have ht := tendsto_measure_Iic_atTop μ
    have : ∀ᶠ y in atTop, μ.real univ - c < μ.real (Iic y) := by
      have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp ht
      exact h2.eventually (lt_mem_nhds (by simp only [measureReal_def] at hc0 ⊢; linarith))
    obtain ⟨y, hy⟩ := this.exists
    refine ⟨y, ?_⟩
    have := real_split_three μ y
    have h3 : μ.real (Iic y) = μ.real (Iio y) + μ.real {y} := by
      rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton y)]
    show μ.real (Ioi y) ≤ c
    simp only [measureReal_def] at h3 hy this ⊢; linarith
  have hbdd : BddBelow S := by
    have ht := tendsto_measure_Ici_atBot μ
    have : ∀ᶠ y in atBot, c < μ.real (Ici y) := by
      have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp ht
      exact h2.eventually (lt_mem_nhds (by simpa [measureReal_def] using hc1))
    obtain ⟨y0, hy0⟩ := this.exists
    refine ⟨y0, fun z hz => ?_⟩
    by_contra hlt; push_neg at hlt
    have : μ.real (Ici y0) ≤ μ.real (Ioi z) := measureReal_mono (Ici_subset_Ioi.2 hlt)
    have hz' : μ.real (Ioi z) ≤ c := hz
    simp only [measureReal_def] at hy0 this hz'
    linarith
  set q := sInf S with hq
  have hgt : ∀ y, q < y → μ.real (Ioi y) ≤ c := by
    intro y hy
    obtain ⟨z, hzS, hz⟩ := exists_lt_of_csInf_lt hne hy
    exact (measureReal_mono (Ioi_subset_Ioi hz.le)).trans hzS
  have hlt : ∀ y, y < q → c ≤ μ.real (Ioi y) := by
    intro y hy
    have : y ∉ S := notMem_of_lt_csInf hy hbdd
    simp only [hS, mem_setOf_eq, not_le] at this; exact this.le
  have hA := real_Ioi_le_of_forall_gt μ hgt
  have hB := le_real_Ici_of_forall_lt μ hlt
  have hIci := real_Ici μ q
  -- the probability `θ` at the level
  by_cases he : μ {q} = 0
  · have he' : μ.real {q} = 0 := by simp [measureReal_def, he]
    refine ⟨fun y => if q < y then 1 else if y = q then 0 else 0,
      ⟨⟨?_, fun y => ?_⟩, ?_, Or.inr (Or.inr ⟨q, 0, by simp, fun y => rfl⟩)⟩, ?_⟩
    · exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite (measurableSet_singleton q) measurable_const measurable_const)
    · dsimp only; split_ifs <;> simp
    · rw [← setIntegral_univ, setIntegral_thr]; simp; linarith
    · intro y h h'; dsimp only at h h'; split_ifs at h h' <;> simp_all
  · have he' : 0 < μ.real {q} := by
      rw [measureReal_def]; exact ENNReal.toReal_pos he (measure_ne_top _ _)
    set θ := (c - μ.real (Ioi q)) / μ.real {q} with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) he'.le
    have hθ1 : θ ≤ 1 := (div_le_one he').2 (by linarith)
    refine ⟨fun y => if q < y then 1 else if y = q then θ else 0,
      ⟨⟨?_, fun y => ?_⟩, ?_, Or.inr (Or.inr ⟨q, θ, ⟨hθ0, hθ1⟩, fun y => rfl⟩)⟩, ?_⟩
    · exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite (measurableSet_singleton q) measurable_const measurable_const)
    · dsimp only; split_ifs
      · simp
      · exact ⟨hθ0, hθ1⟩
      · simp
    · rw [← setIntegral_univ, setIntegral_thr]; simp only [univ_inter]
      rw [hθ]; field_simp; ring
    · intro y h h'
      dsimp only at h h'
      split_ifs at h h' with h2 h3
      · simp at h'
      · subst h3; exact he
      · simp at h

/-! ### Lemma `lem:threshold` -/

section DeltaCDef
variable (G) (b)

/-- `Δ_C(x)`, the paper's three-case function. -/
def DeltaC (C x : ℝ) : ℝ :=
  if C ≤ s G x then m G x - (b + 2) * C
  else if C ≤ s G x + e G x then m G x - (b + 1) * s G x - C
  else b * (C - m G x)

variable (F)

/-- `U(C) = ∫ Δ_C(x)⁺ dF(x)`. -/
def U (C : ℝ) : ℝ := ∫ x, max (DeltaC G b C x) 0 ∂F

end DeltaCDef

/-- The three-case function is the maximum of its three affine pieces. -/
lemma piece_eq_max {b s e C : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (he : 0 ≤ e) :
    (if C ≤ s then (2 * s + e) - (b + 2) * C
      else if C ≤ s + e then (2 * s + e) - (b + 1) * s - C
      else b * (C - (2 * s + e))) =
    max (max ((2 * s + e) - (b + 2) * C) ((2 * s + e) - (b + 1) * s - C))
      (b * (C - (2 * s + e))) := by
  have hb1 : 0 ≤ b + 1 := by linarith
  split_ifs with h1 h2
  · rw [max_eq_left (show (2 * s + e) - (b + 1) * s - C ≤ (2 * s + e) - (b + 2) * C by
        nlinarith [mul_le_mul_of_nonneg_left h1 hb1]),
      max_eq_left (show b * (C - (2 * s + e)) ≤ (2 * s + e) - (b + 2) * C by
        nlinarith [mul_le_mul_of_nonneg_left (show 2 * C ≤ 2 * s + e by linarith) hb1])]
  · push_neg at h1
    rw [max_eq_right (show (2 * s + e) - (b + 2) * C ≤ (2 * s + e) - (b + 1) * s - C by
        nlinarith [mul_le_mul_of_nonneg_left h1.le hb1]),
      max_eq_left (show b * (C - (2 * s + e)) ≤ (2 * s + e) - (b + 1) * s - C by
        nlinarith [mul_le_mul_of_nonneg_left h2 hb1])]
  · push_neg at h1 h2
    rw [max_eq_right (max_le (show (2 * s + e) - (b + 2) * C ≤ b * (C - (2 * s + e)) by
        nlinarith [mul_le_mul_of_nonneg_left h1.le hb1, mul_le_mul_of_nonneg_left h2.le hb1])
      (show (2 * s + e) - (b + 1) * s - C ≤ b * (C - (2 * s + e)) by
        nlinarith [mul_le_mul_of_nonneg_left h2.le hb1]))]

lemma DeltaC_eq_max (hb : 0 < b) (C x : ℝ) :
    DeltaC G b C x = max (max (m G x - (b + 2) * C) (m G x - (b + 1) * s G x - C))
      (b * (C - m G x)) := by
  have := piece_eq_max (C := C) hb (s_nonneg (G := G) x) (e_nonneg (G := G) x)
  unfold DeltaC m; exact this

lemma measurable_DeltaC (hb : 0 < b) (C : ℝ) : Measurable (DeltaC G b C) := by
  have : DeltaC G b C = fun x => max (max (m G x - (b + 2) * C) (m G x - (b + 1) * s G x - C))
      (b * (C - m G x)) := funext (DeltaC_eq_max hb C)
  rw [this]
  exact ((measurable_m.sub_const _).max ((measurable_m.sub (measurable_s.const_mul _)).sub_const
    _)).max ((measurable_const.sub measurable_m).const_mul _)

lemma abs_DeltaC_le (hb : 0 < b) (C x : ℝ) :
    |DeltaC G b C x| ≤ (b + 2) * |C| + 2 * b + 3 := by
  rw [DeltaC_eq_max hb]
  have hm0 := m_nonneg (G := G) x
  have hm2 := m_le (G := G) x
  have hs0 := s_nonneg (G := G) x
  have hs1 : s G x ≤ 1 := by linarith [s_add_e_le (G := G) x, e_nonneg (G := G) x]
  have hC := abs_nonneg C
  have hC1 := le_abs_self C
  have hC2 := neg_abs_le C
  rw [_root_.abs_le]
  constructor
  · refine le_trans ?_ (le_max_right _ _)
    nlinarith
  · refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

lemma integrable_DeltaC (hb : 0 < b) (C : ℝ) : Integrable (DeltaC G b C) F :=
  integrable_of_bdd (measurable_DeltaC hb C) _ (abs_DeltaC_le hb C)

lemma integrable_DeltaC_pos (hb : 0 < b) (C : ℝ) :
    Integrable (fun x => max (DeltaC G b C x) 0) F :=
  integrable_of_bdd ((measurable_DeltaC hb C).max measurable_const) ((b + 2) * |C| + 2 * b + 3)
    fun x => by
      have := abs_DeltaC_le (G := G) hb C x
      rw [_root_.abs_le] at this ⊢
      constructor
      · exact le_trans (by nlinarith [abs_nonneg C]) (le_max_right _ _)
      · exact max_le this.2 (by nlinarith [abs_nonneg C])

/-- `Δ_γ(x) = m(x) + b C - (b+1) (Γ([x,∞)) + Γ((x,∞)))` with `C = ∫ γ dG`. -/
lemma DeltaG_eq {γ : ℝ → ℝ} (hγ : IsStrategy γ) (x : ℝ) :
    DeltaG G b γ x = m G x + b * (∫ y, γ y ∂G) -
      (b + 1) * ((∫ y in Ici x, γ y ∂G) + ∫ y in Ioi x, γ y ∂G) := by
  have h3 := split_three G (hγ.integrable G) x
  have h2 := split_Ici G (hγ.integrable G) x
  have h4 : (∫ y in Iio x, γ y ∂G) = (∫ y, γ y ∂G) - (∫ y in ({x} : Set ℝ), γ y ∂G) -
      ∫ y in Ioi x, γ y ∂G := by linarith
  unfold DeltaG Gm; rw [h2, h4]; ring

/-- The algebra behind Lemma `lem:threshold`. -/
lemma DeltaC_eq_min (C x : ℝ) :
    DeltaC G b C x = m G x + b * C - (b + 1) * (min C (s G x + e G x) + min C (s G x)) := by
  have he := e_nonneg (G := G) x
  unfold DeltaC
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), min_eq_left h1]; ring
  · rw [min_eq_left h2, min_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; unfold m; ring

/-- If `γ` attains the bounds, then `Δ_γ = Δ_C`. -/
theorem DeltaG_eq_DeltaC_of_attains {γ : ℝ → ℝ} (hγ : IsStrategy γ) {C : ℝ}
    (hC : ∫ y, γ y ∂G = C) (hA : AttainsBounds G C γ) (x : ℝ) :
    DeltaG G b γ x = DeltaC G b C x := by
  rw [DeltaG_eq hγ, DeltaC_eq_min, hC, (hA x).1, (hA x).2, real_Ici]
  unfold s e; ring_nf

/-- **Lemma `lem:threshold`, first part.** For every strategy `γ` with `C = ∫ γ dG`,
`Δ_C ≤ Δ_γ`, and `Δ_{γ_C} = Δ_C` for every strategy `γ_C`. -/
theorem threshold_DeltaC_le {γ : ℝ → ℝ} (hγ : IsStrategy γ) (hb : 0 < b) (x : ℝ) :
    DeltaC G b (∫ y, γ y ∂G) x ≤ DeltaG G b γ x := by
  rw [DeltaG_eq hγ, DeltaC_eq_min]
  have hi := hγ.integrable G
  have hnn : 0 ≤ᵐ[G] γ := ae_of_all _ fun y => (hγ.2 y).1
  have a1 : (∫ y in Ici x, γ y ∂G) ≤ min (∫ y, γ y ∂G) (s G x + e G x) := by
    refine le_min (setIntegral_le_integral hi hnn) ?_
    have := (setIntegral_strategy_mem G hγ (Ici x)).2
    rw [real_Ici] at this; unfold s e; linarith
  have a2 : (∫ y in Ioi x, γ y ∂G) ≤ min (∫ y, γ y ∂G) (s G x) :=
    le_min (setIntegral_le_integral hi hnn) (setIntegral_strategy_mem G hγ (Ioi x)).2
  nlinarith

theorem threshold_gammaC {C : ℝ} {γ : ℝ → ℝ} (h : IsGammaC G C γ) (x : ℝ) :
    DeltaG G b γ x = DeltaC G b C x :=
  DeltaG_eq_DeltaC_of_attains h.1 h.2.1 (h.2.1 ▸ attainsBounds_of_upperThreshold G h |>
    fun hA => by rw [h.2.1] at hA; exact hA) x

lemma abs_DeltaG_le {γ : ℝ → ℝ} (hγ : IsStrategy γ) (hb : 0 < b) (x : ℝ) :
    |DeltaG G b γ x| ≤ 4 * (b + 2) := by
  rw [DeltaG_eq hγ]
  have hm0 := m_nonneg (G := G) x
  have hm2 := m_le (G := G) x
  have h1 := setIntegral_strategy_mem G hγ (Ici x)
  have h2 := setIntegral_strategy_mem G hγ (Ioi x)
  have h3 := setIntegral_strategy_mem G hγ univ
  rw [setIntegral_univ] at h3
  have r1 : G.real (Ici x) ≤ 1 := by simpa using measureReal_mono (μ := G) (subset_univ (Ici x))
  have r2 : G.real (Ioi x) ≤ 1 := by simpa using measureReal_mono (μ := G) (subset_univ (Ioi x))
  have r3 : G.real univ = 1 := by simp
  rw [_root_.abs_le]; constructor <;> nlinarith

lemma integrable_DeltaG_pos {γ : ℝ → ℝ} (hγ : IsStrategy γ) (hb : 0 < b) :
    Integrable (fun x => max (DeltaG G b γ x) 0) F :=
  integrable_of_bdd ((measurable_DeltaG hγ).max measurable_const) (4 * (b + 2)) fun x => by
    have := abs_DeltaG_le (G := G) hγ hb x; rw [_root_.abs_le] at this ⊢
    exact ⟨le_trans (by linarith) (le_max_right _ _), max_le this.2 (by linarith)⟩

/-- The best reply: against `γ` the first player wins at most `W₀ + ∫ Δ_γ⁺ dF`, with equality
when the first player bets exactly where `Δ_γ > 0`. -/
theorem best_reply_value {γ : ℝ → ℝ} (hγ : IsStrategy γ) (hb : 0 < b) :
    IsGreatest {w | ∃ β, IsStrategy β ∧ w = W F G b β γ}
      (W0 F G + ∫ x, max (DeltaG G b γ x) 0 ∂F) := by
  have hmeas := measurable_DeltaG (G := G) (b := b) hγ
  have hbd := abs_DeltaG_le (G := G) (b := b) hγ hb
  have hint : Integrable (DeltaG G b γ) F := integrable_of_bdd hmeas _ hbd
  have hintp : Integrable (fun x => max (DeltaG G b γ x) 0) F :=
    integrable_of_bdd (hmeas.max measurable_const) (4 * (b + 2)) fun x => by
      have := hbd x; rw [_root_.abs_le] at this ⊢
      exact ⟨le_trans (by linarith) (le_max_right _ _), max_le this.2 (by linarith)⟩
  constructor
  · set S := {x | 0 < DeltaG G b γ x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hmeas
    refine ⟨S.indicator 1, ⟨(measurable_one.indicator hS), fun x => ?_⟩, ?_⟩
    · by_cases hx : x ∈ S <;> simp [hx]
    · rw [(comparisons_c ⟨measurable_one.indicator hS, fun x => by
        by_cases hx : x ∈ S <;> simp [hx]⟩ hγ).1]
      congr 1; congr 1; funext x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
        exact max_eq_left (le_of_lt (show 0 < DeltaG G b γ x from hx))
      · rw [indicator_of_notMem hx]; simp only [S, mem_setOf_eq, not_lt] at hx
        simp [max_eq_right hx]
  · rintro w ⟨β, hβ, rfl⟩
    rw [(comparisons_c hβ hγ).1]
    gcongr ?_ + ?_
    · rfl
    refine integral_mono ?_ hintp fun x => ?_
    · exact integrable_of_bdd (hβ.1.mul hmeas) (4 * (b + 2)) fun x => by
        rw [abs_mul]; calc |β x| * |DeltaG G b γ x| ≤ 1 * (4 * (b + 2)) := by
                            gcongr; exacts [hβ.abs_le x, hbd x]
          _ = _ := one_mul _
    · have h := hβ.2 x
      rcases le_or_gt 0 (DeltaG G b γ x) with hd | hd
      · rw [max_eq_left hd]; nlinarith [h.1, h.2]
      · rw [max_eq_right hd.le]; nlinarith [h.1, h.2]

/-- **Lemma `lem:threshold`.** Let `γ` be a strategy and `C = ∫ γ dG`. Then
`Δ_{γ_C} = Δ_C ≤ Δ_γ`; the most that the first player can win against `γ` is
`W₀ + ∫ Δ_γ⁺ dF ≥ W₀ + U(C)`, with equality for `γ = γ_C`. -/
theorem threshold {γ : ℝ → ℝ} (hγ : IsStrategy γ) (hb : 0 < b) :
    (∀ γC, IsGammaC G (∫ y, γ y ∂G) γC → ∀ x,
        DeltaG G b γC x = DeltaC G b (∫ y, γ y ∂G) x) ∧
    (∀ x, DeltaC G b (∫ y, γ y ∂G) x ≤ DeltaG G b γ x) ∧
    IsGreatest {w | ∃ β, IsStrategy β ∧ w = W F G b β γ}
      (W0 F G + ∫ x, max (DeltaG G b γ x) 0 ∂F) ∧
    W0 F G + U F G b (∫ y, γ y ∂G) ≤ W0 F G + ∫ x, max (DeltaG G b γ x) 0 ∂F ∧
    (∀ γC, IsGammaC G (∫ y, γ y ∂G) γC →
        ∫ x, max (DeltaG G b γC x) 0 ∂F = U F G b (∫ y, γ y ∂G)) := by
  refine ⟨fun γC h x => threshold_gammaC h x, threshold_DeltaC_le hγ hb, best_reply_value hγ hb,
    ?_, ?_⟩
  · gcongr ?_ + ?_
    · rfl
    exact integral_mono (integrable_DeltaC_pos hb _) (integrable_DeltaG_pos hγ hb) fun x =>
      max_le_max (threshold_DeltaC_le hγ hb x) le_rfl
  · intro γC h
    unfold U
    congr 1; funext x; rw [threshold_gammaC h x]

/-! ### Lemma `lem:phi` -/

section LamDef
variable (G) (b)

/-- `λ⁺_C(x)`, the right-hand derivative of `C ↦ Δ_C(x)`. -/
def lamR (C x : ℝ) : ℝ :=
  if C < s G x then -(b + 2) else if C < s G x + e G x then -1 else b

/-- `λ⁻_C(x)`, the left-hand derivative of `C ↦ Δ_C(x)`. -/
def lamL (C x : ℝ) : ℝ :=
  if C ≤ s G x then -(b + 2) else if C ≤ s G x + e G x then -1 else b

variable (F)

/-- `Φ_β(C) = ∫ β Δ_C dF`. -/
def Phi (β : ℝ → ℝ) (C : ℝ) : ℝ := ∫ x, β x * DeltaC G b C x ∂F

end LamDef

section Piece
variable {b s e : ℝ}

/-- The three-case function in the variables `s`, `e`. -/
def piece (b s e C : ℝ) : ℝ :=
  if C ≤ s then (2 * s + e) - (b + 2) * C
  else if C ≤ s + e then (2 * s + e) - (b + 1) * s - C
  else b * (C - (2 * s + e))

lemma piece_R1 {C : ℝ} (h : C ≤ s) : piece b s e C = (2 * s + e) - (b + 2) * C := by
  unfold piece; rw [if_pos h]

lemma piece_R2 {C : ℝ} (h1 : s ≤ C) (h2 : C ≤ s + e) :
    piece b s e C = (2 * s + e) - (b + 1) * s - C := by
  unfold piece
  split_ifs with h
  · have : C = s := le_antisymm h h1
    subst this; ring
  · rfl

lemma piece_R3 (he : 0 ≤ e) {C : ℝ} (h : s + e ≤ C) : piece b s e C = b * (C - (2 * s + e)) := by
  unfold piece
  split_ifs with h1 h2
  · have : C = s := le_antisymm h1 (by linarith)
    have : e = 0 := by linarith
    subst_vars; ring
  · have : C = s + e := le_antisymm h2 h
    subst this; ring
  · rfl

lemma piece_right (he : 0 ≤ e) (C : ℝ) : ∃ δ > 0, ∀ t, C < t → t < C + δ →
    piece b s e t = piece b s e C +
      (t - C) * (if C < s then -(b + 2) else if C < s + e then -1 else b) := by
  by_cases h1 : C < s
  · refine ⟨s - C, by linarith, fun t ht1 ht2 => ?_⟩
    rw [if_pos h1, piece_R1 (by linarith), piece_R1 h1.le]; ring
  by_cases h2 : C < s + e
  · push_neg at h1
    refine ⟨s + e - C, by linarith, fun t ht1 ht2 => ?_⟩
    rw [if_neg (not_lt.2 h1), if_pos h2, piece_R2 (by linarith) (by linarith),
      piece_R2 h1 h2.le]; ring
  · push_neg at h1 h2
    refine ⟨1, one_pos, fun t ht1 ht2 => ?_⟩
    rw [if_neg (not_lt.2 h1), if_neg (not_lt.2 h2), piece_R3 he (by linarith), piece_R3 he h2]
    ring

lemma piece_left (he : 0 ≤ e) (C : ℝ) : ∃ δ > 0, ∀ t, C - δ < t → t < C →
    piece b s e t = piece b s e C +
      (t - C) * (if C ≤ s then -(b + 2) else if C ≤ s + e then -1 else b) := by
  by_cases h1 : C ≤ s
  · refine ⟨1, one_pos, fun t ht1 ht2 => ?_⟩
    rw [if_pos h1, piece_R1 (by linarith), piece_R1 h1]; ring
  by_cases h2 : C ≤ s + e
  · push_neg at h1
    refine ⟨C - s, by linarith, fun t ht1 ht2 => ?_⟩
    rw [if_neg (not_le.2 h1), if_pos h2, piece_R2 (by linarith) (by linarith),
      piece_R2 h1.le h2]; ring
  · push_neg at h1 h2
    refine ⟨C - (s + e), by linarith, fun t ht1 ht2 => ?_⟩
    rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2), piece_R3 he (by linarith),
      piece_R3 he h2.le]
    ring

lemma piece_lip (hb : 0 < b) (hs : 0 ≤ s) (he : 0 ≤ e) (t C : ℝ) :
    |piece b s e t - piece b s e C| ≤ (b + 2) * |t - C| := by
  unfold piece
  rw [piece_eq_max hb hs he, piece_eq_max hb hs he]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [show 2 * s + e - (b + 2) * t - (2 * s + e - (b + 2) * C) = -(b + 2) * (t - C) by ring,
        abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < b + 2)]
    · rw [show 2 * s + e - (b + 1) * s - t - (2 * s + e - (b + 1) * s - C) = -(t - C) by ring,
        abs_neg]
      nlinarith [abs_nonneg (t - C)]
  · rw [show b * (t - (2 * s + e)) - b * (C - (2 * s + e)) = b * (t - C) by ring, abs_mul,
      abs_of_pos hb]
    nlinarith [abs_nonneg (t - C)]

lemma convexOn_affine (a k : ℝ) : ConvexOn ℝ univ fun C : ℝ => a + k * C :=
  ⟨convex_univ, fun x _ y _ p q _ _ hpq => by
    simp only [smul_eq_mul]
    have : a = (p + q) * a := by rw [hpq, one_mul]
    nlinarith [this]⟩

lemma piece_convex (hb : 0 < b) (hs : 0 ≤ s) (he : 0 ≤ e) :
    ConvexOn ℝ univ (piece b s e) := by
  have : piece b s e = fun C => max (max ((2 * s + e) + (-(b + 2)) * C)
      ((2 * s + e - (b + 1) * s) + (-1) * C)) ((-b * (2 * s + e)) + b * C) := by
    funext C; unfold piece; rw [piece_eq_max hb hs he]; congr 1; congr 1 <;> ring; ring
  rw [this]
  exact ((convexOn_affine _ _).sup (convexOn_affine _ _)).sup (convexOn_affine _ _)

end Piece

lemma DeltaC_eq_piece (C x : ℝ) : DeltaC G b C x = piece b (s G x) (e G x) C := rfl

lemma DeltaC_right (C x : ℝ) : ∃ δ > 0, ∀ t, C < t → t < C + δ →
    DeltaC G b t x = DeltaC G b C x + (t - C) * lamR G b C x :=
  piece_right (e_nonneg x) C

lemma DeltaC_left (C x : ℝ) : ∃ δ > 0, ∀ t, C - δ < t → t < C →
    DeltaC G b t x = DeltaC G b C x + (t - C) * lamL G b C x :=
  piece_left (e_nonneg x) C

lemma DeltaC_lip (hb : 0 < b) (t C x : ℝ) :
    |DeltaC G b t x - DeltaC G b C x| ≤ (b + 2) * |t - C| :=
  piece_lip hb (s_nonneg x) (e_nonneg x) t C

lemma DeltaC_convex (hb : 0 < b) (x : ℝ) : ConvexOn ℝ univ fun C => DeltaC G b C x :=
  piece_convex hb (s_nonneg x) (e_nonneg x)

lemma lamR_bound (hb : 0 < b) (C x : ℝ) : |lamR G b C x| ≤ b + 2 := by
  unfold lamR; split_ifs
  · rw [abs_neg, abs_of_pos (by linarith)]
  · simp; linarith
  · rw [abs_of_pos hb]; linarith

lemma lamL_bound (hb : 0 < b) (C x : ℝ) : |lamL G b C x| ≤ b + 2 := by
  unfold lamL; split_ifs
  · rw [abs_neg, abs_of_pos (by linarith)]
  · simp; linarith
  · rw [abs_of_pos hb]; linarith

lemma lamL_le_lamR (hb : 0 < b) (C x : ℝ) : lamL G b C x ≤ lamR G b C x := by
  unfold lamL lamR; split_ifs <;> linarith

lemma measurable_lamR (C : ℝ) : Measurable (lamR G b C) := by
  unfold lamR
  refine Measurable.ite (measurableSet_lt measurable_const measurable_s) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const (measurable_s.add ?_)) measurable_const
      measurable_const)
  have : e G = fun x => m G x - 2 * s G x := by funext x; unfold m; ring
  rw [this]; exact measurable_m.sub (measurable_s.const_mul 2)

lemma measurable_lamL (C : ℝ) : Measurable (lamL G b C) := by
  unfold lamL
  have : e G = fun x => m G x - 2 * s G x := by funext x; unfold m; ring
  refine Measurable.ite (measurableSet_le measurable_const measurable_s) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (measurable_s.add ?_)) measurable_const
      measurable_const)
  rw [this]; exact measurable_m.sub (measurable_s.const_mul 2)

/-- Convexity passes to integrals. -/
lemma convexOn_integral {μ : Measure ℝ} {g : ℝ → ℝ → ℝ} (hconv : ∀ x, ConvexOn ℝ univ (g · x))
    (hint : ∀ t, Integrable (g t) μ) : ConvexOn ℝ univ fun t => ∫ x, g t x ∂μ := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint u).const_mul p)
    ((hint v).const_mul q)]
  refine integral_mono (hint _) (((hint u).const_mul p).add ((hint v).const_mul q)) fun x => ?_
  have := (hconv x).2 (mem_univ u) (mem_univ v) hp hq hpq
  simpa [smul_eq_mul] using this

/-- One-sided derivatives of an integral by dominated convergence (right-hand version). -/
lemma hasDerivWithinAt_integral_right {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ → ℝ}
    {d : ℝ → ℝ} {C K : ℝ} (hmeas : ∀ t, Measurable (g t)) (hint : ∀ t, Integrable (g t) μ)
    (hlip : ∀ t x, |g t x - g C x| ≤ K * |t - C|)
    (hev : ∀ x, ∀ᶠ t in 𝓝[>] C, g t x = g C x + (t - C) * d x) :
    HasDerivWithinAt (fun t => ∫ x, g t x ∂μ) (∫ x, d x ∂μ) (Ici C) C := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hslope : slope (fun t => ∫ x, g t x ∂μ) C =
      fun t => ∫ x, (t - C)⁻¹ * (g t x - g C x) ∂μ := by
    funext t
    rw [slope_def_field, integral_const_mul, integral_sub (hint t) (hint C), div_eq_inv_mul]
  rw [hslope]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
    (integrable_const K) ?_
  · exact Eventually.of_forall fun t =>
      ((measurable_const.mul ((hmeas t).sub (hmeas C)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x => ?_
    have htC : 0 < t - C := sub_pos.2 ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos htC]
    rw [inv_mul_le_iff₀ htC]
    have := hlip t x; rw [abs_of_pos htC] at this; linarith
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x, self_mem_nhdsWithin] with t ht htC
    have htC' : t - C ≠ 0 := (sub_pos.2 htC).ne'
    rw [ht]; field_simp; ring

/-- Left-hand version. -/
lemma hasDerivWithinAt_integral_left {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ → ℝ}
    {d : ℝ → ℝ} {C K : ℝ} (hmeas : ∀ t, Measurable (g t)) (hint : ∀ t, Integrable (g t) μ)
    (hlip : ∀ t x, |g t x - g C x| ≤ K * |t - C|)
    (hev : ∀ x, ∀ᶠ t in 𝓝[<] C, g t x = g C x + (t - C) * d x) :
    HasDerivWithinAt (fun t => ∫ x, g t x ∂μ) (∫ x, d x ∂μ) (Iic C) C := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  have hslope : slope (fun t => ∫ x, g t x ∂μ) C =
      fun t => ∫ x, (t - C)⁻¹ * (g t x - g C x) ∂μ := by
    funext t
    rw [slope_def_field, integral_const_mul, integral_sub (hint t) (hint C), div_eq_inv_mul]
  rw [hslope]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
    (integrable_const K) ?_
  · exact Eventually.of_forall fun t =>
      ((measurable_const.mul ((hmeas t).sub (hmeas C)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x => ?_
    have htC : 0 < C - t := sub_pos.2 ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_neg (by linarith : t - C < 0)]
    rw [inv_mul_le_iff₀ (by linarith)]
    have := hlip t x; rw [abs_of_neg (by linarith : t - C < 0)] at this; linarith
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x, self_mem_nhdsWithin] with t ht htC
    have htC' : t - C ≠ 0 := (sub_neg.2 htC).ne
    rw [ht]; field_simp; ring

lemma eventually_right_of_delta {f c : ℝ → ℝ} {C : ℝ}
    (h : ∃ δ > 0, ∀ t, C < t → t < C + δ → f t = c t) : ∀ᶠ t in 𝓝[>] C, f t = c t := by
  obtain ⟨δ, hδ, h⟩ := h
  have : Ioo C (C + δ) ∈ 𝓝[>] C := Ioo_mem_nhdsGT (by linarith)
  filter_upwards [this] with t ht using h t ht.1 ht.2

lemma eventually_left_of_delta {f c : ℝ → ℝ} {C : ℝ}
    (h : ∃ δ > 0, ∀ t, C - δ < t → t < C → f t = c t) : ∀ᶠ t in 𝓝[<] C, f t = c t := by
  obtain ⟨δ, hδ, h⟩ := h
  have : Ioo (C - δ) C ∈ 𝓝[<] C := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [this] with t ht using h t ht.1 ht.2

lemma integrable_mul_DeltaC {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) (C : ℝ) :
    Integrable (fun x => β x * DeltaC G b C x) F :=
  integrable_of_bdd (hβ.1.mul (measurable_DeltaC hb C)) ((b + 2) * |C| + 2 * b + 3) fun x => by
    rw [abs_mul]
    calc |β x| * |DeltaC G b C x| ≤ 1 * ((b + 2) * |C| + 2 * b + 3) := by
          gcongr; exacts [hβ.abs_le x, abs_DeltaC_le hb C x]
      _ = _ := one_mul _

/-- **Lemma `lem:phi`, first part.** `Φ_β` is convex, with one-sided derivatives
`∫ β λ⁻_C dF` and `∫ β λ⁺_C dF`. -/
theorem phi_convex {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) :
    ConvexOn ℝ univ (Phi F G b β) :=
  convexOn_integral (fun x => (DeltaC_convex hb x).smul (hβ.2 x).1)
    (integrable_mul_DeltaC hβ hb)

theorem phi_hasDerivWithinAt_right {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (Phi F G b β) (∫ x, β x * lamR G b C x ∂F) (Ici C) C := by
  refine hasDerivWithinAt_integral_right (K := b + 2)
    (fun t => hβ.1.mul (measurable_DeltaC hb t)) (integrable_mul_DeltaC hβ hb) ?_ ?_
  · intro t x
    rw [← mul_sub, abs_mul]
    calc |β x| * |DeltaC G b t x - DeltaC G b C x| ≤ 1 * ((b + 2) * |t - C|) := by
          gcongr; exacts [hβ.abs_le x, DeltaC_lip hb t C x]
      _ = _ := one_mul _
  · intro x
    filter_upwards [eventually_right_of_delta (DeltaC_right (G := G) (b := b) C x)] with t ht
    rw [ht]; ring

theorem phi_hasDerivWithinAt_left {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) (C : ℝ) :
    HasDerivWithinAt (Phi F G b β) (∫ x, β x * lamL G b C x ∂F) (Iic C) C := by
  refine hasDerivWithinAt_integral_left (K := b + 2)
    (fun t => hβ.1.mul (measurable_DeltaC hb t)) (integrable_mul_DeltaC hβ hb) ?_ ?_
  · intro t x
    rw [← mul_sub, abs_mul]
    calc |β x| * |DeltaC G b t x - DeltaC G b C x| ≤ 1 * ((b + 2) * |t - C|) := by
          gcongr; exacts [hβ.abs_le x, DeltaC_lip hb t C x]
      _ = _ := one_mul _
  · intro x
    filter_upwards [eventually_left_of_delta (DeltaC_left (G := G) (b := b) C x)] with t ht
    rw [ht]; ring

lemma abs_z_le {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) (y : ℝ) :
    |z F b β y| ≤ 2 * b + 3 := by
  unfold z Bm
  have h1 := setIntegral_strategy_mem F hβ (Ioi y)
  have h2 := setIntegral_strategy_mem F hβ (Iio y)
  have h3 := setIntegral_strategy_mem F hβ {y}
  have r1 : F.real (Ioi y) ≤ 1 := by simpa using measureReal_mono (μ := F) (subset_univ (Ioi y))
  have r2 : F.real (Iio y) ≤ 1 := by simpa using measureReal_mono (μ := F) (subset_univ (Iio y))
  have r3 : F.real {y} ≤ 1 := by simpa using measureReal_mono (μ := F) (subset_univ {y})
  rw [_root_.abs_le]; constructor <;> nlinarith

lemma isStrategy_indicator {A : Set ℝ} (hA : MeasurableSet A) : IsStrategy (A.indicator 1) :=
  ⟨measurable_one.indicator hA, fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩

/-- The indicator of a measurable upper set attains the bounds of Lemma `lem:threshold`. -/
lemma attainsBounds_indicator_upper (μ : Measure ℝ) [IsFiniteMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) (hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A) :
    AttainsBounds μ (μ.real A) (A.indicator 1) := by
  intro x
  rw [setIntegral_indicator hA, setIntegral_indicator hA]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  constructor
  · by_cases h : ∃ u ∈ A, u ≤ x
    · obtain ⟨u, hu, hux⟩ := h
      have hsub : Ioi x ⊆ A := fun y hy => hup u hu y (hux.trans (le_of_lt hy))
      rw [inter_eq_left.2 hsub, min_eq_right (measureReal_mono hsub)]
    · push_neg at h
      have hsub : A ⊆ Ioi x := fun y hy => h y hy
      rw [inter_eq_right.2 hsub, min_eq_left (measureReal_mono hsub)]
  · by_cases h : ∃ u ∈ A, u < x
    · obtain ⟨u, hu, hux⟩ := h
      have hsub : Ici x ⊆ A := fun y hy => hup u hu y (hux.le.trans hy)
      rw [inter_eq_left.2 hsub, min_eq_right (measureReal_mono hsub)]
    · push_neg at h
      have hsub : A ⊆ Ici x := fun y hy => h y hy
      rw [inter_eq_right.2 hsub, min_eq_left (measureReal_mono hsub)]

lemma integral_indicator_one' (μ : Measure ℝ) [IsFiniteMeasure μ] {A : Set ℝ}
    (hA : MeasurableSet A) : ∫ y, A.indicator 1 y ∂μ = μ.real A := integral_indicator_one hA

/-- `W(β, γ_C) = W₀ + Φ_β(C)`. -/
theorem W_gammaC {β γ : ℝ → ℝ} (hβ : IsStrategy β) {C : ℝ} (h : IsGammaC G C γ) :
    W F G b β γ = W0 F G + Phi F G b β C := by
  rw [(comparisons_c hβ h.1).1]
  unfold Phi
  congr 1; congr 1; funext x; rw [threshold_gammaC h x]

/-- **Lemma `lem:phi`.** `Φ_β` is convex with one-sided derivatives `∫ β λ⁻_C dF`, `∫ β λ⁺_C dF`,
and the least that the first player wins with `β` is `W₀ + min_{0 ≤ C ≤ 1} Φ_β(C)`: the minimum
is attained at some `C₀ ∈ [0,1]`, and `W₀ + Φ_β(C₀)` is the least value of `W(β, γ)` over all
strategies `γ`. -/
theorem phi {β : ℝ → ℝ} (hβ : IsStrategy β) (hb : 0 < b) :
    ConvexOn ℝ univ (Phi F G b β) ∧
    (∀ C, HasDerivWithinAt (Phi F G b β) (∫ x, β x * lamL G b C x ∂F) (Iic C) C) ∧
    (∀ C, HasDerivWithinAt (Phi F G b β) (∫ x, β x * lamR G b C x ∂F) (Ici C) C) ∧
    (∀ C γ, IsGammaC G C γ → W F G b β γ = W0 F G + Phi F G b β C) ∧
    ∃ C0 ∈ Icc (0 : ℝ) 1, IsMinOn (Phi F G b β) (Icc 0 1) C0 ∧
      IsLeast {w | ∃ γ, IsStrategy γ ∧ w = W F G b β γ} (W0 F G + Phi F G b β C0) := by
  refine ⟨phi_convex hβ hb, phi_hasDerivWithinAt_left hβ hb, phi_hasDerivWithinAt_right hβ hb,
    fun C γ h => W_gammaC hβ h, ?_⟩
  set A := {y | z F b β y < 0} with hAdef
  have hA : MeasurableSet A := measurableSet_lt (measurable_z hβ hb) measurable_const
  have hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A := fun y hy y' h =>
    lt_of_le_of_lt (antitone_z hβ hb h) hy
  have hγ0 := isStrategy_indicator hA
  set C0 := G.real A
  have hW0 : W F G b β (A.indicator 1) = W0 F G + Phi F G b β C0 := by
    rw [(comparisons_c hβ hγ0).1]
    unfold Phi
    congr 1; congr 1; funext x
    rw [DeltaG_eq_DeltaC_of_attains hγ0 (integral_indicator_one hA)
      (attainsBounds_indicator_upper G hA hup)]
  have hbest : ∀ γ, IsStrategy γ → W F G b β (A.indicator 1) ≤ W F G b β γ := by
    intro γ hγ
    rw [(comparisons_c hβ hγ0).2, (comparisons_c hβ hγ).2]
    gcongr ?_ + ?_
    · rfl
    have hzb := abs_z_le (F := F) hβ hb
    have hzm := measurable_z (F := F) hβ hb
    have hint : ∀ σ : ℝ → ℝ, IsStrategy σ → Integrable (fun y => σ y * z F b β y) G :=
      fun σ hσ => integrable_of_bdd (hσ.1.mul hzm) (2 * b + 3) fun y => by
        rw [abs_mul]
        calc |σ y| * |z F b β y| ≤ 1 * (2 * b + 3) := by
              gcongr; exacts [hσ.abs_le y, hzb y]
          _ = _ := one_mul _
    refine integral_mono (hint _ hγ0) (hint _ hγ) fun y => ?_
    have hg := hγ.2 y
    by_cases hy : y ∈ A
    · simp only [indicator_of_mem hy, Pi.one_apply, one_mul]
      have : z F b β y < 0 := hy
      nlinarith [hg.1, hg.2]
    · simp only [indicator_of_notMem hy, zero_mul]
      have : 0 ≤ z F b β y := not_lt.1 hy
      exact mul_nonneg hg.1 this
  have hC0 : C0 ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, by
      have := measureReal_mono (μ := G) (subset_univ A); simp only [probReal_univ] at this
      exact this⟩
  refine ⟨C0, hC0, fun C hC => ?_, ⟨⟨A.indicator 1, hγ0, hW0.symm⟩, ?_⟩⟩
  · obtain ⟨γ, hγ, -⟩ := exists_upperThreshold G hC.1 (by simpa using hC.2)
    have := hbest γ hγ.1
    rw [hW0, W_gammaC hβ hγ] at this
    show Phi F G b β C0 ≤ Phi F G b β C
    linarith
  · rintro w ⟨γ, hγ, rfl⟩
    rw [← hW0]; exact hbest γ hγ

end VNGeneral.Laws
