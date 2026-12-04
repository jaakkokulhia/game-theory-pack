import Mathlib

/-!
# Von Neumann poker with dependent hands: the game with a joint density

Section 3.6 ("Dependent hands") of the note "Von Neumann Poker with Arbitrary Hands, Decks, Bets
and Dependence".  The hands `(X, Y)` of the two players have a joint density `f` on the unit
square.  Each player antes one chip.  The first player checks (the higher hand wins the antes) or
bets `b` chips; after a bet the second player folds (the first player wins the second player's ante) or calls (the
higher hand wins `1 + b` chips).  Equal hands tie.

A strategy is a measurable function with values in `[0,1]`: `β x` is the probability that the
first player bets with the hand `x`, `γ y` the probability that the second player calls with `y`.
The first player's expected winnings are the integral
`W(β,γ) = ∫₀¹ ∫₀¹ f(x,y) · pay(β x, γ y, x, y) dy dx`.

This file proves the two density forms of the comparisons of the note (lines 367-372),
`W = W₀ + ∫ β · Δ̃_γ` and `W = W₀ + ∫ β · Δ̃⁰ + ∫ γ · z̃_β`, where
`Δ̃_γ(x) = ∫ f(x,y) (2·1_{y>x} + b γ(y) 1_{y<x} - (b+2) γ(y) 1_{y>x}) dy` is the density of `X`
times the note's `Δ_γ(x)`, and `z̃_β(y) = ∫ β(x) f(x,y) (b·1_{x>y} - (b+2)·1_{x<y}) dx` is the
density of `Y` times the note's `z_β(y)` (ties, of probability zero, are included with their
exact payoffs).  From these it proves the sufficient equilibrium criterion that the note states
(`β = 1` where `Δ_γ > 0`, `β = 0` where `Δ_γ < 0`, `γ = 1` where `z_β < 0`, `γ = 0` where
`z_β > 0`), and `W₀ = 0` for a symmetric density.  It also provides the piecewise integration
lemmas used for the explicit computations.
-/

namespace VNGeneral.SharesGame

open MeasureTheory Set Function intervalIntegral

noncomputable section

/-- The sign of `x - y`: `1` if `x > y`, `-1` if `x < y`, `0` on a tie. -/
def sg (x y : ℝ) : ℝ := if y < x then 1 else if x < y then -1 else 0

/-- The first player's expected winnings on the deal `(x, y)` when the first player bets with probability `p`
and the second player calls with probability `q`: a check wins `sgn(x-y)`, a bet and a fold win `1`, a bet and a
call win `(1+b) sgn(x-y)`. -/
def pay (b p q x y : ℝ) : ℝ := (1 - p) * sg x y + p * ((1 - q) + q * ((1 + b) * sg x y))

/-- What betting rather than checking gains on the deal `(x, y)` when the second player calls with probability
`q`: `2 - (b+2) q` if `y > x`, `b q` if `y < x`, `1 - q` on a tie. -/
def dpay (b q x y : ℝ) : ℝ := (1 - q) + q * ((1 + b) * sg x y) - sg x y

/-- A strategy: a measurable function with values in `[0,1]`. -/
def IsStrat (s : ℝ → ℝ) : Prop := Measurable s ∧ ∀ t, 0 ≤ s t ∧ s t ≤ 1

/-- The first player's expected winnings `W(β,γ)` for the joint density `f` of the hands. -/
def W (f : ℝ → ℝ → ℝ) (b : ℝ) (β γ : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y * pay b (β x) (γ y) x y

/-- `W₀ = E sgn(X - Y)`, the first player's winnings if the first player never bets. -/
def W0 (f : ℝ → ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y * sg x y

/-- `Δ̃_γ(x) = ∫ f(x,y) dpay dy`, the density of `X` at `x` times `Δ_γ(x)`. -/
def Dt (f : ℝ → ℝ → ℝ) (b : ℝ) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, f x y * dpay b (γ y) x y

/-- `Δ̃⁰(x) = ∫ f(x,y) (1 - sgn(x-y)) dy`, the part of `Δ̃_γ(x)` that does not depend on `γ`. -/
def Dt0 (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, f x y * (1 - sg x y)

/-- `z̃_β(y) = ∫ β(x) f(x,y) ((1+b) sgn(x-y) - 1) dx`, the density of `Y` at `y` times `z_β(y)`:
the kernel is `b` if `x > y`, `-(b+2)` if `x < y`, `-1` on a tie. -/
def zt (f : ℝ → ℝ → ℝ) (b : ℝ) (β : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, β x * f x y * ((1 + b) * sg x y - 1)

/-- An equilibrium: each strategy is a best reply to the other. -/
def IsEquilibrium (f : ℝ → ℝ → ℝ) (b : ℝ) (β γ : ℝ → ℝ) : Prop :=
  IsStrat β ∧ IsStrat γ ∧ (∀ β', IsStrat β' → W f b β' γ ≤ W f b β γ) ∧
    (∀ γ', IsStrat γ' → W f b β γ ≤ W f b β γ')

/-- `β` guarantees the first player at least `V` against every strategy of the second. -/
def Guarantees (f : ℝ → ℝ → ℝ) (b : ℝ) (β : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ γ, IsStrat γ → V ≤ W f b β γ

/-- `γ` concedes at most `V` against every strategy of the first player. -/
def Concedes (f : ℝ → ℝ → ℝ) (b : ℝ) (γ : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ β, IsStrat β → W f b β γ ≤ V

/-- `V` is the value of the game, certified by a strategy of each player. -/
def IsValue (f : ℝ → ℝ → ℝ) (b : ℝ) (V : ℝ) : Prop :=
  (∃ β, IsStrat β ∧ Guarantees f b β V) ∧ (∃ γ, IsStrat γ ∧ Concedes f b γ V)

theorem IsValue.unique {f : ℝ → ℝ → ℝ} {b V V' : ℝ} (h : IsValue f b V) (h' : IsValue f b V') :
    V = V' := by
  obtain ⟨⟨β, hβ, gβ⟩, ⟨γ, hγ, cγ⟩⟩ := h
  obtain ⟨⟨β', hβ', gβ'⟩, ⟨γ', hγ', cγ'⟩⟩ := h'
  have h1 := gβ γ' hγ'; have h2 := cγ' β hβ
  have h3 := gβ' γ hγ; have h4 := cγ β' hβ'
  linarith

/-- In an equilibrium each strategy certifies the payoff as the value. -/
theorem IsEquilibrium.isValue {f : ℝ → ℝ → ℝ} {b : ℝ} {β γ : ℝ → ℝ}
    (h : IsEquilibrium f b β γ) :
    Guarantees f b β (W f b β γ) ∧ Concedes f b γ (W f b β γ) ∧ IsValue f b (W f b β γ) :=
  ⟨h.2.2.2, h.2.2.1, ⟨β, h.1, h.2.2.2⟩, ⟨γ, h.2.1, h.2.2.1⟩⟩

/-! ### Elementary facts -/

theorem pay_eq (b p q x y : ℝ) : pay b p q x y = sg x y + p * dpay b q x y := by
  unfold pay dpay; ring

theorem dpay_eq (b q x y : ℝ) :
    dpay b q x y = (1 - sg x y) + q * ((1 + b) * sg x y - 1) := by
  unfold dpay; ring

theorem sg_swap (x y : ℝ) : sg y x = - sg x y := by
  unfold sg; split_ifs <;> first | (exfalso; linarith) | norm_num

theorem abs_sg_le (x y : ℝ) : |sg x y| ≤ 1 := by
  unfold sg; split_ifs <;> norm_num

theorem measurable_sg : Measurable (fun p : ℝ × ℝ => sg p.1 p.2) := by
  unfold sg
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

theorem measurable_sg_left (x : ℝ) : Measurable (fun y : ℝ => sg x y) :=
  measurable_sg.comp (measurable_const.prodMk measurable_id)

theorem measurable_sg_right (y : ℝ) : Measurable (fun x : ℝ => sg x y) :=
  measurable_sg.comp (measurable_id.prodMk measurable_const)

theorem abs_dpay_le (b : ℝ) {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (x y : ℝ) :
    |dpay b q x y| ≤ 3 + |b| := by
  have hb := abs_nonneg b
  have h1 := le_abs_self b; have h2 := neg_abs_le b
  unfold dpay sg
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [hq.1, hq.2]

theorem abs_kernel_le (b : ℝ) (x y : ℝ) : |(1 + b) * sg x y - 1| ≤ 2 + |b| := by
  have h1 := le_abs_self b; have h2 := neg_abs_le b
  unfold sg
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-! ### Integrability -/

/-- The restriction of Lebesgue measure to `(0,1]`. -/
abbrev μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

theorem intg1 {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs] using hC t)

theorem intg2 {F : ℝ × ℝ → ℝ} (hF : Measurable F) (C : ℝ) (hC : ∀ p, |F p| ≤ C) :
    Integrable F (μ.prod μ) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs] using hC t)

/-- A bounded measurable function of one variable. -/
def BM (g : ℝ → ℝ) : Prop := Measurable g ∧ ∃ C, ∀ t, |g t| ≤ C

theorem BM.ii {g : ℝ → ℝ} (hg : BM g) (p q : ℝ) : IntervalIntegrable g volume p q := by
  obtain ⟨hm, C, hC⟩ := hg
  constructor <;>
  · refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC t)

/-- Hypotheses on the density used throughout: measurable and bounded. -/
structure Dens (f : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (uncurry f)
  bdd : ∃ M, ∀ x y, |f x y| ≤ M

theorem Dens.meas_left {f : ℝ → ℝ → ℝ} (hf : Dens f) (x : ℝ) : Measurable (fun y => f x y) :=
  hf.meas.comp (measurable_const.prodMk measurable_id)

theorem Dens.meas_right {f : ℝ → ℝ → ℝ} (hf : Dens f) (y : ℝ) : Measurable (fun x => f x y) :=
  hf.meas.comp (measurable_id.prodMk measurable_const)

theorem Dens.meas2 {f : ℝ → ℝ → ℝ} (hf : Dens f) : Measurable (fun p : ℝ × ℝ => f p.1 p.2) :=
  hf.meas

/-- The integrand of `Δ̃_γ` is bounded and measurable. -/
theorem bm_Dt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrat γ) (x : ℝ) :
    BM (fun y => f x y * dpay b (γ y) x y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨?_, M * (3 + |b|), fun y => ?_⟩
  · unfold dpay
    have := measurable_sg_left x
    have := hf.meas_left x
    have := hγ.1
    fun_prop
  · rw [abs_mul]
    exact mul_le_mul (hM x y) (abs_dpay_le b (hγ.2 y) x y) (abs_nonneg _)
      ((abs_nonneg _).trans (hM x y))

/-- The integrand of `z̃_β` is bounded and measurable. -/
theorem bm_zt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrat β) (y : ℝ) :
    BM (fun x => β x * f x y * ((1 + b) * sg x y - 1)) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨?_, 1 * M * (2 + |b|), fun x => ?_⟩
  · have := measurable_sg_right y
    have := hf.meas_right y
    have := hβ.1
    fun_prop
  · rw [abs_mul, abs_mul]
    have hb1 : |β x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hβ.2 x).1, (hβ.2 x).2]
    exact mul_le_mul (mul_le_mul hb1 (hM x y) (abs_nonneg _) zero_le_one)
      (abs_kernel_le b x y) (abs_nonneg _)
      (mul_nonneg zero_le_one ((abs_nonneg _).trans (hM x y)))

theorem ioc_int (g : ℝ → ℝ) : ∫ x in (0:ℝ)..1, g x = ∫ x, g x ∂μ :=
  intervalIntegral.integral_of_le zero_le_one

/-! ### The two forms of the payoff -/

/-- `W(β,γ) = W₀ + ∫₀¹ β(x) Δ̃_γ(x) dx` (the density form of Lemma `lem:comparisons` (a), (c)). -/
theorem W_eq_Dt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) : W f b β γ = W0 f + ∫ x in (0:ℝ)..1, β x * Dt f b γ x := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hβb : ∀ x, |β x| ≤ 1 := fun x => by
    rw [abs_le]; constructor <;> linarith [(hβ.2 x).1, (hβ.2 x).2]
  simp only [W, W0, Dt, ioc_int]
  have hin : ∀ x, ∫ y, f x y * pay b (β x) (γ y) x y ∂μ =
      ∫ y, f x y * sg x y ∂μ + β x * ∫ y, f x y * dpay b (γ y) x y ∂μ := by
    intro x
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add]
    · congr 1; funext y; rw [pay_eq]; ring
    · refine intg1 ((hf.meas_left x).mul (measurable_sg_left x)) M fun y => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sg_le x y)).trans (hM x y)
    · obtain ⟨hm, C, hC⟩ := bm_Dt hf b hγ x
      refine intg1 (measurable_const.mul hm) (1 * C) fun y => ?_
      rw [abs_mul]
      exact mul_le_mul (hβb x) (hC y) (abs_nonneg _) zero_le_one
  simp_rw [hin]
  rw [MeasureTheory.integral_add]
  · -- integrability of the first term
    have := (intg2 (F := fun p : ℝ × ℝ => f p.1 p.2 * sg p.1 p.2)
      (hf.meas2.mul measurable_sg) M (fun p => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sg_le _ _)).trans (hM _ _)))
      |>.integral_prod_left
    exact this
  · have hmeas : Measurable (fun p : ℝ × ℝ => β p.1 * (f p.1 p.2 * dpay b (γ p.2) p.1 p.2)) := by
      unfold dpay
      have := measurable_sg; have := hf.meas2; have := hβ.1; have := hγ.1
      fun_prop
    have := (intg2 hmeas (1 * (M * (3 + |b|))) (fun p => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hβb _) (mul_le_mul (hM _ _) (abs_dpay_le b (hγ.2 _) _ _)
          (abs_nonneg _) ((abs_nonneg _).trans (hM p.1 p.2))) (by positivity) zero_le_one))
      |>.integral_prod_left
    simp only at this
    simpa only [MeasureTheory.integral_const_mul] using this

theorem abs_strat_le {β : ℝ → ℝ} (hβ : IsStrat β) (x : ℝ) : |β x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [(hβ.2 x).1, (hβ.2 x).2]

/-- `x ↦ β(x) Δ̃_γ(x)` is integrable on `(0,1]`. -/
theorem intg_Dt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) : Integrable (fun x => β x * Dt f b γ x) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hmeas : Measurable (fun p : ℝ × ℝ => β p.1 * (f p.1 p.2 * dpay b (γ p.2) p.1 p.2)) := by
    unfold dpay
    have := measurable_sg; have := hf.meas2; have := hβ.1; have := hγ.1
    fun_prop
  have := (intg2 hmeas (1 * (M * (3 + |b|))) (fun p => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (abs_strat_le hβ _) (mul_le_mul (hM _ _) (abs_dpay_le b (hγ.2 _) _ _)
        (abs_nonneg _) ((abs_nonneg _).trans (hM p.1 p.2))) (by positivity) zero_le_one))
    |>.integral_prod_left
  simp only [MeasureTheory.integral_const_mul] at this
  simpa only [Dt, ioc_int] using this

/-- `y ↦ γ(y) z̃_β(y)` is integrable on `(0,1]`. -/
theorem intg_zt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) : Integrable (fun y => γ y * zt f b β y) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      γ p.2 * (β p.1 * f p.1 p.2 * ((1 + b) * sg p.1 p.2 - 1))) := by
    have := measurable_sg; have := hf.meas2; have := hβ.1; have := hγ.1
    fun_prop
  have := (intg2 hmeas (1 * (1 * M * (2 + |b|))) (fun p => by
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (abs_strat_le hγ _) (mul_le_mul (mul_le_mul (abs_strat_le hβ _) (hM _ _)
        (abs_nonneg _) zero_le_one) (abs_kernel_le b _ _) (abs_nonneg _)
        (mul_nonneg zero_le_one ((abs_nonneg _).trans (hM p.1 p.2)))) (by positivity)
        zero_le_one))
    |>.integral_prod_right
  simp only [MeasureTheory.integral_const_mul] at this
  simpa only [zt, ioc_int] using this

/-- `W(β,γ) = W₀ + ∫₀¹ β Δ̃⁰ + ∫₀¹ γ(y) z̃_β(y) dy` (the density form of Lemma
`lem:comparisons` (b), (c); Fubini's theorem). -/
theorem W_eq_zt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) :
    W f b β γ = W0 f + (∫ x in (0:ℝ)..1, β x * Dt0 f x) + ∫ y in (0:ℝ)..1, γ y * zt f b β y := by
  obtain ⟨M, hM⟩ := hf.bdd
  rw [W_eq_Dt hf b hβ hγ, add_assoc]
  congr 1
  simp only [Dt, Dt0, zt, ioc_int]
  have hA : ∀ x, Integrable (fun y => f x y * (1 - sg x y)) μ := fun x => by
    refine intg1 ((hf.meas_left x).mul (measurable_const.sub (measurable_sg_left x))) (M * 2)
      fun y => ?_
    rw [abs_mul]
    refine mul_le_mul (hM x y) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hM x y))
    have := abs_sg_le x y; rw [abs_le] at this ⊢; constructor <;> linarith
  have hB : ∀ x, Integrable (fun y => γ y * (f x y * ((1 + b) * sg x y - 1))) μ := fun x => by
    refine intg1 (hγ.1.mul ((hf.meas_left x).mul ((measurable_const.mul
      (measurable_sg_left x)).sub measurable_const))) (1 * (M * (2 + |b|))) fun y => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (abs_strat_le hγ y) (mul_le_mul (hM x y) (abs_kernel_le b x y)
      (abs_nonneg _) ((abs_nonneg _).trans (hM x y))) (by positivity) zero_le_one
  have hin : ∀ x, β x * ∫ y, f x y * dpay b (γ y) x y ∂μ =
      β x * ∫ y, f x y * (1 - sg x y) ∂μ +
        ∫ y, β x * γ y * f x y * ((1 + b) * sg x y - 1) ∂μ := by
    intro x
    have : ∫ y, f x y * dpay b (γ y) x y ∂μ = ∫ y, f x y * (1 - sg x y) ∂μ +
        ∫ y, γ y * (f x y * ((1 + b) * sg x y - 1)) ∂μ := by
      rw [← MeasureTheory.integral_add (hA x) (hB x)]
      congr 1; funext y; rw [dpay_eq]; ring
    rw [this, mul_add]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext y; ring
  simp_rw [hin]
  have hJ : Integrable (uncurry fun x y => β x * γ y * f x y * ((1 + b) * sg x y - 1))
      (μ.prod μ) := by
    refine intg2 (by
      have := measurable_sg; have := hf.meas2; have := hβ.1; have := hγ.1
      show Measurable (fun p : ℝ × ℝ => β p.1 * γ p.2 * f p.1 p.2 * ((1 + b) * sg p.1 p.2 - 1))
      fun_prop) (1 * 1 * M * (2 + |b|)) fun p => ?_
    simp only [uncurry, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (abs_strat_le hβ _) (abs_strat_le hγ _)
      (abs_nonneg _) zero_le_one) (hM _ _) (abs_nonneg _) (by norm_num))
      (abs_kernel_le b _ _) (abs_nonneg _)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hM p.1 p.2)))
  rw [MeasureTheory.integral_add]
  · congr 1
    rw [integral_integral_swap hJ]
    congr 1; funext y
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  · have := (intg2 (F := fun p : ℝ × ℝ => β p.1 * (f p.1 p.2 * (1 - sg p.1 p.2))) (by
      have := measurable_sg; have := hf.meas2; have := hβ.1
      fun_prop) (1 * (M * 2)) fun p => by
        rw [abs_mul, abs_mul]
        refine mul_le_mul (abs_strat_le hβ _) (mul_le_mul (hM _ _) ?_ (abs_nonneg _)
          ((abs_nonneg _).trans (hM p.1 p.2))) (by positivity) zero_le_one
        have := abs_sg_le p.1 p.2; rw [abs_le] at this ⊢; constructor <;> linarith)
      |>.integral_prod_left
    simpa only [MeasureTheory.integral_const_mul] using this
  · exact hJ.integral_prod_left

/-! ### The equilibrium criterion -/

/-- Best reply of the first player: if `β = 1` where `Δ̃_γ > 0` and `β = 0` where `Δ̃_γ < 0`,
then no strategy does better against `γ`. -/
theorem bestReply1 {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ)
    (h : ∀ x ∈ Icc (0:ℝ) 1, (0 < Dt f b γ x → β x = 1) ∧ (Dt f b γ x < 0 → β x = 0)) :
    ∀ β', IsStrat β' → W f b β' γ ≤ W f b β γ := by
  intro β' hβ'
  rw [W_eq_Dt hf b hβ' hγ, W_eq_Dt hf b hβ hγ]
  refine add_le_add_right ?_ (W0 f)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (intg_Dt hf b hβ' hγ))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (intg_Dt hf b hβ hγ))
    fun x hx => ?_
  obtain ⟨h1, h2⟩ := h x hx
  rcases lt_trichotomy (Dt f b γ x) 0 with hD | hD | hD
  · rw [h2 hD]; nlinarith [(hβ'.2 x).1]
  · rw [hD]; simp
  · rw [h1 hD]; nlinarith [(hβ'.2 x).2]

/-- Best reply of the second player: if `γ = 1` where `z̃_β < 0` and `γ = 0` where `z̃_β > 0`,
then no strategy does better against `β`. -/
theorem bestReply2 {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ)
    (h : ∀ y ∈ Icc (0:ℝ) 1, (zt f b β y < 0 → γ y = 1) ∧ (0 < zt f b β y → γ y = 0)) :
    ∀ γ', IsStrat γ' → W f b β γ ≤ W f b β γ' := by
  intro γ' hγ'
  rw [W_eq_zt hf b hβ hγ', W_eq_zt hf b hβ hγ]
  refine add_le_add_right ?_ (W0 f + ∫ x in (0:ℝ)..1, β x * Dt0 f x)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (intg_zt hf b hβ hγ))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (intg_zt hf b hβ hγ'))
    fun y hy => ?_
  obtain ⟨h1, h2⟩ := h y hy
  rcases lt_trichotomy (zt f b β y) 0 with hD | hD | hD
  · rw [h1 hD]; nlinarith [(hγ'.2 y).2]
  · rw [hD]; simp
  · rw [h2 hD]; nlinarith [(hγ'.2 y).1]

/-- The sufficient equilibrium criterion of the note (stated in density form). -/
theorem isEquilibrium_of_criterion {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ}
    (hβ : IsStrat β) (hγ : IsStrat γ)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, (0 < Dt f b γ x → β x = 1) ∧ (Dt f b γ x < 0 → β x = 0))
    (h2 : ∀ y ∈ Icc (0:ℝ) 1, (zt f b β y < 0 → γ y = 1) ∧ (0 < zt f b β y → γ y = 0)) :
    IsEquilibrium f b β γ :=
  ⟨hβ, hγ, bestReply1 hf b hβ hγ h1, bestReply2 hf b hβ hγ h2⟩

/-- For a symmetric density, `W₀ = 0`. -/
theorem W0_eq_zero {f : ℝ → ℝ → ℝ} (hf : Dens f) (hsym : ∀ x y, f x y = f y x) : W0 f = 0 := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hJ : Integrable (uncurry fun x y => f x y * sg x y) (μ.prod μ) := by
    refine intg2 (hf.meas2.mul measurable_sg) M fun p => ?_
    simp only [uncurry, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sg_le _ _)).trans (hM _ _)
  have h : W0 f = - W0 f := by
    simp only [W0, ioc_int]
    conv_lhs => rw [integral_integral_swap hJ]
    rw [← MeasureTheory.integral_neg]
    congr 1; funext x
    rw [← MeasureTheory.integral_neg]
    congr 1; funext y
    rw [hsym, sg_swap]; ring
  linarith

/-! ### Piecewise integration -/

theorem pc_one {g h : ℝ → ℝ} {p q I : ℝ} (hpq : p ≤ q) (e : EqOn g h (Ioo p q))
    (hI : ∫ t in p..q, h t = I) : ∫ t in p..q, g t = I := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq e, hI]

theorem pc_cons {g h : ℝ → ℝ} (hg : BM g) {p q r I R : ℝ} (hpq : p ≤ q) (e : EqOn g h (Ioo p q))
    (hI : ∫ t in p..q, h t = I) (rest : ∫ t in q..r, g t = R) : ∫ t in p..r, g t = I + R := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.ii p q) (hg.ii q r), rest,
    pc_one hpq e hI]

theorem int_const (c p q : ℝ) : ∫ _ in p..q, c = c * (q - p) := by
  simp [mul_comm]

theorem int_lin (c₀ c₁ p q : ℝ) :
    ∫ t in p..q, (c₀ + c₁ * t) = c₀ * (q - p) + c₁ * ((q ^ 2 - p ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_id]
  simp; ring

/-- `∫ₚ^q (c - t)^k dt = ((c-p)^(k+1) - (c-q)^(k+1)) / (k+1)`. -/
theorem int_pow_sub (c p q : ℝ) (k : ℕ) :
    ∫ t in p..q, (c - t) ^ k = ((c - p) ^ (k + 1) - (c - q) ^ (k + 1)) / (k + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ k) c, integral_pow]

/-! ### Measurability and bounds of `Δ̃_γ` and `z̃_β` -/

theorem measurable_Dt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrat γ) :
    Measurable (Dt f b γ) := by
  have hF : Measurable (uncurry fun x y => f x y * dpay b (γ y) x y) := by
    unfold dpay
    have := measurable_sg; have := hf.meas2; have := hγ.1
    show Measurable (fun p : ℝ × ℝ => f p.1 p.2 * ((1 - γ p.2) + γ p.2 * ((1 + b) * sg p.1 p.2)
      - sg p.1 p.2))
    fun_prop
  have := (hF.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  show Measurable (fun x => Dt f b γ x)
  simpa only [Dt, ioc_int] using this

theorem measurable_zt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrat β) :
    Measurable (zt f b β) := by
  have hF : Measurable (uncurry fun y x => β x * f x y * ((1 + b) * sg x y - 1)) := by
    have := measurable_sg; have := hf.meas2; have := hβ.1
    show Measurable (fun p : ℝ × ℝ => β p.2 * f p.2 p.1 * ((1 + b) * sg p.2 p.1 - 1))
    fun_prop
  have := (hF.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  show Measurable (fun y => zt f b β y)
  simpa only [zt, ioc_int] using this

theorem abs_Dt_le {f : ℝ → ℝ → ℝ} {M : ℝ} (hM : ∀ x y, |f x y| ≤ M) (b : ℝ) {γ : ℝ → ℝ}
    (hγ : IsStrat γ) (x : ℝ) : |Dt f b γ x| ≤ M * (3 + |b|) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun y => f x y * dpay b (γ y) x y) (C := M * (3 + |b|)) (fun y _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM x y) (abs_dpay_le b (hγ.2 y) x y) (abs_nonneg _)
        ((abs_nonneg _).trans (hM x y)))
  simpa [Dt, Real.norm_eq_abs] using this

theorem abs_zt_le {f : ℝ → ℝ → ℝ} {M : ℝ} (hM : ∀ x y, |f x y| ≤ M) (b : ℝ) {β : ℝ → ℝ}
    (hβ : IsStrat β) (y : ℝ) : |zt f b β y| ≤ 1 * M * (2 + |b|) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x => β x * f x y * ((1 + b) * sg x y - 1)) (C := 1 * M * (2 + |b|)) (fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (abs_strat_le hβ x) (hM x y) (abs_nonneg _) zero_le_one)
        (abs_kernel_le b x y) (abs_nonneg _)
        (mul_nonneg zero_le_one ((abs_nonneg _).trans (hM x y))))
  simpa [zt, Real.norm_eq_abs] using this

theorem bm_beta_Dt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) : BM (fun x => β x * Dt f b γ x) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨hβ.1.mul (measurable_Dt hf b hγ), 1 * (M * (3 + |b|)), fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (abs_strat_le hβ x) (abs_Dt_le hM b hγ x) (abs_nonneg _) zero_le_one

theorem bm_gamma_zt {f : ℝ → ℝ → ℝ} (hf : Dens f) (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β)
    (hγ : IsStrat γ) : BM (fun y => γ y * zt f b β y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨hγ.1.mul (measurable_zt hf b hβ), 1 * (1 * M * (2 + |b|)), fun y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (abs_strat_le hγ y) (abs_zt_le hM b hβ y) (abs_nonneg _) zero_le_one

/-! ### The shares density -/

/-- The joint density of two coordinates `(X₁, X₂)` of a point distributed uniformly on the
simplex `{x ∈ ℝᴺ : x ≥ 0, ∑ xᵢ = 1}`, for `N ≥ 3`:
`(N-1)(N-2)(1-x-y)^(N-3)` on the triangle `x, y ≥ 0`, `x + y ≤ 1`, and `0` elsewhere.
For `N = 3` it is `2` on the triangle. -/
def shareDens (N : ℕ) (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ((N:ℝ) - 1) * ((N:ℝ) - 2) * (1 - x - y) ^ (N - 3) else 0

theorem shareDens_symm (N : ℕ) (x y : ℝ) : shareDens N x y = shareDens N y x := by
  unfold shareDens
  have e : (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ (0 ≤ y ∧ 0 ≤ x ∧ y + x ≤ 1) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩
  simp_rw [e]
  congr 1; ring_nf

theorem shareDens_nonneg {N : ℕ} (hN : 3 ≤ N) (x y : ℝ) : 0 ≤ shareDens N x y := by
  unfold shareDens
  have h1 : (3:ℝ) ≤ N := by exact_mod_cast hN
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg (by linarith) _)
  · exact le_rfl

theorem shareDens_dens {N : ℕ} (hN : 3 ≤ N) : Dens (shareDens N) := by
  have h1 : (3:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ((N:ℝ) - 1) * ((N:ℝ) - 2), fun x y => ?_⟩
  · unfold shareDens
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact ((measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)))
  · rw [abs_of_nonneg (shareDens_nonneg hN x y)]
    unfold shareDens
    split_ifs with h
    · refine mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith))
        (pow_le_one₀ (by linarith [h.2.2]) (by linarith [h.1, h.2.1]))
    · exact mul_nonneg (by linarith) (by linarith)

end

end VNGeneral.SharesGame
