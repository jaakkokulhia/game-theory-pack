import KuhnLean.KNGaps.NewmanContEq

/-!
# Newman's continuous model: every arrangement of the bluffs gives the equilibrium

Theorem `thm:cont` of the Newman paper says that the first player "bluffs with the hands in
`[0, a]`, using the bet `s` on a subset of measure `β_s`; these measures add up to `a`", and that this,
with the second player's strategy `γ*` (call `s` iff `y > t_s`), is an equilibrium with the value
`a = 1 - u_b`.  `NewmanContEq.thm_cont` proves it for one arrangement of the bluffs (`bStar`: the
bet `s` on an interval of length `β_s`).  Here it is proved for every arrangement, pure or mixed.

* `thm_cont_any`: let `β` be a strategy of the first player that agrees with `β*` (almost
  everywhere) on the hands in `(a, 1]`, bets with (almost) every hand in `[0, a]`, and bluffs with
  each allowed bet `s` on a measure `∫_0^a β_s = β_s`.  Then `β` wins at least `1 - u_b` against every
  strategy of the second player, `W(β, γ*) = 1 - u_b`, and `γ*` holds every strategy of the first
  player to at most `1 - u_b`: `(β, γ*)` is an equilibrium and the value is `1 - u_b`.
* `bluff_ae`, `thm_cont_any'`: the condition that the first player bets with almost every hand of
  `[0, a]` follows from the others (the measures `β_s` add up to `a`), so it can be dropped.
* `thm_cont_sets`: the paper's wording, with measurable pairwise disjoint sets `B_s ⊆ [0, a]` of
  measure `β_s` (`bSets`: bluff with `s` on `B_s`, play `β*` above `a`); `sets_cover`: their union
  is `[0, a]` up to a null set (automatic).
* Examples: `bStar_conditions` (`β*` satisfies the conditions, so `thm_cont` is the case of
  intervals) and `thm_cont_mixed` (`bMix`: every hand of `[0, a]` bluffs with the bet `s` with
  probability `β_s / a`).

Proof.  Calling the bet `s` with the hand `y` instead of folding adds
`h_s(y) = ∫ β_s(x) k_s(x, y) dx` to the first player's winnings, where `k_s(x, y) = (1+s) sgn(x-y) - 1`
(`term_sub`).  For `y ≤ a` the value bets above `a` contribute `s w_s` and the bluffs at least
`-(s+2) β_s`, so `h_s(y) ≥ s w_s - (s+2) β_s = 0` (`hh_nonneg`), while `γ*` folds there.  For
`y > a` every bluff lies below `y`, so `h_s(y)` does not depend on the arrangement and is the function
of `NewmanContEq.term_ge`, which is `≥ 0` below `t_s` and `≤ 0` above (`hh_above`).  So each bet's
contribution to `W(β, γ)` is at least its contribution to `W(β, γ*)` (`term_le`, `guarantee_any`).
Finally `W(β, γ*) = ∫ φ = 1 - u_b`, since every bluff wins `1 - 2u_b` against `γ*` (`W_any_gStar`).
-/

open MeasureTheory Set Filter Topology intervalIntegral
open KNGaps.NewmanContNum KNGaps.NewmanContGame KNGaps.NewmanContEq
open VNGeneral.Bets (sgn measurable_sgn sgn_cases abs_sgn_le integrable_of_bdd)

noncomputable section

namespace KNGaps.NewmanContAny

variable {b : ℕ∞}

/-! ### Strategies -/

lemma beta_le_one {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) (x : ℝ) : β s x ≤ 1 :=
  ((summable_β hβ x).le_tsum s fun j _ => hβ.2.1 j x).trans (hβ.2.2.2.2 x)

lemma abs_beta_le {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) (x : ℝ) : |β s x| ≤ 1 := by
  rw [abs_of_nonneg (hβ.2.1 s x)]; exact beta_le_one hβ s x

lemma ii_beta {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) (lo hi : ℝ) :
    IntervalIntegrable (β s) volume lo hi :=
  ii_of_bdd (hβ.1 s) 1 (abs_beta_le hβ s) lo hi

lemma summable_beta_mul {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (x : ℝ) :
    Summable fun s : ℕ => ((s : ℝ) + 2) * β s x := by
  have := (hβ.2.2.2.1 x).add ((summable_β hβ x).mul_left 2)
  exact this.congr fun s => by ring

lemma aa_le_one (b : ℕ∞) : aa b ≤ 1 := by unfold aa; linarith [u_pos b]

lemma bet_of_not_allowed {s : ℕ} (hs : ¬ Allowed b s) : bet b s = 0 := by
  unfold Allowed at hs
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; exact bet_zero b
  · exact bet_of_gt (not_le.1 fun h' => hs ⟨by omega, h'⟩)

/-! ### What each bet wins against any strategy of the second player -/

/-- What the bet `s` wins with the hand `x` against the strategy `γ`. -/
def Pg (γ : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) : ℝ := ∫ y, betPay s (γ s y) x y ∂μ

lemma integrable_betPay {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) (x : ℝ) :
    Integrable (fun y => betPay s (γ s y) x y) μ :=
  integrable_of_bdd (measurable_betPay s (hγ s).1 x) _ fun y =>
    abs_betPay_le s ((hγ s).2 y).1 ((hγ s).2 y).2 x y

lemma abs_Pg_le {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) (x : ℝ) : |Pg γ s x| ≤ s + 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := (s : ℝ) + 2)
    (f := fun y => betPay s (γ s y) x y)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact abs_betPay_le s ((hγ s).2 y).1 ((hγ s).2 y).2 x y)
  rw [μ_real_univ, mul_one, Real.norm_eq_abs] at h
  exact h

lemma measurable_Pg {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) : Measurable (Pg γ s) := by
  have hm : Measurable fun q : ℝ × ℝ => betPay s (γ s q.2) q.1 q.2 := by
    unfold betPay
    have hg : Measurable fun q : ℝ × ℝ => γ s q.2 := (hγ s).1.comp measurable_snd
    exact (measurable_const.sub hg).add (hg.mul (measurable_const.mul measurable_sgn_sub))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- What the first player's strategy `β` wins with the hand `x` against any strategy `γ`
(`NewmanContGame.inner_eq` is the case `γ = γ*`). -/
lemma inner_gen {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, payoff β γ x y = (1 - ∑' s, β s x) * (2 * x - 1) + ∑' s, β s x * Pg γ s x := by
  have hβs := summable_β hβ x
  have hB := summable_beta_mul hβ x
  obtain ⟨-, hnn, -, -, -⟩ := hβ
  set T := ∑' s, β s x with hT
  let H : ℕ → ℝ → ℝ := fun s y =>
    (if s = 0 then (1 - T) * sgn (x - y) else 0) + β s x * betPay s (γ s y) x y
  have hHm : ∀ s, Measurable (H s) := fun s => by
    have h1 : Measurable fun y => sgn (x - y) := measurable_sgn.comp (measurable_const.sub measurable_id)
    have h2 := measurable_betPay s (hγ s).1 x
    exact (Measurable.ite (MeasurableSet.const _) (measurable_const.mul h1) measurable_const).add
      (measurable_const.mul h2)
  let B : ℕ → ℝ := fun s => (if s = 0 then |1 - T| else 0) + ((s : ℝ) + 2) * β s x
  have hHB : ∀ s y, |H s y| ≤ B s := fun s y => by
    have h1 := abs_betPay_le s ((hγ s).2 y).1 ((hγ s).2 y).2 x y
    have h2 := abs_sgn_le (x - y)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · rw [abs_mul]; nlinarith [abs_nonneg (1 - T)]
      · simp
    · rw [abs_mul, abs_of_nonneg (hnn s x)]
      nlinarith [hnn s x]
  have hBs : Summable B := by
    refine Summable.add ?_ hB
    exact summable_of_ne_finset_zero (s := {0}) fun s hs => by
      simp only [Finset.mem_singleton] at hs; simp [hs]
  have hint : ∀ s, Integrable (H s) μ := fun s => integrable_of_bdd (hHm s) (B s) (hHB s)
  have hnorm : Summable fun s => ∫ y, ‖H s y‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun s => integral_nonneg fun y => norm_nonneg _) (fun s => ?_) hBs
    calc ∫ y, ‖H s y‖ ∂μ ≤ ∫ _, B s ∂μ :=
          integral_mono (hint s).norm (integrable_const _) fun y => by
            rw [Real.norm_eq_abs]; exact hHB s y
      _ = B s := by rw [MeasureTheory.integral_const, μ_real_univ, one_smul]
  have hpay : ∀ y, payoff β γ x y = ∑' s, H s y := fun y => by
    have hs1 : Summable fun s => (if s = 0 then (1 - T) * sgn (x - y) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun s hs => by
        simp only [Finset.mem_singleton] at hs; simp [hs]
    have hs2 : Summable fun s => β s x * betPay s (γ s y) x y := by
      refine Summable.of_norm_bounded (g := fun s => ((s : ℝ) + 2) * β s x) hB fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn s x), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_betPay_le s ((hγ s).2 y).1 ((hγ s).2 y).2 x y)
        (hnn s x)
    simp only [H]
    rw [hs1.tsum_add hs2, tsum_ite_eq]
    rfl
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hpay]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm]
  have hterm : ∀ s, ∫ y, H s y ∂μ =
      (if s = 0 then (1 - T) * (2 * x - 1) else 0) + β s x * Pg γ s x := fun s => by
    have hi1 : Integrable (fun y => if s = 0 then (1 - T) * sgn (x - y) else 0) μ := by
      refine integrable_of_bdd ?_ |1 - T| fun y => ?_
      · exact Measurable.ite (MeasurableSet.const _)
          (measurable_const.mul (measurable_sgn.comp (measurable_const.sub measurable_id)))
          measurable_const
      · split_ifs
        · rw [abs_mul]; nlinarith [abs_sgn_le (x - y), abs_nonneg (1 - T)]
        · simp
    have hi2 : Integrable (fun y => β s x * betPay s (γ s y) x y) μ :=
      (integrable_betPay hγ s x).const_mul _
    simp only [H]
    rw [integral_add hi1 hi2, MeasureTheory.integral_const_mul]
    have hc : ∫ y, (if s = 0 then (1 - T) * sgn (x - y) else 0) ∂μ =
        (if s = 0 then (1 - T) * (2 * x - 1) else 0) := by
      split_ifs
      · rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_check hx0 hx1]
      · simp
    rw [hc]
    rfl
  simp_rw [hterm]
  have hs1 : Summable fun s => (if s = 0 then (1 - T) * (2 * x - 1) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun s hs => by
      simp only [Finset.mem_singleton] at hs; simp [hs]
  have hs2 : Summable fun s => β s x * Pg γ s x := by
    refine Summable.of_norm_bounded (g := fun s => ((s : ℝ) + 2) * β s x) hB fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn s x), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_Pg_le hγ s x) (hnn s x)
  rw [hs1.tsum_add hs2, tsum_ite_eq]

/-! ### `W(β, γ)` bet by bet -/

/-- The part of `W(β, γ)` that comes from the bet `s`, with the checks' `2x - 1` spread over the
bets: `∫ payoff dy = (2x - 1) + ∑_s β_s(x) (P_s(x) - (2x - 1))`. -/
def Gt (β γ : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  (if s = 0 then 2 * x - 1 else 0) + β s x * (Pg γ s x - (2 * x - 1))

lemma inner_tsum {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∫ y in (0 : ℝ)..1, payoff β γ x y = ∑' s, Gt β γ s x := by
  rw [inner_gen hβ hγ hx0 hx1]
  have hβs := summable_β hβ x
  have hs2 : Summable fun s => β s x * Pg γ s x := by
    refine Summable.of_norm_bounded (g := fun s => ((s : ℝ) + 2) * β s x) (summable_beta_mul hβ x)
      fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ.2.1 s x), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_Pg_le hγ s x) (hβ.2.1 s x)
  have hs1 : Summable fun s => (if s = 0 then 2 * x - 1 else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun s hs => by
      simp only [Finset.mem_singleton] at hs; simp [hs]
  have hs3 : Summable fun s => β s x * (Pg γ s x - (2 * x - 1)) :=
    (hs2.sub (hβs.mul_right (2 * x - 1))).congr fun s => by ring
  unfold Gt
  rw [hs1.tsum_add hs3, tsum_ite_eq]
  have : ∑' s, β s x * (Pg γ s x - (2 * x - 1)) =
      ∑' s, β s x * Pg γ s x - (∑' s, β s x) * (2 * x - 1) := by
    rw [← tsum_mul_right, ← hs2.tsum_sub (hβs.mul_right _)]
    congr 1; funext s; ring
  rw [this]; ring

lemma abs_Gt_le {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) (s : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Gt β γ s x| ≤ (if s = 0 then 1 else 0) + ((s : ℝ) + 3) * β s x := by
  unfold Gt
  have h1 := abs_Pg_le hγ s x
  have h2 : |2 * x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h0 := hβ.2.1 s x
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact h2
    · simp
  · rw [abs_mul, abs_of_nonneg h0]
    have : |Pg γ s x - (2 * x - 1)| ≤ (s : ℝ) + 3 := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (Pg γ s x - (2 * x - 1))]

lemma measurable_Gt {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) (s : ℕ) :
    Measurable (Gt β γ s) := by
  unfold Gt
  have h1 : Measurable fun x : ℝ => 2 * x - 1 := by fun_prop
  exact (Measurable.ite (MeasurableSet.const _) h1 measurable_const).add
    ((hβ.1 s).mul ((measurable_Pg hγ s).sub h1))

lemma integrable_Gt {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) (s : ℕ) :
    Integrable (Gt β γ s) μ := by
  refine Integrable.of_bound (measurable_Gt hβ hγ s).aestronglyMeasurable (1 + ((s : ℝ) + 3)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_Gt_le hβ hγ s hx.1.le hx.2).trans ?_
  have := beta_le_one hβ s x
  have := hβ.2.1 s x
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  split_ifs <;> nlinarith

lemma integrable_beta {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) : Integrable (β s) μ :=
  integrable_of_bdd (hβ.1 s) 1 (abs_beta_le hβ s)

lemma integral_norm_Gt_le {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) (s : ℕ) :
    ∫ x, ‖Gt β γ s x‖ ∂μ ≤ (if s = 0 then 1 else 0) + ((s : ℝ) + 3) * ∫ x, β s x ∂μ := by
  calc ∫ x, ‖Gt β γ s x‖ ∂μ ≤ ∫ x, ((if s = 0 then (1 : ℝ) else 0) + ((s : ℝ) + 3) * β s x) ∂μ := by
        refine integral_mono_ae (integrable_Gt hβ hγ s).norm
          ((integrable_const _).add ((integrable_beta hβ s).const_mul _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]; exact abs_Gt_le hβ hγ s hx.1.le hx.2
    _ = (if s = 0 then 1 else 0) + ((s : ℝ) + 3) * ∫ x, β s x ∂μ := by
        rw [integral_add (integrable_const _) ((integrable_beta hβ s).const_mul _), MeasureTheory.integral_const,
          μ_real_univ, one_smul, MeasureTheory.integral_const_mul]

lemma summable_ite_zero (c : ℝ) : Summable fun s : ℕ => (if s = 0 then c else 0) :=
  summable_of_ne_finset_zero (s := {0}) fun s hs => by
    simp only [Finset.mem_singleton] at hs; simp [hs]

lemma summable_Gt {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ)
    (hS : Summable fun s : ℕ => ((s : ℝ) + 3) * ∫ x, β s x ∂μ) :
    Summable fun s => ∫ x, Gt β γ s x ∂μ :=
  Summable.of_norm_bounded ((summable_ite_zero 1).add hS) fun s =>
    (MeasureTheory.norm_integral_le_integral_norm _).trans (integral_norm_Gt_le hβ hγ s)

/-- `W(β, γ) = ∑_s ∫ G_s`, when the first player's bets have a summable stake. -/
lemma W_eq_tsum {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ)
    (hS : Summable fun s : ℕ => ((s : ℝ) + 3) * ∫ x, β s x ∂μ) :
    W β γ = ∑' s, ∫ x, Gt β γ s x ∂μ := by
  have hsum : Summable fun s => ∫ x, ‖Gt β γ s x‖ ∂μ :=
    Summable.of_nonneg_of_le (fun s => integral_nonneg fun x => norm_nonneg _)
      (integral_norm_Gt_le hβ hγ) ((summable_ite_zero 1).add hS)
  unfold W
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_tsum_of_summable_integral_norm (integrable_Gt hβ hγ) hsum]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact inner_tsum hβ hγ hx.1.le hx.2

/-! ### Each bet: the effect of a call -/

/-- `k_s(x, y) = (1+s) sgn(x - y) - 1`: what a call of the bet `s` adds to the first player's
winnings with the hands `x`, `y`. -/
def kk (s : ℕ) (x y : ℝ) : ℝ := (1 + (s : ℝ)) * sgn (x - y) - 1

lemma betPay_eq (s : ℕ) (g x y : ℝ) : betPay s g x y = 1 + g * kk s x y := by
  unfold betPay kk; ring

lemma abs_kk_le (s : ℕ) (x y : ℝ) : |kk s x y| ≤ s + 2 := by
  unfold kk
  have h3 := abs_sgn_le (x - y)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + s), abs_one]
  nlinarith

lemma kk_ge (s : ℕ) (x y : ℝ) : -((s : ℝ) + 2) ≤ kk s x y := by
  have := abs_kk_le s x y; rw [abs_le] at this; linarith

lemma kk_of_lt (s : ℕ) {x y : ℝ} (h : x < y) : kk s x y = -((s : ℝ) + 2) := by
  have h' : x - y < 0 := sub_neg.2 h
  have : sgn (x - y) = -1 := by simp [sgn, h', not_lt.2 h'.le]
  unfold kk; rw [this]; ring

lemma measurable_kk (s : ℕ) : Measurable fun q : ℝ × ℝ => kk s q.1 q.2 := by
  unfold kk; exact (measurable_const.mul measurable_sgn_sub).sub measurable_const

lemma abs_beta_kk_le {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) (x y : ℝ) :
    |β s x * kk s x y| ≤ (s : ℝ) + 2 := by
  rw [abs_mul]
  have := mul_le_mul (abs_beta_le hβ s x) (abs_kk_le s x y) (abs_nonneg _) zero_le_one
  linarith

lemma ii_beta_kk {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (s : ℕ) (y lo hi : ℝ) :
    IntervalIntegrable (fun x => β s x * kk s x y) volume lo hi :=
  ii_of_bdd ((hβ.1 s).mul ((measurable_kk s).comp (measurable_id.prodMk measurable_const))) _
    (fun x => abs_beta_kk_le hβ s x y) lo hi

/-- `h_s(y) = ∫ β_s(x) k_s(x, y) dx`: what calling the bet `s` with the hand `y` instead of folding
adds to the first player's winnings. -/
def hh (β : ℕ → ℝ → ℝ) (s : ℕ) (y : ℝ) : ℝ := ∫ x, β s x * kk s x y ∂μ

/-- The difference that `γ` makes for the bet `s`, compared with `γ*`. -/
lemma term_sub {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ) (s : ℕ) :
    ∫ x, Gt β γ s x ∂μ - ∫ x, Gt β (gStar b) s x ∂μ =
      ∫ y, (γ s y - gStar b s y) * hh β s y ∂μ := by
  let D : ℝ → ℝ → ℝ := fun x y => β s x * ((γ s y - gStar b s y) * kk s x y)
  have hDm : Measurable (Function.uncurry D) := by
    show Measurable fun q : ℝ × ℝ => β s q.1 * ((γ s q.2 - gStar b s q.2) * kk s q.1 q.2)
    exact ((hβ.1 s).comp measurable_fst).mul ((((hγ s).1.comp measurable_snd).sub
      ((measurable_gStar b s).comp measurable_snd)).mul (measurable_kk s))
  have hDb : ∀ q : ℝ × ℝ, |Function.uncurry D q| ≤ (s : ℝ) + 2 := fun q => by
    simp only [Function.uncurry, D]
    have h1 := (hγ s).2 q.2
    have h2 := gStar_mem b s q.2
    have hg : |γ s q.2 - gStar b s q.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul hg (abs_kk_le s q.1 q.2) (abs_nonneg _) zero_le_one
    have h4 := mul_le_mul (abs_beta_le hβ s q.1) h3 (by positivity) zero_le_one
    linarith
  have hDi : Integrable (Function.uncurry D) (μ.prod μ) := integrable_of_bdd hDm _ hDb
  have hx : ∀ x, Gt β γ s x - Gt β (gStar b) s x = ∫ y, D x y ∂μ := fun x => by
    have hP : Pg γ s x - Pg (gStar b) s x = ∫ y, (γ s y - gStar b s y) * kk s x y ∂μ := by
      unfold Pg
      rw [← integral_sub (integrable_betPay hγ s x) (integrable_betPay (isStrat2_gStar b) s x)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [betPay_eq]; ring
    have : Gt β γ s x - Gt β (gStar b) s x = β s x * (Pg γ s x - Pg (gStar b) s x) := by
      unfold Gt; ring
    rw [this, hP, ← MeasureTheory.integral_const_mul]
  have hy : ∀ y, ∫ x, D x y ∂μ = (γ s y - gStar b s y) * hh β s y := fun y => by
    simp only [hh, D, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  rw [← integral_sub (integrable_Gt hβ hγ s) (integrable_Gt hβ (isStrat2_gStar b) s)]
  simp_rw [hx]
  rw [integral_integral_swap hDi]
  simp_rw [hy]

/-! ### `h_s` for a strategy that plays `β*` above `a` -/

/-- Above `a`, `β*_s` (`s ≥ 1`) is the indicator of `(v_{s-1}, v_s]`. -/
lemma bStar_above (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : aa b < x) :
    bStar b s x = (Ioc (v b (s - 1)) (v b s)).indicator 1 x := by
  have hiff : act b x = s ↔ x ∈ Ioc (v b (s - 1)) (v b s) := by
    have h : x ∈ act b ⁻¹' {s} ↔ x ∈ Ioc (p b (s - 1)) (p b s) ∪ Ioc (v b (s - 1)) (v b s) := by
      rw [act_preimage hb hs]
    simp only [mem_preimage, mem_singleton_iff, mem_union] at h
    rw [h]
    constructor
    · rintro (h1 | h1)
      · exact absurd (h1.2.trans (p_le_aa hb s)) (not_le.2 hx)
      · exact h1
    · exact Or.inr
  by_cases h : x ∈ Ioc (v b (s - 1)) (v b s)
  · rw [indicator_of_mem h, Pi.one_apply, bStar, ite_eq_left ⟨by omega, hiff.2 h⟩]
  · rw [indicator_of_notMem h, bStar, ite_eq_right (fun h' => h (hiff.1 h'.2))]

/-- `∫_a^1 β*_s f = ∫_{v_{s-1}}^{v_s} f` for `s ≥ 1`. -/
lemma integral_above (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) (f : ℝ → ℝ) :
    ∫ x in aa b..1, bStar b s x * f x = ∫ x in v b (s - 1)..v b s, f x := by
  have hsub : Ioc (v b (s - 1)) (v b s) ⊆ Ioc (aa b) 1 := fun x hx =>
    ⟨((aa_lt_cc b).trans_le (cc_le_v hb (s - 1))).trans hx.1, hx.2.trans (v_le_one b s)⟩
  rw [intervalIntegral.integral_of_le (aa_le_one b),
    intervalIntegral.integral_of_le (v_mono b (Nat.sub_le s 1)),
    setIntegral_congr_fun measurableSet_Ioc (g := (Ioc (v b (s - 1)) (v b s)).indicator f)
      fun x hx => ?_, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub]
  rw [bStar_above hb hs hx.1]
  by_cases h : x ∈ Ioc (v b (s - 1)) (v b s)
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

lemma hh_eq (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x) {s : ℕ} (hs : 1 ≤ s)
    (y : ℝ) :
    hh β s y = (∫ x in (0 : ℝ)..aa b, β s x * kk s x y) + kint s (v b (s - 1)) (v b s) y := by
  unfold hh
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← integral_add_adjacent_intervals (ii_beta_kk hβ s y 0 (aa b)) (ii_beta_kk hβ s y (aa b) 1)]
  congr 1
  rw [intervalIntegral.integral_congr_ae (g := fun x => bStar b s x * kk s x y) ?_,
    integral_above hb hs]
  · exact integral_k s _ _ y
  · filter_upwards [habove s] with x hx hx'
    rw [uIoc_of_le (aa_le_one b)] at hx'
    rw [hx hx']

lemma low_ge {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) {s : ℕ}
    (hmeas : ∫ x in (0 : ℝ)..aa b, β s x = bet b s) (y : ℝ) :
    -((s : ℝ) + 2) * bet b s ≤ ∫ x in (0 : ℝ)..aa b, β s x * kk s x y := by
  rw [← hmeas, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (aa_pos b).le ((ii_beta hβ s 0 (aa b)).const_mul _)
    (ii_beta_kk hβ s y 0 (aa b)) fun x _ => ?_
  have := kk_ge s x y
  have := hβ.2.1 s x
  nlinarith

lemma low_eq {β : ℕ → ℝ → ℝ} {s : ℕ} (hmeas : ∫ x in (0 : ℝ)..aa b, β s x = bet b s) {y : ℝ}
    (hy : aa b < y) :
    ∫ x in (0 : ℝ)..aa b, β s x * kk s x y = -((s : ℝ) + 2) * bet b s := by
  rw [← hmeas, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (aa_pos b).le] at hx
  rw [kk_of_lt s (hx.2.trans_lt hy)]; ring

lemma kint_below {s : ℕ} {lo hi y : ℝ} (hle : lo ≤ hi) (hy : y ≤ lo) :
    kint s lo hi y = s * (hi - lo) := by
  unfold kint
  rw [abs_of_nonneg (by linarith : 0 ≤ hi - y), abs_of_nonneg (by linarith : 0 ≤ lo - y)]; ring

lemma kint_above {s : ℕ} {lo hi y : ℝ} (hle : lo ≤ hi) (hy : hi ≤ y) :
    kint s lo hi y = -((s : ℝ) + 2) * (hi - lo) := by
  unfold kint
  rw [abs_of_nonpos (by linarith : hi - y ≤ 0), abs_of_nonpos (by linarith : lo - y ≤ 0)]; ring

/-- With the hands `y ≤ a`, calling never helps the second player: `h_s(y) ≥ 0`. -/
lemma hh_nonneg (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) (s : ℕ) {y : ℝ}
    (hy : y ≤ aa b) : 0 ≤ hh β s y := by
  by_cases hs : Allowed b s
  · rw [hh_eq hb hβ habove hs.1 y, kint_below (v_mono b (Nat.sub_le s 1))
      (hy.trans ((aa_lt_cc b).le.trans (cc_le_v hb _))), v_sub_v]
    have h1 := low_ge hβ (hmeas s hs) y
    have h2 := bet_mul b s
    linarith
  · have h0 : ∀ x, β s x = 0 := fun x => hβ.2.2.1 s x hs
    simp [hh, h0]

/-- For the hands `y > a`, `h_s(y)` does not depend on the arrangement of the bluffs: it is the
function `kint_p + kint_v` of `NewmanContEq.term_ge`. -/
lemma hh_above (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x) {s : ℕ}
    (hs : Allowed b s) (hmeas : ∫ x in (0 : ℝ)..aa b, β s x = bet b s) {y : ℝ} (hy : aa b < y) :
    hh β s y = kint s (p b (s - 1)) (p b s) y + kint s (v b (s - 1)) (v b s) y := by
  rw [hh_eq hb hβ habove hs.1 y, low_eq hmeas hy,
    kint_above (p_mono b (Nat.sub_le s 1)) ((p_le_aa hb s).trans hy.le), p_sub_p hs.1]

lemma diff_nonneg (hb : 1 ≤ b) {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) (s : ℕ) (y : ℝ) :
    0 ≤ (γ s y - gStar b s y) * hh β s y := by
  by_cases hs : Allowed b s
  · rcases le_or_gt y (aa b) with hy | hy
    · have hg : gStar b s y = 0 := by
        unfold gStar; rw [ite_eq_right (not_lt.2 (hy.trans (aa_lt_tt b hs.1).le))]
      rw [hg, sub_zero]
      exact mul_nonneg ((hγ s).2 y).1 (hh_nonneg hb hβ habove hmeas s hy)
    · rw [hh_above hb hβ habove hs (hmeas s hs) hy]
      have hrel : ((s : ℝ) + 2) * (p b s - p b (s - 1)) = s * (v b s - v b (s - 1)) := by
        rw [p_sub_p hs.1, v_sub_v, bet_mul]
      have hsg := kint_sign (y := y) (p_mono b (Nat.sub_le s 1)) (v_mono b (Nat.sub_le s 1))
        ((p_le_aa hb s).trans (aa_lt_tt b hs.1).le) (tt_le_v b hs.1) hrel
      have h1 := (hγ s).2 y
      unfold gStar
      split_ifs with ht
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hsg.2 ht.le)
      · exact mul_nonneg (by linarith) (hsg.1 (not_lt.1 ht))
  · have h0 : ∀ x, β s x = 0 := fun x => hβ.2.2.1 s x hs
    simp [hh, h0]

/-- For each bet, `γ*` gives the first player no more than any `γ`. -/
lemma term_le (hb : 1 ≤ b) {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (hγ : IsStrat2 γ)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) (s : ℕ) :
    ∫ x, Gt β (gStar b) s x ∂μ ≤ ∫ x, Gt β γ s x ∂μ := by
  have h := term_sub hβ hγ s
  have : 0 ≤ ∫ y, (γ s y - gStar b s y) * hh β s y ∂μ :=
    integral_nonneg fun y => diff_nonneg hb hβ hγ habove hmeas s y
  linarith

/-! ### The first player's guarantee -/

/-- The first player uses each bet `s` on a measure `β_s + w_s` of hands. -/
lemma integral_beta (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) (s : ℕ) :
    ∫ x, β s x ∂μ = bet b s + w b s := by
  by_cases hs : Allowed b s
  · rw [← intervalIntegral.integral_of_le zero_le_one,
      ← integral_add_adjacent_intervals (ii_beta hβ s 0 (aa b)) (ii_beta hβ s (aa b) 1), hmeas s hs]
    congr 1
    rw [intervalIntegral.integral_congr_ae (g := fun x => bStar b s x * 1) ?_]
    · rw [integral_above hb hs.1, intervalIntegral.integral_const, smul_eq_mul, mul_one, v_sub_v]
    · filter_upwards [habove s] with x hx hx'
      rw [uIoc_of_le (aa_le_one b)] at hx'
      rw [hx hx', mul_one]
  · have h0 : ∀ x, β s x = 0 := fun x => hβ.2.2.1 s x hs
    simp only [h0, integral_zero]
    rw [bet_of_not_allowed hs, zero_add]
    unfold Allowed at hs
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; exact (w_zero b).symm
    · exact (w_of_gt (not_le.1 fun h' => hs ⟨by omega, h'⟩)).symm

lemma summable_three (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) :
    Summable fun s : ℕ => ((s : ℝ) + 3) * ∫ x, β s x ∂μ := by
  simp_rw [integral_beta hb hβ habove hmeas]
  have h1 := (summable_bet_mul hb).add (summable_w_mul hb)
  have h2 := (hasSum_bet hb).summable.add (hasSum_w hb).summable
  exact (h1.add h2).congr fun s => by ring

/-- **The first player's guarantee, for every arrangement of the bluffs**: against every strategy
`γ`, `β` wins at least what it wins against `γ*`. -/
theorem guarantee_any (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) {γ : ℕ → ℝ → ℝ}
    (hγ : IsStrat2 γ) : W β (gStar b) ≤ W β γ := by
  have hS := summable_three hb hβ habove hmeas
  rw [W_eq_tsum hβ (isStrat2_gStar b) hS, W_eq_tsum hβ hγ hS]
  exact Summable.tsum_le_tsum (term_le hb hβ hγ habove hmeas) (summable_Gt hβ (isStrat2_gStar b) hS)
    (summable_Gt hβ hγ hS)

/-! ### The value -/

/-- **Against `γ*`, every arrangement wins `1 - u_b`**: every bluff wins `1 - 2u_b`, as with `β*`. -/
theorem W_any_gStar (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hbluff : ∀ᵐ x ∂volume, x ∈ Icc 0 (aa b) → ∑' s, β s x = 1) :
    W β (gStar b) = 1 - u b := by
  rw [← W_star hb, W_bStar_gStar_eq hb]
  unfold W
  refine intervalIntegral.integral_congr_ae ?_
  have hall : ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → ∀ s, β s x = bStar b s x :=
    (ae_all_iff.2 habove).mono fun x hx hx' s => hx s hx'
  filter_upwards [hall, hbluff, ae_ne (aa b)] with x hA hB ha hx
  rw [uIoc_of_le zero_le_one] at hx
  rcases lt_or_gt_of_ne ha with hxa | hxa
  · -- a bluffing hand: every allowed bet wins `1 - 2u`
    have hT := hB ⟨hx.1.le, hxa.le⟩
    have hP : ∀ s, β s x * Pstar b s x = β s x * (1 - 2 * u b) := fun s => by
      by_cases hs : Allowed b s
      · rw [Pstar_eq, max_eq_left (L_le_bluff b s hxa.le)]
      · rw [hβ.2.2.1 s x hs]; ring
    rw [inner_eq b hβ hx.1.le hx.2]
    simp_rw [hP]
    rw [tsum_mul_right, hT]
    have hact : act b x ≠ 0 := fun h => by
      have := act_zero_mem hb ⟨hx.1, hxa.trans_le (aa_le_one b)⟩ h
      linarith [this.1]
    rw [Mfun, ite_eq_right hact, Pstar_eq, max_eq_left (L_le_bluff b _ hxa.le)]
    ring
  · -- a hand above `a`: `β` plays `β*`
    have hfun : ∀ y, payoff β (gStar b) x y = payoff (bStar b) (gStar b) x y := fun y => by
      unfold payoff; simp only [hA ⟨hxa, hx.2⟩]
    simp_rw [hfun]
    exact inner_bStar hb hx.1.le hx.2

/-! ### Theorem `thm:cont` for every arrangement of the bluffs -/

/-- **Theorem `thm:cont`, every arrangement of the bluffs.**  Let `β` be a strategy of the first
player (`IsStrat1`: measurable betting probabilities, only allowed bets, finite expected bet at each
hand) such that
* above `a` it is the paper's strategy `β*` (check on `(a, c]`, bet `s` on `(v_{s-1}, v_s]`), for
  almost every hand;
* it bets with almost every hand of `[0, a]`;
* it bluffs with each allowed bet `s` on a measure `∫_0^a β_s = β_s` of hands.

Then against `γ*` (call `s` iff `y > t_s`) it wins exactly `1 - u_b`, it wins at least `1 - u_b`
against every strategy of the second player, and `γ*` holds every strategy of the first player to
at most `1 - u_b`: `(β, γ*)` is an equilibrium, and the value is `V_b = a_b = 1 - u_b`. -/
theorem thm_cont_any (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hbluff : ∀ᵐ x ∂volume, x ∈ Icc 0 (aa b) → ∑' s, β s x = 1)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) :
    IsStrat2 (gStar b) ∧ W β (gStar b) = 1 - u b ∧
      (∀ γ, IsStrat2 γ → 1 - u b ≤ W β γ) ∧
      (∀ β', IsStrat1 b β' → W β' (gStar b) ≤ 1 - u b) := by
  have hW := W_any_gStar hb hβ habove hbluff
  exact ⟨isStrat2_gStar b, hW, fun γ hγ => hW.symm.le.trans (guarantee_any hb hβ habove hmeas hγ),
    fun β' hβ' => second_guarantee hb hβ'⟩

/-- The measures `β_s` add up to `a`; so a strategy that bluffs with each allowed bet `s` on a
measure `β_s` of hands in `[0, a]` bets with almost every hand of `[0, a]`. -/
lemma bluff_ae (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) :
    ∀ᵐ x ∂volume, x ∈ Icc 0 (aa b) → ∑' s, β s x = 1 := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 (aa b)) with hν
  have hint : ∀ s, Integrable (β s) ν := fun s => integrable_of_bdd (hβ.1 s) 1 (abs_beta_le hβ s)
  have hval : ∀ s, ∫ x, β s x ∂ν = bet b s := fun s => by
    rw [hν, ← intervalIntegral.integral_of_le (aa_pos b).le]
    by_cases hs : Allowed b s
    · exact hmeas s hs
    · have h0 : ∀ x, β s x = 0 := fun x => hβ.2.2.1 s x hs
      simp only [h0, intervalIntegral.integral_zero]
      exact (bet_of_not_allowed hs).symm
  have hsum : Summable fun s => ∫ x, ‖β s x‖ ∂ν := by
    have : (fun s => ∫ x, ‖β s x‖ ∂ν) = bet b := funext fun s => by
      rw [← hval s]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (hβ.2.1 s x)]
    rw [this]; exact (hasSum_bet hb).summable
  have hT : ∫ x, ∑' s, β s x ∂ν = aa b := by
    rw [← integral_tsum_of_summable_integral_norm hint hsum]
    simp_rw [hval]; exact (hasSum_bet hb).tsum_eq
  have hTm : Measurable fun x => ∑' s, β s x := Measurable.tsum hβ.1
  have hTb : ∀ x, |∑' s, β s x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (tsum_nonneg fun s => hβ.2.1 s x)]; exact hβ.2.2.2.2 x
  have hTi : Integrable (fun x => ∑' s, β s x) ν := integrable_of_bdd hTm 1 hTb
  have hν1 : ν.real univ = aa b := by
    rw [hν, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Ioc_of_le (aa_pos b).le, sub_zero]
  have h0 : ∫ x, (1 - ∑' s, β s x) ∂ν = 0 := by
    rw [integral_sub (integrable_const 1) hTi, hT, MeasureTheory.integral_const, hν1, smul_eq_mul,
      mul_one, sub_self]
  have hnn : 0 ≤ᵐ[ν] fun x => 1 - ∑' s, β s x :=
    ae_of_all _ fun x => sub_nonneg.2 (hβ.2.2.2.2 x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hTi)).1 h0
  have hz' : ∀ᵐ x ∂volume, x ∈ Ioc 0 (aa b) → 1 - ∑' s, β s x = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).1 hz
  filter_upwards [hz', ae_ne 0] with x hx h0 hxI
  have := hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), hxI.2⟩
  linarith

/-- **Theorem `thm:cont`, every arrangement of the bluffs, without the condition that the first
player bets with almost every hand of `[0, a]`** (it follows from the measures, `bluff_ae`). -/
theorem thm_cont_any' (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β)
    (habove : ∀ s, ∀ᵐ x ∂volume, x ∈ Ioc (aa b) 1 → β s x = bStar b s x)
    (hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, β s x = bet b s) :
    IsStrat2 (gStar b) ∧ W β (gStar b) = 1 - u b ∧
      (∀ γ, IsStrat2 γ → 1 - u b ≤ W β γ) ∧
      (∀ β', IsStrat1 b β' → W β' (gStar b) ≤ 1 - u b) :=
  thm_cont_any hb hβ habove (bluff_ae hb hβ hmeas) hmeas

/-! ### The paper's wording: bluffing sets -/

open Classical in
/-- The first player's strategy that bluffs with the allowed bet `s` on the set `B s` and plays `β*`
above `a`. -/
def bSets (b : ℕ∞) (B : ℕ → Set ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  if x ≤ aa b then (if Allowed b s ∧ x ∈ B s then 1 else 0) else bStar b s x

lemma bSets_high {B : ℕ → Set ℝ} {x : ℝ} (hx : aa b < x) (s : ℕ) : bSets b B s x = bStar b s x := by
  unfold bSets; rw [ite_eq_right (not_le.2 hx)]

lemma bSets_low_eq {B : ℕ → Set ℝ}
    (hBdisj : ∀ r s, Allowed b r → Allowed b s → r ≠ s → Disjoint (B r) (B s)) {x : ℝ}
    (hx : x ≤ aa b) {r : ℕ} (hr : Allowed b r) (hxr : x ∈ B r) (s : ℕ) :
    bSets b B s x = if s = r then 1 else 0 := by
  unfold bSets
  rw [ite_eq_left hx]
  by_cases hsr : s = r
  · subst hsr; rw [ite_eq_left ⟨hr, hxr⟩, ite_eq_left rfl]
  · rw [ite_eq_right hsr, ite_eq_right]
    rintro ⟨hs, hxs⟩
    exact Set.disjoint_left.1 (hBdisj s r hs hr hsr) hxs hxr

lemma bSets_low_zero {B : ℕ → Set ℝ} {x : ℝ} (hx : x ≤ aa b)
    (hno : ¬ ∃ r, Allowed b r ∧ x ∈ B r) (s : ℕ) : bSets b B s x = 0 := by
  unfold bSets; rw [ite_eq_left hx, ite_eq_right fun h => hno ⟨s, h⟩]

lemma isStrat1_bSets (hb : 1 ≤ b) {B : ℕ → Set ℝ} (hBm : ∀ s, Allowed b s → MeasurableSet (B s))
    (hBdisj : ∀ r s, Allowed b r → Allowed b s → r ≠ s → Disjoint (B r) (B s)) :
    IsStrat1 b (bSets b B) := by
  have hS := isStrat1_bStar hb
  refine ⟨fun s => ?_, fun s x => ?_, fun s x hs => ?_, fun x => ?_, fun x => ?_⟩
  · unfold bSets
    refine Measurable.ite measurableSet_Iic (Measurable.ite ?_ measurable_const measurable_const)
      (hS.1 s)
    by_cases hs : Allowed b s
    · simpa [hs] using hBm s hs
    · simp [hs]
  · unfold bSets
    split_ifs
    · norm_num
    · norm_num
    · exact hS.2.1 s x
  · unfold bSets
    split_ifs with h1 h2
    · exact absurd h2.1 hs
    · rfl
    · exact hS.2.2.1 s x hs
  · rcases le_or_gt x (aa b) with hx | hx
    · by_cases hex : ∃ r, Allowed b r ∧ x ∈ B r
      · obtain ⟨r, hr, hxr⟩ := hex
        refine summable_of_ne_finset_zero (s := {r}) fun s hs => ?_
        simp only [Finset.mem_singleton] at hs
        rw [bSets_low_eq hBdisj hx hr hxr, ite_eq_right hs, mul_zero]
      · simp only [bSets_low_zero hx hex, mul_zero]; exact summable_zero
    · simp only [bSets_high hx]; exact hS.2.2.2.1 x
  · rcases le_or_gt x (aa b) with hx | hx
    · by_cases hex : ∃ r, Allowed b r ∧ x ∈ B r
      · obtain ⟨r, hr, hxr⟩ := hex
        simp only [bSets_low_eq hBdisj hx hr hxr]
        rw [tsum_ite_eq]
      · simp only [bSets_low_zero hx hex, tsum_zero]; norm_num
    · simp only [bSets_high hx]; exact hS.2.2.2.2 x

lemma bSets_meas {B : ℕ → Set ℝ} (hBm : ∀ s, Allowed b s → MeasurableSet (B s))
    (hBsub : ∀ s, Allowed b s → B s ⊆ Icc 0 (aa b))
    (hBvol : ∀ s, Allowed b s → volume (B s) = ENNReal.ofReal (bet b s)) {s : ℕ}
    (hs : Allowed b s) : ∫ x in (0 : ℝ)..aa b, bSets b B s x = bet b s := by
  rw [intervalIntegral.integral_of_le (aa_pos b).le,
    setIntegral_congr_fun measurableSet_Ioc (g := (B s).indicator 1) fun x hx => ?_]
  · rw [integral_indicator_one (hBm s hs), measureReal_restrict_apply (hBm s hs)]
    have hset : B s ∩ Ioc 0 (aa b) = B s \ {0} := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2.ne'⟩
      · rintro ⟨h1, h2⟩
        have := hBsub s hs h1
        exact ⟨h1, lt_of_le_of_ne this.1 (Ne.symm h2), this.2⟩
    rw [hset, Measure.real, measure_sdiff_null (measure_singleton 0), hBvol s hs,
      ENNReal.toReal_ofReal (bet_nonneg b s)]
  · unfold bSets
    rw [ite_eq_left hx.2]
    by_cases h : x ∈ B s
    · rw [indicator_of_mem h, Pi.one_apply, ite_eq_left ⟨hs, h⟩]
    · rw [indicator_of_notMem h, ite_eq_right fun h' => h h'.2]

/-- The union of the bluffing sets is `[0, a]` up to a null set: this follows from the measures
(`bluff_ae`), so it need not be assumed. -/
lemma sets_cover (hb : 1 ≤ b) {B : ℕ → Set ℝ} (hBm : ∀ s, Allowed b s → MeasurableSet (B s))
    (hBsub : ∀ s, Allowed b s → B s ⊆ Icc 0 (aa b))
    (hBdisj : ∀ r s, Allowed b r → Allowed b s → r ≠ s → Disjoint (B r) (B s))
    (hBvol : ∀ s, Allowed b s → volume (B s) = ENNReal.ofReal (bet b s)) :
    volume (Icc 0 (aa b) \ ⋃ (s : ℕ) (_ : Allowed b s), B s) = 0 := by
  have hae := bluff_ae hb (isStrat1_bSets hb hBm hBdisj) fun s hs => bSets_meas hBm hBsub hBvol hs
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with x hx hmem
  obtain ⟨hxI, hxU⟩ := hmem
  have hno : ¬ ∃ r, Allowed b r ∧ x ∈ B r := fun ⟨r, hr, hxr⟩ => hxU (mem_iUnion₂.2 ⟨r, hr, hxr⟩)
  have := hx hxI
  simp only [bSets_low_zero hxI.2 hno, tsum_zero] at this
  exact zero_ne_one this

/-- **Theorem `thm:cont` in the paper's wording**: the first player bluffs with each allowed bet `s`
on a measurable set `B_s ⊆ [0, a]` of measure `β_s`, the sets pairwise disjoint (their union is then
`[0, a]` up to a null set, `sets_cover`), and plays `β*` above `a` (`bSets`).  This is a strategy,
it forms an equilibrium with `γ*`, and the value is `1 - u_b`. -/
theorem thm_cont_sets (hb : 1 ≤ b) {B : ℕ → Set ℝ} (hBm : ∀ s, Allowed b s → MeasurableSet (B s))
    (hBsub : ∀ s, Allowed b s → B s ⊆ Icc 0 (aa b))
    (hBdisj : ∀ r s, Allowed b r → Allowed b s → r ≠ s → Disjoint (B r) (B s))
    (hBvol : ∀ s, Allowed b s → volume (B s) = ENNReal.ofReal (bet b s)) :
    IsStrat1 b (bSets b B) ∧ IsStrat2 (gStar b) ∧ W (bSets b B) (gStar b) = 1 - u b ∧
      (∀ γ, IsStrat2 γ → 1 - u b ≤ W (bSets b B) γ) ∧
      (∀ β', IsStrat1 b β' → W β' (gStar b) ≤ 1 - u b) := by
  have h1 := isStrat1_bSets hb hBm hBdisj
  exact ⟨h1, thm_cont_any' hb h1 (fun s => ae_of_all _ fun x hx => bSets_high hx.1 s)
    fun s hs => bSets_meas hBm hBsub hBvol hs⟩

/-! ### Examples: the paper's arrangement and a mixed one -/

/-- Below `a`, `β*_s` (`s ≥ 1`) is the indicator of `(p_{s-1}, p_s]`. -/
lemma bStar_below (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : x ≤ aa b) :
    bStar b s x = (Ioc (p b (s - 1)) (p b s)).indicator 1 x := by
  have hiff : act b x = s ↔ x ∈ Ioc (p b (s - 1)) (p b s) := by
    have h : x ∈ act b ⁻¹' {s} ↔ x ∈ Ioc (p b (s - 1)) (p b s) ∪ Ioc (v b (s - 1)) (v b s) := by
      rw [act_preimage hb hs]
    simp only [mem_preimage, mem_singleton_iff, mem_union] at h
    rw [h]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · exact absurd ((aa_lt_cc b).trans_le ((cc_le_v hb (s - 1)).trans h1.1.le)) (not_lt.2 hx)
    · exact Or.inl
  by_cases h : x ∈ Ioc (p b (s - 1)) (p b s)
  · rw [indicator_of_mem h, Pi.one_apply, bStar, ite_eq_left ⟨by omega, hiff.2 h⟩]
  · rw [indicator_of_notMem h, bStar, ite_eq_right (fun h' => h (hiff.1 h'.2))]

/-- The paper's strategy `β*` satisfies the conditions of `thm_cont_any` (the first, agreeing with
`β*` above `a`, trivially), so `thm_cont` is the case of intervals. -/
theorem bStar_conditions (hb : 1 ≤ b) :
    (∀ᵐ x ∂volume, x ∈ Icc 0 (aa b) → ∑' s, bStar b s x = 1) ∧
      (∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, bStar b s x = bet b s) := by
  have hmeas : ∀ s, Allowed b s → ∫ x in (0 : ℝ)..aa b, bStar b s x = bet b s := fun s hs => by
    have hsub : Ioc (p b (s - 1)) (p b s) ⊆ Ioc 0 (aa b) := fun x hx =>
      ⟨(p_nonneg b _).trans_lt hx.1, hx.2.trans (p_le_aa hb s)⟩
    rw [intervalIntegral.integral_of_le (aa_pos b).le,
      setIntegral_congr_fun measurableSet_Ioc (g := (Ioc (p b (s - 1)) (p b s)).indicator 1)
        fun x hx => bStar_below hb hs.1 hx.2,
      integral_indicator_one measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.2 hsub, Real.volume_real_Ioc_of_le (p_mono b (Nat.sub_le s 1)), p_sub_p hs.1]
  exact ⟨bluff_ae hb (isStrat1_bStar hb) hmeas, hmeas⟩

/-- A mixed arrangement: with every hand of `[0, a]` the first player bluffs with the bet `s` with
probability `β_s / a`; above `a` it plays `β*`. -/
def bMix (b : ℕ∞) (s : ℕ) (x : ℝ) : ℝ := if x ≤ aa b then bet b s / aa b else bStar b s x

lemma isStrat1_bMix (hb : 1 ≤ b) : IsStrat1 b (bMix b) := by
  have hS := isStrat1_bStar hb
  have ha := aa_pos b
  refine ⟨fun s => ?_, fun s x => ?_, fun s x hs => ?_, fun x => ?_, fun x => ?_⟩
  · exact Measurable.ite measurableSet_Iic measurable_const (hS.1 s)
  · unfold bMix; split_ifs
    · exact div_nonneg (bet_nonneg b s) ha.le
    · exact hS.2.1 s x
  · unfold bMix; split_ifs
    · rw [bet_of_not_allowed hs, zero_div]
    · exact hS.2.2.1 s x hs
  · unfold bMix; split_ifs
    · have h : Summable fun s : ℕ => (s : ℝ) * bet b s :=
        Summable.of_nonneg_of_le (fun s => mul_nonneg (Nat.cast_nonneg s) (bet_nonneg b s))
          (fun s => mul_le_mul_of_nonneg_right (by linarith) (bet_nonneg b s)) (summable_bet_mul hb)
      exact (h.div_const (aa b)).congr fun s => by ring
    · exact hS.2.2.2.1 x
  · unfold bMix; split_ifs
    · rw [tsum_div_const, (hasSum_bet hb).tsum_eq, div_self ha.ne']
    · exact hS.2.2.2.2 x

/-- **The mixed arrangement `bMix` is optimal too**: it forms an equilibrium with `γ*`, and the
value is `1 - u_b`. -/
theorem thm_cont_mixed (hb : 1 ≤ b) :
    IsStrat1 b (bMix b) ∧ IsStrat2 (gStar b) ∧ W (bMix b) (gStar b) = 1 - u b ∧
      (∀ γ, IsStrat2 γ → 1 - u b ≤ W (bMix b) γ) ∧
      (∀ β', IsStrat1 b β' → W β' (gStar b) ≤ 1 - u b) := by
  have h1 := isStrat1_bMix hb
  refine ⟨h1, thm_cont_any' hb h1 (fun s => ae_of_all _ fun x hx => ?_) fun s _ => ?_⟩
  · unfold bMix; rw [ite_eq_right (not_le.2 hx.1)]
  · rw [intervalIntegral.integral_congr (g := fun _ => bet b s / aa b) fun x hx => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ (aa_pos b).ne']
    · rw [uIcc_of_le (aa_pos b).le] at hx
      unfold bMix; rw [ite_eq_left hx.2]

end KNGaps.NewmanContAny
