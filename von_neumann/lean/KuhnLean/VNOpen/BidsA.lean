import KuhnLean.VNOpen.HandGame

/-!
# Several simultaneous bids: the game, the strategies with thresholds and their gains

The definitions and lemmas for `KuhnLean.VNOpen.Bids`, which proves Corollary `oq:cor:discrete` (a)
and Proposition `oq:prop:order` of the paper *Solutions to twenty-eight problems on von Neumann
poker*.

Two players with independent hands bid one of the amounts `a_1 > a_2 > … > a_m > 0` at the same
time. If the bids are equal, the higher hand wins the amount bid and equal hands pay nothing. If the
bids differ, the player with the lower bid cannot see the higher bid (Section 19.13 of the book) and
loses the amount of that player's own bid.

**Here the bids are numbered from `0`.** In the theorems there are `m + 1` bids
`a : Fin (m + 1) → ℝ`: the highest is `a 0`, the paper's `a_1`, and the lowest is `a (Fin.last m)`.
For `ν : Fin m` the bid `a ν.succ` runs through the bids below the highest, the paper's `a_ν` with
`2 ≤ ν ≤ m`, and `a ν.castSucc` is the next higher bid, the paper's `a_{ν-1}`. The thresholds are
`z : Fin (m + 1) → ℝ`, of which `z 0` is not used.

Definitions that occur in the statements:

* `game a`: the game as a `HandGame`.
* `IsGood a ρ`: `ρ` is a good strategy of the game with hands uniform on `[0, 1]`;
  `isGood_iff_isEqC`: it forms an equilibrium with itself.
* `IsGoodW a S ρ`: `ρ` is a good strategy of the game with `S` hands; `isGoodW_iff_isEqW`.
* `strat a z`: the strategy with the thresholds `z`.
* `θ a z j`: the total probability of the bid `a j`.
* `mesh a`: the largest difference of neighbouring bids.
* `thr a`: the thresholds of the good strategy, explicitly.

Main lemmas:

* `gain1_strat`: the gain of a bid against a strategy with thresholds, through the integral `W` of
  the weights.
* `cst_eq`, `two_mul_aθ`: at a good strategy with thresholds all bids are equally good with the
  lowest hands, and so `2 a_ν θ_ν = (a_{ν-1} - a_ν) ∑_{μ<ν} θ_μ`.
* `sum_eq_cum`: so `∑_{μ<ν} θ_μ = ∏_{λ≥ν} 2 a_λ / (a_{λ-1} + a_λ)`.
* `W_thr`, `cst_thr`: the thresholds `thr a` give these probabilities.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.Bids

/-! ## The game -/

/-- The game with the simultaneous bids `a 0 > a 1 > …`. Both players bid at the same time. If the
bids are equal, the higher hand wins the amount bid. If they differ, the player with the lower bid
cannot see and loses the amount of that player's own bid. -/
def game {n : ℕ} (a : Fin n → ℝ) : HandGame (Fin n) (Fin n) where
  fold i j := if i < j then a j else if j < i then -a i else 0
  stake i j := if i = j then a i else 0

/-- `ρ` is good in the game with hands uniform on `[0, 1]`: it is a strategy that gains at least the
value `0` of the game against every strategy. -/
def IsGood {n : ℕ} (a : Fin n → ℝ) (ρ : ℝ → Fin n → ℝ) : Prop :=
  IsStrat ρ ∧ ∀ σ, IsStrat σ → 0 ≤ (game a).payC ρ σ

/-- `ρ` is good in the game with the hands `0, …, S - 1`, dealt with replacement: it is a strategy
that gains at least the value `0` of the game against every strategy. -/
def IsGoodW {n : ℕ} (a : Fin n → ℝ) (S : ℕ) (ρ : ℕ → Fin n → ℝ) : Prop :=
  IsMixed S ρ ∧ ∀ σ, IsMixed S σ → 0 ≤ (game a).payW wR S ρ σ

section symmetry

variable {n : ℕ} (a : Fin n → ℝ)

/-- The game is symmetric: exchanging the players changes the sign of the payments. -/
lemma pay_swap {α : Type*} [LinearOrder α] (i j : Fin n) (x y : α) :
    (game a).pay j i y x = -(game a).pay i j x y := by
  unfold HandGame.pay game
  simp only
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.2 h.le, h.ne, h.ne']
  · subst h
    rw [sg_swap x y]; simp
  · simp [h, not_lt.2 h.le, h.ne, h.ne']

lemma gain2_eq_neg (ρ : ℝ → Fin n → ℝ) (q : Fin n) (y : ℝ) :
    (game a).gain2 ρ q y = -(game a).gain1 ρ q y := by
  unfold HandGame.gain2 HandGame.gain1
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [pay_swap a q p y x]; ring

lemma tot2_eq_neg (S : ℕ) (ρ : ℕ → Fin n → ℝ) (q : Fin n) (y : ℕ) :
    (game a).tot2 wR S ρ q y = -(game a).tot1 wR S ρ q y := by
  unfold HandGame.tot1 HandGame.tot2 wR
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul, one_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [pay_swap a q p y x]; ring

variable {a}

lemma payC_swap {ρ σ : ℝ → Fin n → ℝ} (hρ : IsStrat ρ) (hσ : IsStrat σ) :
    (game a).payC σ ρ = -(game a).payC ρ σ := by
  rw [HandGame.payC_eq1 _ hρ, HandGame.payC_eq2 _ hρ hσ, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [gain2_eq_neg, mul_neg, sum_neg_distrib, neg_neg]

lemma payC_self {ρ : ℝ → Fin n → ℝ} (hρ : IsStrat ρ) : (game a).payC ρ ρ = 0 := by
  have := payC_swap (a := a) hρ hρ
  linarith

/-- A good strategy is the same as a strategy that forms an equilibrium with itself. -/
theorem isGood_iff_isEqC (ρ : ℝ → Fin n → ℝ) : IsGood a ρ ↔ (game a).IsEqC ρ ρ := by
  constructor
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, hρ, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rw [payC_self hρ, payC_swap hρ hσ]
      linarith [h σ hσ]
    · rw [payC_self hρ]; exact h σ hσ
  · rintro ⟨hρ, -, -, h⟩
    refine ⟨hρ, fun σ hσ => ?_⟩
    have := h σ hσ
    rwa [payC_self hρ] at this

/-- The value of the game is `0`: at every equilibrium the first player's expected payment is
`0`. -/
theorem value_eq_zero {ρ σ : ℝ → Fin n → ℝ} (h : (game a).IsEqC ρ σ) : (game a).payC ρ σ = 0 := by
  have h1 := h.best1 σ h.strat2
  have h2 := h.best2 ρ h.strat1
  rw [payC_self h.strat2] at h1
  rw [payC_self h.strat1] at h2
  linarith

/-- Two good strategies form an equilibrium. -/
lemma IsGood.isEqC {ρ σ : ℝ → Fin n → ℝ} (hρ : IsGood a ρ) (hσ : IsGood a σ) :
    (game a).IsEqC ρ σ := by
  have h1 := hρ.2 σ hσ.1
  have h2 := hσ.2 ρ hρ.1
  have h3 := payC_swap (a := a) hρ.1 hσ.1
  have h4 : (game a).payC ρ σ = 0 := by linarith
  refine ⟨hρ.1, hσ.1, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have h5 := hσ.2 ξ hξ
    have h6 := payC_swap (a := a) hξ hσ.1
    linarith
  · rw [h4]; exact hρ.2 ξ hξ

lemma payW_swap (S : ℕ) (ρ σ : ℕ → Fin n → ℝ) :
    (game a).payW wR S σ ρ = -(game a).payW wR S ρ σ := by
  unfold HandGame.payW wR
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [one_mul, one_mul, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [pay_swap a p q x y]; ring

lemma payW_self (S : ℕ) (ρ : ℕ → Fin n → ℝ) : (game a).payW wR S ρ ρ = 0 := by
  have := payW_swap (a := a) S ρ ρ
  linarith

/-- With finitely many hands too, a good strategy is the same as a strategy that forms an
equilibrium with itself. -/
theorem isGoodW_iff_isEqW (S : ℕ) (ρ : ℕ → Fin n → ℝ) :
    IsGoodW a S ρ ↔ (game a).IsEqW wR S ρ ρ := by
  constructor
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, hρ, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rw [payW_self, payW_swap S ρ σ]
      linarith [h σ hσ]
    · rw [payW_self]; exact h σ hσ
  · rintro ⟨hρ, -, -, h⟩
    refine ⟨hρ, fun σ hσ => ?_⟩
    have := h σ hσ
    rwa [payW_self] at this

/-- A strategy that uses, with every hand, only bids that are best against itself is good. -/
lemma isGood_of_pointwise {ρ : ℝ → Fin n → ℝ} (hρ : IsStrat ρ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ p, ρ x p ≠ 0 → ∀ p',
      (game a).gain1 ρ p' x ≤ (game a).gain1 ρ p x) : IsGood a ρ := by
  rw [isGood_iff_isEqC]
  refine HandGame.isEqC_of_pointwise _ hρ hρ h fun y hy q hq q' => ?_
  rw [gain2_eq_neg, gain2_eq_neg]
  exact neg_le_neg (h y hy q hq q')

/-- A good strategy uses, with almost every hand, only bids that are best against itself. -/
lemma IsGood.ae {ρ : ℝ → Fin n → ℝ} (h : IsGood a ρ) :
    ∀ᵐ x ∂μ01, ∀ p, ρ x p ≠ 0 → ∀ p', (game a).gain1 ρ p' x ≤ (game a).gain1 ρ p x :=
  ((isGood_iff_isEqC ρ).1 h).ae1

/-- With finitely many hands too, a strategy that uses, with every hand, only bids that are best
against itself is good. -/
lemma isGoodW_of_pointwise {S : ℕ} {ρ : ℕ → Fin n → ℝ} (hρ : IsMixed S ρ)
    (h : ∀ x < S, ∀ p, ρ x p ≠ 0 → ∀ p', (game a).tot1 wR S ρ p' x ≤ (game a).tot1 wR S ρ p x) :
    IsGoodW a S ρ := by
  rw [isGoodW_iff_isEqW, HandGame.isEqW_iff]
  refine ⟨hρ, hρ, h, fun y hy q hq q' => ?_⟩
  rw [tot2_eq_neg, tot2_eq_neg]
  exact neg_le_neg (h y hy q hq q')

end symmetry

/-! ## The strategies with thresholds -/

variable {m : ℕ}

/-- The reciprocal of the sum of the reciprocals of the bids that the hand `y` uses: the highest bid
and the bids `i` with `y < z i`. -/
def weight (a z : Fin (m + 1) → ℝ) (y : ℝ) : ℝ := (∑ i with i = 0 ∨ y < z i, (a i)⁻¹)⁻¹

/-- The strategy with the thresholds `z j`, `j ≥ 1` (`z 0` is not used): the hand `y` uses the
highest bid `a 0` and the bids `a j` with `y < z j`, with probabilities inversely proportional to
the bids. -/
def strat (a z : Fin (m + 1) → ℝ) (y : ℝ) (j : Fin (m + 1)) : ℝ :=
  if j = 0 ∨ y < z j then weight a z y / a j else 0

/-- The total probability of the bid `a j` under the strategy with the thresholds `z`. -/
def θ (a z : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ := ∫ y in (0 : ℝ)..1, strat a z y j

/-- The mesh of the bids: the largest difference of neighbouring bids. -/
def mesh (a : Fin (m + 1) → ℝ) : ℝ := ⨆ ν : Fin m, (a ν.castSucc - a ν.succ)

lemma le_mesh (a : Fin (m + 1) → ℝ) (ν : Fin m) : a ν.castSucc - a ν.succ ≤ mesh a :=
  le_ciSup (f := fun ν : Fin m => a ν.castSucc - a ν.succ) (Set.finite_range _).bddAbove ν

/-- The mesh is a maximum. -/
lemma mesh_isGreatest (hm : 0 < m) (a : Fin (m + 1) → ℝ) :
    IsGreatest (Set.range fun ν : Fin m => a ν.castSucc - a ν.succ) (mesh a) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hν⟩ := exists_eq_ciSup_of_finite (f := fun ν : Fin m => a ν.castSucc - a ν.succ)
    exact ⟨ν, hν⟩
  · rintro _ ⟨ν, rfl⟩
    exact le_mesh a ν

section strategy

variable {a : Fin (m + 1) → ℝ} (h0 : ∀ i, 0 < a i) (z : Fin (m + 1) → ℝ)

lemma measurableSet_used (j : Fin (m + 1)) : MeasurableSet {y : ℝ | j = 0 ∨ y < z j} := by
  by_cases hj : j = 0
  · simp [hj]
  · have e : {y : ℝ | j = 0 ∨ y < z j} = Set.Iio (z j) := by ext y; simp [hj]
    rw [e]; exact measurableSet_Iio

lemma measurable_weight : Measurable (weight a z) := by
  have e : weight a z = fun y => (∑ i, if i = 0 ∨ y < z i then (a i)⁻¹ else 0)⁻¹ := by
    funext y
    unfold weight
    rw [sum_filter]
  have h : Measurable fun y : ℝ => ∑ i, if i = 0 ∨ y < z i then (a i)⁻¹ else 0 :=
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_used z i) measurable_const measurable_const
  rw [e]
  exact h.inv

lemma measurable_strat (j : Fin (m + 1)) : Measurable fun y => strat a z y j := by
  unfold strat
  exact Measurable.ite (measurableSet_used z j) ((measurable_weight z).div_const _) measurable_const

/-- The behaviour depends only on which thresholds lie above the hand. -/
lemma strat_congr {z : Fin (m + 1) → ℝ} {x x' : ℝ} (h : ∀ ν : Fin m, x < z ν.succ ↔ x' < z ν.succ) :
    strat a z x = strat a z x' := by
  have h' : ∀ i : Fin (m + 1), (i = 0 ∨ x < z i) ↔ (i = 0 ∨ x' < z i) := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ ν => rw [h ν]
  funext j
  unfold strat weight
  simp only [h']

lemma strat_zero (y : ℝ) : strat a z y 0 = weight a z y / a 0 := by simp [strat]

lemma strat_succ (y : ℝ) (ν : Fin m) :
    strat a z y ν.succ = if y < z ν.succ then weight a z y / a ν.succ else 0 := by
  simp [strat, Fin.succ_ne_zero]

include h0

lemma invSum_pos (y : ℝ) : 0 < ∑ i with i = 0 ∨ y < z i, (a i)⁻¹ :=
  sum_pos (fun i _ => inv_pos.2 (h0 i)) ⟨0, by simp⟩

lemma weight_pos (y : ℝ) : 0 < weight a z y := inv_pos.2 (invSum_pos h0 z y)

lemma weight_le (y : ℝ) : weight a z y ≤ a 0 := by
  unfold weight
  rw [inv_le_comm₀ (invSum_pos h0 z y) (h0 0)]
  exact single_le_sum (f := fun i => (a i)⁻¹) (fun i _ => (inv_pos.2 (h0 i)).le) (by simp)

lemma strat_nonneg (y : ℝ) (j : Fin (m + 1)) : 0 ≤ strat a z y j := by
  unfold strat
  split_ifs
  · exact div_nonneg (weight_pos h0 z y).le (h0 j).le
  · exact le_rfl

lemma sum_strat (y : ℝ) : ∑ j, strat a z y j = 1 := by
  unfold strat
  rw [← sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  exact inv_mul_cancel₀ (invSum_pos h0 z y).ne'

/-- The strategy with thresholds is a strategy. -/
lemma isStrat_strat : IsStrat (strat a z) :=
  ⟨measurable_strat z, fun y => ⟨strat_nonneg h0 z y, sum_strat h0 z y⟩⟩

variable {z} in
lemma strat_ne_zero {x : ℝ} {j : Fin (m + 1)} (h : j = 0 ∨ x < z j) : strat a z x j ≠ 0 := by
  unfold strat
  rw [ite_eq_left h]
  exact (div_pos (weight_pos h0 z x) (h0 j)).ne'

end strategy

/-! ### The integrals of the strategies -/

/-- The integral of the weights of the hands up to `y`. -/
def W (a z : Fin (m + 1) → ℝ) (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, weight a z x

/-- The hands below `y` that use the bid `j` are those below `cut z y j`. -/
def cut (z : Fin (m + 1) → ℝ) (y : ℝ) (j : Fin (m + 1)) : ℝ := if j = 0 then y else min y (z j)

lemma cut_zero (z : Fin (m + 1) → ℝ) (y : ℝ) : cut z y 0 = y := by simp [cut]

lemma cut_succ (z : Fin (m + 1) → ℝ) (y : ℝ) (ν : Fin m) : cut z y ν.succ = min y (z ν.succ) := by
  simp [cut, Fin.succ_ne_zero]

lemma cut_le (z : Fin (m + 1) → ℝ) (y : ℝ) (j : Fin (m + 1)) : cut z y j ≤ y := by
  unfold cut
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

section integrals

variable {a : Fin (m + 1) → ℝ} (h0 : ∀ i, 0 < a i) (z : Fin (m + 1) → ℝ)

lemma W_zero : W a z 0 = 0 := intervalIntegral.integral_same

include h0

lemma intervalIntegrable_weight (u v : ℝ) : IntervalIntegrable (weight a z) volume u v := by
  have h : ∀ x, ‖weight a z x‖ ≤ a 0 := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos h0 z x)]; exact weight_le h0 z x
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (a 0)) (measurable_weight z).aestronglyMeasurable
    (ae_of_all _ h)

lemma W_sub (u v : ℝ) : W a z v - W a z u = ∫ x in u..v, weight a z x :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_weight h0 z 0 v)
    (intervalIntegrable_weight h0 z 0 u)

lemma W_strictMono : StrictMono (W a z) := fun u v huv => by
  have h := intervalIntegral.intervalIntegral_pos_of_pos (intervalIntegrable_weight h0 z u v)
    (weight_pos h0 z) huv
  rw [← W_sub h0] at h
  linarith

lemma W_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ W a z y := by
  rw [← W_zero (a := a) z]; exact (W_strictMono h0 z).monotone hy

lemma W_le {y : ℝ} (hy : 0 ≤ y) : W a z y ≤ a 0 * y := by
  have h := intervalIntegral.integral_mono_on hy (intervalIntegrable_weight h0 z 0 y)
    (intervalIntegrable_const (c := a 0)) (fun x _ => weight_le h0 z x)
  rw [intervalIntegral.integral_const] at h
  unfold W
  simpa [mul_comm] using h

/-- The integral of the strategy over the hands below `y`. -/
lemma integral_strat (hz : ∀ ν : Fin m, 0 ≤ z ν.succ) {y : ℝ} (hy : 0 ≤ y) (j : Fin (m + 1)) :
    ∫ x in (0 : ℝ)..y, strat a z x j = W a z (cut z y j) / a j := by
  induction j using Fin.cases with
  | zero =>
    simp_rw [strat_zero, cut_zero]
    exact intervalIntegral.integral_div _ _
  | succ ν =>
    rw [cut_succ]
    set c := min y (z ν.succ) with hc
    have hc0 : 0 ≤ c := le_min hy (hz ν)
    have hcy : c ≤ y := min_le_left _ _
    have hne : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff]
    have hi := HandGame.intervalIntegrable_strat (isStrat_strat h0 z) ν.succ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c y)]
    have e1 : ∫ x in (0 : ℝ)..c, strat a z x ν.succ = W a z c / a ν.succ := by
      unfold W
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with x hx hxI
      rw [Set.uIoc_of_le hc0] at hxI
      have : x < z ν.succ := (lt_of_le_of_ne hxI.2 hx).trans_le (min_le_right _ _)
      rw [strat_succ, ite_eq_left this]
    have e2 : ∫ x in c..y, strat a z x ν.succ = 0 := by
      rw [intervalIntegral.integral_of_le hcy]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have : ¬ x < z ν.succ := by
        rcases min_choice y (z ν.succ) with h | h
        · rw [hc, h] at hx
          exact absurd hx.1 (not_lt.2 hx.2)
        · rw [hc, h] at hx
          exact not_lt.2 hx.1.le
      rw [strat_succ, ite_eq_right this]
    rw [e1, e2, add_zero]

/-- The total probability of the bid `j`. -/
lemma θ_eq (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) (j : Fin (m + 1)) :
    θ a z j = W a z (cut z 1 j) / a j :=
  integral_strat h0 z (fun ν => (hz ν).1) zero_le_one j

lemma a_mul_θ_zero (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) :
    a 0 * θ a z 0 = W a z 1 := by
  rw [θ_eq h0 z hz, cut_zero, mul_div_cancel₀ _ (h0 0).ne']

lemma a_mul_θ_succ (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) (ν : Fin m) :
    a ν.succ * θ a z ν.succ = W a z (z ν.succ) := by
  rw [θ_eq h0 z hz, cut_succ, mul_div_cancel₀ _ (h0 _).ne', min_eq_right (hz ν).2]

/-- The probabilities of the bids add up to the length of the interval of hands. -/
lemma sum_W_cut (hz : ∀ ν : Fin m, 0 ≤ z ν.succ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ j, W a z (cut z y j) / a j = y := by
  simp_rw [← integral_strat h0 z hz hy]
  rw [← intervalIntegral.integral_finsetSum fun j _ =>
    HandGame.intervalIntegrable_strat (isStrat_strat h0 z) j 0 y]
  simp_rw [sum_strat h0 z]
  simp

lemma sum_θ : ∑ j, θ a z j = 1 := by
  unfold θ
  rw [← intervalIntegral.integral_finsetSum fun j _ =>
    HandGame.intervalIntegrable_strat (isStrat_strat h0 z) j 0 1]
  simp_rw [sum_strat h0 z]
  simp

lemma θ_nonneg (j : Fin (m + 1)) : 0 ≤ θ a z j :=
  intervalIntegral.integral_nonneg zero_le_one fun y _ => strat_nonneg h0 z y j

lemma θ_zero_pos (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) : 0 < θ a z 0 := by
  have h := a_mul_θ_zero h0 z hz
  have h1 : 0 < W a z 1 := by
    rw [← W_zero (a := a) z]; exact W_strictMono h0 z zero_lt_one
  rw [← h] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (h0 0)

end integrals

/-! ## The gains -/

/-- The payment to a player with the lowest hand who bids `a p`, if the opponent uses the bids with
the total probabilities `t`. -/
def cst (a t : Fin (m + 1) → ℝ) (p : Fin (m + 1)) : ℝ :=
  ∑ q with p < q, a q * t q - a p * ∑ q with q ≤ p, t q

lemma cst_mul (a t : Fin (m + 1) → ℝ) (c : ℝ) (p : Fin (m + 1)) :
    cst a (fun q => c * t q) p = c * cst a t p := by
  have h1 : ∑ q with p < q, a q * (c * t q) = c * ∑ q with p < q, a q * t q := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  have h2 : ∑ q with q ≤ p, c * t q = c * ∑ q with q ≤ p, t q := by rw [mul_sum]
  unfold cst
  rw [h1, h2]; ring

section gains

variable {a : Fin (m + 1) → ℝ}

/-- The gain of the bid `p` against any strategy, with the hand `x`. -/
lemma gain1_game {η : ℝ → Fin (m + 1) → ℝ} (hη : IsStrat η) (p : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game a).gain1 η p x = cst a (fun q => ∫ y in (0 : ℝ)..1, η y q) p +
      2 * (a p * ∫ y in (0 : ℝ)..x, η y p) := by
  rw [HandGame.gain1_eq _ hη p hx]
  have e : ∀ q, (game a).fold p q * (∫ y in (0 : ℝ)..1, η y q) + (game a).stake p q *
      ((∫ y in (0 : ℝ)..x, η y q) - ∫ y in x..(1 : ℝ), η y q) =
      (if p < q then a q * ∫ y in (0 : ℝ)..1, η y q else 0) -
        (if q ≤ p then a p * ∫ y in (0 : ℝ)..1, η y q else 0) +
        (if p = q then 2 * (a p * ∫ y in (0 : ℝ)..x, η y q) else 0) := by
    intro q
    have hi := HandGame.intervalIntegrable_strat hη q
    have hs : ∫ y in (0 : ℝ)..1, η y q = (∫ y in (0 : ℝ)..x, η y q) + ∫ y in x..(1 : ℝ), η y q :=
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x 1)).symm
    unfold game
    simp only
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.ne, not_le.2 h]
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, le_refl]
      rw [hs]; ring
    · simp [h, h.ne', not_lt.2 h.le, h.le]
  rw [sum_congr rfl fun q _ => e q, sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter,
    ← mul_sum]
  simp [cst]

/-- The gain of the bid `p` against the strategy with thresholds, with the hand `x`. -/
lemma gain1_strat (h0 : ∀ i, 0 < a i) {z : Fin (m + 1) → ℝ} (hz : ∀ ν : Fin m, 0 ≤ z ν.succ)
    (p : Fin (m + 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game a).gain1 (strat a z) p x = cst a (θ a z) p + 2 * W a z (cut z x p) := by
  rw [gain1_game (isStrat_strat h0 z) p hx, integral_strat h0 z hz hx.1,
    mul_div_cancel₀ _ (h0 p).ne']
  rfl

/-- The total of the bid `p` against any strategy of the game with `S` hands, with the hand `s`. -/
lemma tot1_game {S : ℕ} (ρ : ℕ → Fin (m + 1) → ℝ) (p : Fin (m + 1)) {s : ℕ} (hs : s < S) :
    (game a).tot1 wR S ρ p s = cst a (fun q => ∑ y ∈ range S, ρ y q) p +
      a p * (∑ y ∈ range s, ρ y p + ∑ y ∈ range (s + 1), ρ y p) := by
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ y ∈ range S, f y = ∑ y ∈ range (s + 1), f y + ∑ y ∈ Ico (s + 1) S, f y :=
    fun f => (sum_range_add_sum_Ico f hs).symm
  have h1 : (game a).tot1 wR S ρ p s = ∑ q, ((game a).fold p q * ∑ y ∈ range S, ρ y q +
      (game a).stake p q * ∑ y ∈ range S, ρ y q * sg s y) := by
    unfold HandGame.tot1 wR HandGame.pay
    simp_rw [one_mul]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h2 : ∑ y ∈ range S, ρ y p * sg s y =
      ∑ y ∈ range s, ρ y p - ∑ y ∈ Ico (s + 1) S, ρ y p := by
    rw [hsplit, sum_range_succ, sg_self, mul_zero, add_zero, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun y hy => ?_
      rw [sg_of_gt (mem_range.1 hy), mul_one]
    · refine sum_congr rfl fun y hy => ?_
      have : s < y := (mem_Ico.1 hy).1
      rw [sg_of_lt this, mul_neg, mul_one]
  have h3 : ∀ q, (game a).fold p q * ∑ y ∈ range S, ρ y q +
      (game a).stake p q * ∑ y ∈ range S, ρ y q * sg s y =
      (if p < q then a q * ∑ y ∈ range S, ρ y q else 0) -
        (if q ≤ p then a p * ∑ y ∈ range S, ρ y q else 0) +
        (if p = q then a p * (∑ y ∈ range s, ρ y q + ∑ y ∈ range (s + 1), ρ y q) else 0) := by
    intro q
    unfold game
    simp only
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.ne, not_le.2 h]
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, le_refl]
      rw [h2, hsplit fun y => ρ y p]; ring
    · simp [h, h.ne', not_lt.2 h.le, h.le]
  rw [h1, sum_congr rfl fun q _ => h3 q, sum_add_distrib, sum_sub_distrib, ← sum_filter,
    ← sum_filter, ← mul_sum]
  simp [cst]

lemma sum_le_succ (t : Fin (m + 1) → ℝ) (ν : Fin m) :
    ∑ q with q ≤ ν.succ, t q = ∑ q with q ≤ ν.castSucc, t q + t ν.succ := by
  have e : (univ.filter fun q : Fin (m + 1) => q ≤ ν.succ) =
      insert ν.succ (univ.filter fun q : Fin (m + 1) => q ≤ ν.castSucc) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [e, sum_insert, add_comm]
  simp [Fin.le_def]

lemma sum_lt_castSucc (t : Fin (m + 1) → ℝ) (ν : Fin m) :
    ∑ q with ν.castSucc < q, t q = t ν.succ + ∑ q with ν.succ < q, t q := by
  have e : (univ.filter fun q : Fin (m + 1) => ν.castSucc < q) =
      insert ν.succ (univ.filter fun q : Fin (m + 1) => ν.succ < q) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [e, sum_insert]
  simp

lemma sum_le_zero (t : Fin (m + 1) → ℝ) : ∑ q with q ≤ 0, t q = t 0 := by
  simp [filter_eq']

lemma sum_le_last (t : Fin (m + 1) → ℝ) : ∑ q with q ≤ Fin.last m, t q = ∑ q, t q := by
  simp [Fin.le_last]

/-- Two neighbouring bids compared, with the lowest hand. -/
lemma cst_sub (t : Fin (m + 1) → ℝ) (ν : Fin m) :
    cst a t ν.castSucc - cst a t ν.succ =
      2 * (a ν.succ * t ν.succ) - (a ν.castSucc - a ν.succ) * ∑ q with q ≤ ν.castSucc, t q := by
  unfold cst
  rw [sum_lt_castSucc, sum_le_succ]
  ring

end gains

/-! ## Good strategies with thresholds -/

/-- A property of almost all hands holds for some hand below any `δ > 0`. -/
lemma exists_low {P : ℝ → Prop} (h : ∀ᵐ x ∂μ01, P x) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ x, 0 < x ∧ x < δ ∧ P x := by
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioc 0 1 := fun x hx => ⟨hx.1, (hx.2.trans_le hδ1).le⟩
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) δ)), P x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  have h2 := h1.and (ae_restrict_mem measurableSet_Ioo)
  have : (ae (volume.restrict (Set.Ioo (0 : ℝ) δ))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hδ
  obtain ⟨x, hx, hxI⟩ := h2.exists
  exact ⟨x, hxI.1, hxI.2, hx⟩

section good

variable {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i) {z : Fin (m + 1) → ℝ}
  (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) (hg : IsGood a (strat a z))

include h0 hz hg

/-- With the lowest hands, no bid is better than the highest bid. -/
lemma cst_le (j : Fin (m + 1)) : cst a (θ a z) j ≤ cst a (θ a z) 0 := by
  by_contra hlt
  push Not at hlt
  set d := cst a (θ a z) j - cst a (θ a z) 0 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have ha0 := h0 0
  have hδ : 0 < min 1 (d / (2 * a 0)) := lt_min one_pos (by positivity)
  obtain ⟨x, hx0, hxδ, hx⟩ := exists_low hg.ae hδ (min_le_left _ _)
  have hz' := fun ν => (hz ν).1
  have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, (hxδ.trans_le (min_le_left _ _)).le⟩
  have h := hx 0 (strat_ne_zero h0 (Or.inl rfl)) j
  rw [gain1_strat h0 hz' j hx1, gain1_strat h0 hz' 0 hx1, cut_zero] at h
  have h1 : 0 ≤ W a z (cut z x j) := by
    refine W_nonneg h0 z ?_
    induction j using Fin.cases with
    | zero => rw [cut_zero]; exact hx0.le
    | succ ν => rw [cut_succ]; exact le_min hx0.le (hz' ν)
  have h2 := W_le h0 z hx0.le
  have h3 : x < d / (2 * a 0) := hxδ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h3
  linarith

/-- With the lowest hands, a bid that is used is as good as the highest bid. -/
lemma le_cst {ν : Fin m} (hν : 0 < z ν.succ) : cst a (θ a z) 0 ≤ cst a (θ a z) ν.succ := by
  obtain ⟨x, hx0, hxδ, hx⟩ := exists_low hg.ae hν (hz ν).2
  have hz' := fun ν => (hz ν).1
  have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, (hxδ.trans_le (hz ν).2).le⟩
  have h := hx ν.succ (strat_ne_zero h0 (Or.inr hxδ)) 0
  rw [gain1_strat h0 hz' ν.succ hx1, gain1_strat h0 hz' 0 hx1, cut_zero, cut_succ,
    min_eq_left hxδ.le] at h
  linarith

include ha

/-- At a good strategy with thresholds all bids are equally good with the lowest hands. -/
lemma cst_eq (j : Fin (m + 1)) : cst a (θ a z) j = cst a (θ a z) 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ ν ih =>
    refine le_antisymm (cst_le h0 hz hg _) (le_cst h0 hz hg ?_)
    refine lt_of_le_of_ne (hz ν).1 fun hν => ?_
    have h1 := cst_sub (a := a) (θ a z) ν
    have h2 := cst_le h0 hz hg ν.succ
    rw [a_mul_θ_succ h0 z hz, ← hν, W_zero, ih] at h1
    have h3 : 0 < ∑ q with q ≤ ν.castSucc, θ a z q := by
      refine (θ_zero_pos h0 z hz).trans_le ?_
      exact single_le_sum (f := θ a z) (fun q _ => θ_nonneg h0 z q) (by simp)
    have h4 : 0 < a ν.castSucc - a ν.succ := sub_pos.2 (ha ν.castSucc_lt_succ)
    nlinarith [mul_pos h4 h3]

/-- The formula (4.2.4) of Part II of the supplement: `2 a_ν θ_ν = (a_{ν-1} - a_ν) ∑_{μ<ν} θ_μ`. -/
lemma two_mul_aθ (ν : Fin m) : 2 * (a ν.succ * θ a z ν.succ) =
    (a ν.castSucc - a ν.succ) * ∑ q with q ≤ ν.castSucc, θ a z q := by
  have h1 := cst_sub (a := a) (θ a z) ν
  rw [cst_eq ha h0 hz hg ν.succ, cst_eq ha h0 hz hg ν.castSucc] at h1
  linarith

end good

/-! ## The products -/

/-- The product of the numbers `2 a_λ / (a_{λ-1} + a_λ)` over the bids `λ` lower than `p`. -/
def cum (a : Fin (m + 1) → ℝ) (p : Fin (m + 1)) : ℝ :=
  ∏ lam : Fin m with p ≤ lam.castSucc, 2 * a lam.succ / (a lam.castSucc + a lam.succ)

lemma cum_last (a : Fin (m + 1) → ℝ) : cum a (Fin.last m) = 1 := by
  unfold cum
  refine prod_eq_one fun lam hlam => ?_
  simp only [mem_filter, mem_univ, true_and] at hlam
  exact absurd hlam (not_le.2 lam.castSucc_lt_last)

lemma cum_castSucc (a : Fin (m + 1) → ℝ) (ν : Fin m) : cum a ν.castSucc =
    2 * a ν.succ / (a ν.castSucc + a ν.succ) * cum a ν.succ := by
  unfold cum
  have e : (univ.filter fun lam : Fin m => ν.castSucc ≤ lam.castSucc) =
      insert ν (univ.filter fun lam : Fin m => ν.succ ≤ lam.castSucc) := by
    ext lam
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [e, prod_insert]
  simp [Fin.le_def]

lemma cum_pos {a : Fin (m + 1) → ℝ} (h0 : ∀ i, 0 < a i) (p : Fin (m + 1)) : 0 < cum a p :=
  prod_pos fun _ _ => div_pos (mul_pos two_pos (h0 _)) (add_pos (h0 _) (h0 _))

/-- Probabilities with the relation that makes neighbouring bids equally good add up to the
products. -/
lemma sum_eq_cum {a : Fin (m + 1) → ℝ} (h0 : ∀ i, 0 < a i) {t : Fin (m + 1) → ℝ}
    (hs : ∑ q, t q = 1) (ht : ∀ ν : Fin m, 2 * (a ν.succ * t ν.succ) =
      (a ν.castSucc - a ν.succ) * ∑ q with q ≤ ν.castSucc, t q) (p : Fin (m + 1)) :
    ∑ q with q ≤ p, t q = cum a p := by
  induction p using Fin.reverseInduction with
  | last => rw [sum_le_last, hs, cum_last]
  | cast ν ih =>
    rw [cum_castSucc, ← ih, sum_le_succ]
    have h1 := ht ν
    have h2 := add_pos (h0 ν.castSucc) (h0 ν.succ)
    rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
    linarith

/-! ## The thresholds of the good strategy -/

/-- The numbers `a_j θ_j` of the good strategy. -/
def lev (a : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (a 0 * cum a 0) fun ν => (a ν.castSucc - a ν.succ) / 2 * cum a ν.castSucc

lemma lev_zero (a : Fin (m + 1) → ℝ) : lev a 0 = a 0 * cum a 0 := rfl

lemma lev_succ (a : Fin (m + 1) → ℝ) (ν : Fin m) :
    lev a ν.succ = (a ν.castSucc - a ν.succ) / 2 * cum a ν.castSucc := rfl

/-- The thresholds of the good strategy: `z_j = ∑_i min (a_i θ_i) (a_j θ_j) / a_i`. -/
def thr (a : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ := ∑ i, min (lev a i) (lev a j) / a i

section levels

variable {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)

include h0

lemma sum_lev_div (p : Fin (m + 1)) : ∑ q with q ≤ p, lev a q / a q = cum a p := by
  induction p using Fin.induction with
  | zero =>
    rw [sum_le_zero (fun q => lev a q / a q), lev_zero, mul_div_cancel_left₀ _ (h0 0).ne']
  | succ ν ih =>
    rw [sum_le_succ (fun q => lev a q / a q), ih, lev_succ, cum_castSucc]
    have h1 := h0 ν.succ
    have h2 := h0 ν.castSucc
    field_simp
    ring

lemma sum_lev_div_all : ∑ q, lev a q / a q = 1 := by
  rw [← sum_le_last (fun q => lev a q / a q), sum_lev_div h0, cum_last]

include ha

lemma lev_pos (j : Fin (m + 1)) : 0 < lev a j := by
  induction j using Fin.cases with
  | zero => rw [lev_zero]; exact mul_pos (h0 0) (cum_pos h0 0)
  | succ ν =>
    rw [lev_succ]
    exact mul_pos (half_pos (sub_pos.2 (ha ν.castSucc_lt_succ))) (cum_pos h0 _)

lemma mul_cum_le (p : Fin (m + 1)) : a p * cum a p ≤ a 0 * cum a 0 := by
  induction p using Fin.induction with
  | zero => exact le_rfl
  | succ ν ih =>
    refine le_trans ?_ ih
    rw [cum_castSucc]
    have h1 := h0 ν.succ
    have h2 := h0 ν.castSucc
    have h3 := cum_pos h0 ν.succ
    have h4 := ha ν.castSucc_lt_succ
    have e : a ν.castSucc * (2 * a ν.succ / (a ν.castSucc + a ν.succ) * cum a ν.succ) =
        a ν.succ * cum a ν.succ * (2 * a ν.castSucc / (a ν.castSucc + a ν.succ)) := by
      field_simp
    rw [e]
    refine le_mul_of_one_le_right (mul_pos h1 h3).le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith

lemma lev_lt (ν : Fin m) : lev a ν.succ < lev a 0 := by
  rw [lev_succ, lev_zero]
  refine lt_of_lt_of_le ?_ (mul_cum_le ha h0 ν.castSucc)
  have h1 := h0 ν.succ
  have h2 := h0 ν.castSucc
  have h3 := cum_pos h0 ν.castSucc
  exact mul_lt_mul_of_pos_right (by linarith) h3

lemma lev_le (j : Fin (m + 1)) : lev a j ≤ lev a 0 := by
  induction j using Fin.cases with
  | zero => exact le_rfl
  | succ ν => exact (lev_lt ha h0 ν).le

lemma thr_zero : thr a 0 = 1 := by
  unfold thr
  rw [← sum_lev_div_all h0]
  exact sum_congr rfl fun i _ => by rw [min_eq_left (lev_le ha h0 i)]

lemma thr_mem (j : Fin (m + 1)) : thr a j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun i _ =>
      div_nonneg (le_min (lev_pos ha h0 i).le (lev_pos ha h0 j).le) (h0 i).le
  · rw [← sum_lev_div_all h0]
    exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (min_le_left _ _) (h0 i).le

end levels

private lemma sum_min_lt {n : ℕ} {a : Fin n → ℝ} (h0 : ∀ i, 0 < a i) {l k : Fin n → ℝ} {i : Fin n}
    (hi : l i < k i) (hmin : ∀ j, l j ≠ k j → l i ≤ min (l j) (k j)) :
    ∑ j, min (l j) (l i) / a j < ∑ j, min (k j) (k i) / a j := by
  refine sum_lt_sum (fun j _ => div_le_div_of_nonneg_right ?_ (h0 j).le)
    ⟨i, mem_univ i, div_lt_div_of_pos_right (by simpa using hi) (h0 i)⟩
  by_cases hj : l j = k j
  · rw [hj]
    exact min_le_min_left _ hi.le
  · have := hmin j hj
    exact (min_le_right _ _).trans (le_min (this.trans (min_le_right _ _)) hi.le)

/-- The sums `∑_j min l_j l_i / a_j` determine the numbers `l_i`. -/
lemma eq_of_sum_min {n : ℕ} {a : Fin n → ℝ} (h0 : ∀ i, 0 < a i) {l k : Fin n → ℝ}
    (h : ∀ i, ∑ j, min (l j) (l i) / a j = ∑ j, min (k j) (k i) / a j) : l = k := by
  by_contra hne
  have hS : (univ.filter fun i => l i ≠ k i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hiS, himin⟩ := exists_min_image _ (fun i => min (l i) (k i)) hS
  have hi : l i ≠ k i := by simpa using hiS
  have hmin : ∀ j, l j ≠ k j → min (l i) (k i) ≤ min (l j) (k j) := fun j hj =>
    himin j (by simpa using hj)
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · refine absurd (h i) (sum_min_lt h0 hlt fun j hj => ?_).ne
    have := hmin j hj
    rwa [min_eq_left hlt.le] at this
  · refine absurd (h i) (sum_min_lt h0 hlt fun j hj => ?_).ne'
    have := hmin j hj.symm
    rwa [min_eq_right hlt.le, min_comm (l j)] at this

section thresholds

variable {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)

include ha h0

/-- The weights of the hands below the threshold `thr a j` integrate to `lev a j`. By `sum_W_cut`
the integrals `l_j` of the weights up to the thresholds satisfy `∑_i min l_i l_j / a_i = thr a j`,
as the numbers `lev a j` do, and this determines them. -/
lemma W_thr (j : Fin (m + 1)) : W a (thr a) (thr a j) = lev a j := by
  have hz := thr_mem ha h0
  have hmono := (W_strictMono h0 (thr a)).monotone
  have key : (fun j => W a (thr a) (thr a j)) = lev a := by
    refine eq_of_sum_min h0 fun i => ?_
    have h1 := sum_W_cut h0 (thr a) (fun ν => (hz ν.succ).1) (hz i).1
    have h2 : ∀ q, W a (thr a) (cut (thr a) (thr a i) q) =
        min (W a (thr a) (thr a q)) (W a (thr a) (thr a i)) := by
      intro q
      rw [← hmono.map_min]
      congr 1
      induction q using Fin.cases with
      | zero => rw [cut_zero, thr_zero ha h0, min_eq_right (hz i).2]
      | succ ν => rw [cut_succ, min_comm]
    simp_rw [h2] at h1
    rw [h1]
    rfl
  exact congrFun key j

/-- The products of the bids and their total probabilities, for the thresholds `thr a`. -/
lemma a_mul_θ_thr (j : Fin (m + 1)) : a j * θ a (thr a) j = lev a j := by
  have hz : ∀ ν : Fin m, thr a ν.succ ∈ Set.Icc (0 : ℝ) 1 := fun ν => thr_mem ha h0 ν.succ
  induction j using Fin.cases with
  | zero =>
    rw [a_mul_θ_zero h0 _ hz, ← W_thr ha h0, thr_zero ha h0]
  | succ ν => rw [a_mul_θ_succ h0 _ hz, W_thr ha h0]

/-- With the thresholds `thr a` all bids are equally good with the lowest hands. -/
lemma cst_thr (p : Fin (m + 1)) : cst a (θ a (thr a)) p = cst a (θ a (thr a)) 0 := by
  have e : ∀ q, θ a (thr a) q = lev a q / a q := fun q => by
    rw [← a_mul_θ_thr ha h0, mul_div_cancel_left₀ _ (h0 q).ne']
  induction p using Fin.induction with
  | zero => rfl
  | succ ν ih =>
    have h1 := cst_sub (a := a) (θ a (thr a)) ν
    have h2 : ∑ q with q ≤ ν.castSucc, θ a (thr a) q = cum a ν.castSucc := by
      rw [← sum_lev_div h0]
      exact sum_congr rfl fun q _ => e q
    rw [h2, a_mul_θ_thr ha h0, lev_succ, ih] at h1
    linarith

end thresholds

end VNOpen.Bids
