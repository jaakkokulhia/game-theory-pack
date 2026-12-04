import KuhnLean.VNOpen.RaiseGainDefs

/-!
# All optimal strategies with raises, part A: the conditions and the gains of the other player

The theorem on all optimal strategies of the game with any number of raises (label `oq:thm:allopt`)
is proved in `AllOpt.lean`. This file contains the conditions of the theorem and the first part of
the proof, for both players at once.

* `OptCond s K bet call ℓ`: the conditions (a), (b), (c) for the player who faces the `ℓ`th bet, for
  the realisation weights `bet`, `call` of the strategy.
* `AllOptAux`: the proof. Two players are considered: the player whose strategy is characterised,
  with the weights `b`, `k`, and the other player, who faces the bets with the parity `r` and gains
  `G ℓ c x` with the plan `(ℓ, c)` and the hand `x`. So `r = 0` if the strategy is the second
  player's and `r = 1` if it is the first player's.
  * `Wt`, `Gn`: what is used of the weights and of the gains.
  * `Pre`: the part of the conditions that holds almost everywhere, hand by hand.
  * `Conds`: all the conditions.
  * `table`: what the other player's plans gain against a strategy that satisfies the conditions.
  * `Explicit`, `Explicit.conds`: the strategies of the theorem on raises (label `oq:thm:raise`)
    satisfy the conditions.
-/

open MeasureTheory

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen.Raise

/-- The conditions of the theorem on all optimal strategies, for the player who faces the `ℓ`th bet;
`bet m y` is the probability with which the player makes the `m`th bet with the hand `y`, and
`call ℓ y` the probability with which the player reaches the `ℓ`th bet and calls it (`bet1`, `call1`
for the first player and `bet2`, `call2` for the second). With the rest of the probability of
reaching the `ℓ`th bet the player folds. Recall `t 0 = β 1`, `t (K + 1) = 1` and `β (K + 1) = 0`. -/
structure OptCond (s : ℕ → ℝ) (K : ℕ) (bet call : ℕ → ℝ → ℝ) (ℓ : ℕ) : Prop where
  /-- (a) the player makes the `(ℓ+1)`th bet with almost every hand above `t_{ℓ+1}` -/
  bets : ∀ᵐ y : ℝ, t s K (ℓ + 1) < y → y < 1 → bet (ℓ + 1) y = 1
  /-- (a) and calls with almost every hand in `(t_ℓ, t_{ℓ+1})` -/
  calls : ∀ᵐ y : ℝ, t s K ℓ < y → y < t s K (ℓ + 1) → call ℓ y = 1
  /-- (b) the player calls with almost no hand below `t_{ℓ-1}` -/
  no_call : ∀ᵐ y : ℝ, 0 < y → y < t s K (ℓ - 1) → call ℓ y = 0
  /-- (b) the integral of the probability of a call from `z` to `t_ℓ` is at least
  `s_{ℓ-1} (t_ℓ - z) / s_ℓ`, for `t_{ℓ-1} ≤ z ≤ t_ℓ` -/
  call_ge : ∀ z, t s K (ℓ - 1) ≤ z → z ≤ t s K ℓ →
    s (ℓ - 1) / s ℓ * (t s K ℓ - z) ≤ ∫ y in z..t s K ℓ, call ℓ y
  /-- (b) with equality for `z = t_{ℓ-1}` -/
  call_eq : ∫ y in t s K (ℓ - 1)..t s K ℓ, call ℓ y = s (ℓ - 1) / s ℓ * (t s K ℓ - t s K (ℓ - 1))
  /-- (c) the hands below `t_ℓ` with which the player makes the `(ℓ+1)`th bet have the total measure
  `β_{ℓ+1}` -/
  bluffs : ∫ y in (0 : ℝ)..t s K ℓ, bet (ℓ + 1) y = β s K (ℓ + 1)

namespace AllOptAux

variable {K r : ℕ} {s : ℕ → ℝ} {b k : ℕ → ℝ → ℝ} {G : ℕ → Bool → ℝ → ℝ}

/-! ## Integrals -/

/-- The integral of `f` from `0` to `x`. -/
def P (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y

lemma P_zero (f : ℝ → ℝ) : P f 0 = 0 := intervalIntegral.integral_same

/-- A measurable function with values in `[0, 1]`. -/
structure Unit01 (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

namespace Unit01

variable {f : ℝ → ℝ}

lemma abs_le (h : Unit01 f) (x : ℝ) : |f x| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg x)]; exact h.le_one x

lemma ii (h : Unit01 f) (u v : ℝ) : IntervalIntegrable f volume u v := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (1 : ℝ)) h.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using h.abs_le x)

lemma integral_eq (h : Unit01 f) (u v : ℝ) : ∫ y in u..v, f y = P f v - P f u := by
  unfold P
  rw [intervalIntegral.integral_interval_sub_left (h.ii 0 v) (h.ii 0 u)]

lemma P_mono (h : Unit01 f) {u v : ℝ} (huv : u ≤ v) : P f u ≤ P f v := by
  have : 0 ≤ ∫ y in u..v, f y := intervalIntegral.integral_nonneg huv fun x _ => h.nonneg x
  rw [h.integral_eq] at this; linarith

/-- The integral over an interval on which `f = 1` almost everywhere. -/
lemma P_one (h : Unit01 f) {u v : ℝ} (huv : u ≤ v) (hf : ∀ᵐ y : ℝ, u < y → y < v → f y = 1) :
    P f v = P f u + (v - u) := by
  have e : ∫ y in u..v, f y = ∫ _y in u..v, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ, y ≠ v := by simp [ae_iff]
    filter_upwards [hf, hne] with y hy hy' hyI
    rw [Set.uIoc_of_le huv] at hyI
    exact hy hyI.1 (lt_of_le_of_ne hyI.2 hy')
  rw [h.integral_eq] at e
  simp at e; linarith

/-- The integral over an interval on which `f = 0` almost everywhere. -/
lemma P_null (h : Unit01 f) {u v : ℝ} (huv : u ≤ v) (hf : ∀ᵐ y : ℝ, u < y → y < v → f y = 0) :
    P f v = P f u := by
  have e : ∫ y in u..v, f y = ∫ _y in u..v, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ, y ≠ v := by simp [ae_iff]
    filter_upwards [hf, hne] with y hy hy' hyI
    rw [Set.uIoc_of_le huv] at hyI
    exact hy hyI.1 (lt_of_le_of_ne hyI.2 hy')
  rw [h.integral_eq] at e
  simp at e; linarith

lemma P_continuous (h : Unit01 f) : Continuous (P f) :=
  intervalIntegral.continuous_primitive (fun u v => h.ii u v) 0

end Unit01

/-! ## Cut points -/

lemma t_step (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K) : t s K ℓ < t s K (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h0
  · rw [t_zero]; exact β_one_lt_t_one hs
  · exact t_lt_succ hs h0 h

lemma t_mono (hs : Stakes K s) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K + 1) : t s K i ≤ t s K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (t_step hs (by omega)).le

lemma t_strict (hs : Stakes K s) {i j : ℕ} (hij : i < j) (hj : j ≤ K + 1) : t s K i < t s K j :=
  (t_step hs (by omega)).trans_le (t_mono hs (by omega) hj)

lemma t_pos (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) : 0 < t s K ℓ := by
  have h1 := t_mono hs (Nat.zero_le ℓ) h
  rw [t_zero] at h1
  linarith [β_one_pos hs]

lemma t_le_one (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) : t s K ℓ ≤ 1 := by
  have h1 := t_mono hs h le_rfl
  rwa [t_last hs] at h1

lemma t_lt_one (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K) : t s K ℓ < 1 := by
  have h1 := t_strict hs (show ℓ < K + 1 by omega) le_rfl
  rwa [t_last hs] at h1

lemma lt_of_t_lt (hs : Stakes K s) {i j : ℕ} (hi : i ≤ K + 1) (h : t s K i < t s K j) : i < j := by
  by_contra h0
  exact absurd (t_mono hs (not_lt.1 h0) hi) (not_le.2 h)

/-- Where a hand that is not a cut point `t_ℓ` lies. -/
lemma locate (hs : Stakes K s) {x : ℝ} (hx : x < 1) (hne : ∀ ℓ ≤ K, x ≠ t s K ℓ) :
    x < t s K 0 ∨ ∃ m ≤ K, t s K m < x ∧ x < t s K (m + 1) := by
  have key : ∀ n, n ≤ K + 1 → x < t s K n →
      x < t s K 0 ∨ ∃ m ≤ K, t s K m < x ∧ x < t s K (m + 1) := by
    intro n
    induction n with
    | zero => intro _ h; exact Or.inl h
    | succ n ih =>
      intro hn h
      rcases lt_trichotomy x (t s K n) with h1 | h1 | h1
      · exact ih (by omega) h1
      · exact absurd h1 (hne n (by omega))
      · exact Or.inr ⟨n, by omega, h1, h⟩
  exact key (K + 1) le_rfl (by rw [t_last hs]; exact hx)

/-- The recursion `V_{ℓ+1} + s_{ℓ+1} β_{ℓ+2} / d_{ℓ+1} = s_ℓ V_ℓ / σ_{ℓ+1}` without denominators. -/
lemma V_rec' (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) :
    sig s (ℓ + 1) * (d s (ℓ + 1) * V s K (ℓ + 1) + s (ℓ + 1) * β s K (ℓ + 2)) =
      d s (ℓ + 1) * (s ℓ * V s K ℓ) := by
  have h1 := V_rec hs (ℓ := ℓ + 1) (by omega) (by omega)
  have h2 := (hs.sig_pos (ℓ := ℓ + 1) (by omega) (by omega)).ne'
  have h3 := (hs.d_pos (ℓ := ℓ + 1) (by omega) (by omega)).ne'
  simp only [Nat.add_sub_cancel] at h1
  have e : s (ℓ + 1) * d s (ℓ + 1 + 1) / (d s (ℓ + 1) * sig s (ℓ + 1 + 1)) * V s K (ℓ + 1 + 1) =
      s (ℓ + 1) * β s K (ℓ + 2) / d s (ℓ + 1) := by unfold β; ring
  rw [e] at h1
  field_simp at h1
  linear_combination h1

lemma d_succ (s : ℕ → ℝ) (ℓ : ℕ) : d s (ℓ + 1) = s (ℓ + 1) - s ℓ := by unfold d; simp

lemma sig_succ (s : ℕ → ℝ) (ℓ : ℕ) : sig s (ℓ + 1) = s ℓ + s (ℓ + 1) := by unfold sig; simp

/-- The measure of the hands that do not fold to the `(ℓ+1)`th bet. -/
lemma key_sum (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) :
    sig s (ℓ + 1) * (s ℓ / s (ℓ + 1) * (t s K (ℓ + 1) - t s K ℓ) + (t s K (ℓ + 2) - t s K (ℓ + 1)) +
      (β s K (ℓ + 2) + V s K (ℓ + 2))) = 2 * s ℓ * V s K ℓ := by
  have h1 := V_rec' hs h
  have h2 := (hs.sig_pos (ℓ := ℓ + 1) (by omega) (by omega)).ne'
  have h3 := (hs.d_pos (ℓ := ℓ + 1) (by omega) (by omega)).ne'
  have h4 := (hs.s_pos (ℓ := ℓ + 1) (by omega)).ne'
  unfold t
  have e1 := d_succ s ℓ
  have e2 := sig_succ s ℓ
  have e3 : sig s (ℓ + 1) + d s (ℓ + 1) = 2 * s (ℓ + 1) := by rw [e1, e2]; ring
  have e4 : s (ℓ + 1) * (sig s (ℓ + 1) * (s ℓ / s (ℓ + 1) * (1 - V s K (ℓ + 1) - (1 - V s K ℓ)) +
      (1 - V s K (ℓ + 2) - (1 - V s K (ℓ + 1))) + (β s K (ℓ + 2) + V s K (ℓ + 2)))) =
      s (ℓ + 1) * (2 * s ℓ * V s K ℓ) := by
    have e5 : s (ℓ + 1) * (s ℓ / s (ℓ + 1)) = s ℓ := by field_simp
    have e6 : s (ℓ + 1) * (s ℓ / s (ℓ + 1) * (1 - V s K (ℓ + 1) - (1 - V s K ℓ)) +
      (1 - V s K (ℓ + 2) - (1 - V s K (ℓ + 1))) + (β s K (ℓ + 2) + V s K (ℓ + 2))) =
        s ℓ * V s K ℓ + (d s (ℓ + 1) * V s K (ℓ + 1) + s (ℓ + 1) * β s K (ℓ + 2)) := by
      rw [e1]
      linear_combination (V s K ℓ - V s K (ℓ + 1)) * e5
    linear_combination sig s (ℓ + 1) * e6 + h1 + s ℓ * V s K ℓ * e3
  exact mul_left_cancel₀ h4 e4

/-- `t_{ℓ+1} - c_{ℓ+1} = s_ℓ (t_{ℓ+1} - t_ℓ) / s_{ℓ+1}`. -/
lemma t_sub_c' (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) :
    s (ℓ + 1) * (t s K (ℓ + 1) - c s K (ℓ + 1)) = s ℓ * (t s K (ℓ + 1) - t s K ℓ) := by
  have h1 := V_rec' hs h
  have h0 := t_sub_c hs (ℓ := ℓ + 1) (by omega) (by omega)
  have h3 := (hs.d_pos (ℓ := ℓ + 1) (by omega) (by omega)).ne'
  have e1 := d_succ s ℓ
  have e2 := sig_succ s ℓ
  rw [h0]
  unfold t
  have e : d s (ℓ + 1) * (s (ℓ + 1) * (V s K (ℓ + 1) + (2 * s (ℓ + 1) / d s (ℓ + 1) - 1) *
      β s K (ℓ + 2))) = d s (ℓ + 1) * (s ℓ * (1 - V s K (ℓ + 1) - (1 - V s K ℓ))) := by
    have e5 : d s (ℓ + 1) * (2 * s (ℓ + 1) / d s (ℓ + 1) - 1) = sig s (ℓ + 1) := by
      field_simp; rw [e1, e2]; ring
    linear_combination h1 + s (ℓ + 1) * β s K (ℓ + 2) * e5 - d s (ℓ + 1) * V s K (ℓ + 1) * e2
  exact mul_left_cancel₀ h3 e

/-- `t_{ℓ-1} < y_{ℓ+1}` for `1 ≤ ℓ ≤ K`. -/
lemma t_lt_y' (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    t s K (ℓ - 1) < y s K (ℓ + 1) := by
  unfold y
  simp only [Nat.add_sub_cancel]
  rcases h1.lt_or_eq with h | rfl
  · exact t_lt_y hs h h2
  · rw [Nat.sub_self, t_zero]; exact β_one_lt_y hs

lemma y_lt_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : y s K (ℓ + 1) < c s K ℓ := by
  unfold y
  simp only [Nat.add_sub_cancel]
  linarith [β_pos hs (ℓ := ℓ + 1) (by omega) (by omega)]

lemma y_le_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : y s K (ℓ + 1) ≤ c s K ℓ := by
  unfold y
  simp only [Nat.add_sub_cancel]
  linarith [β_nonneg hs (ℓ := ℓ + 1) (by omega) (by omega)]

lemma t_lt_c' (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : t s K (ℓ - 1) < c s K ℓ :=
  (t_lt_y' hs h1 h2).trans_le (y_le_c hs h1 h2)

/-! ## The weights, the gains and the conditions -/

/-- What is used of the realisation weights of the player whose strategy is characterised. -/
structure Wt (K : ℕ) (b k : ℕ → ℝ → ℝ) : Prop where
  ub : ∀ ℓ, Unit01 (b ℓ)
  uk : ∀ ℓ, Unit01 (k ℓ)
  le : ∀ ℓ x, k ℓ x + b (ℓ + 1) x ≤ 1
  last : ∀ x, b (K + 1) x = 0

/-- The gains `G ℓ c x` of the other player, who faces the bets with the parity `r`, with the plan
`(ℓ, c)` and the hand `x`. For `r = 0` the plan `(0, false)`, which is not a plan of the game, is
given the gain `2 β_1 - 1`; then the formula for the gain of making the first bet is the case
`ℓ = 0` of the general one. -/
structure Gn (K r : ℕ) (s : ℕ → ℝ) (b k : ℕ → ℝ → ℝ) (G : ℕ → Bool → ℝ → ℝ) : Prop where
  /-- checking -/
  call0 : r = 0 → ∀ x, 0 ≤ x → x ≤ 1 → G 0 true x - G 0 false x = 2 * (x - t s K 0)
  /-- calling the `ℓ`th bet instead of folding -/
  call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, 0 ≤ x → x ≤ 1 → G ℓ true x - G ℓ false x =
    s ℓ * (2 * P (b ℓ) x - P (b ℓ) 1) + s (ℓ - 1) * P (b ℓ) 1
  /-- making the `(ℓ+1)`th bet and folding to the next one, instead of folding -/
  bet : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, 0 ≤ x → x ≤ 1 → G (ℓ + 2) false x - G ℓ false x =
    (if ℓ = 0 then 2 * V s K 0 else sig s ℓ * P (b ℓ) 1) - s ℓ * P (k (ℓ + 1)) 1 +
      s (ℓ + 1) * (2 * P (k (ℓ + 1)) x - P (k (ℓ + 1)) 1) - sig s (ℓ + 1) * P (b (ℓ + 2)) 1
  /-- a player who has made the last bet has no decision left -/
  last : (K + 1) % 2 = r → ∀ x, G (K + 1) true x = G (K + 1) false x

/-- The part of the conditions that concerns single hands. The first three are the conditions on the
start, for the first player (`r = 1`). -/
structure Pre (K r : ℕ) (s : ℕ → ℝ) (b k : ℕ → ℝ → ℝ) : Prop where
  low : r = 1 → ∀ᵐ x : ℝ, 0 < x → x < t s K 0 → b 1 x = 1
  high : r = 1 → ∀ᵐ x : ℝ, t s K 1 < x → x < 1 → b 1 x = 1
  mid : r = 1 → ∀ᵐ x : ℝ, t s K 0 < x → x < t s K 1 → k 0 x = 1
  bets : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 ≠ r →
    ∀ᵐ y : ℝ, t s K (ℓ + 1) < y → y < 1 → b (ℓ + 1) y = 1
  calls : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 ≠ r →
    ∀ᵐ y : ℝ, t s K ℓ < y → y < t s K (ℓ + 1) → k ℓ y = 1
  no_call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 ≠ r →
    ∀ᵐ y : ℝ, 0 < y → y < t s K (ℓ - 1) → k ℓ y = 0

/-- All the conditions. -/
structure Conds (K r : ℕ) (s : ℕ → ℝ) (b k : ℕ → ℝ → ℝ) : Prop where
  low : r = 1 → ∀ᵐ x : ℝ, 0 < x → x < t s K 0 → b 1 x = 1
  high : r = 1 → ∀ᵐ x : ℝ, t s K 1 < x → x < 1 → b 1 x = 1
  mid : r = 1 → ∀ᵐ x : ℝ, t s K 0 < x → x < t s K 1 → k 0 x = 1
  faced : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 ≠ r → OptCond s K b k ℓ

lemma Conds.pre (h : Conds K r s b k) : Pre K r s b k where
  low := h.low
  high := h.high
  mid := h.mid
  bets ℓ h1 h2 h3 := (h.faced ℓ h1 h2 h3).bets
  calls ℓ h1 h2 h3 := (h.faced ℓ h1 h2 h3).calls
  no_call ℓ h1 h2 h3 := (h.faced ℓ h1 h2 h3).no_call

/-! ### The integrals of the weights -/

namespace Pre

variable (hs : Stakes K s) (hr : r < 2) (hw : Wt K b k) (hp : Pre K r s b k)

include hs hr hw hp

/-- The `ℓ`th bet is not made with the hands of `(t_{ℓ-1}, t_ℓ)`. -/
lemma b_mid {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r) :
    P (b ℓ) (t s K ℓ) = P (b ℓ) (t s K (ℓ - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine (hw.ub _).P_null (t_step hs (by omega)).le ?_
  have h : ∀ᵐ y : ℝ, t s K m < y → y < t s K (m + 1) → k m y = 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact hp.mid (by omega)
    · exact hp.calls m h0 (by omega) (by omega)
  filter_upwards [h] with y hy ha hb
  have := hw.le m y
  have := (hw.ub (m + 1)).nonneg y
  rw [hy ha hb] at *
  linarith

/-- The `ℓ`th bet is made with almost all hands above `t_ℓ`. -/
lemma b_high {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r) {x : ℝ} (hx : t s K ℓ ≤ x)
    (hx1 : x ≤ 1) : P (b ℓ) x = P (b ℓ) (t s K (ℓ - 1)) + (x - t s K ℓ) := by
  rw [← hp.b_mid hs hr hw h1 h2 h3]
  refine (hw.ub _).P_one hx ?_
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have h : ∀ᵐ y : ℝ, t s K (m + 1) < y → y < 1 → b (m + 1) y = 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact hp.high (by omega)
    · exact hp.bets m h0 (by omega) (by omega)
  filter_upwards [h] with y hy ha hb
  exact hy ha (by linarith)

/-- The total measure of the hands with which the `ℓ`th bet is made. -/
lemma b_total {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r) :
    P (b ℓ) 1 = P (b ℓ) (t s K (ℓ - 1)) + V s K ℓ := by
  rw [hp.b_high hs hr hw h1 h2 h3 (t_le_one hs (by omega)) le_rfl]
  unfold t; ring

/-- The first bet is made with almost all hands below `t_0`. -/
lemma b_low (h : r = 1) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ t s K 0) : P (b 1) x = x := by
  have := (hw.ub 1).P_one hx (by
    filter_upwards [hp.low h] with y hy ha hb
    exact hy ha (by linarith))
  rw [this, P_zero]; ring

/-- The `(ℓ+1)`th bet is called with almost no hand below `t_ℓ`. -/
lemma k_low {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ t s K ℓ) :
    P (k (ℓ + 1)) x = 0 := by
  have := (hw.uk (ℓ + 1)).P_null hx (by
    filter_upwards [hp.no_call (ℓ + 1) (by omega) (by omega) (by omega)] with y hy ha hb
    exact hy ha (by simp only [Nat.add_sub_cancel]; linarith))
  rw [this, P_zero]

/-- The `(ℓ+1)`th bet is called with almost all hands of `(t_{ℓ+1}, t_{ℓ+2})`. -/
lemma k_mid {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) {x : ℝ} (hx : t s K (ℓ + 1) ≤ x)
    (hx1 : x ≤ t s K (ℓ + 2)) :
    P (k (ℓ + 1)) x = P (k (ℓ + 1)) (t s K (ℓ + 1)) + (x - t s K (ℓ + 1)) := by
  refine (hw.uk (ℓ + 1)).P_one hx ?_
  filter_upwards [hp.calls (ℓ + 1) (by omega) (by omega) (by omega)] with y hy ha hb
  exact hy ha (by rw [show ℓ + 1 + 1 = ℓ + 2 from rfl]; linarith)

/-- The `(ℓ+1)`th bet is called with almost no hand above `t_{ℓ+2}`. -/
lemma k_high {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) {x : ℝ} (hx : t s K (ℓ + 2) ≤ x) (hx1 : x ≤ 1) :
    P (k (ℓ + 1)) x = P (k (ℓ + 1)) (t s K (ℓ + 1)) + (t s K (ℓ + 2) - t s K (ℓ + 1)) := by
  rw [← hp.k_mid hs hr hw h2 h3 (t_step hs (by omega)).le le_rfl]
  refine (hw.uk (ℓ + 1)).P_null hx ?_
  filter_upwards [hp.bets (ℓ + 1) (by omega) (by omega) (by omega)] with y hy ha hb
  have h4 := hy ha (by linarith)
  have := hw.le (ℓ + 1) y
  have := (hw.uk (ℓ + 1)).nonneg y
  linarith

end Pre

/-! ## The gains of the other player -/

/-- What the plans of the other player gain against a strategy that satisfies the conditions. -/
structure Table (K r : ℕ) (s : ℕ → ℝ) (G : ℕ → Bool → ℝ → ℝ) : Prop where
  call_ge : ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → ∀ x, t s K ℓ ≤ x → x ≤ 1 →
    G ℓ true x - G ℓ false x = 2 * s ℓ * (x - t s K ℓ)
  call_le : ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → ∀ x, 0 ≤ x → x ≤ t s K ℓ → G ℓ true x ≤ G ℓ false x
  call_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, t s K (ℓ - 1) ≤ x → x ≤ t s K ℓ →
    G ℓ true x = G ℓ false x
  bet_le : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, 0 ≤ x → x ≤ t s K ℓ → G (ℓ + 2) false x = G ℓ false x
  bet_mid : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, t s K ℓ ≤ x → x ≤ t s K (ℓ + 1) →
    G (ℓ + 2) false x ≤ G ℓ true x
  bet_ge : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, t s K (ℓ + 1) ≤ x → x ≤ t s K (ℓ + 2) →
    G (ℓ + 2) false x - G ℓ true x = 2 * d s (ℓ + 1) * (x - t s K (ℓ + 1))
  both : ∀ ℓ, ℓ + 2 ≤ K → ℓ % 2 = r → ∀ x, t s K (ℓ + 2) ≤ x → x ≤ 1 →
    G (ℓ + 2) true x - G ℓ true x = 2 * d s (ℓ + 1) * (t s K (ℓ + 2) - t s K (ℓ + 1)) +
      2 * (s (ℓ + 2) - s ℓ) * (x - t s K (ℓ + 2))
  last : (K + 1) % 2 = r → ∀ x, G (K + 1) true x = G (K + 1) false x

section table

variable (hs : Stakes K s) (hr : r < 2) (hw : Wt K b k)

include hs hr hw

/-- Calling instead of folding, above `t_ℓ`, if the bluffs for the `ℓ`th bet have measure `β_ℓ`. -/
lemma call_high (hp : Pre K r s b k) (hg : Gn K r s b k G) {ℓ : ℕ} (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r)
    (hb : 1 ≤ ℓ → P (b ℓ) (t s K (ℓ - 1)) = β s K ℓ) {x : ℝ} (hx : t s K ℓ ≤ x) (hx1 : x ≤ 1) :
    G ℓ true x - G ℓ false x = 2 * s ℓ * (x - t s K ℓ) := by
  have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx
  rcases Nat.eq_zero_or_pos ℓ with rfl | h1
  · rw [hg.call0 (by omega) x hx0 hx1, hs.zero]; ring
  · rw [hg.call ℓ h1 h2 h3 x hx0 hx1, hp.b_high hs hr hw h1 h2 h3 hx hx1,
      hp.b_total hs hr hw h1 h2 h3, hb h1]
    have e := sig_mul_β hs h1 h2
    unfold sig d at e
    linear_combination e

variable (hc : Conds K r s b k)

include hc

/-- The measure of the bluffs for the `ℓ`th bet. -/
lemma b_bluffs {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r) :
    P (b ℓ) (t s K (ℓ - 1)) = β s K ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have := hc.pre.b_low hs hr hw (by omega) (t_pos hs (Nat.zero_le _)).le le_rfl
    simp only [zero_add]
    rw [this, t_zero]
  · have := (hc.faced m h0 (by omega) (by omega)).bluffs
    exact this

/-- The measure of all hands with which the `(ℓ+2)`th bet is made. -/
lemma b_all {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) :
    P (b (ℓ + 2)) 1 = β s K (ℓ + 2) + V s K (ℓ + 2) := by
  rcases (show ℓ + 2 ≤ K ∨ ℓ + 1 = K by omega) with h | h
  · rw [hc.pre.b_total hs hr hw (by omega) h (by omega),
      b_bluffs hs hr hw hc (by omega) h (by omega)]
  · have e : b (ℓ + 2) = fun _ => 0 := by
      funext x; rw [show ℓ + 2 = K + 1 by omega]; exact hw.last x
    rw [e, show ℓ + 2 = K + 1 by omega, β_last hs, V_last hs]
    simp [P]

/-- The measure of the hands of `(0, t_{ℓ+1})` with which the `(ℓ+1)`th bet is called. -/
lemma k_calls {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) :
    P (k (ℓ + 1)) (t s K (ℓ + 1)) = s ℓ / s (ℓ + 1) * (t s K (ℓ + 1) - t s K ℓ) := by
  have h := (hc.faced (ℓ + 1) (by omega) (by omega) (by omega)).call_eq
  simp only [Nat.add_sub_cancel] at h
  rw [(hw.uk (ℓ + 1)).integral_eq, hc.pre.k_low hs hr hw h2 h3 (t_pos hs (by omega)).le le_rfl] at h
  linarith

/-- Betting and folding to the next bet instead of folding. -/
lemma bet_eq (hg : Gn K r s b k G) {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : G (ℓ + 2) false x - G ℓ false x = 2 * s (ℓ + 1) * P (k (ℓ + 1)) x := by
  have hE : (if ℓ = 0 then 2 * V s K 0 else sig s ℓ * P (b ℓ) 1) = 2 * s ℓ * V s K ℓ := by
    split_ifs with h0
    · subst h0; rw [hs.zero]; ring
    · have h1 : 1 ≤ ℓ := by omega
      rw [hc.pre.b_total hs hr hw h1 h2.le h3, b_bluffs hs hr hw hc h1 h2.le h3,
        β_add_V hs h1 h2.le]
      have := (hs.sig_pos h1 h2.le).ne'
      field_simp
  have hk : P (k (ℓ + 1)) 1 = s ℓ / s (ℓ + 1) * (t s K (ℓ + 1) - t s K ℓ) +
      (t s K (ℓ + 2) - t s K (ℓ + 1)) := by
    rw [hc.pre.k_high hs hr hw h2 h3 (t_le_one hs (by omega)) le_rfl, k_calls hs hr hw hc h2 h3]
  have e := key_sum hs h2
  rw [hg.bet ℓ h2 h3 x hx hx1, hE, b_all hs hr hw hc h2 h3, hk]
  rw [sig_succ] at e ⊢
  linear_combination -e

/-- **The gains of the other player** against a strategy that satisfies the conditions. -/
theorem table (hg : Gn K r s b k G) : Table K r s G where
  call_ge ℓ h2 h3 x hx hx1 := call_high hs hr hw hc.pre hg h2 h3
    (fun h1 => b_bluffs hs hr hw hc h1 h2 h3) hx hx1
  call_le ℓ h2 h3 x hx hx1 := by
    have hx2 : x ≤ 1 := hx1.trans (t_le_one hs (by omega))
    rcases Nat.eq_zero_or_pos ℓ with rfl | h1
    · have := hg.call0 (by omega) x hx hx2
      linarith
    · have e := hg.call ℓ h1 h2 h3 x hx hx2
      have hb := b_bluffs hs hr hw hc h1 h2 h3
      rw [hc.pre.b_total hs hr hw h1 h2 h3, hb] at e
      have h4 := (hw.ub ℓ).P_mono hx1
      rw [hc.pre.b_mid hs hr hw h1 h2 h3, hb] at h4
      have h5 := sig_mul_β hs h1 h2
      unfold sig d at h5
      have h6 := mul_le_mul_of_nonneg_left h4 (hs.s_pos h2).le
      nlinarith
  call_eq ℓ h1 h2 h3 x hx hx1 := by
    have hx2 : x ≤ 1 := hx1.trans (t_le_one hs (by omega))
    have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx
    have e := hg.call ℓ h1 h2 h3 x hx0 hx2
    have hb := b_bluffs hs hr hw hc h1 h2 h3
    have h4 := (hw.ub ℓ).P_mono hx1
    have h4' := (hw.ub ℓ).P_mono hx
    rw [hc.pre.b_mid hs hr hw h1 h2 h3, hb] at h4
    rw [hb] at h4'
    rw [hc.pre.b_total hs hr hw h1 h2 h3, hb, le_antisymm h4 h4'] at e
    have h5 := sig_mul_β hs h1 h2
    unfold sig d at h5
    linarith
  bet_le ℓ h2 h3 x hx hx1 := by
    have := bet_eq hs hr hw hc hg h2 h3 hx (hx1.trans (t_le_one hs (by omega)))
    rw [hc.pre.k_low hs hr hw h2 h3 hx hx1] at this
    linarith
  bet_mid ℓ h2 h3 x hx hx1 := by
    have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx
    have hx2 : x ≤ 1 := hx1.trans (t_le_one hs (by omega))
    have e := bet_eq hs hr hw hc hg h2 h3 hx0 hx2
    have e' := call_high hs hr hw hc.pre hg h2.le h3
      (fun h1 => b_bluffs hs hr hw hc h1 h2.le h3) hx hx2
    have h := (hc.faced (ℓ + 1) (by omega) (by omega) (by omega)).call_ge x
      (by simpa using hx) hx1
    simp only [Nat.add_sub_cancel] at h
    rw [(hw.uk (ℓ + 1)).integral_eq, k_calls hs hr hw hc h2 h3] at h
    have hsp := hs.s_pos (ℓ := ℓ + 1) (by omega)
    have h5 := mul_le_mul_of_nonneg_left h hsp.le
    have e5 : s (ℓ + 1) * (s ℓ / s (ℓ + 1)) = s ℓ := by field_simp
    have e6 : s (ℓ + 1) * (s ℓ / s (ℓ + 1) * (t s K (ℓ + 1) - x)) = s ℓ * (t s K (ℓ + 1) - x) := by
      linear_combination (t s K (ℓ + 1) - x) * e5
    have e7 : s (ℓ + 1) * (s ℓ / s (ℓ + 1) * (t s K (ℓ + 1) - t s K ℓ) - P (k (ℓ + 1)) x) =
        s ℓ * (t s K (ℓ + 1) - t s K ℓ) - s (ℓ + 1) * P (k (ℓ + 1)) x := by
      linear_combination (t s K (ℓ + 1) - t s K ℓ) * e5
    rw [e6, e7] at h5
    nlinarith
  bet_ge ℓ h2 h3 x hx hx1 := by
    have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx
    have hx2 : x ≤ 1 := hx1.trans (t_le_one hs (by omega))
    have e := bet_eq hs hr hw hc hg h2 h3 hx0 hx2
    have e' := call_high hs hr hw hc.pre hg h2.le h3 (fun h1 => b_bluffs hs hr hw hc h1 h2.le h3)
      ((t_step hs (by omega)).le.trans hx) hx2
    rw [hc.pre.k_mid hs hr hw h2 h3 hx hx1, k_calls hs hr hw hc h2 h3] at e
    have hsp := (hs.s_pos (ℓ := ℓ + 1) (by omega)).ne'
    have e5 : s (ℓ + 1) * (s ℓ / s (ℓ + 1)) = s ℓ := by field_simp
    rw [d_succ]
    linear_combination e - e' + 2 * (t s K (ℓ + 1) - t s K ℓ) * e5
  both ℓ h2 h3 x hx hx1 := by
    have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx
    have e := bet_eq hs hr hw hc hg (ℓ := ℓ) (by omega) h3 hx0 hx1
    have e' := call_high hs hr hw hc.pre hg (ℓ := ℓ) (by omega) h3
      (fun h1 => b_bluffs hs hr hw hc h1 (by omega) h3)
      ((t_mono hs (by omega) (by omega)).trans hx) hx1
    have e'' := call_high hs hr hw hc.pre hg h2 (by omega)
      (fun h1 => b_bluffs hs hr hw hc h1 (by omega) (by omega)) hx hx1
    rw [hc.pre.k_high hs hr hw (by omega) h3 hx hx1, k_calls hs hr hw hc (by omega) h3] at e
    have hsp := (hs.s_pos (ℓ := ℓ + 1) (by omega)).ne'
    have e5 : s (ℓ + 1) * (s ℓ / s (ℓ + 1)) = s ℓ := by field_simp
    rw [d_succ]
    linear_combination e - e' + e'' + 2 * (t s K (ℓ + 1) - t s K ℓ) * e5
  last := hg.last

end table

/-! ## The strategies of the theorem on raises satisfy the conditions -/

/-- The weights of the strategies `strat1C` and `strat2C` (see `WeightFormulas`). -/
structure Explicit (K r : ℕ) (s : ℕ → ℝ) (b k : ℕ → ℝ → ℝ) : Prop where
  first : r = 1 → ∀ x, 0 ≤ x → x < 1 → b 1 x = if x < β s K 1 ∨ t s K 1 ≤ x then 1 else 0
  check : r = 1 → ∀ x, 0 ≤ x → x < 1 → k 0 x = if β s K 1 ≤ x ∧ x < t s K 1 then 1 else 0
  bet : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, 0 ≤ x → x < 1 →
    b ℓ x = if (y s K ℓ ≤ x ∧ x < c s K (ℓ - 1)) ∨ t s K ℓ ≤ x then 1 else 0
  call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 ≠ r → ∀ x, 0 ≤ x → x < 1 →
    k ℓ x = if c s K ℓ ≤ x ∧ x < t s K (ℓ + 1) then 1 else 0

namespace Explicit

variable (hs : Stakes K s) (hr : r < 2) (hw : Wt K b k) (he : Explicit K r s b k)

include hs hr hw he

lemma c_pos {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < c s K ℓ :=
  (t_pos hs (by omega)).trans (t_lt_c' hs h1 h2)

lemma c_lt_one {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : c s K ℓ < 1 :=
  (c_lt_t hs h1 h2).trans (t_lt_one hs h2)

lemma k_low {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 ≠ r) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ c s K ℓ) : P (k ℓ) x = 0 := by
  rw [(hw.uk ℓ).P_null hx (ae_of_all _ fun z ha hb => ?_), P_zero]
  rw [he.call ℓ h1 h2 h3 z ha.le (by linarith [c_lt_one hs hr hw he h1 h2]), ite_eq_right]
  intro h
  linarith [h.1]

lemma k_high {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 ≠ r) {x : ℝ} (hx : c s K ℓ ≤ x)
    (hx1 : x ≤ t s K (ℓ + 1)) : P (k ℓ) x = x - c s K ℓ := by
  rw [(hw.uk ℓ).P_one hx (ae_of_all _ fun z ha hb => ?_),
    k_low hs hr hw he h1 h2 h3 (c_pos hs hr hw he h1 h2).le le_rfl]
  · ring
  · rw [he.call ℓ h1 h2 h3 z (by linarith [c_pos hs hr hw he h1 h2])
      (by linarith [t_le_one hs (ℓ := ℓ + 1) (by omega)]), ite_eq_left]
    exact ⟨ha.le, by linarith⟩

lemma b_low {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (h3 : ℓ % 2 ≠ r) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ y s K (ℓ + 1)) : P (b (ℓ + 1)) x = 0 := by
  have h4 := y_lt_c hs h1 h2
  have h5 := c_lt_t hs h1 h2.le
  have h6 := t_step hs h2.le
  rw [(hw.ub (ℓ + 1)).P_null hx (ae_of_all _ fun z ha hb => ?_), P_zero]
  rw [he.bet (ℓ + 1) (by omega) (by omega) (by omega) z ha.le
    (by linarith [t_le_one hs (ℓ := ℓ + 1) (by omega)]), ite_eq_right]
  rintro (h | h)
  · linarith [h.1]
  · linarith

lemma b_bluffs {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (h3 : ℓ % 2 ≠ r) :
    P (b (ℓ + 1)) (t s K ℓ) = β s K (ℓ + 1) := by
  have h4 := y_lt_c hs h1 h2
  have h5 := c_lt_t hs h1 h2.le
  have h6 := t_step hs h2.le
  have h7 := t_le_one hs (ℓ := ℓ + 1) (by omega)
  have h8 : 0 < y s K (ℓ + 1) := (t_pos hs (by omega)).trans (t_lt_y' hs h1 h2.le)
  have e1 : P (b (ℓ + 1)) (c s K ℓ) =
      P (b (ℓ + 1)) (y s K (ℓ + 1)) + (c s K ℓ - y s K (ℓ + 1)) := by
    refine (hw.ub (ℓ + 1)).P_one h4.le (ae_of_all _ fun z ha hb => ?_)
    rw [he.bet (ℓ + 1) (by omega) (by omega) (by omega) z (by linarith) (by linarith), ite_eq_left]
    exact Or.inl ⟨ha.le, hb⟩
  have e2 : P (b (ℓ + 1)) (t s K ℓ) = P (b (ℓ + 1)) (c s K ℓ) := by
    refine (hw.ub (ℓ + 1)).P_null h5.le (ae_of_all _ fun z ha hb => ?_)
    rw [he.bet (ℓ + 1) (by omega) (by omega) (by omega) z (by linarith) (by linarith), ite_eq_right]
    rintro (h | h)
    · simp only [Nat.add_sub_cancel] at h; linarith [h.2]
    · linarith
  rw [e2, e1, b_low hs hr hw he h1 h2 h3 h8.le le_rfl]
  unfold y
  simp only [Nat.add_sub_cancel]
  ring

/-- The strategies of the theorem on raises satisfy the conditions. -/
theorem conds : Conds K r s b k where
  low h := ae_of_all _ fun x ha hb => by
    rw [t_zero] at hb
    rw [he.first h x ha.le (by linarith [β_one_lt_one hs]), ite_eq_left (Or.inl hb)]
  high h := ae_of_all _ fun x ha hb => by
    rw [he.first h x (by linarith [t_pos hs (ℓ := 1) (by omega)]) hb, ite_eq_left (Or.inr ha.le)]
  mid h := ae_of_all _ fun x ha hb => by
    have h1 := t_lt_one hs (ℓ := 1) hs.one_le
    have h2 := t_pos hs (ℓ := 0) (by omega)
    rw [he.check h x (by linarith) (by linarith), ite_eq_left]
    rw [t_zero] at ha
    exact ⟨ha.le, hb⟩
  faced ℓ h1 h2 h3 := by
    have hsp := hs.s_pos h2
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hct := c_lt_t hs h1 h2
    have htc := t_lt_c' hs h1 h2
    have htt := t_step hs h2
    have e := t_sub_c' hs (ℓ := m) (by omega)
    have ht0 := t_pos hs (ℓ := m) (by omega)
    simp only [Nat.add_sub_cancel] at htc
    have e5 : s (m + 1) * (s m / s (m + 1)) = s m := by field_simp
    have e6 : s m / s (m + 1) * (t s K (m + 1) - t s K m) = t s K (m + 1) - c s K (m + 1) := by
      field_simp; linarith
    have hP : P (k (m + 1)) (t s K (m + 1)) = t s K (m + 1) - c s K (m + 1) :=
      k_high hs hr hw he h1 h2 h3 hct.le htt.le
    refine ⟨ae_of_all _ fun x ha hb => ?_, ae_of_all _ fun x ha hb => ?_,
      ae_of_all _ fun x ha hb => ?_, fun z ha hb => ?_, ?_, ?_⟩
    · rcases h2.lt_or_eq with h | h
      · rw [he.bet (m + 1 + 1) (by omega) (by omega) (by omega) x
          (by linarith [t_pos hs (ℓ := m + 1 + 1) (by omega)]) hb, ite_eq_left (Or.inr ha.le)]
      · rw [h, t_last hs] at ha
        linarith
    · rw [he.call (m + 1) h1 h2 h3 x (by linarith)
          (by linarith [t_le_one hs (ℓ := m + 1 + 1) (by omega)]),
        ite_eq_left ⟨by linarith, hb⟩]
    · simp only [Nat.add_sub_cancel] at hb
      rw [he.call (m + 1) h1 h2 h3 x ha.le (by linarith [c_lt_one hs hr hw he h1 h2]), ite_eq_right]
      intro h; linarith [h.1]
    · simp only [Nat.add_sub_cancel] at ha ⊢
      rw [(hw.uk _).integral_eq, hP]
      rcases le_total z (c s K (m + 1)) with hz | hz
      · rw [k_low hs hr hw he h1 h2 h3 (by linarith) hz, ← e6, sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hs.s_pos (by omega)).le hsp.le)
      · rw [k_high hs hr hw he h1 h2 h3 hz (by linarith)]
        have h7 : s m / s (m + 1) ≤ 1 := by
          rw [div_le_one hsp]; exact (hs.lt m (by omega)).le
        nlinarith
    · simp only [Nat.add_sub_cancel]
      rw [(hw.uk _).integral_eq, hP, k_low hs hr hw he h1 h2 h3 ht0.le htc.le, e6, sub_zero]
    · rcases h2.lt_or_eq with h | h
      · exact b_bluffs hs hr hw he h1 h h3
      · have e0 : b (m + 1 + 1) = fun _ => 0 := by
          funext x; rw [h]; exact hw.last x
        rw [e0, h, β_last hs]
        simp

end Explicit

end AllOptAux

end VNOpen.Raise
