import KuhnLean.KNGaps.NewmanContNum
import KuhnLean.VNGeneral.Bets

/-!
# Newman's continuous model with whole-number bets: Theorem `thm:cont`

The hands `x` (first player) and `y` (second player) are independent and uniform on `[0, 1]`; each
antes one chip.  The first player checks (showdown for the antes) or bets a whole number `s` of
chips with `1 ≤ s ≤ b` (`b : ℕ∞`; for `b = ⊤` every positive whole number is allowed); the second
player folds (the first player wins `1`) or calls (showdown for `1 + s`).

* A strategy of the first player (`IsStrat1 b β`) is a family of measurable functions `β s`
  (the probability of the bet `s`), nonnegative, zero for the bets that are not allowed, of total
  at most `1` (the first player checks with the remaining probability), and with a finite expected bet
  `∑ s β_s(x) < ∞` at every hand (automatic for finite `b`, see `isStrat1_of_finite`).
* A strategy of the second player (`IsStrat2 γ`) is a family of measurable functions
  `γ s : ℝ → [0, 1]`, the probability of a call of the bet `s`.
* `W β γ = ∫_0^1 ∫_0^1 payoff`, the first player's expected winnings (as an iterated integral,
  the first player's hand outside).

The strategies of the paper: `gStar` (call `s` iff `y > t_s`) and `bStar` (via the action `act`:
check on `(a, c]`, bet `s` on `(v_{s-1}, v_s]`, bluff with `s` on `(p_{s-1}, p_s] ⊆ (0, a]`, an
interval of length `β_s`).

Main theorem: `thm_cont`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open KNGaps.NewmanContNum
open VNGeneral.Bets (sgn measurable_sgn sgn_cases abs_sgn_le integrable_of_bdd)

noncomputable section

namespace KNGaps.NewmanContGame

/-! ### The game -/

/-- The bets allowed with the limit `b`: `1 ≤ s ≤ b`. -/
def Allowed (b : ℕ∞) (s : ℕ) : Prop := 1 ≤ s ∧ (s : ℕ∞) ≤ b

/-- A strategy of the first player. -/
def IsStrat1 (b : ℕ∞) (β : ℕ → ℝ → ℝ) : Prop :=
  (∀ s, Measurable (β s)) ∧ (∀ s x, 0 ≤ β s x) ∧ (∀ s x, ¬ Allowed b s → β s x = 0) ∧
    (∀ x, Summable fun s : ℕ => (s : ℝ) * β s x) ∧ (∀ x, ∑' s, β s x ≤ 1)

/-- A strategy of the second player. -/
def IsStrat2 (γ : ℕ → ℝ → ℝ) : Prop := ∀ s, Measurable (γ s) ∧ ∀ y, 0 ≤ γ s y ∧ γ s y ≤ 1

/-- What the bet `s` wins with the hands `x`, `y` when the second player calls with probability `g`. -/
def betPay (s : ℕ) (g x y : ℝ) : ℝ := (1 - g) + g * ((1 + s) * sgn (x - y))

/-- The first player's expected winnings with the hands `x`, `y`. -/
def payoff (β γ : ℕ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 - ∑' s, β s x) * sgn (x - y) + ∑' s, β s x * betPay s (γ s y) x y

/-- The first player's expected winnings `W(β, γ)`. -/
def W (β γ : ℕ → ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, payoff β γ x y

/-! ### Integrals of the sign function -/

lemma ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  simp [ae_iff, measure_singleton]

lemma ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) (a c : ℝ) :
    IntervalIntegrable f volume a c := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
    hf.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma ii_sgn (a c : ℝ) : IntervalIntegrable sgn volume a c := ii_of_bdd measurable_sgn 1 abs_sgn_le a c

lemma sgn_neg (t : ℝ) : sgn (-t) = -sgn t := by
  unfold sgn
  rcases lt_trichotomy t 0 with h | h | h
  · simp [h, not_lt.2 h.le, neg_pos.2 h]
  · simp [h]
  · simp [h, not_lt.2 h.le, neg_lt_zero.2 h]

lemma integral_sgn_zero (β : ℝ) : ∫ t in (0 : ℝ)..β, sgn t = |β| := by
  rcases le_total 0 β with h | h
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
    · simp [abs_of_nonneg h]
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le h] at ht; simp [sgn, ht.1]
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (-1 : ℝ)) ?_]
    · simp [abs_of_nonpos h]
    filter_upwards [ae_ne 0] with t ht0 ht
    rw [uIoc_of_ge h] at ht
    have : t < 0 := lt_of_le_of_ne ht.2 ht0
    simp [sgn, this, not_lt.2 this.le]

lemma integral_sgn (α β : ℝ) : ∫ t in α..β, sgn t = |β| - |α| := by
  rw [← integral_add_adjacent_intervals (ii_sgn α 0) (ii_sgn 0 β), integral_symm,
    integral_sgn_zero, integral_sgn_zero]; ring

/-- `∫_lo^hi sgn(t - c) dt = |hi - c| - |lo - c|`. -/
lemma integral_sgn_sub (lo hi c : ℝ) : ∫ t in lo..hi, sgn (t - c) = |hi - c| - |lo - c| := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => sgn t) c, integral_sgn]

/-- `∫_lo^hi sgn(x - y) dy = |lo - x| - |hi - x|`. -/
lemma integral_sgn_sub' (lo hi x : ℝ) : ∫ y in lo..hi, sgn (x - y) = |lo - x| - |hi - x| := by
  have : (fun y => sgn (x - y)) = fun y => -sgn (y - x) := funext fun y => by rw [← sgn_neg, neg_sub]
  rw [this, intervalIntegral.integral_neg, integral_sgn_sub]; ring

/-- Checking with the hand `x ∈ [0, 1]` wins `2x - 1`. -/
lemma integral_check {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∫ y in (0 : ℝ)..1, sgn (x - y) = 2 * x - 1 := by
  rw [integral_sgn_sub', abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

lemma measurable_sgn_sub : Measurable fun p : ℝ × ℝ => sgn (p.1 - p.2) :=
  measurable_sgn.comp (measurable_fst.sub measurable_snd)

lemma abs_betPay_le (s : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (x y : ℝ) :
    |betPay s g x y| ≤ s + 2 := by
  unfold betPay
  have h1 := abs_sgn_le (x - y)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  calc |(1 - g) + g * ((1 + s) * sgn (x - y))| ≤ |1 - g| + |g * ((1 + s) * sgn (x - y))| := abs_add_le _ _
    _ = (1 - g) + g * ((1 + s) * |sgn (x - y)|) := by
        rw [abs_of_nonneg (by linarith), abs_mul, abs_mul, abs_of_nonneg hg0,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + s)]
    _ ≤ (1 - g) + g * ((1 + s) * 1) := by gcongr
    _ ≤ s + 2 := by nlinarith

lemma measurable_betPay (s : ℕ) {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    Measurable fun y => betPay s (g y) x y := by
  unfold betPay
  have : Measurable fun y => sgn (x - y) := measurable_sgn.comp (measurable_const.sub measurable_id)
  fun_prop

/-! ### The second player's strategy and what each bet wins against it -/

/-- The second player calls the bet `s` iff the hand exceeds `t_s`. -/
def gStar (b : ℕ∞) (s : ℕ) (y : ℝ) : ℝ := if tt b s < y then 1 else 0

lemma measurable_gStar (b : ℕ∞) (s : ℕ) : Measurable (gStar b s) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

lemma gStar_mem (b : ℕ∞) (s : ℕ) (y : ℝ) : 0 ≤ gStar b s y ∧ gStar b s y ≤ 1 := by
  unfold gStar; split_ifs <;> norm_num

lemma isStrat2_gStar (b : ℕ∞) : IsStrat2 (gStar b) := fun s => ⟨measurable_gStar b s, gStar_mem b s⟩

/-- The line `L_s(x) = (1+s)(2x-1) - s t_s` (`L_0(x) = 2x - 1`). -/
def L (b : ℕ∞) (s : ℕ) (x : ℝ) : ℝ := (1 + s) * (2 * x - 1) - s * tt b s

/-- What the bet `s` wins with the hand `x` against `gStar`. -/
def Pstar (b : ℕ∞) (s : ℕ) (x : ℝ) : ℝ := tt b s + (1 + s) * (2 * max x (tt b s) - tt b s - 1)

lemma integral_betPay_gStar (b : ℕ∞) (s : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, betPay s (gStar b s y) x y = Pstar b s x := by
  have ht0 := tt_nonneg b s
  have ht1 := tt_le_one b s
  have hi : ∀ a c, IntervalIntegrable (fun y => betPay s (gStar b s y) x y) volume a c :=
    fun a c => ii_of_bdd (measurable_betPay s (measurable_gStar b s) x) _
      (fun y => abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y) a c
  rw [← integral_add_adjacent_intervals (hi 0 (tt b s)) (hi (tt b s) 1)]
  have h1 : ∫ y in (0 : ℝ)..tt b s, betPay s (gStar b s y) x y = tt b s := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) (ae_of_all _ fun y hy => ?_)]
    · simp
    rw [uIoc_of_le ht0] at hy; simp [betPay, gStar, not_lt.2 hy.2]
  have h2 : ∫ y in tt b s..1, betPay s (gStar b s y) x y = (1 + s) * (|tt b s - x| - |1 - x|) := by
    rw [intervalIntegral.integral_congr_ae (g := fun y => (1 + (s : ℝ)) * sgn (x - y)) (ae_of_all _ fun y hy => ?_)]
    · rw [intervalIntegral.integral_const_mul, integral_sgn_sub']
    rw [uIoc_of_le ht1] at hy; simp [betPay, gStar, hy.1]
  rw [h1, h2, Pstar, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
  rcases le_total x (tt b s) with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring

lemma L_tt (b : ℕ∞) (s : ℕ) : L b s (tt b s) = 1 - 2 * u b := by
  have := two_tt b s
  unfold L; linarith

lemma L_mono (b : ℕ∞) (s : ℕ) {x y : ℝ} (h : x ≤ y) : L b s x ≤ L b s y := by
  unfold L; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; nlinarith

lemma Pstar_eq (b : ℕ∞) (s : ℕ) (x : ℝ) : Pstar b s x = max (1 - 2 * u b) (L b s x) := by
  have h2 := two_tt b s
  rcases le_total x (tt b s) with h | h
  · rw [Pstar, max_eq_right h, max_eq_left]
    · linarith
    · rw [← L_tt b s]; exact L_mono b s h
  · rw [Pstar, max_eq_left h, max_eq_right]
    · unfold L; ring
    · rw [← L_tt b s]; exact L_mono b s h

/-- `L_s(x) = 1 + 2u - 2((1+s)(1-x) + 2u/(s+2))`. -/
lemma L_eq (b : ℕ∞) (s : ℕ) (x : ℝ) :
    L b s x = 1 + 2 * u b - 2 * ((1 + s) * (1 - x) + 2 * u b / ((s : ℝ) + 2)) := by
  unfold L tt; field_simp; ring

lemma L_sub (b : ℕ∞) (r s : ℕ) (x : ℝ) :
    L b r x - L b s x = 2 * ((s : ℝ) - r) * ((1 - x) - 2 * u b / (((s : ℝ) + 2) * ((r : ℝ) + 2))) := by
  rw [L_eq, L_eq]; field_simp; ring

/-- Bluffing hands: every option is at most `1 - 2u`. -/
lemma L_le_bluff (b : ℕ∞) (s : ℕ) {x : ℝ} (hx : x ≤ aa b) : L b s x ≤ 1 - 2 * u b := by
  rw [L_eq]
  have hu := u_pos b
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hz : u b ≤ 1 - x := by unfold aa at hx; linarith
  have key : 2 * u b ≤ (1 + s) * (1 - x) + 2 * u b / ((s : ℝ) + 2) := by
    have h1 : (1 + s) * u b ≤ (1 + s) * (1 - x) := mul_le_mul_of_nonneg_left hz (by linarith)
    have h2 : 2 * u b ≤ (1 + s) * u b + 2 * u b / ((s : ℝ) + 2) := by
      rw [← sub_nonneg]
      have : (1 + s) * u b + 2 * u b / ((s : ℝ) + 2) - 2 * u b = u b * s * (s + 1) / (s + 2) := by
        field_simp; ring
      rw [this]; positivity
    linarith
  linarith

/-- Checking hands: no bet beats the check. -/
lemma L_le_check (b : ℕ∞) {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : x ≤ cc b) : L b s x ≤ L b 0 x := by
  have h := L_sub b 0 s x
  have hu := u_pos b
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hz : u b / 3 ≤ 1 - x := by unfold cc at hx; linarith
  have : 2 * u b / (((s : ℝ) + 2) * (((0 : ℕ) : ℝ) + 2)) ≤ u b / 3 := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have : 0 ≤ 2 * ((s : ℝ) - ((0 : ℕ) : ℝ)) * ((1 - x) - 2 * u b / (((s : ℝ) + 2) * (((0 : ℕ) : ℝ) + 2))) := by
    apply mul_nonneg
    · push_cast; linarith
    · linarith
  linarith

lemma L_zero (b : ℕ∞) (x : ℝ) : L b 0 x = 2 * x - 1 := by simp [L]

/-- Value hands with the bet `r`: no allowed bet `s` beats `r`. -/
lemma L_le_value (b : ℕ∞) {r s : ℕ} (hr : 1 ≤ r) (hsb : (s : ℕ∞) ≤ b) {x : ℝ}
    (hx1 : v b (r - 1) < x) (hx2 : x ≤ v b r) : L b s x ≤ L b r x := by
  have h := L_sub b r s x
  have hu := u_pos b
  rcases lt_trichotomy s r with hsr | hsr | hsr
  · -- `s < r`: `1 - x < ε_{r-1} ≤ 2u/((r+1)(r+2)) ≤ 2u/((s+2)(r+2))`
    have h1 := eps_pred_le b hr
    have hz : 1 - x < eps b (r - 1) := by unfold v at hx1; linarith
    have hsr' : (s : ℝ) + 2 ≤ r + 1 := by exact_mod_cast (by omega : s + 2 ≤ r + 1)
    have h2 : 2 * u b / (((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ 2 * u b / (((s : ℝ) + 2) * ((r : ℝ) + 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have : ((s : ℝ) - r) * ((1 - x) - 2 * u b / (((s : ℝ) + 2) * ((r : ℝ) + 2))) ≥ 0 := by
      apply mul_nonneg_of_nonpos_of_nonpos
      · have : (s : ℝ) < r := by exact_mod_cast hsr
        linarith
      · linarith
    linarith
  · subst hsr; simp
  · -- `s > r`: then `r < b`, `1 - x ≥ ε_r = 2u/((r+2)(r+3)) ≥ 2u/((s+2)(r+2))`
    have hrb : (r : ℕ∞) < b := lt_of_lt_of_le (by exact_mod_cast hsr) hsb
    have hz : eps b r ≤ 1 - x := by unfold v at hx2; linarith
    rw [eps, e_of_lt hrb] at hz
    have hsr' : (r : ℝ) + 3 ≤ s + 2 := by exact_mod_cast (by omega : r + 3 ≤ s + 2)
    have h2 : 2 * u b / (((s : ℝ) + 2) * ((r : ℝ) + 2)) ≤ u b * (2 / (((r : ℝ) + 2) * ((r : ℝ) + 3))) := by
      rw [← mul_div_assoc, mul_comm (u b) 2]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have : ((s : ℝ) - r) * ((1 - x) - 2 * u b / (((s : ℝ) + 2) * ((r : ℝ) + 2))) ≥ 0 := by
      apply mul_nonneg
      · have : (r : ℝ) < s := by exact_mod_cast hsr
        linarith
      · linarith
    linarith

lemma L_le_three (b : ℕ∞) (s : ℕ) {x : ℝ} (hx : x ≤ 1) : L b s x ≤ 3 := by
  have h1 : L b s x ≤ L b s 1 := L_mono b s hx
  have h2 : L b s 1 = 1 + 2 * u b * s / ((s : ℝ) + 2) := by unfold L tt; field_simp; ring
  have h3 : 2 * u b * s / ((s : ℝ) + 2) ≤ 2 * u b := by
    rw [div_le_iff₀ (by positivity)]; have := u_pos b; nlinarith
  linarith [u_le b]

/-! ### The first player's strategy -/

open Classical in
/-- The first player's action with the hand `x`: `s ≥ 1` on `(p_{s-1}, p_s]` (bluffs) and on
`(v_{s-1}, v_s]` (bets for value), `0` (check) elsewhere. -/
def act (b : ℕ∞) (x : ℝ) : ℕ :=
  if h : ∃ s, 0 < x ∧ x ≤ p b s then Nat.find h
  else if h' : ∃ r, cc b < x ∧ x ≤ v b r then Nat.find h' else 0

/-- The first player's strategy: `β*_s(x) = 1` iff `act x = s ≥ 1`. -/
def bStar (b : ℕ∞) (s : ℕ) (x : ℝ) : ℝ := if s ≠ 0 ∧ act b x = s then 1 else 0

variable {b : ℕ∞}

lemma act_eq_of_bluff (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : x ∈ Ioc (p b (s - 1)) (p b s)) :
    act b x = s := by
  have hp0 := p_nonneg b (s - 1)
  have h : ∃ s, 0 < x ∧ x ≤ p b s := ⟨s, by linarith [hx.1], hx.2⟩
  unfold act
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by linarith [hx.1], hx.2⟩, fun n hn hn' => ?_⟩
  have := p_mono b (show n ≤ s - 1 by omega)
  linarith [hn'.2, hx.1]

lemma not_bluff_of_gt (hb : 1 ≤ b) {x : ℝ} (hx : aa b < x) : ¬ ∃ s, 0 < x ∧ x ≤ p b s := by
  rintro ⟨s, -, hs⟩; linarith [p_le_aa hb s]

lemma act_eq_of_value (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : x ∈ Ioc (v b (s - 1)) (v b s)) :
    act b x = s := by
  have hc := cc_le_v hb (s - 1)
  have hn : ¬ ∃ s, 0 < x ∧ x ≤ p b s := not_bluff_of_gt hb (by linarith [aa_lt_cc b, hx.1])
  have h : ∃ r, cc b < x ∧ x ≤ v b r := ⟨s, by linarith [hx.1], hx.2⟩
  unfold act
  rw [dif_neg hn, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by linarith [hx.1], hx.2⟩, fun n hn hn' => ?_⟩
  have := v_mono b (show n ≤ s - 1 by omega)
  linarith [hn'.2, hx.1]

lemma act_eq_zero_of_check (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Ioc (aa b) (cc b)) : act b x = 0 := by
  have hn : ¬ ∃ s, 0 < x ∧ x ≤ p b s := not_bluff_of_gt hb hx.1
  have hn' : ¬ ∃ r, cc b < x ∧ x ≤ v b r := by rintro ⟨r, h, -⟩; linarith [hx.2]
  unfold act; rw [dif_neg hn, dif_neg hn']

lemma act_cases (hb : 1 ≤ b) (x : ℝ) :
    act b x = 0 ∨ (1 ≤ act b x ∧ (x ∈ Ioc (p b (act b x - 1)) (p b (act b x)) ∨
      x ∈ Ioc (v b (act b x - 1)) (v b (act b x)))) := by
  unfold act
  split_ifs with h h'
  · right
    have hs := Nat.find_spec h
    have h1 : 1 ≤ Nat.find h := by
      by_contra h0
      have : Nat.find h = 0 := by omega
      rw [this, p_zero] at hs; linarith [hs.1]
    refine ⟨h1, Or.inl ⟨?_, hs.2⟩⟩
    have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    push_neg at this
    exact this hs.1
  · right
    have hs := Nat.find_spec h'
    have h1 : 1 ≤ Nat.find h' := by
      by_contra h0
      have : Nat.find h' = 0 := by omega
      rw [this, v_zero hb] at hs; linarith [hs.1, hs.2]
    refine ⟨h1, Or.inr ⟨?_, hs.2⟩⟩
    have := Nat.find_min h' (show Nat.find h' - 1 < Nat.find h' by omega)
    push_neg at this
    exact this hs.1
  · left; rfl

lemma act_zero_mem (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Ioo 0 1) (h : act b x = 0) :
    aa b ≤ x ∧ x ≤ cc b := by
  have hbl : ¬ ∃ s, 0 < x ∧ x ≤ p b s := by
    intro hE
    unfold act at h; rw [dif_pos hE] at h
    have := Nat.find_spec hE
    rw [h, p_zero] at this; linarith [this.1]
  by_contra hc
  rcases not_and_or.1 hc with h1 | h1
  · push_neg at h1
    obtain ⟨s, hs⟩ := exists_lt_p hb h1
    exact hbl ⟨s, hx.1, hs.le⟩
  · push_neg at h1
    obtain ⟨r, hr⟩ := exists_le_v (b := b) hx.2
    have hE : ∃ r, cc b < x ∧ x ≤ v b r := ⟨r, h1, hr⟩
    unfold act at h; rw [dif_neg hbl, dif_pos hE] at h
    have := Nat.find_spec hE
    rw [h, v_zero hb] at this; linarith [this.1, this.2]

lemma act_allowed (hb : 1 ≤ b) {x : ℝ} (h : act b x ≠ 0) : Allowed b (act b x) := by
  rcases act_cases hb x with h0 | ⟨h1, hmem⟩
  · exact absurd h0 h
  refine ⟨h1, ?_⟩
  by_contra hgt
  push_neg at hgt
  rcases hmem with hm | hm
  · have := p_sub_p (b := b) h1
    rw [bet_of_gt hgt] at this
    linarith [hm.1, hm.2]
  · have := v_sub_v b (act b x)
    rw [w_of_gt hgt] at this
    linarith [hm.1, hm.2]

/-- The hands with the action `s ≥ 1`. -/
lemma act_preimage (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) :
    act b ⁻¹' {s} = Ioc (p b (s - 1)) (p b s) ∪ Ioc (v b (s - 1)) (v b s) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_union]
  constructor
  · intro h
    rcases act_cases hb x with h0 | ⟨-, hm⟩
    · omega
    · rw [h] at hm; exact hm
  · rintro (h | h)
    · exact act_eq_of_bluff hb hs h
    · exact act_eq_of_value hb hs h

lemma measurable_act (hb : 1 ≤ b) : Measurable (act b) := by
  have h1 : ∀ n : ℕ, MeasurableSet (act b ⁻¹' {n + 1}) := fun n => by
    rw [act_preimage hb (by omega)]; exact measurableSet_Ioc.union measurableSet_Ioc
  refine measurable_to_countable' fun s => ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have : act b ⁻¹' {0} = (⋃ n : ℕ, act b ⁻¹' {n + 1})ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h n; omega
      · intro h; by_contra h'
        exact h (act b x - 1) (by omega)
    rw [this]; exact (MeasurableSet.iUnion h1).compl
  · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    exact h1 n

lemma bStar_eq (b : ℕ∞) (s : ℕ) (x : ℝ) : bStar b s x = if s ≠ 0 ∧ act b x = s then 1 else 0 := rfl

lemma tsum_bStar_mul (b : ℕ∞) (x : ℝ) (f : ℕ → ℝ) :
    ∑' s, bStar b s x * f s = if act b x = 0 then 0 else f (act b x) := by
  rw [tsum_eq_single (act b x)]
  · by_cases h : act b x = 0 <;> simp [bStar, h]
  · intro s hs; simp [bStar, Ne.symm hs]

lemma tsum_bStar (b : ℕ∞) (x : ℝ) : ∑' s, bStar b s x = if act b x = 0 then 0 else 1 := by
  have := tsum_bStar_mul b x (fun _ => 1)
  simpa using this

lemma isStrat1_bStar (hb : 1 ≤ b) : IsStrat1 b (bStar b) := by
  refine ⟨fun s => ?_, fun s x => ?_, fun s x hs => ?_, fun x => ?_, fun x => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases h : s = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, true_and]
      exact measurable_act hb (measurableSet_singleton s)
  · unfold bStar; split_ifs <;> norm_num
  · unfold bStar
    rw [if_neg]
    rintro ⟨h0, h1⟩
    exact hs (h1 ▸ act_allowed hb (h1 ▸ h0))
  · refine summable_of_ne_finset_zero (s := {act b x}) fun s hs => ?_
    simp only [Finset.mem_singleton] at hs
    simp [bStar, Ne.symm hs]
  · rw [tsum_bStar]; split_ifs <;> norm_num

/-! ### The second player's guarantee: `W(β, γ*) ≤ W(β*, γ*)` -/

/-- What the first player's strategy `β` wins with the hand `x` against `gStar`. -/
lemma inner_eq (b : ℕ∞) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, payoff β (gStar b) x y =
      (1 - ∑' s, β s x) * (2 * x - 1) + ∑' s, β s x * Pstar b s x := by
  obtain ⟨-, hnn, hzero, hsum, -⟩ := hβ
  set T := ∑' s, β s x with hT
  have hβ0 : β 0 x = 0 := hzero 0 x (fun h => by have := h.1; omega)
  have hle : ∀ s, β s x ≤ (s : ℝ) * β s x + 2 * β s x := fun s => by
    have := hnn s x; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; nlinarith
  have hβs : Summable fun s => β s x := by
    refine Summable.of_nonneg_of_le (fun s => hnn s x) (fun s => ?_) (hsum x)
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp [hβ0]
    · have : (1 : ℝ) ≤ s := by exact_mod_cast h
      nlinarith [hnn s x]
  have hB : Summable fun s : ℕ => ((s : ℝ) + 2) * β s x := by
    have := (hsum x).add (hβs.mul_left 2)
    refine this.congr fun s => by ring
  -- the integrand as a sum over the options
  set μ := volume.restrict (Ioc (0 : ℝ) 1)
  let H : ℕ → ℝ → ℝ := fun s y =>
    (if s = 0 then (1 - T) * sgn (x - y) else 0) + β s x * betPay s (gStar b s y) x y
  have hHm : ∀ s, Measurable (H s) := fun s => by
    have h1 : Measurable fun y => sgn (x - y) := measurable_sgn.comp (measurable_const.sub measurable_id)
    have h2 := measurable_betPay s (measurable_gStar b s) x
    exact (Measurable.ite (MeasurableSet.const _) (measurable_const.mul h1) measurable_const).add
      (measurable_const.mul h2)
  let B : ℕ → ℝ := fun s => (if s = 0 then |1 - T| else 0) + ((s : ℝ) + 2) * β s x
  have hHB : ∀ s y, |H s y| ≤ B s := fun s y => by
    have h1 := abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y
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
      _ = B s := by simp [μ]
  have hpay : ∀ y, payoff β (gStar b) x y = ∑' s, H s y := fun y => by
    have hs1 : Summable fun s => (if s = 0 then (1 - T) * sgn (x - y) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun s hs => by
        simp only [Finset.mem_singleton] at hs; simp [hs]
    have hs2 : Summable fun s => β s x * betPay s (gStar b s y) x y := by
      refine Summable.of_norm_bounded (g := fun s => ((s : ℝ) + 2) * β s x) hB fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn s x), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y)
        (hnn s x)
    simp only [H]
    rw [hs1.tsum_add hs2, tsum_ite_eq]
    rfl
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hpay]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm]
  have hterm : ∀ s, ∫ y, H s y ∂μ =
      (if s = 0 then (1 - T) * (2 * x - 1) else 0) + β s x * Pstar b s x := fun s => by
    have hi1 : Integrable (fun y => if s = 0 then (1 - T) * sgn (x - y) else 0) μ := by
      refine integrable_of_bdd ?_ |1 - T| fun y => ?_
      · exact Measurable.ite (MeasurableSet.const _)
          (measurable_const.mul (measurable_sgn.comp (measurable_const.sub measurable_id))) measurable_const
      · split_ifs
        · rw [abs_mul]; nlinarith [abs_sgn_le (x - y), abs_nonneg (1 - T)]
        · simp
    have hi2 : Integrable (fun y => β s x * betPay s (gStar b s y) x y) μ :=
      integrable_of_bdd (measurable_const.mul (measurable_betPay s (measurable_gStar b s) x))
        (|β s x| * (s + 2)) fun y => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y) (abs_nonneg _)
    simp only [H]
    rw [integral_add hi1 hi2, MeasureTheory.integral_const_mul]
    congr 1
    · split_ifs
      · rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_check hx0 hx1]
      · simp
    · rw [← intervalIntegral.integral_of_le zero_le_one, integral_betPay_gStar b s hx0 hx1]
  simp_rw [hterm]
  have hs1 : Summable fun s => (if s = 0 then (1 - T) * (2 * x - 1) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun s hs => by
      simp only [Finset.mem_singleton] at hs; simp [hs]
  have hs2 : Summable fun s => β s x * Pstar b s x := by
    refine Summable.of_norm_bounded (g := fun s => ((s : ℝ) + 2) * β s x) hB fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn s x), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hnn s x)
    rw [← integral_betPay_gStar b s hx0 hx1]
    refine (abs_integral_le_integral_abs zero_le_one).trans ?_
    calc ∫ y in (0 : ℝ)..1, |betPay s (gStar b s y) x y| ≤ ∫ y in (0 : ℝ)..1, ((s : ℝ) + 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((ii_of_bdd (measurable_betPay s (measurable_gStar b s) x) _ (fun y =>
              abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y) 0 1).abs)
            intervalIntegrable_const fun y _ =>
              abs_betPay_le s (gStar_mem b s y).1 (gStar_mem b s y).2 x y
      _ = (s : ℝ) + 2 := by simp
  rw [hs1.tsum_add hs2, tsum_ite_eq]

/-- What `β*` wins with the hand `x` against `γ*`: the best that any option wins (`φ(x)`). -/
def Mfun (b : ℕ∞) (x : ℝ) : ℝ := if act b x = 0 then 2 * x - 1 else Pstar b (act b x) x

lemma inner_bStar (hb : 1 ≤ b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0 : ℝ)..1, payoff (bStar b) (gStar b) x y = Mfun b x := by
  rw [inner_eq b (isStrat1_bStar hb) hx0 hx1, tsum_bStar, tsum_bStar_mul b x (fun s => Pstar b s x),
    Mfun]
  split_ifs <;> ring

/-- **Pointwise optimality of `β*` against `γ*`**: with every hand in `(0, 1)`, checking and every
allowed bet win at most `Mfun`. -/
lemma best_reply_pt (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    2 * x - 1 ≤ Mfun b x ∧ ∀ s, Allowed b s → Pstar b s x ≤ Mfun b x := by
  rcases act_cases hb x with h0 | ⟨h1, hm⟩
  · -- checking hands
    obtain ⟨ha, hc⟩ := act_zero_mem hb hx h0
    rw [Mfun, if_pos h0]
    refine ⟨le_rfl, fun s hs => ?_⟩
    rw [Pstar_eq]
    refine max_le (by unfold aa at ha; linarith) ?_
    rw [← L_zero]; exact L_le_check b hs.1 hc
  · rw [Mfun, if_neg (by omega)]
    set r := act b x
    rcases hm with hm | hm
    · -- bluffing hands
      have hxa : x ≤ aa b := hm.2.trans (p_le_aa hb r)
      have hP : Pstar b r x = 1 - 2 * u b := by
        rw [Pstar_eq]; exact max_eq_left (L_le_bluff b r hxa)
      rw [hP]
      refine ⟨?_, fun s _ => ?_⟩
      · rw [← L_zero]; exact L_le_bluff b 0 hxa
      · rw [Pstar_eq]; exact max_le le_rfl (L_le_bluff b s hxa)
    · -- value hands
      have htx : tt b r ≤ x := (tt_le_v b h1).trans hm.1.le
      have hP : Pstar b r x = L b r x := by
        rw [Pstar_eq]; refine max_eq_right ?_
        rw [← L_tt b r]; exact L_mono b r htx
      rw [hP]
      have hge : 1 - 2 * u b ≤ L b r x := by rw [← L_tt b r]; exact L_mono b r htx
      refine ⟨?_, fun s hs => ?_⟩
      · rw [← L_zero]; exact L_le_value b h1 (by simp) hm.1 hm.2
      · rw [Pstar_eq]; exact max_le hge (L_le_value b h1 hs.2 hm.1 hm.2)

lemma Pstar_le (b : ℕ∞) (s : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |Pstar b s x| ≤ 2 * s + 2 := by
  rw [Pstar_eq, abs_le]
  have hu := u_pos b; have hu1 := u_le b
  have ht0 := tt_nonneg b s; have ht1 := tt_le_one b s
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  constructor
  · exact le_trans (by linarith) (le_max_left _ _)
  · refine max_le (by linarith) ?_
    unfold L; nlinarith

lemma Mfun_bound (hb : 1 ≤ b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |Mfun b x| ≤ 3 := by
  unfold Mfun
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [Pstar_eq, abs_le]
    have := u_le b; have := u_pos b
    constructor
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact max_le (by linarith) (L_le_three b _ hx1)

lemma measurable_Mfun (hb : 1 ≤ b) : Measurable (Mfun b) := by
  let F : ℝ × ℕ → ℝ := fun q => if q.2 = 0 then 2 * q.1 - 1 else Pstar b q.2 q.1
  have hF : Measurable F := measurable_from_prod_countable_left fun n => by
    by_cases h : n = 0
    · simp only [F, h, if_true]; fun_prop
    · simp only [F, h, if_false]; unfold Pstar; fun_prop
  exact hF.comp (measurable_id.prodMk (measurable_act hb))

lemma ii_Mfun (hb : 1 ≤ b) : IntervalIntegrable (Mfun b) volume 0 1 := by
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 3) measure_Ioc_lt_top.ne
    (measurable_Mfun hb).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]; exact Mfun_bound hb hx.1.le hx.2

lemma W_bStar_gStar_eq (hb : 1 ≤ b) : W (bStar b) (gStar b) = ∫ x in (0 : ℝ)..1, Mfun b x := by
  unfold W
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact inner_bStar hb hx.1 hx.2

end KNGaps.NewmanContGame
