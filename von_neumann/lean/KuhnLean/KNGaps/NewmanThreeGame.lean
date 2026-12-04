import KuhnLean.KNGaps.NewmanThreeBase

/-!
# The continuous three-player model: the game and the players' gains

Section `sec:three` of *Newman's Poker with Finitely Many Cards, and a Three-Player Model*.
Three players ante one chip each and hold hands `x`, `y`, `z`, independent and uniform on
`[0, 1]`. The first player checks (the highest hand wins the pot of 3) or bets `b`; the second
and third players then each call (adding `b`) or fold, without seeing the other's decision. If
both fold, the first player wins the antes; otherwise the highest hand among the first player's
and the callers' wins the pot.

* `chk w a c`: the winnings of the holder of `w` after a check, against hands `a`, `c`.
* `one b w a`: the winnings of the holder of `w` in a showdown after a bet with one caller,
  against the hand `a`; `both b w a c`: the same with two callers.
* `pay1`, `pay2`, `pay3`: each player's winnings on a deal, when the first player bets with
  probability `β x` and the others call with probabilities `σ y` and `τ z`.
* `E1`, `E2`, `E3`: the expected winnings; `IsEquilibrium`: each strategy is a best reply to the
  others among all measurable `[0, 1]`-valued strategies.
* `betGain`, `callGain`: the first player's gain from betting rather than checking with the hand
  `x`, and the second player's gain from calling rather than folding with the hand `y`
  (conditional expectations given the own hand).
* `E1_dev`, `E2_dev`, `E3_eq`: the best-reply criteria through these pointwise gains.

Ties between hands have probability zero; the definitions break them against the holder of `w`.
-/

open MeasureTheory Set KNGaps.NewmanThreeBase

noncomputable section

namespace KNGaps.NewmanThreeGame

/-- After a check: the holder of `w` wins 2 if `w` is the highest hand, and loses the ante
otherwise. -/
def chk (w a c : ℝ) : ℝ := if a < w then (if c < w then 2 else -1) else -1

/-- After a bet `b` with one caller: the holder of `w` wins `b + 2` against the lower hand `a`, and
loses `b + 1` otherwise. -/
def one (b w a : ℝ) : ℝ := if a < w then b + 2 else -(b + 1)

/-- After a bet `b` with two callers: the holder of `w` wins `2b + 2` if `w` is the highest, and
loses `b + 1` otherwise. -/
def both (b w a c : ℝ) : ℝ := if a < w then (if c < w then 2 * b + 2 else -(b + 1)) else -(b + 1)

/-- The first player's winnings on the deal `x, y, z`: check with probability `1 - β x`; after a
bet, each of the others calls with probability `σ y`, resp. `τ z`; if both fold, the first player
wins the two antes. -/
def pay1 (b : ℝ) (β σ τ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (1 - β x) * chk x y z + β x * ((1 - σ y) * ((1 - τ z) * 2 + τ z * one b x z) +
    σ y * ((1 - τ z) * one b x y + τ z * both b x y z))

/-- The second player's winnings: after a bet, folding loses the ante. -/
def pay2 (b : ℝ) (β σ τ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (1 - β x) * chk y x z + β x * ((1 - σ y) * (-1) +
    σ y * ((1 - τ z) * one b y x + τ z * both b y x z))

/-- The third player's winnings. -/
def pay3 (b : ℝ) (β σ τ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (1 - β x) * chk z x y + β x * ((1 - τ z) * (-1) +
    τ z * ((1 - σ y) * one b z x + σ y * both b z x y))

/-- The expected winnings of the three players. -/
def E1 (b : ℝ) (β σ τ : ℝ → ℝ) : ℝ := E (pay1 b β σ τ)
def E2 (b : ℝ) (β σ τ : ℝ → ℝ) : ℝ := E (pay2 b β σ τ)
def E3 (b : ℝ) (β σ τ : ℝ → ℝ) : ℝ := E (pay3 b β σ τ)

/-- An equilibrium: each player's strategy is a best reply to the others' strategies, against
every measurable `[0, 1]`-valued strategy. -/
def IsEquilibrium (b : ℝ) (β σ τ : ℝ → ℝ) : Prop :=
  IsStrat β ∧ IsStrat σ ∧ IsStrat τ ∧
  (∀ β', IsStrat β' → E1 b β' σ τ ≤ E1 b β σ τ) ∧
  (∀ σ', IsStrat σ' → E2 b β σ' τ ≤ E2 b β σ τ) ∧
  (∀ τ', IsStrat τ' → E3 b β σ τ' ≤ E3 b β σ τ)

/-- The first player's expected gain from betting rather than checking with the hand `x`. -/
def betGain (b : ℝ) (σ τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, ∫ z, (pay1 b (fun _ => 1) σ τ x y z - pay1 b (fun _ => 0) σ τ x y z) ∂μ ∂μ

/-- The second player's expected gain from calling rather than folding with the hand `y`. -/
def callGain (b : ℝ) (β τ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, ∫ z, (pay2 b β (fun _ => 1) τ x y z - pay2 b β (fun _ => 0) τ x y z) ∂μ ∂μ

/-! ### Measurability and bounds -/

section meas

variable {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}

@[fun_prop]
lemma meas_chk (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun w => chk (f w) (g w) (h w) := by
  unfold chk
  exact Measurable.ite (measurableSet_lt hg hf)
    (Measurable.ite (measurableSet_lt hh hf) measurable_const measurable_const) measurable_const

@[fun_prop]
lemma meas_one (b : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => one b (f w) (g w) := by
  unfold one
  exact Measurable.ite (measurableSet_lt hg hf) measurable_const measurable_const

@[fun_prop]
lemma meas_both (b : ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun w => both b (f w) (g w) (h w) := by
  unfold both
  exact Measurable.ite (measurableSet_lt hg hf)
    (Measurable.ite (measurableSet_lt hh hf) measurable_const measurable_const) measurable_const

end meas

lemma conv {w a c M : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (ha : |a| ≤ M) (hc : |c| ≤ M) :
    |(1 - w) * a + w * c| ≤ M := by
  rw [abs_le] at *
  constructor <;> nlinarith [ha.1, ha.2, hc.1, hc.2, hw.1, hw.2]

section bounds

variable {b : ℝ} (hb : 0 < b)
include hb

lemma abs_chk (w a c : ℝ) : |chk w a c| ≤ 2 * b + 2 := by
  unfold chk; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_one (w a : ℝ) : |one b w a| ≤ 2 * b + 2 := by
  unfold one; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_both (w a c : ℝ) : |both b w a c| ≤ 2 * b + 2 := by
  unfold both; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_two : |(2 : ℝ)| ≤ 2 * b + 2 := by rw [abs_le]; constructor <;> linarith

lemma abs_m1 : |(-1 : ℝ)| ≤ 2 * b + 2 := by rw [abs_le]; constructor <;> linarith

variable {β σ τ : ℝ → ℝ} (hβ : IsStrat β) (hσ : IsStrat σ) (hτ : IsStrat τ)
include hβ hσ hτ

lemma abs_pay1 (x y z : ℝ) : |pay1 b β σ τ x y z| ≤ 2 * b + 2 :=
  conv (hβ.2 x) (abs_chk hb _ _ _) (conv (hσ.2 y) (conv (hτ.2 z) (abs_two hb) (abs_one hb _ _))
    (conv (hτ.2 z) (abs_one hb _ _) (abs_both hb _ _ _)))

lemma abs_pay2 (x y z : ℝ) : |pay2 b β σ τ x y z| ≤ 2 * b + 2 :=
  conv (hβ.2 x) (abs_chk hb _ _ _) (conv (hσ.2 y) (abs_m1 hb)
    (conv (hτ.2 z) (abs_one hb _ _) (abs_both hb _ _ _)))

lemma good_pay1 : Good3 (pay1 b β σ τ) := by
  refine ⟨?_, 2 * b + 2, abs_pay1 hb hβ hσ hτ⟩
  have := hβ.1; have := hσ.1; have := hτ.1
  unfold pay1; fun_prop

lemma good_pay2 : Good3 (pay2 b β σ τ) := by
  refine ⟨?_, 2 * b + 2, abs_pay2 hb hβ hσ hτ⟩
  have := hβ.1; have := hσ.1; have := hτ.1
  unfold pay2; fun_prop

end bounds

lemma isStrat_const {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsStrat (fun _ => c) :=
  ⟨measurable_const, fun _ => ⟨h0, h1⟩⟩

lemma good_sub {F G : ℝ → ℝ → ℝ → ℝ} (hF : Good3 F) (hG : Good3 G) :
    Good3 (fun x y z => F x y z - G x y z) := by
  obtain ⟨M, hM⟩ := hF.2
  obtain ⟨N, hN⟩ := hG.2
  refine ⟨hF.1.sub hG.1, M + N, fun x y z => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hM x y z) (hN x y z))

/-! ### Best replies through the pointwise gains -/

/-- The first player: a strategy `β` does at least as well as every `β'` if, with every hand,
`β` bets where betting gains and checks where it loses. -/
theorem E1_dev {b : ℝ} (hb : 0 < b) {β β' σ τ : ℝ → ℝ} (hβ : IsStrat β) (hβ' : IsStrat β')
    (hσ : IsStrat σ) (hτ : IsStrat τ)
    (hD : ∀ x ∈ Icc (0 : ℝ) 1, (β' x - β x) * betGain b σ τ x ≤ 0) :
    E1 b β' σ τ ≤ E1 b β σ τ := by
  have h0 := good_pay1 hb (isStrat_const le_rfl zero_le_one) hσ hτ
  have h1 := good_sub (good_pay1 hb (isStrat_const zero_le_one le_rfl) hσ hτ) h0
  have e : ∀ u : ℝ → ℝ, pay1 b u σ τ = fun x y z => pay1 b (fun _ => 0) σ τ x y z +
      u x * (pay1 b (fun _ => 1) σ τ x y z - pay1 b (fun _ => 0) σ τ x y z) := by
    intro u; funext x y z; simp only [pay1]; ring
  unfold E1; rw [e β, e β']
  exact E_dev h0 h1 hβ hβ' hD

/-- The second player: the same with `callGain`. -/
theorem E2_dev {b : ℝ} (hb : 0 < b) {β σ σ' τ : ℝ → ℝ} (hβ : IsStrat β) (hσ : IsStrat σ)
    (hσ' : IsStrat σ') (hτ : IsStrat τ)
    (hD : ∀ y ∈ Icc (0 : ℝ) 1, (σ' y - σ y) * callGain b β τ y ≤ 0) :
    E2 b β σ' τ ≤ E2 b β σ τ := by
  have h0 := good_pay2 hb hβ (isStrat_const le_rfl zero_le_one) hτ
  have h1 := good_sub (good_pay2 hb hβ (isStrat_const zero_le_one le_rfl) hτ) h0
  have g0 : Good3 (fun y x z => pay2 b β (fun _ => 0) τ x y z) := by
    refine ⟨?_, h0.2.imp fun M hM x y z => hM y x z⟩
    exact h0.1.comp (f := fun w : ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2)) (by fun_prop)
  have g1 : Good3 (fun y x z => pay2 b β (fun _ => 1) τ x y z - pay2 b β (fun _ => 0) τ x y z) := by
    refine ⟨?_, h1.2.imp fun M hM x y z => hM y x z⟩
    exact h1.1.comp (f := fun w : ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2)) (by fun_prop)
  have e : ∀ u : ℝ → ℝ, IsStrat u → E2 b β u τ = E (fun y x z =>
      pay2 b β (fun _ => 0) τ x y z +
        u y * (pay2 b β (fun _ => 1) τ x y z - pay2 b β (fun _ => 0) τ x y z)) := by
    intro u hu
    unfold E2; rw [E_swap12 (good_pay2 hb hβ hu hτ)]
    congr 1; funext y x z; simp only [pay2]; ring
  rw [e σ hσ, e σ' hσ']
  exact E_dev g0 g1 hσ hσ' hD

/-- The third player's position is the second's with the roles of `y` and `z` exchanged. -/
theorem E3_eq {b : ℝ} (hb : 0 < b) {β σ τ : ℝ → ℝ} (hβ : IsStrat β) (hσ : IsStrat σ)
    (hτ : IsStrat τ) : E3 b β σ τ = E2 b β τ σ := by
  unfold E3 E2
  rw [E_swap23 (good_pay2 hb hβ hτ hσ)]
  rfl

end KNGaps.NewmanThreeGame
