import KuhnLean.VNOpen.RaiseDefs

/-!
# Discrete hands, several bets and raises: a game with all three features

This file proves Proposition `oq:prop:bc` and Corollary `oq:cor:abc` of the paper *Solutions to
twenty-eight problems on von Neumann poker*.

The first player checks or bets `1` or `2`; after a bet the second player folds, calls, or raises by
the amount of the bet, after which the first player folds or calls. So the stakes are `1, 2, 3`
after the bet `1` and `1, 3, 5` after the bet `2`.

* `game s₁ r₁ s₂ r₂` is the game with the stakes `1, s₁, r₁` after the smaller and `1, s₂, r₂` after
  the larger bet, `sizeGame b₁ b₂` the game with the bets `b₁` and `b₂` and raises by the amount of
  the bet, so that the game of the paper is `sizeGame 1 2`; `foldN_eq` and `stakeN_eq` compare the
  payments with those of the chapter on alternating bids with any number of raises.
* `Cuts` are the cut points of a pair of strategies of the form of the proposition, `first` and
  `second` the strategies, `Cuts.Solves` the order of the cut points and the twelve equations that
  make each player indifferent at each of their cut points, `bluffs` the first player's bluffs.
* `isEqC`, `payC_eq_B`, `volume_bluffs`: for all stakes with `1 < s₁ < r₁ ≤ s₂ < r₂` and all cut
  points that solve the equations, the strategies form an equilibrium whose value is the first
  player's frequency of bluffs.
* `prop_bc` is the proposition; its cut points are `cuts12`, its strategies `strat1` and `strat2`.
* `cor_abc` is the corollary, from the transfer theorem for this game (the hypothesis `hTr`);
  `total_10988` is the first player's total for `10988` hands.

**Proof.** The gains of the plans are piecewise linear in the hand (`gain1_eqs`, `gain2_first`); with
the equations, the comparison of the plans on each interval reduces to products of two nonnegative
numbers (`first_best`, `second_best`). The value is the integral of the first player's payoff, which
the identity `value_identity` turns into the cut point `B`.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.BC

/-! ## The game -/

/-- The first player's plans: check; bet the smaller amount and fold to a raise, or call it; bet the
larger amount and fold to a raise, or call it. -/
inductive Plan1
  | check | bet1fold | bet1call | bet2fold | bet2call
  deriving DecidableEq, Fintype

/-- The second player's reactions to a bet. -/
inductive React
  | fold | call | raise
  deriving DecidableEq, Fintype

/-- The second player's plans: a reaction to the smaller and a reaction to the larger bet. -/
abbrev Plan2 := React × React

/-- The payment to the first player when a play with a bet ends with a fold, and `0` when it ends in
a showdown: the second player folds and loses `1`, or raises and the first player, whose stake is
then `s`, folds. The first player calls a raise if `c = true`. -/
def betFold (s : ℝ) (c : Bool) : React → ℝ
  | .fold => 1
  | .call => 0
  | .raise => if c then 0 else -s

/-- The stake of the showdown in which a play with a bet ends, or `0`: the second player calls, and
the stake is `s`, or raises and the first player calls, and the stake is `r`. -/
def betStake (s r : ℝ) (c : Bool) : React → ℝ
  | .fold => 0
  | .call => s
  | .raise => if c then r else 0

/-- The game in which the first player checks, or makes one of two bets, which raise their stake
from `1` to `s₁` or `s₂`; after a bet the second player folds, calls, or raises the stake to `r₁`
(`r₂`), after which the first player folds or calls. -/
def game (s₁ r₁ s₂ r₂ : ℝ) : HandGame Plan1 Plan2 where
  fold p q := match p with
    | .check => 0
    | .bet1fold => betFold s₁ false q.1
    | .bet1call => betFold s₁ true q.1
    | .bet2fold => betFold s₂ false q.2
    | .bet2call => betFold s₂ true q.2
  stake p q := match p with
    | .check => 1
    | .bet1fold => betStake s₁ r₁ false q.1
    | .bet1call => betStake s₁ r₁ true q.1
    | .bet2fold => betStake s₂ r₂ false q.2
    | .bet2call => betStake s₂ r₂ true q.2

/-- The game with the bets `b₁` and `b₂` and raises by the amount of the bet. The game of the
proposition is `sizeGame 1 2`. -/
def sizeGame (b₁ b₂ : ℝ) : HandGame Plan1 Plan2 :=
  game (1 + b₁) (1 + 2 * b₁) (1 + b₂) (1 + 2 * b₂)

/-- The game of the proposition: the stakes are `1, 2, 3` after the bet `1` and `1, 3, 5` after the
bet `2`. -/
lemma sizeGame_one_two : sizeGame 1 2 = game 2 3 3 5 := by
  unfold sizeGame; norm_num

/-! The game after a bet is the game of the chapter on alternating bids with the stakes
`s₀ = 1`, `s₁ = s`, `s₂ = r`: a reaction of the second player is a decision to stop at the first bet
with a fold or a call, or to make the second bet, which the first player answers. -/

/-- A reaction as a plan of the game with at most two bets: the bet at which the player stops, and
whether by a call. -/
def React.plan : React → ℕ × Bool
  | .fold => (1, false)
  | .call => (1, true)
  | .raise => (3, false)

/-- The stakes `1, s, r`. -/
def stakes (s r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => s
  | _ => r

lemma foldN_eq (s r : ℝ) (c : Bool) (q : React) :
    betFold s c q = Raise.foldN (stakes s r) 2 c q.plan.1 q.plan.2 := by
  cases q <;> cases c <;> simp [betFold, Raise.foldN, React.plan, stakes]

lemma stakeN_eq (s r : ℝ) (c : Bool) (q : React) :
    betStake s r c q = Raise.stakeN (stakes s r) 2 c q.plan.1 q.plan.2 := by
  cases q <;> cases c <;> simp [betStake, Raise.stakeN, React.plan, stakes]

/-! ## The strategies -/

/-- Cut points: `A`, …, `F` of the first player, `D₁`, `E₁`, `F₁` of the second player facing the
smaller bet and `D₂`, `E₂`, `F₂` facing the larger bet. -/
structure Cuts where
  (A B C D E F : ℝ)
  (D₁ E₁ F₁ : ℝ)
  (D₂ E₂ F₂ : ℝ)

/-- The first player's plan with the hand `x`: bets the smaller amount below `A` and the larger
amount from `A` to `B`, folding if raised; checks from `B` to `C`; bets the smaller amount from `C`
to `E`, folding to a raise below `D` and calling from `D` on; bets the larger amount from `E` on,
folding to a raise below `F` and calling from `F` on. -/
def first (c : Cuts) (x : ℝ) : Plan1 :=
  if x < c.A then .bet1fold
  else if x < c.B then .bet2fold
  else if x < c.C then .check
  else if x < c.D then .bet1fold
  else if x < c.E then .bet1call
  else if x < c.F then .bet2fold
  else .bet2call

/-- The second player's reaction with the hand `y`: folds below `D`, raises from `D` to `E`, calls
from `E` to `F` and raises from `F` on. -/
def react (D E F y : ℝ) : React :=
  if y < D then .fold else if y < E then .raise else if y < F then .call else .raise

/-- The second player's plan with the hand `y`. -/
def second (c : Cuts) (y : ℝ) : Plan2 := (react c.D₁ c.E₁ c.F₁ y, react c.D₂ c.E₂ c.F₂ y)

/-- The hands with which a pure strategy of the first player bluffs: it bets with them, although it
checks with some higher hand. -/
def bluffs (f : ℝ → Plan1) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ f x ≠ .check ∧ ∃ z ∈ Set.Icc (0 : ℝ) 1, x < z ∧ f z = .check}

/-- The stakes, the order of the cut points and the equations that make each player indifferent at
each of their cut points, in simplified form. -/
structure Cuts.Solves (c : Cuts) (s₁ r₁ s₂ r₂ : ℝ) : Prop where
  one_lt : 1 < s₁
  lt₁ : s₁ < r₁
  le : r₁ ≤ s₂
  lt₂ : s₂ < r₂
  A_pos : 0 < c.A
  A_lt : c.A < c.B
  B_lt₁ : c.B < c.D₁
  D_lt₁ : c.D₁ < c.E₁
  E_lt₁ : c.E₁ < c.C
  B_lt₂ : c.B < c.D₂
  D_lt₂ : c.D₂ < c.E₂
  E_lt₂ : c.E₂ < c.C
  C_lt : c.C < c.D
  D_lt : c.D < c.F₁
  F_lt₁ : c.F₁ < c.E
  E_lt : c.E < c.F
  F_lt : c.F < c.F₂
  F_lt₂ : c.F₂ < 1
  /-- at `A` the first player is indifferent between the two bets -/
  eqA : (1 + s₁) * (1 - c.D₁) = (1 + s₂) * (1 - c.D₂)
  /-- at `B`, between the larger bet and the check -/
  eqB : (1 + s₂) * (1 - c.D₂) = 2 * (1 - c.B)
  /-- at `C`, between the check and the smaller bet -/
  eqC : c.C - c.B = s₁ * (c.C - c.E₁)
  /-- at `D`, between folding to a raise of the smaller bet and calling it -/
  eqD : (s₁ + r₁) * (c.E₁ - c.D₁) = (r₁ - s₁) * (1 - c.F₁)
  /-- at `E`, between the two bets -/
  eqE : s₁ * (c.F₁ - c.E₁) + r₁ * (c.E - c.F₁) = s₂ * (c.E - c.E₂)
  /-- at `F`, between folding to a raise of the larger bet and calling it -/
  eqF : (s₂ + r₂) * (c.E₂ - c.D₂) = (r₂ - s₂) * (1 - c.F₂)
  /-- at `D₁` the second player, facing the smaller bet, is indifferent between folding and
  raising -/
  eqD₁ : (1 + s₁) * (c.A + c.E - c.C) = (s₁ + r₁) * (c.E - c.D)
  /-- at `E₁`, between raising and calling -/
  eqE₁ : (s₁ - 1) * (c.E - c.C) = (s₁ + 1) * c.A
  /-- at `F₁`, between calling and raising -/
  eqF₁ : s₁ * (c.F₁ - c.C) = r₁ * (c.F₁ - c.D)
  /-- at `D₂`, facing the larger bet, between folding and raising -/
  eqD₂ : (1 + s₂) * (c.B - c.A + 1 - c.E) = (s₂ + r₂) * (1 - c.F)
  /-- at `E₂`, between raising and calling -/
  eqE₂ : (s₂ - 1) * (1 - c.E) = (s₂ + 1) * (c.B - c.A)
  /-- at `F₂`, between calling and raising -/
  eqF₂ : s₂ * (c.F₂ - c.E) = r₂ * (c.F₂ - c.F)

/-! ## Step functions -/

section strategies

local instance : MeasurableSpace Plan1 := ⊤
local instance : MeasurableSpace React := ⊤
local instance : MeasurableSingletonClass Plan1 := ⟨fun _ => trivial⟩
local instance : MeasurableSingletonClass React := ⟨fun _ => trivial⟩

lemma isStrat_first (c : Cuts) : IsStrat (pureS (first c)) := by
  refine isStrat_pureS ?_
  unfold first
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma measurable_react (D E F : ℝ) : Measurable (react D E F) := by
  unfold react
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma isStrat_react (D E F : ℝ) : IsStrat (pureS (react D E F)) :=
  isStrat_pureS (measurable_react D E F)

lemma isStrat_second (c : Cuts) : IsStrat (pureS (second c)) :=
  isStrat_pureS ((measurable_react _ _ _).prodMk (measurable_react _ _ _))

end strategies

lemma sum_plan1 (f : Plan1 → ℝ) :
    ∑ p, f p = f .check + f .bet1fold + f .bet1call + f .bet2fold + f .bet2call := by
  have : (univ : Finset Plan1) = {.check, .bet1fold, .bet1call, .bet2fold, .bet2call} := by
    decide
  rw [this]
  simp
  ring

lemma sum_react (f : React → ℝ) : ∑ r, f r = f .fold + f .call + f .raise := by
  have : (univ : Finset React) = {.fold, .call, .raise} := by decide
  rw [this]
  simp
  ring

/-- The indicator function of the hands below `a`. -/
def ind (a t : ℝ) : ℝ := if t < a then 1 else 0

lemma measurable_ind (a : ℝ) : Measurable (ind a) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma abs_ind_le (a t : ℝ) : |ind a t| ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma intervalIntegrable_ind (a x y : ℝ) : IntervalIntegrable (ind a) volume x y := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (1 : ℝ)) (measurable_ind a).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using abs_ind_le a t)

lemma integral_ind {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, ind a t = min x a := by
  have h1 : ∀ {u : ℝ}, 0 ≤ u → u ≤ a → ∫ t in (0 : ℝ)..u, ind a t = u := by
    intro u h0 hu
    have : ∫ t in (0 : ℝ)..u, ind a t = ∫ t in (0 : ℝ)..u, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ, t ≠ u := by simp [ae_iff]
      filter_upwards [hne] with t ht hI
      rw [Set.uIoc_of_le h0] at hI
      unfold ind
      rw [ite_eq_left (lt_of_lt_of_le (lt_of_le_of_ne hI.2 ht) hu)]
    rw [this]; simp
  rcases le_total x a with h | h
  · rw [min_eq_left h, h1 hx h]
  · rw [min_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (intervalIntegrable_ind a 0 a) (intervalIntegrable_ind a a x), h1 ha le_rfl]
    have : ∫ t in a..x, ind a t = ∫ t in a..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h] at ht
      unfold ind
      exact ite_eq_right (not_lt.2 ht.1)
    rw [this]; simp

section integrals

variable {c : Cuts} {D E F x : ℝ}

lemma pure_react (hDE : D ≤ E) (hEF : E ≤ F) (t : ℝ) :
    pureS (react D E F) t .fold = ind D t ∧
    pureS (react D E F) t .call = ind F t - ind E t ∧
    pureS (react D E F) t .raise = ind E t - ind D t + (1 - ind F t) := by
  unfold pureS react ind
  rcases lt_or_ge t D with h1 | h1
  · simp [h1, h1.trans_le hDE, h1.trans_le (hDE.trans hEF)]
  rcases lt_or_ge t E with h2 | h2
  · simp [not_lt.2 h1, h2, h2.trans_le hEF]
  rcases lt_or_ge t F with h3 | h3
  · simp [not_lt.2 h1, not_lt.2 h2, h3]
  · simp [not_lt.2 h1, not_lt.2 h2, not_lt.2 h3]

/-- The measures of the hands below `x` with each reaction. -/
lemma integral_react (hD : 0 ≤ D) (hDE : D ≤ E) (hEF : E ≤ F) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, pureS (react D E F) t .fold = min x D ∧
    ∫ t in (0 : ℝ)..x, pureS (react D E F) t .call = min x F - min x E ∧
    ∫ t in (0 : ℝ)..x, pureS (react D E F) t .raise = min x E - min x D + (x - min x F) := by
  have hE := hD.trans hDE
  have hF := hE.trans hEF
  have iD := intervalIntegrable_ind D 0 x
  have iE := intervalIntegrable_ind E 0 x
  have iF := intervalIntegrable_ind F 0 x
  have i1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := intervalIntegrable_const
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [(pure_react hDE hEF _).1]
    exact integral_ind hD hx
  · simp_rw [(pure_react hDE hEF _).2.1]
    rw [intervalIntegral.integral_sub iF iE, integral_ind hF hx, integral_ind hE hx]
  · simp_rw [(pure_react hDE hEF _).2.2]
    rw [intervalIntegral.integral_add (iE.sub iD) (i1.sub iF), intervalIntegral.integral_sub iE iD,
      intervalIntegral.integral_sub i1 iF, integral_ind hD hx, integral_ind hE hx,
      integral_ind hF hx]
    simp

lemma pure_first (h0 : c.A ≤ c.B) (h1 : c.B ≤ c.C) (h2 : c.C ≤ c.D) (h3 : c.D ≤ c.E)
    (h4 : c.E ≤ c.F) (t : ℝ) :
    pureS (first c) t .check = ind c.C t - ind c.B t ∧
    pureS (first c) t .bet1fold = ind c.A t + (ind c.D t - ind c.C t) ∧
    pureS (first c) t .bet1call = ind c.E t - ind c.D t ∧
    pureS (first c) t .bet2fold = ind c.B t - ind c.A t + (ind c.F t - ind c.E t) ∧
    pureS (first c) t .bet2call = 1 - ind c.F t := by
  unfold pureS first ind
  rcases lt_or_ge t c.A with k1 | k1
  · have e1 := k1.trans_le h0
    have e2 := e1.trans_le h1
    have e3 := e2.trans_le h2
    have e4 := e3.trans_le h3
    simp [k1, e1, e2, e3, e4, e4.trans_le h4]
  rcases lt_or_ge t c.B with k2 | k2
  · have e2 := k2.trans_le h1
    have e3 := e2.trans_le h2
    have e4 := e3.trans_le h3
    simp [not_lt.2 k1, k2, e2, e3, e4, e4.trans_le h4]
  rcases lt_or_ge t c.C with k3 | k3
  · have e3 := k3.trans_le h2
    have e4 := e3.trans_le h3
    simp [not_lt.2 k1, not_lt.2 k2, k3, e3, e4, e4.trans_le h4]
  rcases lt_or_ge t c.D with k4 | k4
  · have e4 := k4.trans_le h3
    simp [not_lt.2 k1, not_lt.2 k2, not_lt.2 k3, k4, e4, e4.trans_le h4]
  rcases lt_or_ge t c.E with k5 | k5
  · simp [not_lt.2 k1, not_lt.2 k2, not_lt.2 k3, not_lt.2 k4, k5, k5.trans_le h4]
  rcases lt_or_ge t c.F with k6 | k6
  · simp [not_lt.2 k1, not_lt.2 k2, not_lt.2 k3, not_lt.2 k4, not_lt.2 k5, k6]
  · simp [not_lt.2 k1, not_lt.2 k2, not_lt.2 k3, not_lt.2 k4, not_lt.2 k5, not_lt.2 k6]

/-- The measures of the hands below `x` with each plan of the first player. -/
lemma integral_first (hA : 0 ≤ c.A) (h0 : c.A ≤ c.B) (h1 : c.B ≤ c.C) (h2 : c.C ≤ c.D)
    (h3 : c.D ≤ c.E) (h4 : c.E ≤ c.F) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, pureS (first c) t .check = min x c.C - min x c.B ∧
    ∫ t in (0 : ℝ)..x, pureS (first c) t .bet1fold = min x c.A + (min x c.D - min x c.C) ∧
    ∫ t in (0 : ℝ)..x, pureS (first c) t .bet1call = min x c.E - min x c.D ∧
    ∫ t in (0 : ℝ)..x, pureS (first c) t .bet2fold =
      min x c.B - min x c.A + (min x c.F - min x c.E) ∧
    ∫ t in (0 : ℝ)..x, pureS (first c) t .bet2call = x - min x c.F := by
  have hB := hA.trans h0
  have hC := hB.trans h1
  have hD := hC.trans h2
  have hE := hD.trans h3
  have hF := hE.trans h4
  have i := fun a => intervalIntegrable_ind a 0 x
  have i1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := intervalIntegrable_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [(pure_first h0 h1 h2 h3 h4 _).1]
    rw [intervalIntegral.integral_sub (i _) (i _), integral_ind hC hx, integral_ind hB hx]
  · simp_rw [(pure_first h0 h1 h2 h3 h4 _).2.1]
    rw [intervalIntegral.integral_add (i _) ((i _).sub (i _)),
      intervalIntegral.integral_sub (i _) (i _), integral_ind hA hx, integral_ind hD hx,
      integral_ind hC hx]
  · simp_rw [(pure_first h0 h1 h2 h3 h4 _).2.2.1]
    rw [intervalIntegral.integral_sub (i _) (i _), integral_ind hE hx, integral_ind hD hx]
  · simp_rw [(pure_first h0 h1 h2 h3 h4 _).2.2.2.1]
    rw [intervalIntegral.integral_add ((i _).sub (i _)) ((i _).sub (i _)),
      intervalIntegral.integral_sub (i _) (i _), intervalIntegral.integral_sub (i _) (i _),
      integral_ind hB hx, integral_ind hA hx, integral_ind hF hx, integral_ind hE hx]
  · simp_rw [(pure_first h0 h1 h2 h3 h4 _).2.2.2.2]
    rw [intervalIntegral.integral_sub i1 (i _), integral_ind hF hx]
    simp

end integrals

/-! ## The gains -/

section gains

variable {s₁ r₁ s₂ r₂ : ℝ} {c : Cuts}

/-- The part of the game after a bet: the first player's plans are to fold to a raise (`false`) or
to call it (`true`). -/
def betGame (s r : ℝ) : HandGame Bool React where
  fold := betFold s
  stake := betStake s r

private lemma integral_compl {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) (x : ℝ) :
    ∫ t in x..(1 : ℝ), f t = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..x, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 x) (hf x 1)]; ring

lemma gain1_check {η : ℝ → Plan2 → ℝ} (hη : IsStrat η) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game s₁ r₁ s₂ r₂).gain1 η .check x = 2 * x - 1 := by
  unfold HandGame.gain1
  have e : ∀ y, ∑ q, η y q * (game s₁ r₁ s₂ r₂).pay .check q x y = 1 * sg x y := by
    intro y
    have : ∀ q, η y q * (game s₁ r₁ s₂ r₂).pay .check q x y = η y q * sg x y := by
      intro q; simp [HandGame.pay, game]
    simp_rw [this]
    rw [← sum_mul, (hη.2 y).2]
  simp_rw [e]
  rw [HandGame.integral_mul_sg' measurable_const (by simp) hx]
  simp
  ring

/-! Against a pure strategy the plans with a bet gain what they gain in the part of the game after
the bet. -/

lemma gain1_bet1fold (c : Cuts) (x : ℝ) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1fold x =
      (betGame s₁ r₁).gain1 (pureS (react c.D₁ c.E₁ c.F₁)) false x := by
  unfold HandGame.gain1
  simp_rw [sum_pureS]
  rfl

lemma gain1_bet1call (c : Cuts) (x : ℝ) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1call x =
      (betGame s₁ r₁).gain1 (pureS (react c.D₁ c.E₁ c.F₁)) true x := by
  unfold HandGame.gain1
  simp_rw [sum_pureS]
  rfl

lemma gain1_bet2fold (c : Cuts) (x : ℝ) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2fold x =
      (betGame s₂ r₂).gain1 (pureS (react c.D₂ c.E₂ c.F₂)) false x := by
  unfold HandGame.gain1
  simp_rw [sum_pureS]
  rfl

lemma gain1_bet2call (c : Cuts) (x : ℝ) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2call x =
      (betGame s₂ r₂).gain1 (pureS (react c.D₂ c.E₂ c.F₂)) true x := by
  unfold HandGame.gain1
  simp_rw [sum_pureS]
  rfl

/-- The first player's gain from a bet with the hand `x`, if a raise is answered by a fold and if it
is answered by a call. -/
lemma gain1_react {s r D E F x : ℝ} (hD : 0 ≤ D) (hDE : D ≤ E) (hEF : E ≤ F) (hF : F ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (betGame s r).gain1 (pureS (react D E F)) false x =
      D + s * (2 * (min x F - min x E) - (F - E)) - s * (E - D + (1 - F)) ∧
    (betGame s r).gain1 (pureS (react D E F)) true x =
      D + s * (2 * (min x F - min x E) - (F - E)) +
        r * (2 * (min x E - min x D + (x - min x F)) - (E - D + (1 - F))) := by
  have hs := isStrat_react D E F
  have hI := fun r => integral_compl (f := fun t => pureS (react D E F) t r)
    (fun u v => HandGame.intervalIntegrable_strat hs r u v) x
  obtain ⟨j1, j2, j3⟩ := integral_react hD hDE hEF hx.1
  obtain ⟨l1, l2, l3⟩ := integral_react hD hDE hEF zero_le_one
  have m1 : min 1 D = D := min_eq_right (hDE.trans (hEF.trans hF))
  have m2 : min 1 E = E := min_eq_right (hEF.trans hF)
  have m3 : min 1 F = F := min_eq_right hF
  rw [m1] at l1
  rw [m2, m3] at l2
  rw [m1, m2, m3] at l3
  refine ⟨?_, ?_⟩
  · rw [HandGame.gain1_eq _ hs _ hx, sum_react, hI, hI, hI, j1, j2, j3, l1, l2, l3]
    simp only [betGame, betFold, betStake]
    simp
    ring
  · rw [HandGame.gain1_eq _ hs _ hx, sum_react, hI, hI, hI, j1, j2, j3, l1, l2, l3]
    simp only [betGame, betFold, betStake]
    simp
    ring

/-- The first player's expected payment after a bet, as a function of the second player's reaction.
The first player bets with bluffs of measure `β`, with hands of measure `φ` with which a raise is
not called and with hands of measure `κ` with which it is; `u`, `v` and `w` are the measures of
those of them that are below the second player's hand. -/
def betPart (s r β φ κ u v w : ℝ) (q : React) : ℝ :=
  betFold s false q * (β + φ) + betStake s r false q * (β + φ - 2 * (u + v)) +
    (betFold s true q * κ + betStake s r true q * (κ - 2 * w))

/-- The first player's expected payment against the hand `y` and the plan `q`: from the checks, and
from each of the bets. -/
lemma gain2_first (hA : 0 ≤ c.A) (h0 : c.A ≤ c.B) (h1 : c.B ≤ c.C) (h2 : c.C ≤ c.D)
    (h3 : c.D ≤ c.E) (h4 : c.E ≤ c.F) (h5 : c.F ≤ 1) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (q : Plan2) :
    (game s₁ r₁ s₂ r₂).gain2 (pureS (first c)) q y =
      (c.C - c.B - 2 * (min y c.C - min y c.B)) +
      betPart s₁ r₁ c.A (c.D - c.C) (c.E - c.D) (min y c.A) (min y c.D - min y c.C)
        (min y c.E - min y c.D) q.1 +
      betPart s₂ r₂ (c.B - c.A) (c.F - c.E) (1 - c.F) (min y c.B - min y c.A)
        (min y c.F - min y c.E) (y - min y c.F) q.2 := by
  have hs := isStrat_first c
  have hI := fun p => integral_compl (f := fun t => pureS (first c) t p)
    (fun u v => HandGame.intervalIntegrable_strat hs p u v) y
  obtain ⟨j1, j2, j3, j4, j5⟩ := integral_first hA h0 h1 h2 h3 h4 hy.1
  obtain ⟨l1, l2, l3, l4, l5⟩ := integral_first hA h0 h1 h2 h3 h4 zero_le_one
  have m6 : min 1 c.F = c.F := min_eq_right h5
  have m5 : min 1 c.E = c.E := min_eq_right (h4.trans h5)
  have m4 : min 1 c.D = c.D := min_eq_right (h3.trans (h4.trans h5))
  have m3 : min 1 c.C = c.C := min_eq_right (h2.trans (h3.trans (h4.trans h5)))
  have m2 : min 1 c.B = c.B := min_eq_right (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  have m1 : min 1 c.A = c.A :=
    min_eq_right (h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5)))))
  rw [m3, m2] at l1
  rw [m1, m4, m3] at l2
  rw [m5, m4] at l3
  rw [m2, m1, m6, m5] at l4
  rw [m6] at l5
  rw [HandGame.gain2_eq _ hs _ hy, sum_plan1, hI, hI, hI, hI, hI, j1, j2, j3, j4, j5, l1, l2, l3,
    l4, l5]
  simp only [game, betPart]
  ring

end gains

/-! ## Best replies -/

section best

variable {s₁ r₁ s₂ r₂ : ℝ} {c : Cuts}

/-- The first player's gains, simplified by the equations. -/
lemma gain1_eqs (h : c.Solves s₁ r₁ s₂ r₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .check x = 2 * x - 1 ∧
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1fold x =
      2 * c.B - 1 + 2 * s₁ * (min x c.F₁ - min x c.E₁) ∧
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1call x =
      2 * c.B - 1 + 2 * s₁ * (min x c.F₁ - min x c.E₁) +
        2 * r₁ * (x - min x c.F₁ - (c.E₁ - c.D₁ - (min x c.E₁ - min x c.D₁))) ∧
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2fold x =
      2 * c.B - 1 + 2 * s₂ * (min x c.F₂ - min x c.E₂) ∧
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2call x =
      2 * c.B - 1 + 2 * s₂ * (min x c.F₂ - min x c.E₂) +
        2 * r₂ * (x - min x c.F₂ - (c.E₂ - c.D₂ - (min x c.E₂ - min x c.D₂))) := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  obtain ⟨u1, u2⟩ := gain1_react (s := s₁) (r := r₁) (D := c.D₁) (E := c.E₁) (F := c.F₁)
    (by linarith) (by linarith) (by linarith) (by linarith) hx
  obtain ⟨v1, v2⟩ := gain1_react (s := s₂) (r := r₂) (D := c.D₂) (E := c.E₂) (F := c.F₂)
    (by linarith) (by linarith) (by linarith) (by linarith) hx
  refine ⟨gain1_check (isStrat_second c) hx, ?_, ?_, ?_, ?_⟩
  · rw [gain1_bet1fold, u1]; linear_combination -qA - qB
  · rw [gain1_bet1call, u2]; linear_combination -qA - qB + qD
  · rw [gain1_bet2fold, v1]; linear_combination -qB
  · rw [gain1_bet2call, v2]; linear_combination -qB + qF

/-- The first player's plan is best with every hand. -/
lemma first_best (h : c.Solves s₁ r₁ s₂ r₂) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (p : Plan1) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) p x ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) (first c x) x := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := gain1_eqs h hx
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  obtain ⟨hx0, hx1⟩ := hx
  have hb : 0 ≤ s₁ - 1 := by linarith
  have n1 : 0 ≤ r₁ := by linarith
  have n2 : 0 ≤ r₂ := by linarith
  have n3 : 0 ≤ s₂ - s₁ := by linarith
  have n4 : 0 ≤ s₂ - r₁ := by linarith
  -- the hands between `D₁` and `E₁` (`D₂` and `E₂`) that are above `x`
  have r1 : 0 ≤ c.E₁ - c.D₁ - (min x c.E₁ - min x c.D₁) := by
    rcases le_total x c.D₁ with k | k
    · rw [min_eq_left k, min_eq_left (k.trans hD1.le)]; linarith
    · rw [min_eq_right k]; linarith [min_le_right x c.E₁]
  have r2 : 0 ≤ c.E₂ - c.D₂ - (min x c.E₂ - min x c.D₂) := by
    rcases le_total x c.D₂ with k | k
    · rw [min_eq_left k, min_eq_left (k.trans hD2.le)]; linarith
    · rw [min_eq_right k]; linarith [min_le_right x c.E₂]
  have p1 := mul_nonneg n1 r1
  have p2 := mul_nonneg n2 r2
  -- with a hand below `F₁` (`F₂`), calling a raise is at most as good as folding
  have t1 : x ≤ c.F₁ → (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1call x ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1fold x := fun k => by
    rw [g1, g2, min_eq_left k]; linarith
  have t2 : x ≤ c.F₂ → (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2call x ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2fold x := fun k => by
    rw [g3, g4, min_eq_left k]; linarith
  -- with a hand above `E₁` (`E₂`), calling a raise is at least as good as folding
  have s1 : c.E₁ ≤ x → (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1fold x ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet1call x := fun k => by
    rw [g1, g2, min_eq_right k, min_eq_right (hD1.le.trans k)]
    have := mul_nonneg n1 (sub_nonneg.2 (min_le_left x c.F₁))
    linarith
  have s2 : c.E₂ ≤ x → (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2fold x ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) .bet2call x := fun k => by
    rw [g3, g4, min_eq_right k, min_eq_right (hD2.le.trans k)]
    have := mul_nonneg n2 (sub_nonneg.2 (min_le_left x c.F₂))
    linarith
  unfold first
  split_ifs with k1 k2 k3 k4 k5 k6
  · -- the hands below `A`
    have t1 := t1 (by linarith)
    have t2 := t2 (by linarith)
    rw [min_eq_left (by linarith : x ≤ c.F₁), min_eq_left (by linarith : x ≤ c.E₁)] at g1
    rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_left (by linarith : x ≤ c.E₂)] at g3
    cases p <;> linarith
  · -- the hands between `A` and `B`
    have t1 := t1 (by linarith)
    have t2 := t2 (by linarith)
    rw [min_eq_left (by linarith : x ≤ c.F₁), min_eq_left (by linarith : x ≤ c.E₁)] at g1
    rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_left (by linarith : x ≤ c.E₂)] at g3
    cases p <;> linarith
  · -- the hands between `B` and `C`
    push Not at k1 k2
    have t1 := t1 (by linarith)
    have t2 := t2 (by linarith)
    have f1 : s₁ * (min x c.F₁ - min x c.E₁) ≤ x - c.B := by
      rw [min_eq_left (by linarith : x ≤ c.F₁)]
      rcases le_total x c.E₁ with k | k
      · rw [min_eq_left k]; linarith
      · rw [min_eq_right k]
        have := mul_nonneg hb (sub_nonneg.2 k3.le)
        linarith
    have f2 : s₂ * (min x c.F₂ - min x c.E₂) ≤ x - c.B := by
      rw [min_eq_left (by linarith : x ≤ c.F₂)]
      rcases le_total x c.E₂ with k | k
      · rw [min_eq_left k]; linarith
      · rw [min_eq_right k]
        have e1 := mul_nonneg hb (sub_nonneg.2 k3.le)
        have e2 := mul_nonneg n3 (sub_nonneg.2 k3.le)
        have e3 := mul_nonneg n3 (sub_nonneg.2 (hCD.trans hDF).le)
        have e4 := mul_nonneg n4 (sub_nonneg.2 hFE.le)
        linarith
    cases p <;> linarith
  · -- the hands between `C` and `D`
    push Not at k1 k2 k3
    have t1 := t1 (by linarith)
    have t2 := t2 (by linarith)
    rw [min_eq_left (by linarith : x ≤ c.F₁), min_eq_right (by linarith : c.E₁ ≤ x)] at g1
    rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_right (by linarith : c.E₂ ≤ x)] at g3
    have e0 := mul_nonneg hb (sub_nonneg.2 k3)
    have e1 := mul_nonneg n3 (sub_nonneg.2 (by linarith : x ≤ c.F₁))
    have e2 := mul_nonneg n4 (sub_nonneg.2 hFE.le)
    cases p <;> linarith
  · -- the hands between `D` and `E`
    push Not at k1 k2 k3 k4
    have t2 := t2 (by linarith)
    have s1 := s1 (by linarith)
    rw [min_eq_right (by linarith : c.E₁ ≤ x)] at g1
    rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_right (by linarith : c.E₂ ≤ x)] at g3
    rw [min_eq_right (by linarith : c.E₁ ≤ x), min_eq_right (by linarith : c.D₁ ≤ x)] at g2
    have e0 := mul_nonneg hb (sub_nonneg.2 k3)
    rcases le_total x c.F₁ with k | k
    · rw [min_eq_left k] at g1 g2
      have e1 := mul_nonneg n3 (sub_nonneg.2 k)
      have e2 := mul_nonneg n4 (sub_nonneg.2 hFE.le)
      cases p <;> linarith
    · rw [min_eq_right k] at g1 g2
      have e1 := mul_nonneg (sub_nonneg.2 hsr.le) (sub_nonneg.2 k)
      have e2 := mul_nonneg n4 (sub_nonneg.2 k5.le)
      cases p <;> linarith
  · -- the hands between `E` and `F`
    push Not at k1 k2 k3 k4 k5
    have t2 := t2 (by linarith)
    have s1 := s1 (by linarith)
    rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_right (by linarith : c.E₂ ≤ x)] at g3
    rw [min_eq_right (by linarith : c.E₁ ≤ x), min_eq_right (by linarith : c.D₁ ≤ x),
      min_eq_right (by linarith : c.F₁ ≤ x)] at g2
    have e0 := mul_nonneg hb (sub_nonneg.2 k3)
    have e1 := mul_nonneg (sub_nonneg.2 hsr.le) (sub_nonneg.2 (by linarith : c.F₁ ≤ x))
    have e2 := mul_nonneg n4 (sub_nonneg.2 k5)
    cases p <;> linarith
  · -- the hands above `F`
    push Not at k1 k2 k3 k4 k5 k6
    have s1 := s1 (by linarith)
    have s2 := s2 (by linarith)
    rw [min_eq_right (by linarith : c.E₂ ≤ x)] at g3
    rw [min_eq_right (by linarith : c.E₂ ≤ x), min_eq_right (by linarith : c.D₂ ≤ x)] at g4
    rw [min_eq_right (by linarith : c.E₁ ≤ x), min_eq_right (by linarith : c.D₁ ≤ x),
      min_eq_right (by linarith : c.F₁ ≤ x)] at g2
    have e0 := mul_nonneg hb (sub_nonneg.2 k3)
    have e1 := mul_nonneg (sub_nonneg.2 hsr.le) (sub_nonneg.2 (by linarith : c.F₁ ≤ x))
    rcases le_total x c.F₂ with k | k
    · rw [min_eq_left k] at g3 g4
      have e2 := mul_nonneg n4 (sub_nonneg.2 k5)
      cases p <;> linarith
    · rw [min_eq_right k] at g3 g4
      have e2 := mul_nonneg n4 (sub_nonneg.2 (hEF.trans hFF).le)
      have e3 := mul_nonneg (by linarith : 0 ≤ r₂ - r₁) (sub_nonneg.2 k)
      cases p <;> linarith

/-! The second player's reaction to one bet. -/

section part

variable {s r β φ κ u v w : ℝ}

lemma betPart_fold : betPart s r β φ κ u v w .fold = β + φ + κ := by
  simp [betPart, betFold, betStake]

lemma betPart_call (h2 : (s - 1) * (φ + κ) = (s + 1) * β) : betPart s r β φ κ u v w .call =
    β + φ + κ + 2 * s * (β - u) - 2 * s * (v + w) := by
  simp only [betPart, betFold, betStake]
  linear_combination h2

lemma betPart_raise (h1 : (1 + s) * (β + φ + κ) = (s + r) * κ) :
    betPart s r β φ κ u v w .raise = β + φ + κ - 2 * r * w := by
  simp only [betPart, betFold, betStake]
  simp
  linear_combination -h1

/-- With a hand below the hands with which the first player bets for value, folding and raising are
best. -/
lemma betPart_low (hs : 0 ≤ s) (h1 : (1 + s) * (β + φ + κ) = (s + r) * κ)
    (h2 : (s - 1) * (φ + κ) = (s + 1) * β) (hu : u ≤ β) (hv : v = 0) (hw : w = 0) (q : React) :
    betPart s r β φ κ u v w .fold ≤ betPart s r β φ κ u v w q ∧
      betPart s r β φ κ u v w .raise ≤ betPart s r β φ κ u v w q := by
  subst hv hw
  have e := mul_nonneg hs (sub_nonneg.2 hu)
  rw [betPart_fold, betPart_raise h1]
  cases q
  · rw [betPart_fold]; constructor <;> linarith
  · rw [betPart_call h2]; constructor <;> linarith
  · rw [betPart_raise h1]; constructor <;> linarith

/-- With a hand above the bluffs, calling is best if `r w ≤ s (v + w)`. -/
lemma betPart_mid (hs : 0 ≤ s) (h1 : (1 + s) * (β + φ + κ) = (s + r) * κ)
    (h2 : (s - 1) * (φ + κ) = (s + 1) * β) (hu : u = β) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : r * w ≤ s * (v + w)) (q : React) :
    betPart s r β φ κ u v w .call ≤ betPart s r β φ κ u v w q := by
  subst hu
  have e := mul_nonneg hs (add_nonneg hv hw)
  rw [betPart_call h2]
  cases q
  · rw [betPart_fold]; linarith
  · rw [betPart_call h2]
  · rw [betPart_raise h1]; linarith

/-- With a hand above the bluffs, raising is best if `s (v + w) ≤ r w`. -/
lemma betPart_high (hr : 0 ≤ r) (h1 : (1 + s) * (β + φ + κ) = (s + r) * κ)
    (h2 : (s - 1) * (φ + κ) = (s + 1) * β) (hu : u = β) (hw : 0 ≤ w)
    (h : s * (v + w) ≤ r * w) (q : React) :
    betPart s r β φ κ u v w .raise ≤ betPart s r β φ κ u v w q := by
  subst hu
  have e := mul_nonneg hr hw
  rw [betPart_raise h1]
  cases q
  · rw [betPart_fold]; linarith
  · rw [betPart_call h2]; linarith
  · rw [betPart_raise h1]

end part

/-- The second player's reaction to the smaller bet is best with every hand. -/
lemma react1_best (h : c.Solves s₁ r₁ s₂ r₂) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (q : React) :
    betPart s₁ r₁ c.A (c.D - c.C) (c.E - c.D) (min y c.A) (min y c.D - min y c.C)
        (min y c.E - min y c.D) (react c.D₁ c.E₁ c.F₁ y) ≤
      betPart s₁ r₁ c.A (c.D - c.C) (c.E - c.D) (min y c.A) (min y c.D - min y c.C)
        (min y c.E - min y c.D) q := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  obtain ⟨hy0, hy1⟩ := hy
  have hs0 : 0 ≤ s₁ := by linarith
  have hr0 : 0 ≤ r₁ := by linarith
  have h1 : (1 + s₁) * (c.A + (c.D - c.C) + (c.E - c.D)) = (s₁ + r₁) * (c.E - c.D) := by
    linear_combination qD1
  have h2 : (s₁ - 1) * ((c.D - c.C) + (c.E - c.D)) = (s₁ + 1) * c.A := by
    linear_combination qE1
  unfold react
  split_ifs with k1 k2 k3
  · refine (betPart_low hs0 h1 h2 (min_le_right _ _) ?_ ?_ q).1
    · rw [min_eq_left (by linarith : y ≤ c.D), min_eq_left (by linarith : y ≤ c.C)]; ring
    · rw [min_eq_left (by linarith : y ≤ c.E), min_eq_left (by linarith : y ≤ c.D)]; ring
  · refine (betPart_low hs0 h1 h2 (min_le_right _ _) ?_ ?_ q).2
    · rw [min_eq_left (by linarith : y ≤ c.D), min_eq_left (by linarith : y ≤ c.C)]; ring
    · rw [min_eq_left (by linarith : y ≤ c.E), min_eq_left (by linarith : y ≤ c.D)]; ring
  · push Not at k1 k2
    refine betPart_mid hs0 h1 h2 (min_eq_right (by linarith)) ?_ ?_ ?_ q
    · exact sub_nonneg.2 (min_le_min_left _ hCD.le)
    · exact sub_nonneg.2 (min_le_min_left _ (hDF.trans hFE).le)
    · rw [min_eq_left (by linarith : y ≤ c.E)]
      rcases le_total y c.D with k | k
      · rw [min_eq_left k]
        have := mul_nonneg hs0 (sub_nonneg.2 (min_le_left y c.C))
        linarith
      · rw [min_eq_right k, min_eq_right (by linarith : c.C ≤ y)]
        have := mul_nonneg (sub_nonneg.2 hsr.le) (sub_nonneg.2 k3.le)
        linarith
  · push Not at k1 k2 k3
    refine betPart_high hr0 h1 h2 (min_eq_right (by linarith)) ?_ ?_ q
    · exact sub_nonneg.2 (min_le_min_left _ (hDF.trans hFE).le)
    · rw [min_eq_right (by linarith : c.D ≤ y), min_eq_right (by linarith : c.C ≤ y)]
      have e : c.F₁ ≤ min y c.E := le_min k3 hFE.le
      have := mul_nonneg (sub_nonneg.2 hsr.le) (sub_nonneg.2 e)
      linarith

/-- The second player's reaction to the larger bet is best with every hand. -/
lemma react2_best (h : c.Solves s₁ r₁ s₂ r₂) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (q : React) :
    betPart s₂ r₂ (c.B - c.A) (c.F - c.E) (1 - c.F) (min y c.B - min y c.A)
        (min y c.F - min y c.E) (y - min y c.F) (react c.D₂ c.E₂ c.F₂ y) ≤
      betPart s₂ r₂ (c.B - c.A) (c.F - c.E) (1 - c.F) (min y c.B - min y c.A)
        (min y c.F - min y c.E) (y - min y c.F) q := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  obtain ⟨hy0, hy1⟩ := hy
  have hs0 : 0 ≤ s₂ := by linarith
  have hr0 : 0 ≤ r₂ := by linarith
  have h1 : (1 + s₂) * (c.B - c.A + (c.F - c.E) + (1 - c.F)) = (s₂ + r₂) * (1 - c.F) := by
    linear_combination qD2
  have h2 : (s₂ - 1) * ((c.F - c.E) + (1 - c.F)) = (s₂ + 1) * (c.B - c.A) := by
    linear_combination qE2
  have hu : min y c.B - min y c.A ≤ c.B - c.A := by
    rcases le_total y c.A with k | k
    · rw [min_eq_left k, min_eq_left (k.trans hAB.le)]; linarith
    · rw [min_eq_right k]; linarith [min_le_right y c.B]
  unfold react
  split_ifs with k1 k2 k3
  · refine (betPart_low hs0 h1 h2 hu ?_ ?_ q).1
    · rw [min_eq_left (by linarith : y ≤ c.F), min_eq_left (by linarith : y ≤ c.E)]; ring
    · rw [min_eq_left (by linarith : y ≤ c.F)]; ring
  · refine (betPart_low hs0 h1 h2 hu ?_ ?_ q).2
    · rw [min_eq_left (by linarith : y ≤ c.F), min_eq_left (by linarith : y ≤ c.E)]; ring
    · rw [min_eq_left (by linarith : y ≤ c.F)]; ring
  · push Not at k1 k2
    refine betPart_mid hs0 h1 h2 ?_ ?_ ?_ ?_ q
    · rw [min_eq_right (by linarith : c.B ≤ y), min_eq_right (by linarith : c.A ≤ y)]
    · exact sub_nonneg.2 (min_le_min_left _ hEF.le)
    · exact sub_nonneg.2 (min_le_left _ _)
    · rcases le_total y c.F with k | k
      · rw [min_eq_left k]
        have := mul_nonneg hs0 (sub_nonneg.2 (min_le_left y c.E))
        linarith
      · rw [min_eq_right k, min_eq_right (by linarith : c.E ≤ y)]
        have := mul_nonneg (sub_nonneg.2 hsr2.le) (sub_nonneg.2 k3.le)
        linarith
  · push Not at k1 k2 k3
    refine betPart_high hr0 h1 h2 ?_ ?_ ?_ q
    · rw [min_eq_right (by linarith : c.B ≤ y), min_eq_right (by linarith : c.A ≤ y)]
    · exact sub_nonneg.2 (min_le_left _ _)
    · rw [min_eq_right (by linarith : c.F ≤ y), min_eq_right (by linarith : c.E ≤ y)]
      have := mul_nonneg (sub_nonneg.2 hsr2.le) (sub_nonneg.2 k3)
      linarith

/-- The second player's plan is best with every hand. -/
lemma second_best (h : c.Solves s₁ r₁ s₂ r₂) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (q : Plan2) :
    (game s₁ r₁ s₂ r₂).gain2 (pureS (first c)) (second c y) y ≤
      (game s₁ r₁ s₂ r₂).gain2 (pureS (first c)) q y := by
  have hA := h.A_pos.le
  have h0 := h.A_lt.le
  have h1 := (h.B_lt₁.trans (h.D_lt₁.trans h.E_lt₁)).le
  have h2 := h.C_lt.le
  have h3 := (h.D_lt.trans h.F_lt₁).le
  have h4 := h.E_lt.le
  have h5 := (h.F_lt.trans h.F_lt₂).le
  rw [gain2_first hA h0 h1 h2 h3 h4 h5 hy, gain2_first hA h0 h1 h2 h3 h4 h5 hy]
  exact add_le_add (add_le_add le_rfl (react1_best h hy q.1)) (react2_best h hy q.2)

/-- **Equilibrium.** The strategies whose cut points solve the equations form an equilibrium. -/
theorem isEqC (h : c.Solves s₁ r₁ s₂ r₂) :
    (game s₁ r₁ s₂ r₂).IsEqC (pureS (first c)) (pureS (second c)) := by
  refine HandGame.isEqC_of_pointwise _ (isStrat_first c) (isStrat_second c)
    (fun x hx p hp p' => ?_) (fun y hy q hq q' => ?_)
  · have : first c x = p := by by_contra h0; exact hp (by simp [pureS, h0])
    exact this ▸ first_best h hx p'
  · have : second c y = q := by by_contra h0; exact hq (by simp [pureS, h0])
    exact this ▸ second_best h hy q'

end best

/-! ## The value -/

section value

variable {s₁ r₁ s₂ r₂ : ℝ} {c : Cuts}

/-- The integral of a function that is affine between `a` and `b`. -/
lemma integral_affine {h : ℝ → ℝ} {a b : ℝ} (α β : ℝ) (hab : a ≤ b)
    (H : ∀ x, a < x → x < b → h x = α + β * x) :
    ∫ x in a..b, h x = α * (b - a) + β * ((b ^ 2 - a ^ 2) / 2) := by
  have e : ∫ x in a..b, h x = ∫ x in a..b, (α + β * x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [hne] with x hx hI
    rw [Set.uIoc_of_le hab] at hI
    exact H x hI.1 (lt_of_le_of_ne hI.2 hx)
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegral.intervalIntegrable_id).const_mul β), intervalIntegral.integral_const_mul]
  simp [integral_id]
  ring

/-- The first player's expected payment with the hand `x`, if both players use the strategies. -/
def payoff (s₁ r₁ s₂ r₂ : ℝ) (c : Cuts) (x : ℝ) : ℝ :=
  (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) (first c x) x

lemma payC_eq : (game s₁ r₁ s₂ r₂).payC (pureS (first c)) (pureS (second c)) =
    ∫ x in (0 : ℝ)..1, payoff s₁ r₁ s₂ r₂ c x := by
  rw [HandGame.payC_eq1 _ (isStrat_second c)]
  simp_rw [sum_pureS]
  rfl

lemma intervalIntegrable_payoff (u v : ℝ) :
    IntervalIntegrable (payoff s₁ r₁ s₂ r₂ c) volume u v := by
  have hm : Measurable (payoff s₁ r₁ s₂ r₂ c) := by
    have : payoff s₁ r₁ s₂ r₂ c = fun x => ∑ p, pureS (first c) x p *
        (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) p x := by
      funext x; rw [sum_pureS]; rfl
    rw [this]
    exact Finset.measurable_sum _ fun p _ => ((isStrat_first c).1 p).mul
      (HandGame.measurable_gain1 _ (isStrat_second c) p)
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (game s₁ r₁ s₂ r₂).bound) hm.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact HandGame.abs_gain1_le (game s₁ r₁ s₂ r₂) (isStrat_second c) (first c x) x)

/-- The first player's expected payment with each hand. -/
lemma payoff_eq (h : c.Solves s₁ r₁ s₂ r₂) :
    (∀ x, 0 < x → x < c.B → payoff s₁ r₁ s₂ r₂ c x = (2 * c.B - 1) + 0 * x) ∧
    (∀ x, c.B < x → x < c.C → payoff s₁ r₁ s₂ r₂ c x = -1 + 2 * x) ∧
    (∀ x, c.C < x → x < c.F₁ → payoff s₁ r₁ s₂ r₂ c x =
      (2 * c.B - 1 - 2 * s₁ * c.E₁) + 2 * s₁ * x) ∧
    (∀ x, c.F₁ < x → x < c.E → payoff s₁ r₁ s₂ r₂ c x =
      (2 * c.B - 1 + 2 * s₁ * (c.F₁ - c.E₁) - 2 * r₁ * c.F₁) + 2 * r₁ * x) ∧
    (∀ x, c.E < x → x < c.F₂ → payoff s₁ r₁ s₂ r₂ c x =
      (2 * c.B - 1 - 2 * s₂ * c.E₂) + 2 * s₂ * x) ∧
    (∀ x, c.F₂ < x → x < 1 → payoff s₁ r₁ s₂ r₂ c x =
      (2 * c.B - 1 + 2 * s₂ * (c.F₂ - c.E₂) - 2 * r₂ * c.F₂) + 2 * r₂ * x) := by
  have G := fun (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) => gain1_eqs h hx
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_,
    fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_left h2]
    split_ifs
    · rw [g1, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [g3, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2, g0]; ring
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs with k1 k2
    · rw [g1, min_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [g2, min_eq_left (by linarith), min_eq_right (by linarith : c.E₁ ≤ x),
        min_eq_right (by linarith : c.D₁ ≤ x)]; ring
    · linarith
    · linarith
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h2, g2, min_eq_right (by linarith : c.F₁ ≤ x),
      min_eq_right (by linarith : c.E₁ ≤ x), min_eq_right (by linarith : c.D₁ ≤ x)]
    ring
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs with k1
    · rw [g3, min_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · rw [g4, min_eq_left (by linarith), min_eq_right (by linarith : c.E₂ ≤ x),
        min_eq_right (by linarith : c.D₂ ≤ x)]; ring
  · obtain ⟨g0, g1, g2, g3, g4⟩ := G x ⟨by linarith, by linarith⟩
    unfold payoff first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), g4,
      min_eq_right (by linarith : c.F₂ ≤ x),
      min_eq_right (by linarith : c.E₂ ≤ x), min_eq_right (by linarith : c.D₂ ≤ x)]
    ring

/-- The identity behind the value: `B (1 - B)` through the cut points of the bets for value. -/
lemma value_identity (h : c.Solves s₁ r₁ s₂ r₂) : c.B * (1 - c.B) =
    (s₁ - 1) * (1 - c.C) ^ 2 + (r₁ - s₁) * (1 - c.F₁) ^ 2 + (s₂ - r₁) * (1 - c.E) ^ 2 +
      (r₂ - s₂) * (1 - c.F₂) ^ 2 := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  have h1 : (s₁ + r₁) * c.F₁ = r₁ * c.E + s₁ * c.C := by
    refine mul_left_cancel₀ (sub_pos.2 hsr).ne' ?_
    linear_combination r₁ * (qD1 + qE1) - (s₁ + r₁) * qF1
  have h2 : (s₂ + r₂) * c.F₂ = r₂ + s₂ * c.E := by
    refine mul_left_cancel₀ (sub_pos.2 hsr2).ne' ?_
    linear_combination r₂ * (qD2 + qE2) - (s₂ + r₂) * qF2
  have h3 : (s₁ - 1) * (1 - c.D₁) =
      2 * (s₁ - 1) * (1 - c.C) + 2 * s₁ * (c.E₁ - c.D₁) := by
    linear_combination -qA - qB - 2 * qC
  have h4 : (s₁ - 1) * (1 - c.D₁) * (c.E - c.C) =
      2 * (s₁ - 1) * (1 - c.C) * (c.E - c.C) + 2 * (r₁ - s₁) * (1 - c.F₁) * (c.E - c.F₁) := by
    linear_combination (c.E - c.C) * h3 + 2 * (c.E₁ - c.D₁) * h1 + 2 * (c.E - c.F₁) * qD
  have h5 : (s₂ - 1) * (1 - c.D₂) = 2 * s₂ * (c.E₂ - c.D₂) + 2 * (s₁ - 1) * (1 - c.C) +
      2 * (r₁ - s₁) * (1 - c.F₁) - 2 * r₁ * (1 - c.E) + 2 * s₂ * (1 - c.E) := by
    linear_combination -qB - 2 * qC - 2 * qE
  have h6 : (s₂ - 1) * (1 - c.D₂) * (1 - c.E) =
      2 * (r₂ - s₂) * (1 - c.F₂) ^ 2 + 2 * (1 - c.E) *
        ((s₁ - 1) * (1 - c.C) + (r₁ - s₁) * (1 - c.F₁) + (s₂ - r₁) * (1 - c.E)) := by
    linear_combination (1 - c.E) * h5 + 2 * (c.E₂ - c.D₂) * h2 + 2 * (1 - c.F₂) * qF
  have h7 : 2 * c.A * (1 - c.B) = (s₁ - 1) * (1 - c.D₁) * (c.E - c.C) := by
    linear_combination -c.A * (qA + qB) - (1 - c.D₁) * qE1
  have h8 : 2 * (c.B - c.A) * (1 - c.B) = (s₂ - 1) * (1 - c.D₂) * (1 - c.E) := by
    linear_combination -(c.B - c.A) * qB - (1 - c.D₂) * qE2
  linear_combination (h7 + h8 + h4 + h6) / 2

/-- **The value** of the game is the cut point `B`. -/
theorem payC_eq_B (h : c.Solves s₁ r₁ s₂ r₂) :
    (game s₁ r₁ s₂ r₂).payC (pureS (first c)) (pureS (second c)) = c.B := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := payoff_eq h
  have hv := value_identity h
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  have i := fun u v => intervalIntegrable_payoff (s₁ := s₁) (r₁ := r₁) (s₂ := s₂) (r₂ := r₂)
    (c := c) u v
  rw [payC_eq, ← intervalIntegral.integral_add_adjacent_intervals (i 0 c.B) (i c.B 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i c.B c.C) (i c.C 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i c.C c.F₁) (i c.F₁ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i c.F₁ c.E) (i c.E 1),
    ← intervalIntegral.integral_add_adjacent_intervals (i c.E c.F₂) (i c.F₂ 1),
    integral_affine _ _ (by linarith) p1, integral_affine _ _ (by linarith) p2,
    integral_affine _ _ (by linarith) p3, integral_affine _ _ (by linarith) p4,
    integral_affine _ _ (by linarith) p5, integral_affine _ _ (by linarith) p6]
  linear_combination -2 * (1 - c.C) * qC - 2 * (1 - c.E) * qE - hv

/-- The first player bluffs with the hands below `B`. -/
lemma bluffs_first (h : c.Solves s₁ r₁ s₂ r₂) : bluffs (first c) = Set.Ico 0 c.B := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    -⟩ := h
  ext x
  constructor
  · rintro ⟨hx, hne, z, -, hxz, hz⟩
    refine ⟨hx.1, ?_⟩
    by_contra hB
    have hzC : z < c.C := by
      by_contra hC
      unfold first at hz
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hC] at hz
      split_ifs at hz
    apply hne
    unfold first
    rw [ite_eq_right (by linarith), ite_eq_right hB, ite_eq_left (by linarith)]
  · rintro ⟨h0, hB⟩
    refine ⟨⟨h0, by linarith⟩, ?_, c.B, ⟨by linarith, by linarith⟩, hB, ?_⟩
    · unfold first
      rw [ite_eq_left hB]
      split_ifs <;> simp
    · unfold first
      rw [ite_eq_right (by linarith), ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]

/-- **The frequency of bluffs** of the first player is `B`. -/
theorem volume_bluffs (h : c.Solves s₁ r₁ s₂ r₂) :
    volume (bluffs (first c)) = ENNReal.ofReal c.B := by
  rw [bluffs_first h, Real.volume_Ico, sub_zero]

end value

/-! ## The proposition -/

/-- The cut points of the proposition. -/
def cuts12 : Cuts where
  A := 145 / 5494
  B := 553 / 5494
  C := 4243 / 5494
  D := 2165 / 2747
  E := 2339 / 2747
  F := 2441 / 2747
  D₁ := 1100 / 2747
  E₁ := 1199 / 2747
  F₁ := 2252 / 2747
  D₂ := 6047 / 10988
  E₂ := 1550 / 2747
  F₂ := 2594 / 2747

lemma solves_cuts12 : cuts12.Solves 2 3 3 5 := by
  constructor <;> norm_num [cuts12]

/-- The first player's strategy of the proposition. -/
def strat1 : ℝ → Plan1 := first cuts12

/-- The second player's strategy of the proposition. -/
def strat2 : ℝ → Plan2 := second cuts12

lemma strat1_eq (x : ℝ) : strat1 x =
    if x < 145 / 5494 then .bet1fold
    else if x < 553 / 5494 then .bet2fold
    else if x < 4243 / 5494 then .check
    else if x < 2165 / 2747 then .bet1fold
    else if x < 2339 / 2747 then .bet1call
    else if x < 2441 / 2747 then .bet2fold
    else .bet2call := rfl

lemma strat2_eq (y : ℝ) : strat2 y =
    (if y < 1100 / 2747 then .fold
      else if y < 1199 / 2747 then .raise
      else if y < 2252 / 2747 then .call
      else .raise,
     if y < 6047 / 10988 then .fold
      else if y < 1550 / 2747 then .raise
      else if y < 2594 / 2747 then .call
      else .raise) := rfl

/-- **Proposition `oq:prop:bc`.** In the game with hands uniform on `[0, 1]` in which the first
player checks or bets `1` or `2` and the second player, facing a bet, folds, calls or raises by the
amount of the bet, the strategies `strat1` and `strat2` form an equilibrium, and its value
`553/5494 ≈ 0.10066` is the first player's frequency of bluffs. -/
theorem prop_bc :
    (sizeGame 1 2).IsEqC (pureS strat1) (pureS strat2) ∧
    (sizeGame 1 2).payC (pureS strat1) (pureS strat2) = 553 / 5494 ∧
    volume (bluffs strat1) = ENNReal.ofReal (553 / 5494) ∧
    |(553 / 5494 : ℝ) - 0.10066| < 0.000005 := by
  rw [sizeGame_one_two]
  exact ⟨isEqC solves_cuts12, payC_eq_B solves_cuts12, volume_bluffs solves_cuts12, by
    rw [abs_lt]; constructor <;> norm_num⟩

/-! ## The corollary -/

section corollary

variable {N S : ℕ} {P : Type*} [DecidableEq P] {f : ℝ → P}

/-- A pure strategy that depends only on the comparison of the hand with the multiples of `1 / N` is
constant on the intervals `[k/N, (k+1)/N)`. -/
lemma isStep_pureS (hN : 0 < N)
    (h : ∀ x x' : ℝ, (∀ m : ℕ, x < m / N ↔ x' < m / N) → f x = f x') : IsStep N (pureS f) := by
  intro k _ x hx
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have e : f x = f ((k : ℝ) / N) := by
    refine h _ _ fun m => ⟨fun hm => lt_of_le_of_lt hx.1 hm, fun hm => ?_⟩
    rw [div_lt_div_iff_of_pos_right hN', Nat.cast_lt] at hm
    refine lt_of_lt_of_le hx.2 (div_le_div_of_nonneg_right ?_ hN'.le)
    exact_mod_cast hm
  funext p
  unfold pureS
  rw [e]

/-- If `N` divides `S`, the hand `k` of the game with `S` hands behaves as the hand `(k + 1/2) / S`.
-/
lemma sample_pureS (hN : 0 < N) (hS : 0 < S) (hNS : N ∣ S)
    (h : ∀ x x' : ℝ, (∀ m : ℕ, x < m / N ↔ x' < m / N) → f x = f x') :
    sample S (pureS f) = pureS fun k : ℕ => f (((k : ℝ) + 1 / 2) / S) := by
  obtain ⟨T, rfl⟩ := hNS
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hS' : (0 : ℝ) < (N * T : ℕ) := Nat.cast_pos.2 hS
  funext k p
  have e : f ((k : ℝ) / (N * T : ℕ)) = f (((k : ℝ) + 1 / 2) / (N * T : ℕ)) := by
    refine h _ _ fun m => ?_
    have e1 : (m : ℝ) / N * (N * T : ℕ) = (m * T : ℕ) := by
      push_cast
      field_simp
    rw [div_lt_iff₀ hS', div_lt_iff₀ hS', e1]
    constructor
    · intro hk
      have : (k : ℝ) + 1 ≤ (m * T : ℕ) := by exact_mod_cast hk
      linarith
    · intro hk
      linarith
  unfold sample pureS
  rw [e]

end corollary

/-- Strategies whose cut points are multiples of `1 / N`. -/
lemma first_congr {c : Cuts} {N : ℕ} (hc : ∃ m : Fin 6 → ℕ, c.A = m 0 / N ∧ c.B = m 1 / N ∧
    c.C = m 2 / N ∧ c.D = m 3 / N ∧ c.E = m 4 / N ∧ c.F = m 5 / N) {x x' : ℝ}
    (h : ∀ m : ℕ, x < m / N ↔ x' < m / N) : first c x = first c x' := by
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := hc
  unfold first
  simp only [h1, h2, h3, h4, h5, h6, h]

lemma second_congr {c : Cuts} {N : ℕ} (hc : ∃ m : Fin 6 → ℕ, c.D₁ = m 0 / N ∧ c.E₁ = m 1 / N ∧
    c.F₁ = m 2 / N ∧ c.D₂ = m 3 / N ∧ c.E₂ = m 4 / N ∧ c.F₂ = m 5 / N) {x x' : ℝ}
    (h : ∀ m : ℕ, x < m / N ↔ x' < m / N) : second c x = second c x' := by
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := hc
  unfold second react
  simp only [h1, h2, h3, h4, h5, h6, h]

lemma strat1_congr {x x' : ℝ} (h : ∀ m : ℕ, x < m / (10988 : ℕ) ↔ x' < m / (10988 : ℕ)) :
    strat1 x = strat1 x' := by
  refine first_congr ⟨![290, 1106, 8486, 8660, 9356, 9764], ?_⟩ h
  simp [cuts12, Matrix.cons_val]
  norm_num

lemma strat2_congr {x x' : ℝ} (h : ∀ m : ℕ, x < m / (10988 : ℕ) ↔ x' < m / (10988 : ℕ)) :
    strat2 x = strat2 x' := by
  refine second_congr ⟨![4400, 4796, 9008, 6047, 6200, 10376], ?_⟩ h
  simp [cuts12, Matrix.cons_val]
  norm_num

/-- **Corollary `oq:cor:abc`.** With `S` hands, independent and equally likely, equal hands paying
nothing, the strategies of the proposition applied to the hands `(k + 1/2) / S`, `k = 0, …, S - 1`,
form an equilibrium in pure strategies with value `553/5494` whenever `S` is a multiple of `10988`:
the first player's total over the `S²` deals is `S² · 553/5494`. The hypothesis `hTr` is the
transfer theorem for this game. -/
theorem cor_abc (hTr : (sizeGame 1 2).TransferStatement) {S : ℕ} (hS : 0 < S) (hN : 10988 ∣ S) :
    (sizeGame 1 2).IsEqW wR S (pureS fun k : ℕ => strat1 ((k + 1 / 2) / S))
      (pureS fun k : ℕ => strat2 ((k + 1 / 2) / S)) ∧
    (sizeGame 1 2).payW wR S (pureS fun k : ℕ => strat1 ((k + 1 / 2) / S))
      (pureS fun k : ℕ => strat2 ((k + 1 / 2) / S)) = (S : ℝ) ^ 2 * (553 / 5494) := by
  have h0 : 0 < 10988 := by norm_num
  have h1 := sample_pureS h0 hS hN fun x x' => strat1_congr (x := x) (x' := x')
  have h2 := sample_pureS h0 hS hN fun x x' => strat2_congr (x := x) (x' := x')
  obtain ⟨hE, hv, -, -⟩ := prop_bc
  have := hTr 10988 S h0 hS hN (pureS strat1) (pureS strat2)
    (isStep_pureS h0 fun x x' => strat1_congr) (isStep_pureS h0 fun x x' => strat2_congr) hE
  rw [h1, h2, hv] at this
  exact this

/-- The first player's total over the deals of `10988` hands. -/
theorem total_10988 (hTr : (sizeGame 1 2).TransferStatement) :
    (sizeGame 1 2).payW wR 10988 (pureS fun k : ℕ => strat1 ((k + 1 / 2) / (10988 : ℕ)))
      (pureS fun k : ℕ => strat2 ((k + 1 / 2) / (10988 : ℕ))) = 12152728 := by
  rw [(cor_abc hTr (by norm_num) (dvd_refl 10988)).2]
  norm_num

end VNOpen.BC
