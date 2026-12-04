import Mathlib

/-!
# Three players on the deck of `n` cards: the game and the strategies by cut points

The section "The deck of `n` cards" of the chapter "Three players" of the paper. The cards are
`0, …, n - 1`; the three players receive three different cards, all `n (n - 1) (n - 2)` deals being
equally likely, and play by the rules of the three-player model: each antes one chip; the first
player checks (the highest of the three cards wins the pot) or bets `b`; then the second and third
players each call (adding `b`) or fold, without seeing the other's decision. If both fold, the first
player wins the antes; otherwise the highest card among the first player's and the callers' wins the
pot. The payments `chk`, `one`, `both` and `pay1`, `pay2`, `pay3` are those of the continuous model
(`KNGaps.NewmanThreeGame`), for cards.

* `tot1`, `tot2`, `tot3`: the totals of the three players over the deals, when the first player bets
  with probability `β x` and the others call with probabilities `σ y` and `τ z`.
* `IsEq`: an equilibrium, against all strategies with values in `[0, 1]`.
* `betS`, `callS`: the strategies of the theorem; `D`, `Q`: its quantities; `CondT`: its conditions.
-/

open Finset

noncomputable section

namespace VNOpen.Three

/-- After a check: the holder of `w` wins 2 if `w` is the highest card, and loses the ante
otherwise. -/
def chk (w a c : ℕ) : ℝ := if a < w then (if c < w then 2 else -1) else -1

/-- After a bet `b` with one caller: the holder of `w` wins `b + 2` against the lower card `a`, and
loses `b + 1` otherwise. -/
def one (b : ℝ) (w a : ℕ) : ℝ := if a < w then b + 2 else -(b + 1)

/-- After a bet `b` with two callers: the holder of `w` wins `2b + 2` if `w` is the highest, and
loses `b + 1` otherwise. -/
def both (b : ℝ) (w a c : ℕ) : ℝ :=
  if a < w then (if c < w then 2 * b + 2 else -(b + 1)) else -(b + 1)

/-- The first player's winnings on the deal `x, y, z`. -/
def pay1 (b : ℝ) (β σ τ : ℕ → ℝ) (x y z : ℕ) : ℝ :=
  (1 - β x) * chk x y z + β x * ((1 - σ y) * ((1 - τ z) * 2 + τ z * one b x z) +
    σ y * ((1 - τ z) * one b x y + τ z * both b x y z))

/-- The second player's winnings: after a bet, folding loses the ante. -/
def pay2 (b : ℝ) (β σ τ : ℕ → ℝ) (x y z : ℕ) : ℝ :=
  (1 - β x) * chk y x z + β x * ((1 - σ y) * (-1) +
    σ y * ((1 - τ z) * one b y x + τ z * both b y x z))

/-- The third player's winnings. -/
def pay3 (b : ℝ) (β σ τ : ℕ → ℝ) (x y z : ℕ) : ℝ :=
  (1 - β x) * chk z x y + β x * ((1 - τ z) * (-1) +
    τ z * ((1 - σ y) * one b z x + σ y * both b z x y))

/-- The sum of `f` over the deals of three different cards. -/
def deals (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ range n, ∑ y ∈ range n, ∑ z ∈ range n, if x ≠ y ∧ x ≠ z ∧ y ≠ z then f x y z else 0

/-- The players' totals over the deals. -/
def tot1 (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : ℝ := deals n (pay1 b β σ τ)
def tot2 (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : ℝ := deals n (pay2 b β σ τ)
def tot3 (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : ℝ := deals n (pay3 b β σ τ)

/-- A strategy: a probability for each card. -/
def IsStrat (n : ℕ) (σ : ℕ → ℝ) : Prop := ∀ x < n, 0 ≤ σ x ∧ σ x ≤ 1

/-- An equilibrium: each player's strategy is a best reply to the others'. -/
def IsEq (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : Prop :=
  IsStrat n β ∧ IsStrat n σ ∧ IsStrat n τ ∧
  (∀ β', IsStrat n β' → tot1 n b β' σ τ ≤ tot1 n b β σ τ) ∧
  (∀ σ', IsStrat n σ' → tot2 n b β σ' τ ≤ tot2 n b β σ τ) ∧
  (∀ τ', IsStrat n τ' → tot3 n b β σ τ' ≤ tot3 n b β σ τ)

/-- The first player bets with the cards below `α` and from `β` on. -/
def betS (α β : ℕ) : ℕ → ℝ := fun x => if x < α ∨ β ≤ x then 1 else 0

/-- A caller calls with the cards from `γ` on. -/
def callS (γ : ℕ) : ℕ → ℝ := fun y => if γ ≤ y then 1 else 0

/-- `D(x)`: the first player's gain from betting rather than checking with the card `x`, summed over the
ordered pairs of the other two cards, when both callers call from `γ` on. -/
def D (n : ℕ) (b : ℝ) (γ x : ℕ) : ℝ :=
  if x < γ then (b + 3) * ((γ : ℝ) - 1) * (γ - 2) - b * ((n : ℝ) - 1) * (n - 2) - 3 * x * ((x : ℝ) - 1)
  else b * (((x : ℝ) - 1) * (3 * x - 2 * γ) - ((n : ℝ) - 1) * (n - 2))

/-- `Q = (b + 3)(γ - 2) - b (n - γ)`. -/
def Q (n : ℕ) (b : ℝ) (γ : ℕ) : ℝ := (b + 3) * ((γ : ℝ) - 2) - b * ((n : ℝ) - γ)

/-- The conditions of the theorem for the cut points `α < γ < β`. -/
structure CondT (n : ℕ) (b : ℝ) (α γ β : ℕ) : Prop where
  bluff : 0 ≤ D n b γ (α - 1)
  check_low : D n b γ α ≤ 0
  check_high : D n b γ (β - 1) ≤ 0
  value : 0 ≤ D n b γ β
  call : -(2 * b + 3) * α ≤ α * Q n b γ - b * ((n : ℝ) - 2) * (n - β)
  fold : α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) ≤ min 0 (Q n b γ)

/-- The statement of the first part of the theorem, for given cut points. -/
def ThreeStatement (n : ℕ) (b : ℝ) (α γ β : ℕ) : Prop :=
  (IsEq n b (betS α β) (callS γ) (callS γ) ↔ CondT n b α γ β) ∧
  (IsEq n b (betS α β) (callS γ) (callS γ) →
    tot1 n b (betS α β) (callS γ) (callS γ) =
      ∑ x ∈ range α, D n b γ x + ∑ x ∈ Ico β n, D n b γ x)

end VNOpen.Three
