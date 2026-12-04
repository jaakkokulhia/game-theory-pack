import KuhnLean.VNOpen.HandGame

/-!
# The game with simultaneous bids and `S` hands

The chapter "The game with simultaneous bids and `S` hands" of the paper, and the two chapters after
it. Each player receives one of the hands `1, …, S`, independently and with equal probabilities, and
bids high, the amount `a`, or low, the amount `b`, with `a > b > 0`, without knowing the other's bid.
If the bids are equal, the higher hand wins the amount bid, and equal hands pay nothing. If they
differ, the player who bid low either sees, and the hands are compared as if both had bid high, or
passes and pays `b`.

A strategy `ρ` gives, for each hand, the probabilities of bidding high (`ρ₁`), bidding low and then
seeing (`ρ₂`) and bidding low and then passing (`ρ₃`). **Here the hands are numbered `0, …, S - 1`**:
the hand `s` of the paper is the hand `s - 1` below.

* `game a b`: the game as a `HandGame`; the first player is the holder of `ρ`.
* `γ a b S ρ i s`: the expected payment `γ_i^s` to the holder of `ρ` from an opponent who holds `s` and
  plays `i`; `S_γ_high`, `S_γ_see`, `S_γ_pass`: the equations (g1), (g2), (g3) of the paper.
* `IsGood a b S ρ`: `ρ` gains at least `0` against every strategy; `isGood_iff`: the criterion (2.4) of
  the supplement.
* `IsLargestLoss a b S ρ L`: `L` is the largest loss of `ρ`, minus the least gain against all strategies
  of the opponent.
-/

open Finset

noncomputable section

namespace VNOpen.Sim

/-- What a player does with a hand: bid high, bid low and then see, bid low and then pass. -/
inductive Act
  | high
  | see
  | pass
  deriving DecidableEq, Fintype, Repr

/-- The game: payments to the first player. -/
def game (a b : ℝ) : HandGame Act Act where
  fold
    | .high, .pass => b
    | .pass, .high => -b
    | _, _ => 0
  stake
    | .high, .high => a
    | .high, .see => a
    | .see, .high => a
    | .high, .pass => 0
    | .pass, .high => 0
    | _, _ => b

/-- A strategy from its three probabilities. -/
def mk (h e q : ℕ → ℝ) : ℕ → Act → ℝ
  | s, .high => h s
  | s, .see => e s
  | s, .pass => q s

variable (a b : ℝ) (S : ℕ)

/-- `γ_i^s(ρ)`: the expected payment to the holder of `ρ` from an opponent who holds `s` and plays
`i`. -/
def γ (ρ : ℕ → Act → ℝ) (i : Act) (s : ℕ) : ℝ := (game a b).tot2 wR S ρ i s / S

/-- The gain of `ρ` against `σ`: the expected payment to the holder of `ρ`. -/
def gain (ρ σ : ℕ → Act → ℝ) : ℝ := (game a b).payW wR S ρ σ / (S : ℝ) ^ 2

/-- `ρ` is good: it is a strategy that gains at least the value `0` against every strategy. -/
def IsGood (ρ : ℕ → Act → ℝ) : Prop :=
  IsMixed S ρ ∧ ∀ σ, IsMixed S σ → 0 ≤ gain a b S ρ σ

/-- `L` is the largest loss of `ρ`: minus the least gain of `ρ` against all strategies of the
opponent. -/
def IsLargestLoss (ρ : ℕ → Act → ℝ) (L : ℝ) : Prop :=
  IsGreatest {l | ∃ σ, IsMixed S σ ∧ l = -gain a b S ρ σ} L

variable {a b S}

lemma sum_act (f : Act → ℝ) : ∑ i, f i = f .high + f .see + f .pass := by
  have : (univ : Finset Act) = {.high, .see, .pass} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- Splitting a sum over the hands at the hand `s`. -/
lemma sum_split (f : ℕ → ℝ) {s : ℕ} (hs : s < S) :
    ∑ t ∈ range S, f t = ∑ t ∈ range s, f t + f s + ∑ t ∈ Ico (s + 1) S, f t := by
  rw [← sum_range_add_sum_Ico f hs, sum_range_succ]

lemma tot2_eq (ρ : ℕ → Act → ℝ) (i : Act) (s : ℕ) :
    (game a b).tot2 wR S ρ i s = ∑ t ∈ range S,
      (ρ t .high * (game a b).pay .high i t s + ρ t .see * (game a b).pay .see i t s +
        ρ t .pass * (game a b).pay .pass i t s) := by
  unfold HandGame.tot2 wR
  refine sum_congr rfl fun t _ => ?_
  rw [one_mul, sum_act]

/-- `S γ_i^s` is the total over the hands of the holder of `ρ`. -/
lemma S_mul_γ (hS : 0 < S) (ρ : ℕ → Act → ℝ) (i : Act) (s : ℕ) :
    (S : ℝ) * γ a b S ρ i s = (game a b).tot2 wR S ρ i s := by
  unfold γ
  have : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

/-- The equation (g1): the opponent bids high. -/
theorem S_γ_high (ρ : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    (S : ℝ) * γ a b S ρ .high s =
      ∑ t ∈ range s, (-a * ρ t .high - a * ρ t .see - b * ρ t .pass) - b * ρ s .pass +
        ∑ t ∈ Ico (s + 1) S, (a * ρ t .high + a * ρ t .see - b * ρ t .pass) := by
  rw [S_mul_γ (by omega), tot2_eq, sum_split _ hs]
  have e1 : ∀ t ∈ range s, ρ t .high * (game a b).pay .high .high t s +
      ρ t .see * (game a b).pay .see .high t s + ρ t .pass * (game a b).pay .pass .high t s =
      -a * ρ t .high - a * ρ t .see - b * ρ t .pass := by
    intro t ht
    simp only [HandGame.pay, game, sg_of_lt (mem_range.1 ht)]; ring
  have e2 : ∀ t ∈ Ico (s + 1) S, ρ t .high * (game a b).pay .high .high t s +
      ρ t .see * (game a b).pay .see .high t s + ρ t .pass * (game a b).pay .pass .high t s =
      a * ρ t .high + a * ρ t .see - b * ρ t .pass := by
    intro t ht
    have : s < t := (mem_Ico.1 ht).1
    simp only [HandGame.pay, game, sg_of_gt this]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2]
  simp only [HandGame.pay, game, sg_self]; ring

/-- The equation (g2): the opponent bids low and sees. -/
theorem S_γ_see (ρ : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    (S : ℝ) * γ a b S ρ .see s =
      ∑ t ∈ range s, (-a * ρ t .high - b * ρ t .see - b * ρ t .pass) +
        ∑ t ∈ Ico (s + 1) S, (a * ρ t .high + b * ρ t .see + b * ρ t .pass) := by
  rw [S_mul_γ (by omega), tot2_eq, sum_split _ hs]
  have e1 : ∀ t ∈ range s, ρ t .high * (game a b).pay .high .see t s +
      ρ t .see * (game a b).pay .see .see t s + ρ t .pass * (game a b).pay .pass .see t s =
      -a * ρ t .high - b * ρ t .see - b * ρ t .pass := by
    intro t ht
    simp only [HandGame.pay, game, sg_of_lt (mem_range.1 ht)]; ring
  have e2 : ∀ t ∈ Ico (s + 1) S, ρ t .high * (game a b).pay .high .see t s +
      ρ t .see * (game a b).pay .see .see t s + ρ t .pass * (game a b).pay .pass .see t s =
      a * ρ t .high + b * ρ t .see + b * ρ t .pass := by
    intro t ht
    have : s < t := (mem_Ico.1 ht).1
    simp only [HandGame.pay, game, sg_of_gt this]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2]
  simp only [HandGame.pay, game, sg_self]; ring

/-- The equation (g3): the opponent bids low and passes. -/
theorem S_γ_pass (ρ : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    (S : ℝ) * γ a b S ρ .pass s =
      ∑ t ∈ range s, (b * ρ t .high - b * ρ t .see - b * ρ t .pass) + b * ρ s .high +
        ∑ t ∈ Ico (s + 1) S, (b * ρ t .high + b * ρ t .see + b * ρ t .pass) := by
  rw [S_mul_γ (by omega), tot2_eq, sum_split _ hs]
  have e1 : ∀ t ∈ range s, ρ t .high * (game a b).pay .high .pass t s +
      ρ t .see * (game a b).pay .see .pass t s + ρ t .pass * (game a b).pay .pass .pass t s =
      b * ρ t .high - b * ρ t .see - b * ρ t .pass := by
    intro t ht
    simp only [HandGame.pay, game, sg_of_lt (mem_range.1 ht)]; ring
  have e2 : ∀ t ∈ Ico (s + 1) S, ρ t .high * (game a b).pay .high .pass t s +
      ρ t .see * (game a b).pay .see .pass t s + ρ t .pass * (game a b).pay .pass .pass t s =
      b * ρ t .high + b * ρ t .see + b * ρ t .pass := by
    intro t ht
    have : s < t := (mem_Ico.1 ht).1
    simp only [HandGame.pay, game, sg_of_gt this]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2]
  simp only [HandGame.pay, game, sg_self]; ring

/-- The gain through the `γ`: `gain ρ σ = S⁻¹ ∑ γ_i^s σ_i^s`. -/
theorem gain_eq (hS : 0 < S) (ρ σ : ℕ → Act → ℝ) :
    gain a b S ρ σ = (∑ s ∈ range S, ∑ i, γ a b S ρ i s * σ s i) / S := by
  unfold gain
  rw [HandGame.payW_eq2]
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [div_eq_div_iff (pow_ne_zero 2 hS') hS', sum_mul, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← S_mul_γ hS]; ring

/-- The game is symmetric: exchanging the players changes the sign of the payments. -/
lemma pay_swap (i j : Act) (x y : ℕ) : (game a b).pay j i y x = -(game a b).pay i j x y := by
  cases i <;> cases j <;> simp only [HandGame.pay, game] <;> rw [sg_swap x y] <;> ring

lemma payW_swap (ρ σ : ℕ → Act → ℝ) :
    (game a b).payW wR S σ ρ = -(game a b).payW wR S ρ σ := by
  unfold HandGame.payW wR
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [one_mul, one_mul, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [pay_swap p q x y]; ring

lemma payW_self (ρ : ℕ → Act → ℝ) : (game a b).payW wR S ρ ρ = 0 := by
  have := payW_swap (a := a) (b := b) (S := S) ρ ρ
  linarith

/-- A good strategy is the same as a strategy that forms an equilibrium with itself. -/
theorem isGood_iff_isEqW (hS : 0 < S) (ρ : ℕ → Act → ℝ) :
    IsGood a b S ρ ↔ (game a b).IsEqW wR S ρ ρ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  constructor
  · rintro ⟨hρ, h⟩
    have h' : ∀ σ, IsMixed S σ → 0 ≤ (game a b).payW wR S ρ σ := fun σ hσ => by
      have := h σ hσ
      unfold gain at this
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    refine ⟨hρ, hρ, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rw [payW_self, payW_swap ρ σ]
      linarith [h' σ hσ]
    · rw [payW_self]; exact h' σ hσ
  · rintro ⟨hρ, -, -, h⟩
    refine ⟨hρ, fun σ hσ => ?_⟩
    have := h σ hσ
    rw [payW_self] at this
    exact div_nonneg this (by positivity)

/-- The criterion (2.4) of the supplement: `ρ` is good if and only if `γ_i^s > γ_j^s` implies `ρ_i^s = 0`. -/
theorem isGood_iff (hS : 0 < S) (ρ : ℕ → Act → ℝ) :
    IsGood a b S ρ ↔ IsMixed S ρ ∧
      ∀ s < S, ∀ i j, γ a b S ρ j s < γ a b S ρ i s → ρ s i = 0 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [isGood_iff_isEqW hS, HandGame.isEqW_iff]
  constructor
  · rintro ⟨hρ, -, -, h⟩
    refine ⟨hρ, fun s hs i j hij => ?_⟩
    by_contra h0
    have := h s hs i h0 j
    rw [← S_mul_γ hS, ← S_mul_γ hS] at this
    exact absurd (le_of_mul_le_mul_left this hS') (not_le.2 hij)
  · rintro ⟨hρ, h⟩
    have h2 : ∀ s < S, ∀ i, ρ s i ≠ 0 → ∀ j, (game a b).tot2 wR S ρ i s ≤
        (game a b).tot2 wR S ρ j s := by
      intro s hs i hi j
      rw [← S_mul_γ hS, ← S_mul_γ hS]
      refine mul_le_mul_of_nonneg_left ?_ hS'.le
      by_contra hlt
      exact hi (h s hs i j (not_le.1 hlt))
    refine ⟨hρ, hρ, fun s hs i hi j => ?_, h2⟩
    have e : ∀ k, (game a b).tot1 wR S ρ k s = -(game a b).tot2 wR S ρ k s := by
      intro k
      unfold HandGame.tot1 HandGame.tot2 wR
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [one_mul, one_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [pay_swap q k t s]; ring
    rw [e, e]
    linarith [h2 s hs i hi j]

end VNOpen.Sim
