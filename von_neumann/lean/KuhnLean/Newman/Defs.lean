import Mathlib

/-!
# Newman's poker with `n` cards and the bets `1, …, b`: the game

The cards are `1, …, n` (`n ≥ 2`), one to each player; all `n(n-1)` ordered deals are counted.
Each player antes one chip.  The first player checks (option `0`; the higher card wins the antes)
or bets `s` chips, `1 ≤ s ≤ b` (option `s`).  After a bet the second player folds (the first
player wins the second player's ante) or calls (the higher card wins `1 + s` chips).  Payoffs are the first
player's net winnings, summed over the deals.

A strategy of the first player gives, for each card `c`, a probability `σ c o` of each option
`o ∈ {0, …, b}`; a strategy of the second player gives, for each bet `s` and card `j`, a
probability `γ s j` of calling.
-/

namespace Newman

open Finset

theorem ite_T {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_F {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- `+1` if the first player's card `c` beats the second player's card `j`, otherwise `-1`. -/
def sgn (c j : ℕ) : ℚ := if j < c then 1 else -1

/-- The first player's payoff on the deal `(c, j)` with the option `o`, when the second player
calls the bet `o` with probability `y`. -/
def optPay (o c j : ℕ) (y : ℚ) : ℚ :=
  if o = 0 then sgn c j else (1 - y) + y * ((1 + o) * sgn c j)

/-- The first player's net winnings, summed over the `n(n-1)` ordered deals. -/
def payoff (n b : ℕ) (σ γ : ℕ → ℕ → ℚ) : ℚ :=
  ∑ c ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
    if c = j then 0 else ∑ o ∈ range (b + 1), σ c o * optPay o c j (γ o j)

/-- A strategy of the first player: a probability distribution on `{0, …, b}` for each card. -/
def IsStrat1 (n b : ℕ) (σ : ℕ → ℕ → ℚ) : Prop :=
  ∀ c ∈ Icc 1 n, (∀ o ∈ range (b + 1), 0 ≤ σ c o) ∧ ∑ o ∈ range (b + 1), σ c o = 1

/-- A strategy of the second player: a calling probability for each bet and card. -/
def IsStrat2 (n b : ℕ) (γ : ℕ → ℕ → ℚ) : Prop :=
  ∀ s ∈ Icc 1 b, ∀ j ∈ Icc 1 n, 0 ≤ γ s j ∧ γ s j ≤ 1

/-- A pure strategy of the first player. -/
def IsPure1 (n b : ℕ) (σ : ℕ → ℕ → ℚ) : Prop :=
  ∀ c ∈ Icc 1 n, ∀ o ∈ range (b + 1), σ c o = 0 ∨ σ c o = 1

/-- A pure strategy of the second player. -/
def IsPure2 (n b : ℕ) (γ : ℕ → ℕ → ℚ) : Prop :=
  ∀ s ∈ Icc 1 b, ∀ j ∈ Icc 1 n, γ s j = 0 ∨ γ s j = 1

/-- An equilibrium: each strategy is a best reply to the other, against all mixed deviations. -/
def IsEquilibrium (n b : ℕ) (σ γ : ℕ → ℕ → ℚ) : Prop :=
  IsStrat1 n b σ ∧ IsStrat2 n b γ ∧
    (∀ σ', IsStrat1 n b σ' → payoff n b σ' γ ≤ payoff n b σ γ) ∧
    (∀ γ', IsStrat2 n b γ' → payoff n b σ γ ≤ payoff n b σ γ')

/-- The game has an equilibrium in pure strategies. -/
def HasPureEquilibrium (n b : ℕ) : Prop :=
  ∃ σ γ, IsPure1 n b σ ∧ IsPure2 n b γ ∧ IsEquilibrium n b σ γ

/-! ### The continuous equilibrium (Theorem 2) and `N_b` -/

/-- `1/u_b = 10/9 + 4 ∑_{s=1}^{b-1} 1/((s+2)²(s+3)²)`. -/
def uInv (b : ℕ) : ℚ := 10 / 9 + 4 * ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2)

/-- `u_b`. -/
def u (b : ℕ) : ℚ := 1 / uInv b

/-- `a = 1 - u_b`, the value `V_b` of the continuous game. -/
def aC (b : ℕ) : ℚ := 1 - u b
/-- `c = 1 - u_b/3`. -/
def cC (b : ℕ) : ℚ := 1 - u b / 3
/-- `t_s = 1 - 2u_b/(s+2)`. -/
def tC (b s : ℕ) : ℚ := 1 - 2 * u b / ((s : ℚ) + 2)
/-- `v_0 = c`, `v_s = 1 - 2u_b/((s+2)(s+3))` for `1 ≤ s < b`, `v_b = 1`. -/
def vC (b s : ℕ) : ℚ :=
  if s = 0 then cC b else if s < b then 1 - 2 * u b / (((s : ℚ) + 2) * ((s : ℚ) + 3)) else 1
/-- `w_s = v_s - v_{s-1}`. -/
def wC (b s : ℕ) : ℚ := vC b s - vC b (s - 1)
/-- `β_s = s w_s/(s+2)`. -/
def βC (b s : ℕ) : ℚ := s * wC b s / ((s : ℚ) + 2)

/-- The numbers `a`, `c`, `t_s`, `v_s`, `β_s` (`1 ≤ s ≤ b`) of Theorem 2. -/
def blockNums (b : ℕ) : List ℚ :=
  [aC b, cC b] ++ (List.range b).map (fun i => tC b (i + 1)) ++
    (List.range b).map (fun i => vC b (i + 1)) ++ (List.range b).map (fun i => βC b (i + 1))

/-- `N_b`: the least common multiple of the denominators of the numbers of `blockNums b`, that
is, the least positive whole number `N` such that `N x` is a whole number for each of them
(`Nb_dvd_iff`, `Nb_isLeast`). -/
def Nb (b : ℕ) : ℕ := (blockNums b).foldr (fun x l => Nat.lcm x.den l) 1

end Newman
