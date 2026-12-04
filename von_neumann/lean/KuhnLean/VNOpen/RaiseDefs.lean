import KuhnLean.VNOpen.HandGame

/-!
# Alternating bids with any number of raises: the game, the cut points and the strategies

Chapters "Alternating bids with any number of raises" and "Finitely many hands with raises" of the
paper. Each player puts `1` into the pot. Let `1 = s₀ < s₁ < ⋯ < s_K` be the stakes. The first player
checks (the higher hand wins `s₀`) or makes the first bet, which raises the first player's stake to
`s₁`. A player facing the `ℓ`th bet, whose stake is then `s_{ℓ-1}` while the bettor's is `s_ℓ`,
folds and loses `s_{ℓ-1}`, or calls, and the higher hand wins `s_ℓ`, or, if `ℓ < K`, makes the
`(ℓ+1)`th bet. The first player makes the bets with odd numbers, the second those with even numbers.

**Plans.** A player's plan says at which bet the player stops, and how. The first player faces the
bets with even numbers; the start of the play counts as the bet with number `0`, and calling it is
the check. The plan `(i, c)` makes every bet with a number below `i` and, facing the `i`th bet, calls
if `c = true` and folds if `c = false`; `i = 0` is the check, and `i = K + 1` means that the player
makes every bet and has no decision left. The second player's plans are the same with odd numbers.
When the plans `(i, c)` and `(j, e)` meet, the play ends at the bet `min i j` (`i ≠ j`, as `i` is even
and `j` is odd), with the decision of the player who stops there: `foldN`, `stakeN`, `game`.

**Cut points** of the theorem: `d`, `sig`, `a`, `g` (a finite continued fraction), `V`, `t`, `β`, `c`.
`V 0` is set to `1 - β 1`, so that `t 0 = β 1`, as in the characterisation of all optimal strategies.

**Strategies** by cut points `A`, `Y`, `C`, `T` (in any linear order): the first player bets below
`A`, checks from `A` to `T 1` and bets from `T 1` on; a player facing the `ℓ`th bet folds below
`Y (ℓ+1)`, bets (bluffs) from `Y (ℓ+1)` to `C ℓ`, calls from `C ℓ` to `T (ℓ+1)` and bets from
`T (ℓ+1)` on; facing the `K`th bet, calls from `Y (K+1)` on. A bluff is followed by a fold: this is
part of the plan `(ℓ + 2, false)`. Since the player's own bluffs lie below `Y (ℓ+1)` in the games
considered, this agrees with the rule "folds with the own bluffs".
-/

open Finset

noncomputable section

namespace VNOpen.Raise

/-- The stakes `1 = s₀ < s₁ < ⋯ < s_K` of a game with `K ≥ 1` bets. -/
structure Stakes (K : ℕ) (s : ℕ → ℝ) : Prop where
  one_le : 1 ≤ K
  zero : s 0 = 1
  lt : ∀ ℓ < K, s ℓ < s (ℓ + 1)

/-! ## Plans and payments -/

/-- The first player's plans: `(i, c)` with `i` even; `i = 0` is the check. -/
abbrev Plan1 (K : ℕ) := {p : Fin (K + 2) × Bool // Even p.1.val ∧ (p.1.val = 0 → p.2 = true)}

/-- The second player's plans: `(j, e)` with `j` odd. -/
abbrev Plan2 (K : ℕ) := {p : Fin (K + 2) × Bool // Odd p.1.val}

/-- The payment to the first player when the plans `(i, c)` and `(j, e)` end with a fold, and `0` when
they end in a showdown. -/
def foldN (s : ℕ → ℝ) (i : ℕ) (c : Bool) (j : ℕ) (e : Bool) : ℝ :=
  if i < j then (if c then 0 else -s (i - 1)) else (if e then 0 else s (j - 1))

/-- The stake of the showdown in which the plans `(i, c)` and `(j, e)` end, or `0`. -/
def stakeN (s : ℕ → ℝ) (i : ℕ) (c : Bool) (j : ℕ) (e : Bool) : ℝ :=
  if i < j then (if c then s i else 0) else (if e then s j else 0)

/-- The game with `K` bets and the stakes `s`. -/
def game (K : ℕ) (s : ℕ → ℝ) : HandGame (Plan1 K) (Plan2 K) where
  fold p q := foldN s p.1.1 p.1.2 q.1.1 q.1.2
  stake p q := stakeN s p.1.1 p.1.2 q.1.1 q.1.2

/-! ## The cut points -/

section cuts

variable (s : ℕ → ℝ)

/-- `d_ℓ = s_ℓ - s_{ℓ-1}`. -/
def d (ℓ : ℕ) : ℝ := s ℓ - s (ℓ - 1)

/-- `σ_ℓ = s_{ℓ-1} + s_ℓ`. -/
def sig (ℓ : ℕ) : ℝ := s (ℓ - 1) + s ℓ

/-- `a_ℓ = s_ℓ² d_{ℓ+1} / (d_ℓ σ_{ℓ+1}²)`. -/
def a (ℓ : ℕ) : ℝ := s ℓ ^ 2 * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1) ^ 2)

/-- The continued fraction `a_ℓ / (1 + a_{ℓ+1} / (1 + ⋯))` with `m` terms. -/
def gf : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, ℓ => a s ℓ / (1 + gf m (ℓ + 1))

variable (K : ℕ)

/-- `g_ℓ` in the game with `K` bets: `g_K = 0` and `g_ℓ = a_ℓ / (1 + g_{ℓ+1})`. -/
def g (ℓ : ℕ) : ℝ := gf s (K - ℓ) ℓ

/-- `V_1 = σ_1 / (σ_1² (1 + g_1) + d_1)`. -/
def V1 : ℝ := sig s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1)

/-- `V_ℓ` for `ℓ ≥ 1`, with `V_{ℓ+1} = g_ℓ d_ℓ σ_{ℓ+1} V_ℓ / (s_ℓ d_{ℓ+1})`; `V_0 = 1 - β_1`. -/
def V : ℕ → ℝ
  | 0 => 1 - d s 1 * V1 s K / sig s 1
  | 1 => V1 s K
  | ℓ + 2 => g s K (ℓ + 1) * d s (ℓ + 1) * sig s (ℓ + 2) / (s (ℓ + 1) * d s (ℓ + 2)) * V (ℓ + 1)

/-- `t_ℓ = 1 - V_ℓ`; `t_0 = β_1`. -/
def t (ℓ : ℕ) : ℝ := 1 - V s K ℓ

/-- `β_ℓ = d_ℓ V_ℓ / σ_ℓ`. -/
def β (ℓ : ℕ) : ℝ := d s ℓ * V s K ℓ / sig s ℓ

/-- `c_1 = (d_1 + 2 β_1) / σ_1 + β_2`, and for `ℓ ≥ 2`
`c_ℓ = t_{ℓ-1} - β_{ℓ-1} + 2 s_{ℓ-1} (d_{ℓ-1} + d_ℓ) V_{ℓ-1} / (σ_{ℓ-1} σ_ℓ) + β_{ℓ+1}`. -/
def c (ℓ : ℕ) : ℝ :=
  if ℓ = 1 then (d s 1 + 2 * β s K 1) / sig s 1 + β s K 2
  else t s K (ℓ - 1) - β s K (ℓ - 1) +
    2 * s (ℓ - 1) * (d s (ℓ - 1) + d s ℓ) / (sig s (ℓ - 1) * sig s ℓ) * V s K (ℓ - 1) +
      β s K (ℓ + 1)

end cuts

/-! ## Strategies by cut points -/

section strategies

variable {α : Type*} [LinearOrder α]

/-- What a player does who faces the `ℓ`th bet with the hand `z` (with `f` steps of recursion): the
bet at which the player stops, and whether by a call. -/
def resp (K : ℕ) (Y C T : ℕ → α) : ℕ → ℕ → α → ℕ × Bool
  | 0, ℓ, _ => (ℓ, false)
  | f + 1, ℓ, z =>
    if K < ℓ then (ℓ, false)
    else if z < Y (ℓ + 1) then (ℓ, false)
    else if ℓ < K ∧ z < C ℓ then (ℓ + 2, false)
    else if ℓ = K ∨ z < T (ℓ + 1) then (ℓ, true)
    else resp K Y C T f (ℓ + 2) z

/-- The first player's plan with the hand `x`. -/
def plan1N (K : ℕ) (A : α) (Y C T : ℕ → α) (x : α) : ℕ × Bool :=
  if x < A then (2, false) else if x < T 1 then (0, true) else resp K Y C T (K + 1) 2 x

/-- The second player's plan with the hand `y`. -/
def plan2N (K : ℕ) (Y C T : ℕ → α) (y : α) : ℕ × Bool := resp K Y C T (K + 1) 1 y

/-- A pair `(i, c)` as a plan of the first player (the check if it is not one). -/
def toPlan1 (K : ℕ) (p : ℕ × Bool) : Plan1 K :=
  if h : p.1 < K + 2 ∧ Even p.1 ∧ (p.1 = 0 → p.2 = true) then ⟨(⟨p.1, h.1⟩, p.2), h.2⟩
  else ⟨(⟨0, by omega⟩, true), by simp⟩

/-- A pair `(j, e)` as a plan of the second player (a fold to the first bet if it is not one). -/
def toPlan2 (K : ℕ) (p : ℕ × Bool) : Plan2 K :=
  if h : p.1 < K + 2 ∧ Odd p.1 then ⟨(⟨p.1, h.1⟩, p.2), h.2⟩
  else ⟨(⟨1, by omega⟩, false), by simp⟩

/-- The first player's pure strategy with the cut points `A`, `Y`, `C`, `T`. -/
def strat1 (K : ℕ) (A : α) (Y C T : ℕ → α) (x : α) : Plan1 K := toPlan1 K (plan1N K A Y C T x)

/-- The second player's pure strategy with the cut points `Y`, `C`, `T`. -/
def strat2 (K : ℕ) (Y C T : ℕ → α) (y : α) : Plan2 K := toPlan2 K (plan2N K Y C T y)

lemma resp_parity (K : ℕ) (Y C T : ℕ → α) (f ℓ : ℕ) (z : α) :
    (resp K Y C T f ℓ z).1 % 2 = ℓ % 2 := by
  induction f generalizing ℓ with
  | zero => rfl
  | succ f ih =>
    unfold resp
    split_ifs
    · rfl
    · rfl
    · simp
    · rfl
    · rw [ih]; omega

lemma resp_le (K : ℕ) (Y C T : ℕ → α) (f ℓ : ℕ) (z : α) (h : ℓ ≤ K + 1) :
    (resp K Y C T f ℓ z).1 ≤ K + 1 := by
  induction f generalizing ℓ with
  | zero => exact h
  | succ f ih =>
    unfold resp
    split_ifs with h1 h2 h3 h4
    · exact h
    · exact h
    · simp only; omega
    · exact h
    · exact ih _ (by push Not at h4; omega)

lemma le_resp (K : ℕ) (Y C T : ℕ → α) (f ℓ : ℕ) (z : α) : ℓ ≤ (resp K Y C T f ℓ z).1 := by
  induction f generalizing ℓ with
  | zero => exact le_rfl
  | succ f ih =>
    unfold resp
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · simp
    · exact le_rfl
    · exact (by omega : ℓ ≤ ℓ + 2).trans (ih _)

lemma plan1N_legal {K : ℕ} (hK : 1 ≤ K) (A : α) (Y C T : ℕ → α) (x : α) :
    (plan1N K A Y C T x).1 < K + 2 ∧ Even (plan1N K A Y C T x).1 ∧
      ((plan1N K A Y C T x).1 = 0 → (plan1N K A Y C T x).2 = true) := by
  unfold plan1N
  split_ifs
  · exact ⟨by simp only; omega, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp⟩
  · have h1 := resp_parity K Y C T (K + 1) 2 x
    have h2 := resp_le K Y C T (K + 1) 2 x (by omega)
    have h3 := le_resp K Y C T (K + 1) 2 x
    refine ⟨by omega, Nat.even_iff.2 (by omega), fun h => by omega⟩

lemma plan2N_legal (K : ℕ) (Y C T : ℕ → α) (y : α) :
    (plan2N K Y C T y).1 < K + 2 ∧ Odd (plan2N K Y C T y).1 := by
  unfold plan2N
  have h1 := resp_parity K Y C T (K + 1) 1 y
  have h2 := resp_le K Y C T (K + 1) 1 y (by omega)
  exact ⟨by omega, Nat.odd_iff.2 (by omega)⟩

lemma strat1_val {K : ℕ} (hK : 1 ≤ K) (A : α) (Y C T : ℕ → α) (x : α) :
    ((strat1 K A Y C T x).1.1.val, (strat1 K A Y C T x).1.2) = plan1N K A Y C T x := by
  unfold strat1 toPlan1
  rw [dite_eq_left (plan1N_legal hK A Y C T x)]

lemma strat2_val (K : ℕ) (Y C T : ℕ → α) (y : α) :
    ((strat2 K Y C T y).1.1.val, (strat2 K Y C T y).1.2) = plan2N K Y C T y := by
  unfold strat2 toPlan2
  rw [dite_eq_left (plan2N_legal K Y C T y)]

end strategies

/-! ## The strategies of the theorem -/

section theorem_strategies

variable (s : ℕ → ℝ) (K : ℕ)

/-- `Y_{ℓ+1} = c_ℓ - β_{ℓ+1}`: the lowest hand that bluffs when facing the `ℓ`th bet. -/
def y (m : ℕ) : ℝ := c s K (m - 1) - β s K m

/-- The first player's strategy of the theorem, for hands in `[0, 1]`. -/
def strat1C : ℝ → Plan1 K := strat1 K (β s K 1) (y s K) (c s K) (t s K)

/-- The second player's strategy of the theorem, for hands in `[0, 1]`. -/
def strat2C : ℝ → Plan2 K := strat2 K (y s K) (c s K) (t s K)

/-- The statement of the theorem on alternating bids with any number of raises: the order of the cut
points, the equilibrium in pure strategies, and the value. -/
def RaiseStatement : Prop :=
  (0 < β s K 1 ∧ β s K 1 < c s K 1 - β s K 2) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → c s K ℓ < t s K ℓ) ∧
  (∀ ℓ, 1 ≤ ℓ → ℓ < K → t s K ℓ < c s K (ℓ + 1)) ∧ t s K K < 1 ∧
  (game K s).IsEqC (pureS (strat1C s K)) (pureS (strat2C s K)) ∧
  (game K s).payC (pureS (strat1C s K)) (pureS (strat2C s K)) = β s K 1 ∧
  β s K 1 = d s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1)

end theorem_strategies

/-! ## Finitely many hands: cut points and conditions -/

section finite

variable (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ)

/-- The order `A < Y_2 < C_1 < T_1 < Y_3 < C_2 < T_2 < ⋯ < Y_K < C_{K-1} < T_{K-1} < C_K < T_K < n`, with
the conventions `Y_{K+1} = C_K` and `T_{K+1} = n`. -/
structure Order : Prop where
  A_lt : A < Y 2
  T_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < K → T ℓ < Y (ℓ + 2)
  Y_lt : ∀ ℓ, 1 ≤ ℓ → ℓ < K → Y (ℓ + 1) < C ℓ
  Y_last : Y (K + 1) = C K
  C_lt : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → C ℓ < T ℓ
  T_lt_n : T K < n
  T_last : T (K + 1) = n

/-- `b_1 = A` and `b_ℓ = C_{ℓ-1} - Y_ℓ`: the number of hands with which the `ℓ`th bet is made as a
bluff. -/
def bF (ℓ : ℕ) : ℝ := if ℓ = 1 then (A : ℝ) else (C (ℓ - 1) : ℝ) - Y ℓ

/-- `v_ℓ = n - T_ℓ`: the number of hands with which the `ℓ`th bet is made for value. -/
def vF (ℓ : ℕ) : ℝ := (n : ℝ) - T ℓ

/-- `f_ℓ = b_{ℓ-1} + Y_{ℓ+1} - T_{ℓ-1}` (`ℓ ≥ 2`): the number of hands that fold to the `ℓ`th bet. -/
def fF (ℓ : ℕ) : ℝ := bF A Y C (ℓ - 1) + Y (ℓ + 1) - T (ℓ - 1)

/-- `T_0 = (σ_1 Y_2 - d_1 n) / 2`. -/
def T0 : ℝ := (sig s 1 * Y 2 - d s 1 * n) / 2

/-- `T_ℓ` as a real number, with `T_0` in the place of `ℓ = 0`. -/
def TR (ℓ : ℕ) : ℝ := if ℓ = 0 then T0 n s Y else (T ℓ : ℝ)

/-- `ζ_ℓ = (s_ℓ C_ℓ - s_{ℓ-1} T_{ℓ-1}) / d_ℓ`. -/
def zeta (ℓ : ℕ) : ℝ := (s ℓ * C ℓ - s (ℓ - 1) * TR n s Y T (ℓ - 1)) / d s ℓ

/-- The conditions common to hands dealt with and without replacement: the equations
`σ_ℓ b_ℓ = d_ℓ v_ℓ` (`1 ≤ ℓ ≤ K`) and `σ_ℓ f_ℓ = (s_ℓ - s_{ℓ-2}) (b_{ℓ-1} + v_{ℓ-1})` (`2 ≤ ℓ ≤ K`), and the
inequalities `|T_ℓ - ζ_ℓ| ≤ 1/2` (`1 ≤ ℓ ≤ K`). -/
structure Cond : Prop where
  eq1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ
  eq2 : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K →
    sig s ℓ * fF A Y C T ℓ = (s ℓ - s (ℓ - 2)) * (bF A Y C (ℓ - 1) + vF n T (ℓ - 1))
  le : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |(T ℓ : ℝ) - zeta n s Y C T ℓ| ≤ 1 / 2

/-- The first player's total over the `n²` deals with replacement in the theorem:
`A (n - A + T_0) + ∑_ℓ (-1)^{ℓ+1} d_ℓ v_ℓ (T_ℓ - ζ_ℓ)`. -/
def totalR : ℝ := A * (n - A + T0 n s Y) +
  ∑ ℓ ∈ Icc 1 K, (-1) ^ (ℓ + 1) * d s ℓ * vF n T ℓ * (T ℓ - zeta n s Y C T ℓ)

/-- The strategies with these cut points, for the hands `0, …, n - 1`. -/
def strat1F : ℕ → Plan1 K := strat1 K A Y C T

def strat2F : ℕ → Plan2 K := strat2 K Y C T

/-- The statement of the theorem on finitely many hands, for given cut points in the order `Order`:
when the strategies form an equilibrium with replacement and on a deck dealt without replacement,
and the first player's totals. -/
def FiniteStatement : Prop :=
  ((game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ |T0 n s Y - A| ≤ 1 / 2) ∧
  ((game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ (A : ℝ) ≤ T0 n s Y ∧ T0 n s Y ≤ A + 1) ∧
  ((game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T) ∧
  ((game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T - A)

end finite

/-! ## The realisation of a strategy: bets and calls -/

section weights

variable {K : ℕ}

/-- The probability with which the first player makes the `ℓ`th bet (`ℓ` odd) with the hand `x`, as far as
the play depends on the first player. -/
def bet1 (ξ : ℝ → Plan1 K → ℝ) (ℓ : ℕ) (x : ℝ) : ℝ := ∑ p, if ℓ < p.1.1.val then ξ x p else 0

/-- The probability with which the first player reaches and calls the `ℓ`th bet (`ℓ` even; the check
for `ℓ = 0`) with the hand `x`. -/
def call1 (ξ : ℝ → Plan1 K → ℝ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ p, if p.1.1.val = ℓ ∧ p.1.2 = true then ξ x p else 0

/-- The probability with which the second player makes the `ℓ`th bet (`ℓ` even) with the hand `y`. -/
def bet2 (η : ℝ → Plan2 K → ℝ) (ℓ : ℕ) (y : ℝ) : ℝ := ∑ q, if ℓ < q.1.1.val then η y q else 0

/-- The probability with which the second player reaches and calls the `ℓ`th bet (`ℓ` odd). -/
def call2 (η : ℝ → Plan2 K → ℝ) (ℓ : ℕ) (y : ℝ) : ℝ :=
  ∑ q, if q.1.1.val = ℓ ∧ q.1.2 = true then η y q else 0

end weights

end VNOpen.Raise
