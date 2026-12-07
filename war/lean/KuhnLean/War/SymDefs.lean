import Mathlib

/-!
# The finite war of attrition Γ(V, x, α): the model of Section `sec:model`

Definitions for the files `SymLemmas`, `SymThm` and `SymCor`, which verify Section `sec:sym` of
*Equilibria of the Finite War of Attrition*.

* Times are natural numbers, and `X = {0, …, x}` is `Finset.range (x + 1)`.
* `u V α t s`: the payoff `u(t, s)` of a player who quits at `t` against `s` (eq. `eq:u`).
* `k V α = ⌊αV⌋` and `f V α = αV - k`. The floor is taken in `ℕ` (`Nat.floor`); for `αV ≥ 0`,
  which holds under the standing hypotheses `V > 0`, `α ≥ 0`, it is the integer part of `αV`.
* A mixed strategy is a function `q : ℕ → ℝ` with `q t ≥ 0`, `∑_{t ≤ x} q t = 1` and `q t = 0` for
  `t > x` (`IsMixed x q`): the probability vector `(q_0, …, q_x)`, extended by zero beyond `x`, so
  that a mixed strategy is determined by its values on `X`.
* `Q x q t = ∑_{t ≤ s ≤ x} q s`: the tail `Q_t`; `Q x q 0 = 1` and `Q x q (x + 1) = 0` for a mixed
  strategy.
* `U V α x q t = ∑_{s ≤ x} q s u(t, s)`: the payoff `U_q(t)` of the time `t` against `q`.
* `bil V α x y z = ∑_{t, s ≤ x} y t u(t, s) z s`: the number `yᵀ A z`, where `A` is the matrix with
  entries `u(t, s)`, `t, s ∈ X`.
* `pay₁ V α x q₁ q₂` and `pay₂ V α x q₁ q₂`: the expected payoffs of players 1 and 2 when they use
  `q₁` and `q₂`; player 2 receives `u(s, t)` when it quits at `s` and player 1 at `t`.
* `IsEquilibrium V α x p₁ p₂`: `(p₁, p₂)` is a Nash equilibrium in mixed strategies (each strategy
  is a best reply to the other against every mixed strategy); `IsSymEq V α x p`: `(p, p)` is an
  equilibrium. `isSymEq_iff`: it suffices to compare with the pure strategies.
* `IsBestReply V α x q t`: the time `t ∈ X` yields at least as much against `q` as every time in `X`.
* The numbers of Theorem `thm:sym`(b): `m V α x = x - 1 - k`, `rlow V α = r̲`, the map `φ V α`, the
  numbers `r V α x t = r_t` of the recursion `eq:rec`, and the strategy `pSym V α x` of the theorem
  (in case (a) the pure strategy `x`).
-/

noncomputable section

namespace War.SymDefs

open Finset

/-! ### The game -/

/-- The payoff `u(t, s)` of a player who quits at `t` when the other quits at `s` (eq. `eq:u`):
`V - s` if `t > s`, `αV - t` if `t = s`, `-t` if `t < s`. -/
def u (V α : ℝ) (t s : ℕ) : ℝ :=
  if s < t then V - s else if t = s then α * V - t else -(t : ℝ)

/-- `k = ⌊αV⌋`. -/
def k (V α : ℝ) : ℕ := ⌊α * V⌋₊

/-- `f = αV - k`, the fractional part of `αV`. -/
def f (V α : ℝ) : ℝ := α * V - k V α

/-- A mixed strategy: a probability vector `(q_0, …, q_x)` over `X = {0, …, x}`, extended by zero
beyond `x`. -/
def IsMixed (x : ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ q t) ∧ (∀ t, x < t → q t = 0) ∧ ∑ t ∈ range (x + 1), q t = 1

/-- The tail `Q_t = ∑_{s ≥ t} q_s` (the sum over `s ∈ X`). -/
def Q (x : ℕ) (q : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Ico t (x + 1), q s

/-- `U_q(t) = ∑_{s=0}^x q_s u(t, s)`, the payoff of the time `t` against `q`. -/
def U (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ range (x + 1), q s * u V α t s

/-- `yᵀ A z`, where `A` is the matrix with entries `u(t, s)`, `t, s ∈ X`. -/
def bil (V α : ℝ) (x : ℕ) (y z : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), y t * u V α t s * z s

/-- The expected payoff of player 1 when player 1 uses `q₁` and player 2 uses `q₂`. -/
def pay₁ (V α : ℝ) (x : ℕ) (q₁ q₂ : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), q₁ t * q₂ s * u V α t s

/-- The expected payoff of player 2 when player 1 uses `q₁` and player 2 uses `q₂`: player 2
receives `u(s, t)` when it quits at `s` and player 1 quits at `t`. -/
def pay₂ (V α : ℝ) (x : ℕ) (q₁ q₂ : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), q₁ t * q₂ s * u V α s t

/-- `(p₁, p₂)` is a Nash equilibrium of Γ(V, x, α) in mixed strategies: each strategy is a best
reply to the other against every mixed strategy. -/
def IsEquilibrium (V α : ℝ) (x : ℕ) (p₁ p₂ : ℕ → ℝ) : Prop :=
  IsMixed x p₁ ∧ IsMixed x p₂ ∧
    (∀ q, IsMixed x q → pay₁ V α x q p₂ ≤ pay₁ V α x p₁ p₂) ∧
    (∀ q, IsMixed x q → pay₂ V α x p₁ q ≤ pay₂ V α x p₁ p₂)

/-- `(p, p)` is a symmetric equilibrium. -/
def IsSymEq (V α : ℝ) (x : ℕ) (p : ℕ → ℝ) : Prop := IsEquilibrium V α x p p

/-- The time `t ∈ X` is a best reply against `q`: no time in `X` yields more against `q`. -/
def IsBestReply (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) (t : ℕ) : Prop :=
  t ≤ x ∧ ∀ s ≤ x, U V α x q s ≤ U V α x q t

/-- The pure strategy `t`: probability 1 on the time `t`. -/
def pureAt (t : ℕ) : ℕ → ℝ := fun s => if s = t then 1 else 0

/-! ### The numbers of Theorem `thm:sym` -/

/-- `m = x - 1 - k`, the last time of the support below the horizon when `αV < x`. -/
def m (V α : ℝ) (x : ℕ) : ℕ := x - 1 - k V α

/-- `r̲ = (1-α)V / ((1-α)V + 1)`. -/
def rlow (V α : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V + 1)

/-- The map `φ(r) = (1-α)V / ((1-2α)V + 1 + αVr)` of the recursion `eq:rec`. -/
def φ (V α r : ℝ) : ℝ := (1 - α) * V / ((1 - 2 * α) * V + 1 + α * V * r)

/-- The recursion `eq:rec` counted from its start: `rBack V α n = r_{m-n}`, with
`r_m = (1-α)V / ((1-α)V + 1 - f)` and `r_t = φ(r_{t+1})`. -/
def rBack (V α : ℝ) : ℕ → ℝ
  | 0 => (1 - α) * V / ((1 - α) * V + 1 - f V α)
  | n + 1 => φ V α (rBack V α n)

/-- The number `r_t` of the recursion `eq:rec`, for `t ≤ m`. -/
def r (V α : ℝ) (x t : ℕ) : ℝ := rBack V α (m V α x - t)

/-- The symmetric equilibrium of Theorem `thm:sym`: the pure strategy `x` if `αV ≥ x`; otherwise
`p_t = (1 - r_t) r_0 ⋯ r_{t-1}` for `t ≤ m`, `p_t = 0` for `m < t < x`, `p_x = r_0 ⋯ r_m`. -/
def pSym (V α : ℝ) (x : ℕ) (t : ℕ) : ℝ :=
  if (x : ℝ) ≤ α * V then (if t = x then 1 else 0)
  else if t ≤ m V α x then (1 - r V α x t) * ∏ i ∈ range t, r V α x i
  else if t = x then ∏ i ∈ range (m V α x + 1), r V α x i
  else 0

/-! ### Elementary facts -/

theorem k_le {V α : ℝ} (hαV : 0 ≤ α * V) : (k V α : ℝ) ≤ α * V := Nat.floor_le hαV

theorem lt_k_add_one (V α : ℝ) : α * V < k V α + 1 := Nat.lt_floor_add_one _

theorem f_nonneg {V α : ℝ} (hαV : 0 ≤ α * V) : 0 ≤ f V α := by
  unfold f; linarith [k_le hαV]

theorem f_lt_one (V α : ℝ) : f V α < 1 := by
  unfold f; linarith [lt_k_add_one V α]

theorem αV_eq (V α : ℝ) : α * V = k V α + f V α := by
  unfold f; ring

theorem mem_range_of_le {x t : ℕ} (ht : t ≤ x) : t ∈ range (x + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le ht)

theorem le_of_mem_range {x t : ℕ} (ht : t ∈ range (x + 1)) : t ≤ x :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)

/-- The expected payoff of player 2 is that of player 1 with the roles exchanged. -/
theorem pay₂_eq (V α : ℝ) (x : ℕ) (q₁ q₂ : ℕ → ℝ) : pay₂ V α x q₁ q₂ = pay₁ V α x q₂ q₁ := by
  unfold pay₂ pay₁
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

theorem pay₁_eq_sum_U (V α : ℝ) (x : ℕ) (q₁ q₂ : ℕ → ℝ) :
    pay₁ V α x q₁ q₂ = ∑ t ∈ range (x + 1), q₁ t * U V α x q₂ t := by
  unfold pay₁ U
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem bil_eq_pay₁ (V α : ℝ) (x : ℕ) (y z : ℕ → ℝ) : bil V α x y z = pay₁ V α x y z := by
  unfold bil pay₁
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

theorem isMixed_pure {x t : ℕ} (ht : t ≤ x) : IsMixed x (pureAt t) := by
  refine ⟨fun s => ?_, fun s hs => ?_, ?_⟩
  · unfold pureAt; split_ifs <;> norm_num
  · unfold pureAt; rw [ite_eq_right (by omega)]
  · unfold pureAt
    rw [Finset.sum_ite_eq', ite_eq_left (mem_range_of_le ht)]

theorem pay₁_pure (V α : ℝ) {x t : ℕ} (ht : t ≤ x) (q : ℕ → ℝ) :
    pay₁ V α x (pureAt t) q = U V α x q t := by
  rw [pay₁_eq_sum_U]
  unfold pureAt
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_range_of_le ht)]

theorem pay₁_le_of_U_le {V α : ℝ} {x : ℕ} {q p : ℕ → ℝ} {c : ℝ} (hq : IsMixed x q)
    (h : ∀ t ≤ x, U V α x p t ≤ c) : pay₁ V α x q p ≤ c := by
  rw [pay₁_eq_sum_U]
  calc ∑ t ∈ range (x + 1), q t * U V α x p t ≤ ∑ t ∈ range (x + 1), q t * c :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (h t (le_of_mem_range ht)) (hq.1 t)
    _ = c := by rw [← Finset.sum_mul, hq.2.2, one_mul]

/-- `(p, p)` is an equilibrium if and only if `p` is a mixed strategy and no pure strategy does
better against `p` than `p` itself. -/
theorem isSymEq_iff {V α : ℝ} {x : ℕ} {p : ℕ → ℝ} :
    IsSymEq V α x p ↔ IsMixed x p ∧ ∀ t ≤ x, U V α x p t ≤ pay₁ V α x p p := by
  constructor
  · rintro ⟨hp, -, h1, -⟩
    refine ⟨hp, fun t ht => ?_⟩
    have := h1 (pureAt t) (isMixed_pure ht)
    rwa [pay₁_pure V α ht] at this
  · rintro ⟨hp, h⟩
    refine ⟨hp, hp, fun q hq => pay₁_le_of_U_le hq h, fun q hq => ?_⟩
    rw [pay₂_eq, pay₂_eq]
    exact pay₁_le_of_U_le hq h

/-- The payoff of `(p, p)` for player 2 is that for player 1. -/
theorem pay₂_self (V α : ℝ) (x : ℕ) (p : ℕ → ℝ) : pay₂ V α x p p = pay₁ V α x p p :=
  pay₂_eq V α x p p

/-- Against an equilibrium strategy `p`, the best replies are the times that yield the
equilibrium payoff. -/
theorem isBestReply_iff {V α : ℝ} {x : ℕ} {p : ℕ → ℝ} (hp : IsSymEq V α x p) {t : ℕ}
    (ht : t ≤ x) : IsBestReply V α x p t ↔ U V α x p t = pay₁ V α x p p := by
  have hle := (isSymEq_iff.mp hp).2
  have hmix := (isSymEq_iff.mp hp).1
  constructor
  · rintro ⟨-, h⟩
    refine le_antisymm (hle t ht) ?_
    rw [pay₁_eq_sum_U]
    calc ∑ s ∈ range (x + 1), p s * U V α x p s ≤ ∑ s ∈ range (x + 1), p s * U V α x p t :=
          Finset.sum_le_sum fun s hs =>
            mul_le_mul_of_nonneg_left (h s (le_of_mem_range hs)) (hmix.1 s)
      _ = U V α x p t := by rw [← Finset.sum_mul, hmix.2.2, one_mul]
  · intro h
    exact ⟨ht, fun s hs => h ▸ hle s hs⟩

end War.SymDefs
