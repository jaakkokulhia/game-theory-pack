import KuhnLean.KNGaps.KuhnLemHis
import KuhnLean.KNGaps.KuhnLemHer
import KuhnLean.Kuhn.Second

/-!
# Kuhn poker: the optimal strategy `x°_n` that randomises with every card except `d₂`

The section "All optimal strategies" of *Kuhn Poker with n Cards and Any Bet Size*: the numbers `M`,
`T`, `r_M`, `r_H`, `r_L`, the strategy `x°_n` (`xo`) and the statement of the lemma about it
(`LemmaMixed`); the conditions of the theorem on all optimal strategies (`CondA`, `CondB`), the sets
of the optimal strategies as vectors (`Opt1`, `Opt2`) and the statements of the two parts of the
theorem (`Theorem24a`, `Theorem24b`). `d₁`, `d₂` are `Kuhn.d1`, `Kuhn.d2` in `K`, and `dc1`, `dc2`
as natural numbers (`KuhnLemHis`); `φ` and `ψ` are the fractional parts of `μ` and `ν`.
-/

namespace KNGaps.KuhnAll

open Kuhn KNGaps.KuhnLemHis Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- `M = d₂ - d₁ - 1`: the number of cards strictly between `d₁` and `d₂`. -/
def MM (n : ℕ) (β : K) : K := d2 n β - d1 n β - 1

/-- `T = n - d₂`: the number of cards above `d₂`. -/
def TT (n : ℕ) (β : K) : K := (n : K) - d2 n β

/-- `r_M = (2M - β) / (2 (1 + β) M)`. -/
def rM (n : ℕ) (β : K) : K := (2 * MM n β - β) / (2 * (1 + β) * MM n β)

/-- `r_H = 1 - (2M - β) / (2 (1 + β) T)`. -/
def rH (n : ℕ) (β : K) : K := 1 - (2 * MM n β - β) / (2 * (1 + β) * TT n β)

/-- `r_L = β T r_H / ((2 + β) d₁)`. -/
def rL (n : ℕ) (β : K) : K := β * TT n β * rH n β / ((2 + β) * d1 n β)

/-- The strategy `x°_n`: with each card up to `d₁`, bet with probability `r_L` and otherwise check
and fold; with each card between `d₁` and `d₂`, check and call with probability `r_M` and otherwise
check and fold; with card `d₂`, check and call; with each card above `d₂`, bet with probability
`r_H` and otherwise check and call. -/
def xo (n : ℕ) (β : K) : First K where
  bet c := if c ≤ dc1 n β then rL n β else if c ≤ dc2 n β then 0 else rH n β
  call c := if c ≤ dc1 n β then 0 else if c < dc2 n β then rM n β else if c = dc2 n β then 1
    else 1 - rH n β
  fold c := if c ≤ dc1 n β then 1 - rL n β else if c < dc2 n β then 1 - rM n β else 0

/-- The statement of the lemma on `x°_n` for `n` cards and the bet `β`: the probabilities lie strictly
between 0 and 1; `x°_n` and `y_n` are best replies to each other; and the signs of `z` and `w` against
`x°_n`. -/
def LemmaMixed (n : ℕ) (β : K) : Prop :=
  (0 < rL n β ∧ rL n β < rH n β ∧ rH n β < 1 ∧ 0 < rM n β ∧ rM n β < 1) ∧
  IsFirst n (xo n β) ∧
  (∀ x, IsFirst n x → payoff n β x (yn n β) ≤ payoff n β (xo n β) (yn n β)) ∧
  (∀ y, IsSecond n y → payoff n β (xo n β) (yn n β) ≤ payoff n β (xo n β) y) ∧
  (∀ d, 1 ≤ d → d ≤ dc1 n β → 0 < zz n β (xo n β) d) ∧
  (∀ d, dc1 n β < d → d ≤ dc2 n β → zz n β (xo n β) d = 0) ∧
  (∀ d, dc2 n β < d → d ≤ n → zz n β (xo n β) d < 0) ∧
  (∀ d, 1 ≤ d → d < dc1 n β → ww n β (xo n β) d < 0) ∧
  (∀ d, dc1 n β < d → d < dc2 n β → 0 < ww n β (xo n β) d) ∧
  (∀ d, dc2 n β < d → d ≤ n → ww n β (xo n β) d < 0) ∧
  ww n β (xo n β) (dc1 n β) = 0 ∧ ww n β (xo n β) (dc2 n β) = 0

/-! ## The theorem on all optimal strategies -/

/-- The first player's strategy as a vector: for the cards `1, …, n`, the probabilities of betting, of
checking and calling, and of checking and folding. -/
def vec1 (n : ℕ) (x : First ℝ) : Fin n → Fin 3 → ℝ := fun c =>
  ![x.bet (c + 1), x.call (c + 1), x.fold (c + 1)]

/-- The second player's strategy as a vector: for the cards `1, …, n`, the probabilities of calling a
bet and of betting after a check. -/
def vec2 (n : ℕ) (y : Second ℝ) : Fin n → Fin 2 → ℝ := fun d => ![y.call (d + 1), y.bet (d + 1)]

/-- The first player's optimal strategies, as vectors. -/
def Opt1 (n : ℕ) (β : ℝ) : Set (Fin n → Fin 3 → ℝ) := {v | ∃ x, OptX n β x ∧ v = vec1 n x}

/-- The second player's optimal strategies, as vectors. -/
def Opt2 (n : ℕ) (β : ℝ) : Set (Fin n → Fin 2 → ℝ) := {v | ∃ y, OptY n β y ∧ v = vec2 n y}

/-- `Γ(c)`: the sum of the second player's calling probabilities with the cards up to `c`. -/
noncomputable def Gam (y : Second ℝ) (c : ℕ) : ℝ := ∑ d ∈ Icc 1 c, y.call d

/-- The conditions of part (a) on a strategy of the second player. -/
structure CondA (n : ℕ) (β : ℝ) (y : Second ℝ) : Prop where
  bet : ∀ d, 1 ≤ d → d ≤ n → y.bet d = (yn n β).bet d
  low : ∀ d, 1 ≤ d → d ≤ dc1 n β → y.call d = 0
  high : ∀ d, dc2 n β < d → d ≤ n → y.call d = 1
  total : Gam y (dc2 n β) = mu n β + Int.fract (nu n β)
  d2 : Int.fract (nu n β) ≤ y.call (dc2 n β)
  mid : ∀ c, dc1 n β < c → c < dc2 n β →
    (2 + β) * Gam y c + β * Gam y (c - 1) ≤ 2 * ((c : ℝ) - 1 - mu n β)

/-- `b_L` and `b_H`: the first player's betting probabilities summed over the cards up to `d₁` and
over the cards above `d₂`. -/
noncomputable def bL (n : ℕ) (β : ℝ) (x : First ℝ) : ℝ := ∑ c ∈ Icc 1 (dc1 n β), x.bet c
noncomputable def bH (n : ℕ) (β : ℝ) (x : First ℝ) : ℝ := ∑ c ∈ Ioc (dc2 n β) n, x.bet c

/-- The conditions of part (b) on a strategy of the first player. -/
structure CondB (n : ℕ) (β : ℝ) (x : First ℝ) : Prop where
  low : ∀ c, 1 ≤ c → c < dc1 n β → x.call c = 0
  atd1 : Int.fract (mu n β) ≠ 0 → x.call (dc1 n β) = 0
  mid : ∀ c, dc1 n β < c → c < dc2 n β → x.bet c = 0
  atd2 : x.bet (dc2 n β) = 0
  atd2' : Int.fract (nu n β) ≠ 0 → x.fold (dc2 n β) = 0
  high : ∀ c, dc2 n β < c → c ≤ n → x.fold c = 0
  bets : β * bH n β x = (2 + β) * bL n β x
  w_low : ∀ d, 1 ≤ d → d < dc1 n β → ww n β x d ≤ 0
  w_mid : ∀ d, dc1 n β ≤ d → d ≤ dc2 n β → 0 ≤ ww n β x d
  w_high : ∀ d, dc2 n β < d → d ≤ n → ww n β x d ≤ 0
  w_d1 : 0 < Int.fract (mu n β) → ww n β x (dc1 n β) = 0
  w_d2 : 0 < Int.fract (nu n β) → ww n β x (dc2 n β) = 0

/-- `ε(0) = 1` and `ε(t) = -1` for `0 < t < 1`. -/
noncomputable def eps (t : ℝ) : ℤ := if t = 0 then 1 else -1

/-- The statement of part (a) for `n` cards and the bet `β`: the second player's optimal strategies,
and the dimension of the set of these strategies (of its affine hull). -/
def Theorem24a (n : ℕ) (β : ℝ) : Prop :=
  (∀ y, IsSecond n y → (OptY n β y ↔ CondA n β y)) ∧
  (Module.finrank ℝ (vectorSpan ℝ (Opt2 n β)) : ℤ) = (dc2 n β : ℤ) - dc1 n β - 1

/-- The statement of part (b) for `n` cards and the bet `β`. -/
def Theorem24b (n : ℕ) (β : ℝ) : Prop :=
  (∀ x, IsFirst n x → (OptX n β x ↔ CondB n β x)) ∧
  (Module.finrank ℝ (vectorSpan ℝ (Opt1 n β)) : ℤ) =
    (n : ℤ) - 2 + eps (Int.fract (mu n β)) + eps (Int.fract (nu n β))

end KNGaps.KuhnAll
