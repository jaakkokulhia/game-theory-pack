import Mathlib

/-!
# Part I: the first-price auction with three bidders — the model and Lemma 1

Three bidders have values in `X = {0, …, x}`, independent and uniform, and bid in `X`; `S = x + 1`.
`X` is modelled as `Fin (x + 1)`, and a bidding function is a map `β : Fin (x + 1) → Fin (x + 1)`.
The highest bid wins and its bidder pays it; if `m` bidders submit the highest bid, each of them
wins with probability `1/m` (`winProb`). A bidder with value `v` who wins at the bid `b` receives
`v - b`, one who loses receives `0` (`payoff`, in expectation over the tie lottery).

The expected payoff `expPayoff β v b` of a bidder with value `v` who bids `b` while the two rivals
bid according to `β` is the exact rational
`(∑ over the S² value profiles (u₁, u₂) of the rivals of payoff v b (β u₁) (β u₂)) / S²`.

The counts of Section 2 of the paper are `cnt β b = c(b)`, `below β b = L(b)` and
`atMost β b = H(b)`; `Q β b = L(b)² + L(b) H(b) + H(b)²` and `U β v b = (v - b) Q(b)` (an integer).

* `winProbability_eq`, `expPayoff_eq` (Lemma 1, `fp:lem:win`): the bid `b` wins with probability
  `Q(b)/(3S²)`, and the expected payoff is `U(v,b)/(3S²)`.
* `isSymEq_iff`, `isStrictSymEq_iff`: (strict) symmetric pure equilibria in terms of `U`.
-/

namespace Auctions.FirstPrice

open Finset

/-- The probability that the bid `b` wins against the two rival bids `r₁`, `r₂`: the highest bid
wins, and if `m` bidders submit the highest bid, each of them wins with probability `1/m`. -/
def winProb (b r₁ r₂ : ℕ) : ℚ :=
  if r₁ ≤ b ∧ r₂ ≤ b then 1 / (1 + (if r₁ = b then 1 else 0) + (if r₂ = b then 1 else 0)) else 0

/-- The payoff of a bidder with value `v` who bids `b` against the rival bids `r₁`, `r₂`, in
expectation over the tie lottery: `v - b` if it wins, `0` if it loses. -/
def payoff (v b r₁ r₂ : ℕ) : ℚ := ((v : ℚ) - b) * winProb b r₁ r₂

variable {x : ℕ}

/-- The probability that the bid `b` wins when the two other bidders bid according to `β`:
the average over the `S²` value profiles of the rivals. -/
def winProbability (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℚ :=
  (∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), winProb b (β u₁) (β u₂)) / ((x : ℚ) + 1) ^ 2

/-- The expected payoff of a bidder with value `v` who bids `b` when the two other bidders bid
according to `β`: the average over the `S²` value profiles of the rivals. -/
def expPayoff (β : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℚ :=
  (∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), payoff v b (β u₁) (β u₂)) / ((x : ℚ) + 1) ^ 2

/-- `c(b)`: the number of values that bid `b`. -/
def cnt (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ := (univ.filter fun u => (β u : ℕ) = b).card

/-- `L(b)`: the number of values that bid below `b`. -/
def below (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ := (univ.filter fun u => (β u : ℕ) < b).card

/-- `H(b)`: the number of values that bid at most `b`. -/
def atMost (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ :=
  (univ.filter fun u => (β u : ℕ) ≤ b).card

/-- `Q(b) = L(b)² + L(b) H(b) + H(b)²`. -/
def Q (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ :=
  below β b ^ 2 + below β b * atMost β b + atMost β b ^ 2

/-- `U(v,b) = (v - b) Q(b)`. -/
def U (β : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℤ := ((v : ℤ) - b) * Q β b

/-- A symmetric pure equilibrium: for every value `v ∈ X`, the bid `β v` maximises the expected
payoff of a bidder with value `v` over `X` when the two other bidders bid according to `β`. -/
def IsSymEq (β : Fin (x + 1) → Fin (x + 1)) : Prop :=
  ∀ v b : Fin (x + 1), expPayoff β v b ≤ expPayoff β v (β v)

/-- A strict symmetric pure equilibrium: `β v` is the only best reply of every value `v`. -/
def IsStrictSymEq (β : Fin (x + 1) → Fin (x + 1)) : Prop :=
  ∀ v b : Fin (x + 1), b ≠ β v → expPayoff β v b < expPayoff β v (β v)

/-! ### Lemma 1 -/

/-- The tie rule written with indicators: win for certain if both rivals bid below `b`, with
probability `1/2` if one bids `b` and the other below it, `1/3` if both bid `b`. -/
lemma winProb_eq (b r₁ r₂ : ℕ) :
    winProb b r₁ r₂ =
      (if r₁ < b then 1 else 0) * (if r₂ < b then 1 else 0) +
        1 / 2 * ((if r₁ < b then 1 else 0) * (if r₂ = b then 1 else 0) +
          (if r₁ = b then 1 else 0) * (if r₂ < b then 1 else 0)) +
        1 / 3 * ((if r₁ = b then 1 else 0) * (if r₂ = b then 1 else 0)) := by
  unfold winProb
  split_ifs <;> first | omega | norm_num

lemma atMost_eq_below_add_cnt (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    atMost β b = below β b + cnt β b := by
  unfold atMost below cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  · rw [disjoint_filter]
    intro u _ h1 h2
    omega

lemma sum_ind_lt (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    ∑ u : Fin (x + 1), (if (β u : ℕ) < b then (1 : ℚ) else 0) = below β b := by
  rw [sum_boole]
  rfl

lemma sum_ind_eq (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    ∑ u : Fin (x + 1), (if (β u : ℕ) = b then (1 : ℚ) else 0) = cnt β b := by
  rw [sum_boole]
  rfl

/-- The sum of the winning probabilities over the `S²` value profiles of the rivals is `Q(b)/3`. -/
lemma sum_winProb (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    ∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), winProb b (β u₁) (β u₂) = (Q β b : ℚ) / 3 := by
  simp_rw [winProb_eq]
  set f : Fin (x + 1) → ℚ := fun u => if (β u : ℕ) < b then 1 else 0 with hf
  set g : Fin (x + 1) → ℚ := fun u => if (β u : ℕ) = b then 1 else 0 with hg
  have key : ∀ u₁ u₂ : Fin (x + 1),
      ((if (β u₁ : ℕ) < b then (1 : ℚ) else 0) * (if (β u₂ : ℕ) < b then 1 else 0) +
        1 / 2 * ((if (β u₁ : ℕ) < b then 1 else 0) * (if (β u₂ : ℕ) = b then 1 else 0) +
          (if (β u₁ : ℕ) = b then 1 else 0) * (if (β u₂ : ℕ) < b then 1 else 0)) +
        1 / 3 * ((if (β u₁ : ℕ) = b then 1 else 0) * (if (β u₂ : ℕ) = b then 1 else 0))) =
      f u₁ * f u₂ + 1 / 2 * (f u₁ * g u₂) + 1 / 2 * (g u₁ * f u₂) + 1 / 3 * (g u₁ * g u₂) := by
    intro u₁ u₂
    simp only [hf, hg]
    ring
  simp_rw [key]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  have hfs : ∑ u, f u = below β b := sum_ind_lt β b
  have hgs : ∑ u, g u = cnt β b := sum_ind_eq β b
  rw [hfs, hgs]
  unfold Q
  rw [atMost_eq_below_add_cnt]
  push_cast
  ring

/-- **Lemma 1** (`fp:lem:win`), winning probability: when the two other bidders bid according to
`β`, the bid `b` wins with probability `Q(b)/(3S²)`. -/
theorem winProbability_eq (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    winProbability β b = (Q β b : ℚ) / (3 * ((x : ℚ) + 1) ^ 2) := by
  unfold winProbability
  rw [sum_winProb]
  have : ((x : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp

/-- **Lemma 1** (`fp:lem:win`), payoff: a bidder with value `v` who bids `b` has the expected
payoff `U(v,b)/(3S²)`, where `U(v,b) = (v - b) Q(b)`. -/
theorem expPayoff_eq (β : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    expPayoff β v b = (U β v b : ℚ) / (3 * ((x : ℚ) + 1) ^ 2) := by
  unfold expPayoff payoff U
  simp_rw [← mul_sum]
  rw [sum_winProb]
  have : ((x : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- A symmetric pure equilibrium in terms of `U`: `U(v,b) ≤ U(v,β(v))` for all `v, b ∈ X`. -/
theorem isSymEq_iff (β : Fin (x + 1) → Fin (x + 1)) :
    IsSymEq β ↔ ∀ v b : Fin (x + 1), U β v b ≤ U β v (β v) := by
  have hpos : (0 : ℚ) < 3 * ((x : ℚ) + 1) ^ 2 := by positivity
  unfold IsSymEq
  simp only [expPayoff_eq, div_le_div_iff_of_pos_right hpos, Int.cast_le]

/-- A strict symmetric pure equilibrium in terms of `U`. -/
theorem isStrictSymEq_iff (β : Fin (x + 1) → Fin (x + 1)) :
    IsStrictSymEq β ↔ ∀ v b : Fin (x + 1), b ≠ β v → U β v b < U β v (β v) := by
  have hpos : (0 : ℚ) < 3 * ((x : ℚ) + 1) ^ 2 := by positivity
  unfold IsStrictSymEq
  simp only [expPayoff_eq, div_lt_div_iff_of_pos_right hpos, Int.cast_lt]

theorem IsStrictSymEq.isSymEq {β : Fin (x + 1) → Fin (x + 1)} (h : IsStrictSymEq β) :
    IsSymEq β := by
  intro v b
  by_cases hb : b = β v
  · rw [hb]
  · exact (h v b hb).le

end Auctions.FirstPrice
