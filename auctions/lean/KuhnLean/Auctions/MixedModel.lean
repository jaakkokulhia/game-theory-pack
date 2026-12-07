import Mathlib

/-!
# The all-pay auction with two bidders in behavioural strategies (Part III, Section `mx:sec:eq`)

Values and bids lie in `X = {0, …, x}` (as natural numbers `≤ x`), values are uniform, `S = x + 1`.

* `TieRule`: `R` (ties broken at random) or `N` (ties lost by both bidders), as in Part II.
* A behavioural strategy is a function `σ : ℕ → ℕ → K`, `σ v b` the probability that the value `v`
  bids `b`; `IsStrategy x σ` says that `σ v` is a probability vector on `X` for every `v ∈ X`.
  Entries outside `X × X` play no role. The probabilities lie in a linearly ordered field `K`;
  the results of the paper are used with `K = ℚ` (exact rationals), and `K = ℝ` in Remark 19.
* `pay r v b b'`: the payoff of a bidder with value `v` that bids `b` when the rival bids `b'`:
  it pays `b` and receives `v` with the probability `winProb r b b'` (1 if `b' < b`; `1/2` under
  `R` and `0` under `N` if `b' = b`; 0 if `b' > b`).
* `expPay r x σ v b`: the expected payoff of the value `v` that bids `b` against a rival who uses
  `σ`: the average over the `S` values `u` of the rival of `∑ b', σ u b' * pay r v b b'`.
* `IsSymEq r x σ`: a symmetric equilibrium: `σ` is a strategy, and every bid made by a value `v`
  (`σ v b > 0`) maximises `expPay r x σ v ·` over `X`.
* `c`, `L`, `H`: the expected numbers of values that bid `b`, below `b` and at most `b`;
  `W` and `U` as in (`ap:eq:payoff`): `U(v, b) = v W(b) - 2 S b`, `W(b) = 2 L(b) + c(b)` under `R`,
  `2 L(b)` under `N`. `expPay_eq`: `expPay = U / (2 S)`.
* `diff_N` and `diff_R`: the differences (`mx:eq:diff`) and (`ap:eq:diffR`).
* `overlap v lo hi = |[v, v + 1) ∩ [lo, hi)|`, `sorted G v k = |[v, v + 1) ∩ [G k, G (k + 1))|`:
  the sorted strategy (`mx:eq:sorted`) with the numbers `H(k) = G (k + 1)` and `H(-1) = G 0`.
  `isStrategy_sorted`, `c_sorted`, `L_sorted`: for `0 = G 0 ≤ G 1 ≤ … ≤ G (x + 1) = S`, the sorted
  strategy is a strategy with `c(k) = G (k + 1) - G k` and `L(k) = G k`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Auctions.MixedModel

/-- The tie rules: `R`, ties broken at random; `N`, ties lost by both bidders. -/
inductive TieRule
  | R
  | N
  deriving DecidableEq

section Model
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The probability that the object goes to the bidder at a tie: `1/2` under `R`, `0` under `N`. -/
def tieShare : TieRule → K
  | .R => 1 / 2
  | .N => 0

/-- The probability that the bid `b` wins against the rival bid `b'`. -/
def winProb (r : TieRule) (b b' : ℕ) : K :=
  if b' < b then 1 else if b' = b then tieShare r else 0

/-- The expected payoff of a bidder with value `v` that bids `b` when the rival bids `b'`: it
receives `v - b` if it wins the object and `-b` if it does not. -/
def pay (r : TieRule) (v b b' : ℕ) : K := v * winProb r b b' - b

/-- A behavioural strategy: for every value `v ∈ X`, `σ v` is a probability vector on `X`. -/
def IsStrategy (x : ℕ) (σ : ℕ → ℕ → K) : Prop :=
  ∀ v ≤ x, (∀ b ≤ x, 0 ≤ σ v b) ∧ ∑ b ∈ range (x + 1), σ v b = 1

/-- The expected payoff of the value `v` that bids `b` against a rival who uses `σ`: a sum over the
`S` values of the rival, divided by `S`. -/
def expPay (r : TieRule) (x : ℕ) (σ : ℕ → ℕ → K) (v b : ℕ) : K :=
  (∑ u ∈ range (x + 1), ∑ b' ∈ range (x + 1), σ u b' * pay r v b b') / (x + 1)

/-- A symmetric equilibrium: every bid made by a value maximises its expected payoff over `X`
when the rival uses the same strategy. -/
def IsSymEq (r : TieRule) (x : ℕ) (σ : ℕ → ℕ → K) : Prop :=
  IsStrategy x σ ∧
    ∀ v ≤ x, ∀ b ≤ x, 0 < σ v b → ∀ b' ≤ x, expPay r x σ v b' ≤ expPay r x σ v b

/-- `c(b)`: the expected number of values that bid `b`. -/
def c (x : ℕ) (σ : ℕ → ℕ → K) (b : ℕ) : K := ∑ u ∈ range (x + 1), σ u b

/-- `L(b) = H(b - 1)`: the expected number of values that bid below `b`. -/
def L (x : ℕ) (σ : ℕ → ℕ → K) (b : ℕ) : K := ∑ b' ∈ range b, c x σ b'

/-- `H(b) = L(b) + c(b)`: the expected number of values that bid at most `b`. -/
def H (x : ℕ) (σ : ℕ → ℕ → K) (b : ℕ) : K := L x σ b + c x σ b

/-- `W(b)` of (`ap:eq:payoff`). -/
def W (r : TieRule) (x : ℕ) (σ : ℕ → ℕ → K) (b : ℕ) : K :=
  match r with
  | .R => 2 * L x σ b + c x σ b
  | .N => 2 * L x σ b

/-- `U(v, b) = v W(b) - 2 S b`; the expected payoff is `U(v, b) / (2 S)` (`expPay_eq`). -/
def U (r : TieRule) (x : ℕ) (σ : ℕ → ℕ → K) (v b : ℕ) : K := v * W r x σ b - 2 * (x + 1) * b

variable {r : TieRule} {x : ℕ} {σ : ℕ → ℕ → K}

theorem L_zero : L x σ 0 = 0 := by simp [L]

theorem L_succ (b : ℕ) : L x σ (b + 1) = L x σ b + c x σ b := by
  simp [L, sum_range_succ]

theorem H_eq_L_succ (b : ℕ) : H x σ b = L x σ (b + 1) := by
  rw [L_succ]; rfl

theorem c_nonneg (hσ : IsStrategy x σ) {b : ℕ} (hb : b ≤ x) : 0 ≤ c x σ b :=
  sum_nonneg fun u hu => (hσ u (Nat.lt_succ_iff.mp (mem_range.mp hu))).1 b hb

theorem sum_c (hσ : IsStrategy x σ) : ∑ b ∈ range (x + 1), c x σ b = x + 1 := by
  unfold c
  rw [sum_comm]
  rw [sum_congr rfl fun u hu => (hσ u (Nat.lt_succ_iff.mp (mem_range.mp hu))).2]
  simp

theorem L_nonneg (hσ : IsStrategy x σ) {b : ℕ} (hb : b ≤ x + 1) : 0 ≤ L x σ b :=
  sum_nonneg fun j hj => c_nonneg hσ (by have := mem_range.mp hj; omega)

theorem L_mono (hσ : IsStrategy x σ) {b b' : ℕ} (hbb' : b ≤ b') (hb' : b' ≤ x + 1) :
    L x σ b ≤ L x σ b' := by
  unfold L
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hbb') fun j hj _ =>
    c_nonneg hσ (by have := mem_range.mp hj; omega)

theorem L_top (hσ : IsStrategy x σ) : L x σ (x + 1) = x + 1 := sum_c hσ

theorem L_le (hσ : IsStrategy x σ) {b : ℕ} (hb : b ≤ x + 1) : L x σ b ≤ x + 1 :=
  (L_mono hσ hb le_rfl).trans (L_top hσ).le

theorem W_nonneg (hσ : IsStrategy x σ) {b : ℕ} (hb : b ≤ x) : 0 ≤ W r x σ b := by
  have h1 := L_nonneg hσ (b := b) (by omega)
  have h2 := c_nonneg hσ hb
  cases r <;> simp only [W] <;> linarith

theorem W_le (hσ : IsStrategy x σ) {b : ℕ} (hb : b ≤ x) : W r x σ b ≤ 2 * (x + 1) := by
  have h1 := L_le hσ (b := b + 1) (by omega)
  have h2 := c_nonneg hσ hb
  rw [L_succ] at h1
  cases r <;> simp only [W] <;> linarith

/-- The expected payoff is `U(v, b) / (2 S)`. -/
theorem expPay_eq (hσ : IsStrategy x σ) (v : ℕ) {b : ℕ} (hb : b ≤ x) :
    expPay r x σ v b = U r x σ v b / (2 * (x + 1)) := by
  have hS : (x : K) + 1 ≠ 0 := by positivity
  have h1 : ∑ u ∈ range (x + 1), ∑ b' ∈ range (x + 1), σ u b' * pay r v b b'
      = ∑ b' ∈ range (x + 1), c x σ b' * pay r v b b' := by
    rw [sum_comm]; simp only [c, sum_mul]
  have hfilt : (range (x + 1)).filter (· < b) = range b := by
    ext j; simp only [mem_filter, mem_range]; omega
  have h2 : ∑ b' ∈ range (x + 1), c x σ b' * winProb r b b'
      = L x σ b + tieShare r * c x σ b := by
    have : ∀ b', winProb (K := K) r b b' =
        (if b' < b then 1 else 0) + (if b' = b then tieShare r else 0) := by
      intro b'
      unfold winProb
      by_cases h : b' < b
      · simp [h, h.ne]
      · simp [h]
    simp only [this, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hfilt, sum_ite_eq' (range (x + 1)) b]
    simp only [mem_range, show b < x + 1 by omega, ↓reduceIte, L]; ring
  have h3 : ∑ b' ∈ range (x + 1), c x σ b' * pay r v b b'
      = v * ∑ b' ∈ range (x + 1), c x σ b' * winProb r b b' - b * (x + 1) := by
    simp only [pay, mul_sub, sum_sub_distrib, mul_sum]
    rw [← sum_mul, sum_c hσ]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · ring
  unfold expPay
  rw [h1, h3, h2]
  unfold U W
  cases r
  · simp only [tieShare]; field_simp
  · simp only [tieShare]; field_simp; ring

/-- In a symmetric equilibrium every bid made by a value maximises `U(v, ·)` over `X`. -/
theorem U_le (h : IsSymEq r x σ) {v b : ℕ} (hv : v ≤ x) (hb : b ≤ x) (hpos : 0 < σ v b)
    {b' : ℕ} (hb' : b' ≤ x) : U r x σ v b' ≤ U r x σ v b := by
  have := h.2 v hv b hb hpos b' hb'
  rw [expPay_eq h.1 v hb', expPay_eq h.1 v hb] at this
  have hS : (0 : K) < 2 * (x + 1) := by positivity
  exact (div_le_div_iff_of_pos_right hS).mp this

/-- The symmetric equilibria in terms of `U`. -/
theorem isSymEq_iff_U :
    IsSymEq r x σ ↔ IsStrategy x σ ∧
      ∀ v ≤ x, ∀ b ≤ x, 0 < σ v b → ∀ b' ≤ x, U r x σ v b' ≤ U r x σ v b := by
  refine ⟨fun h => ⟨h.1, fun v hv b hb hpos b' hb' => U_le h hv hb hpos hb'⟩, fun h => ⟨h.1, ?_⟩⟩
  intro v hv b hb hpos b' hb'
  rw [expPay_eq h.1 v hb', expPay_eq h.1 v hb]
  have hS : (0 : K) < 2 * (x + 1) := by positivity
  exact (div_le_div_iff_of_pos_right hS).mpr (h.2 v hv b hb hpos b' hb')

theorem U_N (v b : ℕ) : U .N x σ v b = 2 * v * L x σ b - 2 * (x + 1) * b := by
  simp only [U, W]; ring

/-- (`mx:eq:diff`): `U(v, k + 1) - U(v, k) = 2 (v c(k) - S)` when ties are lost. -/
theorem diff_N (v k : ℕ) : U .N x σ v (k + 1) - U .N x σ v k = 2 * (v * c x σ k - (x + 1)) := by
  rw [U_N, U_N, L_succ]; push_cast; ring

/-- (`ap:eq:diffR`): `U(v, k + 1) - U(v, k) = v (c(k) + c(k + 1)) - 2 S` when ties are broken at
random. -/
theorem diff_R (v k : ℕ) :
    U .R x σ v (k + 1) - U .R x σ v k = v * (c x σ k + c x σ (k + 1)) - 2 * (x + 1) := by
  simp only [U, W, L_succ]; push_cast; ring

end Model

section Sorted
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `min {1, max {0, t}}`. -/
def clamp (t : K) : K := min 1 (max 0 t)

/-- The length of `[v, v + 1) ∩ [lo, hi)`. -/
def overlap (v : ℕ) (lo hi : K) : K := max 0 (min ((v : K) + 1) hi - max (v : K) lo)

/-- The sorted strategy (`mx:eq:sorted`) with the numbers `H(k - 1) = G k`: the value `v` bids `k`
with probability `|[v, v + 1) ∩ [H(k - 1), H(k))|`. -/
def sorted (G : ℕ → K) (v k : ℕ) : K := overlap v (G k) (G (k + 1))

theorem overlap_nonneg (v : ℕ) (lo hi : K) : 0 ≤ overlap v lo hi := le_max_left _ _

theorem overlap_eq (v : ℕ) {lo hi : K} (h : lo ≤ hi) :
    overlap v lo hi = clamp (hi - v) - clamp (lo - v) := by
  unfold overlap clamp
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem clamp_sum (x : ℕ) (t : K) :
    ∑ v ∈ range (x + 1), clamp (t - v) = min ((x : K) + 1) (max 0 t) := by
  induction x with
  | zero => simp [clamp]
  | succ x ih =>
    rw [sum_range_succ, ih]
    unfold clamp
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

variable {x : ℕ} {G : ℕ → K}

/-- The facts on the numbers of a sorted strategy that are used: `0 = G 0 ≤ G 1 ≤ ⋯`,
`G (x + 1) = S`. -/
structure SortedNumbers (x : ℕ) (G : ℕ → K) : Prop where
  zero : G 0 = 0
  mono : ∀ k, G k ≤ G (k + 1)
  top : G (x + 1) = x + 1

theorem SortedNumbers.monotone (hG : SortedNumbers x G) : Monotone G :=
  monotone_nat_of_le_succ hG.mono

theorem SortedNumbers.nonneg (hG : SortedNumbers x G) (k : ℕ) : 0 ≤ G k :=
  hG.zero ▸ hG.monotone (Nat.zero_le k)

theorem SortedNumbers.le_top (hG : SortedNumbers x G) {k : ℕ} (hk : k ≤ x + 1) : G k ≤ x + 1 :=
  hG.top ▸ hG.monotone hk

theorem isStrategy_sorted (hG : SortedNumbers x G) : IsStrategy x (sorted G) := by
  intro v hv
  refine ⟨fun b _ => overlap_nonneg _ _ _, ?_⟩
  simp only [sorted, fun k => overlap_eq v (hG.mono k)]
  rw [sum_range_sub (fun k => clamp (G k - v)), hG.top, hG.zero]
  have hv' : (v : K) ≤ x := by exact_mod_cast hv
  have hv0 : (0 : K) ≤ v := Nat.cast_nonneg v
  unfold clamp
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem c_sorted (hG : SortedNumbers x G) {k : ℕ} (hk : k ≤ x) :
    c x (sorted G) k = G (k + 1) - G k := by
  simp only [c, sorted, fun v => overlap_eq v (hG.mono k), sum_sub_distrib, clamp_sum]
  have h1 := hG.le_top (k := k + 1) (by omega)
  have h2 := hG.le_top (k := k) (by omega)
  rw [max_eq_right (hG.nonneg _), max_eq_right (hG.nonneg _), min_eq_right h1, min_eq_right h2]

theorem L_sorted (hG : SortedNumbers x G) {k : ℕ} (hk : k ≤ x + 1) : L x (sorted G) k = G k := by
  unfold L
  rw [sum_congr rfl fun j hj => c_sorted hG (k := j) (by have := mem_range.mp hj; omega),
    sum_range_sub G, hG.zero, sub_zero]

end Sorted

end Auctions.MixedModel
