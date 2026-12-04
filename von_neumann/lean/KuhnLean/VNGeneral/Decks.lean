import Mathlib
import KuhnLean.VonNeumann.Value

/-!
# Decks with repeated ranks (Theorem `thm:decks`)

The deck has the ranks `1, …, n`, with `m i ≥ 1` cards of rank `i`.  A card is a pair `⟨i, k⟩`
with `1 ≤ i ≤ n` and `k < m i`; its rank is `i`.  Two cards are dealt, without replacement
(`ρ = 1`: all ordered pairs of different cards) or with replacement (`ρ = 0`: all ordered pairs).
Both cases are counted at once with the weight `wt ρ c d`, which is `1 - ρ` on the diagonal
`c = d` and `1` elsewhere.  Winnings are summed over the deals.  A strategy gives a probability to
each card (so it may treat cards of equal rank differently).

`M i = ∑_{j > i} m j`, `ψ i = 2 M i + m i`, `φ i = ψ i - ρ`, and `Δ_C(i)`, `U(C)` are as in the
paper.  The strategy `γ_C` calls with every card of rank `j` with probability
`(min(C, M j + m j) - min(C, M j)) / m j`, which is `1` above the level, `0` below it and the
fraction `θ` with `M k + θ m k = C` at the level `k`.
-/

namespace VNGeneral.Decks

open Finset

/-- A card: its rank and an index among the cards of that rank. -/
abbrev Card := Σ _ : ℕ, ℕ

/-- The deck: `m i` cards of each rank `i = 1, …, n`. -/
def deck (n : ℕ) (m : ℕ → ℕ) : Finset Card := (Icc 1 n).sigma fun i => range (m i)

section generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The showdown: `sgn(i - j)` for the ranks `i` and `j`. -/
def sgnR (i j : ℕ) : K := if j < i then 1 else if i < j then -1 else 0

/-- The weight of the deal `(c, d)`: `1 - ρ` if `c = d`, else `1`. -/
def wt (ρ : ℕ) (c d : Card) : K := if c = d then 1 - ρ else 1

/-- The first player's expected winnings on a deal of the ranks `i, j`, when the first player bets with
probability `x` and the second player calls with probability `y`. -/
def dealPayoff (b : K) (i j : ℕ) (x y : K) : K :=
  (1 - x) * sgnR i j + x * ((1 - y) + y * ((b + 1) * sgnR i j))

/-- The first player's winnings summed over the `N(N - ρ)` deals. -/
def payoff (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β γ : Card → K) : K :=
  ∑ c ∈ deck n m, ∑ d ∈ deck n m, wt ρ c d * dealPayoff b c.1 d.1 (β c) (γ d)

/-- A strategy: a probability for each card. -/
def IsStrategy (n : ℕ) (m : ℕ → ℕ) (f : Card → K) : Prop :=
  ∀ c ∈ deck n m, 0 ≤ f c ∧ f c ≤ 1

/-- A pure strategy. -/
def IsPure (n : ℕ) (m : ℕ → ℕ) (f : Card → K) : Prop :=
  ∀ c ∈ deck n m, f c = 0 ∨ f c = 1

/-- A strategy that depends on the rank only. -/
def rankStrategy (β : ℕ → K) : Card → K := fun c => β c.1

/-- The sum of `f` over the cards of rank `i`. -/
def rankSum (m : ℕ → ℕ) (f : Card → K) (i : ℕ) : K := ∑ k ∈ range (m i), f ⟨i, k⟩

/-- The sum of `f` over the cards of rank below `i`. -/
def below (m : ℕ → ℕ) (f : Card → K) (i : ℕ) : K := ∑ j ∈ Ico 1 i, rankSum m f j

/-- The sum of `f` over the cards of rank above `i`. -/
def above (n : ℕ) (m : ℕ → ℕ) (f : Card → K) (i : ℕ) : K := ∑ j ∈ Ioc i n, rankSum m f j

/-- `M_i`: the number of cards of rank above `i`. -/
def M (n : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Ioc i n, m j

/-- `N`: the number of cards. -/
def N (n : ℕ) (m : ℕ → ℕ) : ℕ := ∑ j ∈ Icc 1 n, m j

/-- `ψ_i = 2M_i + m_i`. -/
def psi (n : ℕ) (m : ℕ → ℕ) (i : ℕ) : K := 2 * (M n m i : K) + m i

/-- `φ_i = ψ_i - ρ`. -/
def phi (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (i : ℕ) : K := psi n m i - ρ

/-- Against `γ`, betting rather than checking with the card `c` changes the first player's total
by `betGain` (summed over the second player's cards). -/
def betGain (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (γ : Card → K) (c : Card) : K :=
  phi n m ρ c.1 + b * below m γ c.1 - (b + 2) * above n m γ c.1 - rankSum m γ c.1 + ρ * γ c

/-- Against `β`, calling rather than folding with the card `d` changes the first player's total
by `callGain` (summed over the first player's cards). -/
def callGain (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β : Card → K) (d : Card) : K :=
  b * above n m β d.1 - (b + 2) * below m β d.1 - rankSum m β d.1 + ρ * β d

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_deck (n : ℕ) (m : ℕ → ℕ) (f : Card → K) :
    ∑ c ∈ deck n m, f c = ∑ i ∈ Icc 1 n, ∑ k ∈ range (m i), f ⟨i, k⟩ := by
  rw [deck, sum_sigma]

lemma mem_deck {n : ℕ} {m : ℕ → ℕ} {c : Card} : c ∈ deck n m ↔ c.1 ∈ Icc 1 n ∧ c.2 < m c.1 := by
  rw [deck, mem_sigma, mem_range]

omit [IsStrictOrderedRing K] in
/-- Splitting a sum over the ranks at the rank `i`. -/
lemma sum_rank_split (n i : ℕ) (hi : i ∈ Icc 1 n) (F : ℕ → K) (A B E : K) :
    ∑ j ∈ Icc 1 n, F j * (if j < i then A else if i < j then B else E) =
      A * ∑ j ∈ Ico 1 i, F j + B * ∑ j ∈ Ioc i n, F j + E * F i := by
  rw [mem_Icc] at hi
  have h : ∀ j ∈ Icc 1 n, F j * (if j < i then A else if i < j then B else E) =
      (if j < i then A * F j else 0) + (if i < j then B * F j else 0) +
        (if j = i then E * F j else 0) := by
    intro j _
    split_ifs <;> first | omega | ring
  have f1 : (Icc 1 n).filter (· < i) = Ico 1 i := by
    ext j; simp only [mem_filter, mem_Icc, mem_Ico]; omega
  have f2 : (Icc 1 n).filter (i < ·) = Ioc i n := by
    ext j; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_ite_eq' (Icc 1 n) i, if_pos (mem_Icc.2 hi), f1, f2, mul_sum, mul_sum]

omit [IsStrictOrderedRing K] in
/-- A sum over the second card with the weight `wt`, by the rank of the second card relative to
that of the first. -/
lemma sum_wt {n : ℕ} {m : ℕ → ℕ} (ρ : ℕ) {c : Card} (hc : c ∈ deck n m) (h : Card → K)
    (A B E : K) :
    ∑ d ∈ deck n m, wt ρ c d * (h d * (if d.1 < c.1 then A else if c.1 < d.1 then B else E)) =
      A * below m h c.1 + B * above n m h c.1 + E * (rankSum m h c.1 - ρ * h c) := by
  have e : ∀ d ∈ deck n m,
      wt ρ c d * (h d * (if d.1 < c.1 then A else if c.1 < d.1 then B else E)) =
        h d * (if d.1 < c.1 then A else if c.1 < d.1 then B else E) -
          if c = d then ρ * E * h c else 0 := by
    intro d _
    unfold wt
    by_cases hcd : c = d
    · subst hcd; simp only [lt_irrefl, ite_false, ite_true]; ring
    · simp only [hcd, ite_false]; ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq (deck n m) c, if_pos hc, sum_deck]
  have e2 : ∀ j ∈ Icc 1 n, ∑ k ∈ range (m j),
      h ⟨j, k⟩ * (if j < c.1 then A else if c.1 < j then B else E) =
        rankSum m h j * (if j < c.1 then A else if c.1 < j then B else E) := by
    intro j _; rw [rankSum, sum_mul]
  rw [sum_congr rfl e2, sum_rank_split n c.1 (mem_deck.1 hc).1, below, above]
  ring

/-- The showdown total vanishes: the weights are symmetric and the showdown antisymmetric. -/
lemma showdown_total (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) :
    ∑ c ∈ deck n m, ∑ d ∈ deck n m, wt ρ c d * (sgnR c.1 d.1 : K) = 0 := by
  have h : ∑ c ∈ deck n m, ∑ d ∈ deck n m, wt ρ c d * (sgnR c.1 d.1 : K) =
      -∑ c ∈ deck n m, ∑ d ∈ deck n m, wt ρ c d * (sgnR c.1 d.1 : K) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases hcd : c = d
    · subst hcd; simp [sgnR]
    · have hdc : ¬ d = c := fun h => hcd h.symm
      simp only [wt, hcd, hdc, ite_false, sgnR]
      split_ifs <;> first | omega | ring
  linarith

/-- The first player's total is `∑_c β(c) Δ_γ(c)`. -/
lemma payoff_eq_betGain (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β γ : Card → K) :
    payoff n m ρ b β γ = ∑ c ∈ deck n m, β c * betGain n m ρ b γ c := by
  have e : ∀ c ∈ deck n m, ∀ d ∈ deck n m, wt ρ c d * dealPayoff b c.1 d.1 (β c) (γ d) =
      wt ρ c d * (sgnR c.1 d.1 : K) +
        β c * (wt ρ c d * ((fun _ => (1 : K)) d *
          (if d.1 < c.1 then 0 else if c.1 < d.1 then 2 else 1)) +
         wt ρ c d * (γ d * (if d.1 < c.1 then b else if c.1 < d.1 then -(b + 2) else -1))) := by
    intro c _ d _
    unfold dealPayoff sgnR
    split_ifs <;> first | omega | ring
  unfold payoff
  rw [← zero_add (∑ c ∈ deck n m, β c * betGain n m ρ b γ c), ← showdown_total (K := K) n m ρ,
    ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_congr rfl (e c hc), sum_add_distrib, ← mul_sum, sum_add_distrib, sum_wt ρ hc,
    sum_wt ρ hc]
  congr 1
  unfold betGain phi psi below above rankSum M
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The first player's total when the second player never calls. -/
def foldTotal (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (β : Card → K) : K :=
  ∑ c ∈ deck n m, β c * phi n m ρ c.1

/-- The first player's total is `∑_c β(c) φ(c) + ∑_d γ(d) z_β(d)`. -/
lemma payoff_eq_callGain (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β γ : Card → K) :
    payoff n m ρ b β γ = foldTotal n m ρ β + ∑ d ∈ deck n m, γ d * callGain n m ρ b β d := by
  have e : ∀ c ∈ deck n m, ∀ d ∈ deck n m, wt ρ c d * dealPayoff b c.1 d.1 (β c) (γ d) =
      wt ρ c d * (sgnR c.1 d.1 : K) +
        β c * (wt ρ c d * ((fun _ => (1 : K)) d *
          (if d.1 < c.1 then 0 else if c.1 < d.1 then 2 else 1))) +
        γ d * (wt ρ d c * (β c * (if c.1 < d.1 then -(b + 2) else if d.1 < c.1 then b else -1)))
      := by
    intro c _ d _
    have hw : wt ρ d c = (wt ρ c d : K) := by
      unfold wt; by_cases h : c = d <;> simp [h, eq_comm]
    rw [hw]
    unfold dealPayoff sgnR
    split_ifs <;> first | omega | ring
  unfold payoff foldTotal
  have h1 : ∀ c ∈ deck n m, ∑ d ∈ deck n m, wt ρ c d * dealPayoff b c.1 d.1 (β c) (γ d) =
      ∑ d ∈ deck n m, wt ρ c d * (sgnR c.1 d.1 : K) + β c * phi n m ρ c.1 +
        ∑ d ∈ deck n m, γ d * (wt ρ d c *
          (β c * (if c.1 < d.1 then -(b + 2) else if d.1 < c.1 then b else -1))) := by
    intro c hc
    rw [sum_congr rfl (e c hc), sum_add_distrib, sum_add_distrib, ← mul_sum, sum_wt ρ hc]
    congr 2
    unfold phi psi above below rankSum M
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, showdown_total, zero_add, sum_comm]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum, sum_wt ρ hd]
  unfold callGain
  ring

/-! ### `Δ_C`, `U` and `γ_C` -/

/-- `Δ_C(i)`, the gain of betting with a card of rank `i` against `γ_C`, as in the paper. -/
def DeltaC (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) (i : ℕ) : K :=
  if C ≤ M n m i then phi n m ρ i - (b + 2) * C
  else if C ≤ M n m i + m i then
    ((m i : K) - ρ) * ((M n m i : K) + m i - C) / m i - b * M n m i
  else b * (C - psi n m i)

/-- `U(C) = ∑_i m_i Δ_C(i)⁺`. -/
def U (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) : K :=
  ∑ i ∈ Icc 1 n, (m i : K) * max (DeltaC n m ρ b C i) 0

/-- `γ_C`: call with the `C` highest cards (a card of rank `j` with probability
`(min(C, M_j + m_j) - min(C, M_j)) / m_j`). -/
def gammaC (n : ℕ) (m : ℕ → ℕ) (C : K) : Card → K :=
  fun c => (min C ((M n m c.1 : K) + m c.1) - min C (M n m c.1 : K)) / m c.1

variable {n : ℕ} {m : ℕ → ℕ} {ρ : ℕ} {b : K}

lemma M_eq_succ {i : ℕ} (hi : i < n) : M n m i = M n m (i + 1) + m (i + 1) := by
  unfold M
  rw [← Finset.sum_Ioc_consecutive _ (Nat.le_succ i) (Nat.succ_le_of_lt hi), Nat.Ioc_succ_singleton,
    sum_singleton, add_comm]

lemma M_self : M n m n = 0 := by simp [M]

lemma M_zero : M n m 0 = N n m := by
  unfold M N; congr 1

lemma M_le {i j : ℕ} (h : i ≤ j) : M n m j ≤ M n m i := by
  unfold M
  exact sum_le_sum_of_subset (Ioc_subset_Ioc_left h)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Ioc_telescope (f : ℕ → K) {i n : ℕ} (h : i ≤ n) :
    ∑ j ∈ Ioc i n, (f (j - 1) - f j) = f i - f n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The sum over a rank of a function of the rank alone. -/
lemma rankSum_const (f : ℕ → K) (j : ℕ) :
    rankSum m (fun c : Card => f c.1) j = m j * f j := by
  simp [rankSum, sum_const, card_range, nsmul_eq_mul]

lemma rankSum_gammaC {j : ℕ} (hj : 1 ≤ m j) (C : K) :
    rankSum m (gammaC n m C) j = min C ((M n m j : K) + m j) - min C (M n m j : K) := by
  have : (m j : K) ≠ 0 := by exact_mod_cast (show m j ≠ 0 by omega)
  unfold rankSum gammaC
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

lemma above_gammaC (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {i : ℕ} (hi : i ≤ n) {C : K} (hC : 0 ≤ C) :
    above n m (gammaC n m C) i = min C (M n m i : K) := by
  unfold above
  have e : ∀ j ∈ Ioc i n, rankSum m (gammaC n m C) j =
      (fun k => min C (M n m k : K)) (j - 1) - (fun k => min C (M n m k : K)) j := by
    intro j hj
    rw [mem_Ioc] at hj
    have := M_eq_succ (n := n) (m := m) (i := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [rankSum_gammaC (hm j (mem_Icc.2 ⟨by omega, hj.2⟩))]
    dsimp only
    rw [this]; push_cast; ring
  rw [sum_congr rfl e]
  exact (sum_Ioc_telescope (fun k => min C (M n m k : K)) hi).trans (by simp [M_self, hC])

lemma total_gammaC (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C : K} (hC : 0 ≤ C) (hCN : C ≤ N n m) :
    ∑ c ∈ deck n m, gammaC n m C c = C := by
  have h := above_gammaC (hm := hm) (Nat.zero_le n) hC
  rw [M_zero, min_eq_left hCN] at h
  refine Eq.trans ?_ h
  rw [sum_deck, above, show Ioc 0 n = Icc 1 n by ext; simp only [mem_Ioc, mem_Icc]; omega]
  rfl

lemma rankSum_nonneg {f : Card → K} (hf : IsStrategy n m f) {j : ℕ} (hj : j ∈ Icc 1 n) :
    0 ≤ rankSum m f j :=
  sum_nonneg fun k hk => (hf ⟨j, k⟩ (mem_deck.2 ⟨hj, mem_range.1 hk⟩)).1

lemma rankSum_le {f : Card → K} (hf : IsStrategy n m f) {j : ℕ} (hj : j ∈ Icc 1 n) :
    rankSum m f j ≤ m j := by
  calc rankSum m f j ≤ ∑ k ∈ range (m j), (1 : K) :=
        sum_le_sum fun k hk => (hf ⟨j, k⟩ (mem_deck.2 ⟨hj, mem_range.1 hk⟩)).2
    _ = m j := by simp

lemma total_split {f : Card → K} {i : ℕ} (hi : i ∈ Icc 1 n) :
    ∑ c ∈ deck n m, f c = below m f i + rankSum m f i + above n m f i := by
  have := sum_rank_split n i hi (rankSum m f) 1 1 1
  simp only [ite_self, mul_one, one_mul] at this
  rw [sum_deck, below, above]
  simp only [rankSum] at this ⊢
  rw [this]; ring

lemma gammaC_isStrategy (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (C : K) :
    IsStrategy n m (gammaC n m C) := by
  intro c hc
  have h1 : (1 : K) ≤ m c.1 := by exact_mod_cast hm c.1 (mem_deck.1 hc).1
  unfold gammaC
  constructor
  · apply div_nonneg _ (by linarith)
    have : (M n m c.1 : K) ≤ M n m c.1 + m c.1 := by linarith
    have := min_le_min_left C this
    linarith
  · rw [div_le_one (by linarith)]
    rcases le_total C (M n m c.1 : K) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right h]
      have := min_le_right C ((M n m c.1 : K) + m c.1)
      linarith

/-- Against `γ_C`, the gain of betting with a card of rank `i` is `Δ_C(i)`. -/
theorem betGain_gammaC (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C : K} (hC : 0 ≤ C) (hCN : C ≤ N n m)
    {c : Card} (hc : c ∈ deck n m) :
    betGain n m ρ b (gammaC n m C) c = DeltaC n m ρ b C c.1 := by
  have hi := (mem_deck.1 hc).1
  have hm1 : (1 : K) ≤ m c.1 := by exact_mod_cast hm c.1 hi
  have hm0 : (m c.1 : K) ≠ 0 := by positivity
  have htot := total_split (f := gammaC n m C) (m := m) hi
  rw [total_gammaC hm hC hCN, rankSum_gammaC (hm c.1 hi),
    above_gammaC hm (mem_Icc.1 hi).2 hC] at htot
  have hR := rankSum_gammaC (n := n) (hm c.1 hi) C
  have hA := above_gammaC hm (mem_Icc.1 hi).2 hC
  have hg : gammaC n m C c = (min C ((M n m c.1 : K) + m c.1) - min C (M n m c.1 : K)) / m c.1 :=
    rfl
  unfold betGain DeltaC
  rw [hR, hA, hg, show below m (gammaC n m C) c.1 = C - min C ((M n m c.1 : K) + m c.1) by
    linarith]
  unfold phi psi
  split_ifs with h1 h2
  · rw [min_eq_left h1, min_eq_left (by linarith)]
    field_simp; ring
  · rw [min_eq_left h2, min_eq_right (by linarith)]
    field_simp; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    field_simp; ring

lemma payoff_gammaC (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C : K} (hC : 0 ≤ C) (hCN : C ≤ N n m)
    (β : Card → K) :
    payoff n m ρ b β (gammaC n m C) = ∑ c ∈ deck n m, β c * DeltaC n m ρ b C c.1 := by
  rw [payoff_eq_betGain]
  exact sum_congr rfl fun c hc => by rw [betGain_gammaC hm hC hCN hc]

/-- `γ_C` concedes at most `U(C)`. -/
theorem payoff_gammaC_le (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C : K} (hC : 0 ≤ C) (hCN : C ≤ N n m)
    {β : Card → K} (hβ : IsStrategy n m β) :
    payoff n m ρ b β (gammaC n m C) ≤ U n m ρ b C := by
  rw [payoff_gammaC hm hC hCN, U, sum_deck]
  refine sum_le_sum fun i hi => ?_
  calc ∑ k ∈ range (m i), β ⟨i, k⟩ * DeltaC n m ρ b C i
      ≤ ∑ k ∈ range (m i), max (DeltaC n m ρ b C i) 0 := sum_le_sum fun k hk => ?_
    _ = (m i : K) * max (DeltaC n m ρ b C i) 0 := by simp
  obtain ⟨h0, h1⟩ := hβ ⟨i, k⟩ (mem_deck.2 ⟨hi, mem_range.1 hk⟩)
  rcases le_total (DeltaC n m ρ b C i) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- The total gain of betting over the cards of a rank. -/
lemma sum_betGain_rank (γ : Card → K) (i : ℕ) :
    ∑ k ∈ range (m i), betGain n m ρ b γ ⟨i, k⟩ =
      m i * (phi n m ρ i + b * below m γ i - (b + 2) * above n m γ i - rankSum m γ i) +
        ρ * rankSum m γ i := by
  unfold betGain
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, rankSum]

/-- Lemma `lem:threshold` for decks: against any strategy `γ` with total `C`, the cards of rank
`i` gain at least `m_i Δ_C(i)` in total. -/
theorem DeltaC_le_rank (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1)
    {γ : Card → K} (hγ : IsStrategy n m γ) {i : ℕ} (hi : i ∈ Icc 1 n) :
    (m i : K) * DeltaC n m ρ b (∑ c ∈ deck n m, γ c) i ≤
      ∑ k ∈ range (m i), betGain n m ρ b γ ⟨i, k⟩ := by
  rw [sum_betGain_rank]
  set C := ∑ c ∈ deck n m, γ c with hCdef
  have htot := total_split (f := γ) (m := m) hi
  rw [← hCdef] at htot
  set R := rankSum m γ i
  set Y := above n m γ i
  set B := below m γ i
  have hR0 : 0 ≤ R := rankSum_nonneg hγ hi
  have hY0 : 0 ≤ Y := sum_nonneg fun j hj => rankSum_nonneg hγ (by
    rw [mem_Ioc] at hj; rw [mem_Icc] at hi ⊢; omega)
  have hB0 : 0 ≤ B := sum_nonneg fun j hj => rankSum_nonneg hγ (by
    rw [mem_Ico] at hj; rw [mem_Icc] at hi ⊢; omega)
  have hYM : Y ≤ M n m i := by
    unfold Y above M; push_cast
    exact sum_le_sum fun j hj => rankSum_le hγ (by
      rw [mem_Ioc] at hj; rw [mem_Icc] at hi ⊢; omega)
  have hRm : R ≤ m i := rankSum_le hγ hi
  have hm1 : (1 : K) ≤ m i := by exact_mod_cast hm i hi
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hρ0 : (0 : K) ≤ ρ := by positivity
  -- with `X = R + Y`: the total is `mφ + mbC - ((b+1)m - ρ)X - ((b+1)m + ρ)Y`
  have key : (m i : K) * (phi n m ρ i + b * B - (b + 2) * Y - R) + ρ * R =
      m i * phi n m ρ i + m i * b * C - ((b + 1) * m i - ρ) * (R + Y) -
        ((b + 1) * m i + ρ) * Y := by rw [htot]; ring
  have c1 : 0 ≤ (b + 1) * m i - ρ := by nlinarith
  have c2 : 0 ≤ (b + 1) * m i + ρ := by nlinarith
  have hXC : R + Y ≤ C := by linarith
  have hYC : Y ≤ C := by linarith
  have hXM : R + Y ≤ M n m i + m i := by linarith
  rw [key]
  unfold DeltaC phi psi
  split_ifs with h1 h2
  · have := mul_le_mul_of_nonneg_left hXC c1
    have := mul_le_mul_of_nonneg_left hYC c2
    nlinarith
  · have := mul_le_mul_of_nonneg_left hXC c1
    have := mul_le_mul_of_nonneg_left hYM c2
    have e : (m i : K) * (((m i : K) - ρ) * ((M n m i : K) + m i - C) / m i - b * M n m i) =
        ((m i : K) - ρ) * ((M n m i : K) + m i - C) - m i * b * M n m i := by
      field_simp
    rw [e]; nlinarith
  · have := mul_le_mul_of_nonneg_left hXM c1
    have := mul_le_mul_of_nonneg_left hYM c2
    nlinarith

/-- The most that the first player can win against `γ`. -/
def bestReply (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (γ : Card → K) : K :=
  ∑ c ∈ deck n m, max (betGain n m ρ b γ c) 0

/-- The pure reply that bets exactly where betting gains. -/
def bestBet (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (γ : Card → K) (c : Card) : K :=
  if 0 < betGain n m ρ b γ c then 1 else 0

lemma bestBet_isPure (γ : Card → K) : IsPure n m (bestBet n m ρ b γ) := fun c _ => by
  unfold bestBet; split_ifs <;> simp

lemma payoff_bestBet (γ : Card → K) :
    payoff n m ρ b (bestBet n m ρ b γ) γ = bestReply n m ρ b γ := by
  rw [payoff_eq_betGain, bestReply]
  refine sum_congr rfl fun c _ => ?_
  unfold bestBet
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.1 h)]

/-- Against every strategy `γ` with total `C`, the first player's best reply wins at least
`U(C)`. -/
theorem U_le_bestReply (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1)
    {γ : Card → K} (hγ : IsStrategy n m γ) :
    U n m ρ b (∑ c ∈ deck n m, γ c) ≤ bestReply n m ρ b γ := by
  rw [U, bestReply, sum_deck (f := fun c => max (betGain n m ρ b γ c) 0)]
  apply sum_le_sum
  intro i hi
  have h := DeltaC_le_rank hb hm hρ hγ hi
  have hm0 : (0 : K) ≤ m i := by positivity
  rw [mul_max_of_nonneg _ _ hm0, mul_zero]
  refine max_le ?_ (sum_nonneg fun k _ => le_max_right (betGain n m ρ b γ ⟨i, k⟩) 0)
  exact h.trans (sum_le_sum fun k _ => le_max_left (betGain n m ρ b γ ⟨i, k⟩) 0)

/-! ### Strategies that depend on the rank only -/

/-- `Φ_β(C) = ∑_i m_i β_i Δ_C(i)`. -/
def Phi (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β : ℕ → K) (C : K) : K :=
  ∑ i ∈ Icc 1 n, (m i : K) * β i * DeltaC n m ρ b C i

lemma payoff_rank_gammaC (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C : K} (hC : 0 ≤ C) (hCN : C ≤ N n m)
    (β : ℕ → K) :
    payoff n m ρ b (rankStrategy β) (gammaC n m C) = Phi n m ρ b β C := by
  rw [payoff_gammaC hm hC hCN, sum_deck, Phi]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [rankStrategy]
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `γ_{M_k}` calls exactly with the cards of the ranks above `k`. -/
lemma gammaC_M (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {k : ℕ} {c : Card} (hc : c ∈ deck n m) :
    gammaC n m (M n m k : K) c = if k < c.1 then 1 else 0 := by
  have hi := mem_Icc.1 (mem_deck.1 hc).1
  have hm0 : (m c.1 : K) ≠ 0 := by
    have := hm c.1 (mem_deck.1 hc).1; exact_mod_cast (show m c.1 ≠ 0 by omega)
  unfold gammaC
  split_ifs with h
  · have e := M_eq_succ (n := n) (m := m) (i := c.1 - 1) (by omega)
    rw [show c.1 - 1 + 1 = c.1 by omega] at e
    have h1 : (M n m c.1 : K) + m c.1 ≤ M n m k := by
      rw [← Nat.cast_add, ← e]; exact_mod_cast M_le (by omega)
    have h2 : (M n m c.1 : K) ≤ M n m k := by
      have : (0 : K) ≤ m c.1 := by positivity
      linarith
    rw [min_eq_right h1, min_eq_right h2]; field_simp; ring
  · have h1 : (M n m k : K) ≤ M n m c.1 := by exact_mod_cast M_le (by omega)
    have : (0 : K) ≤ m c.1 := by positivity
    rw [min_eq_left h1, min_eq_left (by linarith)]; simp

/-- The gain of calling against a strategy that depends on the rank only. -/
def zRank (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b : K) (β : ℕ → K) (j : ℕ) : K :=
  b * ∑ l ∈ Ioc j n, (m l : K) * β l - (b + 2) * ∑ l ∈ Ico 1 j, (m l : K) * β l -
    ((m j : K) - ρ) * β j

lemma callGain_rank (β : ℕ → K) (d : Card) :
    callGain n m ρ b (rankStrategy β) d = zRank n m ρ b β d.1 := by
  unfold callGain zRank above below rankSum rankStrategy
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

lemma zRank_succ (hρ : ρ ≤ 1) (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {β : ℕ → K}
    (hβ : ∀ i ∈ Icc 1 n, 0 ≤ β i ∧ β i ≤ 1) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < n) :
    zRank n m ρ b β (j + 1) ≤ zRank n m ρ b β j := by
  unfold zRank
  rw [show Ioc j n = insert (j + 1) (Ioc (j + 1) n) by
      ext x; simp only [mem_insert, mem_Ioc]; omega,
    sum_insert (by simp), sum_Ico_succ_top hj1]
  have h1 : (1 : K) ≤ m (j + 1) := by exact_mod_cast hm (j + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
  have h2 : (1 : K) ≤ m j := by exact_mod_cast hm j (mem_Icc.2 ⟨hj1, hj.le⟩)
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hρ0 : (0 : K) ≤ ρ := by positivity
  have b1 := (hβ (j + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).1
  have b2 := (hβ j (mem_Icc.2 ⟨hj1, hj.le⟩)).1
  have : 0 ≤ ((b + 1) * m (j + 1) - ρ) * β (j + 1) := mul_nonneg (by nlinarith) b1
  have : 0 ≤ ((b + 1) * m j + ρ) * β j := mul_nonneg (by nlinarith) b2
  nlinarith

omit [IsStrictOrderedRing K] in
/-- A non-increasing sequence is negative exactly above some index. -/
lemma exists_neg_iff (f : ℕ → K) (n : ℕ) (hf : ∀ j, 1 ≤ j → j < n → f (j + 1) ≤ f j) :
    ∃ k ≤ n, ∀ j ∈ Icc 1 n, (f j < 0 ↔ k < j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun j hj => by simp at hj⟩
  | succ n ih =>
    obtain ⟨k, hk, hkj⟩ := ih fun j h1 h2 => hf j h1 (by omega)
    by_cases hkn : k < n
    · refine ⟨k, by omega, fun j hj => ?_⟩
      rw [mem_Icc] at hj
      by_cases hjn : j ≤ n
      · exact hkj j (mem_Icc.2 ⟨hj.1, hjn⟩)
      · have hj' : j = n + 1 := by omega
        subst hj'
        have := (hkj n (mem_Icc.2 ⟨by omega, le_rfl⟩)).2 hkn
        exact ⟨fun _ => by omega, fun _ => lt_of_le_of_lt (hf n (by omega) (by omega)) this⟩
    · by_cases hlast : f (n + 1) < 0
      · refine ⟨n, by omega, fun j hj => ?_⟩
        rw [mem_Icc] at hj
        by_cases hjn : j ≤ n
        · rw [hkj j (mem_Icc.2 ⟨hj.1, hjn⟩)]; omega
        · have hj' : j = n + 1 := by omega
          subst hj'; exact ⟨fun _ => by omega, fun _ => hlast⟩
      · refine ⟨n + 1, le_rfl, fun j hj => ?_⟩
        rw [mem_Icc] at hj
        by_cases hjn : j ≤ n
        · rw [hkj j (mem_Icc.2 ⟨hj.1, hjn⟩)]; omega
        · have hj' : j = n + 1 := by omega
          subst hj'; exact ⟨fun h => absurd h hlast, fun h => by omega⟩

/-- Lemma `lem:phi` for decks: against a strategy that depends on the rank only, every strategy of
the second player does at least as well for the first player as some `γ_{M_k}`. -/
theorem exists_threshold_le (hρ : ρ ≤ 1) (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i)
    {β : ℕ → K} (hβ : ∀ i ∈ Icc 1 n, 0 ≤ β i ∧ β i ≤ 1) {γ : Card → K}
    (hγ : IsStrategy n m γ) :
    ∃ k ≤ n, Phi n m ρ b β (M n m k : K) ≤ payoff n m ρ b (rankStrategy β) γ := by
  obtain ⟨k, hk, hkj⟩ := exists_neg_iff (zRank n m ρ b β) n
    fun j h1 h2 => zRank_succ hρ hb hm hβ h1 h2
  refine ⟨k, hk, ?_⟩
  have hMk : (M n m k : K) ≤ N n m := by rw [← M_zero]; exact_mod_cast M_le (Nat.zero_le k)
  rw [← payoff_rank_gammaC hm (Nat.cast_nonneg _) hMk, payoff_eq_callGain, payoff_eq_callGain]
  have key : ∑ d ∈ deck n m, gammaC n m (M n m k : K) d * callGain n m ρ b (rankStrategy β) d ≤
      ∑ d ∈ deck n m, γ d * callGain n m ρ b (rankStrategy β) d := by
    apply sum_le_sum
    intro d hd
    rw [callGain_rank, gammaC_M hm hd]
    obtain ⟨h0, h1⟩ := hγ d hd
    have := hkj d.1 (mem_deck.1 hd).1
    split_ifs with h
    · have hz := this.2 h
      nlinarith
    · have hz : 0 ≤ zRank n m ρ b β d.1 := not_lt.1 fun h' => h (this.1 h')
      nlinarith
  linarith

/-! ### The pieces of `Δ_C` and its one-sided slopes -/

/-- The three affine pieces of `C ↦ Δ_C(i)`. -/
def A1 (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) (i : ℕ) : K := phi n m ρ i - (b + 2) * C
/-- The middle piece. -/
def A2 (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) (i : ℕ) : K :=
  ((m i : K) - ρ) * ((M n m i : K) + m i - C) / m i - b * M n m i
/-- The last piece. -/
def A3 (n : ℕ) (m : ℕ → ℕ) (b C : K) (i : ℕ) : K := b * (C - psi n m i)

/-- The right-hand slope of `C ↦ Δ_C(i)`. -/
def lamR (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) (i : ℕ) : K :=
  if C < M n m i then -(b + 2) else if C < M n m i + m i then -(((m i : K) - ρ) / m i) else b

/-- The left-hand slope of `C ↦ Δ_C(i)`. -/
def lamL (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : K) (i : ℕ) : K :=
  if C ≤ M n m i then -(b + 2) else if C ≤ M n m i + m i then -(((m i : K) - ρ) / m i) else b

section pieces

variable {i : ℕ}

lemma DeltaC_eq (C : K) : DeltaC n m ρ b C i =
    if C ≤ M n m i then A1 n m ρ b C i else if C ≤ M n m i + m i then A2 n m ρ b C i
    else A3 n m b C i := rfl

lemma A2_eq_A1 (hm1 : (1 : K) ≤ m i) (C : K) : A2 n m ρ b C i =
    A1 n m ρ b C i + (C - M n m i) * (b * m i + m i + ρ) / m i := by
  have : (m i : K) ≠ 0 := by positivity
  unfold A1 A2 phi psi; field_simp; ring

lemma A2_eq_A3 (hm1 : (1 : K) ≤ m i) (C : K) : A2 n m ρ b C i =
    A3 n m b C i + ((M n m i : K) + m i - C) * (b * m i + m i - ρ) / m i := by
  have : (m i : K) ≠ 0 := by positivity
  unfold A3 A2 psi; field_simp; ring

lemma A1_eq_A3 (C : K) : A1 n m ρ b C i =
    A3 n m b C i + ((M n m i : K) - C) * (2 * b + 2) + (b * m i + m i - ρ) := by
  unfold A1 A3 phi psi; ring

lemma DeltaC_ge_A1 (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C : K) : A1 n m ρ b C i ≤ DeltaC n m ρ b C i := by
  have hρ0 : (0 : K) ≤ ρ := by positivity
  have hm0 : (0 : K) < m i := by linarith
  rw [DeltaC_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [A2_eq_A1 hm1]
    have : 0 ≤ (C - M n m i) * (b * m i + m i + ρ) / m i :=
      div_nonneg (mul_nonneg (by linarith [not_le.1 h1]) (by positivity)) hm0.le
    linarith
  · rw [A1_eq_A3]
    have : (0 : K) ≤ b * m i + m i - ρ := by nlinarith
    have : ((M n m i : K) - C) * (2 * b + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h1]) (by linarith)
    nlinarith [not_le.1 h2]

lemma DeltaC_ge_A2 (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C : K) : A2 n m ρ b C i ≤ DeltaC n m ρ b C i := by
  have hρ0 : (0 : K) ≤ ρ := by positivity
  have hm0 : (0 : K) < m i := by linarith
  rw [DeltaC_eq]
  split_ifs with h1 h2
  · rw [A2_eq_A1 hm1]
    have : (C - M n m i) * (b * m i + m i + ρ) / m i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        hm0.le
    linarith
  · exact le_rfl
  · rw [A2_eq_A3 hm1]
    have : ((M n m i : K) + m i - C) * (b * m i + m i - ρ) / m i ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 h2]) (by nlinarith)) hm0.le
    linarith

lemma DeltaC_ge_A3 (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C : K) : A3 n m b C i ≤ DeltaC n m ρ b C i := by
  have hρ0 : (0 : K) ≤ ρ := by positivity
  have hm0 : (0 : K) < m i := by linarith
  rw [DeltaC_eq]
  split_ifs with h1 h2
  · rw [A1_eq_A3]
    have : (0 : K) ≤ b * m i + m i - ρ := by nlinarith
    have : 0 ≤ ((M n m i : K) - C) * (2 * b + 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [A2_eq_A3 hm1]
    have : 0 ≤ ((M n m i : K) + m i - C) * (b * m i + m i - ρ) / m i :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hm0.le
    linarith
  · exact le_rfl

/-- `Δ_C(i)` is the largest of its three affine pieces. -/
lemma DeltaC_eq_max (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C : K) : DeltaC n m ρ b C i =
    max (max (A1 n m ρ b C i) (A2 n m ρ b C i)) (A3 n m b C i) := by
  refine le_antisymm ?_ (max_le (max_le (DeltaC_ge_A1 hm1 hρ1 hb C) (DeltaC_ge_A2 hm1 hρ1 hb C))
    (DeltaC_ge_A3 hm1 hρ1 hb C))
  rw [DeltaC_eq]
  split_ifs
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

lemma DeltaC_eq_A1 {C : K} (h : C ≤ M n m i) : DeltaC n m ρ b C i = A1 n m ρ b C i := by
  rw [DeltaC_eq, if_pos h]

lemma DeltaC_eq_A2 (hm1 : (1 : K) ≤ m i) {C : K} (h1 : (M n m i : K) ≤ C) (h2 : C ≤ M n m i + m i) :
    DeltaC n m ρ b C i = A2 n m ρ b C i := by
  rw [DeltaC_eq]
  split_ifs with h
  · rw [A2_eq_A1 hm1, show C - M n m i = 0 by linarith]; ring
  · rfl

lemma DeltaC_eq_A3 (hm1 : (1 : K) ≤ m i) {C : K} (h : (M n m i : K) + m i ≤ C) :
    DeltaC n m ρ b C i = A3 n m b C i := by
  rw [DeltaC_eq]
  split_ifs with h1 h2
  · exfalso; linarith
  · rw [A2_eq_A3 hm1, show (M n m i : K) + m i - C = 0 by linarith]; ring
  · rfl

lemma A1_shift (C C' : K) : A1 n m ρ b C' i = A1 n m ρ b C i + -(b + 2) * (C' - C) := by
  unfold A1; ring

lemma A2_shift (hm1 : (1 : K) ≤ m i) (C C' : K) :
    A2 n m ρ b C' i = A2 n m ρ b C i + -(((m i : K) - ρ) / m i) * (C' - C) := by
  have : (m i : K) ≠ 0 := by positivity
  unfold A2; field_simp; ring

lemma A3_shift (C C' : K) : A3 n m b C' i = A3 n m b C i + b * (C' - C) := by
  unfold A3; ring

/-- The right-hand tangent: `Δ_{C'}(i) ≥ Δ_C(i) + λ⁺_C(i) (C' - C)` for all `C, C'`. -/
lemma DeltaC_tangentR (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C C' : K) :
    DeltaC n m ρ b C i + lamR n m ρ b C i * (C' - C) ≤ DeltaC n m ρ b C' i := by
  unfold lamR
  split_ifs with h1 h2
  · rw [DeltaC_eq_A1 h1.le, ← A1_shift]; exact DeltaC_ge_A1 hm1 hρ1 hb C'
  · rw [DeltaC_eq_A2 hm1 (not_lt.1 h1) h2.le, ← A2_shift hm1]; exact DeltaC_ge_A2 hm1 hρ1 hb C'
  · rw [DeltaC_eq_A3 hm1 (not_lt.1 h2), ← A3_shift]; exact DeltaC_ge_A3 hm1 hρ1 hb C'

/-- The left-hand tangent: `Δ_{C'}(i) ≥ Δ_C(i) + λ⁻_C(i) (C' - C)` for all `C, C'`. -/
lemma DeltaC_tangentL (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C C' : K) :
    DeltaC n m ρ b C i + lamL n m ρ b C i * (C' - C) ≤ DeltaC n m ρ b C' i := by
  unfold lamL
  split_ifs with h1 h2
  · rw [DeltaC_eq_A1 h1, ← A1_shift]; exact DeltaC_ge_A1 hm1 hρ1 hb C'
  · rw [DeltaC_eq_A2 hm1 (not_le.1 h1).le h2, ← A2_shift hm1]; exact DeltaC_ge_A2 hm1 hρ1 hb C'
  · rw [DeltaC_eq_A3 hm1 (not_le.1 h2).le, ← A3_shift]; exact DeltaC_ge_A3 hm1 hρ1 hb C'

lemma lamL_le_lamR (hm1 : (1 : K) ≤ m i) (hρ1 : (ρ : K) ≤ 1) (hb : 0 ≤ b) (C : K) : lamL n m ρ b C i ≤ lamR n m ρ b C i := by
  have hρ0 : (0 : K) ≤ ρ := by positivity
  have hm0 : (0 : K) < m i := by linarith
  have q0 : 0 ≤ ((m i : K) - ρ) / m i := div_nonneg (by linarith) hm0.le
  have q1 : ((m i : K) - ρ) / m i ≤ 1 := by rw [div_le_one hm0]; linarith
  unfold lamL lamR
  split_ifs <;> linarith

end pieces

end generic

/-! ### The minimiser of `U` and the first player's optimal strategy (over `ℝ`) -/

section real

open Filter Topology

variable {n : ℕ} {m : ℕ → ℕ} {ρ : ℕ} {b : ℝ} {i : ℕ}

lemma DeltaC_eventually_right (hm1 : (1 : ℝ) ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[>] C, DeltaC n m ρ b C' i = DeltaC n m ρ b C i + lamR n m ρ b C i * (C' - C) := by
  have hgt : ∀ᶠ C' in 𝓝[>] C, C < C' := self_mem_nhdsWithin
  unfold lamR
  split_ifs with h1 h2
  · filter_upwards [(eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds] with C' h
    rw [DeltaC_eq_A1 h.le, DeltaC_eq_A1 h1.le, A1_shift]
  · filter_upwards [(eventually_lt_nhds h2).filter_mono nhdsWithin_le_nhds, hgt] with C' h h'
    rw [DeltaC_eq_A2 hm1 (by linarith [not_lt.1 h1]) h.le, DeltaC_eq_A2 hm1 (not_lt.1 h1) h2.le,
      A2_shift hm1]
  · filter_upwards [hgt] with C' h'
    rw [DeltaC_eq_A3 hm1 (by linarith [not_lt.1 h2]), DeltaC_eq_A3 hm1 (not_lt.1 h2), A3_shift]

lemma DeltaC_eventually_left (hm1 : (1 : ℝ) ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[<] C, DeltaC n m ρ b C' i = DeltaC n m ρ b C i + lamL n m ρ b C i * (C' - C) := by
  have hlt : ∀ᶠ C' in 𝓝[<] C, C' < C := self_mem_nhdsWithin
  unfold lamL
  split_ifs with h1 h2
  · filter_upwards [hlt] with C' h'
    rw [DeltaC_eq_A1 (by linarith), DeltaC_eq_A1 h1, A1_shift]
  · filter_upwards [(eventually_gt_nhds (not_le.1 h1)).filter_mono nhdsWithin_le_nhds, hlt]
      with C' h h'
    rw [DeltaC_eq_A2 hm1 h.le (by linarith), DeltaC_eq_A2 hm1 (not_le.1 h1).le h2, A2_shift hm1]
  · filter_upwards [(eventually_gt_nhds (not_le.1 h2)).filter_mono nhdsWithin_le_nhds] with C' h
    rw [DeltaC_eq_A3 hm1 h.le, DeltaC_eq_A3 hm1 (not_le.1 h2).le, A3_shift]

/-- The right-hand slope of `C ↦ Δ_C(i)⁺`. -/
noncomputable def muR (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : ℝ) (i : ℕ) : ℝ :=
  if 0 < DeltaC n m ρ b C i then lamR n m ρ b C i
  else if DeltaC n m ρ b C i < 0 then 0 else max (lamR n m ρ b C i) 0

/-- The left-hand slope of `C ↦ Δ_C(i)⁺`. -/
noncomputable def muL (n : ℕ) (m : ℕ → ℕ) (ρ : ℕ) (b C : ℝ) (i : ℕ) : ℝ :=
  if 0 < DeltaC n m ρ b C i then lamL n m ρ b C i
  else if DeltaC n m ρ b C i < 0 then 0 else min (lamL n m ρ b C i) 0

lemma tendsto_affine (D l C : ℝ) : Tendsto (fun x => D + l * (x - C)) (𝓝 C) (𝓝 D) := by
  have h : Continuous (fun x : ℝ => D + l * (x - C)) := by fun_prop
  simpa using h.tendsto C

lemma pos_eventually_right (hm1 : (1 : ℝ) ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[>] C, max (DeltaC n m ρ b C' i) 0 =
      max (DeltaC n m ρ b C i) 0 + muR n m ρ b C i * (C' - C) := by
  have hgt : ∀ᶠ C' in 𝓝[>] C, C < C' := self_mem_nhdsWithin
  have hpos : 0 < DeltaC n m ρ b C i → ∀ᶠ C' in 𝓝[>] C, 0 < DeltaC n m ρ b C i + lamR n m ρ b C i * (C' - C) := fun h =>
    ((tendsto_affine _ _ C).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have hneg : DeltaC n m ρ b C i < 0 → ∀ᶠ C' in 𝓝[>] C, DeltaC n m ρ b C i + lamR n m ρ b C i * (C' - C) < 0 := fun h =>
    ((tendsto_affine _ _ C).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  unfold muR
  split_ifs with h1 h2
  · filter_upwards [DeltaC_eventually_right hm1 C, hpos h1] with C' e h
    rw [e, max_eq_left h.le, max_eq_left h1.le]
  · filter_upwards [DeltaC_eventually_right hm1 C, hneg h2] with C' e h
    rw [e, max_eq_right h.le, max_eq_right h2.le]; ring
  · have hD : DeltaC n m ρ b C i = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    filter_upwards [DeltaC_eventually_right hm1 C, hgt] with C' e h
    rw [e, hD, zero_add, max_self, zero_add, max_mul_of_nonneg _ _ (by linarith : 0 ≤ C' - C),
      zero_mul]

lemma pos_eventually_left (hm1 : (1 : ℝ) ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[<] C, max (DeltaC n m ρ b C' i) 0 =
      max (DeltaC n m ρ b C i) 0 + muL n m ρ b C i * (C' - C) := by
  have hlt : ∀ᶠ C' in 𝓝[<] C, C' < C := self_mem_nhdsWithin
  have hpos : 0 < DeltaC n m ρ b C i → ∀ᶠ C' in 𝓝[<] C, 0 < DeltaC n m ρ b C i + lamL n m ρ b C i * (C' - C) := fun h =>
    ((tendsto_affine _ _ C).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have hneg : DeltaC n m ρ b C i < 0 → ∀ᶠ C' in 𝓝[<] C, DeltaC n m ρ b C i + lamL n m ρ b C i * (C' - C) < 0 := fun h =>
    ((tendsto_affine _ _ C).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  unfold muL
  split_ifs with h1 h2
  · filter_upwards [DeltaC_eventually_left hm1 C, hpos h1] with C' e h
    rw [e, max_eq_left h.le, max_eq_left h1.le]
  · filter_upwards [DeltaC_eventually_left hm1 C, hneg h2] with C' e h
    rw [e, max_eq_right h.le, max_eq_right h2.le]; ring
  · have hD : DeltaC n m ρ b C i = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    filter_upwards [DeltaC_eventually_left hm1 C, hlt] with C' e h
    rw [e, hD, zero_add, max_self, zero_add]
    rcases le_total (lamL n m ρ b C i) 0 with hl | hl
    · rw [min_eq_left hl, max_eq_left (by nlinarith)]
    · rw [min_eq_right hl, max_eq_right (by nlinarith)]; ring

lemma U_eventually_right (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[>] C, U n m ρ b C' =
      U n m ρ b C + (∑ i ∈ Icc 1 n, (m i : ℝ) * muR n m ρ b C i) * (C' - C) := by
  have h : ∀ i ∈ Icc 1 n, ∀ᶠ C' in 𝓝[>] C, max (DeltaC n m ρ b C' i) 0 =
      max (DeltaC n m ρ b C i) 0 + muR n m ρ b C i * (C' - C) :=
    fun i hi => pos_eventually_right (by exact_mod_cast hm i hi) C
  filter_upwards [(eventually_all_finset _).2 h] with C' hC'
  unfold U
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [hC' i hi]; ring

lemma U_eventually_left (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (C : ℝ) :
    ∀ᶠ C' in 𝓝[<] C, U n m ρ b C' =
      U n m ρ b C + (∑ i ∈ Icc 1 n, (m i : ℝ) * muL n m ρ b C i) * (C' - C) := by
  have h : ∀ i ∈ Icc 1 n, ∀ᶠ C' in 𝓝[<] C, max (DeltaC n m ρ b C' i) 0 =
      max (DeltaC n m ρ b C i) 0 + muL n m ρ b C i * (C' - C) :=
    fun i hi => pos_eventually_left (by exact_mod_cast hm i hi) C
  filter_upwards [(eventually_all_finset _).2 h] with C' hC'
  unfold U
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [hC' i hi]; ring

/-- At a minimiser `C* < N` of `U`, the right-hand slope of `U` is non-negative. -/
lemma slopeR_nonneg (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C₀ : ℝ} (h0 : 0 ≤ C₀)
    (hmin : ∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ U n m ρ b C) (hN : C₀ < N n m) :
    0 ≤ ∑ i ∈ Icc 1 n, (m i : ℝ) * muR n m ρ b C₀ i := by
  obtain ⟨C', e, h1, h2⟩ := ((U_eventually_right (ρ := ρ) (b := b) hm C₀).and
    (((eventually_lt_nhds hN).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ C' in 𝓝[>] C₀, C₀ < C'))).exists
  have := hmin C' ⟨by linarith [show C₀ < C' from h2], h1.le⟩
  rw [e] at this
  by_contra hc
  have : (∑ i ∈ Icc 1 n, (m i : ℝ) * muR n m ρ b C₀ i) * (C' - C₀) < 0 :=
    mul_neg_of_neg_of_pos (not_le.1 hc) (by linarith [show C₀ < C' from h2])
  linarith

/-- At a minimiser `C* > 0` of `U`, the left-hand slope of `U` is non-positive. -/
lemma slopeL_nonpos (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) {C₀ : ℝ} (hN : C₀ ≤ N n m)
    (hmin : ∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ U n m ρ b C) (h0 : 0 < C₀) :
    ∑ i ∈ Icc 1 n, (m i : ℝ) * muL n m ρ b C₀ i ≤ 0 := by
  obtain ⟨C', e, h1, h2⟩ := ((U_eventually_left (ρ := ρ) (b := b) hm C₀).and
    (((eventually_gt_nhds h0).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ C' in 𝓝[<] C₀, C' < C₀))).exists
  have := hmin C' ⟨h1.le, by linarith [show C' < C₀ from h2]⟩
  rw [e] at this
  by_contra hc
  have : (∑ i ∈ Icc 1 n, (m i : ℝ) * muL n m ρ b C₀ i) * (C' - C₀) < 0 :=
    mul_neg_of_pos_of_neg (not_le.1 hc) (by linarith [show C' < C₀ from h2])
  linarith

/-- A probability strictly between `0` and `1`. -/
def IsFrac (x : ℝ) : Prop := 0 < x ∧ x < 1

/-- Moving continuously through the indices of `s`, one at a time. -/
lemma exists_path (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (R0 : ℝ) (h0 : R0 ≤ 0)
    (h1 : 0 ≤ R0 + ∑ i ∈ s, w i) :
    ∃ θ : ℕ → ℝ, (∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, IsFrac (θ i) → IsFrac (θ j) → i = j) ∧
      R0 + ∑ i ∈ s, θ i * w i = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, by simp, ?_⟩
    simp only [sum_empty, add_zero] at h1 ⊢; linarith
  | insert a s ha ih =>
    rw [sum_insert ha] at h1
    have hwa := hw a (mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
    by_cases hs : 0 ≤ R0 + ∑ i ∈ s, w i
    · obtain ⟨θ, hθ1, hθ2, hθ3⟩ := ih hws hs
      refine ⟨fun i => if i = a then 0 else θ i, fun i hi => ?_, fun i hi j hj hfi hfj => ?_, ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · simp
        · dsimp only; rw [if_neg (fun h : i = a => ha (h ▸ hi))]; exact hθ1 i hi
      · rcases mem_insert.1 hi with rfl | hi
        · simp [IsFrac] at hfi
        rcases mem_insert.1 hj with rfl | hj
        · simp [IsFrac] at hfj
        dsimp only at hfi hfj
        rw [if_neg (fun h : i = a => ha (h ▸ hi))] at hfi
        rw [if_neg (fun h : j = a => ha (h ▸ hj))] at hfj
        exact hθ2 i hi j hj hfi hfj
      · dsimp only
        rw [sum_insert ha, if_pos rfl, zero_mul, zero_add, ← hθ3]
        congr 1
        exact sum_congr rfl fun i hi => by rw [if_neg (fun h : i = a => ha (h ▸ hi))]
    · have hlt : R0 + ∑ i ∈ s, w i < 0 := not_le.1 hs
      have hwa' : 0 < w a := by linarith
      set t := -(R0 + ∑ i ∈ s, w i) / w a
      have ht0 : 0 < t := div_pos (by linarith) hwa'
      have ht1 : t ≤ 1 := by rw [div_le_one hwa']; linarith
      refine ⟨fun i => if i = a then t else 1, fun i hi => ?_, fun i hi j hj hfi hfj => ?_, ?_⟩
      · dsimp only
        by_cases h : i = a
        · rw [if_pos h]; exact ⟨ht0.le, ht1⟩
        · rw [if_neg h]; exact ⟨zero_le_one, le_rfl⟩
      · dsimp only at hfi hfj
        by_cases h1 : i = a
        · by_cases h2 : j = a
          · rw [h1, h2]
          · simp only [h2, ite_false, IsFrac] at hfj; linarith [hfj.2]
        · simp only [h1, ite_false, IsFrac] at hfi; linarith [hfi.2]
      · dsimp only
        rw [sum_insert ha, if_pos rfl]
        have : ∑ i ∈ s, (if i = a then t else 1) * w i = ∑ i ∈ s, w i :=
          sum_congr rfl fun i hi => by rw [if_neg (fun h : i = a => ha (h ▸ hi)), one_mul]
        rw [this]
        have : t * w a = -(R0 + ∑ i ∈ s, w i) := div_mul_cancel₀ _ hwa'.ne'
        linarith

/-- The sum `∑ a β l` for a strategy that is `1` where `D > 0`, `θ` where `D = 0` and `q`, and
`0` elsewhere. -/
lemma sum_beta_shape (I : Finset ℕ) (a D l θ : ℕ → ℝ) (q : ℕ → Prop) [DecidablePred q] :
    ∑ i ∈ I, a i * (if 0 < D i then 1 else if D i = 0 ∧ q i then θ i else 0) * l i =
      ∑ i ∈ I, (if 0 < D i then a i * l i else 0) +
        ∑ i ∈ I.filter (fun i => D i = 0 ∧ q i), θ i * (a i * l i) := by
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (D i) 0 with h | h | h
  · simp [h, not_lt.2 h.le, h.ne]
  · simp only [h, lt_irrefl, ite_false, true_and, zero_add]; split_ifs <;> ring
  · simp [h, h.ne']

/-- The first player's optimal strategy, from the one-sided slopes of `U` at its minimiser: the
construction in the proof of Theorem `thm:laws`(c), with sums in place of integrals. -/
lemma exists_beta (I : Finset ℕ) (a D lR lL : ℕ → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hLR : ∀ i ∈ I, lL i ≤ lR i) (pR pL : Prop)
    (hR : pR → 0 ≤ ∑ i ∈ I, a i * (if 0 < D i then lR i else if D i < 0 then 0 else max (lR i) 0))
    (hL : pL → ∑ i ∈ I, a i * (if 0 < D i then lL i else if D i < 0 then 0 else min (lL i) 0) ≤ 0) :
    ∃ β : ℕ → ℝ, (∀ i ∈ I, 0 ≤ β i ∧ β i ≤ 1) ∧ (∀ i ∈ I, 0 < D i → β i = 1) ∧
      (∀ i ∈ I, D i < 0 → β i = 0) ∧ (∀ i ∈ I, ∀ j ∈ I, IsFrac (β i) → IsFrac (β j) → i = j) ∧
      (pR → 0 ≤ ∑ i ∈ I, a i * β i * lR i) ∧ (pL → ∑ i ∈ I, a i * β i * lL i ≤ 0) := by
  classical
  set R0 := ∑ i ∈ I, (if 0 < D i then a i * lR i else 0)
  set L0 := ∑ i ∈ I, (if 0 < D i then a i * lL i else 0)
  have eR : ∑ i ∈ I, a i * (if 0 < D i then lR i else if D i < 0 then 0 else max (lR i) 0) =
      R0 + ∑ i ∈ I.filter (fun i => D i = 0 ∧ 0 < lR i), a i * lR i := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (D i) 0 with h | h | h
    · simp [h, not_lt.2 h.le, h.ne]
    · rcases le_or_gt (lR i) 0 with h' | h'
      · simp [h, h', not_lt.2 h', max_eq_right h']
      · simp [h, h', max_eq_left h'.le]
    · simp [h, h.ne', not_lt.2 h.le]
  have eL : ∑ i ∈ I, a i * (if 0 < D i then lL i else if D i < 0 then 0 else min (lL i) 0) =
      L0 + ∑ i ∈ I.filter (fun i => D i = 0 ∧ lL i < 0), a i * lL i := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (D i) 0 with h | h | h
    · simp [h, not_lt.2 h.le, h.ne]
    · rcases le_or_gt 0 (lL i) with h' | h'
      · simp [h, h', not_lt.2 h', min_eq_right h']
      · simp [h, h', min_eq_left h'.le]
    · simp [h, h.ne', not_lt.2 h.le]
  -- a strategy of the shape of `sum_beta_shape` and its properties
  have shape : ∀ (q : ℕ → Prop) [DecidablePred q] (θ : ℕ → ℝ),
      (∀ i ∈ I.filter (fun i => D i = 0 ∧ q i), 0 ≤ θ i ∧ θ i ≤ 1) →
      (∀ i ∈ I.filter (fun i => D i = 0 ∧ q i), ∀ j ∈ I.filter (fun i => D i = 0 ∧ q i),
        IsFrac (θ i) → IsFrac (θ j) → i = j) →
      let β : ℕ → ℝ := fun i => if 0 < D i then 1 else if D i = 0 ∧ q i then θ i else 0
      (∀ i ∈ I, 0 ≤ β i ∧ β i ≤ 1) ∧ (∀ i ∈ I, 0 < D i → β i = 1) ∧
        (∀ i ∈ I, D i < 0 → β i = 0) ∧ (∀ i ∈ I, ∀ j ∈ I, IsFrac (β i) → IsFrac (β j) → i = j) ∧
        (∑ i ∈ I, a i * β i * lL i ≤ ∑ i ∈ I, a i * β i * lR i) := by
    intro q _ θ h01 hfr β
    have hβ01 : ∀ i ∈ I, 0 ≤ β i ∧ β i ≤ 1 := by
      intro i hi
      simp only [β]
      split_ifs with h1 h2
      · exact ⟨zero_le_one, le_rfl⟩
      · exact h01 i (mem_filter.2 ⟨hi, h2⟩)
      · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨hβ01, fun i _ h => by simp only [β, if_pos h], fun i _ h => ?_,
      fun i hi j hj hfi hfj => ?_, sum_le_sum fun i hi => ?_⟩
    · simp only [β, if_neg (not_lt.2 h.le)]
      rw [if_neg (fun h' => by rw [h'.1] at h; exact lt_irrefl 0 h)]
    · have mem : ∀ k ∈ I, IsFrac (β k) → k ∈ I.filter (fun i => D i = 0 ∧ q i) ∧ IsFrac (θ k) := by
        intro k hk hf
        simp only [β] at hf
        split_ifs at hf with h1 h2
        · exact absurd hf.2 (lt_irrefl 1)
        · exact ⟨mem_filter.2 ⟨hk, h2⟩, hf⟩
        · exact absurd hf.1 (lt_irrefl 0)
      obtain ⟨hi', hfi'⟩ := mem i hi hfi
      obtain ⟨hj', hfj'⟩ := mem j hj hfj
      exact hfr i hi' j hj' hfi' hfj'
    · exact mul_le_mul_of_nonneg_left (hLR i hi) (mul_nonneg (ha i hi) (hβ01 i hi).1)
  by_cases hA : pR ∧ R0 < 0
  · -- add the indifferent ranks at which the right-hand slope is positive
    have hw : ∀ i ∈ I.filter (fun i => D i = 0 ∧ 0 < lR i), 0 ≤ a i * lR i := fun i hi =>
      mul_nonneg (ha i (mem_filter.1 hi).1) (mem_filter.1 hi).2.2.le
    obtain ⟨θ, h1, h2, h3⟩ := exists_path _ _ hw R0 hA.2.le (by rw [← eR]; exact hR hA.1)
    obtain ⟨s1, s2, s3, s4, s5⟩ := shape (fun i => 0 < lR i) θ h1 h2
    have hsum := sum_beta_shape I a D lR θ (fun i => 0 < lR i)
    refine ⟨_, s1, s2, s3, s4, fun _ => ?_, fun _ => ?_⟩
    · rw [hsum, h3]
    · rw [hsum, h3] at s5; exact s5
  · by_cases hB : pL ∧ 0 < L0
    · -- add the indifferent ranks at which the left-hand slope is negative
      have hw : ∀ i ∈ I.filter (fun i => D i = 0 ∧ lL i < 0), 0 ≤ -(a i * lL i) := fun i hi =>
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (ha i (mem_filter.1 hi).1)
          (mem_filter.1 hi).2.2.le)
      obtain ⟨θ, h1, h2, h3⟩ := exists_path _ _ hw (-L0) (by linarith [hB.2]) (by
        have := hL hB.1; rw [eL] at this; rw [sum_neg_distrib]; linarith)
      obtain ⟨s1, s2, s3, s4, s5⟩ := shape (fun i => lL i < 0) θ h1 h2
      have hsum := sum_beta_shape I a D lL θ (fun i => lL i < 0)
      have hz : ∑ i ∈ I, a i * (if 0 < D i then 1 else if D i = 0 ∧ lL i < 0 then θ i else 0) *
          lL i = 0 := by
        rw [hsum]
        have : ∑ i ∈ I.filter (fun i => D i = 0 ∧ lL i < 0), θ i * -(a i * lL i) =
            -∑ i ∈ I.filter (fun i => D i = 0 ∧ lL i < 0), θ i * (a i * lL i) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
        rw [this] at h3; linarith
      refine ⟨_, s1, s2, s3, s4, fun _ => ?_, fun _ => hz.le⟩
      rw [hz] at s5; exact s5
    · obtain ⟨s1, s2, s3, s4, s5⟩ := shape (fun _ => False) 0 (by simp) (by simp)
      have hsR := sum_beta_shape I a D lR 0 (fun _ => False)
      have hsL := sum_beta_shape I a D lL 0 (fun _ => False)
      refine ⟨_, s1, s2, s3, s4, fun h => ?_, fun h => ?_⟩
      · rw [hsR]; simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
        exact not_lt.1 fun h' => hA ⟨h, h'⟩
      · rw [hsL]; simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
        exact not_lt.1 fun h' => hB ⟨h, h'⟩

/-! ### `U` is convex and piecewise linear -/

/-- `U(C) = ∑_i m_i max(A₁, A₂, A₃, 0)`: a sum of maxima of affine functions of `C`, that is, a
convex piecewise linear function. -/
theorem U_eq_max (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1) (C : ℝ) :
    U n m ρ b C = ∑ i ∈ Icc 1 n,
      (m i : ℝ) * max (max (max (A1 n m ρ b C i) (A2 n m ρ b C i)) (A3 n m b C i)) 0 := by
  unfold U
  refine sum_congr rfl fun i hi => ?_
  rw [DeltaC_eq_max (by exact_mod_cast hm i hi) (by exact_mod_cast hρ) hb]

lemma comb_le (f F : ℝ → ℝ) (sl : ℝ) (hf : ∀ C, f C = f 0 + sl * C) {x y p q : ℝ}
    (hx : f x ≤ F x) (hy : f y ≤ F y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    f (p * x + q * y) ≤ p * F x + q * F y := by
  have e : f (p * x + q * y) = p * f x + q * f y := by
    rw [hf (p * x + q * y), hf x, hf y]; linear_combination (-(f 0)) * hpq
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hq]

/-- `U` is convex. -/
theorem U_convexOn (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1) :
    ConvexOn ℝ Set.univ (U n m ρ b) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  rw [U_eq_max hb hm hρ, U_eq_max hb hm hρ, U_eq_max hb hm hρ, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast hm i hi
  have hm0 : (0 : ℝ) ≤ m i := by linarith
  set F := fun C => max (max (max (A1 n m ρ b C i) (A2 n m ρ b C i)) (A3 n m b C i)) (0 : ℝ)
    with hF
  have l1 : ∀ C, A1 n m ρ b C i ≤ F C := fun C =>
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have l2 : ∀ C, A2 n m ρ b C i ≤ F C := fun C =>
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have l3 : ∀ C, A3 n m b C i ≤ F C := fun C => (le_max_right _ _).trans (le_max_left _ _)
  have l0 : ∀ C, 0 ≤ F C := fun C => le_max_right _ _
  have h1 := comb_le (fun C => A1 n m ρ b C i) F (-(b + 2))
    (fun C => by show A1 n m ρ b C i = A1 n m ρ b 0 i + _ * C; rw [A1_shift 0 C, sub_zero])
    (l1 x) (l1 y) hp hq hpq
  have h2 := comb_le (fun C => A2 n m ρ b C i) F (-(((m i : ℝ) - ρ) / m i))
    (fun C => by show A2 n m ρ b C i = A2 n m ρ b 0 i + _ * C; rw [A2_shift hm1 0 C, sub_zero])
    (l2 x) (l2 y) hp hq hpq
  have h3 := comb_le (fun C => A3 n m b C i) F b
    (fun C => by show A3 n m b C i = A3 n m b 0 i + _ * C; rw [A3_shift 0 C, sub_zero])
    (l3 x) (l3 y) hp hq hpq
  have h0 : 0 ≤ p * F x + q * F y := add_nonneg (mul_nonneg hp (l0 x)) (mul_nonneg hq (l0 y))
  have key : F (p * x + q * y) ≤ p * F x + q * F y :=
    max_le (max_le (max_le h1 h2) h3) h0
  rw [hF] at key
  dsimp only at key
  nlinarith [mul_le_mul_of_nonneg_left key hm0]

/-- `U` is continuous. -/
theorem U_continuous (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1) :
    Continuous (U n m ρ b) := by
  have e : U n m ρ b = fun C => ∑ i ∈ Icc 1 n,
      (m i : ℝ) * max (max (max (A1 n m ρ b C i) (A2 n m ρ b C i)) (A3 n m b C i)) 0 :=
    funext (U_eq_max hb hm hρ)
  rw [e]
  unfold A1 A2 A3
  fun_prop

/-- `U` has a least value on `[0, N]`. -/
theorem exists_min_U (hb : 0 ≤ b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1) :
    ∃ C₀ ∈ Set.Icc (0 : ℝ) (N n m), ∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ U n m ρ b C :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (Nat.cast_nonneg _))
    (U_continuous hb hm hρ).continuousOn

/-- `Φ_β(C*) = U(C*)` when `β = 1` where `Δ_{C*} > 0` and `β = 0` where `Δ_{C*} < 0`. -/
lemma Phi_eq_U {β : ℕ → ℝ} {C₀ : ℝ} (h1 : ∀ i ∈ Icc 1 n, 0 < DeltaC n m ρ b C₀ i → β i = 1)
    (h0 : ∀ i ∈ Icc 1 n, DeltaC n m ρ b C₀ i < 0 → β i = 0) :
    Phi n m ρ b β C₀ = U n m ρ b C₀ := by
  unfold Phi U
  refine sum_congr rfl fun i hi => ?_
  rcases lt_trichotomy (DeltaC n m ρ b C₀ i) 0 with h | h | h
  · rw [h0 i hi h, max_eq_right h.le]; ring
  · rw [h]; simp
  · rw [h1 i hi h, max_eq_left h.le]; ring

/-- **Theorem `thm:decks`** (the certificate).  For every deck (`m i ≥ 1` cards of each rank
`i = 1..n`), both ways of dealing (`ρ = 1` without, `ρ = 0` with replacement) and every `b > 0`:
`U` is convex and piecewise linear (a sum of maxima of affine functions) and has a least value on
`[0, N]`; and for every minimiser `C*`,
* `γ_{C*}` is a strategy that concedes at most `U(C*)` against every strategy of the first player,
* there is a strategy `β` of the first player that depends only on the rank, bets with every card
  of the ranks with `Δ_{C*}(i) > 0` and with no card of the ranks with `Δ_{C*}(i) < 0`, randomises
  at no more than one rank, and wins at least `U(C*)` against every strategy of the second player.
So `U(C*) = min U` is the value of the game summed over the `N(N - ρ)` deals, `N(N-ρ)V`, and both
strategies are optimal.  Strategies may depend on the card, not only on its rank. -/
theorem thm_decks (hb : 0 < b) (hm : ∀ i ∈ Icc 1 n, 1 ≤ m i) (hρ : ρ ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 (N n m : ℝ)) (U n m ρ b) ∧
    (∀ C, U n m ρ b C = ∑ i ∈ Icc 1 n,
      (m i : ℝ) * max (max (max (A1 n m ρ b C i) (A2 n m ρ b C i)) (A3 n m b C i)) 0) ∧
    (∃ C₀ ∈ Set.Icc (0 : ℝ) (N n m), ∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ U n m ρ b C) ∧
    ∀ C₀ ∈ Set.Icc (0 : ℝ) (N n m), (∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ U n m ρ b C) →
      IsStrategy n m (gammaC n m C₀) ∧
      (∀ β, IsStrategy n m β → payoff n m ρ b β (gammaC n m C₀) ≤ U n m ρ b C₀) ∧
      ∃ β : ℕ → ℝ, IsStrategy n m (rankStrategy β) ∧
        (∀ γ, IsStrategy n m γ → U n m ρ b C₀ ≤ payoff n m ρ b (rankStrategy β) γ) ∧
        (∀ i ∈ Icc 1 n, 0 < DeltaC n m ρ b C₀ i → β i = 1) ∧
        (∀ i ∈ Icc 1 n, DeltaC n m ρ b C₀ i < 0 → β i = 0) ∧
        (∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, IsFrac (β i) → IsFrac (β j) → i = j) := by
  refine ⟨(U_convexOn hb.le hm hρ).subset (Set.subset_univ _) (convex_Icc _ _),
    U_eq_max hb.le hm hρ, exists_min_U hb.le hm hρ, fun C₀ hC₀ hmin => ?_⟩
  have hρ1 : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ
  refine ⟨gammaC_isStrategy hm C₀, fun β hβ => payoff_gammaC_le hm hC₀.1 hC₀.2 hβ, ?_⟩
  obtain ⟨β, hβ01, hβ1, hβ0, hfrac, hR, hL⟩ := exists_beta (Icc 1 n) (fun i => (m i : ℝ))
    (fun i => DeltaC n m ρ b C₀ i) (fun i => lamR n m ρ b C₀ i) (fun i => lamL n m ρ b C₀ i)
    (fun i _ => Nat.cast_nonneg _)
    (fun i hi => lamL_le_lamR (by exact_mod_cast hm i hi) hρ1 hb.le C₀)
    (C₀ < N n m) (0 < C₀)
    (fun h => slopeR_nonneg hm hC₀.1 hmin h) (fun h => slopeL_nonpos hm hC₀.2 hmin h)
  have hβs : IsStrategy n m (rankStrategy β) := fun c hc => hβ01 c.1 (mem_deck.1 hc).1
  refine ⟨β, hβs, fun γ hγ => ?_, hβ1, hβ0, hfrac⟩
  -- `Φ_β(C) ≥ U(C*)` on `[0, N]`
  have hPhi : ∀ C ∈ Set.Icc (0 : ℝ) (N n m), U n m ρ b C₀ ≤ Phi n m ρ b β C := by
    intro C hC
    have hE := Phi_eq_U hβ1 hβ0
    rcases le_total C₀ C with h | h
    · have key : Phi n m ρ b β C₀ + (∑ i ∈ Icc 1 n, (m i : ℝ) * β i * lamR n m ρ b C₀ i) *
          (C - C₀) ≤ Phi n m ρ b β C := by
        unfold Phi
        rw [sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have t := DeltaC_tangentR (by exact_mod_cast hm i hi) hρ1 hb.le (n := n) C₀ C
        have : 0 ≤ (m i : ℝ) * β i := mul_nonneg (Nat.cast_nonneg _) (hβ01 i hi).1
        nlinarith [mul_le_mul_of_nonneg_left t this]
      rcases h.lt_or_eq with h' | h'
      · have := hR (lt_of_lt_of_le h' hC.2)
        nlinarith
      · rw [← h', ← hE]
    · have key : Phi n m ρ b β C₀ + (∑ i ∈ Icc 1 n, (m i : ℝ) * β i * lamL n m ρ b C₀ i) *
          (C - C₀) ≤ Phi n m ρ b β C := by
        unfold Phi
        rw [sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have t := DeltaC_tangentL (by exact_mod_cast hm i hi) hρ1 hb.le (n := n) C₀ C
        have : 0 ≤ (m i : ℝ) * β i := mul_nonneg (Nat.cast_nonneg _) (hβ01 i hi).1
        nlinarith [mul_le_mul_of_nonneg_left t this]
      rcases h.lt_or_eq with h' | h'
      · have := hL (lt_of_le_of_lt hC.1 h')
        nlinarith
      · rw [h', ← hE]
  obtain ⟨k, hk, hle⟩ := exists_threshold_le hρ hb.le hm hβ01 hγ
  have hMk : (M n m k : ℝ) ≤ N n m := by rw [← M_zero]; exact_mod_cast M_le (Nat.zero_le k)
  exact (hPhi _ ⟨Nat.cast_nonneg _, hMk⟩).trans hle

/-! ### One card of each rank, no replacement: `U = U_n` of the companion note -/

lemma M_ones (n i : ℕ) : M n (fun _ => 1) i = n - i := by simp [M]

/-- With one card of each rank and no replacement, `φ_i = 2(n - i)`, `ψ_i = 2(n - i) + 1` and
`U` is the function `U_n` of the companion note (`VonNeumann.Un`), for `C ≥ 0`. -/
theorem U_ones_eq_Un (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    U n (fun _ => 1) 1 b C = VonNeumann.Un n b C := by
  rw [VonNeumann.Un_eq_sum hb hn hC, U]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  have hM : (M n (fun _ => 1) i : ℝ) = n - i := by
    rw [M_ones, Nat.cast_sub hi'.2]
  unfold DeltaC phi psi
  rw [hM]
  simp only [Nat.cast_one, one_mul, div_one, sub_self, zero_mul, zero_sub]
  have hni : (0 : ℝ) ≤ n - i := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi'.2
    linarith
  split_ifs with h1 h2
  · rw [max_eq_right (show C - 1 - 2 * ((n : ℝ) - i) ≤ 0 by linarith)]; ring
  · rw [max_eq_right (show 2 * ((n : ℝ) - i) - (b + 2) * C ≤ 0 by nlinarith),
      max_eq_right (show C - 1 - 2 * ((n : ℝ) - i) ≤ 0 by linarith),
      max_eq_right (show -(b * ((n : ℝ) - i)) ≤ 0 by nlinarith)]; ring
  · rw [max_eq_right (show 2 * ((n : ℝ) - i) - (b + 2) * C ≤ 0 by nlinarith)]
    rcases le_total (C - (2 * ((n : ℝ) - i) + 1)) 0 with h | h
    · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring

end real

end VNGeneral.Decks
