import KuhnLean.VNOpen.SimDefs

/-!
# The averaged strategy: its largest loss

The chapter "The averaged strategy" of the paper *Solutions to twenty-eight problems on von Neumann
poker*: the game with simultaneous bids and `S` hands of `SimDefs.lean`. **Hands are numbered
`0, …, S - 1`**; the hand `s` of the paper is the hand `s - 1` here, so that the hands `1, …, k` of
the paper are the hands `t < k`.

* `averaged a b k`: the averaged strategy with cut `k`.
* `avgD`, `avgJ`: the numbers `D` and `J` of the theorem.
* `avgLoss a b S k`: the largest loss `ℓ(k)` of the averaged strategy with cut `k`, the supremum of
  the losses against all strategies of the opponent.
* `thm_avg`: **Theorem oq:thm:avg.** The supremum is attained, so that `ℓ(k)` is the largest loss in
  the sense of `IsLargestLoss`, and it is given by the formulas of the paper.
* `isLargestLoss_averaged_iff`, `isGood_averaged_iff`: `L` is the largest loss if and only if
  `L = avgLoss a b S k`, and the strategy is good if and only if `avgLoss a b S k = 0`.

The proof is the one of the paper. With the hand `t < k` the opponent loses `a b (2 k - 2 t - 1)` by
bidding low and seeing instead of bidding high, and `(a + b) D` by bidding low and passing; with the
hand `t = k + j - 1`, `j ≥ 1`, the opponent loses nothing by the first, and by the second
`(a + b) (a (2 j - 1) + D)` (all numbers multiplied by `(a + b) S`). So a best reply is to bid low
and pass with the hands for which the second number is negative, and to bid high with the others.

The corollary is in `Avg.lean`.
-/

open Finset

noncomputable section

namespace VNOpen.Sim

/-- The averaged strategy with cut `k`: the hands `t < k` (the hands `1, …, k` of the paper) bid
high with probability `b / (a + b)` and otherwise bid low and pass, and the hands `t ≥ k` bid
high. -/
def averaged (a b : ℝ) (k : ℕ) : ℕ → Act → ℝ :=
  mk (fun t => if t < k then b / (a + b) else 1) (fun _ => 0)
    (fun t => if t < k then a / (a + b) else 0)

/-- The number `D = a k - (a - b) S`. -/
def avgD (a b : ℝ) (S k : ℕ) : ℝ := a * k - (a - b) * S

/-- `J`, the number of the `j ∈ {1, …, S - k}` with `a (2 j - 1) < -D`. -/
def avgJ (a b : ℝ) (S k : ℕ) : ℕ :=
  #((Icc 1 (S - k)).filter fun j : ℕ => a * (2 * j - 1) < -avgD a b S k)

/-- `ℓ(k)`, the largest loss of the averaged strategy with cut `k`. -/
def avgLoss (a b : ℝ) (S k : ℕ) : ℝ :=
  sSup {l | ∃ σ, IsMixed S σ ∧ l = -gain a b S (averaged a b k) σ}

namespace AvgAux

variable {a b : ℝ} {S k : ℕ}

lemma averaged_high (t : ℕ) : averaged a b k t .high = if t < k then b / (a + b) else 1 := rfl

lemma averaged_see (t : ℕ) : averaged a b k t .see = 0 := rfl

lemma averaged_pass (t : ℕ) : averaged a b k t .pass = if t < k then a / (a + b) else 0 := rfl

/-! ## Best replies, hand by hand -/

/-- A best reply, hand by hand, gives the largest loss. -/
lemma isLargestLoss_of_best (hS : 0 < S) (ρ : ℕ → Act → ℝ) (f : ℕ → Act)
    (hf : ∀ s < S, ∀ i, γ a b S ρ (f s) s ≤ γ a b S ρ i s) :
    IsLargestLoss a b S ρ (-((∑ s ∈ range S, γ a b S ρ (f s) s) / S)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  constructor
  · refine ⟨pureS f, isMixed_pureS S f, ?_⟩
    rw [gain_eq hS]
    congr 2
    refine sum_congr rfl fun s _ => ?_
    simp [pureS]
  · rintro l ⟨σ, hσ, rfl⟩
    rw [gain_eq hS, neg_le_neg_iff]
    refine (div_le_div_iff_of_pos_right hS').2 (sum_le_sum fun s hs => ?_)
    have hs := mem_range.1 hs
    calc γ a b S ρ (f s) s = ∑ i, γ a b S ρ (f s) s * σ s i := by
          rw [← mul_sum, (hσ s hs).2, mul_one]
      _ ≤ ∑ i, γ a b S ρ i s * σ s i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf s hs i) ((hσ s hs).1 i)

/-! ## The payments of the averaged strategy -/

lemma sum_cut_le (A B : ℝ) {n : ℕ} (h : n ≤ k) :
    ∑ t ∈ range n, (if t < k then A else B) = n * A := by
  rw [sum_congr rfl fun t ht => ite_eq_left (lt_of_lt_of_le (mem_range.1 ht) h)]
  simp

lemma sum_cut_ge (A B : ℝ) {n : ℕ} (h : k ≤ n) :
    ∑ t ∈ range n, (if t < k then A else B) = k * A + (n - k) * B := by
  rw [← sum_range_add_sum_Ico _ h, sum_cut_le A B le_rfl,
    sum_congr rfl fun t ht => ite_eq_right (not_lt.2 (mem_Ico.1 ht).1)]
  simp [Nat.cast_sub h]

lemma sum_cut_Ico (A B : ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ t ∈ Ico m n, (if t < k then A else B) =
      ∑ t ∈ range n, (if t < k then A else B) - ∑ t ∈ range m, (if t < k then A else B) :=
  sum_Ico_eq_sub _ h

/-- `(a + b) S γ_1^s` as sums of constants below and above the cut. -/
lemma high_sum (hc : a + b ≠ 0) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .high s) =
      ∑ t ∈ range s, (if t < k then -(2 * a * b) else -(a * (a + b))) -
        (if s < k then a * b else 0) +
        ∑ t ∈ Ico (s + 1) S, (if t < k then 0 else a * (a + b)) := by
  rw [S_γ_high _ hs, mul_add, mul_sub, mul_sum, mul_sum]
  simp only [averaged_high, averaged_see, averaged_pass]
  congr 1
  · congr 1
    · refine sum_congr rfl fun t _ => ?_
      split_ifs
      · field_simp; ring
      · ring
    · split_ifs
      · field_simp
      · ring
  · refine sum_congr rfl fun t _ => ?_
    split_ifs
    · field_simp; ring
    · ring

/-- `(a + b) S γ_2^s` as sums of constants below and above the cut. -/
lemma see_sum (hc : a + b ≠ 0) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .see s) =
      ∑ t ∈ range s, (if t < k then -(2 * a * b) else -(a * (a + b))) +
        ∑ t ∈ Ico (s + 1) S, (if t < k then 2 * a * b else a * (a + b)) := by
  rw [S_γ_see _ hs, mul_add, mul_sum, mul_sum]
  simp only [averaged_high, averaged_see, averaged_pass]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    split_ifs
    · field_simp; ring
    · ring
  · refine sum_congr rfl fun t _ => ?_
    split_ifs
    · field_simp; ring
    · ring

/-- `(a + b) S γ_3^s` as sums of constants below and above the cut. -/
lemma pass_sum (hc : a + b ≠ 0) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .pass s) =
      ∑ t ∈ range s, (if t < k then b * b - a * b else b * (a + b)) +
        (if s < k then b * b else b * (a + b)) +
        ∑ t ∈ Ico (s + 1) S, (if t < k then b * (a + b) else b * (a + b)) := by
  rw [S_γ_pass _ hs, mul_add, mul_add, mul_sum, mul_sum]
  simp only [averaged_high, averaged_see, averaged_pass]
  congr 1
  · congr 1
    · refine sum_congr rfl fun t _ => ?_
      split_ifs
      · field_simp; ring
      · ring
    · split_ifs
      · field_simp
      · ring
  · refine sum_congr rfl fun t _ => ?_
    split_ifs
    · field_simp; ring
    · ring

/-- The opponent holds a hand below the cut and bids high. -/
lemma high_below (hc : a + b ≠ 0) (hk : k ≤ S) {s : ℕ} (hs : s < k) :
    (a + b) * (S * γ a b S (averaged a b k) .high s) =
      a * (a + b) * (S - k) - a * b - 2 * a * b * s := by
  have hs' : s < S := by omega
  rw [high_sum hc hs', sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_le _ _ hs.le,
    sum_cut_ge _ _ hk, sum_cut_le _ _ (by omega : s + 1 ≤ k), ite_eq_left hs]
  ring

/-- The opponent holds a hand below the cut, bids low and sees. -/
lemma see_below (hc : a + b ≠ 0) (hk : k ≤ S) {s : ℕ} (hs : s < k) :
    (a + b) * (S * γ a b S (averaged a b k) .see s) =
      a * (a + b) * (S - k) - a * b - 2 * a * b * s + a * b * (2 * k - 1 - 2 * s) := by
  have hs' : s < S := by omega
  rw [see_sum hc hs', sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_le _ _ hs.le,
    sum_cut_ge _ _ hk, sum_cut_le _ _ (by omega : s + 1 ≤ k)]
  push_cast
  ring

/-- The opponent holds a hand below the cut, bids low and passes. -/
lemma pass_below (hc : a + b ≠ 0) (hk : k ≤ S) {s : ℕ} (hs : s < k) :
    (a + b) * (S * γ a b S (averaged a b k) .pass s) =
      a * (a + b) * (S - k) - a * b - 2 * a * b * s + (a + b) * avgD a b S k := by
  have hs' : s < S := by omega
  rw [pass_sum hc hs', sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_le _ _ hs.le,
    sum_cut_ge _ _ hk, sum_cut_le _ _ (by omega : s + 1 ≤ k), ite_eq_left hs]
  unfold avgD
  push_cast
  ring

/-- The opponent holds a hand above the cut and bids high. -/
lemma high_above (hc : a + b ≠ 0) {s : ℕ} (hk : k ≤ s) (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .high s) =
      a * (a + b) * (S - 1 - 2 * s + k) - 2 * a * b * k := by
  rw [high_sum hc hs, sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_ge _ _ hk,
    sum_cut_ge _ _ (by omega : k ≤ S), sum_cut_ge _ _ (by omega : k ≤ s + 1),
    ite_eq_right (not_lt.2 hk)]
  push_cast
  ring

/-- The opponent holds a hand above the cut, bids low and sees. -/
lemma see_above (hc : a + b ≠ 0) {s : ℕ} (hk : k ≤ s) (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .see s) =
      a * (a + b) * (S - 1 - 2 * s + k) - 2 * a * b * k := by
  rw [see_sum hc hs, sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_ge _ _ hk,
    sum_cut_ge _ _ (by omega : k ≤ S), sum_cut_ge _ _ (by omega : k ≤ s + 1)]
  push_cast
  ring

/-- The opponent holds a hand above the cut, bids low and passes. -/
lemma pass_above (hc : a + b ≠ 0) {s : ℕ} (hk : k ≤ s) (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .pass s) =
      a * (a + b) * (S - 1 - 2 * s + k) - 2 * a * b * k +
        (a + b) * (a * (2 * (s - k) + 1) + avgD a b S k) := by
  rw [pass_sum hc hs, sum_cut_Ico _ _ (by omega : s + 1 ≤ S), sum_cut_ge _ _ hk,
    sum_cut_ge _ _ (by omega : k ≤ S), sum_cut_ge _ _ (by omega : k ≤ s + 1),
    ite_eq_right (not_lt.2 hk)]
  unfold avgD
  push_cast
  ring

/-! ## The best reply -/

/-- `S (γ_3^s - γ_1^s)`: what the opponent who holds `s` loses by bidding low and passing instead of
bidding high. -/
def gap (a b : ℝ) (S k s : ℕ) : ℝ :=
  if s < k then avgD a b S k else a * (2 * ((s : ℝ) - k) + 1) + avgD a b S k

lemma pass_eq (hc : a + b ≠ 0) (hk : k ≤ S) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .pass s) =
      (a + b) * (S * γ a b S (averaged a b k) .high s) + (a + b) * gap a b S k s := by
  unfold gap
  split_ifs with h
  · rw [pass_below hc hk h, high_below hc hk h]
  · rw [pass_above hc (not_lt.1 h) hs, high_above hc (not_lt.1 h) hs]

/-- Bidding low and seeing is never better than bidding high. -/
lemma see_ge (hb : 0 < b) (hab : b < a) (hk : k ≤ S) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) .high s) ≤
      (a + b) * (S * γ a b S (averaged a b k) .see s) := by
  have hc : a + b ≠ 0 := by linarith
  by_cases h : s < k
  · rw [see_below hc hk h, high_below hc hk h]
    have h1 : (s : ℝ) + 1 ≤ k := by exact_mod_cast h
    have h2 : 0 ≤ a * b * (2 * (k : ℝ) - 1 - 2 * s) :=
      mul_nonneg (mul_pos (by linarith) hb).le (by linarith)
    linarith
  · rw [see_above hc (not_lt.1 h) hs, high_above hc (not_lt.1 h) hs]

/-- A best reply to the averaged strategy: bid low and pass where this is better than bidding high,
and bid high otherwise. -/
def reply (a b : ℝ) (S k s : ℕ) : Act := if gap a b S k s < 0 then .pass else .high

lemma reply_eq (hc : a + b ≠ 0) (hk : k ≤ S) {s : ℕ} (hs : s < S) :
    (a + b) * (S * γ a b S (averaged a b k) (reply a b S k s) s) =
      (a + b) * (S * γ a b S (averaged a b k) .high s) + (a + b) * min 0 (gap a b S k s) := by
  unfold reply
  split_ifs with h
  · rw [pass_eq hc hk hs, min_eq_right h.le]
  · rw [min_eq_left (not_lt.1 h)]; ring

lemma reply_best (hb : 0 < b) (hab : b < a) (hk : k ≤ S) {s : ℕ} (hs : s < S) (i : Act) :
    γ a b S (averaged a b k) (reply a b S k s) s ≤ γ a b S (averaged a b k) i s := by
  have hc : 0 < a + b := by linarith
  have hS : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ hc) hS
  rw [reply_eq hc.ne' hk hs]
  have h1 : (a + b) * min 0 (gap a b S k s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc.le (min_le_left _ _)
  have h2 : (a + b) * min 0 (gap a b S k s) ≤ (a + b) * gap a b S k s :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
  cases i
  · linarith
  · have := see_ge hb hab hk hs
    linarith
  · rw [pass_eq hc.ne' hk hs]
    linarith

/-! ## The sums -/

lemma sum_affine (A B : ℝ) (n : ℕ) :
    ∑ s ∈ range n, (A + B * s) = n * A + B * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `∑ h_t = -a k D`. -/
lemma sum_high (hc : a + b ≠ 0) (hk : k ≤ S) :
    ∑ s ∈ range S, (a + b) * (S * γ a b S (averaged a b k) .high s) = -a * k * avgD a b S k := by
  rw [← sum_range_add_sum_Ico _ hk]
  have e1 : ∑ s ∈ range k, (a + b) * (S * γ a b S (averaged a b k) .high s) =
      ∑ s ∈ range k, ((a * (a + b) * (S - k) - a * b) + (-(2 * a * b)) * (s : ℝ)) := by
    refine sum_congr rfl fun s hs => ?_
    rw [high_below hc hk (mem_range.1 hs)]; ring
  have e2 : ∑ s ∈ Ico k S, (a + b) * (S * γ a b S (averaged a b k) .high s) =
      ∑ s ∈ Ico k S, ((a * (a + b) * (S - 1 + k) - 2 * a * b * k) +
        (-(2 * a * (a + b))) * (s : ℝ)) := by
    refine sum_congr rfl fun s hs => ?_
    rw [high_above hc (mem_Ico.1 hs).1 (mem_Ico.1 hs).2]; ring
  rw [e1, e2, sum_Ico_eq_sub _ hk, sum_affine, sum_affine, sum_affine]
  unfold avgD
  ring

/-- The `j ∈ {1, …, n}` with `a (2 j - 1) < x` are the numbers `1, …, J`, with `J` their number. -/
lemma filter_eq (ha : 0 < a) (x : ℝ) (n : ℕ) :
    ((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < x) =
      Icc 1 #((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : a * (2 * ((n + 1 : ℕ) : ℝ) - 1) < x
    · have hall : ((Icc 1 (n + 1)).filter fun j : ℕ => a * (2 * j - 1) < x) = Icc 1 (n + 1) := by
        refine filter_true_of_mem fun j hj => lt_of_le_of_lt ?_ h
        have : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.1 hj).2
        exact mul_le_mul_of_nonneg_left (by linarith) ha.le
      rw [hall, Nat.card_Icc]
      simp
    · have hsame : ((Icc 1 (n + 1)).filter fun j : ℕ => a * (2 * j - 1) < x) =
          ((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < x) := by
        rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), filter_insert,
          ite_eq_right h]
      rw [hsame, ← ih]

/-- `∑_{j ≤ n} min (0, a (2 j - 1) + x) = J (a J + x)`. -/
lemma sum_min (ha : 0 < a) (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, min 0 (a * (2 * (j : ℝ) + 1) + x) =
      (#((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < -x) : ℝ) *
        (a * #((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < -x) + x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : a * (2 * ((n + 1 : ℕ) : ℝ) - 1) < -x
    · have hall : ∀ m ≤ n + 1, ((Icc 1 m).filter fun j : ℕ => a * (2 * j - 1) < -x) =
          Icc 1 m := by
        intro m hm
        refine filter_true_of_mem fun j hj => lt_of_le_of_lt ?_ h
        have : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.1 hj).2.trans hm
        exact mul_le_mul_of_nonneg_left (by linarith) ha.le
      rw [hall n (by omega), hall (n + 1) le_rfl, Nat.card_Icc, Nat.card_Icc, min_eq_right]
      · push_cast
        ring
      · push_cast at h
        linarith
    · have hsame : ((Icc 1 (n + 1)).filter fun j : ℕ => a * (2 * j - 1) < -x) =
          ((Icc 1 n).filter fun j : ℕ => a * (2 * j - 1) < -x) := by
        rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), filter_insert,
          ite_eq_right h]
      rw [hsame, min_eq_left, add_zero]
      push_cast at h
      linarith

/-- The sum of the minima over the hands of the opponent. -/
lemma sum_gap (ha : 0 < a) (hk : k ≤ S) :
    ∑ s ∈ range S, min 0 (gap a b S k s) =
      k * min 0 (avgD a b S k) + avgJ a b S k * (a * avgJ a b S k + avgD a b S k) := by
  rw [← sum_range_add_sum_Ico _ hk]
  congr 1
  · rw [sum_congr rfl fun s hs => by
      rw [show gap a b S k s = avgD a b S k from ite_eq_left (mem_range.1 hs)]]
    simp
  · rw [sum_Ico_eq_sum_range]
    have : ∀ j ∈ range (S - k), min 0 (gap a b S k (k + j)) =
        min 0 (a * (2 * (j : ℝ) + 1) + avgD a b S k) := by
      intro j _
      rw [show gap a b S k (k + j) = a * (2 * (((k + j : ℕ) : ℝ) - k) + 1) + avgD a b S k from
        ite_eq_right (by omega)]
      push_cast
      ring_nf
    rw [sum_congr rfl this, sum_min ha]
    rfl

/-- The sum of the totals of the best reply. -/
lemma sum_reply (hb : 0 < b) (hab : b < a) (hk : k ≤ S) :
    (a + b) * (S * ∑ s ∈ range S, γ a b S (averaged a b k) (reply a b S k s) s) =
      -a * k * avgD a b S k + (a + b) * (k * min 0 (avgD a b S k) +
        avgJ a b S k * (a * avgJ a b S k + avgD a b S k)) := by
  have hc : a + b ≠ 0 := by linarith
  rw [mul_sum, mul_sum, ← sum_high hc hk, ← sum_gap (by linarith) hk, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s hs => reply_eq hc hk (mem_range.1 hs)

lemma avgJ_eq_zero (ha : 0 < a) (h : 0 ≤ avgD a b S k) : avgJ a b S k = 0 := by
  unfold avgJ
  rw [card_eq_zero, filter_eq_empty_iff]
  intro j hj
  have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  rw [not_lt]
  have : 0 ≤ a * (2 * (j : ℝ) - 1) := mul_nonneg ha.le (by linarith)
  linarith

/-- The formulas of the theorem. -/
def formula (a b : ℝ) (S k : ℕ) : ℝ :=
  if 0 ≤ avgD a b S k then a * k * avgD a b S k / ((a + b) * (S : ℝ) ^ 2)
  else (-b * k * avgD a b S k +
    (a + b) * avgJ a b S k * (-avgD a b S k - a * avgJ a b S k)) / ((a + b) * (S : ℝ) ^ 2)

/-- The largest loss is given by the formulas. -/
theorem isLargestLoss_formula (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    IsLargestLoss a b S (averaged a b k) (formula a b S k) := by
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h := isLargestLoss_of_best hS (averaged a b k) (reply a b S k)
    fun s hs i => reply_best hb hab hk hs i
  convert h using 1
  have e := sum_reply hb hab hk
  set T := ∑ s ∈ range S, γ a b S (averaged a b k) (reply a b S k s) s
  unfold formula
  split_ifs with h0
  · rw [min_eq_left h0, avgJ_eq_zero (by linarith) h0] at e
    rw [div_eq_iff (by positivity)]
    field_simp
    push_cast at e
    linear_combination e
  · rw [min_eq_right (not_le.1 h0).le] at e
    rw [div_eq_iff (by positivity)]
    field_simp
    linear_combination e

lemma avgLoss_eq (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    avgLoss a b S k = formula a b S k :=
  (isLargestLoss_formula hb hab hS hk).csSup_eq

end AvgAux

open AvgAux

variable {a b : ℝ} {S k : ℕ}

/-- The averaged strategy is a strategy. -/
theorem isMixed_averaged (hb : 0 < b) (hab : b < a) (S k : ℕ) : IsMixed S (averaged a b k) := by
  intro t _
  have hc : 0 < a + b := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · cases i
    · rw [averaged_high]; split_ifs
      · exact (div_pos hb hc).le
      · exact zero_le_one
    · rw [averaged_see]
    · rw [averaged_pass]; split_ifs
      · exact (div_pos (by linarith) hc).le
      · exact le_rfl
  · rw [sum_act, averaged_high, averaged_see, averaged_pass]
    split_ifs
    · field_simp; ring
    · norm_num

/-- **Theorem oq:thm:avg.** Let `a > b > 0`, `S ≥ 1` and `0 ≤ k ≤ S`. The averaged strategy with cut
`k` has a largest loss, `ℓ(k) = avgLoss a b S k`. Let `D = a k - (a - b) S`. If `D ≥ 0`, then
`ℓ(k) = a k D / ((a + b) S²)`. If `D < 0`, let `J` be the number of the `j ∈ {1, …, S - k}` with
`a (2 j - 1) < -D`; then `ℓ(k) = (-b k D + (a + b) J (-D - a J)) / ((a + b) S²)`. -/
theorem thm_avg (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    IsLargestLoss a b S (averaged a b k) (avgLoss a b S k) ∧
      (0 ≤ avgD a b S k →
        avgLoss a b S k = a * k * avgD a b S k / ((a + b) * (S : ℝ) ^ 2)) ∧
      (avgD a b S k < 0 →
        avgLoss a b S k = (-b * k * avgD a b S k +
          (a + b) * avgJ a b S k * (-avgD a b S k - a * avgJ a b S k)) /
            ((a + b) * (S : ℝ) ^ 2)) := by
  rw [avgLoss_eq hb hab hS hk]
  refine ⟨isLargestLoss_formula hb hab hS hk, fun h => ?_, fun h => ?_⟩
  · exact ite_eq_left h
  · exact ite_eq_right (not_le.2 h)

/-- The largest loss is unique. -/
theorem isLargestLoss_averaged_iff (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) {L : ℝ} :
    IsLargestLoss a b S (averaged a b k) L ↔ L = avgLoss a b S k :=
  ⟨fun h => h.unique (thm_avg hb hab hS hk).1, fun h => h ▸ (thm_avg hb hab hS hk).1⟩

/-- The largest loss is not negative. -/
theorem avgLoss_nonneg (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    0 ≤ avgLoss a b S k := by
  refine (thm_avg hb hab hS hk).1.2 ⟨averaged a b k, isMixed_averaged hb hab S k, ?_⟩
  unfold gain
  rw [payW_self]
  simp

/-- The averaged strategy is good if and only if its largest loss is `0`. -/
theorem isGood_averaged_iff (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    IsGood a b S (averaged a b k) ↔ avgLoss a b S k = 0 := by
  have h := (thm_avg hb hab hS hk).1
  constructor
  · rintro ⟨-, hg⟩
    refine le_antisymm ?_ (avgLoss_nonneg hb hab hS hk)
    obtain ⟨σ, hσ, e⟩ := h.1
    rw [e]
    linarith [hg σ hσ]
  · intro h0
    refine ⟨isMixed_averaged hb hab S k, fun σ hσ => ?_⟩
    have := h.2 ⟨σ, hσ, rfl⟩
    rw [h0] at this
    linarith

end VNOpen.Sim
