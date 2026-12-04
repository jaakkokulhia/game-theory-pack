import KuhnLean.VNGeneral.BetsCommon

/-!
# Several bet sizes, the deck of `n` cards: Theorem `thm:bets` (c)

The deck consists of the cards `1, …, n`, dealt without replacement; all `n(n-1)` ordered deals
are counted, so `payoff` is `n(n-1)` times the first player's expected winnings.  As in the proof
of the paper, a card is identified with the number `j ∈ {0, …, n-1}` of higher cards in the deck
(the card `n - j`): the card `j` beats the card `d` if and only if `j < d`.

The first player checks or bets one of `b 1 < ⋯ < b k` (`IsBets k b`, with `b 0 = 0`); a strategy
of the first player gives the probabilities `β i j ≥ 0` of the bets `b i`, `i ∈ [1, k]`, with
`∑_i β i j ≤ 1`.  A strategy of the second player gives the probability `γ i d ∈ [0,1]` with
which the second player calls the bet `b i` with the card `d`.
-/

namespace VNGeneral.BetsDeck

open Finset VNGeneral.BetsCommon

/-! ### The game -/

/-- `+1` if the first player's card `j` is higher (fewer higher cards), `-1` if lower. -/
def sgn (j d : ℕ) : ℝ := if j < d then 1 else if d < j then -1 else 0

/-- A strategy of the first player. -/
def IsStrat1 (n k : ℕ) (β : ℕ → ℕ → ℝ) : Prop :=
  ∀ j ∈ range n, (∀ i ∈ Icc 1 k, 0 ≤ β i j) ∧ ∑ i ∈ Icc 1 k, β i j ≤ 1

/-- A strategy of the second player. -/
def IsStrat2 (n k : ℕ) (γ : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 k, ∀ d ∈ range n, 0 ≤ γ i d ∧ γ i d ≤ 1

/-- A pure strategy (of either player): all probabilities are `0` or `1`. -/
def IsPure (n k : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 k, ∀ j ∈ range n, f i j = 0 ∨ f i j = 1

/-- The first player's expected winnings on the deal `(j, d)`. -/
def dealPay (k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℕ → ℝ) (j d : ℕ) : ℝ :=
  (1 - ∑ i ∈ Icc 1 k, β i j) * sgn j d +
    ∑ i ∈ Icc 1 k, β i j * ((1 - γ i d) + γ i d * ((1 + b i) * sgn j d))

/-- The first player's winnings summed over the `n(n-1)` ordered deals. -/
def payoff (n k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, ∑ d ∈ range n, if j = d then 0 else dealPay k b β γ j d

/-- An equilibrium: each strategy is a best reply to the other (against all mixed strategies). -/
def IsEquilibrium (n k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℕ → ℝ) : Prop :=
  IsStrat1 n k β ∧ IsStrat2 n k γ ∧
    (∀ β', IsStrat1 n k β' → payoff n k b β' γ ≤ payoff n k b β γ) ∧
    (∀ γ', IsStrat2 n k γ' → payoff n k b β γ ≤ payoff n k b β γ')

/-- What betting `bi` rather than checking with the card `j` gains, summed over the second player's cards, against
the calling probabilities `g`. -/
def betGain (n : ℕ) (bi : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ d ∈ range n, if d < j then 2 - (bi + 2) * g d else if j < d then bi * g d else 0

/-- What calling the bet `bi` rather than folding with the card `d` changes the first player's
total by, against the betting probabilities `f` of that bet. -/
def callGain (n : ℕ) (bi : ℝ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ range n, if j < d then bi * f j else if d < j then -((bi + 2) * f j) else 0

/-- The first player's total when the first player never bets: `0` by symmetry. -/
lemma showdown_total (n : ℕ) : ∑ j ∈ range n, ∑ d ∈ range n, (if j = d then 0 else sgn j d) = 0 := by
  have h : ∑ j ∈ range n, ∑ d ∈ range n, (if j = d then 0 else sgn j d) =
      -∑ j ∈ range n, ∑ d ∈ range n, (if j = d then 0 else sgn j d) := by
    conv_rhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold sgn
    split_ifs <;> first | omega | norm_num
  linarith

/-- Lemma `lem:comparisons` (a), (c) for the deck: the first player's total is the sum of the gains
of the first player's bets. -/
lemma payoff_eq_bet (n k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℕ → ℝ) :
    payoff n k b β γ = ∑ j ∈ range n, ∑ i ∈ Icc 1 k, β i j * betGain n (b i) (γ i) j := by
  have h1 : ∀ j d, (if j = d then (0 : ℝ) else dealPay k b β γ j d) =
      (if j = d then 0 else sgn j d) + ∑ i ∈ Icc 1 k, β i j *
        (if d < j then 2 - (b i + 2) * γ i d else if j < d then b i * γ i d else 0) := by
    intro j d
    unfold dealPay
    by_cases hjd : j = d
    · simp [hjd]
    · rw [if_neg hjd, if_neg hjd, sub_mul, one_mul, sum_mul, sub_eq_add_neg, add_assoc,
        ← sum_neg_distrib, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold sgn
      split_ifs <;> first | omega | ring
  unfold payoff
  simp_rw [h1, sum_add_distrib, showdown_total, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [betGain, mul_sum]

/-- Lemma `lem:comparisons` (b), (c) for the deck. -/
lemma payoff_eq_call (n k : ℕ) (b : ℕ → ℝ) (β γ : ℕ → ℕ → ℝ) :
    payoff n k b β γ = ∑ j ∈ range n, ∑ d ∈ range n,
        (if j = d then 0 else (1 - ∑ i ∈ Icc 1 k, β i j) * sgn j d + ∑ i ∈ Icc 1 k, β i j) +
      ∑ i ∈ Icc 1 k, ∑ d ∈ range n, γ i d * callGain n (b i) (β i) d := by
  have h1 : ∀ j d, (if j = d then (0 : ℝ) else dealPay k b β γ j d) =
      (if j = d then 0 else (1 - ∑ i ∈ Icc 1 k, β i j) * sgn j d + ∑ i ∈ Icc 1 k, β i j) +
        ∑ i ∈ Icc 1 k, γ i d *
          (if j < d then b i * β i j else if d < j then -((b i + 2) * β i j) else 0) := by
    intro j d
    unfold dealPay
    by_cases hjd : j = d
    · simp [hjd]
    · rw [if_neg hjd, if_neg hjd, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold sgn
      split_ifs <;> first | omega | ring
  unfold payoff
  simp_rw [h1, sum_add_distrib]
  congr 1
  simp_rw [callGain, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun d _ => sum_comm]
  rw [sum_comm]

lemma payoff_sub_beta (n k : ℕ) (b : ℕ → ℝ) (β β' γ : ℕ → ℕ → ℝ) :
    payoff n k b β' γ - payoff n k b β γ =
      ∑ j ∈ range n, (∑ i ∈ Icc 1 k, β' i j * betGain n (b i) (γ i) j -
        ∑ i ∈ Icc 1 k, β i j * betGain n (b i) (γ i) j) := by
  rw [payoff_eq_bet, payoff_eq_bet, sum_sub_distrib]

lemma payoff_sub_gamma (n k : ℕ) (b : ℕ → ℝ) (β γ γ' : ℕ → ℕ → ℝ) :
    payoff n k b β γ' - payoff n k b β γ =
      ∑ i ∈ Icc 1 k, ∑ d ∈ range n, (γ' i d - γ i d) * callGain n (b i) (β i) d := by
  rw [payoff_eq_call, payoff_eq_call n k b β γ, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

/-! ### Counting lemmas -/

lemma sum_ite_lt (n j : ℕ) (hj : j ≤ n) :
    ∑ d ∈ range n, (if d < j then (1 : ℝ) else 0) = j := by
  rw [sum_boole]
  have : (range n).filter (fun d => d < j) = range j := by
    ext d; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

/-- The decomposition of a total over the cards into the cards above, the card itself and the
cards below. -/
lemma sum_split3 (n j : ℕ) (hj : j < n) (g : ℕ → ℝ) :
    ∑ d ∈ range n, g d = ∑ d ∈ range n, (if d < j then g d else 0) + g j +
      ∑ d ∈ range n, (if j < d then g d else 0) := by
  have h : ∀ d ∈ range n, g d = (if d < j then g d else 0) + (if d = j then g d else 0) +
      (if j < d then g d else 0) := by
    intro d _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_ite_eq' (range n) j g,
    if_pos (mem_range.2 hj)]

/-! ### The gains against an arbitrary strategy and against a threshold strategy -/

/-- Against calling probabilities `g` with total `C`, the bet `bi ≥ 0` with the card `j` gains
at least `2j - (bi+2)C` and at least `bi (C - 1 - 2j)` (the proof of Theorem `thm:decks`). -/
lemma betGain_ge {n : ℕ} {bi : ℝ} (hbi : 0 ≤ bi) {g : ℕ → ℝ}
    (hg : ∀ d ∈ range n, 0 ≤ g d ∧ g d ≤ 1) {j : ℕ} (hj : j < n) :
    2 * j - (bi + 2) * (∑ d ∈ range n, g d) ≤ betGain n bi g j ∧
      bi * ((∑ d ∈ range n, g d) - 1 - 2 * j) ≤ betGain n bi g j := by
  set A := ∑ d ∈ range n, (if d < j then g d else 0)
  set B := ∑ d ∈ range n, (if j < d then g d else 0)
  have hC := sum_split3 n j hj g
  have hG : betGain n bi g j = 2 * j - (bi + 2) * A + bi * B := by
    have h : ∀ d ∈ range n, (if d < j then 2 - (bi + 2) * g d else if j < d then bi * g d else 0) =
        2 * (if d < j then (1 : ℝ) else 0) - (bi + 2) * (if d < j then g d else 0) +
          bi * (if j < d then g d else 0) := by
      intro d _
      split_ifs <;> first | omega | ring
    rw [betGain, sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sum_ite_lt n j hj.le]
  have hA0 : 0 ≤ A := sum_nonneg fun d hd => by split_ifs; exacts [(hg d hd).1, le_rfl]
  have hB0 : 0 ≤ B := sum_nonneg fun d hd => by split_ifs; exacts [(hg d hd).1, le_rfl]
  have hAj : A ≤ j := by
    rw [← sum_ite_lt n j hj.le]
    exact sum_le_sum fun d hd => by split_ifs; exacts [(hg d hd).2, le_rfl]
  have hgj := hg j (mem_range.2 hj)
  rw [hC, hG]
  constructor
  · nlinarith [mul_nonneg hbi hB0, mul_nonneg hbi hgj.1]
  · nlinarith [mul_nonneg hbi (sub_nonneg.2 hAj), mul_nonneg hbi (sub_nonneg.2 hgj.2)]

/-- The threshold strategy that calls with the `C` highest cards, the next card with the
fractional probability: card `d` calls with probability `max 0 (min 1 (C - d))`. -/
noncomputable def topCall (C : ℝ) (d : ℕ) : ℝ := max 0 (min 1 (C - d))

lemma topCall_mem (C : ℝ) (d : ℕ) : 0 ≤ topCall C d ∧ topCall C d ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma sum_topCall {C : ℝ} (hC : 0 ≤ C) : ∀ m : ℕ, ∑ d ∈ range m, topCall C d = min C m
  | 0 => by simp [hC]
  | m + 1 => by
    rw [sum_range_succ, sum_topCall hC m, topCall]
    push_cast
    rcases le_total C m with h | h
    · have h0 : max 0 (min 1 (C - m)) = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
      rw [h0, min_eq_left h, min_eq_left (by linarith : C ≤ m + 1)]; ring
    · rw [min_eq_right h]
      rcases le_total C (m + 1) with h' | h'
      · rw [min_eq_left h', min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right h', min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- Against the threshold strategy with total `C ∈ [0, n]`, the bet `bi ≥ 0` gains at most
`max(0, 2j - (bi+2)C, bi (C - 1 - 2j))`. -/
lemma betGain_topCall_le {n : ℕ} {bi C : ℝ} (hbi : 0 ≤ bi) (hC0 : 0 ≤ C) (hCn : C ≤ n) {j : ℕ}
    (hj : j < n) :
    betGain n bi (topCall C) j ≤ max 0 (max (2 * j - (bi + 2) * C) (bi * (C - 1 - 2 * j))) := by
  set A := ∑ d ∈ range n, (if d < j then topCall C d else 0)
  set B := ∑ d ∈ range n, (if j < d then topCall C d else 0)
  have hC := sum_split3 n j hj (topCall C)
  have hG : betGain n bi (topCall C) j = 2 * j - (bi + 2) * A + bi * B := by
    have h : ∀ d ∈ range n, (if d < j then 2 - (bi + 2) * topCall C d
        else if j < d then bi * topCall C d else 0) =
        2 * (if d < j then (1 : ℝ) else 0) - (bi + 2) * (if d < j then topCall C d else 0) +
          bi * (if j < d then topCall C d else 0) := by
      intro d _
      split_ifs <;> first | omega | ring
    rw [betGain, sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sum_ite_lt n j hj.le]
  have hA : A = min C j := by
    rw [← sum_topCall hC0 j]
    show (∑ d ∈ range n, if d < j then topCall C d else 0) = _
    rw [← sum_filter]
    congr 1
    ext d; simp only [mem_filter, mem_range]; omega
  rw [sum_topCall hC0 n, min_eq_left hCn] at hC
  rw [hG]
  have hB : B = C - A - topCall C j := by linarith
  rw [hB, hA, topCall]
  rcases le_total C j with h | h
  · rw [min_eq_left h, min_eq_right (by linarith : C - j ≤ 1), max_eq_left (by linarith)]
    apply le_max_of_le_right; apply le_max_of_le_left; linarith
  · rw [min_eq_right h]
    rcases le_total C (j + 1) with h' | h'
    · rw [min_eq_right (by linarith : C - j ≤ 1), max_eq_right (by linarith)]
      apply le_max_of_le_left
      nlinarith [mul_nonneg hbi (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · rw [min_eq_left (by linarith : 1 ≤ C - j), max_eq_right (by norm_num)]
      apply le_max_of_le_right; apply le_max_of_le_right; linarith

/-! ### Theorem `thm:bets` (c): the value -/

/-- The function minimised in Theorem `thm:bets` (c):
`∑_{j=0}^{n-1} max{0, 2j - λ, max_i b_i (λ/(b_i+2) - 1 - 2j)}`. -/
noncomputable def Udeck (n k : ℕ) (b : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j ∈ range n, bestOf (max 0 (2 * j - lam)) (fun i => b i * (lam / (b i + 2) - 1 - 2 * j)) k

/-- The second player's strategy of the theorem: the second player calls the bet `b_i` with the `λ/(b_i+2)`
highest cards, the next card with the fractional probability. -/
noncomputable def gammaLam (b : ℕ → ℝ) (lam : ℝ) (i d : ℕ) : ℝ := topCall (lam / (b i + 2)) d

lemma continuous_Udeck (n k : ℕ) (b : ℕ → ℝ) : Continuous (Udeck n k b) := by
  unfold Udeck
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_bestOf (continuous_const.max (continuous_const.sub continuous_id))
    (fun i => continuous_const.mul (((continuous_id.div_const _).sub continuous_const).sub
      continuous_const)) k

/-- The minimum in Theorem `thm:bets` (c) exists. -/
theorem exists_min_Udeck (n k : ℕ) (b : ℕ → ℝ) (hb : IsBets k b) (hk : 1 ≤ k) :
    ∃ lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n), IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lam := by
  have h1 := hb.nonneg (show 1 ≤ k from hk)
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by positivity))
    (continuous_Udeck n k b).continuousOn

/-- Against `γ^λ` with `0 ≤ λ ≤ (b_1+2)n`, every strategy of the first player wins at most
`Udeck λ` in total. -/
theorem payoff_gammaLam_le {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (_hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) {β : ℕ → ℕ → ℝ} (hβ : IsStrat1 n k β) :
    payoff n k b β (gammaLam b lam) ≤ Udeck n k b lam := by
  rw [payoff_eq_bet, Udeck]
  refine sum_le_sum fun j hj => ?_
  have hjn : j < n := mem_range.1 hj
  apply sum_mul_le_of_le (le_trans (le_max_left _ _) (base_le_bestOf _ _ k)) (hβ j hj).1 (hβ j hj).2
  intro i hi
  rw [mem_Icc] at hi
  have hbi := hb.nonneg hi.2
  have hb1 := hb.le_of_le hi.1 hi.2
  have hpos : 0 < b i + 2 := by linarith
  have hC0 : 0 ≤ lam / (b i + 2) := div_nonneg hlam.1 hpos.le
  have hCn : lam / (b i + 2) ≤ n := by
    rw [div_le_iff₀ hpos]
    have : (b 1 + 2) * n ≤ (b i + 2) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith [hlam.2]
  have h := betGain_topCall_le (n := n) hbi hC0 hCn hjn
  have he : (b i + 2) * (lam / (b i + 2)) = lam := by field_simp
  rw [he] at h
  refine le_trans h (max_le (le_trans (le_max_left _ _) (base_le_bestOf _ _ k)) (max_le ?_ ?_))
  · exact le_trans (le_max_right _ _) (base_le_bestOf _ _ k)
  · exact le_bestOf _ (fun i => b i * (lam / (b i + 2) - 1 - 2 * j)) k i (mem_Icc.2 hi)

/-- Against every strategy `γ` of the second player the first player has a pure strategy that
wins at least `Udeck λ` for some `λ ∈ [0, (b_1+2)n]`, hence at least the minimum of `Udeck`. -/
theorem exists_reply_ge {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k)
    {γ : ℕ → ℕ → ℝ} (hγ : IsStrat2 n k γ) :
    ∃ lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n), ∃ β, IsStrat1 n k β ∧ IsPure n k β ∧
      Udeck n k b lam ≤ payoff n k b β γ := by
  classical
  have hne : (Icc 1 k).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hk⟩⟩
  -- the second player's λ_i = (b_i + 2) C_i and their least value
  set Cs : ℕ → ℝ := fun i => ∑ d ∈ range n, γ i d
  obtain ⟨i0, hi0, hmin⟩ := exists_min_image (Icc 1 k) (fun i => (b i + 2) * Cs i) hne
  set lam := (b i0 + 2) * Cs i0
  have hCs0 : ∀ i ∈ Icc 1 k, 0 ≤ Cs i := fun i hi => sum_nonneg fun d hd => (hγ i hi d hd).1
  have hCsn : ∀ i ∈ Icc 1 k, Cs i ≤ n := fun i hi => by
    have : Cs i ≤ ∑ d ∈ range n, (1 : ℝ) := sum_le_sum fun d hd => (hγ i hi d hd).2
    simpa using this
  have hb1 := hb.nonneg hk
  have hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n) := by
    refine ⟨mul_nonneg (by linarith [hb.nonneg (mem_Icc.1 hi0).2]) (hCs0 i0 hi0), ?_⟩
    have h1 := hmin 1 (mem_Icc.2 ⟨le_rfl, hk⟩)
    have h2 : (b 1 + 2) * Cs 1 ≤ (b 1 + 2) * n :=
      mul_le_mul_of_nonneg_left (hCsn 1 (mem_Icc.2 ⟨le_rfl, hk⟩)) (by linarith)
    exact le_trans h1 h2
  -- the gains and a best bet for each card
  set g : ℕ → ℕ → ℝ := fun i j => betGain n (b i) (γ i) j
  have hbest : ∀ j, ∃ i ∈ Icc 1 k, ∀ l ∈ Icc 1 k, g l j ≤ g i j := fun j =>
    exists_max_image (Icc 1 k) (fun i => g i j) hne
  choose! istar histar hmax using hbest
  set β : ℕ → ℕ → ℝ := fun i j => if i = istar j ∧ 0 < g (istar j) j then 1 else 0
  have hsum : ∀ j, ∑ i ∈ Icc 1 k, β i j * g i j = max 0 (g (istar j) j) := by
    intro j
    rw [sum_eq_single (istar j)]
    · by_cases h : 0 < g (istar j) j
      · simp [β, h, max_eq_right h.le]
      · simp [β, h, max_eq_left (not_lt.1 h)]
    · intro i _ hi; simp [β, hi]
    · intro h; exact absurd (histar j) h
  have hβsum : ∀ j, ∑ i ∈ Icc 1 k, β i j ≤ 1 := by
    intro j
    rw [sum_eq_single (istar j)]
    · simp only [β]; split_ifs <;> norm_num
    · intro i _ hi; simp [β, hi]
    · intro h; exact absurd (histar j) h
  refine ⟨lam, hlam, β, fun j _ => ⟨fun i _ => by simp only [β]; split_ifs <;> norm_num, hβsum j⟩,
    fun i _ j _ => by simp only [β]; split_ifs <;> simp, ?_⟩
  rw [payoff_eq_bet, Udeck]
  refine sum_le_sum fun j hj => ?_
  have hjn : j < n := mem_range.1 hj
  rw [hsum j]
  refine bestOf_le (max_le_max le_rfl ?_) k fun i hi => ?_
  · have h := (betGain_ge (hb.nonneg (mem_Icc.1 hi0).2) (hγ i0 hi0) hjn).1
    exact le_trans h (hmax j i0 hi0)
  · have hbi := hb.nonneg (mem_Icc.1 hi).2
    have hpos : 0 < b i + 2 := by linarith
    have h := (betGain_ge hbi (hγ i hi) hjn).2
    have hle : lam / (b i + 2) ≤ Cs i := by
      rw [div_le_iff₀ hpos, mul_comm]; exact hmin i hi
    refine le_trans ?_ (le_max_of_le_right (le_trans h (hmax j i hi)))
    exact mul_le_mul_of_nonneg_left (by linarith) hbi

/-- **Theorem `thm:bets` (c), first part.**  Let `λ*` minimise `Udeck` on `[0, (b_1+2)n]`
(a minimiser exists by `exists_min_Udeck`).  Then the second player's strategy `γ^{λ*}` holds the
first player to `Udeck λ*` in total, and against every strategy of the second player the first player has a pure reply that
wins at least `Udeck λ*`.  Hence `Udeck λ*` is the least total that the second player can hold the first player to, and
whenever the game has a value `V` (as it does by the minimax theorem), `n(n-1) V = Udeck λ*` and
`γ^{λ*}` is optimal (see `deck_value`). -/
theorem deck_minimiser {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n))
    (hmin : IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lamStar) :
    IsStrat2 n k (gammaLam b lamStar) ∧
      (∀ β, IsStrat1 n k β → payoff n k b β (gammaLam b lamStar) ≤ Udeck n k b lamStar) ∧
      (∀ γ, IsStrat2 n k γ → ∃ β, IsStrat1 n k β ∧ IsPure n k β ∧
        Udeck n k b lamStar ≤ payoff n k b β γ) := by
  refine ⟨fun i _ d _ => topCall_mem _ d, fun β hβ => payoff_gammaLam_le hb hk hls hβ,
    fun γ hγ => ?_⟩
  obtain ⟨lam, hlam, β, h1, h2, h3⟩ := exists_reply_ge hb hk hγ
  exact ⟨β, h1, h2, le_trans (hmin hlam) h3⟩

/-- **Theorem `thm:bets` (c), the value.**  If `V` is the value of the game (the first player has
a strategy that guarantees `V` per deal against every strategy of the second, and the second player has one that
concedes at most `V` against every strategy of the first player), then
`n(n-1) V = min_{0 ≤ λ ≤ (b_1+2)n} Udeck λ`, and for every minimiser `λ*` the strategy `γ^{λ*}`
is optimal. -/
theorem deck_value {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n))
    (hmin : IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lamStar) (V : ℝ)
    (hV1 : ∃ β, IsStrat1 n k β ∧ ∀ γ, IsStrat2 n k γ → n * (n - 1) * V ≤ payoff n k b β γ)
    (hV2 : ∃ γ, IsStrat2 n k γ ∧ ∀ β, IsStrat1 n k β → payoff n k b β γ ≤ n * (n - 1) * V) :
    n * (n - 1) * V = Udeck n k b lamStar ∧
      ∀ β, IsStrat1 n k β → payoff n k b β (gammaLam b lamStar) ≤ n * (n - 1) * V := by
  obtain ⟨hs, hup, hlow⟩ := deck_minimiser hb hk hls hmin
  obtain ⟨β1, hβ1, h1⟩ := hV1
  obtain ⟨γ2, hγ2, h2⟩ := hV2
  have e1 : n * (n - 1) * V ≤ Udeck n k b lamStar := le_trans (h1 _ hs) (hup β1 hβ1)
  obtain ⟨β, hβ, -, hβ'⟩ := hlow γ2 hγ2
  have e2 : Udeck n k b lamStar ≤ n * (n - 1) * V := le_trans hβ' (h2 β hβ)
  have e : n * (n - 1) * V = Udeck n k b lamStar := le_antisymm e1 e2
  exact ⟨e, fun β hβ => e ▸ hup β hβ⟩


/-! ### Theorem `thm:bets` (c): equilibria in pure strategies -/

lemma sum_le_one_of_unique {s : Finset ℕ} {f : ℕ → ℝ} (h01 : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (huniq : ∀ i ∈ s, ∀ l ∈ s, f i = 1 → f l = 1 → i = l) : ∑ i ∈ s, f i ≤ 1 := by
  classical
  by_cases hex : ∃ i ∈ s, f i = 1
  · obtain ⟨i, hi, hfi⟩ := hex
    rw [sum_eq_single_of_mem i hi (fun l hl hli => by
      rcases h01 l hl with h | h
      · exact h
      · exact absurd (huniq i hi l hl hfi h).symm hli)]
    rw [hfi]
  · push_neg at hex
    rw [sum_eq_zero (fun i hi => by
      rcases h01 i hi with h | h
      · exact h
      · exact absurd h (hex i hi))]
    norm_num

/-- `∑_{j=a}^{c-1} (α - 2j) = (c - a)(α - a - c + 1)`. -/
lemma sum_Ico_lin (a c : ℕ) (hac : a ≤ c) (α : ℝ) :
    ∑ j ∈ Ico a c, (α - 2 * (j : ℝ)) = ((c : ℝ) - a) * (α - a - c + 1) := by
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih => rw [sum_Ico_succ_top hac, ih]; push_cast; ring

/-- Against calling exactly with the `C` highest cards, the bet `bi` with the card `j` gains
`bi (C - 1 - 2j)` if the card calls (`j < C`) and `2j - (bi+2)C` otherwise. -/
lemma betGain_pure {n C : ℕ} (hC : C ≤ n) (bi : ℝ) {j : ℕ} (hj : j < n) :
    betGain n bi (fun d => if d < C then 1 else 0) j =
      if j < C then bi * (C - 1 - 2 * j) else 2 * j - (bi + 2) * C := by
  have h : ∀ d ∈ range n, (if d < j then 2 - (bi + 2) * (if d < C then (1 : ℝ) else 0)
      else if j < d then bi * (if d < C then 1 else 0) else 0) =
      2 * (if d < j then (1 : ℝ) else 0) - (bi + 2) * (if d < j ∧ d < C then 1 else 0) +
        bi * (if j < d ∧ d < C then 1 else 0) := by
    intro d _
    split_ifs <;> first | omega | ring
  rw [betGain, sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_ite_lt n j hj.le, sum_boole, sum_boole]
  have e1 : (range n).filter (fun d => d < j ∧ d < C) = range (min j C) := by
    ext d; simp only [mem_filter, mem_range]; omega
  have e2 : (range n).filter (fun d => j < d ∧ d < C) = Ioo j C := by
    ext d; simp only [mem_filter, mem_range, mem_Ioo]; omega
  rw [e1, e2, card_range, Nat.card_Ioo]
  split_ifs with hjC
  · rw [min_eq_left hjC.le]
    have : ((C - j - 1 : ℕ) : ℝ) = C - j - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  · rw [min_eq_right (not_lt.1 hjC), show C - j - 1 = 0 by omega]; simp

/-- The pure strategy of the first player with whole-number data: the first player bets `b_i` with the cards
`Vn (i+1) ≤ j < Vn i`, and bluffs with the cards `j ≥ J`, using the bet `σ j`. -/
noncomputable def betN (k : ℕ) (Vn : ℕ → ℕ) (J : ℕ) (σ : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if i ∈ Icc 1 k ∧ ((Vn (i + 1) ≤ j ∧ j < Vn i) ∨ (J ≤ j ∧ σ j = i)) then 1 else 0

/-- The pure strategy of the second player with whole-number data: the second player calls `b_i` with the cards
`d < Cn i`. -/
noncomputable def callN (k : ℕ) (Cn : ℕ → ℕ) (i d : ℕ) : ℝ :=
  if i ∈ Icc 1 k ∧ d < Cn i then 1 else 0

/-- The core of the proof of Theorem `thm:bets` (c), second part, with whole-number data. -/
theorem pure_core {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ} {H J : ℕ}
    {Cn Vn : ℕ → ℕ} {σ : ℕ → ℕ} (hlam : lam = 2 * H)
    (hC : ∀ i ∈ Icc 1 k, (Cn i : ℝ) = lam * cc k b i)
    (hV : ∀ i ∈ Icc 1 (k + 1), (Vn i : ℝ) = lam * cc k b i * cc k b (i - 1))
    (hHJ : H ≤ J ∧ J ≤ H + 1) (hJn : J ≤ n)
    (hσ : ∀ j ∈ range n, J ≤ j → σ j ∈ Icc 1 k)
    (hT : ∀ i ∈ Icc 1 k, ((((range n).filter (fun j => J ≤ j ∧ σ j = i)).card : ℕ) : ℝ) =
      b i * cc k b i * (Vn i - Vn (i + 1))) :
    IsEquilibrium n k b (betN k Vn J σ) (callN k Cn) ∧ IsPure n k (betN k Vn J σ) ∧
      IsPure n k (callN k Cn) ∧
      payoff n k b (betN k Vn J σ) (callN k Cn) =
        lam ^ 2 * Ksum k b / 4 + ∑ j ∈ Ico J n, (2 * (j : ℝ) - lam) := by
  classical
  set β := betN k Vn J σ with hβdef
  set γ := callN k Cn with hγdef
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  -- basic facts on the whole numbers
  have hCH : ∀ i ∈ Icc 1 k, Cn i ≤ H := by
    intro i hi
    have h1 : (Cn i : ℝ) ≤ H := by
      rw [hC i hi]
      have := cc_le_half hb i
      nlinarith
    exact_mod_cast h1
  have hVC : ∀ i ∈ Icc 1 k, Vn i ≤ Cn i := by
    intro i hi
    have h1 : (Vn i : ℝ) ≤ Cn i := by
      rw [hV i (by simp at hi ⊢; omega), hC i hi]
      have := cc_le_half hb (i - 1)
      have := cc_nonneg hb (i - 1)
      have := cc_nonneg hb i
      have : 0 ≤ lam * cc k b i := mul_nonneg hlam0 (cc_nonneg hb i)
      nlinarith
    exact_mod_cast h1
  have hVanti : ∀ i l, 1 ≤ i → i ≤ l → l ≤ k + 1 → Vn l ≤ Vn i := by
    intro i l hi hil hl
    have h1 : (Vn l : ℝ) ≤ Vn i := by
      rw [hV l (by simp; omega), hV i (by simp; omega)]
      have a1 := cc_anti hb hil
      have a2 := cc_anti hb (show i - 1 ≤ l - 1 by omega)
      have := cc_nonneg hb l
      have := cc_nonneg hb (l - 1)
      have : lam * cc k b l ≤ lam * cc k b i := mul_le_mul_of_nonneg_left a1 hlam0
      have : 0 ≤ lam * cc k b l := mul_nonneg hlam0 (cc_nonneg hb l)
      calc lam * cc k b l * cc k b (l - 1) ≤ lam * cc k b i * cc k b (l - 1) :=
            mul_le_mul_of_nonneg_right (by assumption) (cc_nonneg hb _)
        _ ≤ lam * cc k b i * cc k b (i - 1) :=
            mul_le_mul_of_nonneg_left a2 (mul_nonneg hlam0 (cc_nonneg hb i))
    exact_mod_cast h1
  have hVk : Vn (k + 1) = 0 := by
    have h1 := hV (k + 1) (by simp)
    rw [cc_of_gt (show k < k + 1 by omega)] at h1
    exact_mod_cast (show (Vn (k + 1) : ℝ) = 0 by rw [h1]; ring)
  have hCn : ∀ i ∈ Icc 1 k, Cn i ≤ n := fun i hi => by have := hCH i hi; omega
  have hb2C : ∀ i ∈ Icc 1 k, (b i + 2) * (Cn i : ℝ) = lam := by
    intro i hi
    rw [hC i hi, cc_of_le (mem_Icc.1 hi).2]
    have := hb.nonneg (mem_Icc.1 hi).2
    field_simp
  -- the predicates "value bet" and "bluff"
  have hval_lt : ∀ i ∈ Icc 1 k, ∀ j, j < Vn i → j < H := fun i hi j hj => by
    have := hVC i hi; have := hCH i hi; omega
  have hval_unique : ∀ i ∈ Icc 1 k, ∀ l ∈ Icc 1 k, ∀ j, (Vn (i + 1) ≤ j ∧ j < Vn i) →
      (Vn (l + 1) ≤ j ∧ j < Vn l) → i = l := by
    intro i hi l hl j h1 h2
    rw [mem_Icc] at hi hl
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hVanti (i + 1) l (by omega) (by omega) (by omega); omega
    · have := hVanti (l + 1) i (by omega) (by omega) (by omega); omega
  have hβval : ∀ i j, β i j = if i ∈ Icc 1 k ∧ ((Vn (i + 1) ≤ j ∧ j < Vn i) ∨ (J ≤ j ∧ σ j = i))
      then 1 else 0 := fun i j => rfl
  have hβ01 : ∀ i j, β i j = 0 ∨ β i j = 1 := fun i j => by
    rw [hβval]; split_ifs <;> simp
  have hβunique : ∀ j, ∀ i ∈ Icc 1 k, ∀ l ∈ Icc 1 k, β i j = 1 → β l j = 1 → i = l := by
    intro j i hi l hl h1 h2
    have c1 : i ∈ Icc 1 k ∧ ((Vn (i + 1) ≤ j ∧ j < Vn i) ∨ (J ≤ j ∧ σ j = i)) := by
      by_contra c; rw [hβval, if_neg c] at h1; norm_num at h1
    have c2 : l ∈ Icc 1 k ∧ ((Vn (l + 1) ≤ j ∧ j < Vn l) ∨ (J ≤ j ∧ σ j = l)) := by
      by_contra c; rw [hβval, if_neg c] at h2; norm_num at h2
    rcases c1.2 with v1 | b1 <;> rcases c2.2 with v2 | b2
    · exact hval_unique i hi l hl j v1 v2
    · have := hval_lt i hi j v1.2; omega
    · have := hval_lt l hl j v2.2; omega
    · rw [← b1.2, ← b2.2]
  have hstrat1 : IsStrat1 n k β := fun j _ =>
    ⟨fun i _ => by rcases hβ01 i j with h | h <;> rw [h] <;> norm_num,
     sum_le_one_of_unique (fun i _ => hβ01 i j) (hβunique j)⟩
  have hγi : ∀ i ∈ Icc 1 k, γ i = fun d => if d < Cn i then 1 else 0 := by
    intro i hi; funext d; simp [hγdef, callN, hi]
  have hstrat2 : IsStrat2 n k γ := fun i hi d _ => by
    rw [hγi i hi]; dsimp only; split_ifs <;> norm_num
  -- the gains of the bets against `γ`
  set g : ℕ → ℕ → ℝ := fun i j => betGain n (b i) (γ i) j with hgdef
  have hg : ∀ i ∈ Icc 1 k, ∀ j < n, g i j =
      if j < Cn i then b i * (lam * cc k b i - 1 - 2 * j) else 2 * j - lam := by
    intro i hi j hj
    simp only [hgdef]
    rw [hγi i hi, betGain_pure (hCn i hi) (b i) hj, hb2C i hi, hC i hi]
  -- the piece functions
  set p : ℕ → ℕ → ℝ := fun j l => b l * (lam * cc k b l - 1 - 2 * j) with hpdef
  have hp0 : ∀ j, p j 0 = 0 := fun j => by simp [hpdef, hb.1]
  have hpstep : ∀ j, ∀ l ∈ Icc 1 k, p j l - p j (l - 1) =
      (b l - b (l - 1)) * (2 * (Vn l : ℝ) - 1 - 2 * j) := by
    intro j l hl
    rw [mem_Icc] at hl
    rw [hV l (by simp; omega)]
    have e1 := b_mul_cc hb hl.2
    have e2 := b_mul_cc hb (show l - 1 ≤ k by omega)
    have e3 := cc_sub_cc hb hl.2
    simp only [hpdef]
    linear_combination lam * e1 - lam * e2 + 2 * lam * e3
  have hw : ∀ l ∈ Icc 1 k, 0 ≤ b l - b (l - 1) := fun l hl => by
    rw [mem_Icc] at hl; linarith [hb.le_of_le (show l - 1 ≤ l by omega) hl.2]
  have exists_val : ∀ j, j < Vn 1 → ∃ i ∈ Icc 1 k, Vn (i + 1) ≤ j ∧ j < Vn i := by
    intro j hj
    have hne : ((Icc 1 k).filter (fun i => j < Vn i)).Nonempty :=
      ⟨1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hk⟩, hj⟩⟩
    set i := ((Icc 1 k).filter (fun i => j < Vn i)).max' hne
    have hi := max'_mem _ hne
    rw [mem_filter] at hi
    refine ⟨i, hi.1, ?_, hi.2⟩
    by_cases hik : i = k
    · rw [hik, hVk]; exact Nat.zero_le j
    · by_contra hcon
      have hmem : i + 1 ∈ (Icc 1 k).filter (fun i => j < Vn i) := by
        rw [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by have := (mem_Icc.1 hi.1).2; omega⟩, by omega⟩
      have := le_max' _ _ hmem
      omega
  -- the first player's total on each card, and the best-reply property
  set T : ℕ → ℝ := fun j => ∑ i ∈ Icc 1 k, β i j * g i j with hTdef
  have hcard : ∀ j < n, 0 ≤ T j ∧ ∀ l ∈ Icc 1 k, g l j ≤ T j := by
    intro j hj
    by_cases hv : ∃ i ∈ Icc 1 k, Vn (i + 1) ≤ j ∧ j < Vn i
    · obtain ⟨i, hi, hvi⟩ := hv
      have hjH := hval_lt i hi j hvi.2
      have hTi : T j = g i j := by
        simp only [hTdef]
        rw [sum_eq_single_of_mem i hi]
        · have : β i j = 1 := by rw [hβval, if_pos ⟨hi, Or.inl hvi⟩]
          rw [this, one_mul]
        · intro l hl hli
          rcases hβ01 l j with h | h
          · rw [h, zero_mul]
          · have : β i j = 1 := by rw [hβval, if_pos ⟨hi, Or.inl hvi⟩]
            exact absurd (hβunique j l hl i hi h this) hli
      have hgi : g i j = p j i := by
        rw [hg i hi j hj, if_pos (lt_of_lt_of_le hvi.2 (hVC i hi))]
      have hpiece := piece_le (p := p j) (w := fun l => b l - b (l - 1))
        (e := fun l => 2 * (Vn l : ℝ) - 1 - 2 * j) (mem_Icc.1 hi).2 (hpstep j) hw
        (fun l hl hli => by
          have := hVanti l i (mem_Icc.1 hl).1 hli (by have := (mem_Icc.1 hi).2; omega)
          have : (j : ℝ) + 1 ≤ Vn l := by exact_mod_cast (show j + 1 ≤ Vn l by omega)
          linarith)
        (fun l hl hil => by
          have := hVanti (i + 1) l (by omega) hil (by have := (mem_Icc.1 hl).2; omega)
          have : (Vn l : ℝ) ≤ j := by exact_mod_cast (show Vn l ≤ j by omega)
          linarith)
      have hpi0 : 0 ≤ p j i := by have := hpiece 0 (Nat.zero_le _); rwa [hp0] at this
      rw [hTi, hgi]
      refine ⟨hpi0, fun l hl => ?_⟩
      rw [hg l hl j hj]
      split_ifs
      · exact hpiece l (mem_Icc.1 hl).2
      · have : (j : ℝ) + 1 ≤ H := by exact_mod_cast hjH
        rw [hlam]; linarith
    · push_neg at hv
      by_cases hbl : J ≤ j
      · have hσj := hσ j (mem_range.2 hj) hbl
        have hβσ : β (σ j) j = 1 := by rw [hβval, if_pos ⟨hσj, Or.inr ⟨hbl, rfl⟩⟩]
        have hTi : T j = g (σ j) j := by
          simp only [hTdef]
          rw [sum_eq_single_of_mem (σ j) hσj]
          · rw [hβσ, one_mul]
          · intro l hl hli
            rcases hβ01 l j with h | h
            · rw [h, zero_mul]
            · exact absurd (hβunique j l hl (σ j) hσj h hβσ) hli
        have hgall : ∀ l ∈ Icc 1 k, g l j = 2 * j - lam := by
          intro l hl
          rw [hg l hl j hj, if_neg (by have := hCH l hl; omega)]
        rw [hTi, hgall _ hσj]
        have : (H : ℝ) ≤ j := by exact_mod_cast (le_trans hHJ.1 hbl)
        refine ⟨by rw [hlam]; linarith, fun l hl => (hgall l hl).le⟩
      · have hT0 : T j = 0 := by
          simp only [hTdef]
          refine sum_eq_zero fun i hi => ?_
          have : β i j = 0 := by
            rw [hβval, if_neg]
            rintro ⟨-, h | h⟩
            · exact absurd h.2 (not_lt.2 (hv i hi h.1))
            · exact hbl h.1
          rw [this, zero_mul]
        have hV1 : Vn 1 ≤ j := by
          by_contra h
          obtain ⟨i, hi, hvi⟩ := exists_val j (not_le.1 h)
          exact absurd hvi.2 (not_lt.2 (hv i hi hvi.1))
        have hjH : j ≤ H := by omega
        rw [hT0]
        refine ⟨le_rfl, fun l hl => ?_⟩
        rw [hg l hl j hj]
        split_ifs
        · have hpiece := piece_le (p := p j) (w := fun l => b l - b (l - 1))
            (e := fun l => 2 * (Vn l : ℝ) - 1 - 2 * j) (Nat.zero_le k) (hpstep j) hw
            (fun l hl hli => by have := (mem_Icc.1 hl).1; omega)
            (fun l hl _ => by
              have := hVanti 1 l le_rfl (mem_Icc.1 hl).1
                (by have := (mem_Icc.1 hl).2; omega)
              have : (Vn l : ℝ) ≤ j := by exact_mod_cast (show Vn l ≤ j by omega)
              linarith)
          have := hpiece l (mem_Icc.1 hl).2
          rwa [hp0] at this
        · have : (j : ℝ) ≤ H := by exact_mod_cast hjH
          rw [hlam]; linarith
  have hbest1 : ∀ β', IsStrat1 n k β' → payoff n k b β' γ ≤ payoff n k b β γ := by
    intro β' hβ'
    have := payoff_sub_beta n k b β β' γ
    have h : ∑ j ∈ range n, (∑ i ∈ Icc 1 k, β' i j * betGain n (b i) (γ i) j -
        ∑ i ∈ Icc 1 k, β i j * betGain n (b i) (γ i) j) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      have hj' := mem_range.1 hj
      obtain ⟨h0, hl⟩ := hcard j hj'
      have := sum_mul_le_of_le h0 (hβ' j hj).1 (hβ' j hj).2 hl
      simp only [hTdef, hgdef] at this
      linarith
    linarith
  -- the second player's comparisons
  have hcount_val : ∀ i ∈ Icc 1 k, ∑ j ∈ range n,
      (if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) = (Vn i : ℝ) - Vn (i + 1) := by
    intro i hi
    rw [sum_boole]
    have hle : Vn (i + 1) ≤ Vn i := hVanti i (i + 1) (mem_Icc.1 hi).1 (by omega)
      (by have := (mem_Icc.1 hi).2; omega)
    have : (range n).filter (fun j => Vn (i + 1) ≤ j ∧ j < Vn i) = Ico (Vn (i + 1)) (Vn i) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro h; exact ⟨by have := hVC i hi; have := hCn i hi; omega, h⟩
    rw [this, Nat.card_Ico, Nat.cast_sub hle]
  have hcount_bl : ∀ i ∈ Icc 1 k, ∑ j ∈ range n,
      (if J ≤ j ∧ σ j = i then (1 : ℝ) else 0) = b i * cc k b i * (Vn i - Vn (i + 1)) := by
    intro i hi; rw [sum_boole]; exact hT i hi
  have hbal : ∀ i ∈ Icc 1 k,
      b i * ((Vn i : ℝ) - Vn (i + 1)) - (b i + 2) * (b i * cc k b i * (Vn i - Vn (i + 1))) = 0 := by
    intro i hi
    rw [cc_of_le (mem_Icc.1 hi).2]
    have := hb.nonneg (mem_Icc.1 hi).2
    field_simp; ring
  have hβi : ∀ i ∈ Icc 1 k, ∀ j, β i j = (if Vn (i + 1) ≤ j ∧ j < Vn i then 1 else 0) +
      (if J ≤ j ∧ σ j = i then 1 else 0) := by
    intro i hi j
    rw [hβval]
    by_cases h1 : Vn (i + 1) ≤ j ∧ j < Vn i
    · have : ¬ (J ≤ j ∧ σ j = i) := fun h => by have := hval_lt i hi j h1.2; omega
      simp [hi, h1, this]
    · by_cases h2 : J ≤ j ∧ σ j = i
      · simp [hi, h1, h2]
      · simp [hi, h1, h2]
  have hz : ∀ i ∈ Icc 1 k, ∀ d ∈ range n,
      (d < Cn i → callGain n (b i) (β i) d ≤ 0) ∧ (Cn i ≤ d → 0 ≤ callGain n (b i) (β i) d) := by
    intro i hi d _
    have hbi := hb.nonneg (mem_Icc.1 hi).2
    have hcg : callGain n (b i) (β i) d = ∑ j ∈ range n,
        (if j < d then b i else if d < j then -(b i + 2) else 0) *
          ((if Vn (i + 1) ≤ j ∧ j < Vn i then 1 else 0) + (if J ≤ j ∧ σ j = i then 1 else 0)) := by
      rw [callGain]
      refine sum_congr rfl fun j _ => ?_
      rw [← hβi i hi j]
      split_ifs <;> ring
    have hsum : b i * ((Vn i : ℝ) - Vn (i + 1)) - (b i + 2) * (b i * cc k b i * (Vn i - Vn (i + 1)))
        = b i * ∑ j ∈ range n, (if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) -
          (b i + 2) * ∑ j ∈ range n, (if J ≤ j ∧ σ j = i then (1 : ℝ) else 0) := by
      rw [hcount_val i hi, hcount_bl i hi]
    rw [mul_sum, mul_sum, ← sum_sub_distrib] at hsum
    have hH := hCH i hi
    have hVCi := hVC i hi
    have hJ := hHJ.1
    constructor
    · intro hd
      rw [hcg]
      have hle : ∑ j ∈ range n,
          (if j < d then b i else if d < j then -(b i + 2) else 0) *
            ((if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) + (if J ≤ j ∧ σ j = i then 1 else 0))
          ≤ ∑ j ∈ range n, (b i * (if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) -
            (b i + 2) * (if J ≤ j ∧ σ j = i then 1 else 0)) := by
        refine sum_le_sum fun j _ => ?_
        split_ifs <;> first | (exfalso; omega) | nlinarith [hbi]
      rw [← hsum, hbal i hi] at hle
      exact hle
    · intro hd
      rw [hcg]
      have hle : ∑ j ∈ range n, (b i * (if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) -
            (b i + 2) * (if J ≤ j ∧ σ j = i then 1 else 0)) ≤ ∑ j ∈ range n,
          (if j < d then b i else if d < j then -(b i + 2) else 0) *
            ((if Vn (i + 1) ≤ j ∧ j < Vn i then (1 : ℝ) else 0) + (if J ≤ j ∧ σ j = i then 1 else 0))
          := by
        refine sum_le_sum fun j _ => ?_
        split_ifs <;> first | (exfalso; omega) | nlinarith [hbi]
      rw [← hsum, hbal i hi] at hle
      exact hle
  have hbest2 : ∀ γ', IsStrat2 n k γ' → payoff n k b β γ ≤ payoff n k b β γ' := by
    intro γ' hγ'
    have := payoff_sub_gamma n k b β γ γ'
    have h : 0 ≤ ∑ i ∈ Icc 1 k, ∑ d ∈ range n, (γ' i d - γ i d) * callGain n (b i) (β i) d := by
      refine sum_nonneg fun i hi => sum_nonneg fun d hd => ?_
      obtain ⟨h1, h2⟩ := hz i hi d hd
      have hγ'id := hγ' i hi d hd
      rw [hγi i hi]
      simp only
      split_ifs with hdc
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (h1 hdc)
      · exact mul_nonneg (by linarith) (h2 (not_lt.1 hdc))
    linarith
  refine ⟨⟨hstrat1, hstrat2, hbest1, hbest2⟩, fun i _ j _ => hβ01 i j,
    fun i hi d _ => by rw [hγi i hi]; dsimp only; split_ifs <;> simp, ?_⟩
  -- the value
  rw [payoff_eq_bet, sum_comm]
  have hper : ∀ i ∈ Icc 1 k, ∑ j ∈ range n, β i j * betGain n (b i) (γ i) j =
      b i * ((Vn i : ℝ) - Vn (i + 1)) * (Cn i - Vn i - Vn (i + 1)) +
        ∑ j ∈ (range n).filter (fun j => J ≤ j ∧ σ j = i), (2 * (j : ℝ) - lam) := by
    intro i hi
    have hle : Vn (i + 1) ≤ Vn i := hVanti i (i + 1) (mem_Icc.1 hi).1 (by omega)
      (by have := (mem_Icc.1 hi).2; omega)
    have h1 : ∀ j ∈ range n, β i j * betGain n (b i) (γ i) j =
        (if Vn (i + 1) ≤ j ∧ j < Vn i then b i * ((Cn i : ℝ) - 1 - 2 * j) else 0) +
          (if J ≤ j ∧ σ j = i then 2 * (j : ℝ) - lam else 0) := by
      intro j hj
      have hj' := mem_range.1 hj
      have hgij := hg i hi j hj'
      simp only [hgdef] at hgij
      rw [hβi i hi j, hgij, ← hC i hi]
      by_cases c1 : Vn (i + 1) ≤ j ∧ j < Vn i
      · have c2 : ¬ (J ≤ j ∧ σ j = i) := fun h => by have := hval_lt i hi j c1.2; omega
        have : j < Cn i := lt_of_lt_of_le c1.2 (hVC i hi)
        simp [c1, c2, this]
      · by_cases c2 : J ≤ j ∧ σ j = i
        · have : ¬ j < Cn i := by have := hCH i hi; omega
          simp [c1, c2, this]
        · simp [c1, c2]
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, ← sum_filter]
    congr 1
    have : (range n).filter (fun j => Vn (i + 1) ≤ j ∧ j < Vn i) = Ico (Vn (i + 1)) (Vn i) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro h; exact ⟨by have := hVC i hi; have := hCn i hi; omega, h⟩
    rw [this]
    have h2 := sum_Ico_lin (Vn (i + 1)) (Vn i) hle ((Cn i : ℝ) - 1)
    rw [← mul_sum]
    have h3 : ∑ j ∈ Ico (Vn (i + 1)) (Vn i), ((Cn i : ℝ) - 1 - 2 * j) =
        ∑ j ∈ Ico (Vn (i + 1)) (Vn i), ((Cn i : ℝ) - 1 - 2 * (j : ℝ)) := rfl
    rw [h3, h2]; ring
  rw [sum_congr rfl hper, sum_add_distrib]
  congr 1
  · -- the bets for value
    have h4 : ∀ i ∈ Icc 1 k, b i * ((Vn i : ℝ) - Vn (i + 1)) * (Cn i - Vn i - Vn (i + 1)) =
        lam ^ 2 * (b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1)) *
          (1 - cc k b (i - 1) - cc k b (i + 1))) := by
      intro i hi
      rw [hV i (by simp at hi ⊢; omega), hV (i + 1) (by simp at hi ⊢; omega), hC i hi]
      simp only [Nat.add_sub_cancel]
      ring
    rw [sum_congr rfl h4, ← mul_sum, sums_two hb]; ring
  · -- the bluffs
    have e : ∀ i ∈ Icc 1 k, ∑ j ∈ (range n).filter (fun j => J ≤ j ∧ σ j = i), (2 * (j : ℝ) - lam) =
        ∑ j ∈ ((range n).filter (fun j => J ≤ j)).filter (fun j => σ j = i), (2 * (j : ℝ) - lam) := by
      intro i _; rw [filter_filter]
    rw [sum_congr rfl e]
    rw [sum_fiberwise_of_maps_to (g := σ) (t := Icc 1 k)
      (s := (range n).filter (fun j => J ≤ j)) (f := fun j => 2 * (j : ℝ) - lam)]
    · have : (range n).filter (fun j => J ≤ j) = Ico J n := by
        ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this]
    · intro j hj
      rw [mem_filter] at hj
      exact hσ j hj.1 hj.2

/-! ### The statement with the number `N` -/

/-- `u = 1/(1+K)`. -/
noncomputable def uu (k : ℕ) (b : ℕ → ℝ) : ℝ := 1 / (1 + Ksum k b)

/-- A whole number (a non-negative integer). -/
def IsWhole (x : ℝ) : Prop := ∃ m : ℕ, (m : ℝ) = x

/-- `λ = 2νu`. -/
noncomputable def lamOf (k : ℕ) (b : ℕ → ℝ) (ν : ℕ) : ℝ := 2 * ν * uu k b

/-- `2νu/(b_i+2) = λ c_i`: the number of cards with which the second player calls `b_i`. -/
noncomputable def Cv (k : ℕ) (b : ℕ → ℝ) (ν i : ℕ) : ℝ := lamOf k b ν * cc k b i

/-- `2νu/((b_i+2)(b_{i-1}+2)) = λ c_i c_{i-1}`; it is `0` for `i = k+1`. -/
noncomputable def Vv (k : ℕ) (b : ℕ → ℝ) (ν i : ℕ) : ℝ := lamOf k b ν * cc k b i * cc k b (i - 1)

/-- `(b_i/(b_i+2)) (Vv i - Vv (i+1))`: the number of bluffs with `b_i` (the subtracted term is `0`
for `i = k`). -/
noncomputable def Tv (k : ℕ) (b : ℕ → ℝ) (ν i : ℕ) : ℝ :=
  b i * cc k b i * (Vv k b ν i - Vv k b ν (i + 1))

/-- The integrality condition defining `N` in Theorem `thm:bets` (c), at `ν`: `νu` and, for every
`i`, `2νu/(b_i+2)`, `2νu/((b_i+2)(b_{i-1}+2))` and the third number are whole. -/
def WholeAt (k : ℕ) (b : ℕ → ℝ) (ν : ℕ) : Prop :=
  IsWhole (ν * uu k b) ∧
    ∀ i ∈ Icc 1 k, IsWhole (Cv k b ν i) ∧ IsWhole (Vv k b ν i) ∧ IsWhole (Tv k b ν i)

/-- The second player's strategy of the theorem: the second player calls `b_i` with the `2νu/(b_i+2)` highest
cards, the cards `d < 2νu/(b_i+2)`. -/
noncomputable def callEq (k : ℕ) (b : ℕ → ℝ) (ν : ℕ) (i d : ℕ) : ℝ :=
  if i ∈ Icc 1 k ∧ (d : ℝ) < Cv k b ν i then 1 else 0

/-- The first player's strategy of the theorem: the first player bets `b_i` with the cards that have at least
`Vv (i+1)` and fewer than `Vv i` higher cards, and the first player bluffs with the `ν(1-u)` lowest cards (the
cards `j ≥ n - ν(1-u)`), using the bet `b_{σ j}` with the card `j`. -/
noncomputable def betEq (n k : ℕ) (b : ℕ → ℝ) (ν : ℕ) (σ : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if i ∈ Icc 1 k ∧ ((Vv k b ν (i + 1) ≤ j ∧ (j : ℝ) < Vv k b ν i) ∨
    ((n : ℝ) - ν * (1 - uu k b) ≤ j ∧ σ j = i)) then 1 else 0

lemma uu_pos {k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) : 0 < uu k b := by
  have := Ksum_nonneg hb; unfold uu; positivity

lemma uu_le_one {k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) : uu k b ≤ 1 := by
  have := Ksum_nonneg hb; unfold uu; rw [div_le_one (by linarith)]; linarith

lemma uu_mul {k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) : uu k b * (1 + Ksum k b) = 1 := by
  have := Ksum_nonneg hb; unfold uu; field_simp

/-- **Theorem `thm:bets` (c), second part.**  Let `ν` satisfy the integrality condition (for
instance a multiple of `N`, see `deck_pure_multiple`), let `n = ν` or `n = ν + 1`, and let `σ`
assign to each of the `ν(1-u)` lowest cards one of the bets, the bet `b_i` to exactly
`Tv ν i` of them ("in any arrangement").  Then the strategies of the theorem form an equilibrium
in pure strategies, and the first player's total is `K/(1+K) · n(n-1)`: the value is `K/(1+K)`. -/
theorem deck_pure {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {ν : ℕ}
    (hn : n = ν ∨ n = ν + 1) (hW : WholeAt k b ν) (σ : ℕ → ℕ)
    (hσ : ∀ j : ℕ, j ∈ range n → (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) → σ j ∈ Icc 1 k)
    (hcount : ∀ i ∈ Icc 1 k,
      ((((range n).filter (fun j : ℕ => (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) ∧ σ j = i)).card : ℕ) : ℝ) =
        Tv k b ν i) :
    IsEquilibrium n k b (betEq n k b ν σ) (callEq k b ν) ∧ IsPure n k (betEq n k b ν σ) ∧
      IsPure n k (callEq k b ν) ∧
      payoff n k b (betEq n k b ν σ) (callEq k b ν) =
        Ksum k b / (1 + Ksum k b) * (n * ((n : ℝ) - 1)) := by
  classical
  obtain ⟨⟨H, hH⟩, hWi⟩ := hW
  have h1 : ∀ i ∈ Icc 1 k, ∃ m : ℕ, (m : ℝ) = Cv k b ν i := fun i hi => (hWi i hi).1
  have h2 : ∀ i ∈ Icc 1 k, ∃ m : ℕ, (m : ℝ) = Vv k b ν i := fun i hi => (hWi i hi).2.1
  choose! Cn hCn using h1
  choose! Vn hVn using h2
  set Vf : ℕ → ℕ := fun i => if i ≤ k then Vn i else 0 with hVf
  have hu0 := uu_pos hb
  have hu1 := uu_le_one hb
  have hHν : H ≤ ν := by
    have : (H : ℝ) ≤ ν := by rw [hH]; nlinarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
    exact_mod_cast this
  have hνn : ν ≤ n := by rcases hn with h | h <;> omega
  set J := n - (ν - H) with hJ
  have hJr : (J : ℝ) = n - ν * (1 - uu k b) := by
    rw [hJ, Nat.cast_sub (by omega), Nat.cast_sub hHν, hH]; ring
  have hbl : ∀ j : ℕ, ((n : ℝ) - ν * (1 - uu k b) ≤ j ↔ J ≤ j) := fun j => by
    rw [← hJr]; exact Nat.cast_le
  have hlam : lamOf k b ν = 2 * H := by rw [lamOf, hH]; ring
  have hVf_eq : ∀ i ∈ Icc 1 (k + 1), (Vf i : ℝ) = Vv k b ν i := by
    intro i hi
    rw [mem_Icc] at hi
    by_cases hik : i ≤ k
    · simp only [hVf, if_pos hik]; exact hVn i (mem_Icc.2 ⟨hi.1, hik⟩)
    · have : i = k + 1 := by omega
      subst this
      simp only [hVf, if_neg hik, Vv, cc_of_gt (show k < k + 1 by omega)]; push_cast; ring
  have hβ : betEq n k b ν σ = betN k Vf J σ := by
    funext i j
    unfold betEq betN
    by_cases hi : i ∈ Icc 1 k
    · refine if_congr ?_ rfl rfl
      have h1 := hVf_eq i (by simp at hi ⊢; omega)
      have h2 := hVf_eq (i + 1) (by simp at hi ⊢; omega)
      rw [← h1, ← h2, hbl j]
      simp only [hi, true_and, Nat.cast_le, Nat.cast_lt]
    · simp [hi]
  have hγ : callEq k b ν = callN k Cn := by
    funext i d
    unfold callEq callN
    by_cases hi : i ∈ Icc 1 k
    · refine if_congr ?_ rfl rfl
      rw [← hCn i hi]; simp only [hi, true_and, Nat.cast_lt]
    · simp [hi]
  have hHJ : H ≤ J ∧ J ≤ H + 1 := by rcases hn with h | h <;> omega
  have hcore := pure_core (n := n) (lam := lamOf k b ν) (H := H) (J := J) (Cn := Cn) (Vn := Vf)
    (σ := σ) hb hk hlam (fun i hi => by rw [hCn i hi]; rfl)
    (fun i hi => by rw [hVf_eq i hi]; rfl) hHJ (by omega)
    (fun j hj hJj => hσ j hj ((hbl j).2 hJj))
    (fun i hi => by
      have e : (range n).filter (fun j => J ≤ j ∧ σ j = i) =
          (range n).filter (fun j : ℕ => (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) ∧ σ j = i) := by
        ext j; simp only [mem_filter, hbl j]
      rw [e, hcount i hi, Tv, hVf_eq i (by simp at hi ⊢; omega),
        hVf_eq (i + 1) (by simp at hi ⊢; omega)])
  rw [hβ, hγ]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
  rw [hcore.2.2.2]
  -- the bluffs: ∑_{j=J}^{n-1} (2j - λ)
  have hJn : J ≤ n := by omega
  have hbs : ∑ j ∈ Ico J n, (2 * (j : ℝ) - lamOf k b ν) =
      -(((n : ℝ) - J) * (lamOf k b ν - J - n + 1)) := by
    rw [← sum_Ico_lin J n hJn, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hbs, hJr, lamOf]
  have hm := uu_mul hb
  have hK : Ksum k b / (1 + Ksum k b) = Ksum k b * uu k b := by
    unfold uu; ring
  rw [hK]
  have hK0 := Ksum_nonneg hb
  rcases hn with h | h
  · subst h
    unfold uu
    field_simp
    ring
  · subst h
    push_cast
    unfold uu
    field_simp
    ring

/-- The condition is preserved under multiples: if it holds at `N`, it holds at every multiple of
`N`. -/
lemma wholeAt_mul {k : ℕ} {b : ℕ → ℝ} {N : ℕ} (h : WholeAt k b N) (m : ℕ) : WholeAt k b (m * N) := by
  obtain ⟨⟨a, ha⟩, hi⟩ := h
  refine ⟨⟨m * a, by push_cast; rw [ha]; ring⟩, fun i hi' => ?_⟩
  obtain ⟨⟨c, hc⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩ := hi i hi'
  refine ⟨⟨m * c, ?_⟩, ⟨m * v, ?_⟩, ⟨m * t, ?_⟩⟩
  · push_cast; rw [hc]; unfold Cv lamOf; push_cast; ring
  · push_cast; rw [hv]; unfold Vv lamOf; push_cast; ring
  · push_cast; rw [ht]; unfold Tv Vv lamOf; push_cast; ring

/-- **Theorem `thm:bets` (c), with `N`.**  If the integrality condition holds at `N` (the paper
takes the least such `N ≥ 1`), then for every multiple `ν` of `N` and `n ∈ {ν, ν+1}` the
strategies of the theorem (with any arrangement `σ` of the bluffs) form an equilibrium in pure
strategies with total `K/(1+K) · n(n-1)`. -/
theorem deck_pure_multiple {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {N : ℕ}
    (hN : WholeAt k b N) {ν : ℕ} (hν : N ∣ ν) (hn : n = ν ∨ n = ν + 1) (σ : ℕ → ℕ)
    (hσ : ∀ j : ℕ, j ∈ range n → (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) → σ j ∈ Icc 1 k)
    (hcount : ∀ i ∈ Icc 1 k,
      ((((range n).filter (fun j : ℕ => (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) ∧ σ j = i)).card : ℕ) : ℝ) =
        Tv k b ν i) :
    IsEquilibrium n k b (betEq n k b ν σ) (callEq k b ν) ∧ IsPure n k (betEq n k b ν σ) ∧
      IsPure n k (callEq k b ν) ∧
      payoff n k b (betEq n k b ν σ) (callEq k b ν) =
        Ksum k b / (1 + Ksum k b) * (n * ((n : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := hν
  have := wholeAt_mul hN m
  rw [mul_comm] at this
  exact deck_pure hb hk hn this σ hσ hcount

/-! ### An arrangement of the bluffs exists -/

/-- The bluff counts add up to the number `ν(1-u)` of bluffing cards (by (eq:sums)). -/
lemma sum_Tv {k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (ν : ℕ) :
    ∑ i ∈ Icc 1 k, Tv k b ν i = ν * (1 - uu k b) := by
  have h : ∀ i ∈ Icc 1 k, Tv k b ν i =
      lamOf k b ν * (b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1))) := by
    intro i _; unfold Tv Vv; simp only [Nat.add_sub_cancel]; ring
  rw [sum_congr rfl h, ← mul_sum, sums_one hb, lamOf]
  have hm := uu_mul hb
  linear_combination (ν : ℝ) * hm

/-- For every `ν` with the integrality condition and `n ∈ {ν, ν+1}` there is an arrangement `σ`
of the bluffs as required in `deck_pure` (on consecutive blocks of cards). -/
theorem exists_arrangement {n k : ℕ} {b : ℕ → ℝ} (hb : IsBets k b) (hk : 1 ≤ k) {ν : ℕ}
    (hn : n = ν ∨ n = ν + 1) (hW : WholeAt k b ν) :
    ∃ σ : ℕ → ℕ, (∀ j : ℕ, j ∈ range n → (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) → σ j ∈ Icc 1 k) ∧
      ∀ i ∈ Icc 1 k,
        ((((range n).filter (fun j : ℕ => (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) ∧ σ j = i)).card
          : ℕ) : ℝ) = Tv k b ν i := by
  classical
  obtain ⟨⟨H, hH⟩, hWi⟩ := hW
  have h3 : ∀ i ∈ Icc 1 k, ∃ m : ℕ, (m : ℝ) = Tv k b ν i := fun i hi => (hWi i hi).2.2
  choose! T hT using h3
  have hu0 := uu_pos hb
  have hu1 := uu_le_one hb
  have hHν : H ≤ ν := by
    have : (H : ℝ) ≤ ν := by rw [hH]; nlinarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
    exact_mod_cast this
  have hνn : ν ≤ n := by rcases hn with h | h <;> omega
  set J := n - (ν - H) with hJ
  have hJr : (J : ℝ) = n - ν * (1 - uu k b) := by
    rw [hJ, Nat.cast_sub (by omega), Nat.cast_sub hHν, hH]; ring
  have hbl : ∀ j : ℕ, ((n : ℝ) - ν * (1 - uu k b) ≤ j ↔ J ≤ j) := fun j => by
    rw [← hJr]; exact Nat.cast_le
  -- prefix sums of the bluff counts
  set P : ℕ → ℕ := fun i => ∑ l ∈ Icc 1 i, T l with hP
  have hP0 : P 0 = 0 := by simp [hP]
  have hPsucc : ∀ i, P (i + 1) = P i + T (i + 1) := fun i => by
    simp only [hP]; rw [sum_Icc_succ_top (by omega)]
  have hPmono : Monotone P := monotone_nat_of_le_succ fun i => by rw [hPsucc]; omega
  have hPk : P k = n - J := by
    have h1 : ((P k : ℕ) : ℝ) = ν * (1 - uu k b) := by
      simp only [hP]; push_cast
      rw [sum_congr rfl fun i hi => hT i hi, sum_Tv hb]
    have h2 : ((n - J : ℕ) : ℝ) = ν * (1 - uu k b) := by
      rw [Nat.cast_sub (by omega), hJr]; ring
    exact_mod_cast h1.trans h2.symm
  -- the arrangement: the card `J + t` bluffs with `1 + #{l ≤ k : P l ≤ t}`
  set cnt : ℕ → ℕ := fun t => ((Icc 1 k).filter (fun l => P l ≤ t)).card with hcnt
  set σ : ℕ → ℕ := fun j => 1 + cnt (j - J) with hσ
  have hcnt_ge : ∀ t m, m ≤ k → (m ≤ cnt t ↔ P m ≤ t) := by
    intro t m hm
    constructor
    · intro h
      by_contra hc
      have hsub : (Icc 1 k).filter (fun l => P l ≤ t) ⊆ Icc 1 (m - 1) := by
        intro l hl
        rw [mem_filter, mem_Icc] at hl
        rw [mem_Icc]
        refine ⟨hl.1.1, ?_⟩
        by_contra hlm
        exact hc (le_trans (hPmono (show m ≤ l by omega)) hl.2)
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have : m ≠ 0 := by rintro rfl; rw [hP0] at hc; exact hc (Nat.zero_le t)
      simp only [hcnt] at h
      omega
    · intro h
      have hsub : Icc 1 m ⊆ (Icc 1 k).filter (fun l => P l ≤ t) := by
        intro l hl
        rw [mem_Icc] at hl
        rw [mem_filter, mem_Icc]
        exact ⟨⟨hl.1, le_trans hl.2 hm⟩, le_trans (hPmono hl.2) h⟩
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      simp only [hcnt]; omega
  have hcnt_le : ∀ t, cnt t ≤ k := fun t => by
    simp only [hcnt]
    exact le_trans (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
  refine ⟨σ, fun j hj hbj => ?_, fun i hi => ?_⟩
  · rw [hbl] at hbj
    have hjn := mem_range.1 hj
    have hlt : cnt (j - J) < k := by
      by_contra hc
      have := (hcnt_ge (j - J) k le_rfl).1 (by omega)
      omega
    simp only [hσ, mem_Icc]; omega
  · rw [mem_Icc] at hi
    have hfib : (range n).filter (fun j : ℕ => (n : ℝ) - ν * (1 - uu k b) ≤ (j : ℝ) ∧ σ j = i) =
        Ico (J + P (i - 1)) (J + P i) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico, hbl, hσ]
      have e1 := hcnt_ge (j - J) (i - 1) (by omega)
      have e2 := hcnt_ge (j - J) i hi.2
      have hPi : P i ≤ P k := hPmono hi.2
      constructor
      · rintro ⟨hjn, hJj, hs⟩
        constructor
        · have := e1.1 (by omega); omega
        · by_contra hc
          have := e2.2 (by omega); omega
      · rintro ⟨h1, h2⟩
        have hjn : j < n := by omega
        refine ⟨hjn, by omega, ?_⟩
        have a1 := e1.2 (by omega)
        have a2 : ¬ i ≤ cnt (j - J) := fun h => by have := e2.1 h; omega
        omega
    rw [hfib, Nat.card_Ico, ← hT i (mem_Icc.2 hi)]
    have : P i = P (i - 1) + T i := by
      have := hPsucc (i - 1); rwa [show i - 1 + 1 = i by omega] at this
    congr 1; omega

end VNGeneral.BetsDeck
