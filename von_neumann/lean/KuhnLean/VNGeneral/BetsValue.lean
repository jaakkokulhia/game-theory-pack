import KuhnLean.VNGeneral.BetsValueHinge

/-!
# Several bet sizes, the deck of `n` cards: the value of Theorem `thm:bets` (c) as a certificate

`BetsDeck.deck_minimiser` shows that at a minimiser `λ*` of `Udeck` on `[0, (b_1+2)n]` the second
player's strategy `γ^{λ*}` holds the first player to `Udeck λ*`, summed over the `n(n-1)` deals,
and `BetsDeck.deck_value` derives the formula `n(n-1)V = Udeck λ*` under the hypothesis that the
game has a value `V`.  Here we construct a strategy of the first player that wins at least
`Udeck λ*` against every strategy of the second player (`guarantee`), so that the formula holds
with no hypothesis beyond those of the paper (`deck_value_uncond`); no minimax theorem is used.

## The construction

It is the construction of `KNGaps.NewmanValue` for the bets `1, …, b`, carried over to any bets
`b_1 < ⋯ < b_k`.  Against `γ^λ` the card `j` (the card with `j` higher cards) gains `0` by a
check, `2j - λ` by a bet of any size if `λ ≤ 2j` (a bluff), and `φ_i = b_i (λ c_i - 1 - 2j)` by the
bet `b_i` if `1 + 2j ≤ λ c_i` (a bet for value) (`gain_bluff`, `gain_val`); the summand of `Udeck`
is the largest of `0`, `2j - λ` and the `φ_i`.  As functions of
`λ` these are the pieces of the summand, with the slopes `-1`, `0` and `b_i c_i`.  On the right of
`λ` the active piece is the bluff if `λ < 2j` and otherwise the bet `b_{rR}` for value (a check if
`rR = 0`); on the left it is the bluff if `λ ≤ 2j` and otherwise the bet `b_{rL}`
(`BetsValueHinge`).  At a minimiser the left slope `SL` of `Udeck` is `≤ 0` and the right slope
`SR` is `≥ 0`; with `θ ∈ [0, 1]` such that `(1-θ) SL + θ SR = 0` (`thetaOf`), the card `j` plays
its left piece with probability `1 - θ` and its right piece with probability `θ` (`pV`, `pB`), and
the bluffs are divided among the bets in the proportions `b_i c_i V_i`, where `V_i` is the total
probability of the bets `b_i` for value (`bw`, `betaStar`).  Every option used is a best reply to
`γ^λ` (`payoff_betaStar_gammaLam`), and the choice of `θ` makes the bluffs with each bet `b_i`
exactly `b_i/(b_i+2)` times its bets for value (`balance`, `bal_bet`).  The bets `b_i` for value
come from cards `j` with `1 + 2j ≤ λ c_i`, the bluffs from cards `j` with `2j ≥ λ`; so for the
second player a call of `b_i` with the card `d` gains nothing if `λ c_i < 1 + 2d` and `2d < λ`,
does not lose if `1 + 2d ≤ λ c_i` (where `γ^λ` calls) and does not gain if `λ ≤ 2d` (where `γ^λ`
folds), and `γ^λ` is a best reply (`gammaLam_best`).  Hence the strategy wins at least `Udeck λ*` against every strategy of the
second player (`guarantee`).

## Main results

* `guarantee`: at a minimiser `λ*`, the strategy `betaOpt n k b λ*` of the first player wins
  `Udeck λ*` against `γ^{λ*}` and at least `Udeck λ*` against every strategy of the second player.
* `deck_value_uncond`: Theorem `thm:bets` (c), the value: the two strategies certify the value
  `Udeck λ*` (summed over the deals) and form an equilibrium, and a number `V` is the value of the
  game per deal (some strategy of the first player guarantees `n(n-1)V` and some strategy of the
  second player concedes at most `n(n-1)V`) if and only if `n(n-1)V = Udeck λ*`.
-/

namespace VNGeneral.BetsValue

open Finset VNGeneral.BetsCommon VNGeneral.BetsDeck VNGeneral.BetsValueHinge

variable {n k : ℕ} {b : ℕ → ℝ}

/-! ### The gains against the threshold strategies -/

/-- Against the threshold strategy with total `C ∈ [0, n]`, the bet `bi` with the card `j` gains
`2j - (bi+2) min(C, j) + bi (C - min(C, j) - topCall C j)`. -/
lemma betGain_topCall_eq {bi C : ℝ} (hC0 : 0 ≤ C) (hCn : C ≤ n) {j : ℕ} (hj : j < n) :
    betGain n bi (topCall C) j =
      2 * j - (bi + 2) * min C j + bi * (C - min C j - topCall C j) := by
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
  have hB : B = C - A - topCall C j := by linarith
  rw [hG, hB, hA]

lemma topCall_one {C : ℝ} {d : ℕ} (h : (d : ℝ) + 1 ≤ C) : topCall C d = 1 := by
  unfold topCall; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma topCall_zero {C : ℝ} {d : ℕ} (h : C ≤ d) : topCall C d = 0 := by
  unfold topCall; exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

lemma betGain_topCall_val {bi C : ℝ} (hCn : C ≤ n) {j : ℕ} (hj : j < n) (hC : (j : ℝ) + 1 ≤ C) :
    betGain n bi (topCall C) j = bi * (C - 1 - 2 * j) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [betGain_topCall_eq (by linarith) hCn hj, min_eq_right (by linarith : (j : ℝ) ≤ C),
    topCall_one hC]
  ring

lemma betGain_topCall_bluff {bi C : ℝ} (hC0 : 0 ≤ C) (hCn : C ≤ n) {j : ℕ} (hj : j < n)
    (hC : C ≤ j) : betGain n bi (topCall C) j = 2 * j - (bi + 2) * C := by
  rw [betGain_topCall_eq hC0 hCn hj, min_eq_left hC, topCall_zero hC]
  ring

lemma gammaLam_eq {i : ℕ} (hi : i ≤ k) (lam : ℝ) :
    gammaLam b lam i = topCall (lam * cc k b i) := by
  unfold gammaLam; rw [cc_of_le hi, div_eq_mul_inv]

lemma lam_cc_le (hb : IsBets k b) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) {i : ℕ} (hi : i ∈ Icc 1 k) :
    lam * cc k b i ≤ n := by
  rw [mem_Icc] at hi
  have hbi := hb.nonneg hi.2
  have hb1 := hb.le_of_le hi.1 hi.2
  have hpos : 0 < b i + 2 := by linarith
  rw [cc_of_le hi.2, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have : (b 1 + 2) * n ≤ (b i + 2) * n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith [hlam.2]

/-- Against `γ^λ`, the bet `b_i` for value with a card `j` with `1 + 2j ≤ λ c_i` gains `φ_i`. -/
lemma gain_val (hb : IsBets k b) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) {i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j < n)
    (hv : 1 + 2 * (j : ℝ) ≤ lam * cc k b i) :
    betGain n (b i) (gammaLam b lam i) j = phi k b lam j i := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [gammaLam_eq (mem_Icc.1 hi).2, betGain_topCall_val (lam_cc_le hb hlam hi) hj (by linarith),
    phi]

/-- Against `γ^λ`, every bet with a card `j` with `λ ≤ 2j` (a bluff) gains `2j - λ`. -/
lemma gain_bluff (hb : IsBets k b) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) {i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j < n)
    (hbl : lam ≤ 2 * (j : ℝ)) :
    betGain n (b i) (gammaLam b lam i) j = 2 * j - lam := by
  have hc0 := cc_nonneg hb i
  have hch := cc_le_half hb i
  have hle : lam * cc k b i ≤ j := by nlinarith [hlam.1]
  have hbi := hb.nonneg (mem_Icc.1 hi).2
  have hne : b i + 2 ≠ 0 := by linarith
  rw [gammaLam_eq (mem_Icc.1 hi).2,
    betGain_topCall_bluff (mul_nonneg hlam.1 hc0) (lam_cc_le hb hlam hi) hj hle,
    cc_of_le (mem_Icc.1 hi).2, mul_comm lam, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-! ### The first player's strategy -/

/-- The probability that the card `j` bluffs: `1 - θ` if its left piece is the bluff (`λ ≤ 2j`),
plus `θ` if its right piece is (`λ < 2j`). -/
noncomputable def pB (lam θ : ℝ) (j : ℕ) : ℝ :=
  (1 - θ) * (if lam ≤ 2 * (j : ℝ) then 1 else 0) + θ * (if lam < 2 * (j : ℝ) then 1 else 0)

/-- The probability that the card `j` bets `b_i` for value: `1 - θ` if its left piece is that bet
(`rL = i`), plus `θ` if its right piece is (`rR = i`). -/
noncomputable def pV (k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) (i j : ℕ) : ℝ :=
  (1 - θ) * (if rL k b lam j = i then 1 else 0) + θ * (if rR k b lam j = i then 1 else 0)

/-- `V_i`: the total probability of the bets `b_i` for value. -/
noncomputable def Vtot (n k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range n, pV k b lam θ i j

/-- The total probability of the bluffs. -/
noncomputable def Btot (n : ℕ) (lam θ : ℝ) : ℝ := ∑ j ∈ range n, pB lam θ j

/-- The share of the bluffs that use the bet `b_i`: `b_i c_i V_i / B`. -/
noncomputable def bw (n k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) (i : ℕ) : ℝ :=
  b i * cc k b i * Vtot n k b lam θ i / Btot n lam θ

/-- **The first player's strategy** at the level `λ` with the mixing probability `θ`: the card `j`
bets `b_i` with the probability `pV i j + pB j · bw i`. -/
noncomputable def betaStar (n k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) (i j : ℕ) : ℝ :=
  pV k b lam θ i j + pB lam θ j * bw n k b lam θ i

/-- The balance condition: the bluffs are as many as `∑_i b_i c_i V_i`. -/
def Bal (n k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) : Prop :=
  ∑ i ∈ Icc 1 k, b i * cc k b i * Vtot n k b lam θ i = Btot n lam θ

section Strategy

variable {lam θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
include hθ0 hθ1

lemma pB_nonneg (j : ℕ) : 0 ≤ pB lam θ j := by
  unfold pB
  have h1 : 0 ≤ 1 - θ := by linarith
  refine add_nonneg (mul_nonneg h1 ?_) (mul_nonneg hθ0 ?_) <;> split_ifs <;> norm_num

lemma pV_nonneg (i j : ℕ) : 0 ≤ pV k b lam θ i j := by
  unfold pV
  have h1 : 0 ≤ 1 - θ := by linarith
  refine add_nonneg (mul_nonneg h1 ?_) (mul_nonneg hθ0 ?_) <;> split_ifs <;> norm_num

lemma Vtot_nonneg (i : ℕ) : 0 ≤ Vtot n k b lam θ i :=
  sum_nonneg fun j _ => pV_nonneg hθ0 hθ1 i j

lemma Btot_nonneg : 0 ≤ Btot n lam θ := sum_nonneg fun j _ => pB_nonneg hθ0 hθ1 j

lemma bw_nonneg (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) : 0 ≤ bw n k b lam θ i := by
  unfold bw
  have := Vtot_nonneg (n := n) (k := k) (b := b) (lam := lam) hθ0 hθ1 i
  have := Btot_nonneg (n := n) (lam := lam) hθ0 hθ1
  have := hb.nonneg hi
  have := cc_nonneg hb i
  positivity

lemma pB_eq_zero (hB : Btot n lam θ = 0) {j : ℕ} (hj : j ∈ range n) : pB lam θ j = 0 :=
  (sum_eq_zero_iff_of_nonneg fun j _ => pB_nonneg hθ0 hθ1 j).1 hB j hj

end Strategy

lemma sum_ind_one {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Icc 1 k, (if r = i then (1 : ℝ) else 0) = if 1 ≤ r then 1 else 0 := by
  rw [sum_ite_eq]
  by_cases h : 1 ≤ r
  · rw [ite_eq_left (mem_Icc.2 ⟨h, hr⟩), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (mem_Icc.1 h').1), ite_eq_right h]

lemma sum_pV (k : ℕ) (b : ℕ → ℝ) (lam θ : ℝ) (j : ℕ) :
    ∑ i ∈ Icc 1 k, pV k b lam θ i j =
      (1 - θ) * (if 1 ≤ rL k b lam j then 1 else 0) + θ * (if 1 ≤ rR k b lam j then 1 else 0) := by
  unfold pV
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ind_one (rL_le k b lam j),
    sum_ind_one (rR_le k b lam j)]

/-- The card `j` bluffs, bets for value or checks: its probabilities add up to at most `1`. -/
lemma card_mass (hb : IsBets k b) {lam θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (j : ℕ) :
    ∑ i ∈ Icc 1 k, pV k b lam θ i j + pB lam θ j ≤ 1 := by
  rw [sum_pV]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hL : (if 1 ≤ rL k b lam j then (1 : ℝ) else 0) +
      (if lam ≤ 2 * (j : ℝ) then 1 else 0) ≤ 1 := by
    by_cases h : 1 ≤ rL k b lam j
    · have := rL_pos hb h
      rw [ite_eq_left h, ite_eq_right (not_le.2 (by linarith))]; norm_num
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have hR : (if 1 ≤ rR k b lam j then (1 : ℝ) else 0) +
      (if lam < 2 * (j : ℝ) then 1 else 0) ≤ 1 := by
    by_cases h : 1 ≤ rR k b lam j
    · have := rR_pos hb h
      rw [ite_eq_left h, ite_eq_right (not_lt.2 (by linarith))]; norm_num
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  have e1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 - θ by linarith)
  have e2 := mul_le_mul_of_nonneg_left hR hθ0
  unfold pB
  linarith

lemma sum_bw {lam θ : ℝ} (hbal : Bal n k b lam θ) (hB : Btot n lam θ ≠ 0) :
    ∑ i ∈ Icc 1 k, bw n k b lam θ i = 1 := by
  unfold bw
  rw [← sum_div, hbal, div_self hB]

/-- With the balance condition, `betaStar` is a strategy of the first player. -/
theorem betaStar_strat (hb : IsBets k b) {lam θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbal : Bal n k b lam θ) : IsStrat1 n k (betaStar n k b lam θ) := by
  intro j hj
  refine ⟨fun i hi => add_nonneg (pV_nonneg hθ0 hθ1 i j)
    (mul_nonneg (pB_nonneg hθ0 hθ1 j) (bw_nonneg hθ0 hθ1 hb (mem_Icc.1 hi).2)), ?_⟩
  unfold betaStar
  rw [sum_add_distrib, ← mul_sum]
  have hm := card_mass (lam := lam) hb hθ0 hθ1 j
  by_cases hB : Btot n lam θ = 0
  · rw [pB_eq_zero hθ0 hθ1 hB hj, zero_mul, add_zero]
    rw [pB_eq_zero hθ0 hθ1 hB hj, add_zero] at hm
    exact hm
  · rw [sum_bw hbal hB, mul_one]
    exact hm

/-! ### The mixing probability and the balance -/

lemma sum_bc_ind (hb : IsBets k b) {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Icc 1 k, b i * cc k b i * (if r = i then (1 : ℝ) else 0) = b r * cc k b r := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  by_cases h : 1 ≤ r
  · rw [ite_eq_left (mem_Icc.2 ⟨h, hr⟩)]
  · rw [ite_eq_right (fun h' => h (mem_Icc.1 h').1)]
    have : r = 0 := by omega
    rw [this, hb.1, zero_mul]

/-- The slope of the card's mixed piece: `∑_i b_i c_i pV_i - pB = (1-θ) slL + θ slR`. -/
lemma card_slope (hb : IsBets k b) (lam θ : ℝ) (j : ℕ) :
    ∑ i ∈ Icc 1 k, b i * cc k b i * pV k b lam θ i j - pB lam θ j =
      (1 - θ) * slL k b lam j + θ * slR k b lam j := by
  have hpv : ∑ i ∈ Icc 1 k, b i * cc k b i * pV k b lam θ i j =
      (1 - θ) * (b (rL k b lam j) * cc k b (rL k b lam j)) +
        θ * (b (rR k b lam j) * cc k b (rR k b lam j)) := by
    rw [← sum_bc_ind hb (rL_le k b lam j), ← sum_bc_ind hb (rR_le k b lam j), mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold pV; ring
  rw [hpv, slL_eq hb, slR_eq hb]
  unfold pB
  split_ifs <;> ring

/-- With `(1-θ) SL + θ SR = 0`, the bluffs balance the bets for value. -/
lemma balance (hb : IsBets k b) {lam θ : ℝ}
    (hθ : (1 - θ) * (∑ j ∈ range n, slL k b lam j) + θ * ∑ j ∈ range n, slR k b lam j = 0) :
    Bal n k b lam θ := by
  have h : ∑ j ∈ range n, (∑ i ∈ Icc 1 k, b i * cc k b i * pV k b lam θ i j - pB lam θ j) = 0 := by
    rw [sum_congr rfl fun j _ => card_slope hb lam θ j, sum_add_distrib, ← mul_sum, ← mul_sum]
    exact hθ
  rw [sum_sub_distrib, sum_comm] at h
  unfold Bal Vtot Btot
  simp_rw [mul_sum]
  linarith

/-- The mixing probability: `θ` with `(1 - θ) SL + θ SR = 0`. -/
noncomputable def thetaOf (SL SR : ℝ) : ℝ := if SR - SL = 0 then 0 else -SL / (SR - SL)

lemma thetaOf_spec {SL SR : ℝ} (hL : SL ≤ 0) (hR : 0 ≤ SR) :
    0 ≤ thetaOf SL SR ∧ thetaOf SL SR ≤ 1 ∧
      (1 - thetaOf SL SR) * SL + thetaOf SL SR * SR = 0 := by
  unfold thetaOf
  split_ifs with h
  · have h1 : SL = 0 := by linarith
    have h2 : SR = 0 := by linarith
    subst h1 h2; norm_num
  · have hpos : 0 < SR - SL := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
    field_simp
    ring

/-! ### Every option that `betaStar` uses is a best reply to `γ^λ` -/

lemma sum_ind_gain (hb : IsBets k b) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) {j : ℕ} (hj : j < n) {r : ℕ} (hr : r ≤ k)
    (hv : 1 ≤ r → 1 + 2 * (j : ℝ) ≤ lam * cc k b r) :
    ∑ i ∈ Icc 1 k, (if r = i then (1 : ℝ) else 0) * betGain n (b i) (gammaLam b lam i) j =
      phi k b lam j r := by
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  by_cases h : 1 ≤ r
  · rw [ite_eq_left (mem_Icc.2 ⟨h, hr⟩), gain_val hb hlam (mem_Icc.2 ⟨h, hr⟩) hj (hv h)]
  · rw [ite_eq_right (fun h' => h (mem_Icc.1 h').1)]
    have : r = 0 := by omega
    rw [this, phi_zero hb]

/-- Against `γ^λ`, `betaStar` wins `Udeck λ`, the most that can be won. -/
theorem payoff_betaStar_gammaLam (hb : IsBets k b) {lam θ : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbal : Bal n k b lam θ) :
    payoff n k b (betaStar n k b lam θ) (gammaLam b lam) = Udeck n k b lam := by
  rw [payoff_eq_bet, Udeck_eq hb]
  refine sum_congr rfl fun j hj => ?_
  have hjn := mem_range.1 hj
  have hsplit : ∑ i ∈ Icc 1 k, betaStar n k b lam θ i j * betGain n (b i) (gammaLam b lam i) j =
      (1 - θ) * ∑ i ∈ Icc 1 k,
          (if rL k b lam j = i then (1 : ℝ) else 0) * betGain n (b i) (gammaLam b lam i) j +
        θ * ∑ i ∈ Icc 1 k,
          (if rR k b lam j = i then (1 : ℝ) else 0) * betGain n (b i) (gammaLam b lam i) j +
        pB lam θ j * ∑ i ∈ Icc 1 k, bw n k b lam θ i * betGain n (b i) (gammaLam b lam i) j := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold betaStar pV; ring
  have hL := sum_ind_gain hb hlam hjn (rL_le k b lam j)
    (fun h => val_of_le_rL hb (mem_Icc.2 ⟨h, rL_le k b lam j⟩) le_rfl)
  have hR := sum_ind_gain hb hlam hjn (rR_le k b lam j)
    (fun h => val_of_le_rR hb (mem_Icc.2 ⟨h, rR_le k b lam j⟩) le_rfl)
  have hbl : pB lam θ j * ∑ i ∈ Icc 1 k, bw n k b lam θ i * betGain n (b i) (gammaLam b lam i) j =
      max (2 * (j : ℝ) - lam) 0 := by
    rcases lt_trichotomy lam (2 * (j : ℝ)) with h | h | h
    · have hp : pB lam θ j = 1 := by
        unfold pB; rw [ite_eq_left h.le, ite_eq_left h]; ring
      have hB : Btot n lam θ ≠ 0 := by
        have := single_le_sum (f := fun j => pB lam θ j) (fun j _ => pB_nonneg hθ0 hθ1 j) hj
        rw [hp] at this
        exact (lt_of_lt_of_le one_pos this).ne'
      have e : ∀ i ∈ Icc 1 k, bw n k b lam θ i * betGain n (b i) (gammaLam b lam i) j =
          bw n k b lam θ i * (2 * (j : ℝ) - lam) := fun i hi => by
        rw [gain_bluff hb hlam hi hjn h.le]
      rw [max_eq_left (by linarith), hp, one_mul, sum_congr rfl e, ← sum_mul, sum_bw hbal hB,
        one_mul]
    · rw [max_eq_right (by linarith)]
      have : ∑ i ∈ Icc 1 k, bw n k b lam θ i * betGain n (b i) (gammaLam b lam i) j = 0 :=
        sum_eq_zero fun i hi => by rw [gain_bluff hb hlam hi hjn h.le, h, sub_self, mul_zero]
      rw [this, mul_zero]
    · rw [max_eq_right (by linarith)]
      have hp : pB lam θ j = 0 := by
        unfold pB; rw [ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le)]; ring
      rw [hp, zero_mul]
  rw [hsplit, hL, hR, hbl, ← hingeV_eq_rL hb, ← hingeV_eq_rR hb]
  ring

/-! ### `γ^λ` is a best reply to `betaStar` -/

/-- If the bluffs all come from cards below `d` (cards with more higher cards), a call with `d`
changes the first player's total by at most `∑ (bi · value - (bi+2) · bluff)`. -/
lemma callGain_le_bal {bi : ℝ} (hbi : 0 ≤ bi) {f val blf : ℕ → ℝ} {d : ℕ}
    (hf : ∀ j ∈ range n, f j = val j + blf j) (hv : ∀ j ∈ range n, 0 ≤ val j)
    (h : ∀ j ∈ range n, blf j ≠ 0 → d < j) :
    callGain n bi f d ≤ ∑ j ∈ range n, (bi * val j - (bi + 2) * blf j) := by
  unfold callGain
  refine sum_le_sum fun j hj => ?_
  have hv' := hv j hj
  rw [hf j hj]
  by_cases h1 : j < d
  · have hb0 : blf j = 0 := by
      by_contra h'
      have := h j hj h'
      omega
    rw [ite_eq_left h1, hb0]
    linarith
  · by_cases h2 : d < j
    · rw [ite_eq_right h1, ite_eq_left h2]
      nlinarith [mul_nonneg hbi hv']
    · have hb0 : blf j = 0 := by
        by_contra h'
        exact h2 (h j hj h')
      rw [ite_eq_right h1, ite_eq_right h2, hb0]
      nlinarith [mul_nonneg hbi hv']

/-- If the bets for value all come from cards above `d`, a call with `d` changes the first
player's total by at least `∑ (bi · value - (bi+2) · bluff)`. -/
lemma callGain_ge_bal {bi : ℝ} (hbi : 0 ≤ bi) {f val blf : ℕ → ℝ} {d : ℕ}
    (hf : ∀ j ∈ range n, f j = val j + blf j) (hbl : ∀ j ∈ range n, 0 ≤ blf j)
    (h : ∀ j ∈ range n, val j ≠ 0 → j < d) :
    ∑ j ∈ range n, (bi * val j - (bi + 2) * blf j) ≤ callGain n bi f d := by
  unfold callGain
  refine sum_le_sum fun j hj => ?_
  have hb' := hbl j hj
  rw [hf j hj]
  by_cases h1 : j < d
  · rw [ite_eq_left h1]
    nlinarith [mul_nonneg hbi hb']
  · have hv0 : val j = 0 := by
      by_contra h'
      exact h1 (h j hj h')
    by_cases h2 : d < j
    · rw [ite_eq_right h1, ite_eq_left h2, hv0]
      linarith
    · rw [ite_eq_right h1, ite_eq_right h2, hv0]
      nlinarith [mul_nonneg hbi hb']

/-- For every bet `b_i` the bluffs are `b_i/(b_i+2)` times the bets for value. -/
lemma bal_bet (hb : IsBets k b) {lam θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbal : Bal n k b lam θ) {i : ℕ} (hi : i ∈ Icc 1 k) :
    ∑ j ∈ range n, (b i * pV k b lam θ i j - (b i + 2) * (pB lam θ j * bw n k b lam θ i)) =
      0 := by
  have hbi := hb.pos (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  have hci := cc_pos hb (mem_Icc.1 hi).2
  have e : ∑ j ∈ range n, (b i * pV k b lam θ i j - (b i + 2) * (pB lam θ j * bw n k b lam θ i)) =
      b i * Vtot n k b lam θ i - (b i + 2) * (Btot n lam θ * bw n k b lam θ i) := by
    unfold Vtot Btot
    rw [sum_sub_distrib, mul_sum, sum_mul, mul_sum]
  rw [e]
  by_cases hB : Btot n lam θ = 0
  · have hV : Vtot n k b lam θ i = 0 := by
      have h0 := hbal
      rw [Bal, hB] at h0
      have := (sum_eq_zero_iff_of_nonneg fun l hl => mul_nonneg
        (mul_nonneg (hb.nonneg (mem_Icc.1 hl).2) (cc_nonneg hb l))
        (Vtot_nonneg hθ0 hθ1 l)).1 h0 i hi
      rcases mul_eq_zero.1 this with h | h
      · exfalso
        have := mul_pos hbi hci
        linarith
      · exact h
    rw [hB, hV]; ring
  · unfold bw
    rw [cc_of_le (mem_Icc.1 hi).2]
    have hne : b i + 2 ≠ 0 := by linarith
    field_simp
    ring

/-- `γ^λ` is a best reply to `betaStar`: every strategy of the second player concedes at least as
much. -/
theorem gammaLam_best (hb : IsBets k b) {lam θ : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbal : Bal n k b lam θ) {γ : ℕ → ℕ → ℝ} (hγ : IsStrat2 n k γ) :
    payoff n k b (betaStar n k b lam θ) (gammaLam b lam) ≤
      payoff n k b (betaStar n k b lam θ) γ := by
  have h := payoff_sub_gamma n k b (betaStar n k b lam θ) (gammaLam b lam) γ
  suffices 0 ≤ ∑ i ∈ Icc 1 k, ∑ d ∈ range n,
      (γ i d - gammaLam b lam i d) * callGain n (b i) (betaStar n k b lam θ i) d by linarith
  refine sum_nonneg fun i hi => sum_nonneg fun d hd => ?_
  have hik := mem_Icc.1 hi
  have hbi := hb.nonneg hik.2
  have hf : ∀ j ∈ range n, betaStar n k b lam θ i j =
      pV k b lam θ i j + pB lam θ j * bw n k b lam θ i := fun j _ => rfl
  have hv : ∀ j ∈ range n, 0 ≤ pV k b lam θ i j := fun j _ => pV_nonneg hθ0 hθ1 i j
  have hbl : ∀ j ∈ range n, 0 ≤ pB lam θ j * bw n k b lam θ i := fun j _ =>
    mul_nonneg (pB_nonneg hθ0 hθ1 j) (bw_nonneg hθ0 hθ1 hb hik.2)
  have hbal0 := bal_bet hb hθ0 hθ1 hbal hi
  -- the bets `b_i` for value come from cards `j` with `1 + 2j ≤ λ c_i`
  have Fv : ∀ j ∈ range n, pV k b lam θ i j ≠ 0 → 1 + 2 * (j : ℝ) ≤ lam * cc k b i := by
    intro j _ h'
    by_cases hL : rL k b lam j = i
    · exact val_of_le_rL hb hi hL.ge
    · by_cases hR : rR k b lam j = i
      · exact val_of_le_rR hb hi hR.ge
      · exfalso; apply h'; unfold pV; rw [ite_eq_right hL, ite_eq_right hR]; ring
  -- the bluffs come from cards `j` with `λ ≤ 2j`
  have Fb : ∀ j ∈ range n, pB lam θ j * bw n k b lam θ i ≠ 0 → lam ≤ 2 * (j : ℝ) := by
    intro j _ h'
    by_contra hc
    push Not at hc
    apply h'
    have : pB lam θ j = 0 := by
      unfold pB; rw [ite_eq_right (not_le.2 hc), ite_eq_right (not_lt.2 hc.le)]; ring
    rw [this, zero_mul]
  have hγ1 := hγ i hi d hd
  have hc0 := cc_nonneg hb i
  have hch := cc_le_half hb i
  have hlc : lam * cc k b i ≤ lam / 2 := by nlinarith [hlam.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [gammaLam_eq hik.2]
  by_cases hA : 1 + 2 * (d : ℝ) ≤ lam * cc k b i
  · -- the card `d` calls: a call gains at most `0`
    have hU := callGain_le_bal hbi hf hv fun j hj h' => by
      have h1 := Fb j hj h'
      have : (d : ℝ) < j := by linarith
      exact_mod_cast this
    rw [topCall_one (by linarith)]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hγ1.2]) (hU.trans hbal0.le)
  · by_cases hC : lam ≤ 2 * (d : ℝ)
    · -- the card `d` folds: a call gains at least `0`
      have hL := callGain_ge_bal hbi hf hbl fun j hj h' => by
        have h1 := Fv j hj h'
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have : (j : ℝ) < d := by linarith
        exact_mod_cast this
      rw [topCall_zero (by linarith), sub_zero]
      exact mul_nonneg hγ1.1 (hbal0.symm.le.trans hL)
    · -- indifference: a call gains `0`
      push Not at hA hC
      have hU := callGain_le_bal hbi hf hv fun j hj h' => by
        have h1 := Fb j hj h'
        have : (d : ℝ) < j := by linarith
        exact_mod_cast this
      have hL := callGain_ge_bal hbi hf hbl fun j hj h' => by
        have h1 := Fv j hj h'
        have : (j : ℝ) < d := by linarith
        exact_mod_cast this
      have h0 : callGain n (b i) (betaStar n k b lam θ i) d = 0 := by linarith
      rw [h0, mul_zero]

/-! ### Theorem `thm:bets` (c): the value -/

/-- The first player's optimal strategy at the level `λ`: `betaStar` with the mixing probability
`θ = thetaOf SL SR` of the left and right slopes of `Udeck` at `λ`. -/
noncomputable def betaOpt (n k : ℕ) (b : ℕ → ℝ) (lam : ℝ) : ℕ → ℕ → ℝ :=
  betaStar n k b lam (thetaOf (∑ j ∈ range n, slL k b lam j) (∑ j ∈ range n, slR k b lam j))

/-- **The first player's guarantee.**  At a minimiser `λ*` of `Udeck` on `[0, (b_1+2)n]`,
`betaOpt n k b λ*` is a strategy of the first player, it wins `Udeck λ*` against `γ^{λ*}`, and it
wins at least `Udeck λ*`, summed over the deals, against every strategy of the second player. -/
theorem guarantee (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n))
    (hmin : IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lamStar) :
    IsStrat1 n k (betaOpt n k b lamStar) ∧
      payoff n k b (betaOpt n k b lamStar) (gammaLam b lamStar) = Udeck n k b lamStar ∧
      ∀ γ, IsStrat2 n k γ → Udeck n k b lamStar ≤ payoff n k b (betaOpt n k b lamStar) γ := by
  obtain ⟨hL, hR⟩ := slopes_of_min hb hk hls hmin
  obtain ⟨hθ0, hθ1, hθ⟩ := thetaOf_spec hL hR
  have hbal := balance hb hθ
  have hpay := payoff_betaStar_gammaLam hb hls hθ0 hθ1 hbal
  refine ⟨betaStar_strat hb hθ0 hθ1 hbal, hpay, fun γ hγ => ?_⟩
  rw [← hpay]
  exact gammaLam_best hb hls hθ0 hθ1 hbal hγ

/-- **Theorem `thm:bets` (c), the value, with no hypothesis beyond the paper's.**  Let the deck
consist of the cards `1, …, n`, dealt without replacement, let `b_1 < ⋯ < b_k` be the bets and let
`λ*` minimise `Udeck λ = ∑_{j<n} max{0, 2j - λ, max_i b_i (λ/(b_i+2) - 1 - 2j)}` on
`[0, (b_1+2)n]` (a minimiser exists by `BetsDeck.exists_min_Udeck`).  Then the first player's
strategy `betaOpt n k b λ*` wins at least `Udeck λ*`, summed over the `n(n-1)` deals, against
every strategy of the second player; the second player's strategy `γ^{λ*}`, which calls the bet
`b_i` with the `λ*/(b_i+2)` highest cards and the next card with the fractional probability, holds
the first player to at most `Udeck λ*` against every strategy; the two strategies form an
equilibrium with the total `Udeck λ*`; and a number `V` is the value of the game per deal (the
first player has a strategy that guarantees `n(n-1)V` and the second player has one that concedes
at most `n(n-1)V`) if and only if `n(n-1)V = Udeck λ*`.  So `n(n-1)V = min Udeck`, and `γ^{λ*}` is
optimal for the second player. -/
theorem deck_value_uncond (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n))
    (hmin : IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lamStar) :
    IsStrat1 n k (betaOpt n k b lamStar) ∧
      (∀ γ, IsStrat2 n k γ → Udeck n k b lamStar ≤ payoff n k b (betaOpt n k b lamStar) γ) ∧
      IsStrat2 n k (gammaLam b lamStar) ∧
      (∀ β, IsStrat1 n k β → payoff n k b β (gammaLam b lamStar) ≤ Udeck n k b lamStar) ∧
      IsEquilibrium n k b (betaOpt n k b lamStar) (gammaLam b lamStar) ∧
      payoff n k b (betaOpt n k b lamStar) (gammaLam b lamStar) = Udeck n k b lamStar ∧
      ∀ V : ℝ, ((∃ β, IsStrat1 n k β ∧ ∀ γ, IsStrat2 n k γ → n * (n - 1) * V ≤ payoff n k b β γ) ∧
          (∃ γ, IsStrat2 n k γ ∧ ∀ β, IsStrat1 n k β → payoff n k b β γ ≤ n * (n - 1) * V)) ↔
        n * (n - 1) * V = Udeck n k b lamStar := by
  obtain ⟨hs, hup, -⟩ := deck_minimiser hb hk hls hmin
  obtain ⟨hβ, heq, hguar⟩ := guarantee hb hk hls hmin
  refine ⟨hβ, hguar, hs, hup, ⟨hβ, hs, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩, heq, fun V => ?_⟩
  · rw [heq]; exact hup β' hβ'
  · rw [heq]; exact hguar γ' hγ'
  · constructor
    · rintro ⟨h1, h2⟩
      exact (deck_value hb hk hls hmin V h1 h2).1
    · intro hV
      refine ⟨⟨betaOpt n k b lamStar, hβ, fun γ hγ => ?_⟩, ⟨gammaLam b lamStar, hs, fun β hβ' => ?_⟩⟩
      · rw [hV]; exact hguar γ hγ
      · rw [hV]; exact hup β hβ'

end VNGeneral.BetsValue
