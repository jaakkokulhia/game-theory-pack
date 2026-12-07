import KuhnLean.KNGaps.KuhnAll1A
import KuhnLean.KNGaps.KuhnAll1B

/-!
# Kuhn poker: all optimal strategies for the bet 1 (Corollary `cor:all1`)

The section "All optimal strategies" of *Kuhn Poker with n Cards and Any Bet Size*, Corollary
`cor:all1`: for the bet 1 and every `n ≥ 3`, every optimal strategy of the second player bets
after a check as `y_n` does, and the second player's optimal strategy is unique if and only if
`n = 3`; for `n ≥ 21`, the first player's optimal strategies form a polytope of dimension `n - 4`
if `n` is even, `n - 2` if `n ≡ 3` or `5` (mod 6), and `n` if `n ≡ 1` (mod 6).

The main declarations:

* `opt_one`: for every `n ≥ 3`, `valueSum n 1` is `n(n-1)` times the value of the game (both
  players can guarantee it, by Theorem `thm:value1`), and `y_n` is optimal; `optX_one_iff`,
  `optY_one_iff`: so `OptX n 1` and `OptY n 1` mean that a strategy guarantees whatever any
  strategy of the same player guarantees.
* `lemmaMixed_one`: Lemma `lem:mixed` holds for the bet 1 and every `n ≥ 4`; `xo_optX_one`: `x°_n`
  is optimal.
* `bet_one`: every optimal strategy of the second player bets after a check as `y_n` does.
* `optY_three`: the only optimal strategy of the second player for 3 cards; `unique_iff`: the
  second player's optimal strategy is unique if and only if `n = 3`.
* `dim_one`: the dimension of the set of the first player's optimal strategies, from part (b) of
  Theorem `thm:all`.
* `cor_all1`: the corollary.

The paper treats `4 ≤ n ≤ 20` by a computer program and `n ≥ 21` by Theorem `thm:all`; here the
same argument serves every `n ≥ 4`, only the facts of Lemma `lem:his` for `n = 4, 5, 6`, where
`μ < 1`, being computed (`his_4`, `his_5`, `his_6`). So the part on the second player does not use
Theorem `thm:all`; the part on the first player uses part (b) of it, which is the hypothesis `hB`
of `cor_all1`.
-/

namespace KNGaps.KuhnAll1

open Kuhn KNGaps.KuhnAll KNGaps.KuhnLemHis Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {n : ℕ}

/-! ## The value and optimality for the bet 1 -/

section value

/-- For the bet 1 and every `n ≥ 3`, `valueSum n 1` is `n(n-1)` times the value: the first player
has a strategy that guarantees it, and `y_n` holds the first player to it. -/
theorem opt_one (hn : 3 ≤ n) : (∃ x, OptX n (1 : K) x) ∧ OptY n (1 : K) (yn n 1) := by
  obtain ⟨h1, h2, x, h3, h4⟩ := theorem4 (K := K) hn
  have e := valueSum_one (K := K) (show 1 ≤ n by omega)
  exact ⟨⟨x, h3, fun y hy => e.trans_le (h4 y hy)⟩, h1, fun x hx => (h2 x hx).trans_eq e.symm⟩

/-- For the bet 1 and every `n ≥ 3`, a strategy of the first player is optimal in the sense of
`OptX` if and only if it guarantees whatever any strategy of the first player guarantees. -/
theorem optX_one_iff (hn : 3 ≤ n) (x : First K) : OptX n (1 : K) x ↔
    IsFirst n x ∧ ∀ x', IsFirst n x' → ∀ v, (∀ y, IsSecond n y → v ≤ payoff n 1 x' y) →
      ∀ y, IsSecond n y → v ≤ payoff n 1 x y := by
  obtain ⟨⟨x0, h1, h2⟩, h3, h4⟩ := opt_one (K := K) hn
  refine ⟨fun h => ⟨h.1, fun x' hx' v hv y hy => ?_⟩, fun h => ⟨h.1, fun y hy => ?_⟩⟩
  · exact ((hv _ h3).trans (h4 x' hx')).trans (h.2 y hy)
  · exact h.2 x0 h1 _ h2 y hy

/-- For the bet 1 and every `n ≥ 3`, a strategy of the second player is optimal in the sense of
`OptY` if and only if it holds the first player to whatever any strategy of the second player
does. -/
theorem optY_one_iff (hn : 3 ≤ n) (y : Second K) : OptY n (1 : K) y ↔
    IsSecond n y ∧ ∀ y', IsSecond n y' → ∀ v, (∀ x, IsFirst n x → payoff n 1 x y' ≤ v) →
      ∀ x, IsFirst n x → payoff n 1 x y ≤ v := by
  obtain ⟨⟨x0, h1, h2⟩, h3, h4⟩ := opt_one (K := K) hn
  refine ⟨fun h => ⟨h.1, fun y' hy' v hv x hx => ?_⟩, fun h => ⟨h.1, fun x hx => ?_⟩⟩
  · exact (h.2 x hx).trans ((h2 y' hy').trans (hv x0 h1))
  · exact h.2 _ h3 _ h4 x hx

end value

/-! ## The bet 1 and `n ≥ 4`: the cards `d₁`, `d₂` and the probabilities of `x°_n` -/

section bet1

/-- For the bet 1, `d₁ = ⌊(n-1)/6⌋ + 1`. -/
lemma dc1_one (hn : 1 ≤ n) : dc1 n (1 : K) = (n - 1) / 6 + 1 := by
  have e : mu n (1 : K) = ((n - 1 : ℕ) : K) / ((6 : ℕ) : K) := by
    unfold mu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [dc1, e, Nat.floor_div_eq_div]

/-- For the bet 1, `d₂ = n - ⌊(n-1)/2⌋`. -/
lemma dc2_one (hn : 1 ≤ n) : dc2 n (1 : K) = n - (n - 1) / 2 := by
  have e : nu n (1 : K) = ((n - 1 : ℕ) : K) / ((2 : ℕ) : K) := by
    unfold nu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [dc2, e, Nat.floor_div_eq_div]

/-- For the bet 1 and `n ≥ 4` there are a card strictly between `d₁` and `d₂` and a card above
`d₂`. -/
lemma cards_one (hn : 4 ≤ n) : dc1 n (1 : K) + 2 ≤ dc2 n (1 : K) ∧ dc2 n (1 : K) < n := by
  rw [dc1_one (by omega), dc2_one (by omega)]
  omega

/-- For the bet 1 and `n ≥ 4`, the probabilities of `x°_n` lie strictly between 0 and 1. -/
lemma probs_one (hn : 4 ≤ n) :
    0 < rL n (1 : K) ∧ rL n (1 : K) < rH n (1 : K) ∧ rH n (1 : K) < 1 ∧ 0 < rM n (1 : K) ∧
      rM n (1 : K) < 1 := by
  obtain ⟨-, e1, e2⟩ := dc_cast (one_pos (α := K)) (show 1 ≤ n by omega)
  obtain ⟨h1, h2⟩ := cards_one (K := K) hn
  -- `2 M - 1 < 4 T` and `T < 3 d₁`
  have h3 : 6 * dc2 n (1 : K) ≤ 4 * n + 2 * dc1 n (1 : K) + 2 := by
    rw [dc1_one (by omega), dc2_one (by omega)]
    omega
  have h4 : n < dc2 n (1 : K) + 3 * dc1 n (1 : K) := by
    rw [dc1_one (by omega), dc2_one (by omega)]
    omega
  have k0 : (1 : K) ≤ dc1 n (1 : K) := by
    have : 1 ≤ dc1 n (1 : K) := by unfold dc1; omega
    exact_mod_cast this
  have k1 : (dc1 n (1 : K) : K) + 2 ≤ dc2 n (1 : K) := by exact_mod_cast h1
  have k2 : (dc2 n (1 : K) : K) + 1 ≤ n := by exact_mod_cast h2
  have k3 : 6 * (dc2 n (1 : K) : K) ≤ 4 * n + 2 * dc1 n (1 : K) + 2 := by exact_mod_cast h3
  have k4 : (n : K) < dc2 n (1 : K) + 3 * dc1 n (1 : K) := by exact_mod_cast h4
  have hH0 : 0 < rH n (1 : K) := by
    rw [rH, MM, TT, ← e1, ← e2, sub_pos, div_lt_one (by linarith)]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rL, TT, ← e1, ← e2]
    exact div_pos (mul_pos (by linarith) hH0) (by linarith)
  · rw [rL, TT, ← e1, ← e2, div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [rH, MM, TT, ← e1, ← e2, sub_lt_self_iff]
    exact div_pos (by linarith) (by linarith)
  · rw [rM, MM, ← e1, ← e2]
    exact div_pos (by linarith) (by linarith)
  · rw [rM, MM, ← e1, ← e2, div_lt_one (by linarith)]
    linarith

end bet1

/-! ## The best actions against `y_n`: the facts of Lemma `lem:his` for the bet 1 and `n ≥ 4` -/

section his

/-- The probabilities of `y_4` for the bet 1. -/
lemma yn_4 : (yn 4 (1 : K)).call 1 = 0 ∧ (yn 4 (1 : K)).call 2 = 0 ∧ (yn 4 (1 : K)).call 3 = 1 ∧
    (yn 4 (1 : K)).call 4 = 1 ∧ (yn 4 (1 : K)).bet 1 = 1 / 2 ∧ (yn 4 (1 : K)).bet 2 = 0 ∧
    (yn 4 (1 : K)).bet 3 = 1 / 2 ∧ (yn 4 (1 : K)).bet 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [yn, ov, lam, mu, nu, max_def, min_def]

/-- The probabilities of `y_5` for the bet 1. -/
lemma yn_5 : (yn 5 (1 : K)).call 1 = 0 ∧ (yn 5 (1 : K)).call 2 = 0 ∧
    (yn 5 (1 : K)).call 3 = 2 / 3 ∧ (yn 5 (1 : K)).call 4 = 1 ∧ (yn 5 (1 : K)).call 5 = 1 ∧
    (yn 5 (1 : K)).bet 1 = 2 / 3 ∧ (yn 5 (1 : K)).bet 2 = 0 ∧ (yn 5 (1 : K)).bet 3 = 0 ∧
    (yn 5 (1 : K)).bet 4 = 1 ∧ (yn 5 (1 : K)).bet 5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [yn, ov, lam, mu, nu, max_def, min_def]

/-- The probabilities of `y_6` for the bet 1. -/
lemma yn_6 : (yn 6 (1 : K)).call 1 = 0 ∧ (yn 6 (1 : K)).call 2 = 0 ∧
    (yn 6 (1 : K)).call 3 = 1 / 3 ∧ (yn 6 (1 : K)).call 4 = 1 ∧ (yn 6 (1 : K)).call 5 = 1 ∧
    (yn 6 (1 : K)).call 6 = 1 ∧ (yn 6 (1 : K)).bet 1 = 5 / 6 ∧ (yn 6 (1 : K)).bet 2 = 0 ∧
    (yn 6 (1 : K)).bet 3 = 0 ∧ (yn 6 (1 : K)).bet 4 = 1 / 2 ∧ (yn 6 (1 : K)).bet 5 = 1 ∧
    (yn 6 (1 : K)).bet 6 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [yn, ov, lam, mu, nu, max_def, min_def]

/-- The facts of Lemma `lem:his` for the bet 1 and 4 cards, where `μ < 1`, computed exactly. -/
lemma his_4 : His 4 (1 : K) := by
  have e1 : dc1 4 (1 : K) = 1 := by rw [dc1_one (by norm_num)]
  have e2 : dc2 4 (1 : K) = 3 := by rw [dc2_one (by norm_num)]
  obtain ⟨g1, g2, g3, g4, b1, b2, b3, b4⟩ := yn_4 (K := K)
  refine ⟨fun c h1 h2 => ?_, fun c h1 h2 => ?_, ?_, fun c h1 h2 => ?_⟩
  · rw [e1] at h2
    obtain rfl : c = 1 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_1_4, g1, g2, g3, g4, b1, b2, b3, b4]
  · rw [e1] at h1
    rw [e2] at h2
    obtain rfl : c = 2 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_2_4, fs_Ico_1_2, g1, g2, g3, g4, b1, b2, b3, b4]
  · rw [e2]
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_3_4, fs_Ico_1_3, g1, g2, g3, g4, b1, b2, b3, b4]
  · rw [e2] at h1
    obtain rfl : c = 4 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ico_1_4, g1, g2, g3, g4, b1, b2, b3, b4]

/-- The facts of Lemma `lem:his` for the bet 1 and 5 cards, where `μ < 1`, computed exactly. -/
lemma his_5 : His 5 (1 : K) := by
  have e1 : dc1 5 (1 : K) = 1 := by rw [dc1_one (by norm_num)]
  have e2 : dc2 5 (1 : K) = 3 := by rw [dc2_one (by norm_num)]
  obtain ⟨g1, g2, g3, g4, g5, b1, b2, b3, b4, b5⟩ := yn_5 (K := K)
  refine ⟨fun c h1 h2 => ?_, fun c h1 h2 => ?_, ?_, fun c h1 h2 => ?_⟩
  · rw [e1] at h2
    obtain rfl : c = 1 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_1_5, g1, g2, g3, g4, g5, b1, b2, b3, b4, b5]
  · rw [e1] at h1
    rw [e2] at h2
    obtain rfl : c = 2 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_2_5, fs_Ico_1_2, g1, g2, g3, g4, g5, b1, b2, b3, b4, b5]
  · rw [e2]
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_3_5, fs_Ico_1_3, g1, g2, g3, g4, g5, b1, b2, b3, b4, b5]
  · rw [e2] at h1
    obtain rfl | rfl : c = 4 ∨ c = 5 := by omega
    · norm_num [WB, WK, WF, lo, hi, fs_Ioc_4_5, fs_Ico_1_4, g1, g2, g3, g4, g5, b1, b2, b3, b4, b5]
    · norm_num [WB, WK, WF, lo, hi, fs_Ico_1_5, g1, g2, g3, g4, g5, b1, b2, b3, b4, b5]

/-- The facts of Lemma `lem:his` for the bet 1 and 6 cards, where `μ < 1`, computed exactly. -/
lemma his_6 : His 6 (1 : K) := by
  have e1 : dc1 6 (1 : K) = 1 := by rw [dc1_one (by norm_num)]
  have e2 : dc2 6 (1 : K) = 4 := by rw [dc2_one (by norm_num)]
  obtain ⟨g1, g2, g3, g4, g5, g6, b1, b2, b3, b4, b5, b6⟩ := yn_6 (K := K)
  refine ⟨fun c h1 h2 => ?_, fun c h1 h2 => ?_, ?_, fun c h1 h2 => ?_⟩
  · rw [e1] at h2
    obtain rfl : c = 1 := by omega
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_1_6, g1, g2, g3, g4, g5, g6, b1, b2, b3, b4, b5, b6]
  · rw [e1] at h1
    rw [e2] at h2
    obtain rfl | rfl : c = 2 ∨ c = 3 := by omega
    · norm_num [WB, WK, WF, lo, hi, fs_Ioc_2_6, fs_Ico_1_2, g1, g2, g3, g4, g5, g6, b1, b2, b3,
        b4, b5, b6]
    · norm_num [WB, WK, WF, lo, hi, fs_Ioc_3_6, fs_Ico_1_3, g1, g2, g3, g4, g5, g6, b1, b2, b3,
        b4, b5, b6]
  · rw [e2]
    norm_num [WB, WK, WF, lo, hi, fs_Ioc_4_6, fs_Ico_1_4, g1, g2, g3, g4, g5, g6, b1, b2, b3, b4,
      b5, b6]
  · rw [e2] at h1
    obtain rfl | rfl : c = 5 ∨ c = 6 := by omega
    · norm_num [WB, WK, WF, lo, hi, fs_Ioc_5_6, fs_Ico_1_5, g1, g2, g3, g4, g5, g6, b1, b2, b3,
        b4, b5, b6]
    · norm_num [WB, WK, WF, lo, hi, fs_Ico_1_6, g1, g2, g3, g4, g5, g6, b1, b2, b3, b4, b5, b6]

/-- The facts of Lemma `lem:his` for the bet 1 and every `n ≥ 4`. -/
lemma his_one (hn : 4 ≤ n) : His n (1 : K) := by
  rcases le_or_gt 7 n with h7 | h7
  · refine his_of_mu one_pos ?_
    have : (7 : K) ≤ n := by exact_mod_cast h7
    unfold mu
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · interval_cases n
    exacts [his_4, his_5, his_6]

end his

/-! ## `x°_n` for the bet 1 and `n ≥ 4` -/

section mixed

/-- Lemma `lem:mixed` for the bet 1 and every `n ≥ 4`: the probabilities of `x°_n` lie strictly
between 0 and 1, `x°_n` and `y_n` are best replies to each other, and `z` and `w` against `x°_n`
have the signs stated in the lemma. -/
theorem lemmaMixed_one (hn : 4 ≤ n) : LemmaMixed n (1 : K) :=
  lemmaMixed_of one_pos (by omega) (cards_one hn).1 (cards_one hn).2 (probs_one hn) (his_one hn)

/-- For the bet 1 and every `n ≥ 4`, `x°_n` is optimal. -/
theorem xo_optX_one (hn : 4 ≤ n) : OptX n (1 : K) (xo n 1) :=
  optX_xo one_pos (by omega) (lemmaMixed_one hn) (opt_one (by omega)).1

end mixed

/-! ## Three cards -/

section three

/-- An optimal strategy of the first player for 3 cards and the bet 1: bet with card 1 with
probability `1/6` and with card 3 with probability `1/2`, otherwise check; call a bet with card 2
with probability `1/2` and with card 3, and fold with card 1. -/
def x3 : First K where
  bet c := if c = 1 then 1 / 6 else if c = 3 then 1 / 2 else 0
  call c := if c = 1 then 0 else 1 / 2
  fold c := if c = 1 then 5 / 6 else if c = 2 then 1 / 2 else 0

omit [FloorRing K] in
lemma x3_isFirst : IsFirst 3 (x3 (K := K)) := by
  intro c hc
  rw [fs_Icc_1_3] at hc
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> norm_num [x3]

set_option linter.unusedSimpArgs false in
omit [FloorRing K] in
/-- `x3` guarantees `N(3) = -1/3`. -/
lemma x3_value : payoff 3 (1 : K) x3 never + ∑ d ∈ Icc 1 3, Mn 3 1 x3 d = N1 3 := by
  simp [payoff, dealPayoff, showdown, never, Mn, zz, ww, lo, hi, x3, N1, kappa1, fs_Icc_1_3,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ioc_1_3, fs_Ioc_2_3]
  norm_num [max_def, min_def]

/-- For the bet 1 and 3 cards, the second player has only one optimal strategy (Kuhn 1950): fold
with card 1, call with card 2 with probability `1/3` and with card 3; bet after a check with card
1 with probability `1/3`, check with card 2 and bet with card 3. -/
theorem optY_three {y : Second K} (hy : OptY 3 (1 : K) y) :
    y.call 1 = 0 ∧ y.call 2 = 1 / 3 ∧ y.call 3 = 1 ∧ y.bet 1 = 1 / 3 ∧ y.bet 2 = 0 ∧
      y.bet 3 = 1 := by
  have e := valueSum_one (K := K) (show 1 ≤ 3 by norm_num)
  have hx : ∀ y', IsSecond 3 y' → valueSum 3 (1 : K) ≤ payoff 3 1 x3 y' := fun y' hy' => by
    rw [e, ← x3_value]; exact Mn_le_payoff _ hy'
  obtain ⟨hs, hr⟩ := support_of_value x3_isFirst hy.1 hx hy.2
  have m1 : 1 ∈ Icc 1 3 := by decide
  have m2 : 2 ∈ Icc 1 3 := by decide
  have m3 : 3 ∈ Icc 1 3 := by decide
  -- `y` is a best reply to `x3`
  have z1 : 0 < zz 3 (1 : K) x3 1 := by
    norm_num [zz, lo, hi, x3, fs_Ioc_1_3]
  have z3 : zz 3 (1 : K) x3 3 < 0 := by
    norm_num [zz, lo, hi, x3, fs_Ico_1_3]
  have w2 : 0 < ww 3 (1 : K) x3 2 := by
    norm_num [ww, lo, hi, x3, fs_Ico_1_2, fs_Ioc_2_3]
  have w3 : ww 3 (1 : K) x3 3 < 0 := by
    norm_num [ww, lo, hi, x3, fs_Ico_1_3]
  have g1 : y.call 1 = 0 := le_antisymm (not_lt.1 fun h' => absurd ((hr 1 m1).1 h') (not_le.2 z1))
    (hy.1 1 m1).1
  have g3 : y.call 3 = 1 := le_antisymm (hy.1 3 m3).2.1 (not_lt.1 fun h' =>
    absurd ((hr 3 m3).2.1 h') (not_le.2 z3))
  have b2 : y.bet 2 = 0 := le_antisymm (not_lt.1 fun h' => absurd ((hr 2 m2).2.2.1 h')
    (not_le.2 w2)) (hy.1 2 m2).2.2.1
  have b3 : y.bet 3 = 1 := le_antisymm (hy.1 3 m3).2.2.2 (not_lt.1 fun h' =>
    absurd ((hr 3 m3).2.2.2 h') (not_le.2 w3))
  -- `x3` is indifferent between its two actions at the cards 1 and 2
  have le1 : ∀ c, WB 3 1 y c ≤ Mx 3 1 y c := fun c => le_max_left _ _
  have le2 : ∀ c, WK 3 1 y c ≤ Mx 3 1 y c := fun c => (le_max_left _ _).trans (le_max_right _ _)
  have le3 : ∀ c, WF 3 1 y c ≤ Mx 3 1 y c := fun c => (le_max_right _ _).trans (le_max_right _ _)
  have q1 : WB 3 1 y 1 = WF 3 1 y 1 :=
    le_antisymm ((le1 1).trans ((hs 1 m1).2.2 (by norm_num [x3])))
      ((le3 1).trans ((hs 1 m1).1 (by norm_num [x3])))
  have q2 : WK 3 1 y 2 = WF 3 1 y 2 :=
    le_antisymm ((le2 2).trans ((hs 2 m2).2.2 (by norm_num [x3])))
      ((le3 2).trans ((hs 2 m2).2.1 (by norm_num [x3])))
  norm_num [WB, WF, lo, hi, fs_Ioc_1_3, g3] at q1
  norm_num [WK, WF, lo, hi, fs_Ioc_2_3, fs_Ico_1_2, b3] at q2
  refine ⟨g1, by linarith, g3, by linarith, b2, b3⟩

end three

/-! ## The second player's optimal strategies -/

section second

/-- For the bet 1 and every `n ≥ 3`, every optimal strategy of the second player bets after a
check as `y_n` does. -/
theorem bet_one (hn : 3 ≤ n) {y : Second K} (hy : OptY n (1 : K) y) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ n) : y.bet d = (yn n 1).bet d := by
  rcases hn.lt_or_eq with h | rfl
  · exact bet_eq_yn one_pos (by omega) (cards_one h).1 (cards_one h).2 (lemmaMixed_one h)
      (xo_optX_one h) hy hd1 hd
  · obtain ⟨-, -, -, h1, h2, h3⟩ := optY_three hy
    obtain ⟨-, -, -, k1, k2, k3⟩ := optY_three (opt_one (K := K) le_rfl).2
    interval_cases d
    · rw [h1, k1]
    · rw [h2, k2]
    · rw [h3, k3]

/-- For the bet 1 and every `n ≥ 3`, the second player's optimal strategy is unique (as a vector,
that is, on the cards `1, …, n`) if and only if `n = 3`. -/
theorem unique_iff (hn : 3 ≤ n) : (∃! v, v ∈ Opt2 n 1) ↔ n = 3 := by
  constructor
  · rintro ⟨v, -, hv⟩
    by_contra hne
    have h4 : 4 ≤ n := by omega
    obtain ⟨c1, c2⟩ := cards_one (K := ℝ) h4
    have hy := (opt_one (K := ℝ) hn).2
    obtain ⟨t, ht, hm⟩ := exists_moved one_pos (by omega) c1 c2.le (his_one (K := ℝ) h4) hy
    have e : vec2 n (moved n 1 t) = vec2 n (yn n 1) :=
      (hv _ ⟨_, hm, rfl⟩).trans (hv _ ⟨_, hy, rfl⟩).symm
    have e' := congrFun (congrFun e ⟨dc1 n (1 : ℝ), by omega⟩) 0
    simp only [vec2, moved, Matrix.cons_val_zero] at e'
    rw [ite_eq_left trivial, ite_eq_right (by omega)] at e'
    linarith
  · rintro rfl
    have hy := (opt_one (K := ℝ) le_rfl).2
    refine ⟨vec2 3 (yn 3 1), ⟨_, hy, rfl⟩, ?_⟩
    rintro v ⟨y, hy', rfl⟩
    obtain ⟨g1, g2, g3, b1, b2, b3⟩ := optY_three hy
    obtain ⟨g1', g2', g3', b1', b2', b3'⟩ := optY_three hy'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vec2, *]

end second

/-! ## The dimension of the set of the first player's optimal strategies -/

section dims

/-- For the bet 1, the fractional part `φ` of `μ`. -/
lemma fract_mu_one (n : ℕ) : Int.fract (mu n (1 : K)) = (((n + 5) % 6 : ℕ) : K) / 6 := by
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, (((n + 5) / 6 : ℕ) : ℤ) - 1, ?_⟩
  · rw [div_lt_one (by norm_num)]
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  · have e := Nat.div_add_mod (n + 5) 6
    have e' : (6 : K) * ((n + 5) / 6 : ℕ) + ((n + 5) % 6 : ℕ) = n + 5 := by exact_mod_cast e
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    unfold mu
    linear_combination -e' / 6

/-- For the bet 1, the fractional part `ψ` of `ν`. -/
lemma fract_nu_one (n : ℕ) : Int.fract (nu n (1 : K)) = (((n + 1) % 2 : ℕ) : K) / 2 := by
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, (((n + 1) / 2 : ℕ) : ℤ) - 1, ?_⟩
  · rw [div_lt_one (by norm_num)]
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  · have e := Nat.div_add_mod (n + 1) 2
    have e' : (2 : K) * ((n + 1) / 2 : ℕ) + ((n + 1) % 2 : ℕ) = n + 1 := by exact_mod_cast e
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    unfold nu
    linear_combination -e' / 2

/-- For the bet 1, `φ = 0` exactly when `n ≡ 1` (mod 6). -/
lemma fract_mu_one_eq_zero (n : ℕ) : Int.fract (mu n (1 : K)) = 0 ↔ n % 6 = 1 := by
  rw [fract_mu_one, div_eq_zero_iff, or_iff_left (by norm_num), Nat.cast_eq_zero]
  omega

/-- For the bet 1, `ψ = 0` exactly when `n` is odd. -/
lemma fract_nu_one_eq_zero (n : ℕ) : Int.fract (nu n (1 : K)) = 0 ↔ n % 2 = 1 := by
  rw [fract_nu_one, div_eq_zero_iff, or_iff_left (by norm_num), Nat.cast_eq_zero]
  omega

omit [FloorRing K] in
/-- `n₁(1) = 41/2`. -/
lemma n1_one : n1 (1 : K) = 41 / 2 := by
  norm_num [n1, n0, max_def]

omit [FloorRing K] in
/-- For the bet 1, `n ≥ n₁(1)` means `n ≥ 21`. -/
lemma n1_one_le : n1 (1 : K) ≤ n ↔ 21 ≤ n := by
  rw [n1_one]
  constructor
  · intro h
    by_contra hc
    have : (n : K) ≤ 20 := by
      have : n ≤ 20 := by omega
      exact_mod_cast this
    linarith
  · intro h
    have : (21 : K) ≤ n := by exact_mod_cast h
    linarith

/-- The dimension of the set of the first player's optimal strategies for the bet 1, from part (b)
of Theorem `thm:all` for `n` cards. -/
theorem dim_one (h : Theorem24b n 1) :
    (Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) : ℤ) =
      if n % 2 = 0 then (n : ℤ) - 4 else if n % 6 = 1 then (n : ℤ) else (n : ℤ) - 2 := by
  rw [h.2, eps, eps]
  simp only [fract_mu_one_eq_zero (K := ℝ), fract_nu_one_eq_zero (K := ℝ)]
  split_ifs <;> omega

end dims

/-- **Corollary `cor:all1`.** Let the bet be 1 and `n ≥ 3`. Then `valueSum n 1` is `n(n-1)` times
the value of the game, and `y_n` is optimal (so that `OptX n 1` and `OptY n 1` mean optimal; see
also `optX_one_iff` and `optY_one_iff`). Every optimal strategy of the second player bets after a
check as `y_n` does, and the second player's optimal strategy is unique if and only if `n = 3`.
For `n ≥ 21`, the first player's optimal strategies form a polytope of dimension `n - 4` if `n` is
even, `n - 2` if `n ≡ 3` or `5` (mod 6), and `n` if `n ≡ 1` (mod 6).

The dimension is that of the affine hull. The hypothesis `hB` is part (b) of Theorem `thm:all`; it
is used for the bet 1 and `n ≥ 21` only. -/
theorem cor_all1 (hB : ∀ (n : ℕ) (β : ℝ), 0 < β → n1 β ≤ n → Theorem24b n β) {n : ℕ}
    (hn : 3 ≤ n) :
    -- `valueSum n 1` is `n(n-1)` times the value, and `y_n` is optimal
    ((∃ x, OptX n (1 : ℝ) x) ∧ OptY n (1 : ℝ) (yn n 1)) ∧
    -- every optimal strategy of the second player bets after a check as `y_n` does
    (∀ y, OptY n (1 : ℝ) y → ∀ d, 1 ≤ d → d ≤ n → y.bet d = (yn n 1).bet d) ∧
    -- the second player's optimal strategy is unique if and only if `n = 3`
    ((∃! v, v ∈ Opt2 n 1) ↔ n = 3) ∧
    -- the first player's optimal strategies
    (21 ≤ n → IsPolytope (Opt1 n 1) ∧
      (n % 2 = 0 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n - 4) ∧
      (n % 6 = 3 ∨ n % 6 = 5 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n - 2) ∧
      (n % 6 = 1 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n)) := by
  refine ⟨opt_one hn, fun y hy d hd1 hd => bet_one hn hy hd1 hd, unique_iff hn, fun h21 => ?_⟩
  have h := dim_one (hB n 1 one_pos (n1_one_le.2 h21))
  refine ⟨opt1_isPolytope n 1, fun h2 => ?_, fun h6 => ?_, fun h6 => ?_⟩
  · rw [ite_eq_left h2] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_left h6] at h
    omega

end KNGaps.KuhnAll1
