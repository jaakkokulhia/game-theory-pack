import KuhnLean.KNGaps.KuhnWorth2

/-!
# Lemmas `lem:threshold` and `lem:twoblocks` of the Kuhn paper

Section `sec:pw2`, the proof of Theorem `thm:worth2` (the bet 1).  A strategy of the second player
without randomisation is a set of cards with which to call a bet and a set `T` of cards with which
to bet after a check.  The first player's best payoff against a strategy `y` is
`∑_c max(W_B, W_K, W_F)(c)`, here `∑ c ∈ Icc 1 n, Mx n β y c`; the first player's pure best reply
`bestX` wins exactly this (`Kuhn.payoff_bestX`) and no strategy of the first player wins more
(`Kuhn.payoff_le_Mx`).

* `lemma_threshold` (Lemma `lem:threshold`): replacing the second player's calls by calls with
  the `C` highest cards, `C` the number of cards with which the second player calls, does not
  increase `W_B(c)` at any card, and so does not increase the first player's best payoff.  The
  paper states it for the bet 1 and remarks in Section `sec:open` that the argument does not
  depend on the bet; it is proved here for every bet `β ≥ 0`.
* `lemma_twoblocks` (Lemma `lem:twoblocks`): for a betting set `T` with `τ` elements and a whole
  number `μ` with `τ - 1 ≤ 4μ ≤ τ + 2`, the set `T'` of the `μ` lowest and the `τ - μ` highest
  cards gives at every card a value of `max(W_K, W_F)` at most its value for `T`.

Strategies are those of the namespace `Kuhn` (`Second ℚ`); a set of cards is given by its
indicator on the cards `1, …, n`.
-/

namespace KNGaps.KuhnBet2LemBlocks

open Finset Kuhn KNGaps.KuhnWorth2

/-- `C`: the number of cards `d ∈ {1, …, n}` with which `y` calls a bet (`y.call d = 1`). -/
def numCalls (n : ℕ) (y : Second ℚ) : ℕ := ((Icc 1 n).filter (fun d => y.call d = 1)).card

/-- `τ`: the number of cards `d ∈ {1, …, n}` with which `y` bets after a check (`y.bet d = 1`). -/
def numBets (n : ℕ) (y : Second ℚ) : ℕ := ((Icc 1 n).filter (fun d => y.bet d = 1)).card

/-- The strategy `y` with its calls replaced by calls with the `C` highest cards,
`C = numCalls n y`; it bets after a check as `y` does. -/
def callTop (n : ℕ) (y : Second ℚ) : Second ℚ := ⟨ind (n - numCalls n y) n, y.bet⟩

/-- The strategy `y` with its betting set `T` replaced by the set `T'` of the `μ` lowest and the
`τ - μ` highest cards, `τ = numBets n y`; it calls as `y` does. -/
def betTwo (n μ : ℕ) (y : Second ℚ) : Second ℚ :=
  ⟨y.call, fun d => ind 0 μ d + ind (n - (numBets n y - μ)) n d⟩

lemma Ico_eq_Icc (n : ℕ) : Ico 1 (n + 1) = Icc 1 n := by
  ext d; simp only [mem_Ico, mem_Icc]; omega

lemma numCalls_le (n : ℕ) (y : Second ℚ) : numCalls n y ≤ n :=
  (card_filter_le _ _).trans (by simp)

lemma numBets_le (n : ℕ) (y : Second ℚ) : numBets n y ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-! ## Lemma `lem:threshold` -/

/-- `W_B(c)` against `callTop n y`, at every bet `β ≥ 0`, is at most `W_B(c)` against `y`. -/
lemma WB_callTop_le {n : ℕ} {β : ℚ} (hβ : 0 ≤ β) (y : Second ℚ)
    (hy : ∀ d ∈ Icc 1 n, y.call d = 0 ∨ y.call d = 1) {c : ℕ} (hc : c ∈ Icc 1 n) :
    WB n β (callTop n y) c ≤ WB n β y c := by
  have hc' := mem_Icc.1 hc
  set C := numCalls n y with hCdef
  have hCn : C ≤ n := numCalls_le n y
  have hCq : lo y.call (n + 1) = C := by
    rw [lo_card _ hy le_rfl, Ico_eq_Icc]; rfl
  have e1 := lo_card _ hy (show c ≤ n + 1 by omega)
  have e2 := hi_card _ hy c
  have e3 := lo_split y.call hc
  have b1 := card_lo_le (fun d => y.call d = 1) c
  have b2 := card_hi_le (fun d => y.call d = 1) n c
  set g := ((Ico 1 c).filter (fun d => y.call d = 1)).card
  set h := ((Ioc c n).filter (fun d => y.call d = 1)).card
  have eB : WB n β (callTop n y) c = ((n : ℚ) - 1) +
      β * ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℚ) -
      (2 + β) * ((min n n - max c (n - C) : ℕ) : ℚ) := by
    simp only [WB, callTop, lo_ind, hi_ind, ← hCdef]
  have eB' : WB n β y c = ((n : ℚ) - 1) + β * (g : ℚ) - (2 + β) * (h : ℚ) := by
    simp only [WB, e1, e2]
  rw [eB, eB']
  -- the integer facts: `g' ≤ g` and `h ≤ h'` for the counts `g', h'` of `callTop n y`
  have key : (min c (n + 1) - max 1 (n - C + 1) : ℕ) ≤ g ∧ h ≤ (min n n - max c (n - C) : ℕ) := by
    rcases hy c hc with hc0 | hc1
    · rw [hc0, e1, e2, hCq] at e3
      have : g + h = C := by exact_mod_cast (show (g : ℚ) + h = C by linarith)
      omega
    · rw [hc1, e1, e2, hCq] at e3
      have : g + 1 + h = C := by exact_mod_cast (show (g : ℚ) + 1 + h = C by linarith)
      omega
  have k1 : ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℚ) ≤ g := by exact_mod_cast key.1
  have k2 : (h : ℚ) ≤ ((min n n - max c (n - C) : ℕ) : ℚ) := by exact_mod_cast key.2
  have m1 := mul_le_mul_of_nonneg_left k1 hβ
  have m2 := mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℚ) ≤ 2 + β)
  linarith

/-- **Lemma `lem:threshold`**, for every bet `β ≥ 0` (the paper: `β = 1`).

Hypotheses: `0 ≤ β`; `y` is a strategy of the second player whose calls are without
randomisation, `y.call d ∈ {0, 1}` at every card `d` (every strategy without randomisation,
`IsPure2 n y`, has this property; the bets may be arbitrary).  Let `C = numCalls n y` be the
number of cards with which `y` calls and `callTop n y` the strategy that calls with the `C`
highest cards and bets as `y` does.  Then:

* at every card `c`, `W_B(c)` against `callTop n y` is at most `W_B(c)` against `y`, and `W_K(c)`,
  `W_F(c)` are unchanged (the calls do not enter them);
* so the first player's best payoff `∑_c max(W_B, W_K, W_F)(c)` does not increase; equivalently,
  every strategy `x` of the first player wins against `callTop n y` at most what the first
  player's best reply `bestX n β y` wins against `y`;
* if `y` is a strategy without randomisation, so is `callTop n y`. -/
theorem lemma_threshold {n : ℕ} {β : ℚ} (hβ : 0 ≤ β) (y : Second ℚ)
    (hy : ∀ d ∈ Icc 1 n, y.call d = 0 ∨ y.call d = 1) :
    (∀ c ∈ Icc 1 n, WB n β (callTop n y) c ≤ WB n β y c ∧
        WK n β (callTop n y) c = WK n β y c ∧ WF n β (callTop n y) c = WF n β y c) ∧
      ∑ c ∈ Icc 1 n, Mx n β (callTop n y) c ≤ ∑ c ∈ Icc 1 n, Mx n β y c ∧
      (∀ x, IsFirst n x → payoff n β x (callTop n y) ≤ payoff n β (bestX n β y) y) ∧
      (IsPure2 n y → IsSecond n (callTop n y) ∧ IsPure2 n (callTop n y)) := by
  have hcard : ∀ c ∈ Icc 1 n, WB n β (callTop n y) c ≤ WB n β y c ∧
      WK n β (callTop n y) c = WK n β y c ∧ WF n β (callTop n y) c = WF n β y c :=
    fun c hc => ⟨WB_callTop_le hβ y hy hc, rfl, rfl⟩
  have hsum : ∑ c ∈ Icc 1 n, Mx n β (callTop n y) c ≤ ∑ c ∈ Icc 1 n, Mx n β y c := by
    refine sum_le_sum fun c hc => ?_
    obtain ⟨h1, h2, h3⟩ := hcard c hc
    unfold Mx
    rw [h2, h3]
    exact max_le_max h1 le_rfl
  refine ⟨hcard, hsum, fun x hx => ?_, fun hp => ?_⟩
  · rw [payoff_bestX]
    exact (payoff_le_Mx _ hx).trans hsum
  · have hp' : IsPure2 n (callTop n y) := fun d hd => ⟨ind_01 _ _ _, (hp d hd).2⟩
    refine ⟨fun d hd => ?_, hp'⟩
    obtain ⟨h1, h2⟩ := hp' d hd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [h1, h2] <;> norm_num

/-! ## Lemma `lem:twoblocks` -/

/-- The bets of `betTwo n μ y`: on the cards, the indicator of the `μ` lowest and the `τ - μ`
highest cards. -/
lemma betTwo_bet (n μ : ℕ) (y : Second ℚ) (d : ℕ) :
    (betTwo n μ y).bet d =
      if (1 ≤ d ∧ d ≤ μ) ∨ (n - (numBets n y - μ) < d ∧ d ≤ n) then 1 else 0 := by
  have := numBets_le n y
  simp only [betTwo, ind]
  split_ifs <;> first | omega | norm_num

/-- `T'` has `τ` elements: the `μ` lowest and the `τ - μ` highest cards, when `μ ≤ τ`. -/
lemma numBets_betTwo {n μ : ℕ} (y : Second ℚ) (hμ : μ ≤ numBets n y) :
    numBets n (betTwo n μ y) = numBets n y := by
  have hT := numBets_le n y
  have e : (Icc 1 n).filter (fun d => (betTwo n μ y).bet d = 1) =
      Icc 1 μ ∪ Ioc (n - (numBets n y - μ)) n := by
    ext d
    rw [mem_filter, betTwo_bet, mem_union, mem_Icc, mem_Icc, mem_Ioc]
    by_cases hd : (1 ≤ d ∧ d ≤ μ) ∨ (n - (numBets n y - μ) < d ∧ d ≤ n)
    · rw [ite_eq_left hd]
      constructor
      · intro _; exact hd
      · intro _; exact ⟨by omega, rfl⟩
    · rw [ite_eq_right hd]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd h hd
  have hd : Disjoint (Icc 1 μ) (Ioc (n - (numBets n y - μ)) n) := by
    rw [disjoint_left]
    intro d h1 h2
    rw [mem_Icc] at h1; rw [mem_Ioc] at h2
    omega
  change ((Icc 1 n).filter (fun d => (betTwo n μ y).bet d = 1)).card = numBets n y
  rw [e, card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Ioc]
  omega

/-- **Lemma `lem:twoblocks`** (the bet 1).

Hypotheses: `y` is a strategy of the second player whose bets after a check are without
randomisation, `y.bet d ∈ {0, 1}` at every card `d`, so that the betting set `T` is the set of
cards `d ∈ {1, …, n}` with `y.bet d = 1`, with `τ = numBets n y` elements; `μ` is a whole number
with `τ - 1 ≤ 4μ ≤ τ + 2` (here `τ ≤ 4μ + 1` and `4μ ≤ τ + 2`; `μ ≥ 0` is forced by `τ - 1 ≤ 4μ`).
Let `betTwo n μ y` bet with the set `T'` of the `μ` lowest and the `τ - μ` highest cards
(`betTwo_bet`, `numBets_betTwo`).  Then at every card `c`, `max(W_K, W_F)(c)` against `T'` is at
most its value against `T`. -/
theorem lemma_twoblocks {n μ : ℕ} (y : Second ℚ) (hy : ∀ d ∈ Icc 1 n, y.bet d = 0 ∨ y.bet d = 1)
    (h1 : numBets n y ≤ 4 * μ + 1) (h2 : 4 * μ ≤ numBets n y + 2) :
    ∀ c ∈ Icc 1 n, max (WK n 1 (betTwo n μ y) c) (WF n 1 (betTwo n μ y) c) ≤
      max (WK n 1 y c) (WF n 1 y c) := by
  intro c hc
  have hc' := mem_Icc.1 hc
  set T := numBets n y with hTdef
  have hTn : T ≤ n := numBets_le n y
  have hTq : lo y.bet (n + 1) = T := by
    rw [lo_card _ hy le_rfl, Ico_eq_Icc]; rfl
  set ν := T - μ with hνdef
  have e1 := lo_card _ hy (show c ≤ n + 1 by omega)
  have e2 := hi_card _ hy c
  have e3 := lo_split y.bet hc
  have b1 := card_lo_le (fun d => y.bet d = 1) c
  have b2 := card_hi_le (fun d => y.bet d = 1) n c
  set a := ((Ico 1 c).filter (fun d => y.bet d = 1)).card
  set h := ((Ioc c n).filter (fun d => y.bet d = 1)).card
  have eK : WK n 1 (betTwo n μ y) c = ((2 * (c : ℤ) - n - 1 +
      (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) + ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) -
      (((min n μ - max c 0 : ℕ) : ℤ) + ((min n n - max c (n - ν) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WK, betTwo, ← hTdef, ← hνdef, lo_add, hi_add, lo_ind, hi_ind]; push_cast; ring
  have eF : WF n 1 (betTwo n μ y) c = ((2 * (c : ℤ) - n - 1 -
      2 * (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) +
        ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WF, betTwo, ← hTdef, ← hνdef, lo_add, lo_ind]; push_cast; ring
  have eK' : WK n 1 y c = ((2 * (c : ℤ) - n - 1 + a - h : ℤ) : ℚ) := by
    simp only [WK, e1, e2]; push_cast; ring
  have eF' : WF n 1 y c = ((2 * (c : ℤ) - n - 1 - 2 * a : ℤ) : ℚ) := by
    simp only [WF, e1]; push_cast; ring
  rw [eK, eF, eK', eF', ← Int.cast_max, ← Int.cast_max]
  rcases hy c hc with hc0 | hc1
  · rw [hc0, e1, e2, hTq] at e3
    have : a + h = T := by exact_mod_cast (show (a : ℚ) + h = T by linarith)
    exact_mod_cast (show _ ≤ _ by omega)
  · rw [hc1, e1, e2, hTq] at e3
    have : a + 1 + h = T := by exact_mod_cast (show (a : ℚ) + 1 + h = T by linarith)
    exact_mod_cast (show _ ≤ _ by omega)

/-! ## The two lemmas together -/

/-- Lemmas `lem:threshold` and `lem:twoblocks` together, as the paper uses them after
Lemma `lem:twoblocks`: for a strategy `y` without randomisation with `C` calls and `τ` bets and a
whole number `μ` with `τ - 1 ≤ 4μ ≤ τ + 2`, the reduced strategy `(C, μ, τ - μ)` (`yred`) gives the
first player at every card at most what `y` gives. -/
theorem reduction {n μ : ℕ} (y : Second ℚ) (hy : IsPure2 n y) (h1 : numBets n y ≤ 4 * μ + 1)
    (h2 : 4 * μ ≤ numBets n y + 2) :
    ∀ c ∈ Icc 1 n, Mx n 1 (yred n (numCalls n y) μ (numBets n y - μ)) c ≤ Mx n 1 y c := by
  intro c hc
  have hB := ((lemma_threshold (n := n) (β := 1) zero_le_one y fun d hd => (hy d hd).1).1 c hc).1
  have hKF := lemma_twoblocks y (fun d hd => (hy d hd).2) h1 h2 c hc
  exact max_le_max hB hKF

end KNGaps.KuhnBet2LemBlocks
