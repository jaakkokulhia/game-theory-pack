import KuhnLean.LimRand.Second
import KuhnLean.LimRand.First
import KuhnLean.LimRand.Immune
import KuhnLean.LimRand.Worth
import KuhnLean.LimRand.Ganzfried
import KuhnLean.LimRand.Known
import KuhnLean.LimRand.ExactA
import KuhnLean.LimRand.ExactC

/-!
# The results of the paper in one place

The results of *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect Randomisation*
that are proved here, one declaration for each, named after its label in the paper. The
statements are the propositions of `Statements.lean` and `GanzfriedDefs.lean`; the proofs are in
the other files of this folder. No result takes a hypothesis.
-/

namespace LimRand.Main

open LimRand KNGaps.KuhnWorthBets

/-- **Lemma 1 (`lem:optimal`).** On the decks of `Deck0`, a strategy of the first player is
optimal if and only if it satisfies the conditions `CondB`. -/
theorem lem_optimal : LemOptimal := Optimal.lem_optimal

/-- **Proposition 2 (`prop:ganzfried`).** Ganzfried's strategies for the bet 1. -/
theorem prop_ganzfried : PropGanzfried := Ganzfried.prop_ganzfried

/-- **Theorem 3(a) (`thm:second`).** The probabilities `φ` and `ψ` of every optimal strategy of
the second player. -/
theorem thm_second_a : ThmSecondA := Second.thm_second_a

/-- **Theorem 3(b) (`thm:second`).** The second player has an optimal strategy with `k` outcomes
if and only if `kμ` and `kν` are whole numbers. -/
theorem thm_second_b : ThmSecondB := Second.thm_second_b

/-- **Theorem 4(a) (`thm:first`).** The totals of every optimal strategy of the first player. -/
theorem thm_first_a : ThmFirstA := First.thm_first_a

/-- **Theorem 4(b) (`thm:first`).** Optimal strategies with probabilities in a set `S`. -/
theorem thm_first_b : ThmFirstB := First.thm_first_b

/-- **Theorem 4(c) (`thm:first`).** The first player has an optimal strategy with `k` outcomes if
and only if `kπ` and `kσ` are whole numbers. -/
theorem thm_first_c : ThmFirstC := First.thm_first_c

/-- **Lemma 5 (`lem:integrality`).** Guarantees with `k` outcomes are multiples of
`1/(β₂k²n(n-1))` and `1/(β₂kn(n-1))`. -/
theorem lem_integrality : LemIntegrality := Integrality.lem_integrality

/-- **The values of `n₃(β)`** stated before Theorem 6: 93, 49, 37, 51 and 48 for the bets `1/2`,
1, 2, 3 and 4. -/
theorem n3_values : N3Values := Worth.n3_values

/-- **Theorem 6(a) (`thm:worth`).** With `k` outcomes the first player loses at most
`C₁(β, k)/(n(n-1))` per deal, from `n₃(β)` on. -/
theorem thm_worth_a : ThmWorthA := Worth.thm_worth_a

/-- **Theorem 6(b) (`thm:worth`).** With `k` outcomes the second player loses at most
`max(2, β)n/k` over all the deals. -/
theorem thm_worth_b : ThmWorthB := Worth.thm_worth_b

/-- **Theorem 7 (`thm:p1`).** For the bet 1, the numbers of outcomes with which the first player
can play optimally, by `n mod 18`. -/
theorem thm_p1 : ThmP1 := Bet1.thm_p1

/-- **Corollary 8 (`cor:p1`).** For the bet 1: a fair coin, a die, two fair coins and twelve
outcomes. -/
theorem cor_p1 : CorP1 := Bet1.cor_p1

/-- **Theorem 9 (`thm:p2`).** For the bet 1, the numbers of outcomes with which the second player
can play optimally. -/
theorem thm_p2 : ThmP2 := Second.thm_p2

/-- **Lemma 10 (`lem:families`).** The family `x(u)` and the biases for which it is optimal. -/
theorem lem_families : LemFamilies := Families.lem_families

/-- **Proposition 11(a) (`prop:exact`).** For the bet 1 and three cards, with `k` outcomes, `k` not
divisible by 3, the first player loses exactly `(3⌈k/3⌉ - 1)/(3k²)` against the value, summed over
the deals. -/
theorem prop_exact_a : PropExactA := ExactA.prop_exact_a

/-- **Proposition 11(b) (`prop:exact`).** For the bet 1 and four or eight cards, the first player's
loss with `k` outcomes, summed over the deals, is `0` if `4 ∣ k`, and otherwise at least `1/(2k)`
for odd `k` and at least `1/k` for `k ≡ 2 (mod 4)`, with equality for `k ≤ 24` (four cards) and
`k ≤ 16` (eight cards). -/
theorem prop_exact_b : PropExactB := ExactB.prop_exact_b

/-- **Proposition 11(c) (`prop:exact`).** For the bet 1 and `n ∈ {4, 10, 16, 22}`, the second
player's loss with `k` outcomes, summed over the deals, is at least `(2n-5)/(6k)` for odd `k`, with
equality for `3 ≤ k ≤ 25`; it is `0` for even `k`, and `(2n+1)/6` for `k = 1`. -/
theorem prop_exact_c : PropExactC := ExactC.prop_exact_c

/-- **Theorem 12(a) (`thm:known`).** For the bet 1 and even `n`, the biases of a coin with which
the first player can play optimally. -/
theorem thm_known_a : ThmKnownA := Known.thm_known_a

/-- **Theorem 12(b) (`thm:known`).** For the bet 1 and odd `n`, biases of a coin with which the
first player can play optimally. -/
theorem thm_known_b : ThmKnownB := Known.thm_known_b

/-- **Theorem 12(c) (`thm:known`).** The biases with which the second player can play optimally. -/
theorem thm_known_c : ThmKnownC := Second.thm_known_c

/-- **Theorem 13(a) (`thm:immune`).** Coin strategies of the first player that are optimal for a
whole interval of biases; `R(n;1/4) = V(n)` for `n ≡ 15`, and for `n ≡ 7` with `n ≥ 25`, and
`R(7;1/6) = V(7)`. -/
theorem thm_immune_a : ThmImmuneA := Immune.thm_immune_a

/-- **Theorem 13(b) (`thm:immune`).** Coin strategies of the second player that are optimal for a
whole interval of biases. -/
theorem thm_immune_b : ThmImmuneB := Second.thm_immune_b

/-- **Theorem 13(c) (`thm:immune`).** For even `n` a coin strategy of the first player is optimal
for at most one bias, and for `n ≡ 3, 5, 9, 17 (mod 18)` for finitely many. -/
theorem thm_immune_c : ThmImmuneC := Immune.thm_immune_c First.thm_first_a

end LimRand.Main
