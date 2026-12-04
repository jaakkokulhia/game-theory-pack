import KuhnLean.VNOpen.RaiseGain
import KuhnLean.VNOpen.RaiseThm
import KuhnLean.VNOpen.RaiseCorRate
import KuhnLean.VNOpen.AllOpt
import KuhnLean.VNOpen.FiniteGain
import KuhnLean.VNOpen.FiniteRepl
import KuhnLean.VNOpen.FiniteDeck
import KuhnLean.VNOpen.Residues
import KuhnLean.VNOpen.Transfer
import KuhnLean.VNOpen.Family
import KuhnLean.VNOpen.Bids
import KuhnLean.VNOpen.BC
import KuhnLean.VNOpen.BCB
import KuhnLean.VNOpen.BCC
import KuhnLean.VNOpen.Avg
import KuhnLean.VNOpen.SeeB
import KuhnLean.VNOpen.Scan
import KuhnLean.VNOpen.ScanB
import KuhnLean.VNOpen.Three
import KuhnLean.VNOpen.ThreeCor

/-!
# The questions of von Neumann and Morgenstern: the results without hypotheses

This file collects the results of the chapters on alternating bids with any number of raises and of
Part IV ("The questions of von Neumann and Morgenstern") of the paper *Solutions to twenty-eight
problems on von Neumann poker*. Some of them are proved in their files from the statement of another
result, as a hypothesis; here these hypotheses are removed. The other results are listed with the
name under which they are proved.

| label in the paper   | declaration                                                           |
|----------------------|-----------------------------------------------------------------------|
| `oq:prop:family`     | `VNOpen.Family.family`                                                |
| `oq:thm:raise`       | `VNOpen.Main.thm_raise`                                               |
| `oq:cor:limit`       | `VNOpen.Main.cor_limit`                                               |
| `oq:cor:pot`         | `VNOpen.Main.cor_pot`                                                 |
| `oq:thm:allopt`      | `VNOpen.Main.thm_allopt_first`, `VNOpen.Main.thm_allopt_second`       |
| `oq:thm:avg`         | `VNOpen.Sim.thm_avg`                                                  |
| `oq:cor:avg`         | `VNOpen.Sim.cor_avg_a`, `cor_avg_b`, `cor_avg_c`, `cor_avg_c_rat`, `cor_avg_c_irr` |
| `oq:thm:see`         | `VNOpen.Sim.thm_see`                                                  |
| `oq:cor:see`         | `VNOpen.Sim.cor_see`                                                  |
| `oq:prop:scan`       | `VNOpen.Sim.prop_scan`, `prop_scan_period`, `exists_good_see`         |
| `oq:thm:transfer`    | `VNOpen.HandGame.transfer`                                            |
| `oq:cor:discrete`    | (a) `VNOpen.Bids.cor_discrete_a`, (b) `VNOpen.Main.cor_discrete_b`    |
| `oq:prop:order`      | `VNOpen.Bids.prop_order`                                              |
| `oq:prop:bc`         | `VNOpen.BC.prop_bc`                                                   |
| `oq:cor:abc`         | `VNOpen.Main.cor_abc`                                                 |
| `oq:thm:without`     | `VNOpen.Main.thm_without`                                             |
| `oq:thm:finite`      | `VNOpen.Main.thm_finite`                                              |
| `oq:cor:residues`    | `VNOpen.Main.cor_residues`                                            |
| `oq:thm:three`       | `VNOpen.Three.thm_three`, `VNOpen.Three.thm_three_diff`               |
| `oq:cor:three`       | `VNOpen.Main.cor_three_a`, `VNOpen.Main.cor_three_b`                  |
-/

open MeasureTheory Finset Filter Topology

noncomputable section

namespace VNOpen.Main

/-! ## Alternating bids with any number of raises -/

section raise

open Raise

variable {K : ℕ} {s : ℕ → ℝ}

/-- **Theorem `oq:thm:raise`.** For the stakes `1 = s_0 < s_1 < ⋯ < s_K`, the cut points are in the
order of the theorem, its strategies form an equilibrium in pure strategies, and the value of the
game is `β_1 = d_1 / (σ_1² (1 + g_1) + d_1)`. The four lines are the order, the equilibrium, the
value and its closed form. -/
theorem thm_raise (hs : Stakes K s) :
    ((0 < β s K 1 ∧ β s K 1 < c s K 1 - β s K 2) ∧ (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → c s K ℓ < t s K ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ < K → t s K ℓ < c s K (ℓ + 1)) ∧ t s K K < 1) ∧
    (game K s).IsEqC (pureS (strat1C s K)) (pureS (strat2C s K)) ∧
    (game K s).payC (pureS (strat1C s K)) (pureS (strat2C s K)) = β s K 1 ∧
    β s K 1 = d s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    thm_raise_of hs (gain_formulas hs.one_le s) (weight_formulas hs)
  exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩

/-- The same in the form in which the other results use it. -/
theorem raise (K : ℕ) (s : ℕ → ℝ) (hs : Stakes K s) : RaiseStatement s K :=
  thm_raise_of hs (gain_formulas hs.one_le s) (weight_formulas hs)

/-- **Corollary `oq:cor:limit`** (limit betting with bets of size `B` and `k` raises). -/
theorem cor_limit {B : ℝ} (hB : 0 < B) :
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      a (RaiseCor.limitStakes B) ℓ = ((1 + ℓ * B) / (2 + (2 * ℓ + 1) * B)) ^ 2 ∧
        a (RaiseCor.limitStakes B) ℓ < 1 / 4) ∧
    (∀ k, Stakes (k + 1) (RaiseCor.limitStakes B) ∧
      (game (k + 1) (RaiseCor.limitStakes B)).IsEqC
        (pureS (strat1C (RaiseCor.limitStakes B) (k + 1)))
        (pureS (strat2C (RaiseCor.limitStakes B) (k + 1))) ∧
      (game (k + 1) (RaiseCor.limitStakes B)).payC
        (pureS (strat1C (RaiseCor.limitStakes B) (k + 1)))
        (pureS (strat2C (RaiseCor.limitStakes B) (k + 1))) = RaiseCor.limitV B k) ∧
    (∀ k, |RaiseCor.limitV B (k + 1) - RaiseCor.limitV B k| ≤ 1 / 4 ^ k) ∧
    ∃ Vinf, Tendsto (RaiseCor.limitV B) atTop (𝓝 Vinf) ∧
      (∀ k, RaiseCor.limitV B (2 * k + 1) < RaiseCor.limitV B (2 * k + 3)) ∧
      (∀ k, RaiseCor.limitV B (2 * k + 2) < RaiseCor.limitV B (2 * k)) ∧
      (∀ k, RaiseCor.limitV B (2 * k + 1) < Vinf) ∧ ∀ k, Vinf < RaiseCor.limitV B (2 * k) :=
  RaiseCor.cor_limit raise hB

/-- **Corollary `oq:cor:pot`** (pot-limit betting with `k` raises). -/
theorem cor_pot :
    (∀ ℓ, 1 ≤ ℓ → a RaiseCor.potStakes ℓ = 3 / 16) ∧
    (∀ k, Stakes (k + 1) RaiseCor.potStakes ∧
      (game (k + 1) RaiseCor.potStakes).IsEqC (pureS (strat1C RaiseCor.potStakes (k + 1)))
        (pureS (strat2C RaiseCor.potStakes (k + 1))) ∧
      (game (k + 1) RaiseCor.potStakes).payC (pureS (strat1C RaiseCor.potStakes (k + 1)))
        (pureS (strat2C RaiseCor.potStakes (k + 1))) = 1 / (9 + 8 * RaiseCor.potG k)) ∧
    (RaiseCor.potG 0 = 0 ∧ ∀ k, RaiseCor.potG (k + 1) = 3 / 16 / (1 + RaiseCor.potG k)) ∧
    Tendsto (fun k => 1 / (9 + 8 * RaiseCor.potG k)) atTop (𝓝 (1 / (5 + 2 * √7))) ∧
    1 / (5 + 2 * √7) = (2 * √7 - 5) / 3 ∧ |(2 * √7 - 5) / 3 - 0.09717| < 0.000005 :=
  RaiseCor.cor_pot raise

/-- **Theorem `oq:thm:allopt`, the first player.** A strategy of the first player is optimal if and
only if, almost everywhere, the first player bets with the hands below `β_1` and above `t_1` and
checks with those between, and the conditions (a), (b), (c) (`OptCond`) hold at every bet that the
first player faces. -/
theorem thm_allopt_first (hs : Stakes K s) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔
      (∀ᵐ x : ℝ, 0 < x → x < β s K 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, t s K 1 < x → x < 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, β s K 1 < x → x < t s K 1 → call1 ξ 0 x = 1) ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → OptCond s K (bet1 ξ) (call1 ξ) ℓ :=
  optimal1_iff hs (gain_formulas hs.one_le s) (weight_formulas hs) (raise K s hs) hξ

/-- **Theorem `oq:thm:allopt`, the second player.** A strategy of the second player is optimal if and
only if the conditions (a), (b), (c) (`OptCond`) hold at every bet that the second player faces. -/
theorem thm_allopt_second (hs : Stakes K s) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ → OptCond s K (bet2 η) (call2 η) ℓ :=
  optimal2_iff hs (gain_formulas hs.one_le s) (weight_formulas hs) (raise K s hs) hη

/-- Theorem `oq:thm:allopt` for the first player, with the probabilities of calling given that the
bet is reached (`OptCondGiven`). -/
theorem thm_allopt_first_given (hs : Stakes K s) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔
      (∀ᵐ x : ℝ, 0 < x → x < β s K 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, t s K 1 < x → x < 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, β s K 1 < x → x < t s K 1 → call1 ξ 0 x = 1) ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → OptCondGiven s K (bet1 ξ) (call1 ξ) ℓ :=
  optimal1_iff_given hs (gain_formulas hs.one_le s) (weight_formulas hs) (raise K s hs) hξ

/-- Theorem `oq:thm:allopt` for the second player, with the probabilities of calling given that the
bet is reached (`OptCondGiven`). -/
theorem thm_allopt_second_given (hs : Stakes K s) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ → OptCondGiven s K (bet2 η) (call2 η) ℓ :=
  optimal2_iff_given hs (gain_formulas hs.one_le s) (weight_formulas hs) (raise K s hs) hη

/-- Optimal strategies of the first player are those that belong to an equilibrium. -/
theorem optimal_first_iff (hs : Stakes K s) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔ ∃ η, (game K s).IsEqC ξ η :=
  guarantee1_iff_isEqC (raise K s hs) hξ

/-- Optimal strategies of the second player are those that belong to an equilibrium. -/
theorem optimal_second_iff (hs : Stakes K s) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔ ∃ ξ, (game K s).IsEqC ξ η :=
  guarantee2_iff_isEqC (raise K s hs) hη

/-! ## Finitely many hands with raises -/

/-- **Theorem `oq:thm:finite`.** For cut points in the order `Order`: the strategies form an
equilibrium with replacement if and only if the equations and inequalities `Cond` and
`|T_0 - A| ≤ 1/2` hold, and on a deck dealt without replacement if and only if `Cond` and
`A ≤ T_0 ≤ A + 1` hold; the first player's total is then `totalR` with replacement and `totalR - A`
without. -/
theorem thm_finite (hs : Stakes K s) {n A : ℕ} {Y C T : ℕ → ℕ} (ho : Order K n A Y C T) :
    ((game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ |T0 n s Y - A| ≤ 1 / 2) ∧
    ((game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ (A : ℝ) ≤ T0 n s Y ∧ T0 n s Y ≤ A + 1) ∧
    ((game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T) ∧
    ((game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T - A) := by
  have hF := finite_formulas hs ho
  exact ⟨finite_repl hs ho hF, finite_deck hs ho hF, finite_repl_total hs ho hF,
    finite_deck_total hs ho hF (finite_total hs ho hF)⟩

/-- The same in the form in which the other results use it. -/
theorem finite (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) (hs : Stakes K s)
    (ho : Order K n A Y C T) : FiniteStatement K n s A Y C T := thm_finite hs ho

/-- **Theorem `oq:thm:without`.** Let the cut points of the theorem on alternating bids be multiples
of `1/N`, and let `ν ≥ 1`. The strategies of that theorem are constant on the intervals
`[k/(νN), (k+1)/(νN))`; on the decks of `νN` and of `νN + 1` cards, dealt without replacement, the
strategies `deck1`, `deck2` and `deckSucc1`, `deckSucc2` derived from them form an equilibrium in pure
strategies, and the first player's total over the `n (n - 1)` deals is `n (n - 1) β_1`. -/
theorem thm_without (hs : Stakes K s) {N : ℕ} (hN : 0 < N) (hm : Multiples K s N) {ν : ℕ}
    (hν : 1 ≤ ν) :
    (∀ k : ℕ, ∀ x ∈ Set.Ico ((k : ℝ) / (ν * N : ℕ)) (((k : ℝ) + 1) / (ν * N : ℕ)),
      strat1C s K x = deck1 s K (ν * N) k ∧ strat2C s K x = deck2 s K (ν * N) k) ∧
    ((game K s).IsEqW wD (ν * N) (pureS (deck1 s K (ν * N))) (pureS (deck2 s K (ν * N))) ∧
      (game K s).payW wD (ν * N) (pureS (deck1 s K (ν * N))) (pureS (deck2 s K (ν * N))) =
        ((ν * N : ℕ) : ℝ) * (((ν * N : ℕ) : ℝ) - 1) * β s K 1) ∧
    ((game K s).IsEqW wD (ν * N + 1) (pureS (deckSucc1 s K (ν * N)))
        (pureS (deckSucc2 s K (ν * N))) ∧
      (game K s).payW wD (ν * N + 1) (pureS (deckSucc1 s K (ν * N)))
          (pureS (deckSucc2 s K (ν * N))) =
        ((ν * N + 1 : ℕ) : ℝ) * (((ν * N + 1 : ℕ) : ℝ) - 1) * β s K 1) :=
  Raise.thm_without finite hs hN hm hν

/-- **Corollary `oq:cor:discrete` (b).** Let the cut points of the theorem on alternating bids be
multiples of `1/N`. If `N` divides `S`, the strategies of the theorem applied to the hands
`(k + 1/2)/S`, `0 ≤ k < S`, form an equilibrium in pure strategies of the game with `S` hands dealt
with replacement, with value `β_1`: the first player's total over the `S²` deals is `S² β_1`. -/
theorem cor_discrete_b (hs : Stakes K s) {N : ℕ} (hm : Multiples K s N) {S : ℕ} (hS : 0 < S)
    (hNS : N ∣ S) :
    (game K s).IsEqW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) ∧
      (game K s).payW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) = (S : ℝ) ^ 2 * β s K 1 :=
  Raise.cor_discrete_b finite hs hm hS hNS

/-- **Corollary `oq:cor:residues`.** Let the stakes be rational. Then the cut points of the theorem
on alternating bids have a least common denominator; let `N` be any common denominator of them, in
particular the least. Cut points that satisfy the conditions of the theorem on finitely many hands
for `n` hands, increased by `N` times the cut points of the theorem on alternating bids, satisfy them
for `n + N` hands, with the same numbers `T_0 - A` and `T_ℓ - ζ_ℓ`; and from some `n₀` on the numbers
of hands with an equilibrium of this form are the members of a union of residue classes modulo `N`,
which contains the class of `0` and, on decks, that of `1`. -/
theorem cor_residues (hs : Stakes K s) (hq : ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, s ℓ = q) :
    (∃ N, IsLeast {M | 0 < M ∧ Multiples K s M} N) ∧
    ∀ N, 0 < N → Multiples K s N →
      (∃ A' Y' C' T', CutsTimes K s N A' Y' C' T') ∧
      (∀ A' Y' C' T', CutsTimes K s N A' Y' C' T' → ∀ (n A : ℕ) (Y C T : ℕ → ℕ),
        (CondR K n s A Y C T → CondR K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
        (CondD K n s A Y C T → CondD K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
        T0 (n + N) s (Y + Y') - (A + A' : ℕ) = T0 n s Y - A ∧
        ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ((T + T') ℓ : ℝ) - zeta (n + N) s (Y + Y') (C + C') (T + T') ℓ =
          T ℓ - zeta n s Y C T ℓ) ∧
      ∃ n₀ : ℕ, ∃ R ⊆ range N, ∃ D ⊆ range N, 0 ∈ R ∧ 0 ∈ D ∧ 1 ∈ D ∧
        (∀ n, n₀ ≤ n → (GoodR K s n ↔ n % N ∈ R)) ∧ (∀ n, n₀ ≤ n → (GoodD K s n ↔ n % N ∈ D)) :=
  Raise.cor_residues finite hs hq

end raise

/-! ## Discrete hands, several bets and raises -/

/-- **Corollary `oq:cor:abc`.** With `S` hands, independent and equally likely, equal hands paying
nothing, the strategies of Proposition `oq:prop:bc` applied to the hands `(k + 1/2) / S` form an
equilibrium in pure strategies with value `553/5494` whenever `S` is a multiple of `10988`. -/
theorem cor_abc {S : ℕ} (hS : 0 < S) (hN : 10988 ∣ S) :
    (BC.sizeGame 1 2).IsEqW wR S (pureS fun k : ℕ => BC.strat1 ((k + 1 / 2) / S))
      (pureS fun k : ℕ => BC.strat2 ((k + 1 / 2) / S)) ∧
    (BC.sizeGame 1 2).payW wR S (pureS fun k : ℕ => BC.strat1 ((k + 1 / 2) / S))
      (pureS fun k : ℕ => BC.strat2 ((k + 1 / 2) / S)) = (S : ℝ) ^ 2 * (553 / 5494) :=
  BC.cor_abc (HandGame.transfer _) hS hN

/-- The first player's total over the deals of `10988` hands. -/
theorem total_10988 :
    (BC.sizeGame 1 2).payW wR 10988 (pureS fun k : ℕ => BC.strat1 ((k + 1 / 2) / (10988 : ℕ)))
      (pureS fun k : ℕ => BC.strat2 ((k + 1 / 2) / (10988 : ℕ))) = 12152728 :=
  BC.total_10988 (HandGame.transfer _)

/-- The remark after Theorem `oq:thm:without`: the strategies of Proposition `oq:prop:bc`, transferred
as in that theorem, on the deck of `10988 ν` cards dealt without replacement. -/
theorem decks {ν : ℕ} (hν : 0 < ν) :
    (BC.sizeGame 1 2).IsEqW wD (10988 * ν) (pureS (BC.cards1 (10988 * ν)))
      (pureS (BC.cards2 (10988 * ν))) ∧
    (BC.sizeGame 1 2).payW wD (10988 * ν) (pureS (BC.cards1 (10988 * ν)))
      (pureS (BC.cards2 (10988 * ν))) = 10988 * ν * (10988 * ν - 1) * (553 / 5494) :=
  BC.decks (HandGame.transfer _) hν

/-- The same on the deck of `10988 ν + 1` cards. -/
theorem decks_succ {ν : ℕ} (hν : 0 < ν) :
    (BC.sizeGame 1 2).IsEqW wD (10988 * ν + 1)
      (pureS (BC.insertCard (1106 * ν) .check (BC.cards1 (10988 * ν))))
      (pureS (BC.insertCard (1106 * ν) (.fold, .fold) (BC.cards2 (10988 * ν)))) ∧
    (BC.sizeGame 1 2).payW wD (10988 * ν + 1)
      (pureS (BC.insertCard (1106 * ν) .check (BC.cards1 (10988 * ν))))
      (pureS (BC.insertCard (1106 * ν) (.fold, .fold) (BC.cards2 (10988 * ν)))) =
      (10988 * ν + 1) * (10988 * ν) * (553 / 5494) :=
  BC.decks_succ (HandGame.transfer _) hν

/-- The totals on the decks of `10988` and `10989` cards. -/
theorem decks_totals :
    (BC.sizeGame 1 2).payW wD 10988 (pureS (BC.cards1 10988)) (pureS (BC.cards2 10988)) = 12151622 ∧
    (BC.sizeGame 1 2).payW wD 10989 (pureS (BC.insertCard 1106 .check (BC.cards1 10988)))
      (pureS (BC.insertCard 1106 (.fold, .fold) (BC.cards2 10988))) = 12153834 :=
  BC.decks_totals (HandGame.transfer _)

/-! ## Three players -/

section three

open Three KNGaps.NewmanThree

/-- Theorem `oq:thm:three` in the form in which its corollary uses it. -/
theorem three (n : ℕ) (b : ℝ) (α γ β : ℕ) (hb : 0 < b) (h1 : 1 ≤ α) (h2 : α < γ) (h3 : γ < β)
    (h4 : β + 1 ≤ n) : ThreeStatement n b α γ β := thm_three hb h1 h2 h3 h4

/-- **Corollary `oq:cor:three` (a).** Let `b > 0` and let `C` be the root of the continuous model,
`A = Af b C`, `B = Bf C`. If `I` is an infinite set of deck sizes `n`, and for each `n ∈ I` the cut
points `1 ≤ α n < γ n < β n ≤ n - 1` form an equilibrium, then, as `n → ∞` in `I`, `α n / n → A`,
`β n / n → B`, `γ n / n → C`, and the first player's expected payoff tends to `V₃(b)`. -/
theorem cor_three_a {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C))
    {I : Set ℕ} (hI : I.Infinite) {α γ β : ℕ → ℕ}
    (hcut : ∀ n ∈ I, 1 ≤ α n ∧ α n < γ n ∧ γ n < β n ∧ β n + 1 ≤ n)
    (heq : ∀ n ∈ I, IsEq n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n))) :
    (atTop ⊓ 𝓟 I).NeBot ∧
    Tendsto (fun n : ℕ => (α n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Af b C)) ∧
    Tendsto (fun n : ℕ => (β n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Bf C)) ∧
    Tendsto (fun n : ℕ => (γ n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 C) ∧
    Tendsto (fun n : ℕ => tot1 n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n)) /
      ((n : ℝ) * (n - 1) * (n - 2))) (atTop ⊓ 𝓟 I) (𝓝 (V3 b (Af b C) (Bf C) C)) :=
  Three.cor_three_a three hb hC he hI hcut heq

/-- The same, uniformly over all equilibria by cut points. -/
theorem cor_three_a_unif {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n α γ β : ℕ, N ≤ n → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      IsEq n b (betS α β) (callS γ) (callS γ) →
      |(α : ℝ) / n - Af b C| < ε ∧ |(β : ℝ) / n - Bf C| < ε ∧ |(γ : ℝ) / n - C| < ε ∧
      |tot1 n b (betS α β) (callS γ) (callS γ) / ((n : ℝ) * (n - 1) * (n - 2)) -
        V3 b (Af b C) (Bf C) C| < ε :=
  Three.cor_three_a_unif three hb hC he hε

/-- **Corollary `oq:cor:three` (b).** For `b = 1, 2, 3, 4` there are infinitely many deck sizes `n`
with cut points `1 ≤ α < γ < β ≤ n - 1` that form an equilibrium. -/
theorem cor_three_b {b : ℝ} (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
    {n : ℕ | ∃ α γ β : ℕ, 1 ≤ α ∧ α < γ ∧ γ < β ∧ β + 1 ≤ n ∧
      IsEq n b (betS α β) (callS γ) (callS γ)}.Infinite :=
  Three.cor_three_b three hb

/-- The example after the corollary: the deck of 15,936,189 cards for `b = 2`. -/
theorem example_two :
    IsEq 15936189 2 (betS 2184185 13217830) (callS 10219944) (callS 10219944) ∧
    |tot1 15936189 2 (betS 2184185 13217830) (callS 10219944) (callS 10219944) /
      (15936189 * (15936189 - 1) * (15936189 - 2)) - 0.122557065| ≤ 5e-10 ∧
    ∀ C, C ∈ Set.Ioo (√((2 : ℝ) / (2 + 3))) 1 →
      Af 2 C * (2 * 2 * C + 3 * C - 2) = 2 * (1 - Bf C) →
      |V3 2 (Af 2 C) (Bf C) C - 0.122557075| ≤ 5e-10 :=
  Three.example_two three

end three

end VNOpen.Main
