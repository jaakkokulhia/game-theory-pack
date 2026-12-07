import KuhnLean.KNGaps.KuhnAllA
import KuhnLean.KNGaps.KuhnAllB
import KuhnLean.KNGaps.KuhnAll1
import KuhnLean.KNGaps.KuhnWorthBets

/-!
# Kuhn poker: all optimal strategies, and what randomisation is worth

This file collects the results of the sections "All optimal strategies" and "What randomisation is
worth for other bets" of *Kuhn Poker with n Cards and Any Bet Size*. Part (b) of Theorem `thm:all`
and Corollary `cor:all1` are proved in their files from the statements of Lemma `lem:mixed` and of
Theorem `thm:all`(b), as hypotheses; here these hypotheses are removed.

| label in the paper   | declaration                                                              |
|----------------------|--------------------------------------------------------------------------|
| `thm:all`            | `KNGaps.KuhnAllMain.thm_all_a`, `KNGaps.KuhnAllMain.thm_all_b`           |
| `cor:all1`           | `KNGaps.KuhnAllMain.cor_all1`                                            |
| `lem:mixed`          | `KNGaps.KuhnAllMain.lem_mixed`                                           |
| `thm:worthbets`      | `KNGaps.KuhnWorthBets.thm_worthbets_a`, `KNGaps.KuhnWorthBets.thm_worthbets_b` |

`n1 β` is the bound `n_1(β)`, `dc1 n β` and `dc2 n β` are the cards `d_1` and `d_2`, `OptX n β x` and
`OptY n β y` say that the strategies are optimal, `Opt1 n β` and `Opt2 n β` are the sets of the optimal
strategies as vectors, and `CondA`, `CondB` are the conditions of the two parts of the theorem.
-/

namespace KNGaps.KuhnAllMain

open Kuhn KNGaps.KuhnAll KNGaps.KuhnAll1 KNGaps.KuhnLemHis Finset

variable {n : ℕ} {β : ℝ}

/-- **Lemma `lem:mixed`.** For `n ≥ n_1(β)`: `0 < r_L < r_H < 1` and `0 < r_M < 1`; `x°_n` is a
strategy; `x°_n` and `y_n` are best replies to each other; and the signs of `z` and of `w` against
`x°_n`. -/
theorem lem_mixed (hβ : 0 < β) (hn : n1 β ≤ n) :
    (0 < rL n β ∧ rL n β < rH n β ∧ rH n β < 1 ∧ 0 < rM n β ∧ rM n β < 1) ∧
    IsFirst n (xo n β) ∧
    (∀ x, IsFirst n x → payoff n β x (yn n β) ≤ payoff n β (xo n β) (yn n β)) ∧
    (∀ y, IsSecond n y → payoff n β (xo n β) (yn n β) ≤ payoff n β (xo n β) y) ∧
    (∀ d, 1 ≤ d → d ≤ dc1 n β → 0 < zz n β (xo n β) d) ∧
    (∀ d, dc1 n β < d → d ≤ dc2 n β → zz n β (xo n β) d = 0) ∧
    (∀ d, dc2 n β < d → d ≤ n → zz n β (xo n β) d < 0) ∧
    (∀ d, 1 ≤ d → d < dc1 n β → ww n β (xo n β) d < 0) ∧
    (∀ d, dc1 n β < d → d < dc2 n β → 0 < ww n β (xo n β) d) ∧
    (∀ d, dc2 n β < d → d ≤ n → ww n β (xo n β) d < 0) ∧
    ww n β (xo n β) (dc1 n β) = 0 ∧ ww n β (xo n β) (dc2 n β) = 0 :=
  lemma_mixed hβ hn

/-- **Theorem `thm:all`(a).** Let `β > 0` and `n ≥ n_1(β)`. A strategy of the second player is optimal
if and only if it satisfies the conditions `CondA`, and the optimal strategies form a polytope whose
dimension is `d_2 - d_1 - 1`. -/
theorem thm_all_a (hβ : 0 < β) (hn : n1 β ≤ n) :
    (∀ y, IsSecond n y → (OptY n β y ↔ CondA n β y)) ∧
    IsPolytope (Opt2 n β) ∧
    (Module.finrank ℝ (vectorSpan ℝ (Opt2 n β)) : ℤ) = (dc2 n β : ℤ) - dc1 n β - 1 :=
  ⟨(KuhnAll.thm_all_a hβ hn).1, opt2_isPolytope n β, (KuhnAll.thm_all_a hβ hn).2⟩

/-- **Theorem `thm:all`(b).** Let `β > 0` and `n ≥ n_1(β)`. A strategy of the first player is optimal if
and only if it satisfies the conditions `CondB`, and the optimal strategies form a polytope whose
dimension is `n - 2 + ε(φ) + ε(ψ)`, where `ε(0) = 1` and `ε(t) = -1` for `0 < t < 1`. -/
theorem thm_all_b (hβ : 0 < β) (hn : n1 β ≤ n) :
    (∀ x, IsFirst n x → (OptX n β x ↔ CondB n β x)) ∧
    IsPolytope (Opt1 n β) ∧
    (Module.finrank ℝ (vectorSpan ℝ (Opt1 n β)) : ℤ) =
      (n : ℤ) - 2 + eps (Int.fract (mu n β)) + eps (Int.fract (nu n β)) :=
  have h := KuhnAll.thm_all_b hβ hn (lemma_mixed hβ hn)
  ⟨h.1, opt1_isPolytope n β, h.2⟩

/-- Theorem `thm:all` with "optimal" in the sense of guarantees: for `n ≥ n_1(β)` there are optimal
strategies of both players. So a strategy of the first player is optimal if and only if it guarantees
whatever any strategy of the first player guarantees, and similarly for the second player. -/
theorem opt_nonempty (hβ : 0 < β) (hn : n1 β ≤ n) :
    OptX n β (xn n β) ∧ OptX n β (xo n β) ∧ OptY n β (yn n β) := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  refine ⟨xn_optX hβ hn0, ?_, yn_optY hβ hn0⟩
  refine ⟨(lemma_mixed hβ hn).2.1, fun y hy => ?_⟩
  have h := lemma_mixed hβ hn
  exact ((xn_optX hβ hn0).2 _ (yn_optY hβ hn0).1).trans
    ((h.2.2.1 _ (xn_optX hβ hn0).1).trans (h.2.2.2.1 y hy))

/-- A strategy of the first player is optimal in the sense of `OptX` if and only if it guarantees
whatever any strategy of the first player guarantees. -/
theorem optX_iff_guarantee (hβ : 0 < β) (hn : n0 β ≤ n) (x : First ℝ) : OptX n β x ↔
    IsFirst n x ∧ ∀ x', IsFirst n x' → ∀ v, (∀ y, IsSecond n y → v ≤ payoff n β x' y) →
      ∀ y, IsSecond n y → v ≤ payoff n β x y := by
  have h1 := xn_optX hβ hn
  have h2 := yn_optY hβ hn
  refine ⟨fun h => ⟨h.1, fun x' hx' v hv y hy => ?_⟩, fun h => ⟨h.1, fun y hy => ?_⟩⟩
  · exact ((hv _ h2.1).trans (h2.2 x' hx')).trans (h.2 y hy)
  · exact h.2 (xn n β) h1.1 _ h1.2 y hy

/-- A strategy of the second player is optimal in the sense of `OptY` if and only if it holds the
first player to whatever any strategy of the second player does. -/
theorem optY_iff_guarantee (hβ : 0 < β) (hn : n0 β ≤ n) (y : Second ℝ) : OptY n β y ↔
    IsSecond n y ∧ ∀ y', IsSecond n y' → ∀ v, (∀ x, IsFirst n x → payoff n β x y' ≤ v) →
      ∀ x, IsFirst n x → payoff n β x y ≤ v := by
  have h1 := xn_optX hβ hn
  have h2 := yn_optY hβ hn
  refine ⟨fun h => ⟨h.1, fun y' hy' v hv x hx => ?_⟩, fun h => ⟨h.1, fun x hx => ?_⟩⟩
  · exact (h.2 x hx).trans ((h1.2 y' hy').trans (hv _ h1.1))
  · exact h.2 (yn n β) h2.1 _ h2.2 x hx

/-- **Corollary `cor:all1`.** For the bet 1 and every `n ≥ 3`, every optimal strategy of the second
player bets after a check as `y_n` does, and the second player's optimal strategy is unique if and only
if `n = 3`. For `n ≥ 21`, the first player's optimal strategies form a polytope of dimension `n - 4` if
`n` is even, `n - 2` if `n ≡ 3` or `5` (mod 6), and `n` if `n ≡ 1` (mod 6). The first line says that the
game has the value `valueSum n 1 / (n (n - 1))` and that `y_n` is optimal. -/
theorem cor_all1 (hn : 3 ≤ n) :
    ((∃ x, OptX n (1 : ℝ) x) ∧ OptY n (1 : ℝ) (yn n 1)) ∧
    (∀ y, OptY n (1 : ℝ) y → ∀ d, 1 ≤ d → d ≤ n → y.bet d = (yn n 1).bet d) ∧
    ((∃! v, v ∈ Opt2 n 1) ↔ n = 3) ∧
    (21 ≤ n → IsPolytope (Opt1 n 1) ∧
      (n % 2 = 0 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n - 4) ∧
      (n % 6 = 3 ∨ n % 6 = 5 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n - 2) ∧
      (n % 6 = 1 → Module.finrank ℝ (vectorSpan ℝ (Opt1 n 1)) = n)) :=
  KuhnAll1.cor_all1 (fun _ _ hβ hn => KuhnAll.thm_all_b hβ hn (lemma_mixed hβ hn)) hn

end KNGaps.KuhnAllMain
