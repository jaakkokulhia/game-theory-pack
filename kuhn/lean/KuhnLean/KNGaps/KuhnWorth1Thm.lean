import KuhnLean.KNGaps.KuhnWorth1Upper

/-!
# Kuhn poker with the bet 1: Theorem `thm:worth` and Corollary `cor:worth`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:results1`.

`V₁(n)` is the most the first player can guarantee with a strategy that never randomises. It is
stated as a certificate: `x¹_n` is pure and guarantees `⌊N(n)⌋ - δ(n)` over the `n(n-1)` deals
against every strategy of the second player, and against every pure strategy `x` of the first
player the second player has a (pure) strategy that holds the first player to at most `⌊N(n)⌋ - δ(n)`.
So `n(n-1)V₁(n) = ⌊N(n)⌋ - δ(n)`.

* `thm_worth` (Theorem `thm:worth`), for every `n ≥ 3`.
* `cor_worth` (Corollary `cor:worth`): `N(n) - (⌊N(n)⌋ - δ(n)) = c(n mod 18)` with the table
  `cTab`, whose largest value `3/2` is taken exactly for `n ≡ 16 (mod 18)`. With `theorem4`
  (`n(n-1)V(n) = N(n)`) this is `n(n-1)(V(n) - V₁(n)) = c(n mod 18)`.
-/

namespace KNGaps.KuhnWorth1Thm

open Kuhn Finset KNGaps.KuhnWorth1 KNGaps.KuhnWorth1Upper

/-- A strategy that guarantees `N(n)` is optimal. -/
lemma opt_of_guar {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (h : N1 n ≤ guar n x) :
    IsOpt1 n x :=
  ⟨hx, fun _ hy => h.trans (guar_le x hy)⟩

/-- No pure strategy of the first player guarantees more than `⌊N(n)⌋ - δ(n)`. -/
theorem guar_le_bound {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} (hx : IsFirst n x) (hp : IsPure1 n x) :
    guar n x ≤ ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) := by
  obtain ⟨G, hG⟩ := guar_int hp
  have hN : guar n x ≤ N1 n :=
    (guar_le x (yn_isSecond one_pos (by omega))).trans ((theorem4 (K := ℚ) hn).2.1 x hx)
  have hfl : G ≤ ⌊(N1 n : ℚ)⌋ := Int.le_floor.2 (by rw [hG]; exact hN)
  have hfs := floor_sub_delta hn
  rw [← hG]
  unfold delta at hfs ⊢
  split_ifs with hd
  · -- `δ(n) = 1`: show `G ≠ ⌊N(n)⌋`
    suffices G ≠ ⌊(N1 n : ℚ)⌋ by
      have : G ≤ ⌊(N1 n : ℚ)⌋ - 1 := by omega
      exact_mod_cast this
    intro hGe
    simp only [hd, ite_true] at hfs
    have hr : n % 18 = 6 ∨ n % 18 = 7 ∨ n % 18 = 15 ∨ n % 18 = 16 := by omega
    have e : (G : ℚ) = N1 n - cTab (n % 18) + 1 := by rw [hGe]; push_cast at hfs ⊢; linarith
    rcases hr with h | h | h | h <;> rw [h] at e <;> norm_num [cTab] at e
    · exact no_floor6 h hx hp (by rw [← hG, e]; linarith)
    · exact no_pure7 h hp (opt_of_guar hx (by rw [← hG, e]))
    · exact no_pure15 h hp (opt_of_guar hx (by rw [← hG, e]))
    · exact no_floor16 h hx hp (by rw [← hG, e]; linarith)
  · exact_mod_cast (show G ≤ ⌊(N1 n : ℚ)⌋ - 0 by omega)

/-- Theorem `thm:worth`: for every `n ≥ 3`, `n(n-1)V₁(n) = ⌊N(n)⌋ - δ(n)`, attained by `x¹_n`.
The pure strategy `x¹_n` guarantees `⌊N(n)⌋ - δ(n)` over the deals against every strategy of the
second player, and against every pure strategy of the first player the second player has a pure strategy that
holds the first player to at most `⌊N(n)⌋ - δ(n)`. -/
theorem thm_worth {n : ℕ} (hn : 3 ≤ n) :
    (IsFirst n (x1 n) ∧ IsPure1 n (x1 n) ∧
      ∀ y, IsSecond n y → ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) ≤ payoff n 1 (x1 n) y) ∧
    ∀ x, IsFirst n x → IsPure1 n x →
      ∃ y, IsSecond n y ∧ IsPure2 n y ∧
        payoff n 1 x y ≤ ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) := by
  obtain ⟨h1, h2, h3, -⟩ := worth_lower hn
  refine ⟨⟨h1, h2, h3⟩, fun x hx hp => ⟨bestY n 1 x, bestY_isSecond x, bestY_pure x, ?_⟩⟩
  rw [guar_attained]
  exact guar_le_bound hn hx hp

/-- Corollary `cor:worth`: `N(n) - (⌊N(n)⌋ - δ(n)) = c(n mod 18)`, so that, with
`n(n-1)V(n) = N(n)` (`theorem4`) and `n(n-1)V₁(n) = ⌊N(n)⌋ - δ(n)` (`thm_worth`),
`n(n-1)(V(n) - V₁(n)) = c(n mod 18)`; `c(r) ≤ 3/2`, with equality exactly for `r = 16`. -/
theorem cor_worth {n : ℕ} (hn : 3 ≤ n) :
    N1 n - ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) = cTab (n % 18) ∧
      (∀ r, r < 18 → 0 ≤ cTab r ∧ cTab r ≤ 3 / 2) ∧ (∀ r, r < 18 → (cTab r = 3 / 2 ↔ r = 16)) := by
  refine ⟨by rw [floor_sub_delta hn]; ring, fun r hr => ?_, fun r hr => ?_⟩ <;>
    interval_cases r <;> norm_num [cTab]

end KNGaps.KuhnWorth1Thm
