import KuhnLean.Kuhn.Pure

/-!
# Kuhn poker with the bet 1: Lemma `lem:integer`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Lemma `lem:integer` (Lemma 18 of the amsart
version), for the bet `β = 1`: if a strategy of either player is pure, then `n(n-1)` times its
guarantee is a whole number.  Hence a player has an optimal strategy without randomisation only if
`N(n)` is a whole number, which happens if and only if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`.

The payoff `Kuhn.payoff n 1 x y` is the first player's winnings summed over the `n(n-1)` deals,
so `n(n-1)` times the guarantee of `x` is the least value of `payoff n 1 x y` over the strategies
`y` of the second player, and `n(n-1)` times the guarantee of `y` is the greatest value of
`payoff n 1 x y` over the strategies `x` of the first player; both are attained by the pure best
replies `Kuhn.bestY`, `Kuhn.bestX`.  Optimal strategies are `Kuhn.IsOpt1`, `Kuhn.IsOpt2`: they
guarantee `N(n)`, which is `n(n-1)` times the value by Theorem `thm:value1` (`Kuhn.theorem4`).

Reused: `Kuhn.pure_int` (two pure strategies give a whole number of chips), `Kuhn.bestX`,
`Kuhn.bestY` and their properties, `Kuhn.N1_int_of_pure1`, `Kuhn.N1_int_of_pure2` and
`Kuhn.mod18_of_N1` (the "only if" of the last statement).  New here: the guarantee of a pure
strategy of the second player, and the "if" of the last statement.
-/

namespace KNGaps.KuhnLemInteger

open Kuhn Finset

/-- `n(n-1)` times the guarantee of a pure strategy `x` of the first player, the least that it
wins against any strategy of the second player, is a whole number. -/
lemma guar1_int {n : ℕ} {x : First ℚ} (hx : IsPure1 n x) :
    ∃ G : ℤ, IsLeast {v : ℚ | ∃ y, IsSecond n y ∧ payoff n 1 x y = v} (G : ℚ) := by
  obtain ⟨G, hG⟩ := mem_ZR.1 (pure_int hx (bestY_pure (n := n) (β := (1 : ℚ)) x))
  refine ⟨G, ⟨⟨bestY n 1 x, bestY_isSecond x, hG.symm⟩, ?_⟩⟩
  rintro v ⟨y, hy, rfl⟩
  rw [hG, payoff_bestY]
  exact Mn_le_payoff x hy

/-- `n(n-1)` times the guarantee of a pure strategy `y` of the second player, the most that the
first player can win against it, is a whole number. -/
lemma guar2_int {n : ℕ} {y : Second ℚ} (hy : IsPure2 n y) :
    ∃ G : ℤ, IsGreatest {v : ℚ | ∃ x, IsFirst n x ∧ payoff n 1 x y = v} (G : ℚ) := by
  obtain ⟨G, hG⟩ := mem_ZR.1 (pure_int (bestX_pure (n := n) (β := (1 : ℚ)) y) hy)
  refine ⟨G, ⟨⟨bestX n 1 y, bestX_isFirst y, hG.symm⟩, ?_⟩⟩
  rintro v ⟨x, hx, rfl⟩
  rw [hG, payoff_bestX]
  exact payoff_le_Mx y hx

/-- `N(n)` is a whole number if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`. -/
lemma N1_int_of_mod {n : ℕ}
    (h : n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15) :
    ∃ z : ℤ, (z : ℚ) = N1 n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 18 ∧ n = 18 * q + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  have hmod : (18 * q + r) % 18 = r := by omega
  rw [hmod] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨-18 * (q : ℤ) ^ 2 - 3 * q, ?_⟩
    rw [N1, show (18 * q + 1) % 6 = 1 by omega]
    simp only [kappa1]; push_cast; ring
  · refine ⟨-3 - 18 * (q : ℤ) ^ 2 - 15 * q, ?_⟩
    rw [N1, show (18 * q + 7) % 6 = 1 by omega]
    simp only [kappa1]; push_cast; ring
  · refine ⟨-7 - 18 * (q : ℤ) ^ 2 - 23 * q, ?_⟩
    rw [N1, show (18 * q + 11) % 6 = 5 by omega]
    simp only [kappa1]; push_cast; ring
  · refine ⟨-10 - 18 * (q : ℤ) ^ 2 - 27 * q, ?_⟩
    rw [N1, show (18 * q + 13) % 6 = 1 by omega]
    simp only [kappa1]; push_cast; ring
  · refine ⟨-13 - 18 * (q : ℤ) ^ 2 - 31 * q, ?_⟩
    rw [N1, show (18 * q + 15) % 6 = 3 by omega]
    simp only [kappa1]; push_cast; ring

/-- **Lemma `lem:integer`** (Lemma 18), for the bet 1.

(i) If `x` is a pure strategy of the first player, `n(n-1)` times its guarantee, the least value of
    `payoff n 1 x y` over the strategies `y` of the second player, is a whole number `G`.
(ii) If `y` is a pure strategy of the second player, `n(n-1)` times its guarantee, the greatest
    value of `payoff n 1 x y` over the strategies `x` of the first player, is a whole number `G`.
(iii) Hence, for `n ≥ 3`, a player has an optimal strategy without randomisation only if `N(n)` is
    a whole number;
(iv) and `N(n)` is a whole number if and only if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`.

Hypotheses: `n ≥ 3` (the paper's standing assumption) in (iii) only, where Theorem `thm:value1`
(`Kuhn.theorem4`) is used; (i), (ii) and (iv) hold for every `n`, and (i), (ii) do not need the
pure strategy to be a strategy (probabilities summing to one). -/
theorem lemma_integer :
    (∀ (n : ℕ) (x : First ℚ), IsPure1 n x →
      ∃ G : ℤ, IsLeast {v : ℚ | ∃ y, IsSecond n y ∧ payoff n 1 x y = v} (G : ℚ)) ∧
    (∀ (n : ℕ) (y : Second ℚ), IsPure2 n y →
      ∃ G : ℤ, IsGreatest {v : ℚ | ∃ x, IsFirst n x ∧ payoff n 1 x y = v} (G : ℚ)) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((∃ x : First ℚ, IsPure1 n x ∧ IsOpt1 n x) ∨ (∃ y : Second ℚ, IsPure2 n y ∧ IsOpt2 n y)) →
      ∃ z : ℤ, (z : ℚ) = N1 n) ∧
    (∀ n : ℕ, (∃ z : ℤ, (z : ℚ) = N1 n) ↔
      n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15) := by
  refine ⟨fun n x hx => guar1_int hx, fun n y hy => guar2_int hy, ?_, ?_⟩
  · rintro n hn (⟨x, hp, hx⟩ | ⟨y, hp, hy⟩)
    · exact mem_ZR.1 (N1_int_of_pure1 hn hp hx)
    · exact mem_ZR.1 (N1_int_of_pure2 hn hp hy)
  · intro n
    refine ⟨fun h => mod18_of_N1 (mem_ZR.2 h), N1_int_of_mod⟩

end KNGaps.KuhnLemInteger
