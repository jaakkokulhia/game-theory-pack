import KuhnLean.VNOpen.FiniteDeckC

/-!
# Finitely many hands with raises: decks dealt without replacement

The parts "without replacement" of the theorem on finitely many hands with raises (label
`oq:thm:finite`) of the paper, for cut points `A`, `Y`, `C`, `T` in the order `Order` and any number
`K ≥ 1` of bets with the stakes `1 = s_0 < s_1 < ⋯ < s_K`:

* `finite_deck`: on a deck of `n` cards dealt without replacement the strategies with these cut
  points form an equilibrium if and only if the conditions `Cond` hold and `A ≤ T_0 ≤ A + 1`;
* `finite_deck_total`: the first player's total over the `n (n - 1)` deals is then smaller by `A`
  than the total with replacement of the theorem;
* `finite_deck_example`: cut points that satisfy all the conditions.

The formulas for the differences of the totals of neighbouring plans with replacement
(`FiniteFormulas`) and the total with replacement (`TotalStatement`) are hypotheses here; they are
proved in other files.

On the deck, the total of a plan with the hand `k` is the total with replacement less the payment
`foldN` which the plan receives from the other player's plan for the same hand, if these two plans
end with a fold (`FiniteDeckC.lean`). The proof follows the paper.

* Necessity (`eqs_of_best`, `zeta_of_best`, `T0_of_best` of `FiniteDeckC.lean`): the hands
  `T_{ℓ-1} ≤ k < T_ℓ` of the player who faces the `ℓ`th bet give the equations, the hands `T_ℓ - 1`
  and `T_ℓ` of the other player give `|T_ℓ - ζ_ℓ| ≤ 1/2`, and the first player's hands `A - 1` and
  `A` give `A ≤ T_0 ≤ A + 1`.
* Sufficiency (`best_of_cond`): with replacement the plans of the theorem are best (`runner_best`,
  `caller_best` of `FiniteDeckB.lean`), except perhaps the first player's check with the hand `A`,
  and the fold payments can help only a plan that folds to a bet which the other player makes with
  the same hand. If that is a bet for value, calling gains enough more than folding (`call_gain`);
  if it is a bluff, the plan of the theorem calls the bet before, or checks, and gains enough more
  than betting and folding to the bluff (`bluff_gain`).
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace DeckAux

variable {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### Sufficiency -/

section sufficiency

variable {π : ℕ} {U X : ℕ → ℝ}

/-- With a hand of the level `ℓ`, the plan of the player with the parity of `ℓ` is a best plan on
the deck. -/
lemma runner_deck (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {ℓ k : ℕ}
    (hv : Vals K n s A Y C T (ℓ % 2) ((k : ℝ) + 1 / 2) U X) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (h3 : Lo A T ℓ ≤ k) (h4 : k < T ℓ) :
    Best K s (ℓ % 2) U X (ℓ - 1, true) (planN K A Y C T (ℓ % 2) k) := by
  have hK := hs.one_le
  have he := eqs_of_cond hc
  have hkT : (k : ℝ) + 1 ≤ T ℓ := by exact_mod_cast h4
  have hLoR : (Lo A T ℓ : ℝ) ≤ k := by exact_mod_cast h3
  -- the total of the plan of the theorem
  have hp : dv s U X (ℓ - 1, true) (planN K A Y C T (ℓ % 2) k) = U ℓ := by
    rcases (by omega : ℓ ≤ K ∨ ℓ = K + 1) with h | rfl
    · by_cases hY : k < Y (ℓ + 1)
      · rw [planN_runner_fold ho hK h1 h h3 hY]
        unfold dv
        simp only [Bool.false_eq_true, ite_false]
        rw [foldN_call_right (by omega), sub_zero]
      · by_cases hC : k < C ℓ
        · have hℓK : ℓ < K := by
            rcases h.lt_or_eq with h | rfl
            · exact h
            · exfalso; have := ho.Y_last; omega
          rw [planN_runner_bluff ho hK h1 hℓK (by omega) hC]
          unfold dv
          simp only [Bool.false_eq_true, ite_false]
          rw [foldN_call_right (by omega), sub_zero]
          exact U_const ho he hv rfl (by omega) h1 (by omega) (by omega) (by linarith)
        · have hTT := T_lt_T ho h1 h
          rw [planN_runner_call ho hK h1 h (by omega) (by omega)]
          unfold dv
          simp only [ite_true]
          rw [foldN_call_right (by omega), sub_zero, hv.call ℓ rfl h,
            callH_zero ho he h1 h (by linarith) (by linarith), add_zero]
    · rw [Lo_succ hK] at h3
      rw [planN_runner_last ho hK h3]
      unfold dv
      simp only [Bool.false_eq_true, ite_false]
      rw [foldN_call_right (by omega), sub_zero]
  intro i c hi hiK h0
  rw [hp]
  have hb := fun c => runner_best hs ho hc hv rfl h1 h2 h3 h4 hi (by omega) c
  unfold dv
  simp only
  rcases (by omega : i < ℓ - 1 ∨ ℓ - 1 < i) with hlt | hlt
  · cases c
    · -- a fold to a bet which the other player makes for value with the same hand
      rw [foldN_fold_left hlt]
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact absurd (h0 rfl) (by simp)
        · exact h
      have hTi : T i ≤ k := by
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        rw [Lo_succ (by omega)] at h3
        exact (T_mono ho hi1 (by omega) (by omega)).trans h3
      have hg := call_gain hs ho he hv hi hi1 (by omega) hTi
      have hb' := hb true
      simp only [ite_true] at hb'
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · rw [foldN_call_left hlt, sub_zero]; exact hb true
  · rw [foldN_call_right hlt, sub_zero]; exact hb c

/-- With a hand of the level `ℓ`, calling the `(ℓ - 1)`th bet (checking if `ℓ = 1`) is a best plan
on the deck of the player with the parity of `ℓ - 1`. -/
lemma caller_deck (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {ℓ k : ℕ}
    (hv : Vals K n s A Y C T ((ℓ - 1) % 2) ((k : ℝ) + 1 / 2) U X) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (h3 : Lo A T ℓ ≤ k) (h4 : k < T ℓ) (hT0 : ℓ = 1 → T0 n s Y ≤ (k : ℝ) + 1 / 2) :
    Best K s ((ℓ - 1) % 2) U X (planN K A Y C T (ℓ % 2) k) (ℓ - 1, true) := by
  have hK := hs.one_le
  have hge := le_planN ho hK h1 h2 h3
  have hb : ∀ i, i % 2 = (ℓ - 1) % 2 → i ≤ K + 1 → ∀ c : Bool,
      (if c then X i else U i) ≤ X (ℓ - 1) :=
    fun i hi hiK c => caller_best hs ho hc hv rfl h1 h2 h3 h4 hT0 hi hiK c
  -- the total of the plan of the theorem
  have hp : dv s U X (planN K A Y C T (ℓ % 2) k) (ℓ - 1, true) = X (ℓ - 1) := by
    unfold dv
    simp only [ite_true]
    rw [foldN_call_left (by omega), sub_zero]
  -- the plans that fold to a bet below the `ℓ`th, which the other player makes for value
  have hfold : ∀ i, i % 2 = (ℓ - 1) % 2 → 1 ≤ i → i ≤ ℓ - 1 → U i + s (i - 1) ≤ X (ℓ - 1) := by
    intro i hi hi1 hil
    have hTi : T i ≤ k := by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      rw [Lo_succ (by omega)] at h3
      exact (T_mono ho hi1 (by omega) (by omega)).trans h3
    have hg := call_gain hs ho (eqs_of_cond hc) hv hi hi1 (by omega) hTi
    have hb' := hb i hi (by omega) true
    simp only [ite_true] at hb'
    linarith
  -- the plans that make the `ℓ`th bet
  have hbet : ∀ i c, i % 2 = (ℓ - 1) % 2 → i < K + 2 → ℓ < i →
      dv s U X (planN K A Y C T (ℓ % 2) k) (i, c) ≤ X (ℓ - 1) := by
    intro i c hi hiK hil
    have hb' := hb i hi (by omega) c
    have hℓK : ℓ ≤ K := by omega
    unfold dv
    simp only
    by_cases hY : k < Y (ℓ + 1)
    · rw [planN_runner_fold ho hK h1 hℓK h3 hY, foldN_fold_right hil]
      have := hs.s_pos (ℓ := ℓ - 1) (by omega)
      linarith
    · by_cases hC : k < C ℓ
      · have hℓK' : ℓ < K := by
          rcases hℓK.lt_or_eq with h | rfl
          · exact h
          · exfalso; have := ho.Y_last; omega
        rw [planN_runner_bluff ho hK h1 hℓK' (by omega) hC]
        rcases (by omega : i = ℓ + 1 ∨ ℓ + 2 < i) with rfl | h
        · cases c
          · -- a fold to the bluff which the other player makes with the same hand
            rw [foldN_fold_left (by omega)]
            have hg := bluff_gain hs ho hc hv rfl h1 hℓK' (by omega) hC
            simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
            linarith
          · rw [foldN_call_left (by omega), sub_zero]; exact hb'
        · rw [foldN_fold_right h]
          have := hs.s_pos (ℓ := ℓ + 2 - 1) (by omega)
          linarith
      · have hTT := T_lt_T ho h1 hℓK
        rw [planN_runner_call ho hK h1 hℓK (by omega) (by omega), foldN_call_right hil, sub_zero]
        exact hb'
  intro i c hi hiK h0
  rw [hp]
  rcases (by omega : i ≤ ℓ - 1 ∨ ℓ < i) with hil | hil
  · unfold dv
    simp only
    cases c
    · have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact absurd (h0 rfl) (by simp)
        · exact h
      rw [foldN_fold_left (by omega)]
      have := hfold i hi hi1 hil
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · rw [foldN_call_left (by omega), sub_zero]; exact hb i hi (by omega) true
  · exact hbet i c hi hiK hil

/-- With a hand below `Y 2`, the first player's plans that bet win at most `U 0 - 1 = 2 T_0 - n - 1`
on the deck. -/
lemma bet_deck (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {k : ℕ}
    (hv : Vals K n s A Y C T 0 ((k : ℝ) + 1 / 2) U X) (hkY : k < Y 2) {i : ℕ} (c : Bool)
    (hi : i % 2 = 0) (hiK : i < K + 2) (hi2 : 2 ≤ i) : dv s U X (1, false) (i, c) ≤ U 0 - 1 := by
  have hK := hs.one_le
  have he := eqs_of_cond hc
  have hYC : Y 2 ≤ C 1 := Y_le_C ho le_rfl hK
  have hkR : (k : ℝ) + 1 ≤ C 1 := by exact_mod_cast (by omega : k + 1 ≤ C 1)
  have hT12 : (C 1 : ℝ) ≤ T 2 := by
    exact_mod_cast ((ho.C_lt 1 le_rfl hK).trans (T_lt_T ho le_rfl hK)).le
  have h1 := val_above hs ho he hv (ℓ := 2) rfl hi (by omega) hi2 (by omega) (by linarith) c
  have h2 := hv.bet 0 rfl (by omega)
  have hz : (k : ℝ) + 1 / 2 ≤ C (0 + 1) := by rw [zero_add]; linarith
  rw [betH_zero he (by omega) hz, zero_add] at h2
  unfold dv
  simp only
  rw [foldN_fold_right (by omega), Nat.sub_self, hs.zero]
  linarith

/-- With a hand with which the second player folds to a bet, the first player's bluff wins `1` less
than `U 0` on the deck. -/
lemma bluff_deck (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {k : ℕ}
    (hv : Vals K n s A Y C T 0 ((k : ℝ) + 1 / 2) U X) (hkY : k < Y 2) :
    dv s U X (1, false) (2, false) = U 0 - 1 := by
  have hK := hs.one_le
  have hYC : Y 2 ≤ C 1 := Y_le_C ho le_rfl hK
  have hkR : (k : ℝ) + 1 ≤ C 1 := by exact_mod_cast (by omega : k + 1 ≤ C 1)
  have h2 := hv.bet 0 rfl (by omega)
  have hz : (k : ℝ) + 1 / 2 ≤ C (0 + 1) := by rw [zero_add]; linarith
  rw [betH_zero (eqs_of_cond hc) (by omega) hz, zero_add] at h2
  unfold dv
  simp only [Bool.false_eq_true, ite_false]
  rw [foldN_fold_right (by omega), Nat.sub_self, hs.zero, h2, add_zero]

/-- The first player's check. -/
lemma check_deck {z : ℝ} (hv : Vals K n s A Y C T 0 z U X) :
    dv s U X (1, false) (0, true) = U 0 + 2 * (z - T0 n s Y) := by
  unfold dv
  simp only [ite_true]
  rw [foldN_call_left (by omega), hv.call 0 rfl (by omega), sub_zero]
  unfold callH
  rw [ite_eq_left rfl]

end sufficiency

/-- The conditions are sufficient: on the deck the plans of both players are best with every
hand. -/
lemma best_of_cond (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T)
    (hA1 : (A : ℝ) ≤ T0 n s Y) (hA2 : T0 n s Y ≤ A + 1) {U X : ℕ → ℕ → ℕ → ℝ}
    (hV : AllVals K n s A Y C T U X) : AllBest K n s A Y C T U X := by
  intro π hπ k hk
  have hK := hs.one_le
  have he := eqs_of_cond hc
  have hAY := ho.A_lt
  have v := hV π hπ k hk
  by_cases hkA : k < A
  · have hkA' : (k : ℝ) + 1 ≤ A := by exact_mod_cast hkA
    obtain rfl | rfl : π = 0 ∨ π = 1 := by omega
    · -- the first player bluffs
      rw [show 1 - 0 = 1 from rfl, planN_one_of_lt (by omega), planN_zero_of_lt hkA]
      intro i c hi hiK h0
      rw [bluff_deck hs ho hc v (by omega)]
      rcases (by omega : i = 0 ∨ 2 ≤ i) with rfl | hi2
      · rw [h0 rfl, check_deck v]
        linarith
      · exact bet_deck hs ho hc v (by omega) c hi hiK hi2
    · -- the second player folds to the bluff
      rw [Nat.sub_self, planN_one_of_lt (by omega), planN_zero_of_lt hkA]
      have hp : dv s (U 1 k) (X 1 k) (2, false) (1, false) = U 1 k 1 + 1 := by
        unfold dv
        simp only [Bool.false_eq_true, ite_false]
        rw [foldN_fold_left (by omega), Nat.sub_self, hs.zero]
        ring
      have hAT : (A : ℝ) ≤ T 1 := by exact_mod_cast (A_lt_T ho hK le_rfl (by omega)).le
      intro i c hi hiK h0
      rw [hp]
      have h1 := val_above hs ho he v (ℓ := 1) rfl hi le_rfl (by omega) (by omega) (by linarith) c
      rcases (by omega : i = 1 ∨ 2 < i) with rfl | hi2
      · cases c
        · rw [hp]
        · unfold dv
          simp only at h1 ⊢
          rw [foldN_call_left (by omega)]
          linarith
      · unfold dv
        simp only
        rw [foldN_fold_right hi2]
        have := hs.s_pos (ℓ := 2 - 1) (by omega)
        linarith
  · obtain ⟨ℓ, h1, h2, h3, h4⟩ := exists_level ho (by omega : A ≤ k) hk
    obtain rfl | hπ' : π = ℓ % 2 ∨ π = (ℓ - 1) % 2 := by omega
    · rw [show 1 - ℓ % 2 = (ℓ - 1) % 2 by omega, planN_caller ho hK h1 h2 h3 h4]
      exact runner_deck hs ho hc v h1 h2 h3 h4
    · subst hπ'
      by_cases hspec : ℓ = 1 ∧ k < Y 2
      · -- the first player checks with a hand with which the second folds to a bet
        obtain ⟨rfl, hkY⟩ := hspec
        simp only [Nat.sub_self, Nat.zero_mod, Nat.sub_zero] at v ⊢
        rw [planN_one_of_lt hkY, planN_zero_of_lt_T (by omega) h4]
        intro i c hi hiK h0
        rcases (by omega : i = 0 ∨ 2 ≤ i) with rfl | hi2
        · rw [h0 rfl]
        · have hAk : (A : ℝ) ≤ k := by exact_mod_cast (by omega : A ≤ k)
          refine (bet_deck hs ho hc v hkY c hi hiK hi2).trans ?_
          rw [check_deck v]
          linarith
      · rw [show 1 - (ℓ - 1) % 2 = ℓ % 2 by omega, planN_caller ho hK h1 h2 h3 h4]
        refine caller_deck hs ho hc v h1 h2 h3 h4 fun h => ?_
        have hY2k : A + 1 ≤ k := by
          by_contra h'
          exact hspec ⟨h, by omega⟩
        have : (A : ℝ) + 1 ≤ k := by exact_mod_cast hY2k
        linarith

/-! ### The total -/

/-- The payment without a showdown of the two plans with the same hand: the first player wins `1`
with a bluff, and with all other hands the play ends in a showdown. -/
lemma foldN_same (hs : Stakes K s) (ho : Order K n A Y C T) {k : ℕ} (hk : k < n) :
    foldN s (plan1N K A Y C T k).1 (plan1N K A Y C T k).2 (plan2N K Y C T k).1
      (plan2N K Y C T k).2 = if k < A then 1 else 0 := by
  have hK := hs.one_le
  have hAY := ho.A_lt
  have e0 : plan1N K A Y C T k = planN K A Y C T 0 k := by simp [planN]
  have e1 : plan2N K Y C T k = planN K A Y C T 1 k := by simp [planN]
  rw [e0, e1]
  split_ifs with hkA
  · rw [planN_zero_of_lt hkA, planN_one_of_lt (by omega)]
    simp only
    rw [foldN_fold_right (by omega), Nat.sub_self, hs.zero]
  · obtain ⟨ℓ, h1, h2, h3, h4⟩ := exists_level ho (by omega : A ≤ k) hk
    have hp := planN_caller ho hK h1 h2 h3 h4
    have hge := le_planN ho hK h1 h2 h3
    rcases Nat.mod_two_eq_zero_or_one ℓ with h | h
    · rw [show (ℓ - 1) % 2 = 1 by omega] at hp
      rw [h] at hge
      rw [hp]
      exact foldN_call_right (by omega) _
    · rw [show (ℓ - 1) % 2 = 0 by omega] at hp
      rw [h] at hge
      rw [hp]
      exact foldN_call_left (by omega) _

/-- The first player's total on the deck is smaller by `A` than the total with replacement. -/
lemma payW_deck (hs : Stakes K s) (ho : Order K n A Y C T) :
    (game K s).payW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
      (game K s).payW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) - A := by
  rw [HandGame.payW_pure1, HandGame.payW_pure1]
  have h1 : ∀ x ∈ range n,
      (game K s).tot1 wD n (pureS (strat2F K Y C T)) (strat1F K A Y C T x) x =
        (game K s).tot1 wR n (pureS (strat2F K Y C T)) (strat1F K A Y C T x) x -
          if x < A then 1 else 0 := by
    intro x hx
    have hx := mem_range.1 hx
    rw [HandGame.tot1_wD _ _ _ _ hx,
      sum_pureS (strat2F K Y C T) x fun q => (game K s).fold (strat1F K A Y C T x) q]
    have hf := foldN_same hs ho hx
    rw [← strat1_val hs.one_le A Y C T x, ← strat2_val K Y C T x] at hf
    rw [← hf]
    rfl
  rw [sum_congr rfl h1, sum_sub_distrib]
  congr 1
  have hAT := A_lt_T ho hs.one_le le_rfl (by omega)
  have hTn := T_le_n ho (ℓ := 1) le_rfl (by omega)
  rw [sum_boole]
  have : {x ∈ range n | x < A} = range A := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

end DeckAux

open DeckAux

/-! ### The theorem -/

/-- **Decks dealt without replacement.** For cut points in the order `Order`, the strategies with
these cut points form an equilibrium on the deck of `n` cards if and only if the conditions `Cond`
hold and `A ≤ T_0 ≤ A + 1`. -/
theorem finite_deck {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T) :
    (game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ (A : ℝ) ≤ T0 n s Y ∧ T0 n s Y ≤ A + 1 := by
  obtain ⟨U, X, hV, hE⟩ := exists_vals hs hF
  rw [hE]
  constructor
  · intro hB
    have he := eqs_of_best hs ho hV hB
    exact ⟨⟨he.eq1, he.eq2, fun ℓ h1 h2 => zeta_of_best hs ho he hV hB h1 h2⟩,
      T0_of_best hs ho he hV hB⟩
  · rintro ⟨hc, hA1, hA2⟩
    exact best_of_cond hs ho hc hA1 hA2 hV

/-- **The total on a deck.** If these strategies form an equilibrium on the deck, the first player's
total over the `n (n - 1)` deals is smaller by `A` than the total with replacement of the
theorem. -/
theorem finite_deck_total {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (hT : TotalStatement K n s A Y C T) :
    (game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T - A := by
  intro h
  rw [payW_deck hs ho, hT ((finite_deck hs ho hF).1 h).1]

/-! ### The conditions can be satisfied -/

namespace DeckAux

/-- The cut points `Y_2 = 17` and `Y_3 = C_2 = 28` of an example with two bets and `31` cards. -/
def exY (ℓ : ℕ) : ℕ := if ℓ = 2 then 17 else 28

/-- The cut points `C_1 = 18` and `C_2 = 28` of the example. -/
def exC (ℓ : ℕ) : ℕ := if ℓ = 1 then 18 else 28

/-- The cut points `T_1 = 25`, `T_2 = 29` and `T_3 = 31` of the example. -/
def exT (ℓ : ℕ) : ℕ := if ℓ = 1 then 25 else if ℓ = 2 then 29 else 31

end DeckAux

/-- The hypotheses and the conditions of `finite_deck` can be satisfied: with the stakes `1, 3, 9`
and `31` cards, the cut points `A = 3`, `Y_2 = 17`, `C_1 = 18`, `T_1 = 25`, `C_2 = 28` and
`T_2 = 29` satisfy them, with `T_0 = 3`. -/
theorem finite_deck_example : Stakes 2 (fun ℓ => (3 : ℝ) ^ ℓ) ∧ Order 2 31 3 exY exC exT ∧
    Cond 2 31 (fun ℓ => (3 : ℝ) ^ ℓ) 3 exY exC exT ∧
    ((3 : ℕ) : ℝ) ≤ T0 31 (fun ℓ => (3 : ℝ) ^ ℓ) exY ∧
    T0 31 (fun ℓ => (3 : ℝ) ^ ℓ) exY ≤ (3 : ℕ) + 1 := by
  refine ⟨⟨by norm_num, by norm_num, fun ℓ _ => ?_⟩, ⟨by decide, ?_, ?_, by decide, ?_, by decide,
    by decide⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pow_succ]
    have : (0 : ℝ) < 3 ^ ℓ := by positivity
    linarith
  · intro ℓ h1 h2; interval_cases ℓ; decide
  · intro ℓ h1 h2; interval_cases ℓ; decide
  · intro ℓ h1 h2; interval_cases ℓ <;> decide
  · intro ℓ h1 h2
    interval_cases ℓ <;> norm_num [sig, d, bF, vF, exY, exC, exT]
  · intro ℓ h1 h2
    interval_cases ℓ
    norm_num [sig, bF, vF, fF, exY, exC, exT]
  · intro ℓ h1 h2
    interval_cases ℓ <;> norm_num [zeta, TR, T0, sig, d, exY, exC, exT, abs_le]
  · norm_num [T0, sig, d, exY]
  · norm_num [T0, sig, d, exY]

end VNOpen.Raise
