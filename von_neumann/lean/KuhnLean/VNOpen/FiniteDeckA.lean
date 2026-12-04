import KuhnLean.VNOpen.RaiseGainDefs

/-!
# Finitely many hands with raises: the plans hand by hand

First part of the proof of the theorem on finitely many hands with raises, without replacement
(`FiniteDeck.lean`): which plans the strategies with the cut points `A`, `Y`, `C`, `T` use.

A hand `k ≥ A` has the level `ℓ`, `1 ≤ ℓ ≤ K + 1`, if it lies in `[T (ℓ - 1), T ℓ)`, where `A`
stands for `T 0`. With such a hand, the player who faces the bets with the parity of `ℓ - 1` calls
the `(ℓ - 1)`th bet (checks if `ℓ = 1`), and the other player makes all the bets below the `ℓ`th
that are theirs and then, facing the `ℓ`th bet, folds, bluffs or calls.

* `Lo`: the lowest hand of a level; `exists_level`: every hand `k ≥ A` has a level.
* `planN π`: the plan of the first player (`π = 0`) or of the second (`π = 1`).
* `planN_caller`, `planN_runner_fold`, `planN_runner_bluff`, `planN_runner_call`,
  `planN_runner_last`: the plans with a hand of a given level.
* `planN_zero_of_lt`, `planN_one_of_lt`: the plans with the hands below `A`.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace DeckAux

variable {K n : ℕ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### The order of the cut points -/

/-- The lowest hand of the level `ℓ`. -/
def Lo (A : ℕ) (T : ℕ → ℕ) (ℓ : ℕ) : ℕ := if ℓ = 1 then A else T (ℓ - 1)

lemma Lo_one : Lo A T 1 = A := by simp [Lo]

lemma Lo_succ {ℓ : ℕ} (h : 1 ≤ ℓ) : Lo A T (ℓ + 1) = T ℓ := by
  unfold Lo
  rw [ite_eq_right (by omega)]
  simp

lemma Y_le_C (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : Y (ℓ + 1) ≤ C ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · exact (ho.Y_lt ℓ h1 h).le
  · exact ho.Y_last.le

lemma Lo_lt_Y (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    Lo A T ℓ < Y (ℓ + 1) := by
  rcases h1.lt_or_eq with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Lo_succ (by omega)]
    exact ho.T_lt m (by omega) (by omega)
  · rw [Lo_one]; exact ho.A_lt

lemma Lo_lt_T (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : Lo A T ℓ < T ℓ :=
  ((Lo_lt_Y ho h1 h2).trans_le (Y_le_C ho h1 h2)).trans (ho.C_lt ℓ h1 h2)

lemma T_lt_T (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : T ℓ < T (ℓ + 1) := by
  rcases h2.lt_or_eq with h | rfl
  · have := Lo_lt_T ho (ℓ := ℓ + 1) (by omega) h
    rwa [Lo_succ h1] at this
  · rw [ho.T_last]; exact ho.T_lt_n

lemma T_mono (ho : Order K n A Y C T) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ K + 1) :
    T i ≤ T j := by
  induction j, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (T_lt_T ho (by omega) (by omega)).le

lemma T_lt_C (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : T ℓ < C (ℓ + 1) := by
  have := Lo_lt_Y ho (ℓ := ℓ + 1) (by omega) h2
  rw [Lo_succ h1] at this
  exact this.trans_le (Y_le_C ho (by omega) h2)

lemma A_lt_T (ho : Order K n A Y C T) {ℓ : ℕ} (hK : 1 ≤ K) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) :
    A < T ℓ := by
  have h := Lo_lt_T ho le_rfl hK
  rw [Lo_one] at h
  exact h.trans_le (T_mono ho le_rfl h1 h2)

lemma Y2_lt_T (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) :
    Y 2 < T ℓ :=
  ((Y_le_C ho le_rfl hK).trans_lt (ho.C_lt 1 le_rfl hK)).trans_le (T_mono ho le_rfl h1 h2)

lemma T_le_n (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : T ℓ ≤ n := by
  rw [← ho.T_last]; exact T_mono ho h1 h2 le_rfl

/-- Every hand `k ≥ A` has a level. -/
lemma exists_level (ho : Order K n A Y C T) {k : ℕ} (hA : A ≤ k) (hk : k < n) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ K + 1 ∧ Lo A T ℓ ≤ k ∧ k < T ℓ := by
  have key : ∀ m, m ≤ K → k < T (m + 1) →
      ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ m + 1 ∧ Lo A T ℓ ≤ k ∧ k < T ℓ := by
    intro m
    induction m with
    | zero => intro _ h; exact ⟨1, le_rfl, le_rfl, by rw [Lo_one]; exact hA, h⟩
    | succ m ih =>
      intro hm h
      by_cases h' : k < T (m + 1)
      · obtain ⟨ℓ, h1, h2, h3, h4⟩ := ih (by omega) h'
        exact ⟨ℓ, h1, by omega, h3, h4⟩
      · exact ⟨m + 1 + 1, by omega, le_rfl, by rw [Lo_succ (by omega)]; omega, h⟩
  exact key K le_rfl (by rw [ho.T_last]; exact hk)

/-! ### The plans -/

lemma resp_fold {f ℓ k : ℕ} (h : k < Y (ℓ + 1)) : resp K Y C T (f + 1) ℓ k = (ℓ, false) := by
  unfold resp
  split_ifs <;> rfl

lemma resp_bluff {f ℓ k : ℕ} (h1 : ℓ < K) (h2 : Y (ℓ + 1) ≤ k) (h3 : k < C ℓ) :
    resp K Y C T (f + 1) ℓ k = (ℓ + 2, false) := by
  unfold resp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h3⟩]

lemma resp_call {f ℓ k : ℕ} (h1 : ℓ ≤ K) (h2 : Y (ℓ + 1) ≤ k) (h3 : C ℓ ≤ k)
    (h4 : ℓ = K ∨ k < T (ℓ + 1)) : resp K Y C T (f + 1) ℓ k = (ℓ, true) := by
  unfold resp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4]

lemma resp_bet {f ℓ k : ℕ} (h1 : ℓ < K) (h2 : Y (ℓ + 1) ≤ k) (h3 : C ℓ ≤ k)
    (h4 : T (ℓ + 1) ≤ k) : resp K Y C T (f + 1) ℓ k = resp K Y C T f (ℓ + 2) k := by
  rw [resp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

lemma resp_last {f k : ℕ} : resp K Y C T f (K + 1) k = (K + 1, false) := by
  cases f with
  | zero => rfl
  | succ f => unfold resp; rw [ite_eq_left (by omega)]

/-- Below the level of the hand, a player facing a bet makes the next one. -/
lemma resp_run (ho : Order K n A Y C T) {k : ℕ} (r : ℕ) : ∀ f ℓ, 1 ≤ ℓ → ℓ + 2 * r ≤ K + 1 →
    (r ≠ 0 → T (ℓ + 2 * r - 1) ≤ k) →
      resp K Y C T (f + r) ℓ k = resp K Y C T f (ℓ + 2 * r) k := by
  induction r with
  | zero => intro f ℓ _ _ _; rfl
  | succ r ih =>
    intro f ℓ h1 h2 h3
    have h3 := h3 (by omega)
    have hT : T (ℓ + 1) ≤ k := (T_mono ho (by omega) (by omega) (by omega)).trans h3
    have hT' : T ℓ ≤ k := (T_mono ho h1 (by omega) (by omega)).trans hT
    have hC := ho.C_lt ℓ h1 (by omega)
    have hY := Y_le_C ho h1 (by omega : ℓ ≤ K)
    rw [← add_assoc, resp_bet (by omega) (by omega) (by omega) hT,
      ih f (ℓ + 2) (by omega) (by omega) (fun _ => by
        rw [show ℓ + 2 + 2 * r - 1 = ℓ + 2 * (r + 1) - 1 by omega]; exact h3)]
    rw [show ℓ + 2 + 2 * r = ℓ + 2 * (r + 1) by omega]

/-- The plan with the hand `k` of the first player (`π = 0`) or of the second player (`π = 1`). -/
def planN (K A : ℕ) (Y C T : ℕ → ℕ) (π k : ℕ) : ℕ × Bool :=
  if π = 0 then plan1N K A Y C T k else plan2N K Y C T k

/-- With a hand `k ≥ Lo ℓ` the player with the parity of `ℓ` faces the `ℓ`th bet. -/
lemma planN_level (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (h3 : Lo A T ℓ ≤ k) : ∃ f, planN K A Y C T (ℓ % 2) k = resp K Y C T (f + 1) ℓ k := by
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h
  · -- the first player
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = 2 + 2 * r := ⟨(ℓ - 2) / 2, by omega⟩
    have h3' : T (2 + 2 * r - 1) ≤ k := by
      rwa [show 2 + 2 * r = (2 + 2 * r - 1) + 1 by omega, Lo_succ (by omega)] at h3
    have hT1 : T 1 ≤ k := (T_mono ho le_rfl (by omega) (by omega)).trans h3'
    have hA : A < T 1 := A_lt_T ho hK le_rfl (by omega)
    refine ⟨K - r, ?_⟩
    unfold planN plan1N
    rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega),
      show K + 1 = (K - r + 1) + r by omega]
    exact resp_run ho r (K - r + 1) 2 (by omega) h2 (fun _ => h3')
  · -- the second player
    obtain ⟨r, rfl⟩ : ∃ r, ℓ = 1 + 2 * r := ⟨(ℓ - 1) / 2, by omega⟩
    refine ⟨K - r, ?_⟩
    unfold planN plan2N
    rw [ite_eq_right (by omega), show K + 1 = (K - r + 1) + r by omega]
    refine resp_run ho r (K - r + 1) 1 le_rfl h2 (fun hr => ?_)
    rwa [show 1 + 2 * r = (1 + 2 * r - 1) + 1 by omega, Lo_succ (by omega)] at h3

/-- The player with the parity of the level `ℓ` of the hand makes the bets below the `ℓ`th. -/
lemma le_planN (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (h3 : Lo A T ℓ ≤ k) : ℓ ≤ (planN K A Y C T (ℓ % 2) k).1 := by
  obtain ⟨f, hf⟩ := planN_level ho hK h1 h2 h3
  rw [hf]; exact le_resp K Y C T (f + 1) ℓ k

/-- With a hand of the level `ℓ` the player with the parity of `ℓ - 1` calls the `(ℓ - 1)`th bet
(checks if `ℓ = 1`). -/
lemma planN_caller (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (h3 : Lo A T ℓ ≤ k) (h4 : k < T ℓ) : planN K A Y C T ((ℓ - 1) % 2) k = (ℓ - 1, true) := by
  rcases h1.lt_or_eq with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Lo_succ (by omega)] at h3
    simp only [Nat.add_sub_cancel]
    have hC := ho.C_lt m (by omega) (by omega)
    have hY := Y_le_C ho (by omega) (by omega : m ≤ K)
    have hLo := Lo_lt_T ho (ℓ := m) (by omega) (by omega)
    obtain ⟨f, hf⟩ := planN_level ho hK (ℓ := m) (k := k) (by omega) (by omega) (by omega)
    rw [hf]
    exact resp_call (by omega) (by omega) (by omega) (Or.inr h4)
  · rw [Lo_one] at h3
    unfold planN plan1N
    rw [ite_eq_left (by rfl), ite_eq_right (by omega), ite_eq_left h4]

/-- With a hand of the level `ℓ` below `Y (ℓ + 1)` the other player folds to the `ℓ`th bet. -/
lemma planN_runner_fold (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K)
    (h3 : Lo A T ℓ ≤ k) (h4 : k < Y (ℓ + 1)) : planN K A Y C T (ℓ % 2) k = (ℓ, false) := by
  obtain ⟨f, hf⟩ := planN_level ho hK (ℓ := ℓ) (k := k) h1 (by omega) h3
  rw [hf]; exact resp_fold h4

/-- Between `Y (ℓ + 1)` and `C ℓ` the other player makes the `(ℓ + 1)`th bet as a bluff. -/
lemma planN_runner_bluff (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K)
    (h4 : Y (ℓ + 1) ≤ k) (h5 : k < C ℓ) : planN K A Y C T (ℓ % 2) k = (ℓ + 2, false) := by
  have hLo := Lo_lt_Y ho h1 h2.le
  obtain ⟨f, hf⟩ := planN_level ho hK (ℓ := ℓ) (k := k) h1 (by omega) (by omega)
  rw [hf]; exact resp_bluff h2 h4 h5

/-- Between `C ℓ` and `T (ℓ + 1)` a player calls the `ℓ`th bet. -/
lemma planN_runner_call (ho : Order K n A Y C T) (hK : 1 ≤ K) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K)
    (h4 : C ℓ ≤ k) (h5 : k < T (ℓ + 1)) : planN K A Y C T (ℓ % 2) k = (ℓ, true) := by
  have hLo := Lo_lt_Y ho h1 h2
  have hY := Y_le_C ho h1 h2
  obtain ⟨f, hf⟩ := planN_level ho hK (ℓ := ℓ) (k := k) h1 (by omega) (by omega)
  rw [hf]; exact resp_call h2 (by omega) h4 (Or.inr h5)

/-- From `T K` on the player who makes the last bet makes it. -/
lemma planN_runner_last (ho : Order K n A Y C T) (hK : 1 ≤ K) {k : ℕ} (h3 : T K ≤ k) :
    planN K A Y C T ((K + 1) % 2) k = (K + 1, false) := by
  obtain ⟨f, hf⟩ := planN_level ho hK (ℓ := K + 1) (k := k) (by omega) le_rfl
    (by rwa [Lo_succ hK])
  rw [hf]; exact resp_last

/-- Below `A` the first player bluffs. -/
lemma planN_zero_of_lt {k : ℕ} (h : k < A) : planN K A Y C T 0 k = (2, false) := by
  unfold planN plan1N
  rw [ite_eq_left rfl, ite_eq_left h]

/-- Below `Y 2` the second player folds to the first bet. -/
lemma planN_one_of_lt {k : ℕ} (h : k < Y 2) : planN K A Y C T 1 k = (1, false) := by
  unfold planN plan2N
  rw [ite_eq_right (by omega)]
  exact resp_fold h

/-- Between `A` and `T 1` the first player checks. -/
lemma planN_zero_of_lt_T {k : ℕ} (h : A ≤ k) (h' : k < T 1) : planN K A Y C T 0 k = (0, true) := by
  unfold planN plan1N
  rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left h']

end DeckAux

end VNOpen.Raise
