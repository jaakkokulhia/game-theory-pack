import KuhnLean.VNOpen.FiniteDeckA

/-!
# Finitely many hands with raises: best plans with replacement

Second part of the proof of the theorem on finitely many hands with raises, without replacement
(`FiniteDeck.lean`): the comparison of all plans of a player with the hand `k`, dealt with
replacement, that is, with the continuous hand `z = k + 1/2`.

Both players are treated at once. A player's parity is `π` (`0` for the first player, `1` for the
second), and `U i` and `X i` are the player's totals with the plans `(i, false)` and `(i, true)`,
where `i` has the parity `π`. For the first player, whose plan `(0, false)` does not exist, `U 0`
stands for `2 T_0 - n`, so that the differences of neighbouring plans have the same form for all `i`
(`Vals`, `callH`, `betH`).

* `callH_pos`, `callH_zero`, `betH_eq`: the differences when the equations hold.
* `val_above`, `val_below`: all plans that stop after, or before, a given bet.
* `runner_best`, `caller_best`: the plans of the theorem are best for the hands of the level `ℓ`.
* `call_gain`, `bluff_gain`: the bounds for the deviations that fold to a bet for value, or to a
  bluff, which the other player makes with the same hand.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace DeckAux

variable {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### The differences between neighbouring plans -/

section defs

variable (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ)

/-- What calling the `i`th bet gains over folding to it; for `i = 0`, what the check gains over the
amount `2 T_0 - n`. -/
def callH (i : ℕ) (z : ℝ) : ℝ := if i = 0 then 2 * (z - T0 n s Y) else callG n s A Y C T i z

/-- What making the `(i + 1)`th bet and folding to the next one gains over folding to the `i`th bet;
for `i = 0`, over the amount `2 T_0 - n`. -/
def betH (i : ℕ) (z : ℝ) : ℝ :=
  if i = 0 then 2 * s 1 * max 0 (min z (T 2) - C 1) else betG n s A Y C T i z

/-- `U i` and `X i` are the totals of the plans `(i, false)` and `(i, true)`, `i` of the parity `π`,
with the continuous hand `z`. -/
structure Vals (π : ℕ) (z : ℝ) (U X : ℕ → ℝ) : Prop where
  bet : ∀ i, i % 2 = π → i < K → U (i + 2) = U i + betH n s A Y C T i z
  call : ∀ i, i % 2 = π → i ≤ K → X i = U i + callH n s A Y C T i z
  last : (K + 1) % 2 = π → X (K + 1) = U (K + 1)

/-- The equations among the conditions of the theorem. -/
structure Eqs : Prop where
  eq1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ
  eq2 : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K →
    sig s ℓ * fF A Y C T ℓ = (s ℓ - s (ℓ - 2)) * (bF A Y C (ℓ - 1) + vF n T (ℓ - 1))

end defs

lemma eqs_of_cond (hc : Cond K n s A Y C T) : Eqs K n s A Y C T := ⟨hc.eq1, hc.eq2⟩

lemma bluffsAbove_nonneg (ℓ : ℕ) (z : ℝ) : 0 ≤ bluffsAbove A Y C ℓ z := le_max_left _ _

lemma bluffsAbove_zero (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) {z : ℝ}
    (hz : (Lo A T ℓ : ℝ) ≤ z) : bluffsAbove A Y C ℓ z = 0 := by
  unfold bluffsAbove
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases h1.lt_or_eq with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Lo_succ (by omega)] at hz
    rw [ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
    have : (C m : ℝ) < T m := by exact_mod_cast ho.C_lt m (by omega) (by omega)
    linarith
  · rw [Lo_one] at hz
    rw [ite_eq_left rfl]
    linarith

/-- Calling against folding, when the equations hold. -/
lemma callH_eq (he : Eqs K n s A Y C T) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K) (z : ℝ) :
    callH n s A Y C T i z = 2 * s i * (max 0 (z - T i) - bluffsAbove A Y C i z) := by
  unfold callH callG
  rw [ite_eq_right (by omega), he.eq1 i h1 h2]
  ring

/-- Betting against folding, when the equations hold. -/
lemma betH_eq (he : Eqs K n s A Y C T) {i : ℕ} (h2 : i < K) (z : ℝ) :
    betH n s A Y C T i z = 2 * s (i + 1) * max 0 (min z (T (i + 2)) - C (i + 1)) := by
  unfold betH betG
  split_ifs with h
  · subst h; rfl
  · have := he.eq2 (i + 1) (by omega) (by omega)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at this
    rw [this]; ring

lemma betH_nonneg (hs : Stakes K s) (he : Eqs K n s A Y C T) {i : ℕ} (h2 : i < K) (z : ℝ) :
    0 ≤ betH n s A Y C T i z := by
  rw [betH_eq he h2]
  have := hs.s_pos (ℓ := i + 1) (by omega)
  exact mul_nonneg (by linarith) (le_max_left _ _)

lemma betH_zero (he : Eqs K n s A Y C T) {i : ℕ} (h2 : i < K) {z : ℝ} (hz : z ≤ C (i + 1)) :
    betH n s A Y C T i z = 0 := by
  rw [betH_eq he h2, max_eq_left, mul_zero]
  have := min_le_left z (T (i + 2) : ℝ)
  linarith

lemma callH_nonpos (hs : Stakes K s) (he : Eqs K n s A Y C T) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K)
    {z : ℝ} (hz : z ≤ T i) : callH n s A Y C T i z ≤ 0 := by
  rw [callH_eq he h1 h2, max_eq_left (by linarith)]
  have h3 := hs.s_pos h2
  have h4 := bluffsAbove_nonneg (A := A) (Y := Y) (C := C) i z
  have := mul_nonneg h3.le h4
  linarith

/-- With a hand above the bluffs of the other player and below the bets for value, calling is as
good as folding. -/
lemma callH_zero (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ K) {z : ℝ} (hz : (Lo A T i : ℝ) ≤ z) (hz' : z ≤ T i) :
    callH n s A Y C T i z = 0 := by
  rw [callH_eq he h1 h2, max_eq_left (by linarith), bluffsAbove_zero ho h1 (by omega) hz]
  ring

/-- With a hand `z ≥ T_i` (with any hand if `i = 0`), calling the `i`th bet gains
`2 s_i (z - T_i)`. -/
lemma callH_pos (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) {i : ℕ}
    (h2 : i ≤ K) {z : ℝ} (hz : 1 ≤ i → (T i : ℝ) ≤ z) :
    callH n s A Y C T i z = 2 * s i * (z - TR n s Y T i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · unfold callH TR
    rw [ite_eq_left rfl, ite_eq_left rfl, hs.zero]; ring
  · have hz := hz h1
    have hLo : (Lo A T i : ℝ) < T i := by exact_mod_cast Lo_lt_T ho h1 h2
    rw [callH_eq he h1 h2, max_eq_right (by linarith),
      bluffsAbove_zero ho h1 (by omega) (by linarith)]
    unfold TR
    rw [ite_eq_right (by omega)]; ring

/-! ### Comparison of plans -/

section compare

variable {π : ℕ} {z : ℝ} {U X : ℕ → ℝ}

/-- The plans that fold: the later the fold, the better. -/
lemma U_mono (hs : Stakes K s) (he : Eqs K n s A Y C T) (hv : Vals K n s A Y C T π z U X)
    {i j : ℕ} (hi : i % 2 = π) (hj : j % 2 = π) (hij : i ≤ j) (hjK : j ≤ K + 1) : U i ≤ U j := by
  obtain ⟨r, rfl⟩ : ∃ r, j = i + 2 * r := ⟨(j - i) / 2, by omega⟩
  clear hj hij
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := hv.bet (i + 2 * r) (by omega) (by omega)
    have h3 : 0 ≤ betH n s A Y C T (i + 2 * r) z := betH_nonneg hs he (by omega) z
    rw [show i + 2 * (r + 1) = i + 2 * r + 2 by ring, h2]
    linarith

/-- With a hand `z ≤ T_ℓ`, betting and folding after the `ℓ`th bet is as good as folding to it. -/
lemma U_const (ho : Order K n A Y C T) (he : Eqs K n s A Y C T)
    (hv : Vals K n s A Y C T π z U X) {ℓ j : ℕ} (hℓ : ℓ % 2 = π) (hj : j % 2 = π) (h1 : 1 ≤ ℓ)
    (hij : ℓ ≤ j) (hjK : j ≤ K + 1) (hz : z ≤ T ℓ) : U j = U ℓ := by
  obtain ⟨r, rfl⟩ : ∃ r, j = ℓ + 2 * r := ⟨(j - ℓ) / 2, by omega⟩
  clear hj hij
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1' := ih (by omega)
    have h2 := hv.bet (ℓ + 2 * r) (by omega) (by omega)
    have hC : (T (ℓ + 2 * r) : ℝ) < C (ℓ + 2 * r + 1) := by
      exact_mod_cast T_lt_C ho (by omega) (by omega)
    have hT : (T ℓ : ℝ) ≤ T (ℓ + 2 * r) := by
      exact_mod_cast T_mono ho h1 (by omega) (by omega)
    rw [betH_zero he (by omega) (by linarith)] at h2
    rw [show ℓ + 2 * (r + 1) = ℓ + 2 * r + 2 by ring, h2, h1']; ring

lemma X_le_U (hs : Stakes K s) (he : Eqs K n s A Y C T) (hv : Vals K n s A Y C T π z U X) {i : ℕ}
    (hi : i % 2 = π) (h1 : 1 ≤ i) (h2 : i ≤ K + 1) (hz : z ≤ T i) : X i ≤ U i := by
  rcases h2.lt_or_eq with h | rfl
  · rw [hv.call i hi (by omega)]
    have := callH_nonpos hs he h1 (by omega) hz
    linarith
  · exact (hv.last hi).le

/-- With a hand `z ≤ T_ℓ`, no plan that makes the bets below the `ℓ`th is better than folding to the
`ℓ`th. -/
lemma val_above (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T)
    (hv : Vals K n s A Y C T π z U X) {ℓ j : ℕ} (hℓ : ℓ % 2 = π) (hj : j % 2 = π) (h1 : 1 ≤ ℓ)
    (hij : ℓ ≤ j) (hjK : j ≤ K + 1) (hz : z ≤ T ℓ) (c : Bool) :
    (if c then X j else U j) ≤ U ℓ := by
  have h3 := U_const ho he hv hℓ hj h1 hij hjK hz
  have hT : (T ℓ : ℝ) ≤ T j := by exact_mod_cast T_mono ho h1 hij hjK
  have h4 := X_le_U hs he hv hj (by omega) hjK (by linarith)
  cases c
  · simp only [Bool.false_eq_true, ite_false]; exact h3.le
  · simp only [ite_true]; linarith

lemma d_mul_zeta (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    d s ℓ * zeta n s Y C T ℓ = s ℓ * C ℓ - s (ℓ - 1) * TR n s Y T (ℓ - 1) := by
  unfold zeta
  have := (hs.d_pos h1 h2).ne'
  field_simp

/-- The same for the bet with the number `m + 1`. -/
lemma d_mul_zeta_succ (hs : Stakes K s) {m : ℕ} (h : m < K) :
    d s (m + 1) * zeta n s Y C T (m + 1) = s (m + 1) * C (m + 1) - s m * TR n s Y T m := by
  have := d_mul_zeta (n := n) (Y := Y) (C := C) (T := T) hs (ℓ := m + 1) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel] using this

lemma d_succ (m : ℕ) : d s (m + 1) = s (m + 1) - s m := by unfold d; simp

lemma TR_of_pos {i : ℕ} (h : 1 ≤ i) : TR n s Y T i = T i := by
  unfold TR; rw [ite_eq_right (by omega)]

lemma TR_zero : TR n s Y T 0 = T0 n s Y := by unfold TR; rw [ite_eq_left rfl]

/-- With a hand above `T_{i+1}`, calling the `i`th bet (checking if `i = 0`) is not better than
betting and folding to the next bet, or than betting and calling it. -/
lemma X_le_next (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T)
    (hv : Vals K n s A Y C T π z U X) {i : ℕ} (hi : i % 2 = π) (h2 : i + 2 ≤ K + 1)
    (hz : (T (i + 1) : ℝ) + 1 / 2 ≤ z) (hzn : z ≤ n) : X i ≤ U (i + 2) ∨ X i ≤ X (i + 2) := by
  have he := eqs_of_cond hc
  have hTi : 1 ≤ i → (T i : ℝ) ≤ z := fun h1 => by
    have : (T i : ℝ) ≤ T (i + 1) := by exact_mod_cast (T_lt_T ho h1 (by omega)).le
    linarith
  have hX := hv.call i hi (by omega)
  rw [callH_pos hs ho he (by omega) hTi] at hX
  have hU := hv.bet i hi (by omega)
  rw [betH_eq he (by omega)] at hU
  have hζ := hc.le (i + 1) (by omega) (by omega)
  rw [abs_le] at hζ
  have hdζ := d_mul_zeta_succ (n := n) (Y := Y) (C := C) (T := T) hs (m := i) (by omega)
  have hd := hs.d_pos (ℓ := i + 1) (by omega) (by omega)
  have hdd := d_succ (s := s) i
  have hC : (C (i + 1) : ℝ) < T (i + 1) := by
    exact_mod_cast ho.C_lt (i + 1) (by omega) (by omega)
  by_cases hcase : z ≤ T (i + 2)
  · left
    rw [min_eq_left hcase, max_eq_right (by linarith)] at hU
    have h3 : 0 ≤ d s (i + 1) * (z - zeta n s Y C T (i + 1)) := mul_nonneg hd.le (by linarith)
    rw [hX, hU]
    have : d s (i + 1) * (z - zeta n s Y C T (i + 1)) =
        s (i + 1) * (z - C (i + 1)) - s i * (z - TR n s Y T i) := by
      rw [mul_sub, hdζ, hdd]; ring
    linarith
  · right
    push Not at hcase
    have hi2 : i + 2 ≤ K := by
      rcases h2.lt_or_eq with h | h
      · omega
      · rw [h, ho.T_last] at hcase; linarith
    have hT2 : (T (i + 1) : ℝ) + 1 ≤ T (i + 2) := by
      exact_mod_cast T_lt_T ho (ℓ := i + 1) (by omega) (by omega)
    rw [min_eq_right hcase.le, max_eq_right (by linarith)] at hU
    have hX2 := hv.call (i + 2) (by omega) hi2
    rw [callH_pos hs ho he hi2 (fun _ => hcase.le), TR_of_pos (by omega)] at hX2
    have h3 : 0 ≤ d s (i + 1) * (T (i + 2) - zeta n s Y C T (i + 1)) :=
      mul_nonneg hd.le (by linarith)
    have h4 : 0 ≤ (s (i + 2) - s i) * (z - T (i + 2)) := by
      have := hs.lt i (by omega)
      have := hs.lt (i + 1) (by omega)
      exact mul_nonneg (by linarith) (by linarith)
    have : d s (i + 1) * (T (i + 2) - zeta n s Y C T (i + 1)) =
        s (i + 1) * (T (i + 2) - C (i + 1)) - s i * (T (i + 2) - TR n s Y T i) := by
      rw [mul_sub, hdζ, hdd]; ring
    rw [hX, hX2, hU]
    linarith

/-- With a hand above `T_{ℓ-1}`, the plans that stop before the `ℓ`th bet are not better than the
better of folding to it and calling it. -/
lemma val_below (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T)
    (hv : Vals K n s A Y C T π z U X) {ℓ i : ℕ} (hℓ : ℓ % 2 = π) (hi : i % 2 = π) (hij : i ≤ ℓ)
    (hℓK : ℓ ≤ K + 1) (hz : i < ℓ → (T (ℓ - 1) : ℝ) + 1 / 2 ≤ z) (hzn : z ≤ n) :
    U i ≤ max (U ℓ) (X ℓ) ∧ X i ≤ max (U ℓ) (X ℓ) := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = i + 2 * r := ⟨(ℓ - i) / 2, by omega⟩
  clear hij
  induction r generalizing i with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ r ih =>
    have hz := hz (by omega)
    have e : i + 2 * (r + 1) = i + 2 + 2 * r := by ring
    rw [e] at hℓ hℓK hz ⊢
    obtain ⟨h1, h2⟩ := ih (i := i + 2) (by omega) hℓ hℓK (fun _ => hz)
    have hT : (T (i + 1) : ℝ) ≤ T (i + 2 + 2 * r - 1) := by
      exact_mod_cast T_mono ho (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · exact (U_mono hs (eqs_of_cond hc) hv hi (by omega) (by omega) (by omega)).trans h1
    · rcases X_le_next hs ho hc hv hi (by omega) (by linarith) hzn with h | h
      · exact h.trans h1
      · exact h.trans h2

/-- With a hand of the level `ℓ`, the player with the parity of `ℓ` has no plan better than folding
to the `ℓ`th bet. -/
lemma runner_best (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {ℓ k : ℕ}
    (hv : Vals K n s A Y C T π ((k : ℝ) + 1 / 2) U X) (hℓ : ℓ % 2 = π) (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ K + 1) (h3 : Lo A T ℓ ≤ k) (h4 : k < T ℓ) {i : ℕ} (hi : i % 2 = π)
    (hiK : i ≤ K + 1) (c : Bool) : (if c then X i else U i) ≤ U ℓ := by
  have he := eqs_of_cond hc
  have hkT : (k : ℝ) + 1 ≤ T ℓ := by exact_mod_cast h4
  rcases le_or_gt ℓ i with h | h
  · exact val_above hs ho he hv hℓ hi h1 h hiK (by linarith) c
  · have h2' : T (ℓ - 1) ≤ k := by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      rw [Lo_succ (by omega)] at h3
      simpa using h3
    have h2'' : (T (ℓ - 1) : ℝ) ≤ k := by exact_mod_cast h2'
    have hTn : (T ℓ : ℝ) ≤ n := by exact_mod_cast T_le_n ho h1 h2
    obtain ⟨h5, h6⟩ := val_below hs ho hc hv hℓ hi h.le h2 (fun _ => by linarith) (by linarith)
    have h7 := X_le_U hs he hv hℓ h1 h2 (by linarith)
    rw [max_eq_left h7] at h5 h6
    cases c
    · simpa using h5
    · simpa using h6

/-- With a hand of the level `ℓ`, the player with the parity of `ℓ - 1` has no plan better than
calling the `(ℓ - 1)`th bet (checking if `ℓ = 1`). -/
lemma caller_best (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {ℓ k : ℕ}
    (hv : Vals K n s A Y C T π ((k : ℝ) + 1 / 2) U X) (hℓ : (ℓ - 1) % 2 = π) (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ K + 1) (h3 : Lo A T ℓ ≤ k) (h4 : k < T ℓ)
    (h0 : ℓ = 1 → T0 n s Y ≤ (k : ℝ) + 1 / 2) {i : ℕ} (hi : i % 2 = π) (hiK : i ≤ K + 1)
    (c : Bool) : (if c then X i else U i) ≤ X (ℓ - 1) := by
  have he := eqs_of_cond hc
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hℓ ⊢
  have hkT : (k : ℝ) + 1 ≤ T (m + 1) := by exact_mod_cast h4
  have hTn : (T (m + 1) : ℝ) ≤ n := by exact_mod_cast T_le_n ho h1 h2
  have hTm : 1 ≤ m → (T m : ℝ) ≤ k := fun h => by
    rw [Lo_succ h] at h3; exact_mod_cast h3
  have hX := hv.call m hℓ (by omega)
  rw [callH_pos hs ho he (by omega) (fun h => by have := hTm h; linarith)] at hX
  have hTR : TR n s Y T m ≤ (k : ℝ) + 1 / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [TR_zero]; exact h0 rfl
    · rw [TR_of_pos h]; have := hTm h; linarith
  have hsm := hs.s_pos (ℓ := m) (by omega)
  have hpos : 0 ≤ 2 * s m * ((k : ℝ) + 1 / 2 - TR n s Y T m) :=
    mul_nonneg (by linarith) (by linarith)
  rcases le_or_gt i m with h | h
  · -- plans that stop earlier
    obtain ⟨h5, h6⟩ := val_below hs ho hc hv hℓ hi h (by omega) (fun hlt => by
      have h7 : (T (m - 1) : ℝ) ≤ T m := by
        rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
        · exfalso; omega
        · exact_mod_cast T_mono ho h0 (by omega) (by omega)
      have := hTm (by omega); linarith) (by linarith)
    rw [max_eq_right (by linarith)] at h5 h6
    cases c
    · simpa using h5
    · simpa using h6
  · -- plans that bet
    have hi2 : m + 2 ≤ i := by omega
    have h5 := hv.bet m hℓ (by omega)
    have hT12 : (T (m + 1) : ℝ) ≤ T (m + 2) := by
      exact_mod_cast T_mono ho (by omega) (by omega) (by omega : m + 2 ≤ K + 1)
    have h6 := val_above hs ho he hv (ℓ := m + 2) (by omega) hi (by omega) hi2 hiK
      (by linarith) c
    refine h6.trans ?_
    rw [h5, hX, betH_eq he (by omega), min_eq_left (by linarith)]
    rcases le_total ((k : ℝ) + 1 / 2) (C (m + 1)) with hle | hle
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]
      have hζ := hc.le (m + 1) (by omega) (by omega)
      rw [abs_le] at hζ
      have hdζ := d_mul_zeta_succ (n := n) (Y := Y) (C := C) (T := T) hs (m := m) (by omega)
      have hd := hs.d_pos (ℓ := m + 1) (by omega) (by omega)
      have hdd := d_succ (s := s) m
      have h7 : 0 ≤ d s (m + 1) * (zeta n s Y C T (m + 1) - ((k : ℝ) + 1 / 2)) :=
        mul_nonneg hd.le (by linarith)
      have h8 : d s (m + 1) * (zeta n s Y C T (m + 1) - ((k : ℝ) + 1 / 2)) =
          s m * ((k : ℝ) + 1 / 2 - TR n s Y T m) -
            s (m + 1) * ((k : ℝ) + 1 / 2 - C (m + 1)) := by
        rw [mul_sub, hdζ, hdd]; ring
      linarith

/-- With a hand `k ≥ T_i`, `i ≥ 1`, calling the `i`th bet gains at least `s_{i-1}` more than folding
to it. -/
lemma call_gain (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) {i k : ℕ}
    (hv : Vals K n s A Y C T π ((k : ℝ) + 1 / 2) U X) (hi : i % 2 = π) (h1 : 1 ≤ i) (h2 : i ≤ K)
    (h3 : T i ≤ k) : U i + s (i - 1) ≤ X i := by
  have h3' : (T i : ℝ) ≤ k := by exact_mod_cast h3
  rw [hv.call i hi h2, callH_pos hs ho he h2 (fun _ => by linarith), TR_of_pos h1]
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h4 := hs.lt m (by omega)
  have h5 := hs.s_pos (ℓ := m + 1) h2
  have : s (m + 1) * (1 / 2) ≤ s (m + 1) * ((k : ℝ) + 1 / 2 - T (m + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) h5.le
  linarith

/-- With a hand with which the other player makes the `(ℓ + 1)`th bet as a bluff, calling the
`(ℓ - 1)`th bet (checking if `ℓ = 1`) gains at least `s_ℓ` more than making the `ℓ`th bet and
folding to the bluff. -/
lemma bluff_gain (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) {ℓ k : ℕ}
    (hv : Vals K n s A Y C T π ((k : ℝ) + 1 / 2) U X) (hℓ : (ℓ - 1) % 2 = π) (h1 : 1 ≤ ℓ)
    (h2 : ℓ < K) (h3 : Y (ℓ + 1) ≤ k) (h4 : k < C ℓ) : U (ℓ + 1) + s ℓ ≤ X (ℓ - 1) := by
  have he := eqs_of_cond hc
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hℓ ⊢
  have hY : (Y (m + 1 + 1) : ℝ) ≤ k := by exact_mod_cast h3
  have hC : (k : ℝ) + 1 ≤ C (m + 1) := by exact_mod_cast h4
  have hU := hv.bet m hℓ (by omega)
  rw [betH_zero he (by omega) (by linarith)] at hU
  have hLoY := Lo_lt_Y ho (ℓ := m + 1) (by omega) (by omega)
  have hTm : 1 ≤ m → (T m : ℝ) ≤ (k : ℝ) + 1 / 2 := fun h => by
    rw [Lo_succ h] at hLoY
    have : (T m : ℝ) < Y (m + 1 + 1) := by exact_mod_cast hLoY
    linarith
  rw [show m + 1 + 1 = m + 2 from rfl, hU, hv.call m hℓ (by omega),
    callH_pos hs ho he (by omega) hTm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- the first bet
    rw [TR_zero, hs.zero]
    unfold T0
    have e1 : sig s 1 = 1 + s 1 := by unfold sig; simp [hs.zero]
    have e2 : d s 1 = s 1 - 1 := by unfold d; simp [hs.zero]
    have hlt := hs.lt 0 (by omega)
    rw [hs.zero] at hlt
    have hYn : (Y 2 : ℝ) + 1 ≤ n := by
      have h5 := Y2_lt_T ho (by omega : 1 ≤ K) (ℓ := K + 1) (by omega) le_rfl
      rw [ho.T_last] at h5
      exact_mod_cast h5
    have hY2 : (Y 2 : ℝ) ≤ k := by exact_mod_cast h3
    have hlt' : 1 < s 1 := by simpa using hlt
    have h5 := mul_le_mul_of_nonneg_left hYn (by linarith : (0 : ℝ) ≤ s 1 - 1)
    rw [e1, e2]
    simp only [zero_add]
    linarith
  · -- the later bets
    have hTR : TR n s Y T m = T m := TR_of_pos hm
    rw [hTR]
    have eq1 := hc.eq1 m hm (by omega)
    have eq2 := hc.eq2 (m + 1) (by omega) (by omega)
    have hf : fF A Y C T (m + 1) = bF A Y C m + Y (m + 1 + 1) - T m := by
      unfold fF; simp
    have hv' : vF n T m = n - T m := rfl
    simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at eq2
    rw [hf] at eq2
    have hσ : sig s (m + 1) = s m + s (m + 1) := by unfold sig; simp
    have hσm : sig s m = s (m - 1) + s m := rfl
    have hdm : d s m = s m - s (m - 1) := rfl
    have hdd := d_succ (s := s) m
    have hsm := hs.s_pos (ℓ := m) (by omega)
    have hsm' := hs.s_pos (ℓ := m + 1) (by omega)
    have hlt := hs.lt m (by omega)
    -- `σ_{m+1} (Y_{m+2} - T_m) = d_{m+1} v_m`
    have key1 : sig s (m + 1) * ((Y (m + 1 + 1) : ℝ) - T m) = d s (m + 1) * vF n T m := by
      rw [hσ] at eq2 ⊢
      rw [hdd]
      rw [hσm, hdm] at eq1
      linear_combination eq2 - eq1
    -- `2 s_m v_m > σ_{m+1}`
    have hζ := hc.le (m + 1) (by omega) (by omega)
    rw [abs_le] at hζ
    have hdζ := d_mul_zeta_succ (n := n) (Y := Y) (C := C) (T := T) hs (m := m) (by omega)
    rw [hTR] at hdζ
    have hd := hs.d_pos (ℓ := m + 1) (by omega) (by omega)
    have hCT : (C (m + 1) : ℝ) + 1 ≤ T (m + 1) := by
      exact_mod_cast ho.C_lt (m + 1) (by omega) (by omega)
    have hTn : (T (m + 1) : ℝ) < n := by
      have h5 := T_lt_T ho (ℓ := m + 1) (by omega) (by omega)
      have h6 := T_le_n ho (ℓ := m + 1 + 1) (by omega) (by omega)
      exact_mod_cast h5.trans_le h6
    have h5 : d s (m + 1) * ((T (m + 1) : ℝ) - 1 / 2) ≤ d s (m + 1) * zeta n s Y C T (m + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h6 : s (m + 1) * (C (m + 1) : ℝ) ≤ s (m + 1) * (T (m + 1) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hsm'.le
    have key2 : sig s (m + 1) ≤ 2 * s m * ((T (m + 1) : ℝ) - T m) := by
      rw [hσ]; rw [hdζ, hdd] at h5
      nlinarith
    have key3 : sig s (m + 1) < 2 * s m * vF n T m := by
      rw [hv']
      have : s m * ((T (m + 1) : ℝ) - T m) < s m * ((n : ℝ) - T m) :=
        mul_lt_mul_of_pos_left (by linarith) hsm
      linarith
    -- the conclusion, multiplied by `σ_{m+1}`
    have hσpos : 0 < sig s (m + 1) := hs.sig_pos (by omega) (by omega)
    have key4 : s (m + 1) * sig s (m + 1) ≤
        s m * (2 * ((Y (m + 1 + 1) : ℝ) - T m) + 1) * sig s (m + 1) := by
      have e : s m * (2 * ((Y (m + 1 + 1) : ℝ) - T m) + 1) * sig s (m + 1) =
          d s (m + 1) * (2 * s m * vF n T m) + s m * sig s (m + 1) := by
        linear_combination (2 * s m) * key1
      rw [e]
      have := mul_lt_mul_of_pos_left key3 hd
      rw [hdd] at this ⊢
      linarith
    have key5 := le_of_mul_le_mul_right key4 hσpos
    have key6 : s m * (2 * ((Y (m + 1 + 1) : ℝ) - T m) + 1) ≤
        2 * s m * ((k : ℝ) + 1 / 2 - T m) := by
      have := mul_le_mul_of_nonneg_left hY hsm.le
      linarith
    linarith

end compare

end DeckAux

end VNOpen.Raise
