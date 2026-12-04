import KuhnLean.VNOpen.RaiseGainDefs

/-!
# Finitely many hands with raises: the payoffs

The part "Payoffs" of the proof of the theorem on finitely many hands (label `oq:thm:finite` of the
paper, chapter "Finitely many hands with raises"): the differences between the totals of
neighbouring plans for `n` hands dealt with replacement, against the strategies with the cut points
`A`, `Y`, `C`, `T` in the order `Order`.

* `finite_formulas`: the structure `FiniteFormulas` of `RaiseGainDefs`.
* `FinAux.resp_gt`, `FinAux.resp_call`: with which hands a player who faces a bet makes the `M`th
  bet, and with which hands the player calls it. `FinAux.bets1`, `FinAux.bets2`,
  `FinAux.plan1_call`, `FinAux.plan2_call` are the same for the two strategies.
* `FinAux.sum_sg`: the sum of `sg k y` over an interval of hands `y`.
* `FinAux.call_total`, `FinAux.bet_total`: the sums over the hands of the other player that give
  `callG` and `betG`.
* `FinAux.exists_order`: cut points in the order `Order` exist, for every number `K` of bets.

The formulas for the check and for the first bet use that the stake before the first bet is `1`
(`Stakes.zero`); the others hold for all numbers `s`.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace FinAux

variable {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### The order of the cut points -/

lemma Y_le_C (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : Y (ℓ + 1) ≤ C ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · exact (ho.Y_lt ℓ h1 h).le
  · exact ho.Y_last.le

lemma T_lt_succ (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : T ℓ < T (ℓ + 1) := by
  rcases h2.lt_or_eq with h | rfl
  · have a1 := ho.T_lt ℓ h1 h
    have a2 := Y_le_C ho (ℓ := ℓ + 1) (by omega) h
    have a3 := ho.C_lt (ℓ + 1) (by omega) h
    rw [show ℓ + 1 + 1 = ℓ + 2 from rfl] at a2
    omega
  · rw [ho.T_last]; exact ho.T_lt_n

lemma T_mono (ho : Order K n A Y C T) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ K + 1) :
    T i ≤ T j := by
  induction j, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (T_lt_succ ho (by omega) (by omega)).le

lemma T_le_n (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : T ℓ ≤ n :=
  (T_mono ho h1 h2 le_rfl).trans ho.T_last.le

/-- Cut points in the order `Order` exist, for every number of bets. -/
lemma exists_order (K : ℕ) : Order K (3 * K + 1) 0
    (fun ℓ => if ℓ = K + 1 then 3 * K - 1 else 3 * ℓ - 5) (fun ℓ => 3 * ℓ - 1)
    (fun ℓ => min (3 * ℓ) (3 * K + 1)) where
  A_lt := by split_ifs <;> omega
  T_lt := by intro ℓ h1 h2; split_ifs <;> omega
  Y_lt := by intro ℓ h1 h2; split_ifs <;> omega
  Y_last := by simp
  C_lt := by intro ℓ h1 h2; omega
  T_lt_n := by omega
  T_last := by omega

/-! ### What a player does who faces a bet -/

/-- With which hands a player who faces the `ℓ`th bet makes the `M`th bet, `M = ℓ + 1, ℓ + 3, …`. -/
lemma resp_gt (ho : Order K n A Y C T) {z : ℕ} (hz : z < n) {M : ℕ} (hM : M ≤ K + 1) :
    ∀ f ℓ, 1 ≤ ℓ → K < ℓ + f → ℓ < M → M % 2 ≠ ℓ % 2 →
      (M < (resp K Y C T f ℓ z).1 ↔ (Y M ≤ z ∧ z < C (M - 1)) ∨ T M ≤ z) := by
  intro f
  induction f with
  | zero => intro ℓ h1 h2 h3 h4; omega
  | succ f ih =>
    intro ℓ h1 h2 h3 h4
    have hK : ℓ ≤ K := by omega
    have a1 := Y_le_C ho h1 hK
    have a2 := ho.C_lt ℓ h1 hK
    have a3 := T_lt_succ ho h1 hK
    unfold resp
    rcases (by omega : M = ℓ + 1 ∨ ℓ + 3 ≤ M) with rfl | h5
    · simp only [Nat.add_sub_cancel]
      split_ifs with c1 c2 c3 c4
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        by_cases h : ℓ = K
        · subst h
          have b1 := ho.Y_last
          have b2 := ho.T_last
          omega
        · omega
      · have b1 := le_resp K Y C T f (ℓ + 2) z
        omega
    · have b1 := T_mono ho (i := ℓ + 1) (j := M - 2) (by omega) (by omega) (by omega)
      have b2 := ho.T_lt (M - 2) (by omega) (by omega)
      rw [show M - 2 + 2 = M by omega] at b2
      have b3 := T_mono ho (i := M - 2) (j := M) (by omega) (by omega) (by omega)
      split_ifs with c1 c2 c3 c4
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · exact ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega)

/-- With which hands a player who faces the `ℓ`th bet calls the `M`th bet, `M = ℓ, ℓ + 2, …`. -/
lemma resp_call (ho : Order K n A Y C T) {z : ℕ} (hz : z < n) {M : ℕ} (hM : M ≤ K) :
    ∀ f ℓ, 1 ≤ ℓ → K < ℓ + f → ℓ ≤ M → M % 2 = ℓ % 2 →
      ((resp K Y C T f ℓ z).1 = M ∧ (resp K Y C T f ℓ z).2 = true ↔ C M ≤ z ∧ z < T (M + 1)) := by
  intro f
  induction f with
  | zero => intro ℓ h1 h2 h3 h4; omega
  | succ f ih =>
    intro ℓ h1 h2 h3 h4
    have hK : ℓ ≤ K := by omega
    have a1 := Y_le_C ho h1 hK
    have a2 := ho.C_lt ℓ h1 hK
    have a3 := T_lt_succ ho h1 hK
    unfold resp
    rcases (by omega : M = ℓ ∨ ℓ + 2 ≤ M) with rfl | h5
    · split_ifs with c1 c2 c3 c4
      · omega
      · simp only [and_false, false_iff]; omega
      · simp only [and_false, false_iff]; omega
      · simp only [and_true, true_iff]
        by_cases h : M = K
        · subst h
          have b1 := ho.Y_last
          have b2 := ho.T_last
          omega
        · omega
      · have b1 := le_resp K Y C T f (M + 2) z
        omega
    · have b1 := T_mono ho (i := ℓ + 1) (j := M - 1) (by omega) (by omega) (by omega)
      have b2 := ho.T_lt (M - 1) (by omega) (by omega)
      have b3 := Y_le_C ho (ℓ := M) (by omega) hM
      rw [show M - 1 + 2 = M + 1 by omega] at b2
      split_ifs with c1 c2 c3 c4
      · omega
      · simp only [and_false, false_iff]; omega
      · simp only [and_false, false_iff]; omega
      · simp only [and_true]; omega
      · exact ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega)

/-! ### With which hands the two strategies bet and call -/

lemma plan2_gt (ho : Order K n A Y C T) {z : ℕ} (hz : z < n) {M : ℕ} (h1 : 2 ≤ M) (hM : M ≤ K + 1)
    (he : Even M) : M < (plan2N K Y C T z).1 ↔ (Y M ≤ z ∧ z < C (M - 1)) ∨ T M ≤ z :=
  resp_gt ho hz hM (K + 1) 1 le_rfl (by omega) (by omega) (by rw [Nat.even_iff] at he; omega)

lemma plan2_call (ho : Order K n A Y C T) {z : ℕ} (hz : z < n) {M : ℕ} (h1 : 1 ≤ M) (hM : M ≤ K)
    (he : Odd M) : (plan2N K Y C T z).1 = M ∧ (plan2N K Y C T z).2 = true ↔
      C M ≤ z ∧ z < T (M + 1) :=
  resp_call ho hz hM (K + 1) 1 le_rfl (by omega) (by omega) (by rw [Nat.odd_iff] at he; omega)

lemma plan1_gt_one (x : ℕ) : 1 < (plan1N K A Y C T x).1 ↔ x < A ∨ T 1 ≤ x := by
  unfold plan1N
  split_ifs with c1 c2
  · dsimp only; omega
  · dsimp only; omega
  · have := le_resp K Y C T (K + 1) 2 x
    omega

lemma plan1_gt (ho : Order K n A Y C T) {x : ℕ} (hx : x < n) {M : ℕ} (h1 : 3 ≤ M) (hM : M ≤ K + 1)
    (he : Odd M) : M < (plan1N K A Y C T x).1 ↔ (Y M ≤ x ∧ x < C (M - 1)) ∨ T M ≤ x := by
  have a1 := ho.A_lt
  have a2 := Y_le_C ho (ℓ := 1) le_rfl (by omega)
  have a3 := ho.C_lt 1 le_rfl (by omega)
  have b1 := T_mono ho (i := 1) (j := M - 2) le_rfl (by omega) (by omega)
  have b2 := ho.T_lt (M - 2) (by omega) (by omega)
  rw [show M - 2 + 2 = M by omega] at b2
  have b3 := T_mono ho (i := M - 2) (j := M) (by omega) (by omega) (by omega)
  simp only [one_add_one_eq_two] at a2
  unfold plan1N
  split_ifs with c1 c2
  · dsimp only; omega
  · dsimp only; omega
  · exact resp_gt ho hx hM (K + 1) 2 (by omega) (by omega) (by omega)
      (by rw [Nat.odd_iff] at he; omega)

lemma plan1_call (ho : Order K n A Y C T) {x : ℕ} (hx : x < n) {M : ℕ} (h1 : 2 ≤ M) (hM : M ≤ K)
    (he : Even M) : (plan1N K A Y C T x).1 = M ∧ (plan1N K A Y C T x).2 = true ↔
      C M ≤ x ∧ x < T (M + 1) := by
  have a1 := ho.A_lt
  have a2 := Y_le_C ho (ℓ := 1) le_rfl (by omega)
  have a3 := ho.C_lt 1 le_rfl (by omega)
  have b1 := T_mono ho (i := 1) (j := M - 1) le_rfl (by omega) (by omega)
  have b2 := ho.T_lt (M - 1) (by omega) (by omega)
  rw [show M - 1 + 2 = M + 1 by omega] at b2
  have b3 := Y_le_C ho (ℓ := M) (by omega) hM
  simp only [one_add_one_eq_two] at a2
  unfold plan1N
  split_ifs with c1 c2
  · simp only [and_false, false_iff]; omega
  · simp only [and_true]; omega
  · exact resp_call ho hx hM (K + 1) 2 (by omega) (by omega) (by omega)
      (by rw [Nat.even_iff] at he; omega)

/-- The lowest hand with which the `M`th bet is made as a bluff. -/
def lo (Y : ℕ → ℕ) (M : ℕ) : ℕ := if M = 1 then 0 else Y M

/-- The upper end of the hands with which the `M`th bet is made as a bluff. -/
def hi (A : ℕ) (C : ℕ → ℕ) (M : ℕ) : ℕ := if M = 1 then A else C (M - 1)

lemma bF_eq (A : ℕ) (Y C : ℕ → ℕ) (M : ℕ) : bF A Y C M = (hi A C M : ℝ) - lo Y M := by
  unfold bF hi lo; split_ifs <;> simp

lemma bluffsAbove_eq (A : ℕ) (Y C : ℕ → ℕ) (M : ℕ) (z : ℝ) :
    bluffsAbove A Y C M z = max 0 (min ((hi A C M : ℝ) - lo Y M) (hi A C M - z)) := by
  unfold bluffsAbove; rw [bF_eq]; unfold hi; split_ifs <;> simp

lemma lo_le_hi (ho : Order K n A Y C T) {M : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ K + 1) :
    lo Y M ≤ hi A C M := by
  unfold lo hi
  split_ifs with h
  · exact Nat.zero_le _
  · have := Y_le_C ho (ℓ := M - 1) (by omega) (by omega)
    rwa [show M - 1 + 1 = M by omega] at this

lemma hi_le_T (hK : 1 ≤ K) (ho : Order K n A Y C T) {M : ℕ} (h1 : 1 ≤ M) (h2 : M ≤ K + 1) :
    hi A C M ≤ T M := by
  unfold hi
  split_ifs with h
  · subst h
    have a1 := ho.A_lt
    have a2 := Y_le_C ho (ℓ := 1) le_rfl hK
    have a3 := ho.C_lt 1 le_rfl hK
    simp only [one_add_one_eq_two] at a2
    omega
  · have a3 := ho.C_lt (M - 1) (by omega) (by omega)
    have b1 := T_mono ho (i := M - 1) (j := M) (by omega) (by omega) h2
    omega

/-- With which hands the first player makes the `M`th bet. -/
lemma bets1 (ho : Order K n A Y C T) {M : ℕ} (hM : M ≤ K + 1) (he : Odd M) :
    ∀ x < n, (M < (plan1N K A Y C T x).1 ↔ (lo Y M ≤ x ∧ x < hi A C M) ∨ T M ≤ x) := by
  intro x hx
  unfold lo hi
  rw [Nat.odd_iff] at he
  split_ifs with h
  · subst h
    rw [plan1_gt_one]; omega
  · exact plan1_gt ho hx (by omega) hM (Nat.odd_iff.2 he)

/-- With which hands the second player makes the `M`th bet. -/
lemma bets2 (ho : Order K n A Y C T) {M : ℕ} (h0 : 1 ≤ M) (hM : M ≤ K + 1) (he : Even M) :
    ∀ y < n, (M < (plan2N K Y C T y).1 ↔ (lo Y M ≤ y ∧ y < hi A C M) ∨ T M ≤ y) := by
  intro y hy
  unfold lo hi
  rw [Nat.even_iff] at he
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact plan2_gt ho hy (by omega) hM (Nat.even_iff.2 he)

/-! ### Sums over intervals of hands -/

/-- The sum of the signs of the comparisons of the hand `k` with the hands of an interval. -/
lemma sum_sg (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    ∑ y ∈ Ico a b, sg k y = 2 * max 0 (min ((k : ℝ) + 1 / 2) b - a) - ((b : ℝ) - a) := by
  induction b, h using Nat.le_induction with
  | base =>
    have : min ((k : ℝ) + 1 / 2) a - a ≤ 0 := by linarith [min_le_right ((k : ℝ) + 1 / 2) (a : ℝ)]
    rw [max_eq_left this]; simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb, ih]
    have hab : (a : ℝ) ≤ b := by exact_mod_cast hb
    push_cast
    rcases lt_trichotomy k b with h | h | h
    · have h' : (k : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [sg_of_lt h, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · subst h
      rw [sg_self, min_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · have h' : (b : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [sg_of_gt h, min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- A sum over the hands of two intervals. -/
lemma sum_two (F : ℕ → ℝ) {a b t : ℕ} (h2 : b ≤ t) (h3 : t ≤ n) :
    ∑ y ∈ range n, (if (a ≤ y ∧ y < b) ∨ t ≤ y then F y else 0) =
      ∑ y ∈ Ico a b, F y + ∑ y ∈ Ico t n, F y := by
  have e : ∀ y ∈ range n, (if (a ≤ y ∧ y < b) ∨ t ≤ y then F y else 0) =
      (if y ∈ Ico a b then F y else 0) + (if y ∈ Ico t n then F y else 0) := by
    intro y hy
    have hy := mem_range.1 hy
    simp only [mem_Ico]
    by_cases c1 : a ≤ y ∧ y < b
    · have c2 : ¬ (t ≤ y ∧ y < n) := by omega
      rw [ite_eq_left (Or.inl c1), ite_eq_left c1, ite_eq_right c2, add_zero]
    · by_cases c2 : t ≤ y
      · rw [ite_eq_left (Or.inr c2), ite_eq_right c1, ite_eq_left ⟨c2, hy⟩, zero_add]
      · rw [ite_eq_right (by tauto), ite_eq_right c1, ite_eq_right (by tauto), add_zero]
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2,
    inter_eq_right.2]
  · intro y hy; have := mem_Ico.1 hy; exact mem_range.2 this.2
  · intro y hy; have := mem_Ico.1 hy; exact mem_range.2 (by omega)

/-- A sum over the hands of an interval. -/
lemma sum_one (F : ℕ → ℝ) {a b : ℕ} (h : b ≤ n) :
    ∑ y ∈ range n, (if a ≤ y ∧ y < b then F y else 0) = ∑ y ∈ Ico a b, F y := by
  have e : ∀ y ∈ range n, (if a ≤ y ∧ y < b then F y else 0) = if y ∈ Ico a b then F y else 0 := by
    intro y _; simp only [mem_Ico]
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.2]
  intro y hy; have := mem_Ico.1 hy; exact mem_range.2 (by omega)

/-- The sum over the hands that make the `ℓ`th bet: the bluffs in `[a, b)` and the value bets from
`t` on. -/
lemma bets_sum {r : ℕ → ℕ} {k a b t ℓ : ℕ} (h1 : a ≤ b) (h2 : b ≤ t) (h3 : t ≤ n) (hk : k < n)
    (hr : ∀ y < n, (ℓ < r y ↔ (a ≤ y ∧ y < b) ∨ t ≤ y)) (α β : ℝ) :
    ∑ y ∈ range n, (if ℓ < r y then α * sg k y + β else 0) =
      (β + α) * ((b : ℝ) - a) - (α - β) * ((n : ℝ) - t) + 2 * α * max 0 ((k : ℝ) + 1 / 2 - t) -
        2 * α * max 0 (min ((b : ℝ) - a) (b - ((k : ℝ) + 1 / 2))) := by
  have e : ∑ y ∈ range n, (if ℓ < r y then α * sg k y + β else 0) =
      ∑ y ∈ range n, (if (a ≤ y ∧ y < b) ∨ t ≤ y then α * sg k y + β else 0) :=
    sum_congr rfl fun y hy => by simp only [hr y (mem_range.1 hy)]
  rw [e, sum_two _ h2 h3, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sg _ h1,
    sum_sg _ h3]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_sub h3]
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  rw [min_eq_left (by linarith : (k : ℝ) + 1 / 2 ≤ n)]
  have h1' : (a : ℝ) ≤ b := by exact_mod_cast h1
  have e2 : max 0 (min ((k : ℝ) + 1 / 2) b - a) =
      ((b : ℝ) - a) - max 0 (min ((b : ℝ) - a) (b - ((k : ℝ) + 1 / 2))) := by
    rcases le_total ((k : ℝ) + 1 / 2) b with c | c
    · rw [min_eq_left c, max_eq_right (a := (0 : ℝ)) (b := min _ _)
        (le_min (by linarith) (by linarith))]
      rcases le_total ((k : ℝ) + 1 / 2) a with c' | c'
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [min_eq_right c, max_eq_right (by linarith : (0 : ℝ) ≤ (b : ℝ) - a),
        max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
  rw [e2]; ring

/-- The number of hands that make the `ℓ`th bet. -/
lemma bets_count {r : ℕ → ℕ} {a b t ℓ : ℕ} (h1 : a ≤ b) (h2 : b ≤ t) (h3 : t ≤ n)
    (hr : ∀ y < n, (ℓ < r y ↔ (a ≤ y ∧ y < b) ∨ t ≤ y)) (β : ℝ) :
    ∑ y ∈ range n, (if ℓ < r y then β else 0) = β * ((b : ℝ) - a + (n - t)) := by
  have e : ∑ y ∈ range n, (if ℓ < r y then β else 0) =
      ∑ y ∈ range n, (if (a ≤ y ∧ y < b) ∨ t ≤ y then β else 0) :=
    sum_congr rfl fun y hy => by simp only [hr y (mem_range.1 hy)]
  rw [e, sum_two (fun _ => β) h2 h3]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1, Nat.cast_sub h3]
  ring

/-- The sum over the hands that call the `M`th bet, those in `[a, b)`. -/
lemma call_sum {r : ℕ → ℕ × Bool} {k a b M : ℕ} (h : a ≤ b) (hb : b ≤ n)
    (hr : ∀ y < n, ((r y).1 = M ∧ (r y).2 = true ↔ a ≤ y ∧ y < b)) (α β : ℝ) :
    ∑ y ∈ range n, (if (r y).1 = M ∧ (r y).2 = true then α * sg k y - β else 0) =
      2 * α * max 0 (min ((k : ℝ) + 1 / 2) b - a) - (α + β) * ((b : ℝ) - a) := by
  have e : ∑ y ∈ range n, (if (r y).1 = M ∧ (r y).2 = true then α * sg k y - β else 0) =
      ∑ y ∈ range n, (if a ≤ y ∧ y < b then α * sg k y - β else 0) :=
    sum_congr rfl fun y hy => by simp only [hr y (mem_range.1 hy)]
  rw [e, sum_one _ hb, sum_sub_distrib, ← mul_sum, sum_sg _ h]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]
  ring

/-! ### Payments -/

/-- The payment to the first player when the plans `p` and `q` meet, if `σ` is the sign of the
comparison of the hands. -/
def payN (s : ℕ → ℝ) (p q : ℕ × Bool) (σ : ℝ) : ℝ :=
  foldN s p.1 p.2 q.1 q.2 + stakeN s p.1 p.2 q.1 q.2 * σ

/-- The first player calls the `ℓ`th bet instead of folding. -/
lemma payN_call1 (s : ℕ → ℝ) (ℓ : ℕ) (q : ℕ × Bool) (σ : ℝ) :
    payN s (ℓ, true) q σ - payN s (ℓ, false) q σ =
      if ℓ < q.1 then s ℓ * σ + s (ℓ - 1) else 0 := by
  unfold payN foldN stakeN
  by_cases h : ℓ < q.1
  · simp [h]
  · simp [h]

/-- The second player calls the `ℓ`th bet instead of folding. -/
lemma payN_call2 (s : ℕ → ℝ) {ℓ : ℕ} {p : ℕ × Bool} (σ : ℝ) (h1 : p.1 ≠ ℓ) :
    payN s p (ℓ, false) σ - payN s p (ℓ, true) σ =
      if ℓ < p.1 then s ℓ * -σ + s (ℓ - 1) else 0 := by
  unfold payN foldN stakeN
  by_cases h : ℓ < p.1
  · simp [h, show ¬ p.1 < ℓ by omega]; ring
  · simp [h, show p.1 < ℓ by omega]

/-- The first player makes the `(ℓ+1)`th bet and folds to the next instead of folding. -/
lemma payN_bet1 (s : ℕ → ℝ) {ℓ : ℕ} {q : ℕ × Bool} (σ : ℝ) (h1 : q.1 ≠ ℓ) (h2 : q.1 ≠ ℓ + 2) :
    payN s (ℓ + 2, false) q σ - payN s (ℓ, false) q σ =
      (if ℓ < q.1 then s ℓ + s (ℓ - 1) else 0) +
        (if q.1 = ℓ + 1 ∧ q.2 = true then s (ℓ + 1) * σ - s ℓ else 0) -
          (if ℓ + 2 < q.1 then s (ℓ + 1) + s ℓ else 0) := by
  obtain ⟨j, e⟩ := q
  simp only at h1 h2
  unfold payN foldN stakeN
  rcases (by omega : j < ℓ ∨ j = ℓ + 1 ∨ ℓ + 2 < j) with h | rfl | h
  · simp [show ¬ ℓ < j by omega, show ¬ ℓ + 2 < j by omega, show j ≠ ℓ + 1 by omega]
  · cases e
    · simp
    · simp; ring
  · simp [show ℓ < j by omega, h, show j ≠ ℓ + 1 by omega]; ring

/-- The second player makes the `(ℓ+1)`th bet and folds to the next instead of folding. -/
lemma payN_bet2 (s : ℕ → ℝ) {ℓ : ℕ} {p : ℕ × Bool} (σ : ℝ) (h1 : p.1 ≠ ℓ) (h2 : p.1 ≠ ℓ + 2) :
    payN s p (ℓ, false) σ - payN s p (ℓ + 2, false) σ =
      (if ℓ < p.1 then s ℓ + s (ℓ - 1) else 0) +
        (if p.1 = ℓ + 1 ∧ p.2 = true then s (ℓ + 1) * -σ - s ℓ else 0) -
          (if ℓ + 2 < p.1 then s (ℓ + 1) + s ℓ else 0) := by
  obtain ⟨j, e⟩ := p
  simp only at h1 h2
  unfold payN foldN stakeN
  rcases (by omega : j < ℓ ∨ j = ℓ + 1 ∨ ℓ + 2 < j) with h | rfl | h
  · simp [h, show j < ℓ + 2 by omega, show ¬ ℓ < j by omega, show ¬ ℓ + 2 < j by omega,
      show j ≠ ℓ + 1 by omega]
  · cases e
    · simp; ring
    · simp; ring
  · simp [show ℓ < j by omega, show ¬ j < ℓ by omega, show ¬ j < ℓ + 2 by omega, h,
      show j ≠ ℓ + 1 by omega]; ring

/-- The first player makes the first bet and folds to the second. -/
lemma payN_first (s : ℕ → ℝ) {q : ℕ × Bool} (σ : ℝ) (h1 : q.1 ≠ 0) (h2 : q.1 ≠ 2) :
    payN s (2, false) q σ = s 0 + (if q.1 = 1 ∧ q.2 = true then s 1 * σ - s 0 else 0) -
      (if 2 < q.1 then s 1 + s 0 else 0) := by
  obtain ⟨j, e⟩ := q
  simp only at h1 h2
  unfold payN foldN stakeN
  rcases (by omega : j = 1 ∨ 2 < j) with rfl | h
  · cases e
    · simp
    · simp
  · simp [h, show j ≠ 1 by omega]

lemma toPlan1_val {p : ℕ × Bool} (h : p.1 < K + 2 ∧ Even p.1 ∧ (p.1 = 0 → p.2 = true)) :
    (toPlan1 K p).1.1.val = p.1 ∧ (toPlan1 K p).1.2 = p.2 := by
  unfold toPlan1; rw [dite_eq_left h]; exact ⟨rfl, rfl⟩

lemma toPlan2_val {q : ℕ × Bool} (h : q.1 < K + 2 ∧ Odd q.1) :
    (toPlan2 K q).1.1.val = q.1 ∧ (toPlan2 K q).1.2 = q.2 := by
  unfold toPlan2; rw [dite_eq_left h]; exact ⟨rfl, rfl⟩

/-- The first player's total with the plan `p` against the second player's strategy. -/
lemma tot1_eq (s : ℕ → ℝ) (n : ℕ) (Y C T : ℕ → ℕ) {p : ℕ × Bool}
    (h : p.1 < K + 2 ∧ Even p.1 ∧ (p.1 = 0 → p.2 = true)) (k : ℕ) :
    (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K p) k =
      ∑ y ∈ range n, payN s p (plan2N K Y C T y) (sg k y) := by
  rw [HandGame.tot1_pure]
  refine sum_congr rfl fun y _ => ?_
  have e1 := toPlan1_val h
  have e2 : (strat2 K Y C T y).1.1.val = (plan2N K Y C T y).1 :=
    congrArg Prod.fst (strat2_val K Y C T y)
  have e3 : (strat2 K Y C T y).1.2 = (plan2N K Y C T y).2 :=
    congrArg Prod.snd (strat2_val K Y C T y)
  simp only [HandGame.pay, wR, game, strat2F, one_mul, e1.1, e1.2, e2, e3, payN]

/-- The first player's total against the plan `q` of the second player. -/
lemma tot2_eq (hK : 1 ≤ K) (s : ℕ → ℝ) (n : ℕ) (A : ℕ) (Y C T : ℕ → ℕ) {q : ℕ × Bool}
    (h : q.1 < K + 2 ∧ Odd q.1) (k : ℕ) :
    (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K q) k =
      ∑ x ∈ range n, payN s (plan1N K A Y C T x) q (sg x k) := by
  rw [HandGame.tot2_pure]
  refine sum_congr rfl fun x _ => ?_
  have e1 := toPlan2_val h
  have e2 : (strat1 K A Y C T x).1.1.val = (plan1N K A Y C T x).1 :=
    congrArg Prod.fst (strat1_val hK A Y C T x)
  have e3 : (strat1 K A Y C T x).1.2 = (plan1N K A Y C T x).2 :=
    congrArg Prod.snd (strat1_val hK A Y C T x)
  simp only [HandGame.pay, wR, game, strat1F, one_mul, e1.1, e1.2, e2, e3, payN]

/-! ### The gains -/

/-- What calling gains over folding, summed over the other player's hands; `r y` is the bet at which
the other player stops with the hand `y`. -/
lemma call_total (hK : 1 ≤ K) (ho : Order K n A Y C T) (s : ℕ → ℝ) {r : ℕ → ℕ} {ℓ k : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (hk : k < n)
    (hr : ∀ y < n, (ℓ < r y ↔ (lo Y ℓ ≤ y ∧ y < hi A C ℓ) ∨ T ℓ ≤ y)) :
    ∑ y ∈ range n, (if ℓ < r y then s ℓ * sg k y + s (ℓ - 1) else 0) =
      callG n s A Y C T ℓ ((k : ℝ) + 1 / 2) := by
  rw [bets_sum (lo_le_hi ho h1 (by omega)) (hi_le_T hK ho h1 (by omega)) (T_le_n ho h1 (by omega))
    hk hr]
  unfold callG vF sig d
  rw [bluffsAbove_eq, bF_eq]

/-- What making the next bet and folding after it gains over folding, summed over the other player's
hands; the other player plays `r y` with the hand `y`. -/
lemma bet_total (hK : 1 ≤ K) (ho : Order K n A Y C T) (s : ℕ → ℝ) {r : ℕ → ℕ × Bool} {ℓ k : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K)
    (r1 : ∀ y < n, (ℓ < (r y).1 ↔ (lo Y ℓ ≤ y ∧ y < hi A C ℓ) ∨ T ℓ ≤ y))
    (r2 : ∀ y < n, ((r y).1 = ℓ + 1 ∧ (r y).2 = true ↔ C (ℓ + 1) ≤ y ∧ y < T (ℓ + 2)))
    (r3 : ∀ y < n, (ℓ + 2 < (r y).1 ↔ (lo Y (ℓ + 2) ≤ y ∧ y < hi A C (ℓ + 2)) ∨ T (ℓ + 2) ≤ y)) :
    ∑ y ∈ range n, ((if ℓ < (r y).1 then s ℓ + s (ℓ - 1) else 0) +
      (if (r y).1 = ℓ + 1 ∧ (r y).2 = true then s (ℓ + 1) * sg k y - s ℓ else 0) -
        (if ℓ + 2 < (r y).1 then s (ℓ + 1) + s ℓ else 0)) =
      betG n s A Y C T ℓ ((k : ℝ) + 1 / 2) := by
  have c1 := ho.C_lt (ℓ + 1) (by omega) h2
  have c2 := T_lt_succ ho (ℓ := ℓ + 1) (by omega) h2
  rw [show ℓ + 1 + 1 = ℓ + 2 from rfl] at c2
  rw [sum_sub_distrib, sum_add_distrib,
    bets_count (r := fun y => (r y).1) (lo_le_hi ho h1 (by omega)) (hi_le_T hK ho h1 (by omega))
      (T_le_n ho h1 (by omega)) r1,
    bets_count (r := fun y => (r y).1) (lo_le_hi ho (by omega) (by omega))
      (hi_le_T hK ho (by omega) (by omega)) (T_le_n ho (by omega) (by omega)) r3,
    call_sum (by omega) (T_le_n ho (by omega) (by omega)) r2]
  have e1 : lo Y (ℓ + 2) = Y (ℓ + 2) := by unfold lo; rw [ite_eq_right (by omega)]
  have e2 : hi A C (ℓ + 2) = C (ℓ + 1) := by unfold hi; rw [ite_eq_right (by omega)]; rfl
  rw [e1, e2]
  unfold betG vF fF sig
  simp only [Nat.add_sub_cancel]
  rw [bF_eq]
  ring

lemma plan2_ne (K : ℕ) (Y C T : ℕ → ℕ) (y : ℕ) {M : ℕ} (hM : Even M) :
    (plan2N K Y C T y).1 ≠ M := by
  have h := (plan2N_legal K Y C T y).2
  rintro rfl
  exact (Nat.not_even_iff_odd.2 h) hM

lemma plan1_ne (hK : 1 ≤ K) (A : ℕ) (Y C T : ℕ → ℕ) (x : ℕ) {M : ℕ} (hM : Odd M) :
    (plan1N K A Y C T x).1 ≠ M := by
  have h := (plan1N_legal hK A Y C T x).2.1
  rintro rfl
  exact (Nat.not_odd_iff_even.2 h) hM

end FinAux

open FinAux

/-- **The payoffs** for finitely many hands: the differences between the totals of neighbouring
plans for `n` hands dealt with replacement, against the strategies with the cut points `A`, `Y`,
`C`, `T`. -/
theorem finite_formulas {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) : FiniteFormulas K n s A Y C T where
  check := by
    intro k hk
    rw [tot1_eq s n Y C T (p := (0, true)) ⟨by simp, by simp, by simp⟩]
    have e : ∀ y ∈ range n, payN s (0, true) (plan2N K Y C T y) (sg k y) = s 0 * sg k y := by
      intro y _
      have h : 0 < (plan2N K Y C T y).1 := le_resp K Y C T (K + 1) 1 y
      simp [payN, foldN, stakeN, h]
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [sum_congr rfl e, ← mul_sum, range_eq_Ico, sum_sg k (Nat.zero_le n), hs.zero,
      min_eq_left (by linarith), Nat.cast_zero, max_eq_right (by linarith)]
    ring
  first := by
    intro k hk
    have hK := hs.one_le
    have c1 := ho.C_lt 1 le_rfl hK
    have c2 := T_lt_succ ho (ℓ := 1) le_rfl hK
    rw [one_add_one_eq_two] at c2
    rw [tot1_eq s n Y C T (p := (2, false)) ⟨by simp only; omega, by simp, by simp⟩,
      sum_congr rfl fun y _ => payN_first s (sg k y) (plan2_ne K Y C T y (by simp))
        (plan2_ne K Y C T y (by simp)),
      sum_sub_distrib, sum_add_distrib,
      bets_count (r := fun y => (plan2N K Y C T y).1) (lo_le_hi ho (by omega) (by omega))
        (hi_le_T hK ho (by omega) (by omega)) (T_le_n ho (by omega) (by omega))
        (bets2 ho (M := 2) (by omega) (by omega) (by simp)),
      call_sum (by omega) (T_le_n ho (ℓ := 2) (by omega) (by omega))
        (fun y hy => plan2_call ho hy (M := 1) le_rfl hK (by simp))]
    have e1 : lo Y 2 = Y 2 := by unfold lo; rw [ite_eq_right (by omega)]
    have e2 : hi A C 2 = C 1 := by unfold hi; rw [ite_eq_right (by omega)]
    rw [e1, e2, hs.zero]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  callD1 := by
    intro k hk ℓ h1 h2 he
    rw [tot1_eq s n Y C T (p := (ℓ, true)) ⟨by simp only; omega, he, by simp⟩,
      tot1_eq s n Y C T (p := (ℓ, false)) ⟨by simp only; omega, he, by simp only; omega⟩,
      ← sum_sub_distrib, sum_congr rfl fun y _ => payN_call1 s ℓ _ _]
    exact call_total hs.one_le ho s (by omega) h2 hk (bets2 ho (by omega) (by omega) he)
  betD1 := by
    intro k hk ℓ h1 h2 he
    have he2 : Even (ℓ + 2) := by rw [Nat.even_add]; simp [he]
    rw [tot1_eq s n Y C T (p := (ℓ + 2, false)) ⟨by simp only; omega, he2, by simp⟩,
      tot1_eq s n Y C T (p := (ℓ, false)) ⟨by simp only; omega, he, by simp only; omega⟩,
      ← sum_sub_distrib, sum_congr rfl fun y _ => payN_bet1 s (sg k y) (plan2_ne K Y C T y he)
        (plan2_ne K Y C T y he2)]
    exact bet_total hs.one_le ho s (by omega) h2 (bets2 ho (by omega) (by omega) he)
      (fun y hy => plan2_call ho hy (M := ℓ + 1) (by omega) (by omega) he.add_one)
      (bets2 ho (by omega) (by omega) he2)
  callD2 := by
    intro k hk ℓ h1 h2 he
    rw [tot2_eq hs.one_le s n A Y C T (q := (ℓ, false)) ⟨by simp only; omega, he⟩,
      tot2_eq hs.one_le s n A Y C T (q := (ℓ, true)) ⟨by simp only; omega, he⟩,
      ← sum_sub_distrib,
      sum_congr rfl fun x _ => payN_call2 s (sg x k) (plan1_ne hs.one_le A Y C T x he)]
    simp only [← sg_swap]
    exact call_total hs.one_le ho s h1 h2 hk (bets1 ho (by omega) he)
  betD2 := by
    intro k hk ℓ h1 h2 he
    have he2 : Odd (ℓ + 2) := by rw [Nat.odd_add]; simp [he]
    rw [tot2_eq hs.one_le s n A Y C T (q := (ℓ, false)) ⟨by simp only; omega, he⟩,
      tot2_eq hs.one_le s n A Y C T (q := (ℓ + 2, false)) ⟨by simp only; omega, he2⟩,
      ← sum_sub_distrib,
      sum_congr rfl fun x _ => payN_bet2 s (sg x k) (plan1_ne hs.one_le A Y C T x he)
        (plan1_ne hs.one_le A Y C T x he2)]
    simp only [← sg_swap]
    exact bet_total hs.one_le ho s h1 h2 (bets1 ho (by omega) he)
      (fun x hx => plan1_call ho hx (M := ℓ + 1) (by omega) (by omega) he.add_one)
      (bets1 ho (by omega) he2)
  last1 := by
    intro k hk he
    rw [tot1_eq s n Y C T (p := (K + 1, true)) ⟨by simp, he, by simp⟩,
      tot1_eq s n Y C T (p := (K + 1, false)) ⟨by simp, he, by simp⟩]
    refine sum_congr rfl fun y _ => sub_eq_zero.1 ?_
    rw [payN_call1, ite_eq_right]
    have := (plan2N_legal K Y C T y).1
    omega
  last2 := by
    intro k hk he
    rw [tot2_eq hs.one_le s n A Y C T (q := (K + 1, true)) ⟨by simp, he⟩,
      tot2_eq hs.one_le s n A Y C T (q := (K + 1, false)) ⟨by simp, he⟩]
    refine sum_congr rfl fun x _ => (sub_eq_zero.1 ?_).symm
    rw [payN_call2 s (sg x k) (plan1_ne hs.one_le A Y C T x he), ite_eq_right]
    have := (plan1N_legal hs.one_le A Y C T x).1
    omega

end VNOpen.Raise
