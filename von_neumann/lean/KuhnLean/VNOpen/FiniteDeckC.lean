import KuhnLean.VNOpen.FiniteDeckB

/-!
# Finitely many hands with raises: the totals on the deck, and the conditions are necessary

Third part of the proof of the theorem on finitely many hands with raises, without replacement
(`FiniteDeck.lean`).

* `dv`: on the deck, the total of a plan with the hand `k` is the total with replacement less the
  payment `foldN` which the plan receives from the other player's plan for the same hand, if these
  two plans end with a fold.
* `exists_vals`: the strategies form an equilibrium on the deck if and only if, for both players and
  every hand, the plan of the strategy is best in this sense (`AllBest`), where the totals with
  replacement satisfy the formulas for the differences of neighbouring plans (`AllVals`).
* `eqs_of_best`, `zeta_of_best`, `T0_of_best`: the conditions are necessary.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace DeckAux

variable {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### The totals on the deck -/

/-- The total on the deck of the plan `p`, whose totals with replacement are `U` and `X`, when the
other player has the plan `q` with the same hand. -/
def dv (s : ℕ → ℝ) (U X : ℕ → ℝ) (q p : ℕ × Bool) : ℝ :=
  (if p.2 then X p.1 else U p.1) - foldN s p.1 p.2 q.1 q.2

/-- On the deck, the plan `p₀` is a best plan of the player with the parity `π` when the other
player has the plan `q` with the same hand. -/
def Best (K : ℕ) (s : ℕ → ℝ) (π : ℕ) (U X : ℕ → ℝ) (q p₀ : ℕ × Bool) : Prop :=
  ∀ i c, i % 2 = π → i < K + 2 → (i = 0 → c = true) → dv s U X q (i, c) ≤ dv s U X q p₀

section all

variable (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ)

/-- `U π k` and `X π k` are the totals with replacement of the player with the parity `π` and the
hand `k`. -/
def AllVals (U X : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ π < 2, ∀ k < n, Vals K n s A Y C T π ((k : ℝ) + 1 / 2) (U π k) (X π k)

/-- On the deck, the plans of both players are best with every hand. -/
def AllBest (U X : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ π < 2, ∀ k < n,
    Best K s π (U π k) (X π k) (planN K A Y C T (1 - π) k) (planN K A Y C T π k)

end all

lemma foldN_swap {i j : ℕ} (h : i ≠ j) (c e : Bool) : foldN s i c j e = -foldN s j e i c := by
  rcases lt_or_gt_of_ne h with h | h
  · have h' : ¬ j < i := not_lt.2 h.le
    cases c <;> simp [foldN, h, h']
  · have h' : ¬ i < j := not_lt.2 h.le
    cases e <;> simp [foldN, h, h']

lemma foldN_call_left {i j : ℕ} (h : i < j) (e : Bool) : foldN s i true j e = 0 := by
  unfold foldN; rw [ite_eq_left h]; rfl

lemma foldN_fold_left {i j : ℕ} (h : i < j) (e : Bool) : foldN s i false j e = -s (i - 1) := by
  unfold foldN; rw [ite_eq_left h]; rfl

lemma foldN_call_right {i j : ℕ} (h : j < i) (c : Bool) : foldN s i c j true = 0 := by
  unfold foldN; rw [ite_eq_right (by omega)]; rfl

lemma foldN_fold_right {i j : ℕ} (h : j < i) (c : Bool) : foldN s i c j false = s (j - 1) := by
  unfold foldN; rw [ite_eq_right (by omega)]; rfl

lemma toPlan1_val (p : Plan1 K) : toPlan1 K (p.1.1.val, p.1.2) = p := by
  unfold toPlan1
  rw [dite_eq_left ⟨p.1.1.isLt, p.2.1, p.2.2⟩]

lemma toPlan2_val (q : Plan2 K) : toPlan2 K (q.1.1.val, q.1.2) = q := by
  unfold toPlan2
  rw [dite_eq_left ⟨q.1.1.isLt, q.2⟩]

lemma toPlan1_fst {i : ℕ} {c : Bool} (h : i < K + 2 ∧ Even i ∧ (i = 0 → c = true)) :
    ((toPlan1 K (i, c)).1.1.val, (toPlan1 K (i, c)).1.2) = (i, c) := by
  unfold toPlan1
  rw [dite_eq_left h]

lemma toPlan2_fst {i : ℕ} {c : Bool} (h : i < K + 2 ∧ Odd i) :
    ((toPlan2 K (i, c)).1.1.val, (toPlan2 K (i, c)).1.2) = (i, c) := by
  unfold toPlan2
  rw [dite_eq_left h]

section totals

variable (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ)

/-- The first player's totals with replacement with the plans `(i, false)`; `2 T_0 - n` for
`i = 0`. -/
def U1 (k i : ℕ) : ℝ := if i = 0 then 2 * T0 n s Y - n else
  (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (i, false)) k

/-- The first player's totals with replacement with the plans `(i, true)`. -/
def X1 (k i : ℕ) : ℝ := (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K (i, true)) k

/-- The second player's totals with replacement with the plans `(i, false)`. -/
def U2 (k i : ℕ) : ℝ :=
  -(game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (i, false)) k

/-- The second player's totals with replacement with the plans `(i, true)`. -/
def X2 (k i : ℕ) : ℝ := -(game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K (i, true)) k

end totals

lemma vals1 (hs : Stakes K s) (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n) :
    Vals K n s A Y C T 0 ((k : ℝ) + 1 / 2) (U1 K n s Y C T k) (X1 K n s Y C T k) := by
  refine ⟨fun i hi hiK => ?_, fun i hi hiK => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · have h1 := hF.first k hk
      unfold U1 betH
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, zero_add, h1]
      have e1 : sig s 1 = 1 + s 1 := by unfold sig; simp [hs.zero]
      have e2 : d s 1 = s 1 - 1 := by unfold d; simp [hs.zero]
      unfold T0
      rw [e1, e2]; ring
    · have h1 := hF.betD1 k hk i (by omega) hiK (Nat.even_iff.2 hi)
      unfold U1 betH
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · have h1 := hF.check k hk
      unfold X1 U1 callH
      rw [ite_eq_left rfl, ite_eq_left rfl, h1]; ring
    · have h1 := hF.callD1 k hk i (by omega) hiK (Nat.even_iff.2 hi)
      unfold X1 U1 callH
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith
  · have h1 := hF.last1 k hk (Nat.even_iff.2 h)
    unfold X1 U1
    rw [ite_eq_right (by omega), h1]

lemma vals2 (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n) :
    Vals K n s A Y C T 1 ((k : ℝ) + 1 / 2) (U2 K n s A Y C T k) (X2 K n s A Y C T k) := by
  refine ⟨fun i hi hiK => ?_, fun i hi hiK => ?_, fun h => ?_⟩
  · have h1 := hF.betD2 k hk i (by omega) hiK (Nat.odd_iff.2 hi)
    unfold U2 betH
    rw [ite_eq_right (by omega)]
    linarith
  · have h1 := hF.callD2 k hk i (by omega) hiK (Nat.odd_iff.2 hi)
    unfold X2 U2 callH
    rw [ite_eq_right (by omega)]
    linarith
  · have h1 := hF.last2 k hk (Nat.odd_iff.2 h)
    unfold X2 U2
    rw [h1]

/-- The first player's total on the deck. -/
lemma deck1 {k : ℕ} (hk : k < n) (p : Plan1 K) :
    (game K s).tot1 wD n (pureS (strat2F K Y C T)) p k =
      dv s (U1 K n s Y C T k) (X1 K n s Y C T k) (plan2N K Y C T k) (p.1.1.val, p.1.2) := by
  rw [HandGame.tot1_wD _ _ _ _ hk, sum_pureS (strat2F K Y C T) k fun q => (game K s).fold p q]
  have hq : plan2N K Y C T k = ((strat2F K Y C T k).1.1.val, (strat2F K Y C T k).1.2) :=
    (strat2_val K Y C T k).symm
  unfold dv
  rw [hq]
  have hf : (game K s).fold p (strat2F K Y C T k) =
      foldN s p.1.1.val p.1.2 (strat2F K Y C T k).1.1.val (strat2F K Y C T k).1.2 := rfl
  rw [hf]
  congr 1
  have hp := toPlan1_val p
  simp only
  split_ifs with hc
  · unfold X1
    rw [hc] at hp
    rw [hp]
  · have hc' : p.1.2 = false := by simpa using hc
    have h0 : p.1.1.val ≠ 0 := fun h0 => hc (p.2.2 h0)
    unfold U1
    rw [hc'] at hp
    rw [ite_eq_right h0, hp]

/-- The second player's total on the deck. -/
lemma deck2 (hK : 1 ≤ K) {k : ℕ} (hk : k < n) (q : Plan2 K) :
    -(game K s).tot2 wD n (pureS (strat1F K A Y C T)) q k =
      dv s (U2 K n s A Y C T k) (X2 K n s A Y C T k) (plan1N K A Y C T k)
        (q.1.1.val, q.1.2) := by
  rw [HandGame.tot2_wD _ _ _ _ hk, sum_pureS (strat1F K A Y C T) k fun p => (game K s).fold p q]
  have hp : plan1N K A Y C T k = ((strat1F K A Y C T k).1.1.val, (strat1F K A Y C T k).1.2) :=
    (strat1_val hK A Y C T k).symm
  unfold dv
  rw [hp]
  have hf : (game K s).fold (strat1F K A Y C T k) q =
      foldN s (strat1F K A Y C T k).1.1.val (strat1F K A Y C T k).1.2 q.1.1.val q.1.2 := rfl
  have hne : (strat1F K A Y C T k).1.1.val ≠ q.1.1.val := by
    intro h
    have h1 := Nat.even_iff.1 (strat1F K A Y C T k).2.1
    have h2 := Nat.odd_iff.1 q.2
    omega
  rw [hf, foldN_swap hne]
  have hq := toPlan2_val q
  simp only
  split_ifs with hc
  · unfold X2
    rw [hc] at hq
    rw [hq]; ring
  · have hc' : q.1.2 = false := by simpa using hc
    unfold U2
    rw [hc'] at hq
    rw [hq]; ring

/-- **The comparison hand by hand.** The totals with replacement of the plans of both players
satisfy the formulas, and the strategies form an equilibrium on the deck if and only if the plans of
both players are best with every hand. -/
lemma exists_vals (hs : Stakes K s) (hF : FiniteFormulas K n s A Y C T) :
    ∃ U X : ℕ → ℕ → ℕ → ℝ, AllVals K n s A Y C T U X ∧
      ((game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
        AllBest K n s A Y C T U X) := by
  refine ⟨fun π k => if π = 0 then U1 K n s Y C T k else U2 K n s A Y C T k,
    fun π k => if π = 0 then X1 K n s Y C T k else X2 K n s A Y C T k,
    fun π hπ k hk => ?_, ?_⟩
  · obtain rfl | rfl : π = 0 ∨ π = 1 := by omega
    · simpa using vals1 hs hF hk
    · simpa using vals2 hF hk
  · have e0 : ∀ k, planN K A Y C T 0 k = plan1N K A Y C T k := fun k => by simp [planN]
    have e1 : ∀ k, planN K A Y C T 1 k = plan2N K Y C T k := fun k => by simp [planN]
    have v1 : ∀ k, ((strat1F K A Y C T k).1.1.val, (strat1F K A Y C T k).1.2) =
        plan1N K A Y C T k := fun k => strat1_val hs.one_le A Y C T k
    have v2 : ∀ k, ((strat2F K Y C T k).1.1.val, (strat2F K Y C T k).1.2) =
        plan2N K Y C T k := fun k => strat2_val K Y C T k
    rw [HandGame.isEqW_pure_iff]
    constructor
    · rintro ⟨h1, h2⟩ π hπ k hk
      obtain rfl | rfl : π = 0 ∨ π = 1 := by omega
      · simp only [ite_true, e0, e1, Nat.sub_zero]
        intro i c hi hiK h0
        have h := h1 k hk (toPlan1 K (i, c))
        rw [deck1 hk, deck1 hk, toPlan1_fst ⟨hiK, Nat.even_iff.2 hi, h0⟩, v1] at h
        exact h
      · simp only [one_ne_zero, ite_false, e0, e1, Nat.sub_self]
        intro i c hi hiK h0
        have h := neg_le_neg (h2 k hk (toPlan2 K (i, c)))
        rw [deck2 hs.one_le hk, deck2 hs.one_le hk, toPlan2_fst ⟨hiK, Nat.odd_iff.2 hi⟩, v2] at h
        exact h
    · intro h
      refine ⟨fun k hk p => ?_, fun k hk q => ?_⟩
      · have h1 := h 0 (by omega) k hk
        simp only [ite_true, e0, e1, Nat.sub_zero] at h1
        have h2 := h1 p.1.1.val p.1.2 (Nat.even_iff.1 p.2.1) p.1.1.isLt p.2.2
        rw [deck1 hk, deck1 hk, v1]
        exact h2
      · have h1 := h 1 (by omega) k hk
        simp only [one_ne_zero, ite_false, e0, e1, Nat.sub_self] at h1
        have h2 := h1 q.1.1.val q.1.2 (Nat.odd_iff.1 q.2) q.1.1.isLt (fun h0 => by
          have := Nat.odd_iff.1 q.2; omega)
        rw [← neg_le_neg_iff, deck2 hs.one_le hk, deck2 hs.one_le hk, v2]
        exact h2

/-! ### Necessity -/

/-- With a hand above the bluffs of the `ℓ`th bet and below its bets for value, calling gains a
constant. -/
lemma callH_const (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) {z : ℝ}
    (hz : (Lo A T ℓ : ℝ) ≤ z) (hz' : z ≤ T ℓ) :
    callH n s A Y C T ℓ z = sig s ℓ * bF A Y C ℓ - d s ℓ * vF n T ℓ := by
  unfold callH callG
  rw [ite_eq_right (by omega), bluffsAbove_zero ho h1 (by omega) hz, max_eq_left (by linarith)]
  ring

/-- With a hand below the calls of the next bet, betting and folding gains a constant. -/
lemma betH_const {ℓ : ℕ} (h1 : 1 ≤ ℓ) {z : ℝ} (hz : z ≤ C (ℓ + 1)) :
    betH n s A Y C T ℓ z = sig s (ℓ + 1) * fF A Y C T (ℓ + 1) -
      (s (ℓ + 1) - s (ℓ - 1)) * (bF A Y C ℓ + vF n T ℓ) := by
  unfold betH betG
  have := min_le_left z (T (ℓ + 2) : ℝ)
  rw [ite_eq_right (by omega), max_eq_left (by linarith)]
  ring

/-- The equations are necessary: with a hand of the level `ℓ ≤ K` the other player calls the
`(ℓ - 1)`th bet (checks if `ℓ = 1`), so that the fold payments do not distinguish folding, bluffing
and calling, and each of these is the plan of some hand of this level. -/
lemma eqs_of_best (hs : Stakes K s) (ho : Order K n A Y C T) {U X : ℕ → ℕ → ℕ → ℝ}
    (hV : AllVals K n s A Y C T U X) (hB : AllBest K n s A Y C T U X) : Eqs K n s A Y C T := by
  have hK := hs.one_le
  -- the hands of the level `ℓ` of the player who faces the `ℓ`th bet
  have hB' : ∀ ℓ k, 1 ≤ ℓ → ℓ ≤ K → Lo A T ℓ ≤ k → k < T ℓ →
      Vals K n s A Y C T (ℓ % 2) ((k : ℝ) + 1 / 2) (U (ℓ % 2) k) (X (ℓ % 2) k) ∧
      Best K s (ℓ % 2) (U (ℓ % 2) k) (X (ℓ % 2) k) (ℓ - 1, true)
        (planN K A Y C T (ℓ % 2) k) := by
    intro ℓ k h1 h2 h3 h4
    have hkn : k < n := h4.trans_le (T_le_n ho h1 (by omega))
    refine ⟨hV _ (Nat.mod_lt _ (by omega)) k hkn, ?_⟩
    have h := hB (ℓ % 2) (Nat.mod_lt _ (by omega)) k hkn
    rw [show 1 - ℓ % 2 = (ℓ - 1) % 2 by omega, planN_caller ho hK h1 (by omega) h3 h4] at h
    exact h
  refine ⟨fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
  · have hLo := Lo_lt_Y ho h1 h2
    have hYC := Y_le_C ho h1 h2
    have hCT := ho.C_lt ℓ h1 h2
    have hTT := T_lt_T ho h1 h2
    have hLoT : (Lo A T ℓ : ℝ) + 1 ≤ T ℓ := by exact_mod_cast Lo_lt_T ho h1 h2
    have hLoC : (Lo A T ℓ : ℝ) ≤ C ℓ := by exact_mod_cast (by omega : Lo A T ℓ ≤ C ℓ)
    have hCT' : (C ℓ : ℝ) + 1 ≤ T ℓ := by exact_mod_cast hCT
    -- a hand that folds
    obtain ⟨v1, b1⟩ := hB' ℓ (Lo A T ℓ) h1 h2 le_rfl (by omega)
    rw [planN_runner_fold ho hK h1 h2 le_rfl hLo] at b1
    have i1 := b1 ℓ true rfl (by omega) (fun _ => rfl)
    unfold dv at i1
    simp only [ite_true, Bool.false_eq_true, ite_false] at i1
    rw [foldN_call_right (by omega), foldN_call_right (by omega), v1.call ℓ rfl h2,
      callH_const ho h1 h2 (by linarith) (by linarith)] at i1
    -- a hand that calls
    obtain ⟨v2, b2⟩ := hB' ℓ (C ℓ) h1 h2 (by omega) hCT
    rw [planN_runner_call ho hK h1 h2 le_rfl (by omega)] at b2
    have i2 := b2 ℓ false rfl (by omega) (fun h => by omega)
    unfold dv at i2
    simp only [ite_true, Bool.false_eq_true, ite_false] at i2
    rw [foldN_call_right (by omega), foldN_call_right (by omega), v2.call ℓ rfl h2,
      callH_const ho h1 h2 (by linarith) (by linarith)] at i2
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hmK : m < K := by omega
    have hLo := Lo_lt_Y ho hm hmK.le
    have hYC := ho.Y_lt m hm hmK
    have hCT := ho.C_lt m hm hmK.le
    have hTC := T_lt_C ho hm hmK
    have hLoC : (Lo A T m : ℝ) + 1 ≤ C (m + 1) := by
      exact_mod_cast (by omega : Lo A T m + 1 ≤ C (m + 1))
    have hYC' : (Y (m + 1) : ℝ) + 1 ≤ C (m + 1) := by
      exact_mod_cast (by omega : Y (m + 1) + 1 ≤ C (m + 1))
    -- a hand that folds
    obtain ⟨v1, b1⟩ := hB' m (Lo A T m) hm hmK.le le_rfl (by omega)
    rw [planN_runner_fold ho hK hm hmK.le le_rfl hLo] at b1
    have i1 := b1 (m + 2) false (by omega) (by omega) (fun h => by omega)
    unfold dv at i1
    simp only [Bool.false_eq_true, ite_false] at i1
    rw [foldN_call_right (by omega), foldN_call_right (by omega), v1.bet m rfl hmK,
      betH_const hm (by linarith)] at i1
    -- a hand that bluffs
    obtain ⟨v2, b2⟩ := hB' m (Y (m + 1)) hm hmK.le (by omega) (by omega)
    rw [planN_runner_bluff ho hK hm hmK le_rfl hYC] at b2
    have i2 := b2 m false rfl (by omega) (fun h => by omega)
    unfold dv at i2
    simp only [Bool.false_eq_true, ite_false] at i2
    rw [foldN_call_right (by omega), foldN_call_right (by omega), v2.bet m rfl hmK,
      betH_const hm (by linarith)] at i2
    rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega]
    linarith

/-- The inequalities `|T_ℓ - ζ_ℓ| ≤ 1/2` are necessary: at the hands `T_ℓ - 1` and `T_ℓ` the other
player calls the `ℓ`th bet, so that the fold payments do not distinguish calling the `(ℓ - 1)`th bet
and making the `ℓ`th. -/
lemma zeta_of_best (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T)
    {U X : ℕ → ℕ → ℕ → ℝ} (hV : AllVals K n s A Y C T U X) (hB : AllBest K n s A Y C T U X)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : |(T ℓ : ℝ) - zeta n s Y C T ℓ| ≤ 1 / 2 := by
  have hK := hs.one_le
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hLo := Lo_lt_Y ho h1 h2
  have hYC := Y_le_C ho h1 h2
  have hCT := ho.C_lt (m + 1) h1 h2
  have hTT := T_lt_T ho h1 h2
  have hTT' : (T (m + 1) : ℝ) + 1 ≤ T (m + 2) := by exact_mod_cast hTT
  have hCT' : (C (m + 1) : ℝ) + 1 ≤ T (m + 1) := by exact_mod_cast hCT
  have hTn : T (m + 1) < n := hTT.trans_le (T_le_n ho (by omega) (by omega))
  have hTm : 1 ≤ m → (T m : ℝ) + 1 ≤ T (m + 1) := fun h => by
    exact_mod_cast T_lt_T ho h (by omega)
  -- the difference of the two plans at a hand `z` with `C_ℓ ≤ z ≤ T_{ℓ+1}`
  have hdζ := d_mul_zeta_succ (n := n) (Y := Y) (C := C) (T := T) hs (m := m) h2
  have hd := hs.d_pos (ℓ := m + 1) h1 h2
  have hdd := d_succ (s := s) m
  have key : ∀ z : ℝ, (C (m + 1) : ℝ) ≤ z → z ≤ T (m + 2) → (1 ≤ m → (T m : ℝ) ≤ z) →
      callH n s A Y C T m z - betH n s A Y C T m z =
        2 * d s (m + 1) * (zeta n s Y C T (m + 1) - z) := by
    intro z hz1 hz2 hz3
    rw [callH_pos hs ho he (by omega) hz3, betH_eq he (by omega), min_eq_left hz2,
      max_eq_right (by linarith)]
    have : 2 * d s (m + 1) * (zeta n s Y C T (m + 1) - z) =
        2 * (d s (m + 1) * zeta n s Y C T (m + 1)) - 2 * d s (m + 1) * z := by ring
    rw [this, hdζ, hdd]; ring
  rw [abs_le]
  constructor
  swap
  · -- the hand `T_ℓ - 1`, with which the player calls the `(ℓ - 1)`th bet
    have hk : T (m + 1) - 1 < n := by omega
    have hkR : ((T (m + 1) - 1 : ℕ) : ℝ) = T (m + 1) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have v := hV (m % 2) (Nat.mod_lt _ (by omega)) _ hk
    have b := hB (m % 2) (Nat.mod_lt _ (by omega)) _ hk
    have p1 := planN_caller ho hK (ℓ := m + 1) (k := T (m + 1) - 1) h1 (by omega) (by omega)
      (by omega)
    have p2 := planN_runner_call ho hK (ℓ := m + 1) (k := T (m + 1) - 1) h1 h2 (by omega)
      (by omega)
    simp only [Nat.add_sub_cancel] at p1
    rw [show 1 - m % 2 = (m + 1) % 2 by omega, p1, p2] at b
    have i := b (m + 2) false (by omega) (by omega) (fun h => by omega)
    unfold dv at i
    simp only [ite_true, Bool.false_eq_true, ite_false] at i
    rw [foldN_call_right (by omega), foldN_call_left (by omega), v.bet m rfl (by omega),
      v.call m rfl (by omega), hkR] at i
    have e := key ((T (m + 1) : ℝ) - 1 + 1 / 2) (by linarith) (by linarith)
      (fun h => by have := hTm h; linarith)
    have h3 : 0 ≤ 2 * d s (m + 1) *
        (zeta n s Y C T (m + 1) - ((T (m + 1) : ℝ) - 1 + 1 / 2)) := by
      linarith
    have h4 : 0 ≤ zeta n s Y C T (m + 1) - ((T (m + 1) : ℝ) - 1 + 1 / 2) :=
      nonneg_of_mul_nonneg_right h3 (by linarith)
    linarith
  · -- the hand `T_ℓ`, with which the player makes the `ℓ`th bet
    have v := hV (m % 2) (Nat.mod_lt _ (by omega)) _ hTn
    have b := hB (m % 2) (Nat.mod_lt _ (by omega)) _ hTn
    have hLo2 : Lo A T (m + 2) = T (m + 1) := by
      rw [show m + 2 = m + 1 + 1 from rfl, Lo_succ (by omega)]
    have p1 := planN_caller ho hK (ℓ := m + 2) (k := T (m + 1)) (by omega) (by omega) hLo2.le hTT
    have p2 : planN K A Y C T (m % 2) (T (m + 1)) = (m + 2, false) := by
      rcases (by omega : m + 2 ≤ K ∨ m + 1 = K) with h | h
      · have h5 := Lo_lt_Y ho (ℓ := m + 2) (by omega) h
        rw [hLo2] at h5
        rw [show m % 2 = (m + 2) % 2 by omega]
        exact planN_runner_fold ho hK (by omega) h hLo2.le h5
      · have h5 := planN_runner_last (A := A) (Y := Y) (C := C) ho hK (k := T (m + 1)) (by rw [h])
        rw [← h] at h5 ⊢
        rw [show m % 2 = (m + 1 + 1) % 2 by omega]
        exact h5
    rw [show m + 2 - 1 = m + 1 by omega] at p1
    rw [show 1 - m % 2 = (m + 1) % 2 by omega, p1, p2] at b
    have i := b m true rfl (by omega) (fun _ => rfl)
    unfold dv at i
    simp only [ite_true, Bool.false_eq_true, ite_false] at i
    rw [foldN_call_left (by omega), foldN_call_right (by omega), v.bet m rfl (by omega),
      v.call m rfl (by omega)] at i
    have e := key ((T (m + 1) : ℝ) + 1 / 2) (by linarith) (by linarith)
      (fun h => by have := hTm h; linarith)
    have h3 : 0 ≤ 2 * d s (m + 1) * ((T (m + 1) : ℝ) + 1 / 2 - zeta n s Y C T (m + 1)) := by
      linarith
    have h4 : 0 ≤ (T (m + 1) : ℝ) + 1 / 2 - zeta n s Y C T (m + 1) :=
      nonneg_of_mul_nonneg_right h3 (by linarith)
    linarith

/-- The first player bluffs with some hands: the equation for the first bet gives
`σ_1 A = d_1 v_1 > 0`. -/
lemma A_pos (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) : 1 ≤ A := by
  have hK := hs.one_le
  by_contra h0
  have hA : A = 0 := by omega
  have h1 := he.eq1 1 le_rfl hK
  have hb : bF A Y C 1 = 0 := by unfold bF; rw [ite_eq_left rfl, hA]; simp
  have hv : 0 < vF n T 1 := by
    unfold vF
    have h2 := T_lt_T ho le_rfl hK
    have h3 := T_le_n ho (ℓ := 1 + 1) (by omega) (by omega)
    have : (T 1 : ℝ) < n := by exact_mod_cast h2.trans_le h3
    linarith
  rw [hb, mul_zero] at h1
  have := mul_pos (hs.d_pos le_rfl hK) hv
  linarith

/-- The inequalities `A ≤ T_0 ≤ A + 1` are necessary: with the hands `A - 1` and `A` the second
player folds to the first bet, so that on the deck the first player's bluff gains `1` less than with
replacement, compared with the check. -/
lemma T0_of_best (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T)
    {U X : ℕ → ℕ → ℕ → ℝ} (hV : AllVals K n s A Y C T U X) (hB : AllBest K n s A Y C T U X) :
    (A : ℝ) ≤ T0 n s Y ∧ T0 n s Y ≤ A + 1 := by
  have hK := hs.one_le
  have hA1 := A_pos hs ho he
  have hAY := ho.A_lt
  have hYC : Y 2 ≤ C 1 := Y_le_C ho le_rfl hK
  have hCT := ho.C_lt 1 le_rfl hK
  have hAn : A < n := (A_lt_T ho hK le_rfl (by omega)).trans_le (T_le_n ho le_rfl (by omega))
  have hAC : (A : ℝ) + 1 ≤ C 1 := by exact_mod_cast (by omega : A + 1 ≤ C 1)
  -- below `C 1`, bluffing gains `2 (T_0 - z)` more than checking
  have key : ∀ z : ℝ, z ≤ C 1 →
      callH n s A Y C T 0 z = 2 * (z - T0 n s Y) ∧ betH n s A Y C T 0 z = 0 :=
    fun z hz => ⟨by unfold callH; rw [ite_eq_left rfl], betH_zero he (by omega) hz⟩
  constructor
  · have hkR : ((A - 1 : ℕ) : ℝ) = A - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have v := hV 0 (by omega) (A - 1) (by omega)
    have b := hB 0 (by omega) (A - 1) (by omega)
    rw [show 1 - 0 = 1 from rfl, planN_zero_of_lt (by omega : A - 1 < A),
      planN_one_of_lt (by omega)] at b
    have i := b 0 true rfl (by omega) (fun _ => rfl)
    unfold dv at i
    simp only [ite_true, Bool.false_eq_true, ite_false] at i
    obtain ⟨e1, e2⟩ := key (((A - 1 : ℕ) : ℝ) + 1 / 2) (by rw [hkR]; linarith)
    have h2 := v.bet 0 rfl (by omega)
    rw [foldN_call_left (by omega), foldN_fold_right (by omega), v.call 0 rfl (by omega), e1] at i
    rw [e2, zero_add] at h2
    rw [h2, Nat.sub_self, hs.zero, hkR] at i
    linarith
  · have v := hV 0 (by omega) A hAn
    have b := hB 0 (by omega) A hAn
    rw [show 1 - 0 = 1 from rfl, planN_zero_of_lt_T le_rfl (by omega),
      planN_one_of_lt (by omega)] at b
    have i := b 2 false rfl (by omega) (fun h => by omega)
    unfold dv at i
    simp only [ite_true, Bool.false_eq_true, ite_false] at i
    obtain ⟨e1, e2⟩ := key ((A : ℝ) + 1 / 2) (by linarith)
    have h2 := v.bet 0 rfl (by omega)
    rw [foldN_call_left (by omega), foldN_fold_right (by omega), v.call 0 rfl (by omega), e1] at i
    rw [e2, zero_add] at h2
    rw [h2, Nat.sub_self, hs.zero] at i
    linarith

end DeckAux

end VNOpen.Raise
