import KuhnLean.VNOpen.RaiseGainDefs

/-!
# Alternating bids with any number of raises: proofs of the formulas for the gains

Two statements used in the part "Best replies" of the proof of the theorem `oq:thm:raise` on
alternating bids with any number of raises (paper *Solutions to twenty-eight problems on von Neumann
poker*). The statements themselves are the structures `GainFormulas` and `WeightFormulas` of
`RaiseGainDefs`.

* `gain_formulas`: the differences between the gains of neighbouring plans, for hands in `[0, 1]`
  and against any strategy of the other player, as integrals of that player's bets and calls. This
  needs only `1 ≤ K` and holds for arbitrary real numbers `s`.
* `weight_formulas`: with which hands the strategies of the theorem bet and call.

The first is an identity hand by hand: for each plan `(j, e)` of the other player the difference
between the payments of two neighbouring plans depends only on whether `j < ℓ`, `j = ℓ + 1` or
`j > ℓ + 2` (`payN_call1`, `payN_call2`, `payN_bet1`, `payN_bet2`, `payN_first`). The second follows
from a description of `resp`, the rule of a player who faces the `ℓ`th bet, for cut points in the
order `Cuts` (`lt_resp_iff`, `resp_call_iff`), which is the order of the cut points of the theorem
(`cuts`).
-/

open Finset MeasureTheory

noncomputable section

namespace VNOpen.Raise

namespace GainAux

/-! ### Differences of gains -/

section gains

variable {K : ℕ} {s : ℕ → ℝ}

/-- The payment when the plans `(i, c)` and `(j, e)` meet and the comparison of the hands has the
sign `r`. -/
def payN (s : ℕ → ℝ) (i : ℕ) (c : Bool) (j : ℕ) (e : Bool) (r : ℝ) : ℝ :=
  foldN s i c j e + stakeN s i c j e * r

lemma toPlan1_val {i : ℕ} {c : Bool} (h1 : i < K + 2) (h2 : Even i) (h3 : i = 0 → c = true) :
    (toPlan1 K (i, c)).1.1.val = i ∧ (toPlan1 K (i, c)).1.2 = c := by
  unfold toPlan1
  rw [dite_eq_left ⟨h1, h2, h3⟩]
  exact ⟨rfl, rfl⟩

lemma toPlan2_val {j : ℕ} {e : Bool} (h1 : j < K + 2) (h2 : Odd j) :
    (toPlan2 K (j, e)).1.1.val = j ∧ (toPlan2 K (j, e)).1.2 = e := by
  unfold toPlan2
  rw [dite_eq_left ⟨h1, h2⟩]
  exact ⟨rfl, rfl⟩

lemma pay1 {i : ℕ} {c : Bool} (h1 : i < K + 2) (h2 : Even i) (h3 : i = 0 → c = true) (q : Plan2 K)
    (x y : ℝ) :
    (game K s).pay (toPlan1 K (i, c)) q x y = payN s i c q.1.1 q.1.2 (sg x y) := by
  obtain ⟨e1, e2⟩ := toPlan1_val h1 h2 h3
  unfold HandGame.pay game payN
  simp only [e1, e2]

lemma pay2 {j : ℕ} {e : Bool} (h1 : j < K + 2) (h2 : Odd j) (p : Plan1 K) (x y : ℝ) :
    (game K s).pay p (toPlan2 K (j, e)) x y = payN s p.1.1 p.1.2 j e (sg x y) := by
  obtain ⟨e1, e2⟩ := toPlan2_val (e := e) h1 h2
  unfold HandGame.pay game payN
  simp only [e1, e2]

lemma intervalIntegrable1 {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) (p : Plan1 K) (x : ℝ) :
    IntervalIntegrable (fun y => ∑ q, η y q * (game K s).pay p q x y) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact HandGame.integrable_slice1 (game K s) hη p x

lemma intervalIntegrable2 {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) (q : Plan2 K) (y : ℝ) :
    IntervalIntegrable (fun x => ∑ p, ξ x p * (game K s).pay p q x y) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact HandGame.integrable_slice2 (game K s) hξ q y

/-- The difference of two gains of the first player is the integral of `f` if this holds hand by
hand. -/
lemma gain1_sub {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) (p p' : Plan1 K) (x : ℝ) (f : ℝ → ℝ)
    (h : ∀ y, ∑ q, η y q * ((game K s).pay p q x y - (game K s).pay p' q x y) = f y) :
    (game K s).gain1 η p x - (game K s).gain1 η p' x = ∫ y in (0 : ℝ)..1, f y := by
  unfold HandGame.gain1
  rw [← intervalIntegral.integral_sub (intervalIntegrable1 hη p x) (intervalIntegrable1 hη p' x)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← h y, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by ring

/-- The difference of two gains against the second player is the integral of `f` if this holds hand
by hand. -/
lemma gain2_sub {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) (q q' : Plan2 K) (y : ℝ) (f : ℝ → ℝ)
    (h : ∀ x, ∑ p, ξ x p * ((game K s).pay p q x y - (game K s).pay p q' x y) = f x) :
    (game K s).gain2 ξ q y - (game K s).gain2 ξ q' y = ∫ x in (0 : ℝ)..1, f x := by
  unfold HandGame.gain2
  rw [← intervalIntegral.integral_sub (intervalIntegrable2 hξ q y) (intervalIntegrable2 hξ q' y)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← h x, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by ring

/-- `1` if the statement holds and `0` otherwise. -/
def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma bet1_eq (ξ : ℝ → Plan1 K → ℝ) (ℓ : ℕ) (x : ℝ) :
    bet1 ξ ℓ x = ∑ p, ξ x p * ind (ℓ < p.1.1.val) := by
  unfold bet1 ind
  exact sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]

lemma call1_eq (ξ : ℝ → Plan1 K → ℝ) (ℓ : ℕ) (x : ℝ) :
    call1 ξ ℓ x = ∑ p, ξ x p * ind (p.1.1.val = ℓ ∧ p.1.2 = true) := by
  unfold call1 ind
  exact sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]

lemma bet2_eq (η : ℝ → Plan2 K → ℝ) (ℓ : ℕ) (y : ℝ) :
    bet2 η ℓ y = ∑ q, η y q * ind (ℓ < q.1.1.val) := by
  unfold bet2 ind
  exact sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]

lemma call2_eq (η : ℝ → Plan2 K → ℝ) (ℓ : ℕ) (y : ℝ) :
    call2 η ℓ y = ∑ q, η y q * ind (q.1.1.val = ℓ ∧ q.1.2 = true) := by
  unfold call2 ind
  exact sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]

/-! The payments of neighbouring plans, for each plan of the other player. -/

/-- Calling the `ℓ`th bet against folding, for the first player. -/
lemma payN_call1 (s : ℕ → ℝ) (ℓ j : ℕ) (e : Bool) (r : ℝ) :
    payN s ℓ true j e r - payN s ℓ false j e r = ind (ℓ < j) * (s ℓ * r + s (ℓ - 1)) := by
  unfold payN foldN stakeN ind
  by_cases h : ℓ < j
  · simp [h]
  · simp [h]

/-- Calling the `ℓ`th bet against folding, for the second player. -/
lemma payN_call2 (s : ℕ → ℝ) (ℓ i : ℕ) (c : Bool) (r : ℝ) (h0 : i ≠ ℓ) :
    payN s i c ℓ false r - payN s i c ℓ true r = ind (ℓ < i) * (s ℓ * -r + s (ℓ - 1)) := by
  unfold payN foldN stakeN ind
  by_cases h : ℓ < i
  · have h1 : ¬ i < ℓ := by omega
    simp [h, h1]; ring
  · have h1 : i < ℓ := by omega
    simp [h, h1]

/-- The `(ℓ+1)`th bet and a fold to the next one against a fold, for the first player. -/
lemma payN_bet1 (s : ℕ → ℝ) (ℓ j : ℕ) (e : Bool) (r : ℝ) (h0 : j ≠ ℓ) (h2 : j ≠ ℓ + 2) :
    payN s (ℓ + 2) false j e r - payN s ℓ false j e r =
      (ind (ℓ < j) - ind (j = ℓ + 1 ∧ e = true) - ind (ℓ + 2 < j)) * (s ℓ + s (ℓ - 1)) +
        ind (j = ℓ + 1 ∧ e = true) * (s (ℓ + 1) * r + s (ℓ - 1)) -
        ind (ℓ + 2 < j) * (s (ℓ + 1) - s (ℓ - 1)) := by
  unfold payN foldN stakeN ind
  obtain h | rfl | h : j < ℓ ∨ j = ℓ + 1 ∨ ℓ + 2 < j := by omega
  · have a1 : ¬ ℓ < j := by omega
    have a2 : ¬ ℓ + 2 < j := by omega
    have a3 : ¬ j = ℓ + 1 := by omega
    simp [a1, a2, a3]
  · cases e <;> simp
  · have a1 : ℓ < j := by omega
    have a3 : ¬ j = ℓ + 1 := by omega
    simp [a1, h, a3]; ring

/-- The `(ℓ+1)`th bet and a fold to the next one against a fold, for the second player. -/
lemma payN_bet2 (s : ℕ → ℝ) (ℓ i : ℕ) (c : Bool) (r : ℝ) (h0 : i ≠ ℓ) (h2 : i ≠ ℓ + 2) :
    payN s i c ℓ false r - payN s i c (ℓ + 2) false r =
      (ind (ℓ < i) - ind (i = ℓ + 1 ∧ c = true) - ind (ℓ + 2 < i)) * (s ℓ + s (ℓ - 1)) +
        ind (i = ℓ + 1 ∧ c = true) * (s (ℓ + 1) * -r + s (ℓ - 1)) -
        ind (ℓ + 2 < i) * (s (ℓ + 1) - s (ℓ - 1)) := by
  unfold payN foldN stakeN ind
  obtain h | rfl | h : i < ℓ ∨ i = ℓ + 1 ∨ ℓ + 2 < i := by omega
  · have a1 : ¬ ℓ < i := by omega
    have a2 : ¬ ℓ + 2 < i := by omega
    have a3 : ¬ i = ℓ + 1 := by omega
    have a4 : i < ℓ + 2 := by omega
    simp [h, a1, a2, a3, a4]
  · cases c <;> simp <;> ring
  · have a1 : ℓ < i := by omega
    have a3 : ¬ i = ℓ + 1 := by omega
    have a4 : ¬ i < ℓ := by omega
    have a5 : ¬ i < ℓ + 2 := by omega
    simp [a1, h, a3, a4, a5]

/-- The first bet and a fold to the second. -/
lemma payN_first (s : ℕ → ℝ) (j : ℕ) (e : Bool) (r : ℝ) (h0 : j ≠ 0) (h2 : j ≠ 2) :
    payN s 2 false j e r =
      (1 - ind (j = 1 ∧ e = true) - ind (2 < j)) * s 0 + ind (j = 1 ∧ e = true) * (s 1 * r) -
        ind (2 < j) * s 1 := by
  unfold payN foldN stakeN ind
  obtain rfl | h : j = 1 ∨ 2 < j := by omega
  · cases e <;> simp
  · have a1 : ¬ j = 1 := by omega
    simp [h, a1]

/-- A sum of the form that occurs in the formulas. -/
lemma sum_form {Q : Type*} [Fintype Q] (w u v1 v2 : Q → ℝ) (A B C : ℝ) :
    ∑ q, w q * ((u q - v1 q - v2 q) * A + v1 q * B - v2 q * C) =
      (∑ q, w q * u q - ∑ q, w q * v1 q - ∑ q, w q * v2 q) * A + (∑ q, w q * v1 q) * B -
        (∑ q, w q * v2 q) * C := by
  simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

end gains

/-! ### What a player does who faces a bet -/

section resp

variable {α : Type*} [LinearOrder α] {K : ℕ} {Y C T : ℕ → α} {z : α}

/-- The order of the cut points that the description of `resp` uses; the convention for facing the
last bet is `Y (K + 1) = C K`. -/
structure Cuts (K : ℕ) (Y C T : ℕ → α) : Prop where
  T_le : ∀ i j, 1 ≤ i → i ≤ j → j ≤ K + 1 → T i ≤ T j
  T_lt : ∀ m, 1 ≤ m → m < K → T m < Y (m + 2)
  Y_le : ∀ m, 1 ≤ m → m ≤ K → Y (m + 1) ≤ C m
  Y_last : Y (K + 1) = C K
  C_lt : ∀ m, 1 ≤ m → m ≤ K → C m < T m

namespace Cuts

lemma T_lt_Y (h : Cuts K Y C T) {i m : ℕ} (h1 : 1 ≤ i) (h2 : i < m) (h3 : m ≤ K) :
    T i < Y (m + 1) := by
  have e1 := h.T_le i (m - 1) h1 (by omega) (by omega)
  have e2 := h.T_lt (m - 1) (by omega) (by omega)
  rw [show m - 1 + 2 = m + 1 by omega] at e2
  exact e1.trans_lt e2

lemma C_lt' (h : Cuts K Y C T) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ K) : C m < T (m + 1) :=
  (h.C_lt m h1 h2).trans_le (h.T_le m (m + 1) h1 (by omega) (by omega))

end Cuts

/-- The bet at which a player who faces the `ℓ`th bet stops is above the `m`th bet (`m ≥ ℓ` of the
same parity) if and only if the hand bluffs when facing the `m`th bet or bets there for value. -/
lemma lt_resp_iff (h : Cuts K Y C T) (f ℓ : ℕ) (h1 : 1 ≤ ℓ) (hf : K + 2 ≤ ℓ + 2 * f) (m : ℕ)
    (hm1 : ℓ ≤ m) (hm2 : m < K) (hp : m % 2 = ℓ % 2) :
    m < (resp K Y C T f ℓ z).1 ↔ (Y (m + 1) ≤ z ∧ z < C m) ∨ T (m + 1) ≤ z := by
  induction f generalizing ℓ with
  | zero => omega
  | succ f ih =>
    have hT := h.T_le (ℓ + 1) (m + 1) (by omega) (by omega) (by omega)
    unfold resp
    split_ifs with a1 a2 a3 a4
    · omega
    · -- a fold
      refine iff_of_false (by simp only; omega) ?_
      have b1 : z < T (ℓ + 1) :=
        a2.trans_le ((h.Y_le ℓ h1 (by omega)).trans (h.C_lt' h1 (by omega)).le)
      rintro (⟨c1, -⟩ | c1)
      · rcases hm1.lt_or_eq with e | rfl
        · have b2 := h.T_lt_Y (i := ℓ + 1) (m := m) (by omega) (by omega) (by omega)
          exact absurd (c1.trans_lt b1) (not_lt.2 b2.le)
        · exact absurd a2 (not_lt.2 c1)
      · exact absurd b1 (not_lt.2 (hT.trans c1))
    · -- a bluff
      have b1 : z < T (ℓ + 1) := a3.2.trans (h.C_lt' h1 (by omega))
      rcases hm1.lt_or_eq with e | rfl
      · refine iff_of_false (by simp only; omega) ?_
        have b2 := h.T_lt_Y (i := ℓ + 1) (m := m) (by omega) (by omega) (by omega)
        rintro (⟨c1, -⟩ | c1)
        · exact absurd (c1.trans_lt b1) (not_lt.2 b2.le)
        · exact absurd b1 (not_lt.2 (hT.trans c1))
      · exact iff_of_true (by simp only; omega) (Or.inl ⟨not_lt.1 a2, a3.2⟩)
    · -- a call
      refine iff_of_false (by simp only; omega) ?_
      have b1 : z < T (ℓ + 1) := by
        rcases a4 with a4 | a4
        · omega
        · exact a4
      rintro (⟨c1, c2⟩ | c1)
      · rcases hm1.lt_or_eq with e | rfl
        · have b2 := h.T_lt_Y (i := ℓ + 1) (m := m) (by omega) (by omega) (by omega)
          exact absurd (c1.trans_lt b1) (not_lt.2 b2.le)
        · exact a3 ⟨hm2, c2⟩
      · exact absurd b1 (not_lt.2 (hT.trans c1))
    · -- a bet for value
      rcases hm1.lt_or_eq with e | rfl
      · exact ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega)
      · refine iff_of_true ?_ (Or.inr ?_)
        · have := le_resp K Y C T f (ℓ + 2) z
          omega
        · exact not_lt.1 fun b => a4 (Or.inr b)

/-- A player who faces the `ℓ`th bet reaches and calls the `m`th bet (`m ≥ ℓ` of the same parity) if
and only if the hand is at least `C m` and below `T (m + 1)`. -/
lemma resp_call_iff (h : Cuts K Y C T) (hz : z < T (K + 1)) (f ℓ : ℕ) (h1 : 1 ≤ ℓ)
    (hf : K + 2 ≤ ℓ + 2 * f) (m : ℕ) (hm1 : ℓ ≤ m) (hm2 : m ≤ K) (hp : m % 2 = ℓ % 2) :
    ((resp K Y C T f ℓ z).1 = m ∧ (resp K Y C T f ℓ z).2 = true) ↔ C m ≤ z ∧ z < T (m + 1) := by
  induction f generalizing ℓ with
  | zero => omega
  | succ f ih =>
    -- below `T (ℓ + 1)` only the `ℓ`th bet can be called
    have key : ℓ < m → z < T (ℓ + 1) → ¬ (C m ≤ z ∧ z < T (m + 1)) := by
      rintro e b1 ⟨c1, -⟩
      have b2 := h.T_lt_Y (i := ℓ + 1) (m := m) (by omega) (by omega) hm2
      exact absurd (b1.trans (b2.trans_le (h.Y_le m (by omega) hm2))) (not_lt.2 c1)
    unfold resp
    split_ifs with a1 a2 a3 a4
    · omega
    · -- a fold
      refine iff_of_false (by simp) ?_
      have b1 : z < C ℓ := a2.trans_le (h.Y_le ℓ h1 (by omega))
      rcases hm1.lt_or_eq with e | rfl
      · exact key e (b1.trans (h.C_lt' h1 (by omega)))
      · exact fun c1 => absurd b1 (not_lt.2 c1.1)
    · -- a bluff
      refine iff_of_false (by simp) ?_
      rcases hm1.lt_or_eq with e | rfl
      · exact key e (a3.2.trans (h.C_lt' h1 (by omega)))
      · exact fun c1 => absurd a3.2 (not_lt.2 c1.1)
    · -- a call
      rcases hm1.lt_or_eq with e | rfl
      · refine iff_of_false (by simp only; omega) (key e ?_)
        rcases a4 with a4 | a4
        · omega
        · exact a4
      · refine iff_of_true ⟨rfl, rfl⟩ ⟨?_, ?_⟩
        · rcases hm2.lt_or_eq with e | rfl
          · exact not_lt.1 fun b => a3 ⟨e, b⟩
          · rw [← h.Y_last]; exact not_lt.1 a2
        · rcases a4 with rfl | a4
          · exact hz
          · exact a4
    · -- a bet for value
      rcases hm1.lt_or_eq with e | rfl
      · exact ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega)
      · refine iff_of_false ?_ ?_
        · rintro ⟨c1, -⟩
          have := le_resp K Y C T f (ℓ + 2) z
          omega
        · exact fun c1 => a4 (Or.inr c1.2)

end resp

/-! ### The cut points of the theorem -/

section cutPoints

variable {K : ℕ} {s : ℕ → ℝ}

lemma t_mono (hs : Stakes K s) (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ K + 1) :
    t s K i ≤ t s K j := by
  rcases h2.lt_or_eq with h | rfl
  · unfold t
    linarith [V_anti hs h1 h h3]
  · exact le_rfl

/-- The cut points of the theorem are in the order `Cuts`. -/
lemma cuts (hs : Stakes K s) : Cuts K (y s K) (c s K) (t s K) where
  T_le := t_mono hs
  T_lt m h1 h2 := t_lt_y hs (ℓ := m + 1) (by omega) (by omega)
  Y_le m h1 h2 := by
    have := β_nonneg hs (ℓ := m + 1) (by omega) (by omega)
    unfold y
    simp only [Nat.add_sub_cancel]
    linarith
  Y_last := y_last hs
  C_lt m h1 h2 := c_lt_t hs h1 h2

end cutPoints

/-! ### Bets and calls of pure strategies -/

section pure

variable {K : ℕ}

lemma bet1_pure (f : ℝ → Plan1 K) (ℓ : ℕ) (x : ℝ) :
    bet1 (pureS f) ℓ x = if ℓ < (f x).1.1.val then 1 else 0 := by
  rw [← sum_pureS f x fun p => if ℓ < p.1.1.val then (1 : ℝ) else 0]
  unfold bet1
  exact sum_congr rfl fun p _ => by simp

lemma call1_pure (f : ℝ → Plan1 K) (ℓ : ℕ) (x : ℝ) :
    call1 (pureS f) ℓ x = if (f x).1.1.val = ℓ ∧ (f x).1.2 = true then 1 else 0 := by
  rw [← sum_pureS f x fun p => if p.1.1.val = ℓ ∧ p.1.2 = true then (1 : ℝ) else 0]
  unfold call1
  exact sum_congr rfl fun p _ => by simp

lemma bet2_pure (f : ℝ → Plan2 K) (ℓ : ℕ) (x : ℝ) :
    bet2 (pureS f) ℓ x = if ℓ < (f x).1.1.val then 1 else 0 := by
  rw [← sum_pureS f x fun p => if ℓ < p.1.1.val then (1 : ℝ) else 0]
  unfold bet2
  exact sum_congr rfl fun p _ => by simp

lemma call2_pure (f : ℝ → Plan2 K) (ℓ : ℕ) (x : ℝ) :
    call2 (pureS f) ℓ x = if (f x).1.1.val = ℓ ∧ (f x).1.2 = true then 1 else 0 := by
  rw [← sum_pureS f x fun p => if p.1.1.val = ℓ ∧ p.1.2 = true then (1 : ℝ) else 0]
  unfold call2
  exact sum_congr rfl fun p _ => by simp

end pure

end GainAux

open GainAux

/-- **The formulas for the gains**, for hands in `[0, 1]`: the differences between the gains of
neighbouring plans against any strategy of the other player. -/
theorem gain_formulas {K : ℕ} (hK : 1 ≤ K) (s : ℕ → ℝ) : GainFormulas K s where
  check η hη x hx := by
    have e : ∀ y, ∑ q, η y q * (game K s).pay (toPlan1 K (0, true)) q x y =
        s 0 * ((fun _ => (1 : ℝ)) y * sg x y) := by
      intro y
      have e1 : ∀ q : Plan2 K, (game K s).pay (toPlan1 K (0, true)) q x y = s 0 * sg x y := by
        intro q
        rw [pay1 (by omega) ⟨0, rfl⟩ (fun _ => rfl)]
        obtain ⟨m, hm⟩ := q.2
        have h0 : 0 < q.1.1.val := by omega
        unfold payN foldN stakeN
        rw [ite_eq_left h0, ite_eq_left h0]
        simp
      simp_rw [e1]
      rw [← sum_mul, (hη.2 y).2, one_mul, one_mul]
    unfold HandGame.gain1
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      HandGame.integral_mul_sg' measurable_const (fun _ => by simp) hx]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    ring
  first η hη x _ := by
    unfold HandGame.gain1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e : ∑ q, η y q * (game K s).pay (toPlan1 K (2, false)) q x y =
        (1 - call2 η 1 y - bet2 η 2 y) * s 0 + call2 η 1 y * (s 1 * sg x y) - bet2 η 2 y * s 1 := by
      have h1 : ∑ q, η y q * (1 : ℝ) = 1 := by simp only [mul_one]; exact (hη.2 y).2
      have h2 := sum_form (η y) (fun _ => 1) (fun q => ind (q.1.1.val = 1 ∧ q.1.2 = true))
        (fun q => ind (2 < q.1.1.val)) (s 0) (s 1 * sg x y) (s 1)
      rw [h1] at h2
      rw [call2_eq, bet2_eq, ← h2]
      refine sum_congr rfl fun q _ => ?_
      obtain ⟨m, hm⟩ := q.2
      rw [pay1 (by omega) ⟨1, rfl⟩ (by omega), payN_first s _ _ _ (by omega) (by omega)]
    exact e
  callD1 η hη x _ ℓ h1 h2 hℓ := by
    refine gain1_sub hη _ _ x _ fun y => ?_
    rw [bet2_eq, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [pay1 (by omega) hℓ (by simp), pay1 (by omega) hℓ (by omega), payN_call1, mul_assoc]
  betD1 η hη x _ ℓ h1 h2 hℓ := by
    refine gain1_sub hη _ _ x _ fun y => ?_
    rw [bet2_eq, bet2_eq, call2_eq, ← sum_form]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨m, hm⟩ := q.2
    obtain ⟨k, hk⟩ := hℓ
    rw [pay1 (by omega) ⟨k + 1, by omega⟩ (by omega), pay1 (by omega) ⟨k, hk⟩ (by omega),
      payN_bet1 s ℓ _ _ _ (by omega) (by omega)]
  callD2 ξ hξ y _ ℓ h1 h2 hℓ := by
    refine gain2_sub hξ _ _ y _ fun x => ?_
    rw [bet1_eq, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    have h0 : p.1.1.val ≠ ℓ := by
      obtain ⟨m, hm⟩ := p.2.1
      obtain ⟨k, hk⟩ := hℓ
      omega
    rw [pay2 (by omega) hℓ, pay2 (by omega) hℓ, payN_call2 s ℓ _ _ _ h0, mul_assoc, sg_swap x y]
  betD2 ξ hξ y _ ℓ h1 h2 hℓ := by
    refine gain2_sub hξ _ _ y _ fun x => ?_
    rw [bet1_eq, bet1_eq, call1_eq, ← sum_form]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨m, hm⟩ := p.2.1
    obtain ⟨k, hk⟩ := hℓ
    rw [pay2 (by omega) ⟨k, hk⟩, pay2 (by omega) ⟨k + 1, by omega⟩,
      payN_bet2 s ℓ _ _ _ (by omega) (by omega), sg_swap x y]
  last1 η x hK1 := by
    unfold HandGame.gain1
    refine intervalIntegral.integral_congr fun y _ => ?_
    refine sum_congr rfl fun q _ => ?_
    rw [pay1 (by omega) hK1 (by simp), pay1 (by omega) hK1 (by omega)]
    have h0 : ¬ K + 1 < q.1.1.val := by have := q.1.1.2; omega
    unfold payN foldN stakeN
    simp [h0]
  last2 ξ y hK1 := by
    unfold HandGame.gain2
    refine intervalIntegral.integral_congr fun x _ => ?_
    refine sum_congr rfl fun p _ => ?_
    rw [pay2 (by omega) hK1, pay2 (by omega) hK1]
    have h0 : p.1.1.val < K + 1 := by
      have := p.1.1.2
      obtain ⟨m, hm⟩ := p.2.1
      obtain ⟨k, hk⟩ := hK1
      omega
    unfold payN foldN stakeN
    simp [h0]

/-- **With which hands the strategies of the theorem bet and call.** -/
theorem weight_formulas {K : ℕ} {s : ℕ → ℝ} (hs : Stakes K s) : WeightFormulas K s := by
  have hK := hs.one_le
  have hc := cuts hs
  have hβ : β s K 1 < t s K 1 := β_one_lt_t_one hs
  -- the plans
  have v1 : ∀ x, (strat1C s K x).1.1.val = (plan1N K (β s K 1) (y s K) (c s K) (t s K) x).1 ∧
      (strat1C s K x).1.2 = (plan1N K (β s K 1) (y s K) (c s K) (t s K) x).2 := fun x => by
    rw [← strat1_val hK (β s K 1) (y s K) (c s K) (t s K) x]
    exact ⟨rfl, rfl⟩
  have v2 : ∀ z, (strat2C s K z).1.1.val = (plan2N K (y s K) (c s K) (t s K) z).1 ∧
      (strat2C s K z).1.2 = (plan2N K (y s K) (c s K) (t s K) z).2 := fun z => by
    rw [← strat2_val K (y s K) (c s K) (t s K) z]
    exact ⟨rfl, rfl⟩
  -- below `t 1` there is no later bet and no later call
  have hlow : ∀ x, x < t s K 1 → ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K →
      ¬ ((y s K (ℓ + 1) ≤ x ∧ x < c s K ℓ) ∨ t s K (ℓ + 1) ≤ x) := by
    intro x hx ℓ h1 h2
    have b1 := hc.T_lt_Y (i := 1) (m := ℓ) le_rfl (by omega) h2
    have b2 := t_mono hs 1 (ℓ + 1) le_rfl (by omega) (by omega)
    rintro (⟨c1, -⟩ | c1) <;> linarith
  have hlow' : ∀ x, x < t s K 1 → ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → ¬ (c s K ℓ ≤ x ∧ x < t s K (ℓ + 1)) := by
    intro x hx ℓ h1 h2
    have b1 := hc.T_lt_Y (i := 1) (m := ℓ) le_rfl (by omega) h2
    have b2 := hc.Y_le ℓ (by omega) h2
    rintro ⟨c1, -⟩
    linarith
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x _ ℓ h1 h2 hℓ => ?_, fun x hx ℓ h1 h2 hℓ => ?_,
    fun z _ ℓ h1 h2 hℓ => ?_, fun z hz ℓ h1 h2 hℓ => ?_⟩
  · -- the first bet
    rw [bet1_pure, (v1 x).1]
    refine if_congr ?_ rfl rfl
    unfold plan1N
    split_ifs with a1 a2
    · exact iff_of_true (by simp) (Or.inl a1)
    · refine iff_of_false (by simp) ?_
      rintro (b | b)
      · exact a1 b
      · exact absurd a2 (not_lt.2 b)
    · refine iff_of_true ?_ (Or.inr (not_lt.1 a2))
      have := le_resp K (y s K) (c s K) (t s K) (K + 1) 2 x
      omega
  · -- the check
    rw [call1_pure, (v1 x).1, (v1 x).2]
    refine if_congr ?_ rfl rfl
    unfold plan1N
    split_ifs with a1 a2
    · exact iff_of_false (by simp) fun b => absurd a1 (not_lt.2 b.1)
    · exact iff_of_true ⟨rfl, rfl⟩ ⟨not_lt.1 a1, a2⟩
    · refine iff_of_false ?_ fun b => a2 b.2
      rintro ⟨b, -⟩
      have := le_resp K (y s K) (c s K) (t s K) (K + 1) 2 x
      omega
  · -- the later bets of the first player
    rw [bet1_pure, (v1 x).1]
    refine if_congr ?_ rfl rfl
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Nat.odd_iff] at hℓ
    simp only [Nat.add_sub_cancel]
    unfold plan1N
    split_ifs with a1 a2
    · exact iff_of_false (by simp only; omega)
        (hlow x (a1.trans hβ) m (by omega) (by omega))
    · exact iff_of_false (by simp) (hlow x a2 m (by omega) (by omega))
    · rw [← lt_resp_iff hc (K + 1) 2 (by omega) (by omega) m (by omega) (by omega) (by omega)]
      have := resp_parity K (y s K) (c s K) (t s K) (K + 1) 2 x
      omega
  · -- the calls of the first player
    rw [call1_pure, (v1 x).1, (v1 x).2]
    refine if_congr ?_ rfl rfl
    rw [Nat.even_iff] at hℓ
    unfold plan1N
    split_ifs with a1 a2
    · exact iff_of_false (by simp) (hlow' x (a1.trans hβ) ℓ h1 h2)
    · exact iff_of_false (by simp only; omega) (hlow' x a2 ℓ h1 h2)
    · exact resp_call_iff hc (by rw [t_last hs]; exact hx.2) (K + 1) 2 (by omega) (by omega) ℓ h1 h2
        (by omega)
  · -- the bets of the second player
    rw [bet2_pure, (v2 z).1]
    refine if_congr ?_ rfl rfl
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [Nat.even_iff] at hℓ
    simp only [Nat.add_sub_cancel]
    unfold plan2N
    rw [← lt_resp_iff hc (K + 1) 1 (by omega) (by omega) m (by omega) (by omega) (by omega)]
    have := resp_parity K (y s K) (c s K) (t s K) (K + 1) 1 z
    omega
  · -- the calls of the second player
    rw [call2_pure, (v2 z).1, (v2 z).2]
    refine if_congr ?_ rfl rfl
    rw [Nat.odd_iff] at hℓ
    exact resp_call_iff hc (by rw [t_last hs]; exact hz.2) (K + 1) 1 (by omega) (by omega) ℓ h1 h2
      (by omega)

end VNOpen.Raise
