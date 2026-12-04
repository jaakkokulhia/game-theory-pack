import KuhnLean.VNOpen.BC

/-!
# The game with several bets and raises on decks dealt without replacement

The remark on the game of Proposition `oq:prop:bc` after Theorem `oq:thm:without` of the paper
*Solutions to twenty-eight problems on von Neumann poker*: the strategies of the proposition,
transferred as in that theorem, form equilibria in pure strategies on the decks of `10988` and
`10989` cards dealt without replacement, with the totals `12151622` and `12153834`, which are
`n (n - 1)` times `553/5494`. The paper gives this as a check by computation. Here it is proved for
all decks of `10988 ν` and `10988 ν + 1` cards.

* `cards1`, `cards2`: the plans of the two players with the card `k` of `S` cards, those of the hand
  `(k + 1/2) / S`.
* `insertCard`: the strategy for `S + 1` cards in which one card is inserted.
* `decks`, `decks_succ`: the equilibria and the totals on the decks of `10988 ν` and `10988 ν + 1`
  cards.
* `decks_totals`: the totals on the decks of `10988` and `10989` cards.

As in the proof of Theorem `oq:thm:without`, the total of a card of the deck of `S` cards is `S`
times the gain of the hand `(k + 1/2) / S` of `[0, 1]` less the payment without a showdown against
the own card (`tot1_mid`, `tot2_mid`), and the plans of the proposition remain best
(`first_best_deck`, `second_best_deck`). The hypothesis `hTr` of the main theorems, the transfer
theorem for this game, is used only for the totals.
-/

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen.BC

/-! ## From hands uniform on `[0, 1]` to cards -/

section mid

/-- The integrals of two functions that agree on `[u, v)` are equal. -/
private lemma integral_congr_Ico {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (h : ∀ x ∈ Set.Ico u v, f x = g x) : ∫ x in u..v, f x = ∫ x in u..v, g x := by
  have hne : ∀ᵐ y : ℝ, y ≠ v := by simp [ae_iff]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with y hy hyI
  rw [Set.uIoc_of_le huv] at hyI
  exact h y ⟨hyI.1.le, lt_of_le_of_ne hyI.2 hy⟩

private lemma endpoints_le {S : ℕ} (hS : 0 < S) (k : ℕ) : (k : ℝ) / S ≤ ((k : ℝ) + 1) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  exact div_le_div_of_nonneg_right (by linarith) hS'.le

private lemma mid_mem {S : ℕ} (hS : 0 < S) {k : ℕ} (hk : k < S) :
    ((k : ℝ) + 1 / 2) / S ∈ Set.Icc (0 : ℝ) 1 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hS']
  have : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
  linarith

/-- Integrals of a step strategy inside one of the intervals on which it is constant. -/
private lemma integral_step {P : Type*} {S : ℕ} {ξ : ℝ → P → ℝ} (h : IsStep S ξ) {k : ℕ}
    (hk : k < S) (p : P) {u v : ℝ} (hu : (k : ℝ) / S ≤ u) (huv : u ≤ v)
    (hv : v ≤ ((k : ℝ) + 1) / S) :
    ∫ y in u..v, ξ y p = (v - u) * ξ ((k : ℝ) / S) p := by
  rw [integral_congr_Ico (g := fun _ => ξ ((k : ℝ) / S) p) huv fun y hy => by
    rw [h k hk y ⟨hu.trans hy.1, hy.2.trans_le hv⟩]]
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Integrals of a step strategy from `0` to one of the points `k/S`. -/
private lemma integral_step_zero {P : Type*} [Fintype P] {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ}
    (hξ : IsStrat ξ) (h : IsStep S ξ) {k : ℕ} (hk : k ≤ S) (p : P) :
    ∫ y in (0 : ℝ)..((k : ℝ) / S), ξ y p = (∑ i ∈ range k, ξ ((i : ℝ) / S) p) / S := by
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (n := k) (μ := volume)
    (f := fun y => ξ y p) (a := fun i : ℕ => (i : ℝ) / S)
    fun i _ => HandGame.intervalIntegrable_strat hξ p _ _
  simp only [Nat.cast_zero, zero_div] at h2
  rw [← h2, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < S := (mem_range.1 hi).trans_le hk
  push_cast
  rw [integral_step h hi' p le_rfl (endpoints_le hS i) le_rfl]
  ring

/-- A sum over the cards against the sign of the comparison with the card `k`. -/
private lemma sum_mul_sg (f : ℕ → ℝ) {k n : ℕ} (hk : k < n) :
    ∑ y ∈ range n, f y * sg k y = 2 * ∑ y ∈ range k, f y + f k - ∑ y ∈ range n, f y := by
  have e : ∀ y ∈ range n, f y * sg k y =
      2 * (if y < k then f y else 0) + (if y = k then f y else 0) - f y := by
    intro y _
    rcases lt_trichotomy y k with h | h | h
    · rw [sg_of_gt h, ite_eq_left h, ite_eq_right h.ne]; ring
    · subst h; simp [sg_self]
    · rw [sg_of_lt h, ite_eq_right h.not_gt, ite_eq_right h.ne']; ring
  have e1 : ∑ y ∈ range n, (if y < k then f y else 0) = ∑ y ∈ range k, f y := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_range]
    omega
  have e2 : ∑ y ∈ range n, (if y = k then f y else 0) = f k := by
    rw [sum_ite_eq' (range n) k f, ite_eq_left (mem_range.2 hk)]
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e2]

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The total of the card `k` and the plan `p`, when equal cards count. -/
private lemma tot1_wR (G : HandGame P Q) (S : ℕ) (η : ℕ → Q → ℝ) (p : P) {k : ℕ} (hk : k < S) :
    G.tot1 wR S η p k = ∑ q, (G.fold p q * ∑ y ∈ range S, η y q +
      G.stake p q * (2 * ∑ y ∈ range k, η y q + η k q - ∑ y ∈ range S, η y q)) := by
  unfold HandGame.tot1 wR
  simp only [one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul_sg (fun y => η y q) hk, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold HandGame.pay
  ring

/-- The total of the card `k` of the game with `S` cards dealt with replacement is `S` times the
gain of the hand `(k + 1/2) / S` of `[0, 1]`. -/
lemma tot1_mid (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ} (hη : IsStrat η)
    (h : IsStep S η) (p : P) {k : ℕ} (hk : k < S) :
    G.tot1 wR S (sample S η) p k = S * G.gain1 η p (((k : ℝ) + 1 / 2) / S) := by
  classical
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hle : (k : ℝ) / S ≤ ((k : ℝ) + 1 / 2) / S := div_le_div_of_nonneg_right (by linarith) hS'.le
  have hle' : ((k : ℝ) + 1 / 2) / S ≤ ((k : ℝ) + 1) / S :=
    div_le_div_of_nonneg_right (by linarith) hS'.le
  rw [HandGame.gain1_eq G hη p (mid_mem hS hk), tot1_wR G S _ p hk, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have i := fun u v => HandGame.intervalIntegrable_strat hη q u v
  have e1 : ∫ y in (0 : ℝ)..1, η y q = (∑ i ∈ range S, η ((i : ℝ) / S) q) / S := by
    have := integral_step_zero hS hη h le_rfl q
    rwa [div_self hS'.ne'] at this
  have e0 : ∫ y in (0 : ℝ)..(((k : ℝ) + 1 / 2) / S), η y q =
      (∑ i ∈ range k, η ((i : ℝ) / S) q) / S + 1 / 2 / S * η ((k : ℝ) / S) q := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) / S) (i _ _) (i _ _),
      integral_step_zero hS hη h hk.le q, integral_step h hk q le_rfl hle hle']
    congr 1
    ring
  have e2 : ∫ y in (((k : ℝ) + 1 / 2) / S)..(1 : ℝ), η y q =
      (∫ y in (0 : ℝ)..1, η y q) - ∫ y in (0 : ℝ)..(((k : ℝ) + 1 / 2) / S), η y q := by
    rw [intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)]
  rw [e2, e0, e1]
  unfold sample
  field_simp
  ring

/-- The same for the second player. -/
lemma tot2_mid (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ)
    (h : IsStep S ξ) (q : Q) {k : ℕ} (hk : k < S) :
    G.tot2 wR S (sample S ξ) q k = S * G.gain2 ξ q (((k : ℝ) + 1 / 2) / S) := by
  classical
  have e : G.swap.tot1 wR S (sample S ξ) q k = -G.tot2 wR S (sample S ξ) q k := by
    unfold HandGame.tot1 HandGame.tot2 wR
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [HandGame.swap_pay, mul_neg, sum_neg_distrib]
  have := tot1_mid G.swap hS hξ h q hk
  rw [HandGame.swap_gain1, e] at this
  linarith

/-- The card of the deck of `S + 1` cards that corresponds to the card `j` of the deck of `S` cards
if a card is inserted at `b`. -/
def skipCard (b j : ℕ) : ℕ := if j < b then j else j + 1

lemma skipCard_ne (b j : ℕ) : skipCard b j ≠ b := by
  unfold skipCard
  split_ifs <;> omega

lemma sg_skipCard (b i j : ℕ) : sg (skipCard b i) (skipCard b j) = sg i j := by
  unfold sg skipCard
  split_ifs <;> first | rfl | omega

lemma sg_skipCard_right (b j : ℕ) : sg b (skipCard b j) = if j < b then 1 else -1 := by
  unfold sg skipCard
  split_ifs <;> first | rfl | omega

lemma sg_skipCard_left (b j : ℕ) : sg (skipCard b j) b = if j < b then -1 else 1 := by
  rw [sg_swap, sg_skipCard_right]
  split_ifs <;> norm_num

lemma sum_skipCard (F : ℕ → ℝ) {b S : ℕ} (hb : b ≤ S) :
    ∑ y ∈ range (S + 1), F y = F b + ∑ j ∈ range S, F (skipCard b j) := by
  rw [Finset.sum_range, Fin.sum_univ_succAbove _ (⟨b, by omega⟩ : Fin (S + 1)), Finset.sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, skipCard]
  split_ifs <;> simp

/-- The total of a card inserted at `b` is `S` times the gain of the hand `b / S` of `[0, 1]`. -/
lemma tot1_point (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ} (hη : IsStrat η)
    (h : IsStep S η) (p : P) {b : ℕ} (hb : b ≤ S) :
    ∑ j ∈ range S, ∑ q, sample S η j q * G.pay p q b (skipCard b j) =
      S * G.gain1 η p ((b : ℝ) / S) := by
  classical
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hx : (b : ℝ) / S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hS']; exact_mod_cast hb⟩
  rw [HandGame.gain1_eq G hη p hx, sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have i := fun u v => HandGame.intervalIntegrable_strat hη q u v
  have e1 : ∫ y in (0 : ℝ)..1, η y q = (∑ i ∈ range S, η ((i : ℝ) / S) q) / S := by
    have := integral_step_zero hS hη h le_rfl q
    rwa [div_self hS'.ne'] at this
  have e2 : ∫ y in ((b : ℝ) / S)..(1 : ℝ), η y q =
      (∫ y in (0 : ℝ)..1, η y q) - ∫ y in (0 : ℝ)..((b : ℝ) / S), η y q := by
    rw [intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)]
  have e3 : ∑ j ∈ range S, sample S η j q * G.pay p q b (skipCard b j) =
      G.fold p q * ∑ j ∈ range S, η ((j : ℝ) / S) q + G.stake p q *
        (2 * ∑ j ∈ range b, η ((j : ℝ) / S) q - ∑ j ∈ range S, η ((j : ℝ) / S) q) := by
    have e4 : ∑ j ∈ range S, (if j < b then η ((j : ℝ) / S) q else 0) =
        ∑ j ∈ range b, η ((j : ℝ) / S) q := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_range]
      omega
    rw [← e4, mul_sum, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold HandGame.pay sample
    rw [sg_skipCard_right]
    split_ifs <;> ring
  rw [e3, e2, integral_step_zero hS hη h hb q, e1]
  field_simp
  ring

/-- The same for the second player. -/
lemma tot2_point (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ)
    (h : IsStep S ξ) (q : Q) {b : ℕ} (hb : b ≤ S) :
    ∑ j ∈ range S, ∑ p, sample S ξ j p * G.pay p q (skipCard b j) b =
      S * G.gain2 ξ q ((b : ℝ) / S) := by
  classical
  have := tot1_point G.swap hS hξ h q hb
  rw [HandGame.swap_gain1] at this
  simp only [HandGame.swap_pay, mul_neg, sum_neg_distrib] at this
  linarith

end mid

/-! ## Best replies when the own card is missing from the deck -/

section slack

variable {s₁ r₁ s₂ r₂ δ x : ℝ} {c : Cuts}

/-- The hand `x` is at a distance of at least `δ` from every cut point. -/
structure Cuts.Far (c : Cuts) (δ x : ℝ) : Prop where
  A : c.A + δ ≤ x ∨ x + δ ≤ c.A
  B : c.B + δ ≤ x ∨ x + δ ≤ c.B
  C : c.C + δ ≤ x ∨ x + δ ≤ c.C
  D : c.D + δ ≤ x ∨ x + δ ≤ c.D
  E : c.E + δ ≤ x ∨ x + δ ≤ c.E
  F : c.F + δ ≤ x ∨ x + δ ≤ c.F
  D₁ : c.D₁ + δ ≤ x ∨ x + δ ≤ c.D₁
  E₁ : c.E₁ + δ ≤ x ∨ x + δ ≤ c.E₁
  F₁ : c.F₁ + δ ≤ x ∨ x + δ ≤ c.F₁
  D₂ : c.D₂ + δ ≤ x ∨ x + δ ≤ c.D₂
  E₂ : c.E₂ + δ ≤ x ∨ x + δ ≤ c.E₂
  F₂ : c.F₂ + δ ≤ x ∨ x + δ ≤ c.F₂

private lemma far_le {a : ℝ} (h : a + δ ≤ x ∨ x + δ ≤ a) (hx : a ≤ x) : a + δ ≤ x := by
  rcases h with h | h <;> linarith

private lemma far_lt {a : ℝ} (h : a + δ ≤ x ∨ x + δ ≤ a) (hx : x < a) : x + δ ≤ a := by
  rcases h with h | h <;> linarith

/-- The first player's plan remains best if the payments without a showdown against the own hand
are subtracted `2 δ` times. -/
lemma first_best_deck (h : c.Solves s₁ r₁ s₂ r₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hf : c.Far δ x) (m1 : s₁ * δ ≤ c.D₁ - c.B) (m2 : s₂ * δ ≤ c.D₂ - c.B) (p : Plan1) :
    (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) p x -
        2 * δ * (game s₁ r₁ s₂ r₂).fold p (second c x) ≤
      (game s₁ r₁ s₂ r₂).gain1 (pureS (second c)) (first c x) x -
        2 * δ * (game s₁ r₁ s₂ r₂).fold (first c x) (second c x) := by
  have fb := fun p => first_best h hx p
  obtain ⟨g0, g1, g2, g3, g4⟩ := gain1_eqs h hx
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    -⟩ := h
  by_cases hB : x < c.B
  · -- a bluff against a hand that folds
    have e2 : second c x = (.fold, .fold) := by
      unfold second react
      rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
    have hxB := far_lt hf.B hB
    rw [min_eq_left (by linarith : x ≤ c.F₁), min_eq_left (by linarith : x ≤ c.E₁)] at g1
    have e1 : first c x = .bet1fold ∨ first c x = .bet2fold := by
      unfold first
      rw [ite_eq_left hB]
      split_ifs <;> simp
    have fb1 := fb .bet1fold
    rw [e2]
    rcases e1 with e1 | e1 <;> rw [e1] at fb1 fb ⊢ <;>
    · have := fb p
      have := fb .check
      cases p <;> simp only [game, betFold] at * <;> linarith
  · push Not at hB
    -- a hand that does not bluff meets no fold, unless it folds to a raise
    have e1 : (game s₁ r₁ s₂ r₂).fold (first c x) (second c x) = 0 := by
      unfold first second react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      split_ifs <;> first | rfl | (exfalso; linarith)
    rw [e1, mul_zero, sub_zero]
    have hfb := fb p
    cases p with
    | check => simpa [game] using hfb
    | bet1fold =>
      have e : (game s₁ r₁ s₂ r₂).fold .bet1fold (second c x) =
          betFold s₁ false (react c.D₁ c.E₁ c.F₁ x) := rfl
      rw [e]
      unfold react
      split_ifs with k1 k2 k3
      · simp only [betFold]; linarith
      · -- the second player raises with the hand, and the first checks
        push Not at k1
        have := fb .check
        simp only [betFold, Bool.false_eq_true, ite_false]
        rw [min_eq_left (by linarith : x ≤ c.F₁), min_eq_left (by linarith : x ≤ c.E₁)] at g1
        linarith
      · simp only [betFold]; linarith
      · -- the second player raises with the hand, and the first calls a raise
        push Not at k1 k2 k3
        have := fb .bet1call
        simp only [betFold, Bool.false_eq_true, ite_false]
        have hd := far_le hf.F₁ k3
        rw [min_eq_right (by linarith : c.F₁ ≤ x), min_eq_right (by linarith : c.E₁ ≤ x),
          min_eq_right (by linarith : c.D₁ ≤ x)] at g2
        rw [min_eq_right (by linarith : c.F₁ ≤ x), min_eq_right (by linarith : c.E₁ ≤ x)] at g1
        have a1 := mul_le_mul_of_nonneg_left (by linarith : δ ≤ x - c.F₁) (by linarith : 0 ≤ r₁)
        have a2 := mul_le_mul_of_nonneg_right hsr.le hδ
        linarith
    | bet1call =>
      have e : (game s₁ r₁ s₂ r₂).fold .bet1call (second c x) =
          betFold s₁ true (react c.D₁ c.E₁ c.F₁ x) := rfl
      rw [e]
      cases react c.D₁ c.E₁ c.F₁ x <;> simp only [betFold, ite_true] <;> linarith
    | bet2fold =>
      have e : (game s₁ r₁ s₂ r₂).fold .bet2fold (second c x) =
          betFold s₂ false (react c.D₂ c.E₂ c.F₂ x) := rfl
      rw [e]
      unfold react
      split_ifs with k1 k2 k3
      · simp only [betFold]; linarith
      · push Not at k1
        have := fb .check
        simp only [betFold, Bool.false_eq_true, ite_false]
        rw [min_eq_left (by linarith : x ≤ c.F₂), min_eq_left (by linarith : x ≤ c.E₂)] at g3
        linarith
      · simp only [betFold]; linarith
      · push Not at k1 k2 k3
        have := fb .bet2call
        simp only [betFold, Bool.false_eq_true, ite_false]
        have hd := far_le hf.F₂ k3
        rw [min_eq_right (by linarith : c.F₂ ≤ x), min_eq_right (by linarith : c.E₂ ≤ x),
          min_eq_right (by linarith : c.D₂ ≤ x)] at g4
        rw [min_eq_right (by linarith : c.F₂ ≤ x), min_eq_right (by linarith : c.E₂ ≤ x)] at g3
        have a1 := mul_le_mul_of_nonneg_left (by linarith : δ ≤ x - c.F₂) (by linarith : 0 ≤ r₂)
        have a2 := mul_le_mul_of_nonneg_right hsr2.le hδ
        linarith
    | bet2call =>
      have e : (game s₁ r₁ s₂ r₂).fold .bet2call (second c x) =
          betFold s₂ true (react c.D₂ c.E₂ c.F₂ x) := rfl
      rw [e]
      cases react c.D₂ c.E₂ c.F₂ x <;> simp only [betFold, ite_true] <;> linarith

private lemma betFold_le_one {s : ℝ} (hs : 0 ≤ s) (a : Bool) (q : React) : betFold s a q ≤ 1 := by
  cases q <;> cases a <;> simp [betFold]
  linarith

/-- If folding is not best, the reaction that is best remains so if a fold is counted as `1 - 2 δ`:
it wins at least `2 δ` from the hands with which the first player bets for value. -/
private lemma part_slack {s r β φ κ u v w : ℝ} {q₀ : React} {a : Bool} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (h1 : (1 + s) * (β + φ + κ) = (s + r) * κ) (h2 : (s - 1) * (φ + κ) = (s + 1) * β) (hu : u = β)
    (hb : ∀ q, betPart s r β φ κ u v w q₀ ≤ betPart s r β φ κ u v w q) (h0 : q₀ ≠ .fold)
    (ha : betFold s a q₀ = 0) (hw : q₀ = .call → δ ≤ v + w) (hw' : q₀ = .raise → δ ≤ r * w)
    (q : React) :
    betPart s r β φ κ u v w q₀ - 2 * δ * betFold s a q₀ ≤
      betPart s r β φ κ u v w q - 2 * δ * betFold s a q := by
  rw [ha, mul_zero, sub_zero]
  have hq := hb q
  cases q with
  | fold =>
    rw [betPart_fold]
    simp only [betFold]
    cases q₀ with
    | fold => exact absurd rfl h0
    | call =>
      rw [betPart_call h2, hu]
      have := mul_le_mul_of_nonneg_left (hw rfl) (by linarith : 0 ≤ s)
      have := mul_le_mul_of_nonneg_right hs hδ
      linarith
    | raise =>
      rw [betPart_raise h1]
      have := hw' rfl
      linarith
  | call => simp only [betFold]; linarith
  | raise =>
    cases a
    · simp only [betFold, Bool.false_eq_true, ite_false]
      have := mul_nonneg hδ (by linarith : 0 ≤ s)
      linarith
    · simp only [betFold, ite_true]; linarith

/-- The second player's plan remains best if the payments without a showdown against the own hand
are subtracted `2 δ` times. -/
lemma second_best_deck (h : c.Solves s₁ r₁ s₂ r₂) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hf : c.Far δ x) (q : Plan2) :
    (game s₁ r₁ s₂ r₂).gain2 (pureS (first c)) (second c x) x -
        2 * δ * (game s₁ r₁ s₂ r₂).fold (first c x) (second c x) ≤
      (game s₁ r₁ s₂ r₂).gain2 (pureS (first c)) q x -
        2 * δ * (game s₁ r₁ s₂ r₂).fold (first c x) q := by
  have b1 := fun q => react1_best h hx q
  have b2 := fun q => react2_best h hx q
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    qA, qB, qC, qD, qE, qF, qD1, qE1, qF1, qD2, qE2, qF2⟩ := h
  obtain ⟨hx0, hx1⟩ := hx
  have g := fun q => gain2_first (s₁ := s₁) (r₁ := r₁) (s₂ := s₂) (r₂ := r₂) (c := c) hA.le hAB.le
    (by linarith) hCD.le (by linarith) hEF.le (by linarith) (y := x) ⟨hx0, hx1⟩ q
  have f1 : (second c x).1 = react c.D₁ c.E₁ c.F₁ x := rfl
  have f2 : (second c x).2 = react c.D₂ c.E₂ c.F₂ x := rfl
  rw [g, g, f1, f2]
  have h1 : (1 + s₁) * (c.A + (c.D - c.C) + (c.E - c.D)) = (s₁ + r₁) * (c.E - c.D) := by
    linear_combination qD1
  have h2 : (s₁ - 1) * ((c.D - c.C) + (c.E - c.D)) = (s₁ + 1) * c.A := by
    linear_combination qE1
  have h3 : (1 + s₂) * (c.B - c.A + (c.F - c.E) + (1 - c.F)) = (s₂ + r₂) * (1 - c.F) := by
    linear_combination qD2
  have h4 : (s₂ - 1) * ((c.F - c.E) + (1 - c.F)) = (s₂ + 1) * (c.B - c.A) := by
    linear_combination qE2
  have b1q := b1 q.1
  have b2q := b2 q.2
  unfold first
  split_ifs with k1 k2 k3 k4 k5 k6
  · -- the own card bets the smaller amount as a bluff
    have e : react c.D₁ c.E₁ c.F₁ x = .fold := by
      unfold react; rw [ite_eq_left (by linarith)]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet1fold (second c x) = 1 := by
      change betFold s₁ false (react c.D₁ c.E₁ c.F₁ x) = 1
      rw [e]; rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet1fold q = betFold s₁ false q.1 := rfl
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left
      (betFold_le_one (by linarith : 0 ≤ s₁) false q.1) (by linarith : 0 ≤ 2 * δ)
    exact sub_le_sub (add_le_add (add_le_add le_rfl b1q) b2q) this
  · -- the own card bets the larger amount as a bluff
    have e : react c.D₂ c.E₂ c.F₂ x = .fold := by
      unfold react; rw [ite_eq_left (by linarith)]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet2fold (second c x) = 1 := by
      change betFold s₂ false (react c.D₂ c.E₂ c.F₂ x) = 1
      rw [e]; rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet2fold q = betFold s₂ false q.2 := rfl
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left
      (betFold_le_one (by linarith : 0 ≤ s₂) false q.2) (by linarith : 0 ≤ 2 * δ)
    exact sub_le_sub (add_le_add (add_le_add le_rfl b1q) b2q) this
  · -- the own card checks
    have e2 : ∀ q, (game s₁ r₁ s₂ r₂).fold .check q = 0 := fun _ => rfl
    rw [e2, e2, mul_zero, sub_zero, sub_zero]
    exact add_le_add (add_le_add le_rfl b1q) b2q
  · -- the own card bets the smaller amount and folds to a raise
    push Not at k1 k2 k3
    have e : react c.D₁ c.E₁ c.F₁ x = .call := by
      unfold react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet1fold (second c x) =
      betFold s₁ false (react c.D₁ c.E₁ c.F₁ x) := rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet1fold q = betFold s₁ false q.1 := rfl
    have hd := far_le hf.C k3
    have key := part_slack (a := false) hs.le hδ h1 h2 (min_eq_right (by linarith : c.A ≤ x)) b1
      (by rw [e]; simp) (by rw [e]; rfl)
      (fun _ => by
        rw [min_eq_left (by linarith : x ≤ c.D), min_eq_right (by linarith : c.C ≤ x),
          min_eq_left (by linarith : x ≤ c.E)]
        linarith)
      (fun h => by rw [e] at h; simp at h) q.1
    rw [e1, e2]
    linarith
  · -- the own card bets the smaller amount and calls a raise
    push Not at k1 k2 k3 k4
    have e0 : react c.D₁ c.E₁ c.F₁ x ≠ .fold ∧
        betFold s₁ true (react c.D₁ c.E₁ c.F₁ x) = 0 := by
      unfold react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      split_ifs <;> simp [betFold]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet1call (second c x) =
      betFold s₁ true (react c.D₁ c.E₁ c.F₁ x) := rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet1call q = betFold s₁ true q.1 := rfl
    have hd := far_le hf.C k3
    have hd' := far_le hf.D k4
    have key := part_slack (a := true) hs.le hδ h1 h2 (min_eq_right (by linarith : c.A ≤ x)) b1
      e0.1 e0.2
      (fun _ => by
        rw [min_eq_right (by linarith : c.D ≤ x), min_eq_right (by linarith : c.C ≤ x),
          min_eq_left (by linarith : x ≤ c.E)]
        linarith)
      (fun _ => by
        rw [min_eq_right (by linarith : c.D ≤ x), min_eq_left (by linarith : x ≤ c.E)]
        have := mul_le_mul_of_nonneg_left (by linarith : δ ≤ x - c.D) (by linarith : 0 ≤ r₁)
        have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r₁) hδ
        linarith) q.1
    rw [e1, e2]
    linarith
  · -- the own card bets the larger amount and folds to a raise
    push Not at k1 k2 k3 k4 k5
    have e : react c.D₂ c.E₂ c.F₂ x = .call := by
      unfold react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet2fold (second c x) =
      betFold s₂ false (react c.D₂ c.E₂ c.F₂ x) := rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet2fold q = betFold s₂ false q.2 := rfl
    have hd := far_le hf.E k5
    have hu : min x c.B - min x c.A = c.B - c.A := by
      rw [min_eq_right (by linarith : c.B ≤ x), min_eq_right (by linarith : c.A ≤ x)]
    have key := part_slack (a := false) (by linarith : 1 ≤ s₂) hδ h3 h4 hu b2
      (by rw [e]; simp) (by rw [e]; rfl)
      (fun _ => by
        rw [min_eq_left (by linarith : x ≤ c.F), min_eq_right (by linarith : c.E ≤ x)]
        linarith)
      (fun h => by rw [e] at h; simp at h) q.2
    rw [e1, e2]
    linarith
  · -- the own card bets the larger amount and calls a raise
    push Not at k1 k2 k3 k4 k5 k6
    have e0 : react c.D₂ c.E₂ c.F₂ x ≠ .fold ∧
        betFold s₂ true (react c.D₂ c.E₂ c.F₂ x) = 0 := by
      unfold react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      split_ifs <;> simp [betFold]
    have e1 : (game s₁ r₁ s₂ r₂).fold .bet2call (second c x) =
      betFold s₂ true (react c.D₂ c.E₂ c.F₂ x) := rfl
    have e2 : (game s₁ r₁ s₂ r₂).fold .bet2call q = betFold s₂ true q.2 := rfl
    have hd := far_le hf.E k5
    have hd' := far_le hf.F k6
    have hu : min x c.B - min x c.A = c.B - c.A := by
      rw [min_eq_right (by linarith : c.B ≤ x), min_eq_right (by linarith : c.A ≤ x)]
    have key := part_slack (a := true) (by linarith : 1 ≤ s₂) hδ h3 h4 hu b2
      e0.1 e0.2
      (fun _ => by
        rw [min_eq_right (by linarith : c.F ≤ x), min_eq_right (by linarith : c.E ≤ x)]
        linarith)
      (fun _ => by
        rw [min_eq_right (by linarith : c.F ≤ x)]
        have := mul_le_mul_of_nonneg_left (by linarith : δ ≤ x - c.F) (by linarith : 0 ≤ r₂)
        have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r₂) hδ
        linarith) q.2
    rw [e1, e2]
    linarith

/-- The payment without a showdown when both players hold the same hand. -/
lemma fold_first_second (h : c.Solves s₁ r₁ s₂ r₂) (x : ℝ) :
    (game s₁ r₁ s₂ r₂).fold (first c x) (second c x) = if x < c.B then 1 else 0 := by
  obtain ⟨hs, hsr, hrs, hsr2, hA, hAB, hB1, hD1, hE1, hB2, hD2, hE2, hCD, hDF, hFE, hEF, hFF, hF1,
    -⟩ := h
  by_cases hB : x < c.B
  · unfold first second react
    rw [ite_eq_left hB, ite_eq_left hB, ite_eq_left (by linarith : x < c.D₁),
      ite_eq_left (by linarith : x < c.D₂)]
    split_ifs <;> rfl
  · rw [ite_eq_right hB]
    push Not at hB
    unfold first second react
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs <;> first | rfl | (exfalso; linarith)

end slack

/-! ## The decks -/

section deck

variable {S ν : ℕ}

/-- The first player's plan with the card `k` of `S` cards. -/
def cards1 (S k : ℕ) : Plan1 := strat1 ((k + 1 / 2) / S)

/-- The second player's plan with the card `k` of `S` cards. -/
def cards2 (S k : ℕ) : Plan2 := strat2 ((k + 1 / 2) / S)

/-- The hand `(k + 1/2) / S` is at a distance of at least `1 / (2 S)` from the multiples of `1 / N`
if `N` divides `S`. -/
private lemma far_mid {N : ℕ} (hN : 0 < N) (hS : 0 < S) (hNS : N ∣ S) (m k : ℕ) :
    (m : ℝ) / N + 1 / (2 * S) ≤ ((k : ℝ) + 1 / 2) / S ∨
      ((k : ℝ) + 1 / 2) / S + 1 / (2 * S) ≤ (m : ℝ) / N := by
  obtain ⟨T, rfl⟩ := hNS
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hS)
  have hS' : (0 : ℝ) < (N * T : ℕ) := Nat.cast_pos.2 hS
  have e1 : (m : ℝ) / N = (m * T : ℕ) / (N * T : ℕ) := by
    push_cast
    field_simp
  have e2 : (1 : ℝ) / (2 * (N * T : ℕ)) = (1 / 2) / (N * T : ℕ) := by
    rw [div_div]
  rw [e1, e2, ← add_div, ← add_div]
  rcases Nat.lt_or_ge k (m * T) with h | h
  · right
    refine div_le_div_of_nonneg_right ?_ hS'.le
    have : (k : ℝ) + 1 ≤ (m * T : ℕ) := by exact_mod_cast h
    linarith
  · left
    refine div_le_div_of_nonneg_right ?_ hS'.le
    have : ((m * T : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    linarith

private lemma far12 (hS : 0 < S) (hN : 10988 ∣ S) (k : ℕ) :
    cuts12.Far (1 / (2 * S)) (((k : ℝ) + 1 / 2) / S) := by
  have h := fun m => far_mid (N := 10988) (by norm_num) hS hN m k
  have e : ∀ {v : ℝ} (m : ℕ), v = m / (10988 : ℕ) → (v + 1 / (2 * S) ≤ ((k : ℝ) + 1 / 2) / S ∨
      ((k : ℝ) + 1 / 2) / S + 1 / (2 * S) ≤ v) := fun m hv => by rw [hv]; exact h m
  exact ⟨e 290 (by norm_num [cuts12]), e 1106 (by norm_num [cuts12]), e 8486 (by norm_num [cuts12]),
    e 8660 (by norm_num [cuts12]), e 9356 (by norm_num [cuts12]), e 9764 (by norm_num [cuts12]),
    e 4400 (by norm_num [cuts12]), e 4796 (by norm_num [cuts12]), e 9008 (by norm_num [cuts12]),
    e 6047 (by norm_num [cuts12]), e 6200 (by norm_num [cuts12]), e 10376 (by norm_num [cuts12])⟩

private lemma sample1 (hS : 0 < S) (hN : 10988 ∣ S) : sample S (pureS strat1) = pureS (cards1 S) :=
  sample_pureS (by norm_num) hS hN fun x x' => strat1_congr (x := x) (x' := x')

private lemma sample2 (hS : 0 < S) (hN : 10988 ∣ S) : sample S (pureS strat2) = pureS (cards2 S) :=
  sample_pureS (by norm_num) hS hN fun x x' => strat2_congr (x := x) (x' := x')

private lemma isStep_of_dvd {P : Type*} [DecidableEq P] {f : ℝ → P} {N : ℕ} (hN : 0 < N)
    (hS : 0 < S) (hNS : N ∣ S) (h : ∀ x x' : ℝ, (∀ m : ℕ, x < m / N ↔ x' < m / N) → f x = f x') :
    IsStep S (pureS f) := by
  refine isStep_pureS hS fun x x' hx => h x x' fun m => ?_
  obtain ⟨T, rfl⟩ := hNS
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_mul_pos_left hS)
  have e1 : (m : ℝ) / N = (m * T : ℕ) / (N * T : ℕ) := by
    push_cast
    field_simp
  rw [e1]
  exact hx (m * T)

private lemma step1 (hS : 0 < S) (hN : 10988 ∣ S) : IsStep S (pureS strat1) :=
  isStep_of_dvd (by norm_num) hS hN fun x x' => strat1_congr (x := x) (x' := x')

private lemma step2 (hS : 0 < S) (hN : 10988 ∣ S) : IsStep S (pureS strat2) :=
  isStep_of_dvd (by norm_num) hS hN fun x x' => strat2_congr (x := x) (x' := x')

private lemma tot1_deck (hS : 0 < S) (hN : 10988 ∣ S) (p : Plan1) {k : ℕ} (hk : k < S) :
    (game 2 3 3 5).tot1 wD S (pureS (cards2 S)) p k =
      S * (game 2 3 3 5).gain1 (pureS strat2) p (((k : ℝ) + 1 / 2) / S) -
        (game 2 3 3 5).fold p (cards2 S k) := by
  rw [HandGame.tot1_wD _ _ _ _ hk, sum_pureS (cards2 S) k fun q => (game 2 3 3 5).fold p q,
    ← sample2 hS hN, tot1_mid (η := pureS strat2) _ hS (isStrat_second cuts12) (step2 hS hN) p hk]

private lemma tot2_deck (hS : 0 < S) (hN : 10988 ∣ S) (q : Plan2) {k : ℕ} (hk : k < S) :
    (game 2 3 3 5).tot2 wD S (pureS (cards1 S)) q k =
      S * (game 2 3 3 5).gain2 (pureS strat1) q (((k : ℝ) + 1 / 2) / S) -
        (game 2 3 3 5).fold (cards1 S k) q := by
  rw [HandGame.tot2_wD _ _ _ _ hk, sum_pureS (cards1 S) k fun p => (game 2 3 3 5).fold p q,
    ← sample1 hS hN, tot2_mid (ξ := pureS strat1) _ hS (isStrat_first cuts12) (step1 hS hN) q hk]

private lemma mul_slack (hS : 0 < S) (t : ℝ) : (S : ℝ) * (2 * (1 / (2 * S)) * t) = t := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.2 hS
  field_simp

/-- With every card of the deck the first player's plan is best. -/
private lemma deck_best1 (hS : 0 < S) (hN : 10988 ∣ S) (p : Plan1) {k : ℕ} (hk : k < S) :
    (game 2 3 3 5).tot1 wD S (pureS (cards2 S)) p k ≤
      (game 2 3 3 5).tot1 wD S (pureS (cards2 S)) (cards1 S k) k := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have hS1 : (10988 : ℝ) ≤ S := by exact_mod_cast Nat.le_of_dvd hS hN
  have hδ : (1 : ℝ) / (2 * S) ≤ 1 / (2 * 10988) := by
    apply one_div_le_one_div_of_le <;> linarith
  rw [tot1_deck hS hN p hk, tot1_deck hS hN _ hk]
  have := first_best_deck solves_cuts12 (mid_mem hS hk) (by positivity) (far12 hS hN k)
    (by norm_num [cuts12] at hδ ⊢; linarith) (by norm_num [cuts12] at hδ ⊢; linarith) p
  have := mul_le_mul_of_nonneg_left this hS'.le
  rw [mul_sub, mul_sub, mul_slack hS, mul_slack hS] at this
  exact this

/-- With every card of the deck the second player's plan is best. -/
private lemma deck_best2 (hS : 0 < S) (hN : 10988 ∣ S) (q : Plan2) {k : ℕ} (hk : k < S) :
    (game 2 3 3 5).tot2 wD S (pureS (cards1 S)) (cards2 S k) k ≤
      (game 2 3 3 5).tot2 wD S (pureS (cards1 S)) q k := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.2 hS
  rw [tot2_deck hS hN q hk, tot2_deck hS hN _ hk]
  have := second_best_deck solves_cuts12 (mid_mem hS hk) (by positivity) (far12 hS hN k) q
  have := mul_le_mul_of_nonneg_left this hS'.le
  rw [mul_sub, mul_sub, mul_slack hS, mul_slack hS] at this
  exact this

/-! ### Inserting a card -/

/-- The strategy for `S + 1` cards with which the cards below `b` play as they do with `S` cards,
the card `b` uses the plan `p₀`, and each higher card plays as the card below it does with `S`
cards. -/
def insertCard {P : Type*} (b : ℕ) (p₀ : P) (s : ℕ → P) (k : ℕ) : P :=
  if k < b then s k else if k = b then p₀ else s (k - 1)

section insert

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] (G : HandGame P Q)

lemma insertCard_self {P : Type*} (b : ℕ) (p₀ : P) (s : ℕ → P) : insertCard b p₀ s b = p₀ := by
  simp [insertCard]

lemma insertCard_skipCard {P : Type*} (b : ℕ) (p₀ : P) (s : ℕ → P) (j : ℕ) :
    insertCard b p₀ s (skipCard b j) = s j := by
  unfold insertCard skipCard
  split_ifs <;> first | rfl | omega

lemma skipCard_inj (b i j : ℕ) : skipCard b i = skipCard b j ↔ i = j := by
  unfold skipCard
  split_ifs <;> omega

lemma wD_skipCard (b i j : ℕ) : wD (skipCard b i) (skipCard b j) = wD i j := by
  unfold wD
  simp only [skipCard_inj]

lemma wD_skipCard_left (b j : ℕ) : wD (skipCard b j) b = 1 := by
  unfold wD
  rw [ite_eq_right (skipCard_ne b j)]

lemma wD_skipCard_right (b j : ℕ) : wD b (skipCard b j) = 1 := by
  unfold wD
  rw [ite_eq_right (skipCard_ne b j).symm]

lemma wD_self (b : ℕ) : wD b b = 0 := by
  simp [wD]

lemma exists_skipCard {b x S : ℕ} (hb : b ≤ S) (hx : x < S + 1) :
    x = b ∨ ∃ i < S, x = skipCard b i := by
  rcases lt_trichotomy x b with h | h | h
  · exact Or.inr ⟨x, by omega, by simp [skipCard, h]⟩
  · exact Or.inl h
  · refine Or.inr ⟨x - 1, by omega, ?_⟩
    unfold skipCard
    split_ifs <;> omega

/-- The total of a card of the old deck after a card is inserted: the payment against the inserted
card is added. -/
lemma tot1_insert (t : ℕ → Q) (q₀ : Q) (p : P) {b S : ℕ} (hb : b ≤ S) (i : ℕ) :
    G.tot1 wD (S + 1) (pureS (insertCard b q₀ t)) p (skipCard b i) =
      G.pay p q₀ (skipCard b i) b + G.tot1 wD S (pureS t) p i := by
  rw [HandGame.tot1_pure, HandGame.tot1_pure, sum_skipCard _ hb, wD_skipCard_left,
    insertCard_self, one_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold HandGame.pay
  rw [wD_skipCard, insertCard_skipCard, sg_skipCard]

lemma tot2_insert (s : ℕ → P) (p₀ : P) (q : Q) {b S : ℕ} (hb : b ≤ S) (i : ℕ) :
    G.tot2 wD (S + 1) (pureS (insertCard b p₀ s)) q (skipCard b i) =
      G.pay p₀ q b (skipCard b i) + G.tot2 wD S (pureS s) q i := by
  rw [HandGame.tot2_pure, HandGame.tot2_pure, sum_skipCard _ hb, wD_skipCard_right,
    insertCard_self, one_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold HandGame.pay
  rw [wD_skipCard, insertCard_skipCard, sg_skipCard]

/-- The total of the inserted card. -/
lemma tot1_insert_self (t : ℕ → Q) (q₀ : Q) (p : P) {b S : ℕ} (hb : b ≤ S) :
    G.tot1 wD (S + 1) (pureS (insertCard b q₀ t)) p b =
      ∑ j ∈ range S, ∑ q, pureS t j q * G.pay p q b (skipCard b j) := by
  rw [HandGame.tot1_pure, sum_skipCard _ hb, wD_self, zero_mul, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [wD_skipCard_right, insertCard_skipCard, one_mul,
    sum_pureS t j fun q => G.pay p q b (skipCard b j)]

lemma tot2_insert_self (s : ℕ → P) (p₀ : P) (q : Q) {b S : ℕ} (hb : b ≤ S) :
    G.tot2 wD (S + 1) (pureS (insertCard b p₀ s)) q b =
      ∑ j ∈ range S, ∑ p, pureS s j p * G.pay p q (skipCard b j) b := by
  rw [HandGame.tot2_pure, sum_skipCard _ hb, wD_self, zero_mul, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [wD_skipCard_left, insertCard_skipCard, one_mul,
    sum_pureS s j fun p => G.pay p q (skipCard b j) b]

end insert

/-! ### The equilibria -/

private lemma lt_B (hν : 0 < ν) (k : ℕ) :
    ((k : ℝ) + 1 / 2) / (10988 * ν : ℕ) < cuts12.B ↔ k < 1106 * ν := by
  have hS' : (0 : ℝ) < (10988 * ν : ℕ) := Nat.cast_pos.2 (by omega)
  have e : cuts12.B * (10988 * ν : ℕ) = (1106 * ν : ℕ) := by
    push_cast
    norm_num [cuts12]
    ring
  rw [div_lt_iff₀ hS', e]
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have : ((1106 * ν : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro h
    have : (k : ℝ) + 1 ≤ (1106 * ν : ℕ) := by exact_mod_cast h
    linarith

private lemma fold_cards (hν : 0 < ν) (k : ℕ) :
    (game 2 3 3 5).fold (cards1 (10988 * ν) k) (cards2 (10988 * ν) k) =
      if k < 1106 * ν then 1 else 0 := by
  have := fold_first_second solves_cuts12 (((k : ℝ) + 1 / 2) / (10988 * ν : ℕ))
  simp only [lt_B hν] at this
  exact this

private lemma sum_ite_lt {b n : ℕ} (hb : b ≤ n) :
    ∑ k ∈ range n, (if k < b then (1 : ℝ) else 0) = b := by
  rw [sum_boole]
  congr 1
  have : (range n).filter (fun k => k < b) = range b := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

/-- **The decks of `10988 ν` cards.** The strategies of the proposition form an equilibrium in pure
strategies on the deck of `n = 10988 ν` cards dealt without replacement, and the first player's
total over the `n (n - 1)` deals is `n (n - 1) · 553/5494`. -/
theorem decks (hTr : (sizeGame 1 2).TransferStatement) (hν : 0 < ν) :
    (sizeGame 1 2).IsEqW wD (10988 * ν) (pureS (cards1 (10988 * ν)))
      (pureS (cards2 (10988 * ν))) ∧
    (sizeGame 1 2).payW wD (10988 * ν) (pureS (cards1 (10988 * ν)))
      (pureS (cards2 (10988 * ν))) = 10988 * ν * (10988 * ν - 1) * (553 / 5494) := by
  have hS : 0 < 10988 * ν := by omega
  have hN : 10988 ∣ 10988 * ν := Dvd.intro ν rfl
  have hR : (sizeGame 1 2).payW wR (10988 * ν) (pureS (cards1 (10988 * ν)))
      (pureS (cards2 (10988 * ν))) = ((10988 * ν : ℕ) : ℝ) ^ 2 * (553 / 5494) :=
    (cor_abc hTr hS hN).2
  rw [sizeGame_one_two] at hR ⊢
  refine ⟨(HandGame.isEqW_pure_iff _ _ _ _ _).2 ⟨fun k hk p => deck_best1 hS hN p hk,
    fun k hk q => deck_best2 hS hN q hk⟩, ?_⟩
  have e : ∀ k ∈ range (10988 * ν),
      (game 2 3 3 5).tot1 wD (10988 * ν) (pureS (cards2 (10988 * ν))) (cards1 (10988 * ν) k) k =
      (game 2 3 3 5).tot1 wR (10988 * ν) (pureS (cards2 (10988 * ν))) (cards1 (10988 * ν) k) k -
        (if k < 1106 * ν then 1 else 0) := by
    intro k hk
    rw [HandGame.tot1_wD _ _ _ _ (mem_range.1 hk),
      sum_pureS (cards2 (10988 * ν)) k fun q => (game 2 3 3 5).fold _ q, fold_cards hν]
  rw [HandGame.payW_pure1] at hR ⊢
  rw [sum_congr rfl e, sum_sub_distrib, hR, sum_ite_lt (by omega)]
  push_cast
  ring

/-- **The decks of `10988 ν + 1` cards.** On the deck of `n = 10988 ν + 1` cards dealt without
replacement let the cards below `1106 ν` play as on the deck of `10988 ν` cards, let the card
`1106 ν` check for the first player and fold for the second, and let each higher card play as the
card below it on the deck of `10988 ν` cards. These strategies form an equilibrium in pure
strategies, and the first player's total over the `n (n - 1)` deals is `n (n - 1) · 553/5494`. -/
theorem decks_succ (hTr : (sizeGame 1 2).TransferStatement) (hν : 0 < ν) :
    (sizeGame 1 2).IsEqW wD (10988 * ν + 1)
      (pureS (insertCard (1106 * ν) .check (cards1 (10988 * ν))))
      (pureS (insertCard (1106 * ν) (.fold, .fold) (cards2 (10988 * ν)))) ∧
    (sizeGame 1 2).payW wD (10988 * ν + 1)
      (pureS (insertCard (1106 * ν) .check (cards1 (10988 * ν))))
      (pureS (insertCard (1106 * ν) (.fold, .fold) (cards2 (10988 * ν)))) =
      (10988 * ν + 1) * (10988 * ν) * (553 / 5494) := by
  have hS : 0 < 10988 * ν := by omega
  have hN : 10988 ∣ 10988 * ν := Dvd.intro ν rfl
  have hb : 1106 * ν ≤ 10988 * ν := by omega
  have hS' : (0 : ℝ) < (10988 * ν : ℕ) := Nat.cast_pos.2 hS
  have hR := (decks hTr hν).2
  rw [sizeGame_one_two] at hR ⊢
  -- the inserted card is the hand `B`
  have hB : ((1106 * ν : ℕ) : ℝ) / (10988 * ν : ℕ) = cuts12.B := by
    rw [div_eq_iff hS'.ne']
    push_cast
    norm_num [cuts12]
    ring
  have hB01 : cuts12.B ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [cuts12]
  have b1 : first cuts12 cuts12.B = .check := by
    unfold first
    norm_num [cuts12]
  have b2 : second cuts12 cuts12.B = (.fold, .fold) := by
    unfold second react
    norm_num [cuts12]
  -- the payment of the inserted card to the others
  have hpay : ∀ (p : Plan1) (x y : ℕ), (game 2 3 3 5).pay p (.fold, .fold) x y =
      if p = .check then sg x y else 1 := by
    intro p x y
    cases p <;> simp [HandGame.pay, game, betFold, betStake]
  have hcheck : ∀ (q : Plan2) (x y : ℕ), (game 2 3 3 5).pay .check q x y = sg x y := by
    intro q x y
    simp [HandGame.pay, game]
  have hone : ∀ i, (game 2 3 3 5).pay (cards1 (10988 * ν) i) (.fold, .fold)
      (skipCard (1106 * ν) i) (1106 * ν) = 1 := by
    intro i
    rw [hpay]
    by_cases hi : i < 1106 * ν
    · have hz := (lt_B hν i).2 hi
      refine ite_eq_right ?_
      unfold cards1 strat1 first
      rw [ite_eq_left hz]
      split_ifs <;> simp
    · rw [sg_skipCard_left, ite_eq_right hi, ite_self]
  refine ⟨(HandGame.isEqW_pure_iff _ _ _ _ _).2 ⟨fun x hx p => ?_, fun y hy q => ?_⟩, ?_⟩
  · rcases exists_skipCard hb hx with rfl | ⟨i, hi, rfl⟩
    · rw [insertCard_self, tot1_insert_self _ _ _ _ hb, tot1_insert_self _ _ _ _ hb,
        ← sample2 hS hN,
        tot1_point (η := pureS strat2) _ hS (isStrat_second cuts12) (step2 hS hN) _ hb,
        tot1_point (η := pureS strat2) _ hS (isStrat_second cuts12) (step2 hS hN) _ hb, hB]
      have := first_best solves_cuts12 hB01 p
      rw [b1] at this
      exact mul_le_mul_of_nonneg_left this hS'.le
    · rw [insertCard_skipCard, tot1_insert _ _ _ _ hb, tot1_insert _ _ _ _ hb, hone]
      refine add_le_add ?_ (deck_best1 hS hN p hi)
      rw [hpay]
      split_ifs
      · exact le_of_abs_le (abs_sg_le _ _)
      · exact le_rfl
  · rcases exists_skipCard hb hy with rfl | ⟨i, hi, rfl⟩
    · rw [insertCard_self, tot2_insert_self _ _ _ _ hb, tot2_insert_self _ _ _ _ hb,
        ← sample1 hS hN,
        tot2_point (ξ := pureS strat1) _ hS (isStrat_first cuts12) (step1 hS hN) _ hb,
        tot2_point (ξ := pureS strat1) _ hS (isStrat_first cuts12) (step1 hS hN) _ hb, hB]
      have := second_best solves_cuts12 hB01 q
      rw [b2] at this
      exact mul_le_mul_of_nonneg_left this hS'.le
    · rw [insertCard_skipCard, tot2_insert _ _ _ _ hb, tot2_insert _ _ _ _ hb, hcheck, hcheck]
      exact add_le_add le_rfl (deck_best2 hS hN q hi)
  · have e1 : ∀ j ∈ range (10988 * ν), ∑ q, pureS (cards2 (10988 * ν)) j q *
        (game 2 3 3 5).pay .check q (1106 * ν) (skipCard (1106 * ν) j) =
        2 * (if j < 1106 * ν then 1 else 0) - 1 := by
      intro j _
      rw [sum_pureS (cards2 (10988 * ν)) j fun q => (game 2 3 3 5).pay .check q _ _, hcheck,
        sg_skipCard_right]
      split_ifs <;> norm_num
    have e2 : ∀ i ∈ range (10988 * ν), (game 2 3 3 5).tot1 wD (10988 * ν + 1)
        (pureS (insertCard (1106 * ν) (.fold, .fold) (cards2 (10988 * ν))))
        (insertCard (1106 * ν) .check (cards1 (10988 * ν)) (skipCard (1106 * ν) i))
        (skipCard (1106 * ν) i) =
        1 + (game 2 3 3 5).tot1 wD (10988 * ν) (pureS (cards2 (10988 * ν)))
          (cards1 (10988 * ν) i) i := by
      intro i _
      rw [insertCard_skipCard, tot1_insert _ _ _ _ hb, hone]
    rw [HandGame.payW_pure1] at hR ⊢
    rw [sum_skipCard _ hb, insertCard_self, tot1_insert_self _ _ _ _ hb, sum_congr rfl e1,
      sum_congr rfl e2, sum_add_distrib, hR, sum_sub_distrib, ← mul_sum, sum_ite_lt hb]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring

/-- The first player's totals over the deals of the decks of `10988` and `10989` cards. -/
theorem decks_totals (hTr : (sizeGame 1 2).TransferStatement) :
    (sizeGame 1 2).payW wD 10988 (pureS (cards1 10988)) (pureS (cards2 10988)) = 12151622 ∧
    (sizeGame 1 2).payW wD 10989 (pureS (insertCard 1106 .check (cards1 10988)))
      (pureS (insertCard 1106 (.fold, .fold) (cards2 10988))) = 12153834 := by
  have h1 := (decks hTr one_pos).2
  have h2 := (decks_succ hTr one_pos).2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end deck

end VNOpen.BC
