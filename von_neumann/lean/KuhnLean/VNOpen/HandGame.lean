import Mathlib

/-!
# Two-person games of hands

The games of Part IV ("The questions of von Neumann and Morgenstern") and of the chapter on
alternating bids of the paper *Solutions to twenty-eight problems on von Neumann poker* are games
between two players, with simultaneous or alternating bids, in which the payments depend on the
hands only through which is higher. Each player has finitely many plans (what the player does with a
given hand, in every situation of the play). When the plans `p` and `q` meet, the play ends with a
fold, and the first player receives a fixed amount `fold p q`, or with a showdown for the stake
`stake p q`, and the first player receives the stake if the first player's hand is higher, pays it
if it is lower and receives nothing if the hands are equal. So the payment is
`fold p q + stake p q * sg x y`.

A strategy gives a probability vector over the plans for each hand.

* `payC`, `gain1`, `gain2`, `IsEqC`: hands independent and uniform on `[0, 1]`.
* `payW`, `tot1`, `tot2`, `IsEqW`: `n` hands `0, …, n - 1` and deals weighted by `w x y`; payments are
  summed over the deals. `wR` (every pair of hands, equal hands included: hands dealt with
  replacement) and `wD` (pairs of different hands: a deck dealt without replacement) are the two
  cases used.
* `isEqC_of_pointwise`, `IsEqC.ae1`, `IsEqC.ae2`: an equilibrium of the continuous game is a pair of
  strategies that use, at almost every hand, best plans only.
* `isEqW_iff`: the same for finitely many hands, hand by hand.
-/

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen

/-- The sign of the comparison of two hands: `1` if `x` is higher, `-1` if `y` is higher and `0` if
they are equal. -/
def sg {α : Type*} [LinearOrder α] (x y : α) : ℝ := if y < x then 1 else if x < y then -1 else 0

lemma sg_self {α : Type*} [LinearOrder α] (x : α) : sg x x = 0 := by simp [sg]

lemma sg_of_lt {α : Type*} [LinearOrder α] {x y : α} (h : x < y) : sg x y = -1 := by
  simp [sg, h, not_lt.2 h.le]

lemma sg_of_gt {α : Type*} [LinearOrder α] {x y : α} (h : y < x) : sg x y = 1 := by
  simp [sg, h]

lemma sg_swap {α : Type*} [LinearOrder α] (x y : α) : sg y x = -sg x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [sg_of_lt h, sg_of_gt h]; norm_num
  · subst h; simp [sg_self]
  · rw [sg_of_lt h, sg_of_gt h]

lemma abs_sg_le {α : Type*} [LinearOrder α] (x y : α) : |sg x y| ≤ 1 := by
  rcases lt_trichotomy x y with h | h | h
  · rw [sg_of_lt h]; norm_num
  · subst h; simp [sg_self]
  · rw [sg_of_gt h]; norm_num

lemma sg_natCast (x y : ℕ) : sg (x : ℝ) (y : ℝ) = sg x y := by
  simp [sg]

lemma measurable_sg : Measurable fun z : ℝ × ℝ => sg z.1 z.2 := by
  unfold sg
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

/-- A game of two hands: the plans `p` and `q` end with a fixed payment `fold p q` to the first
player (a fold; `0` at a showdown) and a showdown for `stake p q` (`0` at a fold). -/
structure HandGame (P Q : Type*) where
  /-- the payment to the first player when the play ends with a fold -/
  fold : P → Q → ℝ
  /-- the stake of the showdown -/
  stake : P → Q → ℝ

/-- A strategy for hands uniform on `[0, 1]`: a probability vector over the plans for each hand,
depending measurably on the hand. -/
def IsStrat {P : Type*} [Fintype P] (ξ : ℝ → P → ℝ) : Prop :=
  (∀ p, Measurable fun x => ξ x p) ∧ ∀ x, (∀ p, 0 ≤ ξ x p) ∧ ∑ p, ξ x p = 1

/-- A strategy for the hands `0, …, n - 1`: a probability vector over the plans for each hand. -/
def IsMixed {P : Type*} [Fintype P] (n : ℕ) (ξ : ℕ → P → ℝ) : Prop :=
  ∀ x < n, (∀ p, 0 ≤ ξ x p) ∧ ∑ p, ξ x p = 1

/-- The strategy that uses the plan `f x` with the hand `x`. -/
def pureS {α P : Type*} [DecidableEq P] (f : α → P) : α → P → ℝ :=
  fun x p => if f x = p then 1 else 0

lemma pureS_apply {α P : Type*} [DecidableEq P] (f : α → P) (x : α) (p : P) :
    pureS f x p = if f x = p then 1 else 0 := rfl

lemma sum_pureS {α P : Type*} [Fintype P] [DecidableEq P] (f : α → P) (x : α) (g : P → ℝ) :
    ∑ p, pureS f x p * g p = g (f x) := by
  simp [pureS]

lemma isMixed_pureS {P : Type*} [Fintype P] [DecidableEq P] (n : ℕ) (f : ℕ → P) :
    IsMixed n (pureS f) := by
  intro x _
  refine ⟨fun p => by unfold pureS; split_ifs <;> norm_num, by simp [pureS]⟩

lemma isStrat_pureS {P : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace P]
    [MeasurableSingletonClass P] {f : ℝ → P} (hf : Measurable f) : IsStrat (pureS f) := by
  refine ⟨fun p => ?_, fun x => ⟨fun p => by unfold pureS; split_ifs <;> norm_num,
    by simp [pureS]⟩⟩
  exact Measurable.ite (hf (measurableSet_singleton p)) measurable_const measurable_const

/-- A pure strategy is a strategy if, for every plan, the set of hands using it is measurable. -/
lemma isStrat_pureS' {P : Type*} [Fintype P] [DecidableEq P] {f : ℝ → P}
    (hf : ∀ p, MeasurableSet {x | f x = p}) : IsStrat (pureS f) := by
  refine ⟨fun p => ?_, fun x => ⟨fun p => by unfold pureS; split_ifs <;> norm_num,
    by simp [pureS]⟩⟩
  exact Measurable.ite (hf p) measurable_const measurable_const

namespace HandGame

variable {P Q : Type*} [Fintype P] [Fintype Q] (G : HandGame P Q)

/-- The payment to the first player, who holds `x` and uses the plan `p`, when the second holds `y`
and uses the plan `q`. -/
def pay {α : Type*} [LinearOrder α] (p : P) (q : Q) (x y : α) : ℝ :=
  G.fold p q + G.stake p q * sg x y

/-! ## Hands uniform on `[0, 1]` -/

/-- The first player's expected payment, for hands independent and uniform on `[0, 1]`. -/
def payC (ξ : ℝ → P → ℝ) (η : ℝ → Q → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∑ p, ∑ q, ξ x p * η y q * G.pay p q x y

/-- The first player's expected payment with the hand `x` and the plan `p` against `η`. -/
def gain1 (η : ℝ → Q → ℝ) (p : P) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∑ q, η y q * G.pay p q x y

/-- The first player's expected payment, using `ξ`, against the hand `y` and the plan `q` of the
second player. -/
def gain2 (ξ : ℝ → P → ℝ) (q : Q) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∑ p, ξ x p * G.pay p q x y

/-- An equilibrium for hands uniform on `[0, 1]`: each strategy is a best reply to the other among
all strategies. The first player maximises and the second minimises the first player's expected
payment, which at an equilibrium is the value of the game. -/
structure IsEqC (ξ : ℝ → P → ℝ) (η : ℝ → Q → ℝ) : Prop where
  strat1 : IsStrat ξ
  strat2 : IsStrat η
  best1 : ∀ ξ', IsStrat ξ' → G.payC ξ' η ≤ G.payC ξ η
  best2 : ∀ η', IsStrat η' → G.payC ξ η ≤ G.payC ξ η'

/-! ## Finitely many hands -/

/-- The weights of hands dealt with replacement: every pair of hands counts. -/
def _root_.VNOpen.wR : ℕ → ℕ → ℝ := fun _ _ => 1

/-- The weights of a deck dealt without replacement: every pair of different hands counts. -/
def _root_.VNOpen.wD : ℕ → ℕ → ℝ := fun x y => if x = y then 0 else 1

/-- The first player's total payment over the deals of the hands `0, …, n - 1`, weighted by `w`. -/
def payW (w : ℕ → ℕ → ℝ) (n : ℕ) (ξ : ℕ → P → ℝ) (η : ℕ → Q → ℝ) : ℝ :=
  ∑ x ∈ range n, ∑ y ∈ range n, w x y * ∑ p, ∑ q, ξ x p * η y q * G.pay p q x y

/-- The first player's total with the hand `x` and the plan `p` against `η`. -/
def tot1 (w : ℕ → ℕ → ℝ) (n : ℕ) (η : ℕ → Q → ℝ) (p : P) (x : ℕ) : ℝ :=
  ∑ y ∈ range n, w x y * ∑ q, η y q * G.pay p q x y

/-- The first player's total, using `ξ`, against the hand `y` and the plan `q` of the second. -/
def tot2 (w : ℕ → ℕ → ℝ) (n : ℕ) (ξ : ℕ → P → ℝ) (q : Q) (y : ℕ) : ℝ :=
  ∑ x ∈ range n, w x y * ∑ p, ξ x p * G.pay p q x y

/-- An equilibrium for finitely many hands. -/
structure IsEqW (w : ℕ → ℕ → ℝ) (n : ℕ) (ξ : ℕ → P → ℝ) (η : ℕ → Q → ℝ) : Prop where
  mixed1 : IsMixed n ξ
  mixed2 : IsMixed n η
  best1 : ∀ ξ', IsMixed n ξ' → G.payW w n ξ' η ≤ G.payW w n ξ η
  best2 : ∀ η', IsMixed n η' → G.payW w n ξ η ≤ G.payW w n ξ η'

/-- The behaviour `ξ` depends only on which of the intervals `[k/N, (k+1)/N)` contains the hand. -/
def _root_.VNOpen.IsStep {P : Type*} (N : ℕ) (ξ : ℝ → P → ℝ) : Prop :=
  ∀ k < N, ∀ x ∈ Set.Ico ((k : ℝ) / N) ((k + 1) / N), ξ x = ξ ((k : ℝ) / N)

/-- The strategy for the hands `0, …, S - 1` with which the hand `s` behaves as the hands in
`[s/S, (s+1)/S)` of the strategy `ξ`, if `ξ` is constant there. -/
def _root_.VNOpen.sample {P : Type*} (S : ℕ) (ξ : ℝ → P → ℝ) : ℕ → P → ℝ := fun s => ξ ((s : ℝ) / S)

/-- The statement of the transfer theorem for the game `G`: an equilibrium of the continuous game in
strategies that are constant on the intervals `[k/N, (k+1)/N)` gives, if `N` divides `S`, an
equilibrium of the game with `S` hands dealt with replacement, with the same value. -/
def TransferStatement : Prop :=
  ∀ N S : ℕ, 0 < N → 0 < S → N ∣ S → ∀ (ξ : ℝ → P → ℝ) (η : ℝ → Q → ℝ),
    IsStep N ξ → IsStep N η → G.IsEqC ξ η →
      G.IsEqW wR S (sample S ξ) (sample S η) ∧
        G.payW wR S (sample S ξ) (sample S η) = (S : ℝ) ^ 2 * G.payC ξ η

/-! ### Finitely many hands: reduction to hands -/

section finite

variable (w : ℕ → ℕ → ℝ) (n : ℕ)

lemma payW_eq1 (ξ : ℕ → P → ℝ) (η : ℕ → Q → ℝ) :
    G.payW w n ξ η = ∑ x ∈ range n, ∑ p, ξ x p * G.tot1 w n η p x := by
  unfold payW tot1
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun y _ => sum_congr rfl fun q _ => ?_
  ring

lemma payW_eq2 (ξ : ℕ → P → ℝ) (η : ℕ → Q → ℝ) :
    G.payW w n ξ η = ∑ y ∈ range n, ∑ q, η y q * G.tot2 w n ξ q y := by
  unfold payW tot2
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

variable [DecidableEq P] [DecidableEq Q]

lemma payW_pure1 (s : ℕ → P) (η : ℕ → Q → ℝ) :
    G.payW w n (pureS s) η = ∑ x ∈ range n, G.tot1 w n η (s x) x := by
  rw [payW_eq1]
  exact sum_congr rfl fun x _ => sum_pureS s x _

lemma payW_pure2 (ξ : ℕ → P → ℝ) (t : ℕ → Q) :
    G.payW w n ξ (pureS t) = ∑ y ∈ range n, G.tot2 w n ξ (t y) y := by
  rw [payW_eq2]
  exact sum_congr rfl fun x _ => sum_pureS t x _

lemma tot1_pure (t : ℕ → Q) (p : P) (x : ℕ) :
    G.tot1 w n (pureS t) p x = ∑ y ∈ range n, w x y * G.pay p (t y) x y := by
  unfold tot1
  exact sum_congr rfl fun y _ => by rw [sum_pureS t y fun q => G.pay p q x y]

lemma tot2_pure (s : ℕ → P) (q : Q) (y : ℕ) :
    G.tot2 w n (pureS s) q y = ∑ x ∈ range n, w x y * G.pay (s x) q x y := by
  unfold tot2
  exact sum_congr rfl fun x _ => by rw [sum_pureS s x fun p => G.pay p q x y]

/-- A probability vector supported on the maximisers of `f` gives `∑ p f ≥` every other average. -/
private lemma avg_le {P : Type*} [Fintype P] {a b f : P → ℝ} (ha : (∀ p, 0 ≤ a p) ∧ ∑ p, a p = 1)
    (hb : (∀ p, 0 ≤ b p) ∧ ∑ p, b p = 1) (h : ∀ p, b p ≠ 0 → ∀ p', f p' ≤ f p) :
    ∑ p, a p * f p ≤ ∑ p, b p * f p := by
  have hne : (univ : Finset P).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have := hb.2
    rw [h0] at this; simp at this
  obtain ⟨m, -, hm⟩ := exists_max_image univ f hne
  have h1 : ∑ p, a p * f p ≤ f m := by
    calc ∑ p, a p * f p ≤ ∑ p, a p * f m :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hm p (mem_univ _)) (ha.1 p)
      _ = f m := by rw [← sum_mul, ha.2, one_mul]
  have h2 : ∑ p, b p * f p = f m := by
    calc ∑ p, b p * f p = ∑ p, b p * f m := by
          refine sum_congr rfl fun p _ => ?_
          by_cases h0 : b p = 0
          · rw [h0]; ring
          · rw [le_antisymm (hm p (mem_univ _)) (h p h0 m)]
      _ = f m := by rw [← sum_mul, hb.2, one_mul]
  linarith

/-- **Reduction to hands.** A pair of strategies is an equilibrium if and only if, hand by hand,
each player uses only plans that are best for that hand. -/
theorem isEqW_iff (ξ : ℕ → P → ℝ) (η : ℕ → Q → ℝ) :
    G.IsEqW w n ξ η ↔ IsMixed n ξ ∧ IsMixed n η ∧
      (∀ x < n, ∀ p, ξ x p ≠ 0 → ∀ p', G.tot1 w n η p' x ≤ G.tot1 w n η p x) ∧
      (∀ y < n, ∀ q, η y q ≠ 0 → ∀ q', G.tot2 w n ξ q y ≤ G.tot2 w n ξ q' y) := by
  constructor
  · rintro ⟨hξ, hη, h1, h2⟩
    refine ⟨hξ, hη, fun x hx p hp p' => ?_, fun y hy q hq q' => ?_⟩
    · by_contra hlt
      push Not at hlt
      have hpp : p ≠ p' := by rintro rfl; exact lt_irrefl _ hlt
      -- move the mass of `p` to `p'` at the hand `x`
      let v : P → ℝ := fun r => if r = p then 0 else if r = p' then ξ x p + ξ x p' else ξ x r
      have hp0 : 0 < ξ x p := lt_of_le_of_ne ((hξ x hx).1 p) (Ne.symm hp)
      have hsplit : ∀ f : P → ℝ, ∑ r, v r * f r = ∑ r, ξ x r * f r + ξ x p * (f p' - f p) := by
        intro f
        have e : ∀ r, v r * f r = ξ x r * f r + ((if r = p' then ξ x p * f p' else 0) -
            (if r = p then ξ x p * f p else 0)) := by
          intro r
          by_cases hr : r = p
          · subst hr; simp [v, hpp]
          · by_cases hr' : r = p'
            · subst hr'; simp [v, hr]; ring
            · simp [v, hr, hr']
        simp_rw [e]
        rw [sum_add_distrib, sum_sub_distrib]
        simp; ring
      have hv : IsMixed n (Function.update ξ x v) := by
        intro z hz
        by_cases hzx : z = x
        · subst hzx
          rw [Function.update_self]
          refine ⟨fun r => ?_, ?_⟩
          · simp only [v]
            split_ifs
            · exact le_rfl
            · exact add_nonneg ((hξ z hz).1 p) ((hξ z hz).1 p')
            · exact (hξ z hz).1 r
          · have := hsplit fun _ => 1
            simp only [mul_one, sub_self, mul_zero, add_zero] at this
            rw [this]; exact (hξ z hz).2
        · rw [Function.update_of_ne hzx]; exact hξ z hz
      have := h1 _ hv
      rw [payW_eq1, payW_eq1] at this
      have hx' : x ∈ range n := mem_range.2 hx
      rw [← add_sum_erase _ _ hx', ← add_sum_erase _ _ hx'] at this
      have he : ∑ z ∈ (range n).erase x, ∑ r, Function.update ξ x v z r * G.tot1 w n η r z =
          ∑ z ∈ (range n).erase x, ∑ r, ξ z r * G.tot1 w n η r z := by
        refine sum_congr rfl fun z hz => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hz)]
      rw [he, Function.update_self, hsplit] at this
      have : 0 < ξ x p * (G.tot1 w n η p' x - G.tot1 w n η p x) :=
        mul_pos hp0 (by linarith)
      linarith
    · by_contra hlt
      push Not at hlt
      have hqq : q ≠ q' := by rintro rfl; exact lt_irrefl _ hlt
      let v : Q → ℝ := fun r => if r = q then 0 else if r = q' then η y q + η y q' else η y r
      have hq0 : 0 < η y q := lt_of_le_of_ne ((hη y hy).1 q) (Ne.symm hq)
      have hsplit : ∀ f : Q → ℝ, ∑ r, v r * f r = ∑ r, η y r * f r + η y q * (f q' - f q) := by
        intro f
        have e : ∀ r, v r * f r = η y r * f r + ((if r = q' then η y q * f q' else 0) -
            (if r = q then η y q * f q else 0)) := by
          intro r
          by_cases hr : r = q
          · subst hr; simp [v, hqq]
          · by_cases hr' : r = q'
            · subst hr'; simp [v, hr]; ring
            · simp [v, hr, hr']
        simp_rw [e]
        rw [sum_add_distrib, sum_sub_distrib]
        simp; ring
      have hv : IsMixed n (Function.update η y v) := by
        intro z hz
        by_cases hzx : z = y
        · subst hzx
          rw [Function.update_self]
          refine ⟨fun r => ?_, ?_⟩
          · simp only [v]
            split_ifs
            · exact le_rfl
            · exact add_nonneg ((hη z hz).1 q) ((hη z hz).1 q')
            · exact (hη z hz).1 r
          · have := hsplit fun _ => 1
            simp only [mul_one, sub_self, mul_zero, add_zero] at this
            rw [this]; exact (hη z hz).2
        · rw [Function.update_of_ne hzx]; exact hη z hz
      have := h2 _ hv
      rw [payW_eq2, payW_eq2] at this
      have hy' : y ∈ range n := mem_range.2 hy
      rw [← add_sum_erase _ _ hy', ← add_sum_erase _ _ hy'] at this
      have he : ∑ z ∈ (range n).erase y, ∑ r, Function.update η y v z r * G.tot2 w n ξ r z =
          ∑ z ∈ (range n).erase y, ∑ r, η z r * G.tot2 w n ξ r z := by
        refine sum_congr rfl fun z hz => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hz)]
      rw [he, Function.update_self, hsplit] at this
      have : 0 < η y q * (G.tot2 w n ξ q y - G.tot2 w n ξ q' y) :=
        mul_pos hq0 (by linarith)
      linarith
  · rintro ⟨hξ, hη, h1, h2⟩
    refine ⟨hξ, hη, fun ξ' hξ' => ?_, fun η' hη' => ?_⟩
    · rw [payW_eq1, payW_eq1]
      refine sum_le_sum fun x hx => ?_
      have hx := mem_range.1 hx
      exact avg_le (hξ' x hx) (hξ x hx) fun p hp p' => h1 x hx p hp p'
    · rw [payW_eq2, payW_eq2]
      refine sum_le_sum fun y hy => ?_
      have hy := mem_range.1 hy
      have := avg_le (f := fun q => -G.tot2 w n ξ q y) (hη' y hy) (hη y hy)
        fun q hq q' => neg_le_neg (h2 y hy q hq q')
      simp only [mul_neg, sum_neg_distrib] at this
      linarith

/-- Pure strategies form an equilibrium if and only if, hand by hand, the plan of each player is at
least as good as each of that player's other plans. -/
theorem isEqW_pure_iff (s : ℕ → P) (t : ℕ → Q) :
    G.IsEqW w n (pureS s) (pureS t) ↔
      (∀ x < n, ∀ p, G.tot1 w n (pureS t) p x ≤ G.tot1 w n (pureS t) (s x) x) ∧
      (∀ y < n, ∀ q, G.tot2 w n (pureS s) (t y) y ≤ G.tot2 w n (pureS s) q y) := by
  rw [isEqW_iff]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun x hx p => h1 x hx (s x) (by simp [pureS]) p,
      fun y hy q => h2 y hy (t y) (by simp [pureS]) q⟩
  · rintro ⟨h1, h2⟩
    refine ⟨isMixed_pureS n s, isMixed_pureS n t, fun x hx p hp p' => ?_, fun y hy q hq q' => ?_⟩
    · have : s x = p := by by_contra h0; exact hp (by simp [pureS, h0])
      exact this ▸ h1 x hx p'
    · have : t y = q := by by_contra h0; exact hq (by simp [pureS, h0])
      exact this ▸ h2 y hy q'

/-- On a deck the own hand of the other player is missing, which changes the total only by the
payments without a showdown. -/
lemma tot1_wD (η : ℕ → Q → ℝ) (p : P) {x : ℕ} (hx : x < n) :
    G.tot1 wD n η p x = G.tot1 wR n η p x - ∑ q, η x q * G.fold p q := by
  unfold tot1 wD wR
  rw [← add_sum_erase _ _ (mem_range.2 hx), ← add_sum_erase (range n) (fun y => (1 : ℝ) * _)
    (mem_range.2 hx)]
  have e : ∑ y ∈ (range n).erase x, (if x = y then (0 : ℝ) else 1) * ∑ q, η y q * G.pay p q x y =
      ∑ y ∈ (range n).erase x, (1 : ℝ) * ∑ q, η y q * G.pay p q x y := by
    refine sum_congr rfl fun y hy => ?_
    rw [ite_eq_right (ne_of_mem_erase hy).symm]
  rw [e]
  simp [pay, sg_self]

lemma tot2_wD (ξ : ℕ → P → ℝ) (q : Q) {y : ℕ} (hy : y < n) :
    G.tot2 wD n ξ q y = G.tot2 wR n ξ q y - ∑ p, ξ y p * G.fold p q := by
  unfold tot2 wD wR
  rw [← add_sum_erase _ _ (mem_range.2 hy), ← add_sum_erase (range n) (fun x => (1 : ℝ) * _)
    (mem_range.2 hy)]
  have e : ∑ x ∈ (range n).erase y, (if x = y then (0 : ℝ) else 1) * ∑ p, ξ x p * G.pay p q x y =
      ∑ x ∈ (range n).erase y, (1 : ℝ) * ∑ p, ξ x p * G.pay p q x y := by
    refine sum_congr rfl fun x hx => ?_
    rw [ite_eq_right (ne_of_mem_erase hx)]
  rw [e]
  simp [pay, sg_self]

end finite

/-! ### Hands uniform on `[0, 1]`: reduction to hands -/

section continuous

/-- The restriction of the Lebesgue measure to the hands. -/
abbrev _root_.VNOpen.μ01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

lemma _root_.VNOpen.integral01 (f : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, f x = ∫ x, f x ∂μ01 :=
  intervalIntegral.integral_of_le zero_le_one

variable {G}

lemma _root_.VNOpen.IsStrat.abs_le {P : Type*} [Fintype P] {ξ : ℝ → P → ℝ} (h : IsStrat ξ) (x : ℝ)
    (p : P) : |ξ x p| ≤ 1 := by
  rw [abs_of_nonneg ((h.2 x).1 p), ← (h.2 x).2]
  exact single_le_sum (f := ξ x) (fun q _ => (h.2 x).1 q) (mem_univ p)

lemma abs_pay_le (G : HandGame P Q) {α : Type*} [LinearOrder α] (p : P) (q : Q) (x y : α) :
    |G.pay p q x y| ≤ |G.fold p q| + |G.stake p q| := by
  unfold pay
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  calc |G.stake p q| * |sg x y| ≤ |G.stake p q| * 1 :=
        mul_le_mul_of_nonneg_left (abs_sg_le x y) (abs_nonneg _)
    _ = _ := mul_one _

lemma measurable_pay (G : HandGame P Q) (p : P) (q : Q) :
    Measurable fun z : ℝ × ℝ => G.pay p q z.1 z.2 := by
  unfold pay
  exact measurable_const.add (measurable_const.mul measurable_sg)

/-- A bound for all payments. -/
def bound (G : HandGame P Q) : ℝ := ∑ p, ∑ q, (|G.fold p q| + |G.stake p q|)

lemma abs_pay_le_bound (G : HandGame P Q) {α : Type*} [LinearOrder α] (p : P) (q : Q) (x y : α) :
    |G.pay p q x y| ≤ G.bound := by
  refine (abs_pay_le G p q x y).trans ?_
  unfold bound
  calc |G.fold p q| + |G.stake p q| ≤ ∑ q, (|G.fold p q| + |G.stake p q|) :=
        single_le_sum (f := fun q => |G.fold p q| + |G.stake p q|)
          (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ q)
    _ ≤ _ := single_le_sum (f := fun p => ∑ q, (|G.fold p q| + |G.stake p q|))
          (fun p _ => sum_nonneg fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ p)

lemma bound_nonneg (G : HandGame P Q) : 0 ≤ G.bound :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A weighted average of numbers bounded by `B` in absolute value is bounded by `B`. -/
lemma abs_avg_le {P : Type*} [Fintype P] {a f : P → ℝ} {B : ℝ}
    (ha : (∀ p, 0 ≤ a p) ∧ ∑ p, a p = 1) (hf : ∀ p, |f p| ≤ B) : |∑ p, a p * f p| ≤ B := by
  calc |∑ p, a p * f p| ≤ ∑ p, |a p * f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, a p * B := sum_le_sum fun p _ => by
        rw [abs_mul, abs_of_nonneg (ha.1 p)]
        exact mul_le_mul_of_nonneg_left (hf p) (ha.1 p)
    _ = B := by rw [← sum_mul, ha.2, one_mul]

variable (G)

lemma measurable_kernel1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) :
    Measurable fun z : ℝ × ℝ => ∑ q, η z.2 q * G.pay p q z.1 z.2 :=
  Finset.measurable_sum _ fun q _ => ((hη.1 q).comp measurable_snd).mul (measurable_pay G p q)

lemma measurable_kernel2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) :
    Measurable fun z : ℝ × ℝ => ∑ p, ξ z.1 p * G.pay p q z.1 z.2 :=
  Finset.measurable_sum _ fun p _ => ((hξ.1 p).comp measurable_fst).mul (measurable_pay G p q)

lemma measurable_gain1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) : Measurable (G.gain1 η p) := by
  have : G.gain1 η p = fun x => ∫ y, ∑ q, η y q * G.pay p q x y ∂μ01 := by
    funext x; exact integral01 _
  rw [this]
  exact (measurable_kernel1 G hη p).stronglyMeasurable.integral_prod_right.measurable

lemma measurable_gain2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) : Measurable (G.gain2 ξ q) := by
  have : G.gain2 ξ q = fun y => ∫ x, ∑ p, ξ x p * G.pay p q x y ∂μ01 := by
    funext x; exact integral01 _
  rw [this]
  exact (measurable_kernel2 G hξ q).stronglyMeasurable.integral_prod_left.measurable

lemma abs_gain1_le {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) (x : ℝ) : |G.gain1 η p x| ≤ G.bound := by
  unfold gain1
  rw [integral01]
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ y, |∑ q, η y q * G.pay p q x y| ∂μ01 ≤ ∫ _y, G.bound ∂μ01 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (integrable_const _)
      (ae_of_all _ fun y => abs_avg_le (hη.2 y) fun q => abs_pay_le_bound G p q x y)
  refine this.trans ?_
  simp

lemma abs_gain2_le {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) (y : ℝ) : |G.gain2 ξ q y| ≤ G.bound := by
  unfold gain2
  rw [integral01]
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ x, |∑ p, ξ x p * G.pay p q x y| ∂μ01 ≤ ∫ _y, G.bound ∂μ01 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (integrable_const _)
      (ae_of_all _ fun x => abs_avg_le (hξ.2 x) fun p => abs_pay_le_bound G p q x y)
  refine this.trans ?_
  simp

lemma integrable_of_bdd01 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f μ01 :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using h x)

lemma integrable_mul_gain1 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η)
    (p p' : P) : Integrable (fun x => ξ x p * G.gain1 η p' x) μ01 := by
  refine integrable_of_bdd01 ((hξ.1 p).mul (measurable_gain1 G hη p')) G.bound fun x => ?_
  rw [abs_mul]
  calc |ξ x p| * |G.gain1 η p' x| ≤ 1 * G.bound :=
        mul_le_mul (hξ.abs_le x p) (abs_gain1_le G hη p' x) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma integrable_mul_gain2 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η)
    (q q' : Q) : Integrable (fun y => η y q * G.gain2 ξ q' y) μ01 := by
  refine integrable_of_bdd01 ((hη.1 q).mul (measurable_gain2 G hξ q')) G.bound fun x => ?_
  rw [abs_mul]
  calc |η x q| * |G.gain2 ξ q' x| ≤ 1 * G.bound :=
        mul_le_mul (hη.abs_le x q) (abs_gain2_le G hξ q' x) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma measurable_sg_left (y : ℝ) : Measurable fun x : ℝ => sg x y := by
  unfold sg
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma measurable_sg_right (x : ℝ) : Measurable fun y : ℝ => sg x y := by
  unfold sg
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma measurable_slice1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) (x : ℝ) :
    Measurable fun y => ∑ q, η y q * G.pay p q x y :=
  Finset.measurable_sum _ fun q _ => (hη.1 q).mul
    (measurable_const.add (measurable_const.mul (measurable_sg_right x)))

lemma measurable_slice2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) (y : ℝ) :
    Measurable fun x => ∑ p, ξ x p * G.pay p q x y :=
  Finset.measurable_sum _ fun p _ => (hξ.1 p).mul
    (measurable_const.add (measurable_const.mul (measurable_sg_left y)))

lemma integrable_slice1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) (x : ℝ) :
    Integrable (fun y => ∑ q, η y q * G.pay p q x y) μ01 :=
  integrable_of_bdd01 (measurable_slice1 G hη p x) G.bound
    fun y => abs_avg_le (hη.2 y) fun q => abs_pay_le_bound G p q x y

lemma integrable_slice2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) (y : ℝ) :
    Integrable (fun x => ∑ p, ξ x p * G.pay p q x y) μ01 :=
  integrable_of_bdd01 (measurable_slice2 G hξ q y) G.bound
    fun x => abs_avg_le (hξ.2 x) fun p => abs_pay_le_bound G p q x y

/-- The inner integral of `payC`, for a fixed hand of the first player. -/
lemma inner1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (a : P → ℝ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, ∑ p, ∑ q, a p * η y q * G.pay p q x y = ∑ p, a p * G.gain1 η p x := by
  have hi := fun p => integrable_slice1 G hη p x
  have e : ∀ y, ∑ p, ∑ q, a p * η y q * G.pay p q x y =
      ∑ p, a p * ∑ q, η y q * G.pay p q x y := by
    intro y
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have h1 : ∫ y in (0 : ℝ)..1, ∑ p, ∑ q, a p * η y q * G.pay p q x y =
      ∫ y, ∑ p, a p * ∑ q, η y q * G.pay p q x y ∂μ01 := by
    rw [integral01]
    exact integral_congr_ae (ae_of_all _ e)
  rw [h1, integral_finsetSum _ fun p _ => (hi p).const_mul (a p)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_const_mul]
  unfold gain1
  rw [integral01]

/-- The inner integral of `payC`, for a fixed hand of the second player. -/
lemma inner2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (b : Q → ℝ) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, ∑ p, ∑ q, ξ x p * b q * G.pay p q x y = ∑ q, b q * G.gain2 ξ q y := by
  have hi := fun q => integrable_slice2 G hξ q y
  have e : ∀ x, ∑ p, ∑ q, ξ x p * b q * G.pay p q x y =
      ∑ q, b q * ∑ p, ξ x p * G.pay p q x y := by
    intro x
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have h1 : ∫ x in (0 : ℝ)..1, ∑ p, ∑ q, ξ x p * b q * G.pay p q x y =
      ∫ x, ∑ q, b q * ∑ p, ξ x p * G.pay p q x y ∂μ01 := by
    rw [integral01]
    exact integral_congr_ae (ae_of_all _ e)
  rw [h1, integral_finsetSum _ fun q _ => (hi q).const_mul (b q)]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  unfold gain2
  rw [integral01]

lemma payC_eq1 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hη : IsStrat η) :
    G.payC ξ η = ∫ x in (0 : ℝ)..1, ∑ p, ξ x p * G.gain1 η p x := by
  unfold payC
  exact intervalIntegral.integral_congr fun x _ => inner1 G hη (ξ x) x

lemma payC_eq2 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η) :
    G.payC ξ η = ∫ y in (0 : ℝ)..1, ∑ q, η y q * G.gain2 ξ q y := by
  have hm : Measurable fun z : ℝ × ℝ => ∑ p, ∑ q, ξ z.1 p * η z.2 q * G.pay p q z.1 z.2 :=
    Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ =>
      (((hξ.1 p).comp measurable_fst).mul ((hη.1 q).comp measurable_snd)).mul
        (measurable_pay G p q)
  have hb : ∀ z : ℝ × ℝ, |∑ p, ∑ q, ξ z.1 p * η z.2 q * G.pay p q z.1 z.2| ≤ G.bound := by
    intro z
    have e : ∑ p, ∑ q, ξ z.1 p * η z.2 q * G.pay p q z.1 z.2 =
        ∑ p, ξ z.1 p * ∑ q, η z.2 q * G.pay p q z.1 z.2 := by
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [e]
    exact abs_avg_le (hξ.2 z.1) fun p => abs_avg_le (hη.2 z.2) fun q =>
      abs_pay_le_bound G p q z.1 z.2
  have hint : Integrable (Function.uncurry fun x y =>
      ∑ p, ∑ q, ξ x p * η y q * G.pay p q x y) (μ01.prod μ01) :=
    Integrable.mono' (integrable_const G.bound) hm.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, Function.uncurry] using hb z)
  have h1 : G.payC ξ η = ∫ x, ∫ y, ∑ p, ∑ q, ξ x p * η y q * G.pay p q x y ∂μ01 ∂μ01 := by
    unfold payC
    rw [integral01]
    exact integral_congr_ae (ae_of_all _ fun x => integral01 _)
  rw [h1, integral_integral_swap hint, integral01]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have := inner2 G hξ (η y) y
  rw [integral01] at this
  exact this

variable [DecidableEq P] [DecidableEq Q]

/-- **Best replies hand by hand suffice.** If each player uses, with every hand of `[0, 1]`, only
plans that are best with this hand, the strategies form an equilibrium. -/
theorem isEqC_of_pointwise {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ p, ξ x p ≠ 0 → ∀ p', G.gain1 η p' x ≤ G.gain1 η p x)
    (h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ q, η y q ≠ 0 → ∀ q', G.gain2 ξ q y ≤ G.gain2 ξ q' y) :
    G.IsEqC ξ η := by
  refine ⟨hξ, hη, fun ξ' hξ' => ?_, fun η' hη' => ?_⟩
  · rw [payC_eq1 G hη, payC_eq1 G hη, integral01, integral01]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx => ?_
    · exact integrable_finsetSum _ fun p _ => integrable_mul_gain1 G hξ' hη p p
    · exact integrable_finsetSum _ fun p _ => integrable_mul_gain1 G hξ hη p p
    · exact avg_le (hξ'.2 x) (hξ.2 x) fun p hp p' => h1 x ⟨hx.1.le, hx.2⟩ p hp p'
  · rw [payC_eq2 G hξ hη, payC_eq2 G hξ hη', integral01, integral01]
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun y hy => ?_
    · exact integrable_finsetSum _ fun q _ => integrable_mul_gain2 G hξ hη q q
    · exact integrable_finsetSum _ fun q _ => integrable_mul_gain2 G hξ hη' q q
    · have := avg_le (f := fun q => -G.gain2 ξ q y) (hη'.2 y) (hη.2 y)
        fun q hq q' => neg_le_neg (h2 y ⟨hy.1.le, hy.2⟩ q hq q')
      simp only [mul_neg, sum_neg_distrib] at this
      linarith

/-! ### The gains through the integrals of the strategies -/

lemma intervalIntegrable_strat {P : Type*} [Fintype P] {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (p : P)
    (a b : ℝ) : IntervalIntegrable (fun x => ξ x p) volume a b := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (1 : ℝ)) (hξ.1 p).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hξ.abs_le x p)

lemma intervalIntegrable_mul_sg {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x a b : ℝ) :
    IntervalIntegrable (fun y => f y * sg x y) volume a b := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (1 : ℝ))
    (hf.mul (measurable_sg_right x)).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f y| * |sg x y| ≤ 1 * 1 := mul_le_mul (hb y) (abs_sg_le x y) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)

/-- The integral of `f` against the sign of the comparison with `x ∈ [0, 1]`. -/
lemma integral_mul_sg {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {x : ℝ} :
    ∫ y in (0 : ℝ)..1, f y * sg x y =
      if x ≤ 0 then -∫ y in (0 : ℝ)..1, f y else if 1 ≤ x then ∫ y in (0 : ℝ)..1, f y
      else (∫ y in (0 : ℝ)..x, f y) - ∫ y in x..(1 : ℝ), f y := by
  have hne : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
  split_ifs with h0 h1
  · rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with y hy hyI
    rw [Set.uIoc_of_le zero_le_one] at hyI
    rw [sg_of_lt (lt_of_le_of_lt h0 hyI.1)]; ring
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with y hy hyI
    rw [Set.uIoc_of_le zero_le_one] at hyI
    rw [sg_of_gt (lt_of_le_of_ne (hyI.2.trans h1) hy)]; ring
  · push Not at h0 h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (intervalIntegrable_mul_sg hf hb x 0 x) (intervalIntegrable_mul_sg hf hb x x 1)]
    have e1 : ∫ y in (0 : ℝ)..x, f y * sg x y = ∫ y in (0 : ℝ)..x, f y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with y hy hyI
      rw [Set.uIoc_of_le h0.le] at hyI
      rw [sg_of_gt (lt_of_le_of_ne hyI.2 hy)]; ring
    have e2 : ∫ y in x..(1 : ℝ), f y * sg x y = -∫ y in x..(1 : ℝ), f y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with y hy hyI
      rw [Set.uIoc_of_le h1.le] at hyI
      rw [sg_of_lt hyI.1]; ring
    rw [e1, e2]; ring

/-- The same for `x ∈ [0, 1]`. -/
lemma integral_mul_sg' {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, f y * sg x y = (∫ y in (0 : ℝ)..x, f y) - ∫ y in x..(1 : ℝ), f y := by
  rw [integral_mul_sg hf hb]
  split_ifs with h0 h1
  · have : x = 0 := le_antisymm h0 hx.1
    subst this; simp
  · have : x = 1 := le_antisymm hx.2 h1
    subst this; simp
  · rfl

/-- The first player's gain with the hand `x` and the plan `p`. -/
lemma gain1_eq {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    G.gain1 η p x = ∑ q, (G.fold p q * (∫ y in (0 : ℝ)..1, η y q) +
      G.stake p q * ((∫ y in (0 : ℝ)..x, η y q) - ∫ y in x..(1 : ℝ), η y q)) := by
  unfold gain1
  have e : ∀ y, ∑ q, η y q * G.pay p q x y =
      ∑ q, (G.fold p q * η y q + G.stake p q * (η y q * sg x y)) := by
    intro y
    refine sum_congr rfl fun q _ => ?_
    unfold pay; ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_add ((intervalIntegrable_strat hη q 0 1).const_mul _)
      ((intervalIntegrable_mul_sg (hη.1 q) (fun x => hη.abs_le x q) x 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_sg' (hη.1 q) (fun x => hη.abs_le x q) hx]
  · intro q _
    exact ((intervalIntegrable_strat hη q 0 1).const_mul _).add
      ((intervalIntegrable_mul_sg (hη.1 q) (fun x => hη.abs_le x q) x 0 1).const_mul _)

/-- The first player's expected payment against the hand `y` and the plan `q` of the second. -/
lemma gain2_eq {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    G.gain2 ξ q y = ∑ p, (G.fold p q * (∫ x in (0 : ℝ)..1, ξ x p) +
      G.stake p q * ((∫ x in y..(1 : ℝ), ξ x p) - ∫ x in (0 : ℝ)..y, ξ x p)) := by
  unfold gain2
  have e : ∀ x, ∑ p, ξ x p * G.pay p q x y =
      ∑ p, (G.fold p q * ξ x p + -G.stake p q * (ξ x p * sg y x)) := by
    intro x
    refine sum_congr rfl fun p _ => ?_
    unfold pay; rw [sg_swap x y]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_add ((intervalIntegrable_strat hξ p 0 1).const_mul _)
      ((intervalIntegrable_mul_sg (hξ.1 p) (fun x => hξ.abs_le x p) y 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_mul_sg' (hξ.1 p) (fun x => hξ.abs_le x p) hy]
    ring
  · intro p _
    exact ((intervalIntegrable_strat hξ p 0 1).const_mul _).add
      ((intervalIntegrable_mul_sg (hξ.1 p) (fun x => hξ.abs_le x p) y 0 1).const_mul _)

lemma continuous_primitive_strat {P : Type*} [Fintype P] {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (p : P)
    (a : ℝ) : Continuous fun x => ∫ y in a..x, ξ y p :=
  intervalIntegral.continuous_primitive (fun u v => intervalIntegrable_strat hξ p u v) a

lemma continuous_primitive_strat' {P : Type*} [Fintype P] {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (p : P)
    (b : ℝ) : Continuous fun x => ∫ y in x..b, ξ y p := by
  simp_rw [intervalIntegral.integral_symm b]
  exact (continuous_primitive_strat hξ p b).neg

lemma continuousOn_gain1 {η : ℝ → Q → ℝ} (hη : IsStrat η) (p : P) :
    ContinuousOn (G.gain1 η p) (Set.Icc 0 1) := by
  refine ContinuousOn.congr (f := fun x => ∑ q, (G.fold p q * (∫ y in (0 : ℝ)..1, η y q) +
      G.stake p q * ((∫ y in (0 : ℝ)..x, η y q) - ∫ y in x..(1 : ℝ), η y q))) ?_
    fun x hx => gain1_eq G hη p hx
  refine Continuous.continuousOn (continuous_finsetSum _ fun q _ => ?_)
  exact continuous_const.add (continuous_const.mul
    ((continuous_primitive_strat hη q 0).sub (continuous_primitive_strat' hη q 1)))

lemma continuousOn_gain2 {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ) (q : Q) :
    ContinuousOn (G.gain2 ξ q) (Set.Icc 0 1) := by
  refine ContinuousOn.congr (f := fun y => ∑ p, (G.fold p q * (∫ x in (0 : ℝ)..1, ξ x p) +
      G.stake p q * ((∫ x in y..(1 : ℝ), ξ x p) - ∫ x in (0 : ℝ)..y, ξ x p))) ?_
    fun y hy => gain2_eq G hξ q hy
  refine Continuous.continuousOn (continuous_finsetSum _ fun p _ => ?_)
  exact continuous_const.add (continuous_const.mul
    ((continuous_primitive_strat' hξ p 1).sub (continuous_primitive_strat hξ p 0)))

/-! ### The converse: almost every hand uses best plans only -/

/-- The game seen by the second player. -/
def swap (G : HandGame P Q) : HandGame Q P where
  fold q p := -G.fold p q
  stake q p := G.stake p q

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
lemma swap_pay {α : Type*} [LinearOrder α] (p : P) (q : Q) (x y : α) :
    G.swap.pay q p y x = -G.pay p q x y := by
  unfold pay swap
  simp only
  rw [sg_swap x y]; ring

lemma swap_gain1 (ξ : ℝ → P → ℝ) (q : Q) (y : ℝ) : G.swap.gain1 ξ q y = -G.gain2 ξ q y := by
  unfold gain1 gain2
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [swap_pay, mul_neg, sum_neg_distrib]

lemma swap_payC {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η) :
    G.swap.payC η ξ = -G.payC ξ η := by
  rw [payC_eq1 G.swap hξ, payC_eq2 G hξ hη, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [swap_gain1, mul_neg, sum_neg_distrib]

variable {G}

lemma IsEqC.swap {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (h : G.IsEqC ξ η) : G.swap.IsEqC η ξ := by
  refine ⟨h.strat2, h.strat1, fun η' hη' => ?_, fun ξ' hξ' => ?_⟩
  · rw [swap_payC G h.strat1 hη', swap_payC G h.strat1 h.strat2]
    exact neg_le_neg (h.best2 η' hη')
  · rw [swap_payC G hξ' h.strat2, swap_payC G h.strat1 h.strat2]
    exact neg_le_neg (h.best1 ξ' hξ')

/-- At an equilibrium the first player uses, with almost every hand, only best plans. -/
theorem IsEqC.ae1 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (h : G.IsEqC ξ η) :
    ∀ᵐ x ∂μ01, ∀ p, ξ x p ≠ 0 → ∀ p', G.gain1 η p' x ≤ G.gain1 η p x := by
  have hξ := h.strat1
  have hη := h.strat2
  have key : ∀ p p', ∀ᵐ x ∂μ01, ξ x p ≠ 0 → G.gain1 η p' x ≤ G.gain1 η p x := by
    intro p p'
    by_cases hpp : p = p'
    · subst hpp; exact ae_of_all _ fun x _ => le_rfl
    set E : Set ℝ := {x | G.gain1 η p x < G.gain1 η p' x} with hE
    have hEm : MeasurableSet E :=
      measurableSet_lt (measurable_gain1 G hη p) (measurable_gain1 G hη p')
    classical
    let ξ' : ℝ → P → ℝ := fun x r => if x ∈ E then
      (if r = p then 0 else if r = p' then ξ x p + ξ x p' else ξ x r) else ξ x r
    have hsplit : ∀ x, ∀ f : P → ℝ, ∑ r, ξ' x r * f r =
        ∑ r, ξ x r * f r + E.indicator (fun x => ξ x p * (f p' - f p)) x := by
      intro x f
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        have e : ∀ r, ξ' x r * f r = ξ x r * f r + ((if r = p' then ξ x p * f p' else 0) -
            (if r = p then ξ x p * f p else 0)) := by
          intro r
          by_cases hr : r = p
          · subst hr; simp [ξ', hpp, hx]
          · by_cases hr' : r = p'
            · subst hr'; simp [ξ', hr, hx]; ring
            · simp [ξ', hr, hr']
        simp_rw [e]
        rw [sum_add_distrib, sum_sub_distrib]
        simp; ring
      · rw [Set.indicator_of_notMem hx]
        simp [ξ', hx]
    have hξ' : IsStrat ξ' := by
      refine ⟨fun r => ?_, fun x => ⟨fun r => ?_, ?_⟩⟩
      · refine Measurable.ite hEm ?_ (hξ.1 r)
        by_cases hr : r = p
        · simp [hr]
        · by_cases hr' : r = p'
          · have e : (fun x => if r = p then (0 : ℝ) else if r = p' then ξ x p + ξ x p' else ξ x r) =
                fun x => ξ x p + ξ x p' := by
              funext x; rw [ite_eq_right hr, ite_eq_left hr']
            rw [e]; exact (hξ.1 p).add (hξ.1 p')
          · simpa [hr, hr'] using hξ.1 r
      · have := (hξ.2 x).1
        simp only [ξ']
        split_ifs
        · exact le_rfl
        · exact add_nonneg (this p) (this p')
        · exact this r
        · exact this r
      · have := hsplit x fun _ => 1
        simp only [mul_one, sub_self, mul_zero, Set.indicator_zero, add_zero] at this
        rw [this]; exact (hξ.2 x).2
    have hle := h.best1 ξ' hξ'
    rw [payC_eq1 G hη, payC_eq1 G hη, integral01, integral01] at hle
    have hD : ∀ x, ∑ r, ξ' x r * G.gain1 η r x = ∑ r, ξ x r * G.gain1 η r x +
        E.indicator (fun x => ξ x p * (G.gain1 η p' x - G.gain1 η p x)) x := fun x => by
      rw [hsplit x fun r => G.gain1 η r x]
      by_cases hx : x ∈ E
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    simp_rw [hD] at hle
    have hi0 : Integrable (fun x => ∑ r, ξ x r * G.gain1 η r x) μ01 :=
      integrable_finsetSum _ fun r _ => integrable_mul_gain1 G hξ hη r r
    have hi1 : Integrable (fun x => ξ x p * (G.gain1 η p' x - G.gain1 η p x)) μ01 := by
      simp_rw [mul_sub]
      exact (integrable_mul_gain1 G hξ hη p p').sub (integrable_mul_gain1 G hξ hη p p)
    rw [integral_add hi0 (hi1.indicator hEm)] at hle
    have hnn : ∀ x, 0 ≤ E.indicator (fun x => ξ x p * (G.gain1 η p' x - G.gain1 η p x)) x :=
      fun x => Set.indicator_nonneg (fun x hx => mul_nonneg ((hξ.2 x).1 p) (sub_nonneg.2
        (le_of_lt hx))) x
    have h0 : ∫ x, E.indicator (fun x => ξ x p * (G.gain1 η p' x - G.gain1 η p x)) x ∂μ01 = 0 :=
      le_antisymm (by linarith) (integral_nonneg hnn)
    rw [integral_eq_zero_iff_of_nonneg hnn (hi1.indicator hEm)] at h0
    filter_upwards [h0] with x hx hp
    by_contra hlt
    push Not at hlt
    have hxE : x ∈ E := hlt
    simp only [Set.indicator_of_mem hxE, Pi.zero_apply, mul_eq_zero] at hx
    rcases hx with hx | hx
    · exact hp hx
    · linarith
  have : ∀ᵐ x ∂μ01, ∀ p p', ξ x p ≠ 0 → G.gain1 η p' x ≤ G.gain1 η p x := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro p'; exact key p p'
  filter_upwards [this] with x hx p hp p' using hx p p' hp

/-- At an equilibrium the second player uses, with almost every hand, only best plans. -/
theorem IsEqC.ae2 {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (h : G.IsEqC ξ η) :
    ∀ᵐ y ∂μ01, ∀ q, η y q ≠ 0 → ∀ q', G.gain2 ξ q y ≤ G.gain2 ξ q' y := by
  filter_upwards [h.swap.ae1] with y hy q hq q'
  have := hy q hq q'
  rw [swap_gain1, swap_gain1] at this
  linarith

end continuous

end HandGame

end VNOpen
