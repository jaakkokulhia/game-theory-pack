import KuhnLean.VNOpen.ThreeDefs

/-!
# Three players on the deck of `n` cards: the equilibria by cut points

Theorem `oq:thm:three` of the paper. The first player bets with the cards below `α` and from `β` on,
and the second and third players call with the cards from `γ` on, or from `γ₂` and `γ₃` on.

* `thm_three`: for `1 ≤ α < γ < β ≤ n - 1` the strategies with a common `γ` form an equilibrium if
  and only if the conditions `CondT` hold, and the first player's total over the deals is then the
  sum of `D` over the cards with which the first player bets.
* `total_three`: this total holds whether or not the strategies form an equilibrium.
* `thm_three_diff`: an equilibrium with `α < γ₂ < γ₃ < β` requires `γ₃ = γ₂ + 1` and
  `α Q = b (n - 2) (n - β)`, with `Q` taken at `γ₃`.
* `pay_sum`, `isEq_swap`: the payments sum to `0`, and the callers are in the same position.
* `example_three`, `example_three_diff`: equilibria of the two kinds.

The lemmas are in the namespace `Aux`. `gain1` and `gain2` are the gain of the first player from
betting rather than checking, and of a caller from calling rather than folding, with a given card,
summed over the ordered pairs of the other two cards. The totals are linear in each player's
probabilities (`tot1_eq`, `tot2_eq`, `tot3_eq`), so that an equilibrium is a condition on the gains
card by card (`isEq_iff`); the gains are computed by counting (`gain1_eq`; `gain2_low`, `gain2_mid`,
`gain2_call`, `gain2_high`).
-/

open Finset

noncomputable section

namespace VNOpen.Three

namespace Aux

/-! ### Sums over the ordered pairs of the other two cards -/

/-- The sum of `f` over the ordered pairs of different cards that differ from the card `k`. -/
def pairs (n k : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ u ∈ range n, ∑ v ∈ range n, if k ≠ u ∧ k ≠ v ∧ u ≠ v then f u v else 0

lemma pairs_congr {n k : ℕ} {f g : ℕ → ℕ → ℝ} (h : ∀ u < n, ∀ v < n, f u v = g u v) :
    pairs n k f = pairs n k g := by
  unfold pairs
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [mem_range] at hu hv
  rw [h u hu v hv]

lemma pairs_add (n k : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairs n k (fun u v => f u v + g u v) = pairs n k f + pairs n k g := by
  unfold pairs
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

lemma pairs_sub (n k : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairs n k (fun u v => f u v - g u v) = pairs n k f - pairs n k g := by
  unfold pairs
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

lemma pairs_smul (n k : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    pairs n k (fun u v => c * f u v) = c * pairs n k f := by
  unfold pairs
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- A product `f u * g v`, summed over the ordered pairs: the product of the sums over the cards
other than `k`, less the sum over the coincidences `u = v`. -/
lemma pairs_prod {n k : ℕ} (hk : k < n) (f g : ℕ → ℝ) :
    pairs n k (fun u v => f u * g v) =
      (∑ u ∈ range n, f u - f k) * (∑ v ∈ range n, g v - g k) -
        (∑ u ∈ range n, f u * g u - f k * g k) := by
  have hk' : k ∈ range n := mem_range.2 hk
  unfold pairs
  have h1 : ∀ u ∈ range n, (∑ v ∈ range n, if k ≠ u ∧ k ≠ v ∧ u ≠ v then f u * g v else 0) =
      f u * (∑ v ∈ range n, g v - g k) - f u * g u -
        (if u = k then f k * (∑ v ∈ range n, g v - g k) - f k * g k else 0) := by
    intro u hu
    by_cases huk : u = k
    · subst huk; simp
    · have h2 : ∀ v ∈ range n, (if k ≠ u ∧ k ≠ v ∧ u ≠ v then f u * g v else 0) =
          f u * (g v - (if v = k then g k else 0) - (if v = u then g u else 0)) := by
        intro v _
        by_cases hvk : v = k
        · subst hvk
          have : ¬ v = u := fun h => huk h.symm
          simp [this]
        · by_cases hvu : v = u
          · subst hvu; simp [hvk]
          · have h3 : k ≠ u ∧ k ≠ v ∧ u ≠ v :=
              ⟨fun h => huk h.symm, fun h => hvk h.symm, fun h => hvu h.symm⟩
            simp [h3, hvk, hvu]
      rw [sum_congr rfl h2, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
      simp [hk', hu, huk]
      ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_ite_eq']
  simp [hk']
  ring

/-! ### The gains, and the totals as linear functions of the probabilities -/

/-- The first player's winnings after a bet on the deal `x, y, z`. -/
def bet1 (b : ℝ) (σ τ : ℕ → ℝ) (x y z : ℕ) : ℝ :=
  (1 - σ y) * ((1 - τ z) * 2 + τ z * one b x z) + σ y * ((1 - τ z) * one b x y + τ z * both b x y z)

/-- The first player's gain from betting rather than checking with the card `x`, summed over the
ordered pairs of the other two cards. -/
def gain1 (n : ℕ) (b : ℝ) (σ τ : ℕ → ℝ) (x : ℕ) : ℝ :=
  pairs n x fun y z => bet1 b σ τ x y z - chk x y z

/-- The second player's gain from calling rather than folding after a bet, on the deal `x, y, z`. -/
def call2 (b : ℝ) (τ : ℕ → ℝ) (x y z : ℕ) : ℝ := (1 - τ z) * one b y x + τ z * both b y x z + 1

/-- The second player's gain from calling rather than folding with the card `y`, summed over the
ordered pairs of the other two cards. -/
def gain2 (n : ℕ) (b : ℝ) (β τ : ℕ → ℝ) (y : ℕ) : ℝ :=
  pairs n y fun x z => β x * call2 b τ x y z

lemma tot1_eq (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) :
    tot1 n b β σ τ = ∑ x ∈ range n, pairs n x (chk x) + ∑ x ∈ range n, β x * gain1 n b σ τ x := by
  unfold tot1 deals
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gain1
  rw [← pairs_smul, ← pairs_add]
  unfold pairs
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  split_ifs
  · unfold pay1 bet1; ring
  · rfl

lemma tot2_eq (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) :
    tot2 n b β σ τ = ∑ y ∈ range n, pairs n y (fun x z => (1 - β x) * chk y x z - β x) +
      ∑ y ∈ range n, σ y * gain2 n b β τ y := by
  unfold tot2 deals
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold gain2
  rw [← pairs_smul, ← pairs_add]
  unfold pairs
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  have h : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (y ≠ x ∧ y ≠ z ∧ x ≠ z) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  simp only [h]
  split_ifs
  · unfold pay2 call2; ring
  · rfl

/-- The third player is in the second player's position, with the strategies of the two
exchanged. -/
lemma tot3_eq (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : tot3 n b β σ τ = tot2 n b β τ σ := by
  unfold tot3 tot2 deals
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  have h : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
  simp only [h]
  split_ifs
  · unfold pay3 pay2; ring
  · rfl

/-! ### Best replies card by card -/

/-- A pure strategy maximises a linear function of the probabilities if and only if the coefficients
are at least `0` where it is `1`, and at most `0` where it is `0`. -/
lemma opt_iff (n : ℕ) (g : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∀ s', IsStrat n s' →
      ∑ x ∈ range n, s' x * g x ≤ ∑ x ∈ range n, (if P x then (1 : ℝ) else 0) * g x) ↔
    ∀ x < n, (P x → 0 ≤ g x) ∧ (¬ P x → g x ≤ 0) := by
  constructor
  · intro h x hx
    have hx' : x ∈ range n := mem_range.2 hx
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t - (if P x then (1 : ℝ) else 0)) * g x ≤ 0 := by
      intro t h0 h1
      have h2 := h (fun y => if y = x then t else if P y then (1 : ℝ) else 0) (by
        intro y _
        dsimp only
        split_ifs <;> constructor <;> first | assumption | norm_num)
      have h3 : ∀ y ∈ range n, (if y = x then t else if P y then (1 : ℝ) else 0) * g y =
          (if P y then (1 : ℝ) else 0) * g y +
            (if y = x then (t - (if P x then (1 : ℝ) else 0)) * g x else 0) := by
        intro y _
        by_cases hyx : y = x
        · subst hyx; simp only [ite_true]; ring
        · simp [hyx]
      rw [sum_congr rfl h3, sum_add_distrib, sum_ite_eq'] at h2
      simp only [hx', ite_true] at h2
      linarith
    constructor
    · intro hP
      have := key 0 le_rfl zero_le_one
      simp only [hP, ite_true] at this
      linarith
    · intro hP
      have := key 1 zero_le_one le_rfl
      simp only [hP, ite_false] at this
      linarith
  · intro h s' hs'
    refine sum_le_sum fun x hx => ?_
    rw [mem_range] at hx
    obtain ⟨h0, h1⟩ := hs' x hx
    by_cases hP : P x
    · have := (h x hx).1 hP
      simp only [hP, ite_true]
      nlinarith
    · have := (h x hx).2 hP
      simp only [hP, ite_false]
      nlinarith

lemma isStrat_betS (n α β : ℕ) : IsStrat n (betS α β) := by
  intro x _; unfold betS; split_ifs <;> norm_num

lemma isStrat_callS (n γ : ℕ) : IsStrat n (callS γ) := by
  intro x _; unfold callS; split_ifs <;> norm_num

/-- The equilibria in terms of the gains. -/
lemma isEq_iff (n : ℕ) (b : ℝ) (α β γ₂ γ₃ : ℕ) :
    IsEq n b (betS α β) (callS γ₂) (callS γ₃) ↔
      (∀ x < n, ((x < α ∨ β ≤ x) → 0 ≤ gain1 n b (callS γ₂) (callS γ₃) x) ∧
        (¬ (x < α ∨ β ≤ x) → gain1 n b (callS γ₂) (callS γ₃) x ≤ 0)) ∧
      (∀ y < n, (γ₂ ≤ y → 0 ≤ gain2 n b (betS α β) (callS γ₃) y) ∧
        (¬ γ₂ ≤ y → gain2 n b (betS α β) (callS γ₃) y ≤ 0)) ∧
      (∀ z < n, (γ₃ ≤ z → 0 ≤ gain2 n b (betS α β) (callS γ₂) z) ∧
        (¬ γ₃ ≤ z → gain2 n b (betS α β) (callS γ₂) z ≤ 0)) := by
  unfold IsEq
  simp only [isStrat_betS, isStrat_callS, true_and, tot3_eq, tot1_eq, tot2_eq, add_le_add_iff_left]
  rw [← opt_iff n (gain1 n b (callS γ₂) (callS γ₃)) (fun x => x < α ∨ β ≤ x),
    ← opt_iff n (gain2 n b (betS α β) (callS γ₃)) (fun y => γ₂ ≤ y),
    ← opt_iff n (gain2 n b (betS α β) (callS γ₂)) (fun z => γ₃ ≤ z)]
  rfl

/-! ### Counting -/

/-- The indicator of the cards from `a` to `c - 1`. -/
def I (a c u : ℕ) : ℝ := if a ≤ u ∧ u < c then 1 else 0

lemma I_eq (a c u : ℕ) : I a c u = if u < a then 0 else if u < c then 1 else 0 := by
  unfold I; split_ifs <;> first | rfl | omega

lemma callS_eq (γ y : ℕ) : callS γ y = if y < γ then 0 else 1 := by
  unfold callS; split_ifs <;> first | rfl | omega

lemma sum_I (n a c : ℕ) : ∑ u ∈ range n, I a c u = ((min c n - a : ℕ) : ℝ) := by
  unfold I
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have h : (range n).filter (fun u => a ≤ u ∧ u < c) = Ico a (min c n) := by
    ext u; simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]; omega
  rw [h, Nat.card_Ico]

lemma I_mul (a c a' c' u : ℕ) : I a c u * I a' c' u = I (max a a') (min c c') u := by
  unfold I
  have h : (max a a' ≤ u ∧ u < min c c') ↔ (a ≤ u ∧ u < c) ∧ (a' ≤ u ∧ u < c') := by
    rw [max_le_iff, lt_min_iff]; tauto
  simp only [h]
  by_cases h1 : a ≤ u ∧ u < c <;> by_cases h2 : a' ≤ u ∧ u < c' <;> simp [h1, h2]

lemma I_zero {a c u : ℕ} (h : c ≤ u) : I a c u = 0 := by
  unfold I; rw [ite_eq_right]; omega

/-- A function of the first of the two other cards alone. -/
lemma pairs_left {n k : ℕ} (hk : k < n) (f : ℕ → ℝ) :
    pairs n k (fun u _ => f u) = (∑ u ∈ range n, f u - f k) * ((n : ℝ) - 2) := by
  have h := pairs_prod hk f (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_const, card_range, nsmul_eq_mul]
  ring

lemma pairs_one {n k : ℕ} (hk : k < n) :
    pairs n k (fun _ _ => 1) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [pairs_left hk (fun _ => 1), sum_const, card_range, nsmul_eq_mul, mul_one]

/-- Checking with the card `x`: the winnings, summed over the ordered pairs of the other two
cards. -/
lemma pairs_chk {n x : ℕ} (hx : x < n) :
    pairs n x (chk x) = 3 * ((x : ℝ) * ((x : ℝ) - 1)) - ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h1 : pairs n x (chk x) = pairs n x (fun y z => 3 * (I 0 x y * I 0 x z) - 1) := by
    refine pairs_congr fun y _ z _ => ?_
    simp only [chk, I_eq, Nat.not_lt_zero, ite_false]
    split_ifs <;> norm_num
  rw [h1, pairs_sub, pairs_smul, pairs_prod hx, pairs_one hx]
  simp only [I_mul, sum_I, max_self, min_self, min_eq_left hx.le, Nat.sub_zero, I_zero le_rfl]
  ring

/-- The checks sum to `0`. -/
lemma sum_pairs_chk (n : ℕ) : ∑ x ∈ range n, pairs n x (chk x) = 0 := by
  rw [sum_congr rfl fun x hx => pairs_chk (mem_range.1 hx), sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul]
  have h : ∀ m : ℕ, ∑ x ∈ range m, 3 * ((x : ℝ) * ((x : ℝ) - 1)) =
      m * (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h, sub_self]

/-- The first player's gain from betting, when the callers call from `γ₂` and from `γ₃ ≥ γ₂` on. -/
lemma gain1_formula {n : ℕ} (b : ℝ) {γ₂ γ₃ x : ℕ} (h : γ₂ ≤ γ₃) (h' : γ₃ ≤ n) (hx : x < n) :
    gain1 n b (callS γ₂) (callS γ₃) x =
      (b + 3) * (((γ₂ : ℝ) - I 0 γ₂ x) * ((γ₃ : ℝ) - I 0 γ₃ x) - ((γ₂ : ℝ) - I 0 γ₂ x)) +
      (2 * b + 3) * (((γ₂ : ℝ) - I 0 γ₂ x) * ((x - γ₃ : ℕ) : ℝ)) +
      (2 * b + 3) * (((x - γ₂ : ℕ) : ℝ) * ((γ₃ : ℝ) - I 0 γ₃ x) - ((min x γ₃ - γ₂ : ℕ) : ℝ)) +
      (3 * b + 3) * (((x - γ₂ : ℕ) : ℝ) * ((x - γ₃ : ℕ) : ℝ) - ((x - γ₃ : ℕ) : ℝ)) -
      b * (((n : ℝ) - 1) * ((n : ℝ) - 2)) - 3 * ((x : ℝ) * ((x : ℝ) - 1)) := by
  have h1 : gain1 n b (callS γ₂) (callS γ₃) x =
      pairs n x (fun y z => (b + 3) * (I 0 γ₂ y * I 0 γ₃ z) + (2 * b + 3) * (I 0 γ₂ y * I γ₃ x z) +
        (2 * b + 3) * (I γ₂ x y * I 0 γ₃ z) + (3 * b + 3) * (I γ₂ x y * I γ₃ x z) - b * 1 -
        3 * (I 0 x y * I 0 x z)) := by
    unfold gain1
    refine pairs_congr fun y _ z _ => ?_
    simp only [bet1, one, both, chk, callS_eq, I_eq, Nat.not_lt_zero, ite_false]
    by_cases h1 : y < γ₂ <;> by_cases h2 : z < γ₃ <;> by_cases h3 : y < x <;>
      by_cases h4 : z < x <;> simp only [h1, h2, h3, h4, ite_true, ite_false] <;> ring
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ : min γ₂ n - 0 = γ₂ ∧ min γ₃ n - 0 = γ₃ ∧
      min x n - γ₃ = x - γ₃ ∧ min x n - γ₂ = x - γ₂ ∧ min x n - 0 = x ∧
      min (min γ₂ x) n - max 0 γ₃ = 0 ∧ min (min x γ₃) n - max γ₂ 0 = min x γ₃ - γ₂ ∧
      max γ₂ γ₃ = γ₃ ∧ min γ₂ γ₃ = γ₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [h1]
  simp only [pairs_sub, pairs_add, pairs_smul]
  rw [pairs_prod hx, pairs_prod hx, pairs_prod hx, pairs_prod hx, pairs_prod hx, pairs_one hx]
  simp only [I_mul, sum_I, e6, e7, max_self, min_self, e8, e9, e1, e2, e3, e4, e5, I_zero le_rfl]
  push_cast
  ring

/-- With a common `γ` the gain from betting is `D`. -/
lemma gain1_eq {n : ℕ} (b : ℝ) {γ x : ℕ} (h : γ ≤ n) (hx : x < n) :
    gain1 n b (callS γ) (callS γ) x = D n b γ x := by
  rw [gain1_formula b le_rfl h hx]
  unfold D
  by_cases hxγ : x < γ
  · have e1 : x - γ = 0 := by omega
    have e2 : min x γ - γ = 0 := by omega
    rw [ite_eq_left hxγ, e1, e2, I_eq]
    simp only [Nat.not_lt_zero, ite_false, hxγ, ite_true]
    push_cast
    ring
  · have e1 : ((x - γ : ℕ) : ℝ) = (x : ℝ) - γ := by rw [Nat.cast_sub (by omega)]
    have e2 : min x γ - γ = 0 := by omega
    rw [ite_eq_right hxγ, e1, e2, I_zero (by omega)]
    push_cast
    ring

/-- The first player's betting cards below `y`. -/
lemma betS_mul_I {α β : ℕ} (h : α ≤ β) (x y : ℕ) :
    betS α β x * I 0 y x = I 0 (min α y) x + I β y x := by
  have e : betS α β x = if x < α then 1 else if x < β then 0 else 1 := by
    unfold betS; split_ifs <;> first | rfl | omega
  rw [e]
  simp only [I_eq, Nat.not_lt_zero, ite_false, lt_min_iff]
  by_cases k1 : x < α
  · have k2 : x < β := by omega
    simp [k1, k2]
  · by_cases k2 : x < β <;> by_cases k3 : x < y <;> simp [k1, k2, k3]

/-- A caller's gain from calling with the card `y`, when the first player bets below `α` and from
`β` on, and the other caller calls from `γ` on. -/
lemma gain2_formula {n : ℕ} (b : ℝ) {α γ β y : ℕ} (h1 : α ≤ γ) (h2 : γ ≤ β) (h3 : β ≤ n)
    (hy : y < n) :
    gain2 n b (betS α β) (callS γ) y =
      (2 * b + 3) * (((min α y : ℕ) + ((y - β : ℕ) : ℝ)) * ((γ : ℝ) - I 0 γ y) - (min α y : ℕ)) +
      (3 * b + 3) * (((min α y : ℕ) + ((y - β : ℕ) : ℝ)) * ((y - γ : ℕ) : ℝ) - ((y - β : ℕ) : ℝ)) -
      b * (((α : ℝ) + ((n : ℝ) - β) - betS α β y) * ((n : ℝ) - 2)) := by
  have g1 : gain2 n b (betS α β) (callS γ) y =
      pairs n y (fun x z => (2 * b + 3) * ((I 0 (min α y) x + I β y x) * I 0 γ z) +
        (3 * b + 3) * ((I 0 (min α y) x + I β y x) * I γ y z) - b * betS α β x) := by
    unfold gain2
    refine pairs_congr fun x _ z _ => ?_
    rw [← betS_mul_I (h1.trans h2)]
    simp only [call2, one, both, callS_eq, I_eq, Nat.not_lt_zero, ite_false]
    by_cases k1 : x < y <;> by_cases k2 : z < γ <;> by_cases k3 : z < y <;>
      simp only [k1, k2, k3, ite_true, ite_false] <;> ring
  have g2 : ∑ x ∈ range n, betS α β x = α + ((n : ℝ) - β) := by
    have g3 : ∀ x ∈ range n, betS α β x = I 0 α x + I β n x := by
      intro x hx
      rw [mem_range] at hx
      simp only [betS, I_eq, Nat.not_lt_zero, ite_false, hx, ite_true]
      split_ifs <;> first | (exfalso; omega) | norm_num
    rw [sum_congr rfl g3, sum_add_distrib, sum_I, sum_I, min_self, Nat.cast_sub h3]
    congr 2
    omega
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ : min (min α y) n - 0 = min α y ∧
      min y n - β = y - β ∧ min γ n - 0 = γ ∧ min (min (min α y) γ) n - max 0 0 = min α y ∧
      min (min y γ) n - max β 0 = 0 ∧ min y n - γ = y - γ ∧
      min (min (min α y) y) n - max 0 γ = 0 ∧ min (min y y) n - max β γ = y - β ∧
      min α y ≤ y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [g1]
  simp only [pairs_sub, pairs_add, pairs_smul]
  rw [pairs_prod hy, pairs_prod hy, pairs_left hy]
  simp only [add_mul, sum_add_distrib, I_mul, sum_I, g2, e1, e2, e3, e4, e5, e6, e7, e8, I_zero e9,
    I_zero le_rfl]
  push_cast
  ring

section regions

variable {n : ℕ} (b : ℝ) {α γ β y : ℕ} (h1 : α ≤ γ) (h2 : γ ≤ β) (h3 : β ≤ n)
include h1 h2 h3

/-- The gain from calling with a card below the bluffs' bound `α`. -/
lemma gain2_low (hy : y < α) :
    gain2 n b (betS α β) (callS γ) y = α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) -
      ((α : ℝ) - y) * Q n b γ - b * ((n : ℝ) - 2) * (α - 1 - y) := by
  rw [gain2_formula b h1 h2 h3 (by omega)]
  have e1 : min α y = y := by omega
  have e2 : y - β = 0 := by omega
  have e3 : y - γ = 0 := by omega
  have e4 : I 0 γ y = 1 := by unfold I; rw [ite_eq_left]; omega
  have e5 : betS α β y = 1 := by unfold betS; rw [ite_eq_left]; omega
  rw [e1, e2, e3, e4, e5]
  unfold Q
  push_cast
  ring

/-- The gain from calling with a card between `α` and `γ`. -/
lemma gain2_mid (hy : α ≤ y) (hy' : y < γ) :
    gain2 n b (betS α β) (callS γ) y = α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) := by
  rw [gain2_formula b h1 h2 h3 (by omega)]
  have e1 : min α y = α := by omega
  have e2 : y - β = 0 := by omega
  have e3 : y - γ = 0 := by omega
  have e4 : I 0 γ y = 1 := by unfold I; rw [ite_eq_left]; omega
  have e5 : betS α β y = 0 := by unfold betS; rw [ite_eq_right]; omega
  rw [e1, e2, e3, e4, e5]
  unfold Q
  push_cast
  ring

/-- The gain from calling with a card between `γ` and `β`. -/
lemma gain2_call (hy : γ ≤ y) (hy' : y < β) :
    gain2 n b (betS α β) (callS γ) y = α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) +
      (2 * b + 3) * α + (3 * b + 3) * α * ((y : ℝ) - γ) := by
  rw [gain2_formula b h1 h2 h3 (by omega)]
  have e1 : min α y = α := by omega
  have e2 : y - β = 0 := by omega
  have e3 : ((y - γ : ℕ) : ℝ) = (y : ℝ) - γ := by rw [Nat.cast_sub hy]
  have e5 : betS α β y = 0 := by unfold betS; rw [ite_eq_right]; omega
  rw [e1, e2, e3, I_zero hy, e5]
  unfold Q
  push_cast
  ring

/-- The gain from calling with a card from `β` on. -/
lemma gain2_high (hy : β ≤ y) (hy' : y < n) :
    gain2 n b (betS α β) (callS γ) y = α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) +
      (2 * b + 3) * α + (2 * b + 3) * (((y : ℝ) - β) * γ) +
      (3 * b + 3) * (α * ((y : ℝ) - γ) + ((y : ℝ) - β) * ((y : ℝ) - γ - 1)) +
      b * ((n : ℝ) - 2) := by
  rw [gain2_formula b h1 h2 h3 hy']
  have e1 : min α y = α := by omega
  have e2 : ((y - β : ℕ) : ℝ) = (y : ℝ) - β := by rw [Nat.cast_sub hy]
  have e3 : ((y - γ : ℕ) : ℝ) = (y : ℝ) - γ := by rw [Nat.cast_sub (by omega)]
  have e5 : betS α β y = 1 := by unfold betS; rw [ite_eq_left]; omega
  rw [e1, e2, e3, I_zero (by omega), e5]
  unfold Q
  ring

end regions

/-- Below `γ`, `D` does not increase. -/
lemma D_low (n : ℕ) (b : ℝ) {γ x y : ℕ} (hxy : x ≤ y) (hy : y < γ) : D n b γ y ≤ D n b γ x := by
  unfold D
  rw [ite_eq_left hy, ite_eq_left (by omega)]
  rcases Nat.eq_or_lt_of_le hxy with h | h
  · rw [h]
  · have h1 : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    nlinarith [mul_nonneg (sub_nonneg.2 (by linarith : (x : ℝ) ≤ y))
      (by linarith : (0 : ℝ) ≤ (x : ℝ) + y - 1)]

/-- From `γ` on, `D` does not decrease. -/
lemma D_high (n : ℕ) {b : ℝ} (hb : 0 ≤ b) {γ x y : ℕ} (hx : γ ≤ x) (hxy : x ≤ y) :
    D n b γ x ≤ D n b γ y := by
  unfold D
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine mul_le_mul_of_nonneg_left ?_ hb
  rcases Nat.eq_or_lt_of_le hxy with h | h
  · rw [h]
  · have h1 : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
    have h3 : (γ : ℝ) ≤ x := by exact_mod_cast hx
    nlinarith [mul_nonneg (sub_nonneg.2 (by linarith : (x : ℝ) ≤ y))
      (by linarith : (0 : ℝ) ≤ 3 * ((x : ℝ) + y) - 3 - 2 * γ)]

end Aux

open Aux

/-- The first player's total over the deals is the sum of `D` over the cards with which the first
player bets, whether or not the strategies form an equilibrium. -/
theorem total_three {n : ℕ} (b : ℝ) {α γ β : ℕ} (h1 : α ≤ β) (h2 : β ≤ n) (h3 : γ ≤ n) :
    tot1 n b (betS α β) (callS γ) (callS γ) =
      ∑ x ∈ range α, D n b γ x + ∑ x ∈ Ico β n, D n b γ x := by
  rw [tot1_eq, sum_pairs_chk, zero_add]
  have h : ∀ x ∈ range n, betS α β x * gain1 n b (callS γ) (callS γ) x =
      (if x ∈ range α then D n b γ x else 0) + (if x ∈ Ico β n then D n b γ x else 0) := by
    intro x hx
    rw [mem_range] at hx
    rw [gain1_eq b h3 hx]
    unfold betS
    simp only [mem_range, mem_Ico, hx, and_true]
    by_cases k1 : x < α <;> by_cases k2 : β ≤ x
    · exfalso; omega
    · simp [k1, k2]
    · simp [k1, k2]
    · simp [k1, k2]
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_range]; omega
  · refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega

/-- Theorem `oq:thm:three`, first part: the strategies with the cut points `α < γ < β` form an
equilibrium if and only if the conditions hold, and the first player's total over the deals is then
the sum of `D` over the first player's betting cards. -/
theorem thm_three {n : ℕ} {b : ℝ} {α γ β : ℕ} (hb : 0 < b) (h1 : 1 ≤ α) (h2 : α < γ) (h3 : γ < β)
    (h4 : β + 1 ≤ n) : ThreeStatement n b α γ β := by
  have k1 : α ≤ γ := h2.le
  have k2 : γ ≤ β := h3.le
  have k3 : β ≤ n := by omega
  have k4 : γ ≤ n := by omega
  have hα : (1 : ℝ) ≤ α := by exact_mod_cast h1
  have hαγ : (α : ℝ) + 1 ≤ γ := by exact_mod_cast h2
  have hγβ : (γ : ℝ) + 1 ≤ β := by exact_mod_cast h3
  have hβn : (β : ℝ) + 1 ≤ n := by exact_mod_cast h4
  refine ⟨?_, fun _ => total_three b (by omega) k3 k4⟩
  rw [isEq_iff]
  constructor
  · rintro ⟨hF, hS, -⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, le_min ?_ ?_⟩
    · rw [← gain1_eq b k4 (by omega)]
      exact (hF (α - 1) (by omega)).1 (by omega)
    · rw [← gain1_eq b k4 (by omega)]
      exact (hF α (by omega)).2 (by omega)
    · rw [← gain1_eq b k4 (by omega)]
      exact (hF (β - 1) (by omega)).2 (by omega)
    · rw [← gain1_eq b k4 (by omega)]
      exact (hF β (by omega)).1 (by omega)
    · have h := (hS γ (by omega)).1 le_rfl
      rw [gain2_call b k1 k2 k3 le_rfl h3] at h
      linarith
    · have h := (hS α (by omega)).2 (by omega)
      rwa [gain2_mid b k1 k2 k3 le_rfl h2] at h
    · have h := (hS (α - 1) (by omega)).2 (by omega)
      rw [gain2_low b k1 k2 k3 (by omega), Nat.cast_sub h1] at h
      push_cast at h
      linarith
  · rintro ⟨c1, c2, c3, c4, c5, c6⟩
    have c7 := c6.trans (min_le_left _ _)
    have c8 := c6.trans (min_le_right _ _)
    have hcall : ∀ y < n, (γ ≤ y → 0 ≤ gain2 n b (betS α β) (callS γ) y) ∧
        (¬ γ ≤ y → gain2 n b (betS α β) (callS γ) y ≤ 0) := by
      intro y hy
      constructor
      · intro hγy
        have hγy' : (γ : ℝ) ≤ y := by exact_mod_cast hγy
        by_cases hyβ : y < β
        · rw [gain2_call b k1 k2 k3 hγy hyβ]
          have : 0 ≤ (3 * b + 3) * α * ((y : ℝ) - γ) := by
            apply mul_nonneg (by positivity); linarith
          linarith
        · have hβy : (β : ℝ) ≤ y := by exact_mod_cast not_lt.1 hyβ
          rw [gain2_high b k1 k2 k3 (not_lt.1 hyβ) hy]
          have e1 : 0 ≤ (2 * b + 3) * (((y : ℝ) - β) * γ) := by
            apply mul_nonneg (by linarith)
            exact mul_nonneg (by linarith) (by linarith)
          have e2 : 0 ≤ (3 * b + 3) * (α * ((y : ℝ) - γ) + ((y : ℝ) - β) * ((y : ℝ) - γ - 1)) := by
            apply mul_nonneg (by linarith)
            exact add_nonneg (mul_nonneg (by linarith) (by linarith))
              (mul_nonneg (by linarith) (by linarith))
          have e3 : 0 ≤ b * ((n : ℝ) - 2) := mul_nonneg hb.le (by linarith)
          linarith
      · intro hγy
        by_cases hyα : y < α
        · have hyα' : (y : ℝ) + 1 ≤ α := by exact_mod_cast hyα
          have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
          rw [gain2_low b k1 k2 k3 hyα]
          have e1 : α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) - ((α : ℝ) - y) * Q n b γ -
              b * ((n : ℝ) - 2) * (α - 1 - y) = (α * Q n b γ - b * ((n : ℝ) - 2) * (n - β) -
                Q n b γ) - ((α : ℝ) - 1 - y) * ((2 * b + 3) * ((γ : ℝ) - 2)) := by
            unfold Q; ring
          have e2 : 0 ≤ ((α : ℝ) - 1 - y) * ((2 * b + 3) * ((γ : ℝ) - 2)) :=
            mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
          linarith
        · rw [gain2_mid b k1 k2 k3 (not_lt.1 hyα) (not_le.1 hγy)]
          exact c7
    refine ⟨fun x hx => ?_, hcall, hcall⟩
    rw [gain1_eq b k4 hx]
    constructor
    · rintro (h | h)
      · exact c1.trans (D_low n b (by omega) (by omega))
      · exact c4.trans (D_high n hb.le (by omega) h)
    · intro h
      by_cases hxγ : x < γ
      · exact (D_low n b (by omega) hxγ).trans c2
      · exact (D_high n hb.le (by omega) (by omega)).trans c3

/-- Theorem `oq:thm:three`, second part: if the callers have different thresholds `γ₂ < γ₃`, an
equilibrium requires `γ₃ = γ₂ + 1` and `α Q = b (n - 2) (n - β)`, with `Q` taken at `γ₃`. -/
theorem thm_three_diff {n : ℕ} {b : ℝ} {α γ₂ γ₃ β : ℕ} (hb : 0 < b) (h1 : 1 ≤ α) (h2 : α < γ₂)
    (h3 : γ₂ < γ₃) (h4 : γ₃ < β) (h5 : β + 1 ≤ n)
    (h : IsEq n b (betS α β) (callS γ₂) (callS γ₃)) :
    γ₃ = γ₂ + 1 ∧ (α : ℝ) * Q n b γ₃ = b * ((n : ℝ) - 2) * ((n : ℝ) - β) := by
  rw [isEq_iff] at h
  obtain ⟨-, hS, hT⟩ := h
  have hα : (1 : ℝ) ≤ α := by exact_mod_cast h1
  have s1 := (hS α (by omega)).2 (by omega)
  rw [gain2_mid b (by omega) (by omega) (by omega) le_rfl (by omega)] at s1
  have s2 := (hS γ₂ (by omega)).1 le_rfl
  rw [gain2_mid b (by omega) (by omega) (by omega) (by omega) (by omega)] at s2
  have s3 := (hT (γ₃ - 1) (by omega)).2 (by omega)
  rw [gain2_call b (by omega) (by omega) (by omega) (by omega) (by omega),
    Nat.cast_sub (by omega)] at s3
  have s4 : (α : ℝ) * Q n b γ₃ = b * ((n : ℝ) - 2) * ((n : ℝ) - β) := by linarith
  refine ⟨?_, s4⟩
  have s5 : α * Q n b γ₂ - b * ((n : ℝ) - 2) * (n - β) + (2 * b + 3) * α +
      (3 * b + 3) * α * (((γ₃ : ℝ) - 1) - γ₂) = α * b * ((γ₃ : ℝ) - γ₂ - 1) := by
    have : α * Q n b γ₂ = α * Q n b γ₃ - α * ((2 * b + 3) * ((γ₃ : ℝ) - γ₂)) := by
      unfold Q; ring
    rw [this, s4]; ring
  push_cast at s3
  rw [s5] at s3
  have s6 : (γ₃ : ℝ) - γ₂ - 1 ≤ 0 := by
    by_contra hc
    have : 0 < α * b * ((γ₃ : ℝ) - γ₂ - 1) := by
      apply mul_pos (mul_pos (by linarith) hb); linarith
    linarith
  have s7 : (γ₃ : ℝ) ≤ ((γ₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have s8 : γ₃ ≤ γ₂ + 1 := by exact_mod_cast s7
  omega

/-! ### Examples, and a check of the payments -/

/-- The payments sum to `0` on every deal. -/
theorem pay_sum (b : ℝ) (β σ τ : ℕ → ℝ) {x y z : ℕ} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    pay1 b β σ τ x y z + pay2 b β σ τ x y z + pay3 b β σ τ x y z = 0 := by
  unfold pay1 pay2 pay3 both one chk
  rcases lt_or_gt_of_ne h1 with k1 | k1 <;> rcases lt_or_gt_of_ne h2 with k2 | k2 <;>
    rcases lt_or_gt_of_ne h3 with k3 | k3 <;>
    first
      | (exfalso; omega)
      | (simp only [k1, k2, k3, not_lt.2 k1.le, not_lt.2 k2.le, not_lt.2 k3.le, ite_true, ite_false]
         ring)

/-- The first player's total does not change when the callers exchange their strategies. -/
theorem tot1_swap (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : tot1 n b β σ τ = tot1 n b β τ σ := by
  unfold tot1 deals
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  have h : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
  simp only [h]
  split_ifs
  · have e1 : chk x y z = chk x z y := by unfold chk; split_ifs <;> rfl
    have e2 : both b x y z = both b x z y := by unfold both; split_ifs <;> rfl
    unfold pay1
    rw [e1, e2]
    ring
  · rfl

/-- The callers are in the same position: an equilibrium remains one when they exchange their
strategies. -/
theorem isEq_swap (n : ℕ) (b : ℝ) (β σ τ : ℕ → ℝ) : IsEq n b β σ τ ↔ IsEq n b β τ σ := by
  unfold IsEq
  simp only [tot3_eq, tot1_swap n b _ σ τ]
  tauto

/-- The first part of the theorem is not vacuous: an equilibrium for `n = 26` and `b = 1`, the first
deck size in the paper's table. -/
theorem example_three : IsEq 26 1 (betS 4 20) (callS 14) (callS 14) := by
  refine (thm_three one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.2 ?_
  constructor <;> norm_num [D, Q]

/-- The second part of the theorem is not vacuous: an equilibrium with different thresholds of the
callers, for `n = 16` and `b = 3 / 5`. -/
theorem example_three_diff : IsEq 16 (3 / 5) (betS 2 12) (callS 7) (callS 8) := by
  rw [isEq_iff]
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun z hz => ?_⟩
  · rw [gain1_formula _ (by norm_num) (by norm_num) hx]
    interval_cases x <;> norm_num [I]
  · rw [gain2_formula _ (by norm_num) (by norm_num) (by norm_num) hy]
    interval_cases y <;> norm_num [I, betS]
  · rw [gain2_formula _ (by norm_num) (by norm_num) (by norm_num) hz]
    interval_cases z <;> norm_num [I, betS]

end VNOpen.Three
