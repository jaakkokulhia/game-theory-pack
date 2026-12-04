import Mathlib

/-!
# Several bet sizes: the common algebra (Theorem `thm:bets`, Section 7 of the paper)

The bets are `b 1 < b 2 < ⋯ < b k`, all positive, with `b 0 = 0` (`IsBets k b`).  We write
`c i = 1/(b i + 2)` for `i ≤ k` and `c (k+1) = 0` (`cc k b i`), and
`K = ∑_{i=1}^k 4 (b_i - b_{i-1}) / ((b_i+2)² (b_{i-1}+2)²)` (`Ksum k b`).

This file proves the identities (eq:K) and (eq:sums) of Section 7, the identity
`1/6 - K = (4/3)(c_k³ + ∑ (c_{i-1} - c_i)³)` and its consequences: `K < 1/6`, `K` increases when a
bet is added, and `K → 1/6` (so `K/(1+K) → 1/7`) when the largest bet tends to infinity and the
largest gap between consecutive bets (with `b_0 = 0`) tends to `0`.

It also contains `bestOf`, a finite maximum `max(base, f 1, …, f k)`, and the "piece" lemma used in
both the continuous and the finite proof.
-/

namespace VNGeneral.BetsCommon

open Finset

/-! ### A finite maximum -/

/-- `bestOf base f k = max(base, f 1, …, f k)`. -/
def bestOf (base : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => base
  | k + 1 => max (bestOf base f k) (f (k + 1))

lemma base_le_bestOf (base : ℝ) (f : ℕ → ℝ) : ∀ k, base ≤ bestOf base f k
  | 0 => le_rfl
  | k + 1 => le_trans (base_le_bestOf base f k) (le_max_left _ _)

lemma le_bestOf (base : ℝ) (f : ℕ → ℝ) : ∀ k, ∀ i ∈ Icc 1 k, f i ≤ bestOf base f k
  | 0, i, hi => by simp at hi
  | k + 1, i, hi => by
    rw [mem_Icc] at hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact le_trans (le_bestOf base f k i (mem_Icc.2 ⟨hi.1, by omega⟩)) (le_max_left _ _)
    · have : i = k + 1 := by omega
      subst this; exact le_max_right _ _

lemma bestOf_le {base M : ℝ} {f : ℕ → ℝ} (h0 : base ≤ M) :
    ∀ k, (∀ i ∈ Icc 1 k, f i ≤ M) → bestOf base f k ≤ M
  | 0, _ => h0
  | k + 1, h => max_le (bestOf_le h0 k fun i hi => h i (by simp at hi ⊢; omega))
      (h (k + 1) (by simp))

lemma bestOf_mono {base base' : ℝ} {f f' : ℕ → ℝ} (h0 : base ≤ base') :
    ∀ k, (∀ i ∈ Icc 1 k, f i ≤ f' i) → bestOf base f k ≤ bestOf base' f' k
  | 0, _ => h0
  | k + 1, h => max_le_max (bestOf_mono h0 k fun i hi => h i (by simp at hi ⊢; omega))
      (h (k + 1) (by simp))

lemma bestOf_attained (base : ℝ) (f : ℕ → ℝ) :
    ∀ k, bestOf base f k = base ∨ ∃ i ∈ Icc 1 k, bestOf base f k = f i
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases le_total (bestOf base f k) (f (k + 1)) with h | h
    · exact Or.inr ⟨k + 1, by simp, max_eq_right h⟩
    · have e : bestOf base f (k + 1) = bestOf base f k := max_eq_left h
      rw [e]
      rcases bestOf_attained base f k with h' | ⟨i, hi, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by simp at hi ⊢; omega, h'⟩

lemma bestOf_eq_of {base v : ℝ} {f : ℕ → ℝ} {k : ℕ} (h0 : base ≤ v) (h : ∀ i ∈ Icc 1 k, f i ≤ v)
    (hv : v = base ∨ ∃ i ∈ Icc 1 k, v = f i) : bestOf base f k = v := by
  refine le_antisymm (bestOf_le h0 k h) ?_
  rcases hv with hv | ⟨i, hi, hv⟩
  · exact hv ▸ base_le_bestOf base f k
  · exact hv ▸ le_bestOf base f k i hi

lemma continuous_bestOf {X : Type*} [TopologicalSpace X] {base : X → ℝ} {f : ℕ → X → ℝ}
    (hb : Continuous base) (hf : ∀ i, Continuous (f i)) :
    ∀ k, Continuous fun x => bestOf (base x) (fun i => f i x) k
  | 0 => hb
  | k + 1 => (continuous_bestOf hb hf k).max (hf (k + 1))

lemma measurable_bestOf {X : Type*} [MeasurableSpace X] {base : X → ℝ} {f : ℕ → X → ℝ}
    (hb : Measurable base) (hf : ∀ i, Measurable (f i)) :
    ∀ k, Measurable fun x => bestOf (base x) (fun i => f i x) k
  | 0 => hb
  | k + 1 => (measurable_bestOf hb hf k).max (hf (k + 1))

/-- A convex combination with total weight at most `1` of numbers, all at most `T ≥ 0`, is at
most `T`. -/
lemma sum_mul_le_of_le {s : Finset ℕ} {w g : ℕ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (hg : ∀ i ∈ s, g i ≤ T) :
    ∑ i ∈ s, w i * g i ≤ T := by
  calc ∑ i ∈ s, w i * g i ≤ ∑ i ∈ s, w i * T :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * T := by rw [sum_mul]
    _ ≤ 1 * T := mul_le_mul_of_nonneg_right hsum hT
    _ = T := one_mul T

/-! ### The piece lemma

If `p l - p (l-1) = w l * e l` with `w l ≥ 0`, `e l ≥ 0` for `l ≤ i` and `e l ≤ 0` for `l > i`,
then `p i` is the largest of `p 0, …, p k`. -/

lemma piece_le {p w e : ℕ → ℝ} {k i : ℕ} (hik : i ≤ k)
    (hstep : ∀ l ∈ Icc 1 k, p l - p (l - 1) = w l * e l) (hw : ∀ l ∈ Icc 1 k, 0 ≤ w l)
    (hup : ∀ l ∈ Icc 1 k, l ≤ i → 0 ≤ e l) (hdown : ∀ l ∈ Icc 1 k, i < l → e l ≤ 0) :
    ∀ l ≤ k, p l ≤ p i := by
  have up : ∀ m, m ≤ i → p (i - m) ≤ p i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hl : i - m ∈ Icc 1 k := mem_Icc.2 ⟨by omega, by omega⟩
      have h2 := hstep _ hl
      have h3 : 0 ≤ w (i - m) * e (i - m) := mul_nonneg (hw _ hl) (hup _ hl (by omega))
      have : i - m - 1 = i - (m + 1) := by omega
      rw [this] at h2
      linarith
  have down : ∀ m, i + m ≤ k → p (i + m) ≤ p i := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hl : i + (m + 1) ∈ Icc 1 k := mem_Icc.2 ⟨by omega, by omega⟩
      have h2 := hstep _ hl
      have h3 : w (i + (m + 1)) * e (i + (m + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw _ hl) (hdown _ hl (by omega))
      have : i + (m + 1) - 1 = i + m := by omega
      rw [this] at h2
      linarith
  intro l hl
  rcases le_total l i with h | h
  · have := up (i - l) (by omega)
    rwa [show i - (i - l) = l by omega] at this
  · have := down (l - i) (by omega)
    rwa [show i + (l - i) = l by omega] at this

/-! ### Bets and the numbers `c_i` -/

/-- The bets `0 = b 0 < b 1 < ⋯ < b k`; the bets proper are `b 1, …, b k`. -/
def IsBets (k : ℕ) (b : ℕ → ℝ) : Prop := b 0 = 0 ∧ ∀ i < k, b i < b (i + 1)

/-- `c_i = 1/(b_i + 2)` for `i ≤ k`, and `c_{k+1} = 0` (indeed `c_i = 0` for every `i > k`). -/
noncomputable def cc (k : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ := if i ≤ k then (b i + 2)⁻¹ else 0

/-- The sum `K = ∑_{i=1}^k 4 (b_i - b_{i-1}) / ((b_i+2)² (b_{i-1}+2)²)`. -/
noncomputable def Ksum (k : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 k, 4 * (b i - b (i - 1)) / ((b i + 2) ^ 2 * (b (i - 1) + 2) ^ 2)

section bets

variable {k : ℕ} {b : ℕ → ℝ}

lemma IsBets.le_of_le (hb : IsBets k b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : b i ≤ b j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact le_trans (ih (by omega) (by omega)) (hb.2 j (by omega)).le
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

lemma IsBets.lt_of_lt (hb : IsBets k b) {i j : ℕ} (hij : i < j) (hj : j ≤ k) : b i < b j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact lt_of_le_of_lt (hb.le_of_le (by omega) (by omega)) (hb.2 m (by omega))

lemma IsBets.nonneg (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) : 0 ≤ b i := by
  have := hb.le_of_le (Nat.zero_le i) hi; rwa [hb.1] at this

lemma IsBets.pos (hb : IsBets k b) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ k) : 0 < b i := by
  have := hb.lt_of_lt (show 0 < i by omega) hi; rwa [hb.1] at this

lemma cc_of_le {i : ℕ} (hi : i ≤ k) : cc k b i = (b i + 2)⁻¹ := by simp [cc, hi]

lemma cc_of_gt {i : ℕ} (hi : k < i) : cc k b i = 0 := by simp [cc]; omega

lemma cc_zero (hb : IsBets k b) : cc k b 0 = 1 / 2 := by
  rw [cc_of_le (Nat.zero_le _), hb.1]; norm_num

lemma cc_pos (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) : 0 < cc k b i := by
  rw [cc_of_le hi]; have := hb.nonneg hi; positivity

lemma cc_nonneg (hb : IsBets k b) (i : ℕ) : 0 ≤ cc k b i := by
  rcases le_or_gt i k with h | h
  · exact (cc_pos hb h).le
  · rw [cc_of_gt h]

lemma cc_le_half (hb : IsBets k b) (i : ℕ) : cc k b i ≤ 1 / 2 := by
  rcases le_or_gt i k with h | h
  · rw [cc_of_le h]; have := hb.nonneg h
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  · rw [cc_of_gt h]; norm_num

lemma cc_anti (hb : IsBets k b) {i j : ℕ} (hij : i ≤ j) : cc k b j ≤ cc k b i := by
  rcases le_or_gt j k with h | h
  · rw [cc_of_le h, cc_of_le (le_trans hij h)]
    have := hb.nonneg (le_trans hij h)
    exact inv_anti₀ (by linarith) (by linarith [hb.le_of_le hij h])
  · rw [cc_of_gt h]; exact cc_nonneg hb i

lemma cc_strictAnti (hb : IsBets k b) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    cc k b j < cc k b i := by
  rw [cc_of_le hj, cc_of_le (by omega)]
  have := hb.nonneg (show i ≤ k by omega)
  exact inv_strictAnti₀ (by linarith) (by linarith [hb.lt_of_lt hij hj])

/-- (eq:K), first identity: `b_i c_i = 1 - 2 c_i`. -/
lemma b_mul_cc (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) : b i * cc k b i = 1 - 2 * cc k b i := by
  rw [cc_of_le hi]; have := hb.nonneg hi; field_simp; ring

/-- (eq:K), second identity: `b_i - b_{i-1} = (c_{i-1} - c_i)/(c_i c_{i-1})`, written as
`c_{i-1} - c_i = (b_i - b_{i-1}) c_i c_{i-1}`. -/
lemma cc_sub_cc (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) :
    cc k b (i - 1) - cc k b i = (b i - b (i - 1)) * cc k b i * cc k b (i - 1) := by
  rw [cc_of_le hi, cc_of_le (by omega)]
  have := hb.nonneg hi; have := hb.nonneg (show i - 1 ≤ k by omega)
  field_simp; ring

/-- (eq:K), third identity: `K = 4 ∑ c_i c_{i-1} (c_{i-1} - c_i)`. -/
lemma Ksum_eq (hb : IsBets k b) :
    Ksum k b = 4 * ∑ i ∈ Icc 1 k, cc k b i * cc k b (i - 1) * (cc k b (i - 1) - cc k b i) := by
  rw [Ksum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  rw [cc_sub_cc hb hi.2, cc_of_le hi.2, cc_of_le (by omega)]
  have := hb.nonneg hi.2; have := hb.nonneg (show i - 1 ≤ k by omega)
  field_simp

lemma sum_Icc_one_eq (k : ℕ) (g : ℕ → ℝ) : ∑ i ∈ Icc 1 k, g i = ∑ i ∈ range k, g (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Summation by parts for (eq:sums), for an arbitrary sequence `c`. -/
lemma sum_parts (c : ℕ → ℝ) (ψ f : ℝ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, ψ (c (i + 1)) * (f (c i) - f (c (i + 2))) =
      ∑ i ∈ range k, (ψ (c (i + 1)) * f (c i) - ψ (c i) * f (c (i + 1)))
        + ψ (c 0) * f (c 1) - ψ (c k) * f (c (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, sum_range_succ, ih]; ring

/-- `ψ(x) = x(1 - 2x)`, so that `ψ_i = b_i c_i² = ψ(c_i)`. -/
def psi (x : ℝ) : ℝ := x * (1 - 2 * x)

lemma psi_cc (hb : IsBets k b) {i : ℕ} (hi : i ≤ k) : b i * cc k b i ^ 2 = psi (cc k b i) := by
  rw [psi, pow_two, ← mul_assoc, b_mul_cc hb hi]; ring

/-- (eq:sums), first identity: `∑ ψ_i (c_{i-1} - c_{i+1}) = K/2`. -/
lemma sums_one (hb : IsBets k b) :
    ∑ i ∈ Icc 1 k, b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1)) = Ksum k b / 2 := by
  have h1 : ∑ i ∈ Icc 1 k, b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1)) =
      ∑ i ∈ range k, psi (cc k b (i + 1)) * (id (cc k b i) - id (cc k b (i + 2))) := by
    rw [sum_Icc_one_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [psi_cc hb (by simp at hi; omega)]; simp
  rw [h1, sum_parts, Ksum_eq hb, sum_Icc_one_eq, cc_zero hb, cc_of_gt (show k < k + 1 by omega)]
  simp only [id, psi, mul_sum]
  rw [sum_div]
  have : (1 : ℝ) / 2 * (1 - 2 * (1 / 2)) = 0 := by norm_num
  rw [this]
  simp only [zero_mul, sub_zero, mul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.add_sub_cancel]
  ring

/-- (eq:sums), second identity: `∑ ψ_i (c_{i-1} - c_{i+1})(1 - c_{i-1} - c_{i+1}) = K/4`. -/
lemma sums_two (hb : IsBets k b) :
    ∑ i ∈ Icc 1 k, b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1)) *
      (1 - cc k b (i - 1) - cc k b (i + 1)) = Ksum k b / 4 := by
  have h1 : ∑ i ∈ Icc 1 k, b i * cc k b i ^ 2 * (cc k b (i - 1) - cc k b (i + 1)) *
      (1 - cc k b (i - 1) - cc k b (i + 1)) =
      ∑ i ∈ range k, psi (cc k b (i + 1)) *
        ((fun x => x * (1 - x)) (cc k b i) - (fun x => x * (1 - x)) (cc k b (i + 2))) := by
    rw [sum_Icc_one_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [psi_cc hb (by simp at hi; omega)]; simp only [Nat.add_sub_cancel]; ring
  rw [h1, sum_parts (cc k b) psi (fun x => x * (1 - x)) k, Ksum_eq hb, sum_Icc_one_eq, cc_zero hb,
    cc_of_gt (show k < k + 1 by omega)]
  simp only [psi, mul_sum]
  rw [sum_div]
  have : (1 : ℝ) / 2 * (1 - 2 * (1 / 2)) = 0 := by norm_num
  rw [this]
  simp only [zero_mul, sub_zero, mul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.add_sub_cancel]
  ring

/-- The identity `1/6 - K = (4/3)(c_k³ + ∑_{i=1}^k (c_{i-1} - c_i)³)`. -/
theorem sixth_sub_Ksum (hb : IsBets k b) :
    1 / 6 - Ksum k b =
      4 / 3 * (cc k b k ^ 3 + ∑ i ∈ Icc 1 k, (cc k b (i - 1) - cc k b i) ^ 3) := by
  rw [Ksum_eq hb]
  have h : ∀ i ∈ Icc 1 k, cc k b i * cc k b (i - 1) * (cc k b (i - 1) - cc k b i) =
      (1 / 3) * (cc k b (i - 1) ^ 3 - cc k b i ^ 3) - (1 / 3) * (cc k b (i - 1) - cc k b i) ^ 3 := by
    intro i _; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_Icc_one_eq,
    sum_Icc_one_eq (g := fun i => (cc k b (i - 1) - cc k b i) ^ 3)]
  simp only [Nat.add_sub_cancel]
  have ht := sum_range_sub' (fun i => cc k b i ^ 3) k
  rw [ht, cc_zero hb]
  ring

lemma Ksum_lt_sixth (hb : IsBets k b) : Ksum k b < 1 / 6 := by
  have h := sixth_sub_Ksum hb
  have h1 : 0 < cc k b k ^ 3 := pow_pos (cc_pos hb le_rfl) 3
  have h2 : 0 ≤ ∑ i ∈ Icc 1 k, (cc k b (i - 1) - cc k b i) ^ 3 :=
    sum_nonneg fun i _ => pow_nonneg (by linarith [cc_anti hb (show i - 1 ≤ i by omega)]) 3
  nlinarith

lemma Ksum_nonneg (hb : IsBets k b) : 0 ≤ Ksum k b := by
  rw [Ksum_eq hb]
  refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => ?_)
  have := cc_anti hb (show i - 1 ≤ i by omega)
  exact mul_nonneg (mul_nonneg (cc_nonneg hb _) (cc_nonneg hb _)) (by linarith)

end bets

/-! ### `K` as a function of the (sorted) list of bets

For the statements "K increases when a bet is added" and "K → 1/6", the bets are a list
`[b_1, …, b_k]` with `0 < b_1 < ⋯ < b_k` (`IsIncr 0 l`). -/

/-- `0 ≤ p < l₀ < l₁ < ⋯`: the list is strictly increasing and starts above `p`. -/
def IsIncr : ℝ → List ℝ → Prop
  | _, [] => True
  | p, x :: xs => p < x ∧ IsIncr x xs

/-- `c(x) = 1/(x+2)`. -/
noncomputable def cOf (x : ℝ) : ℝ := (x + 2)⁻¹

/-- One term of `K`: `4 (q - p) / ((q+2)² (p+2)²)` for consecutive bets `p < q`. -/
noncomputable def Kterm (p q : ℝ) : ℝ := 4 * (q - p) / ((q + 2) ^ 2 * (p + 2) ^ 2)

/-- `K` for the bets `l` following the bet (or `b_0 = 0`) `p`. -/
noncomputable def KL : ℝ → List ℝ → ℝ
  | _, [] => 0
  | p, x :: xs => Kterm p x + KL x xs

/-- The sum `K` of the paper for the bets `l = [b_1, …, b_k]`, with `b_0 = 0`. -/
noncomputable def KofList (l : List ℝ) : ℝ := KL 0 l

/-- `c_last³ + ∑ (c_{i-1} - c_i)³`, the bracket of the identity, for the bets `l` after `p`. -/
noncomputable def Phi : ℝ → List ℝ → ℝ
  | p, [] => cOf p ^ 3
  | p, x :: xs => (cOf p - cOf x) ^ 3 + Phi x xs

/-- The last element of `p :: l`: the largest bet. -/
def lastOf : ℝ → List ℝ → ℝ
  | p, [] => p
  | _, x :: xs => lastOf x xs

/-- Insert a new bet into an increasing list of bets. -/
noncomputable def ins (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: ins x ys

lemma Kterm_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Kterm p q = 4 / 3 * (cOf p ^ 3 - cOf q ^ 3) - 4 / 3 * (cOf p - cOf q) ^ 3 := by
  unfold Kterm cOf
  field_simp
  ring

lemma IsIncr.mono {p p' : ℝ} (h : p' ≤ p) : ∀ {l : List ℝ}, IsIncr p l → IsIncr p' l
  | [], _ => trivial
  | _ :: _, h' => ⟨lt_of_le_of_lt h h'.1, h'.2⟩

lemma IsIncr.forall_gt : ∀ {p : ℝ} {l : List ℝ}, IsIncr p l → ∀ y ∈ l, p < y
  | _, [], _, y, hy => by simp at hy
  | p, x :: xs, h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (IsIncr.forall_gt h.2 y hy)

/-- The identity `KL p l = (4/3)(c_p³ - Φ p l)`; for `p = 0` it is
`1/6 - K = (4/3)(c_k³ + ∑ (c_{i-1} - c_i)³)`. -/
lemma KL_eq : ∀ {p : ℝ} {l : List ℝ}, 0 ≤ p → IsIncr p l → KL p l = 4 / 3 * (cOf p ^ 3 - Phi p l)
  | p, [], _, _ => by simp [KL, Phi]
  | p, x :: xs, hp, h => by
    have hx : 0 ≤ x := le_trans hp h.1.le
    rw [KL, Phi, KL_eq hx h.2, Kterm_eq hp hx]; ring

theorem sixth_sub_KofList {l : List ℝ} (h : IsIncr 0 l) : 1 / 6 - KofList l = 4 / 3 * Phi 0 l := by
  rw [KofList, KL_eq le_rfl h, cOf]; norm_num; ring

lemma cOf_pos {x : ℝ} (hx : 0 ≤ x) : 0 < cOf x := by unfold cOf; positivity

lemma cOf_le_half {x : ℝ} (hx : 0 ≤ x) : cOf x ≤ 1 / 2 := by
  unfold cOf; rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith

lemma cOf_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cOf y ≤ cOf x :=
  inv_anti₀ (by linarith) (by linarith)

lemma Phi_pos : ∀ {p : ℝ} {l : List ℝ}, 0 ≤ p → IsIncr p l → 0 < Phi p l
  | p, [], hp, _ => by simp only [Phi]; exact pow_pos (cOf_pos hp) 3
  | p, x :: xs, hp, h => by
    simp only [Phi]
    have hx : 0 ≤ x := le_trans hp h.1.le
    have := Phi_pos hx h.2
    have := cOf_anti hp h.1.le
    have : 0 ≤ (cOf p - cOf x) ^ 3 := pow_nonneg (by linarith) 3
    linarith

/-- `K < 1/6`. -/
theorem KofList_lt_sixth {l : List ℝ} (h : IsIncr 0 l) : KofList l < 1 / 6 := by
  have := sixth_sub_KofList h; have := Phi_pos le_rfl h; linarith

lemma Kterm_pos {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) : 0 < Kterm p q := by
  unfold Kterm
  have : 0 < q - p := by linarith
  have : 0 < q + 2 := by linarith
  positivity

lemma KL_nonneg : ∀ {p : ℝ} {l : List ℝ}, 0 ≤ p → IsIncr p l → 0 ≤ KL p l
  | _, [], _, _ => le_rfl
  | p, x :: xs, hp, h => by
    simp only [KL]
    have := Kterm_pos hp h.1
    have := KL_nonneg (le_trans hp h.1.le) h.2
    linarith

lemma KofList_nonneg {l : List ℝ} (h : IsIncr 0 l) : 0 ≤ KofList l := KL_nonneg le_rfl h

lemma isIncr_ins : ∀ {p x : ℝ} {l : List ℝ}, IsIncr p l → p < x → x ∉ l → IsIncr p (ins x l)
  | p, x, [], _, hpx, _ => ⟨hpx, trivial⟩
  | p, x, y :: ys, h, hpx, hx => by
    simp only [ins]
    split_ifs with hxy
    · exact ⟨hpx, hxy, h.2⟩
    · have hyx : y < x := lt_of_le_of_ne (not_lt.1 hxy) (fun e => hx (e ▸ List.mem_cons_self))
      exact ⟨h.1, isIncr_ins h.2 hyx (fun hm => hx (List.mem_cons_of_mem _ hm))⟩

/-- Splitting a gap raises `K`: `Kterm p x + Kterm x y > Kterm p y` for `0 ≤ p < x < y`. -/
lemma Kterm_split {p x y : ℝ} (hp : 0 ≤ p) (hpx : p < x) (hxy : x < y) :
    Kterm p y < Kterm p x + Kterm x y := by
  have hx : 0 ≤ x := le_trans hp hpx.le
  have hy : 0 ≤ y := le_trans hx hxy.le
  rw [Kterm_eq hp hy, Kterm_eq hp hx, Kterm_eq hx hy]
  have h1 : cOf x < cOf p := inv_strictAnti₀ (by linarith) (by linarith)
  have h2 : cOf y < cOf x := inv_strictAnti₀ (by linarith) (by linarith)
  have : 0 < (cOf p - cOf x) * (cOf x - cOf y) * (cOf p - cOf y) := by
    have := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
    exact mul_pos this (by linarith)
  nlinarith

lemma KL_lt_ins : ∀ {p x : ℝ} {l : List ℝ}, 0 ≤ p → IsIncr p l → p < x → x ∉ l →
    KL p l < KL p (ins x l)
  | p, x, [], hp, _, hpx, _ => by simp only [ins, KL]; linarith [Kterm_pos hp hpx]
  | p, x, y :: ys, hp, h, hpx, hx => by
    simp only [ins]
    split_ifs with hxy
    · simp only [KL]
      linarith [Kterm_split hp hpx hxy]
    · have hyx : y < x := lt_of_le_of_ne (not_lt.1 hxy) (fun e => hx (e ▸ List.mem_cons_self))
      simp only [KL]
      have := KL_lt_ins (le_trans hp h.1.le) h.2 hyx (fun hm => hx (List.mem_cons_of_mem _ hm))
      linarith

/-- `K` increases when a bet is added to the set of bets. -/
theorem KofList_lt_ins {l : List ℝ} {x : ℝ} (h : IsIncr 0 l) (hx : 0 < x) (hxl : x ∉ l) :
    KofList l < KofList (ins x l) ∧ IsIncr 0 (ins x l) :=
  ⟨KL_lt_ins le_rfl h hx hxl, isIncr_ins h hx hxl⟩

/-- All gaps between consecutive bets (with `b_0 = p`) are at most `δ`. -/
def GapsLe (δ : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | p, x :: xs => x - p ≤ δ ∧ GapsLe δ x xs

lemma Phi_le {δ : ℝ} (hδ : 0 ≤ δ) : ∀ {p : ℝ} {l : List ℝ}, 0 ≤ p → IsIncr p l → GapsLe δ p l →
    Phi p l ≤ cOf (lastOf p l) ^ 3 + (δ / 4) ^ 2 * (cOf p - cOf (lastOf p l))
  | p, [], _, _, _ => by simp [Phi, lastOf]
  | p, x :: xs, hp, h, hg => by
    simp only [Phi, lastOf]
    have hx : 0 ≤ x := le_trans hp h.1.le
    have ih := Phi_le hδ hx h.2 hg.2
    have hd0 : 0 ≤ cOf p - cOf x := by linarith [cOf_anti hp h.1.le]
    have hd1 : cOf p - cOf x ≤ δ / 4 := by
      have e : cOf p - cOf x = (x - p) * cOf p * cOf x := by
        unfold cOf; field_simp; ring
      rw [e]
      have h1 := cOf_le_half hp; have h2 := cOf_le_half hx
      have h3 := cOf_pos hp; have h4 := cOf_pos hx
      have h5 : cOf p * cOf x ≤ 1 / 4 := by nlinarith
      have h6 : 0 ≤ x - p := by linarith [h.1]
      calc (x - p) * cOf p * cOf x = (x - p) * (cOf p * cOf x) := by ring
        _ ≤ δ * (1 / 4) := mul_le_mul hg.1 h5 (by positivity) hδ
        _ = δ / 4 := by ring
    have : (cOf p - cOf x) ^ 3 ≤ (δ / 4) ^ 2 * (cOf p - cOf x) := by
      have : (cOf p - cOf x) ^ 2 ≤ (δ / 4) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
      nlinarith
    linarith

lemma lastOf_ge : ∀ {p : ℝ} {l : List ℝ}, IsIncr p l → p ≤ lastOf p l
  | _, [], _ => le_rfl
  | _, _ :: _, h => le_trans h.1.le (lastOf_ge h.2)

/-- A quantitative bound: if the largest bet is at least `M ≥ 0` and all gaps (with `b_0 = 0`)
are at most `δ`, then `0 < 1/6 - K ≤ (4/3)(1/(M+2)³ + δ²/32)`. -/
theorem sixth_sub_KofList_le {l : List ℝ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (h : IsIncr 0 l)
    (hg : GapsLe δ 0 l) (hlast : M ≤ lastOf 0 l) :
    1 / 6 - KofList l ≤ 4 / 3 * (cOf M ^ 3 + δ ^ 2 / 32) := by
  rw [sixth_sub_KofList h]
  have h1 := Phi_le hδ le_rfl h hg
  have hl0 : 0 ≤ lastOf 0 l := lastOf_ge h
  have h2 : cOf (lastOf 0 l) ^ 3 ≤ cOf M ^ 3 :=
    pow_le_pow_left₀ (cOf_pos hl0).le (cOf_anti hM hlast) 3
  have h3 : cOf 0 - cOf (lastOf 0 l) ≤ 1 / 2 := by
    have := cOf_pos hl0; have : cOf 0 = 1 / 2 := by unfold cOf; norm_num
    linarith
  have h4 : (δ / 4) ^ 2 * (cOf 0 - cOf (lastOf 0 l)) ≤ (δ / 4) ^ 2 * (1 / 2) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- `K → 1/6` and `V = K/(1+K) → 1/7` when the largest bet tends to infinity and the largest gap
between consecutive bets, `b_0 = 0` included, tends to `0`: for every `ε > 0` there are `M` and
`δ > 0` such that for all bets with largest bet at least `M` and all gaps at most `δ`,
`1/6 - ε < K < 1/6` and `1/7 - ε < K/(1+K) < 1/7`. -/
theorem KofList_tendsto (ε : ℝ) (hε : 0 < ε) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ l : List ℝ, IsIncr 0 l → GapsLe δ 0 l → M ≤ lastOf 0 l →
      (1 / 6 - ε < KofList l ∧ KofList l < 1 / 6) ∧
      (1 / 7 - ε < KofList l / (1 + KofList l) ∧ KofList l / (1 + KofList l) < 1 / 7) := by
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  refine ⟨3 / η, η, hη0, fun l h hg hlast => ?_⟩
  have hM : 0 ≤ 3 / η := by positivity
  have hb := sixth_sub_KofList_le hM hη0.le h hg hlast
  have hc : cOf (3 / η) ^ 3 ≤ η / 3 := by
    have h1 : cOf (3 / η) ≤ η / 3 := by
      unfold cOf
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      rw [inv_div]; linarith
    have h0 : 0 < cOf (3 / η) := cOf_pos hM
    have h2 : cOf (3 / η) ≤ 1 := le_trans h1 (by linarith)
    calc cOf (3 / η) ^ 3 ≤ cOf (3 / η) ^ 1 := pow_le_pow_of_le_one h0.le h2 (by norm_num)
      _ ≤ η / 3 := by simpa using h1
  have hd : η ^ 2 / 32 ≤ η / 32 := by nlinarith
  have hK1 : 1 / 6 - KofList l < ε := by nlinarith
  have hK2 := KofList_lt_sixth h
  have hK0 := KofList_nonneg h
  refine ⟨⟨by linarith, hK2⟩, ?_, ?_⟩
  · have e : 1 / 7 - KofList l / (1 + KofList l) = 6 * (1 / 6 - KofList l) / (7 * (1 + KofList l)) := by
      field_simp; ring
    have : 6 * (1 / 6 - KofList l) / (7 * (1 + KofList l)) ≤ 6 * (1 / 6 - KofList l) / 7 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- The function form and the list form of `K` agree: `K` for `b_1, …, b_k` (with `b_0 = 0`) is
`KofList [b 1, …, b k]`. -/
lemma Ksum_eq_KofList {k : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    Ksum k b = KofList ((List.range k).map fun i => b (i + 1)) := by
  have key : ∀ (k : ℕ) (b : ℕ → ℝ), ∑ i ∈ range k, Kterm (b i) (b (i + 1)) =
      KL (b 0) ((List.range k).map fun i => b (i + 1)) := by
    intro k
    induction k with
    | zero => intro b; simp [KL]
    | succ k ih =>
      intro b
      rw [sum_range_succ', List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [KL]
      have := ih (fun i => b (i + 1))
      rw [add_comm]
      congr 1
  rw [KofList, ← hb0, ← key, Ksum, sum_Icc_one_eq]
  rfl

end VNGeneral.BetsCommon
