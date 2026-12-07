import KuhnLean.Auctions.MixedEq

/-!
# Remarks `mx:rem:rounded` and `mx:rem:random` (Remarks 19 and 20 of the discrete auctions paper)

Remark 19 (ties lost):
* `rem19_no_pure`: for `x ≥ 3` no bidding function is a symmetric equilibrium (by Theorem 16(iv));
  `rem19_rounded`: in particular not `⌊v² / (2x)⌋` (natural-number division);
  `rem19_rounded_small`: for `x ≤ 2` the function `⌊v² / (2x)⌋` is the symmetric equilibrium.
* `rem19_sqrt`: for `x ≥ 2` the sorted strategy with the numbers `H(k) = min {S, √(2S(k + 1))}`
  is not a symmetric equilibrium: the value `v = ⌈√(2S)⌉ - 1` makes the bid 0 and gains from the
  bid 1, since `v c(0) = v √(2S) > S`. Its probabilities are real numbers, so this statement uses
  real-valued strategies. `rem19_H0`: `H(0)² = 2S > S + H(0)` for these numbers.

Remark 20 (ties broken at random):
* Lemma 14 applies (`MixedSorted.lemma14_a` to `lemma14_d` are stated for both tie rules);
* `rem20_two_bids`: a value that makes the bids `k` and `k + 1` satisfies `v (c(k) + c(k + 1)) = 2S`;
* `rem20_family`: for `x = 2` and every `p ∈ [0, 1]`, the strategy in which the values 0 and 1 bid
  0 and the value 2 bids 1 with probability `p` and 0 otherwise is a symmetric equilibrium;
  `rem20_not_unique`: so the symmetric equilibrium is not unique; `rem20_ends`: the ends `p = 0`
  and `p = 1` are the pure strategies `(0, 0, 0)` and `(0, 0, 1)`.
* The findings of the support search quoted at the end of Remark 20, in exact form:
  `rem20_unique_01` (for `x ≤ 1` the symmetric equilibrium is unique: every value bids 0);
  `rem20_family3`, `rem20_not_unique_3` (`x = 3`) and `rem20_family4`, `rem20_not_unique_4`
  (`x = 4`): one-parameter families of symmetric equilibria, so it is not unique.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Auctions.MixedRemarks

open Auctions.MixedModel Auctions.MixedSorted Auctions.MixedEq Auctions.MixedPhi

/-- The pure strategy of a bidding function `β`: the value `v` bids `β v` with probability 1. -/
def pureOf (β : ℕ → ℕ) : ℕ → ℕ → ℚ := fun v b => if β v = b then 1 else 0

/-- Remark 19: when ties are lost and `x ≥ 3`, no bidding function is a symmetric equilibrium. -/
theorem rem19_no_pure {x : ℕ} (hx : 3 ≤ x) (β : ℕ → ℕ) : ¬ IsSymEq .N x (pureOf β) := by
  intro h
  have hstrat := h.1
  have hpure : IsPure x (sigmaStar x) := by
    intro v hv
    have hβ : β v ≤ x := by
      by_contra hlt
      push Not at hlt
      have h1 := (hstrat v hv).2
      have h0 : ∑ b ∈ range (x + 1), pureOf β v b = 0 := sum_eq_zero fun b hb => by
        have := mem_range.mp hb
        simp only [pureOf, ite_eq_right_iff]
        intro hb'
        exact absurd hb' (by omega)
      rw [h0] at h1
      exact zero_ne_one h1
    refine ⟨β v, hβ, ?_⟩
    rw [← uniqueness h hv hβ]
    simp [pureOf]
  have := (thm16_iv x).mp hpure
  omega

/-- Remark 19: the continuous equilibrium `v² / (2x)` rounded down is not a symmetric equilibrium
for `x ≥ 3`. -/
theorem rem19_rounded {x : ℕ} (hx : 3 ≤ x) : ¬ IsSymEq .N x (pureOf fun v => v ^ 2 / (2 * x)) :=
  rem19_no_pure hx _

/-! The numbers of the recursion for `x ≤ 2`: `(1)`, `(2)`, `(2, 3)`. -/

theorem Hm_0_1 : MixedDefs.Hm 0 1 = 1 := by
  have := MixedDefs.H_self 0
  norm_num at this
  exact this

theorem Hm_1_1 : MixedDefs.Hm 1 1 = 2 := by
  have hT : MixedDefs.T 1 = 0 := (MixedRec.T_eq_zero_iff 1).mpr le_rfl
  have := MixedDefs.H_T 1
  rw [hT] at this
  show MixedDefs.H 1 0 = 2
  rw [this]
  norm_num

theorem Hm_1_2 : MixedDefs.Hm 1 2 = 2 := by
  show MixedDefs.H 1 1 = 2
  rw [MixedDefs.H_self]
  norm_num

theorem Hm_2_1 : MixedDefs.Hm 2 1 = 2 := by
  have hphi0 : MixedDefs.phi (2 + 1) (0 : ℚ) = 2 := by
    symm
    refine (lemma15_a (K := ℚ) (S := 2 + 1) (by norm_num) (by norm_num : (0 : ℚ) < 2)).mpr
      ⟨?_, ?_⟩ <;> norm_num
  rw [show MixedDefs.Hm 2 1 = MixedDefs.H 2 0 from rfl, MixedDefs.H_def, MixedDefs.Hm_zero, hphi0]
  norm_num

theorem Hm_2_2 : MixedDefs.Hm 2 2 = 3 := by
  have hphi2 : ((2 : ℕ) : ℚ) + 1 ≤ MixedDefs.phi (2 + 1) (2 : ℚ) := by
    have := (lemma15_c (K := ℚ) 2 2).mpr (by norm_num)
    rwa [Nat.cast_add_one] at this
  rw [show MixedDefs.Hm 2 2 = MixedDefs.H 2 1 from rfl, MixedDefs.H_def,
    show MixedDefs.Hm 2 1 = 2 from Hm_2_1, min_eq_left hphi2]
  norm_num

theorem Hm_2_3 : MixedDefs.Hm 2 3 = 3 := by
  show MixedDefs.H 2 2 = 3
  rw [MixedDefs.H_self]
  norm_num

/-- For `x ≤ 2`, the rounded continuous equilibrium `⌊v² / (2x)⌋` is the symmetric equilibrium. -/
theorem rem19_rounded_small {x : ℕ} (hx : x ≤ 2) :
    IsSymEq .N x (pureOf fun v => v ^ 2 / (2 * x)) := by
  rw [thm16]
  intro v hv k hk
  interval_cases x <;> interval_cases v <;> interval_cases k <;>
    norm_num [pureOf, sigmaStar, sorted, overlap, MixedDefs.Hm_zero, Hm_0_1, Hm_1_1, Hm_1_2,
      Hm_2_1, Hm_2_2, Hm_2_3]

/-! ## The sorted strategy with the numbers `min {S, √(2S(k + 1))}` -/

/-- `Gsqrt x (k + 1) = H(k) = min {S, √(2 S (k + 1))}` and `Gsqrt x 0 = H(-1) = 0`. -/
noncomputable def Gsqrt (x : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => min ((x : ℝ) + 1) (√(2 * ((x : ℝ) + 1) * ((k : ℝ) + 1)))

theorem sortedNumbers_sqrt (x : ℕ) : SortedNumbers x (Gsqrt x) where
  zero := rfl
  mono := by
    intro k
    cases k with
    | zero =>
      simp only [Gsqrt]
      exact le_min (by positivity) (Real.sqrt_nonneg _)
    | succ k =>
      simp only [Gsqrt]
      apply min_le_min_left
      apply Real.sqrt_le_sqrt
      push_cast
      have : (0 : ℝ) ≤ 2 * ((x : ℝ) + 1) := by positivity
      nlinarith
  top := by
    simp only [Gsqrt]
    apply min_eq_left
    apply Real.le_sqrt_of_sq_le
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    nlinarith

theorem Gsqrt_one {x : ℕ} (hx : 2 ≤ x) : Gsqrt x 1 = √(2 * ((x : ℝ) + 1)) := by
  simp only [Gsqrt, Nat.cast_zero, zero_add, mul_one]
  apply min_eq_right
  rw [Real.sqrt_le_left (by positivity)]
  have : (2 : ℝ) ≤ x := by exact_mod_cast hx
  nlinarith

/-- Remark 19: for these numbers `H(0)² = 2S > S + H(0)` when `x ≥ 2`. -/
theorem rem19_H0 {x : ℕ} (hx : 2 ≤ x) :
    Gsqrt x 1 ^ 2 = 2 * ((x : ℝ) + 1) ∧ (x : ℝ) + 1 + Gsqrt x 1 < Gsqrt x 1 ^ 2 := by
  rw [Gsqrt_one hx, Real.sq_sqrt (by positivity)]
  refine ⟨rfl, ?_⟩
  have h2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have : √(2 * ((x : ℝ) + 1)) < (x : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith

/-- Remark 19: for `x ≥ 2`, in the sorted strategy with the numbers `H(k) = min {S, √(2S(k + 1))}`
the value `v = ⌈√(2S)⌉ - 1` makes the bid 0 and gains from the bid 1, so that this strategy is not
a symmetric equilibrium when ties are lost. -/
theorem rem19_sqrt {x : ℕ} (hx : 2 ≤ x) :
    ⌈√(2 * ((x : ℝ) + 1))⌉₊ - 1 ≤ x ∧
      0 < sorted (Gsqrt x) (⌈√(2 * ((x : ℝ) + 1))⌉₊ - 1) 0 ∧
      expPay .N x (sorted (Gsqrt x)) (⌈√(2 * ((x : ℝ) + 1))⌉₊ - 1) 0 <
        expPay .N x (sorted (Gsqrt x)) (⌈√(2 * ((x : ℝ) + 1))⌉₊ - 1) 1 ∧
      ¬ IsSymEq .N x (sorted (Gsqrt x)) := by
  set t := √(2 * ((x : ℝ) + 1)) with ht
  set v := ⌈t⌉₊ - 1 with hv
  have hG := sortedNumbers_sqrt x
  have hσ := isStrategy_sorted hG
  have h2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have htS : t < (x : ℝ) + 1 := by
    rw [ht, Real.sqrt_lt' (by positivity)]; nlinarith
  have htsq : t ^ 2 = 2 * ((x : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hceil1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr ht0
  have hvR : (v : ℝ) = (⌈t⌉₊ : ℝ) - 1 := by
    rw [hv, Nat.cast_sub hceil1]; push_cast; ring
  have hvlt : (v : ℝ) < t := by
    rw [hvR]; linarith [Nat.ceil_lt_add_one ht0.le]
  have hvge : t - 1 ≤ (v : ℝ) := by
    rw [hvR]; linarith [Nat.le_ceil t]
  have hvx : v ≤ x := by
    have : (v : ℝ) < (x : ℝ) + 1 := by linarith
    have : v < x + 1 := by exact_mod_cast this
    omega
  have hmake : 0 < sorted (Gsqrt x) v 0 := by
    unfold sorted
    rw [overlap_pos_iff, Gsqrt_one hx]
    simp only [Gsqrt]
    refine ⟨by positivity, hvlt, ht0⟩
  have hc0 : c x (sorted (Gsqrt x)) 0 = t := by
    rw [c_sorted hG (Nat.zero_le x)]
    show Gsqrt x 1 - 0 = t
    rw [Gsqrt_one hx, sub_zero]
  have hgain : U .N x (sorted (Gsqrt x)) v 0 < U .N x (sorted (Gsqrt x)) v 1 := by
    have hd := diff_N (x := x) (σ := sorted (Gsqrt x)) v 0
    rw [hc0] at hd
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    -- `v t ≥ (t - 1) t = 2S - t > S`
    have : (x : ℝ) + 1 < v * t := by nlinarith [mul_le_mul_of_nonneg_right hvge ht0.le]
    simp only [zero_add] at hd
    linarith
  have hpay : expPay .N x (sorted (Gsqrt x)) v 0 < expPay .N x (sorted (Gsqrt x)) v 1 := by
    rw [expPay_eq hσ v (Nat.zero_le x), expPay_eq hσ v (by omega)]
    have : (0 : ℝ) < 2 * ((x : ℝ) + 1) := by positivity
    exact div_lt_div_of_pos_right hgain this
  refine ⟨hvx, hmake, hpay, fun h => ?_⟩
  have := h.2 v hvx 0 (Nat.zero_le x) hmake 1 (by omega)
  linarith

/-! ## Remark 20: ties broken at random -/

section Random
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Remark 20: when ties are broken at random, a value `v` that makes the bids `k` and `k + 1`
satisfies `v (c(k) + c(k + 1)) = 2 S`, by (`ap:eq:diffR`). -/
theorem rem20_two_bids {x : ℕ} {σ : ℕ → ℕ → K} (h : IsSymEq .R x σ) {v k : ℕ} (hv : v ≤ x)
    (hk : k + 1 ≤ x) (h1 : 0 < σ v k) (h2 : 0 < σ v (k + 1)) :
    (v : K) * (c x σ k + c x σ (k + 1)) = 2 * ((x : K) + 1) := by
  have u1 := U_le h hv (by omega) h1 hk
  have u2 := U_le h hv hk h2 (show k ≤ x by omega)
  have hd := diff_R (x := x) (σ := σ) v k
  linarith

end Random

/-- The strategy of Remark 20 for `x = 2`: the values 0 and 1 bid 0, the value 2 bids 1 with
probability `p` and 0 otherwise. -/
def sigmaP (p : ℚ) : ℕ → ℕ → ℚ := fun v b =>
  if v = 2 then (if b = 0 then 1 - p else if b = 1 then p else 0) else (if b = 0 then 1 else 0)

/-- Remark 20: for `x = 2` and ties broken at random, every `p ∈ [0, 1]` gives a symmetric
equilibrium. -/
theorem rem20_family {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsSymEq .R 2 (sigmaP p) := by
  have hstrat : IsStrategy 2 (sigmaP p) := by
    intro v hv
    refine ⟨fun b hb => ?_, ?_⟩
    · interval_cases v <;> interval_cases b <;> norm_num [sigmaP] <;> linarith
    · interval_cases v <;> simp [sigmaP, sum_range_succ]
  rw [isSymEq_iff_U]
  refine ⟨hstrat, ?_⟩
  have hc0 : c 2 (sigmaP p) 0 = 3 - p := by
    simp [c, sigmaP, sum_range_succ]; ring
  have hc1 : c 2 (sigmaP p) 1 = p := by simp [c, sigmaP]
  have hc2 : c 2 (sigmaP p) 2 = 0 := by simp [c, sigmaP]
  have hL0 : L 2 (sigmaP p) 0 = 0 := L_zero
  have hL1 : L 2 (sigmaP p) 1 = 3 - p := by simp [L, hc0]
  have hL2 : L 2 (sigmaP p) 2 = 3 := by simp [L, sum_range_succ, hc0, hc1]
  have hU : ∀ v b, U .R 2 (sigmaP p) v b = v * (2 * L 2 (sigmaP p) b + c 2 (sigmaP p) b) - 6 * b := by
    intro v b; simp only [U, W]; push_cast; ring
  intro v hv b hb hpos b' hb'
  rw [hU, hU]
  have hvb : (v = 0 ∧ b = 0) ∨ (v = 1 ∧ b = 0) ∨ (v = 2 ∧ (b = 0 ∨ b = 1)) := by
    revert hpos
    interval_cases v <;> interval_cases b <;> simp [sigmaP]
  rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    interval_cases b' <;> simp only [hL0, hL1, hL2, hc0, hc1, hc2] <;> norm_num <;> linarith

/-- Remark 20: for `x = 2` with ties broken at random the symmetric equilibrium is not unique. -/
theorem rem20_not_unique :
    ∃ σ σ' : ℕ → ℕ → ℚ, IsSymEq .R 2 σ ∧ IsSymEq .R 2 σ' ∧ σ 2 1 ≠ σ' 2 1 :=
  ⟨sigmaP 0, sigmaP 1, rem20_family le_rfl zero_le_one, rem20_family zero_le_one le_rfl,
    by norm_num [sigmaP]⟩

/-- Remark 20: the ends of the family are the symmetric pure equilibria `(0, 0, 0)` and
`(0, 0, 1)`. -/
theorem rem20_ends :
    (∀ v ≤ 2, ∀ b ≤ 2, sigmaP 0 v b = pureOf (fun _ => 0) v b) ∧
      ∀ v ≤ 2, ∀ b ≤ 2, sigmaP 1 v b = pureOf (fun v => if v = 2 then 1 else 0) v b := by
  constructor <;> intro v hv b hb <;> interval_cases v <;> interval_cases b <;>
    norm_num [sigmaP, pureOf]

/-! ## The search over supports quoted in Remark 20 (ties broken at random, `x ≤ 4`)

The paper reports (from a floating-point linear-programming search) that with ties broken at
random the symmetric equilibrium is unique, and in pure strategies, for `x = 0` and `1`, and that it
is not unique for `x = 2`, `3` and `4`. Exact versions: `rem20_unique_01`, `rem20_not_unique`
(`x = 2`), `rem20_family3`, `rem20_family4`, `rem20_not_unique_3`, `rem20_not_unique_4`. -/

/-- For `x ≤ 1` and ties broken at random, the only symmetric equilibrium is the pure strategy in
which every value bids 0. -/
theorem rem20_unique_01 {x : ℕ} (hx : x ≤ 1) (σ : ℕ → ℕ → ℚ) :
    IsSymEq .R x σ ↔ ∀ v ≤ x, ∀ b ≤ x, σ v b = if b = 0 then 1 else 0 := by
  constructor
  · intro h v hv b hb
    have hσ := h.1
    have h1 : ∀ w ≤ x, ∀ b ≤ x, 0 < σ w b → b = 0 := by
      intro w hw b hb hpos
      by_contra hb0
      have hb1 : b = 1 := by omega
      have hx1 : x = 1 := by omega
      subst hb1 hx1
      have hopt := U_le h hw hb hpos (Nat.zero_le 1)
      have hd := diff_R (x := 1) (σ := σ) w 0
      have hsum := sum_c hσ
      simp only [sum_range_succ, sum_range_zero, zero_add] at hsum
      have hw1 : (w : ℚ) ≤ 1 := by exact_mod_cast hw
      have hw0 : (0 : ℚ) ≤ w := Nat.cast_nonneg w
      push_cast at hsum hd
      nlinarith
    have hzero : ∀ b ≤ x, b ≠ 0 → σ v b = 0 := fun b hb hb0 =>
      le_antisymm (not_lt.mp fun hpos => hb0 (h1 v hv b hb hpos)) ((hσ v hv).1 b hb)
    by_cases hb0 : b = 0
    · subst hb0
      have hs := (hσ v hv).2
      rw [sum_range_succ', sum_eq_zero fun j hj => hzero (j + 1)
        (by have := mem_range.mp hj; omega) (by omega), zero_add] at hs
      simp [hs]
    · simp [hb0, hzero b hb hb0]
  · intro hσ'
    rw [isSymEq_congr hσ']
    interval_cases x
    · rw [isSymEq_iff_U]
      refine ⟨fun v hv => ⟨fun b hb => by simp; split_ifs <;> norm_num, by simp⟩, ?_⟩
      intro v hv b hb _ b' hb'
      have : b = 0 := by omega
      have : b' = 0 := by omega
      subst_vars
      exact le_rfl
    · have hstrat : IsStrategy 1 (fun _ b : ℕ => if b = 0 then (1 : ℚ) else 0) :=
        fun v hv => ⟨fun b hb => by simp only; split_ifs <;> norm_num, by simp⟩
      rw [isSymEq_iff_U]
      refine ⟨hstrat, ?_⟩
      have hc0 : c 1 (fun _ b : ℕ => if b = 0 then (1 : ℚ) else 0) 0 = 2 := by
        simp [c]
      have hc1 : c 1 (fun _ b : ℕ => if b = 0 then (1 : ℚ) else 0) 1 = 0 := by
        simp [c]
      intro v hv b hb hpos b' hb'
      have hb0 : b = 0 := by
        by_contra hne
        simp [hne] at hpos
      subst hb0
      have hv1 : (v : ℚ) ≤ 1 := by exact_mod_cast hv
      interval_cases b'
      · exact le_rfl
      · simp only [U, W, L, sum_range_succ, sum_range_zero, hc0, hc1]
        push_cast
        nlinarith

/-- The family of Remark 20 for `x = 3`: the values 0 and 1 bid 0, the value 2 bids 1 with
probability `p` and 0 otherwise, the value 3 bids 1. -/
def sigma3 (p : ℚ) : ℕ → ℕ → ℚ := fun v b =>
  if v = 2 then (if b = 0 then 1 - p else if b = 1 then p else 0)
  else if v = 3 then (if b = 1 then 1 else 0)
  else (if b = 0 then 1 else 0)

/-- For `x = 3` and ties broken at random, every `p ∈ [0, 1]` gives a symmetric equilibrium; its
ends are the symmetric pure equilibria `(0, 0, 0, 1)` and `(0, 0, 1, 1)`. -/
theorem rem20_family3 {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsSymEq .R 3 (sigma3 p) := by
  have hstrat : IsStrategy 3 (sigma3 p) := by
    intro v hv
    refine ⟨fun b hb => ?_, ?_⟩
    · interval_cases v <;> interval_cases b <;> norm_num [sigma3] <;> linarith
    · interval_cases v <;> simp [sigma3, sum_range_succ]
  rw [isSymEq_iff_U]
  refine ⟨hstrat, ?_⟩
  have hc0 : c 3 (sigma3 p) 0 = 3 - p := by norm_num [c, sigma3, sum_range_succ]; ring
  have hc1 : c 3 (sigma3 p) 1 = 1 + p := by norm_num [c, sigma3, sum_range_succ]; ring
  have hc2 : c 3 (sigma3 p) 2 = 0 := by norm_num [c, sigma3, sum_range_succ]
  have hc3 : c 3 (sigma3 p) 3 = 0 := by norm_num [c, sigma3, sum_range_succ]
  have hL1 : L 3 (sigma3 p) 1 = 3 - p := by simp [L, hc0]
  have hL2 : L 3 (sigma3 p) 2 = 4 := by simp [L, sum_range_succ, hc0, hc1]; ring
  have hL3 : L 3 (sigma3 p) 3 = 4 := by simp [L, sum_range_succ, hc0, hc1, hc2]; ring
  have hU : ∀ v b, U .R 3 (sigma3 p) v b =
      v * (2 * L 3 (sigma3 p) b + c 3 (sigma3 p) b) - 8 * b := by
    intro v b; simp only [U, W]; push_cast; ring
  intro v hv b hb hpos b' hb'
  rw [hU, hU]
  have hvb : (v = 0 ∧ b = 0) ∨ (v = 1 ∧ b = 0) ∨ (v = 2 ∧ (b = 0 ∨ b = 1)) ∨ (v = 3 ∧ b = 1) := by
    revert hpos
    interval_cases v <;> interval_cases b <;> simp [sigma3]
  rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases b' <;> simp only [L_zero, hL1, hL2, hL3, hc0, hc1, hc2, hc3] <;> norm_num <;>
    linarith

/-- The family of Remark 20 for `x = 4`: the values 0 and 1 bid 0, the value 2 bids 1 with
probability `q` and 0 otherwise, the values 3 and 4 bid 1. -/
def sigma4 (q : ℚ) : ℕ → ℕ → ℚ := fun v b =>
  if v = 2 then (if b = 0 then 1 - q else if b = 1 then q else 0)
  else if 3 ≤ v then (if b = 1 then 1 else 0)
  else (if b = 0 then 1 else 0)

/-- For `x = 4` and ties broken at random, every `q ∈ [0, 1/2]` gives a symmetric equilibrium; for
`q = 0` it is the symmetric pure equilibrium `(0, 0, 0, 1, 1)`. -/
theorem rem20_family4 {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) : IsSymEq .R 4 (sigma4 q) := by
  have hstrat : IsStrategy 4 (sigma4 q) := by
    intro v hv
    refine ⟨fun b hb => ?_, ?_⟩
    · interval_cases v <;> interval_cases b <;> norm_num [sigma4] <;> linarith
    · interval_cases v <;> simp [sigma4, sum_range_succ]
  rw [isSymEq_iff_U]
  refine ⟨hstrat, ?_⟩
  have hc0 : c 4 (sigma4 q) 0 = 3 - q := by norm_num [c, sigma4, sum_range_succ]; ring
  have hc1 : c 4 (sigma4 q) 1 = 2 + q := by norm_num [c, sigma4, sum_range_succ]; ring
  have hc2 : c 4 (sigma4 q) 2 = 0 := by norm_num [c, sigma4, sum_range_succ]
  have hc3 : c 4 (sigma4 q) 3 = 0 := by norm_num [c, sigma4, sum_range_succ]
  have hc4 : c 4 (sigma4 q) 4 = 0 := by norm_num [c, sigma4, sum_range_succ]
  have hL1 : L 4 (sigma4 q) 1 = 3 - q := by simp [L, hc0]
  have hL2 : L 4 (sigma4 q) 2 = 5 := by simp [L, sum_range_succ, hc0, hc1]; ring
  have hL3 : L 4 (sigma4 q) 3 = 5 := by simp [L, sum_range_succ, hc0, hc1, hc2]; ring
  have hL4 : L 4 (sigma4 q) 4 = 5 := by simp [L, sum_range_succ, hc0, hc1, hc2, hc3]; ring
  have hU : ∀ v b, U .R 4 (sigma4 q) v b =
      v * (2 * L 4 (sigma4 q) b + c 4 (sigma4 q) b) - 10 * b := by
    intro v b; simp only [U, W]; push_cast; ring
  intro v hv b hb hpos b' hb'
  rw [hU, hU]
  have hvb : (v = 0 ∧ b = 0) ∨ (v = 1 ∧ b = 0) ∨ (v = 2 ∧ (b = 0 ∨ b = 1)) ∨
      (v = 3 ∧ b = 1) ∨ (v = 4 ∧ b = 1) := by
    revert hpos
    interval_cases v <;> interval_cases b <;> simp [sigma4]
  rcases hvb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases b' <;> simp only [L_zero, hL1, hL2, hL3, hL4, hc0, hc1, hc2, hc3, hc4] <;>
    norm_num <;> linarith

theorem rem20_not_unique_3 :
    ∃ σ σ' : ℕ → ℕ → ℚ, IsSymEq .R 3 σ ∧ IsSymEq .R 3 σ' ∧ σ 2 1 ≠ σ' 2 1 :=
  ⟨sigma3 0, sigma3 1, rem20_family3 le_rfl zero_le_one, rem20_family3 zero_le_one le_rfl,
    by norm_num [sigma3]⟩

theorem rem20_not_unique_4 :
    ∃ σ σ' : ℕ → ℕ → ℚ, IsSymEq .R 4 σ ∧ IsSymEq .R 4 σ' ∧ σ 2 1 ≠ σ' 2 1 :=
  ⟨sigma4 0, sigma4 (1 / 2), rem20_family4 le_rfl (by norm_num), rem20_family4 (by norm_num) le_rfl,
    by norm_num [sigma4]⟩

end Auctions.MixedRemarks
