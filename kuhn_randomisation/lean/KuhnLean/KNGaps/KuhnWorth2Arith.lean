import Mathlib

/-!
# Theorem `thm:worth2`, the arithmetic part

The first player's best payoff against a reduced pure strategy `(C, μ, ν)` of the second player
(the second player calls with the `C` highest cards and, after a check, bets with the `μ` lowest and `ν` highest
cards), card by card, as an integer.
-/

namespace KNGaps.KuhnWorth2Arith

open Finset

/-- `a(c)`: the number of betting cards of the reduced strategy below `c`. -/
def aZ (n μ ν c : ℤ) : ℤ := min (c - 1) μ + max 0 (c - 1 - (n - ν))

/-- `max(W_B, W_K, W_F)(c) - (2c - n - 1)` against the reduced strategy `(C, μ, ν)`. -/
def phiC (n C μ ν c : ℤ) : ℤ :=
  max (max (2 * n - 3 * C - 2 * c) (2 * c - 2 * n + C - 1))
    (max (aZ n μ ν c + aZ n μ ν (c + 1) - (μ + ν)) (-2 * aZ n μ ν c))

/-- The first player's best payoff against `(C, μ, ν)`, summed over the deals. -/
def Phi (n C μ ν : ℕ) : ℤ := ∑ c ∈ Icc 1 n, phiC n C μ ν c

/-- The same sum, by recursion (for kernel evaluation). -/
def PhiR (n C μ ν : ℕ) : ℕ → ℤ
  | 0 => 0
  | c + 1 => PhiR n C μ ν c + phiC n C μ ν (c + 1)

lemma Phi_eq_PhiR (n C μ ν : ℕ) : Phi n C μ ν = PhiR n C μ ν n := by
  unfold Phi
  suffices h : ∀ m : ℕ, ∑ c ∈ Icc 1 m, phiC n C μ ν c = PhiR n C μ ν m from h n
  intro m
  induction m with
  | zero => simp [PhiR]
  | succ m ih =>
    rw [PhiR, ← ih, sum_Icc_succ_top (by omega)]
    push_cast; ring

/-- `ε_s` of Theorem `thm:worth2`, for `n = 6k + s`. -/
def eps (k : ℤ) : ℕ → ℤ
  | 0 => k
  | 1 => -k
  | 2 => 2 - k
  | 3 => 1 - k
  | 4 => 1 - k
  | _ => -2 * k

/-- `-2k² + ε_s` for `n = 6k + s`. -/
def V2f (n : ℕ) : ℤ := -2 * ((n / 6 : ℕ) : ℤ) ^ 2 + eps ((n / 6 : ℕ) : ℤ) (n % 6)

/-- `n(n-1)V₂(n)` as the theorem states it, with the exception `n = 8`. -/
def V2 (n : ℕ) : ℤ := if n = 8 then -2 else V2f n


/-! ## Card-by-card lower bounds -/

lemma phi_low {n C μ ν c : ℤ} (h1 : 1 ≤ c) (h2 : c ≤ μ) (hτ : μ + ν ≤ n) :
    2 - 2 * c + max (2 * n - 2 - 3 * C) 0 ≤ phiC n C μ ν c := by
  unfold phiC aZ; omega

lemma phi_midL {n C μ ν c : ℤ} (h1 : μ < c) (h2 : c ≤ n - ν) (hμ : 0 ≤ μ) :
    -2 * μ + max (3 * μ - ν) 0 + max (2 * n - 2 - 3 * C - max (3 * μ - ν) 0 - 2 * (c - μ - 1)) 0
      ≤ phiC n C μ ν c := by
  unfold phiC aZ; omega

lemma phi_midR {n C μ ν c : ℤ} (h1 : μ < c) (h2 : c ≤ n - ν) (hμ : 0 ≤ μ) :
    -2 * μ + max (3 * μ - ν) 0 + max (C - (μ + ν) - 1 - max (ν - 3 * μ) 0 - 2 * (n - ν - c)) 0
      ≤ phiC n C μ ν c := by
  unfold phiC aZ; omega

lemma phi_high {n C μ ν c : ℤ} (h1 : n - ν < c) (h2 : c ≤ n) (hμ : 0 ≤ μ) (hτ : μ + ν ≤ n) :
    μ - ν - 1 + 2 * (c - (n - ν)) + max (C - (μ + ν)) 0 ≤ phiC n C μ ν c := by
  unfold phiC aZ; omega

lemma sum_Ioc_shift (f : ℕ → ℤ) (a m : ℕ) :
    ∑ c ∈ Ioc a (a + m), f c = ∑ j ∈ range m, f (a + 1 + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, sum_Ioc_succ_top (by omega), ih, sum_range_succ]
    congr 2; omega

lemma sum_range_two_mul (m : ℕ) : ∑ j ∈ range m, (2 * (j : ℤ)) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The lower bound of Lemma `lem:reduced` (as a lower bound, valid for every reduced strategy):
the first player checks and then calls or folds, bets with the `μ` lowest cards if `u > 0`, with
the `ν` highest if `v > 0`, and bets also with `J₁` cards just above the lowest block and `J₂`
just below the highest block where that pays. -/
def LB (n C μ ν J1 J2 : ℕ) : ℤ :=
  let u : ℤ := 2 * n - 2 - 3 * C
  let v : ℤ := C - (μ + ν)
  let dm : ℤ := max (3 * μ - ν) 0
  let dp : ℤ := max ((ν : ℤ) - 3 * μ) 0
  (μ : ℤ) - μ ^ 2 + μ * max u 0 + ν * μ + ν * max v 0 + (n - μ - ν) * (-2 * μ + dm) +
    ∑ j ∈ range J1, max (u - dm - 2 * j) 0 + ∑ j ∈ range J2, max (v - 1 - dp - 2 * j) 0

theorem LB_le_Phi (n C μ ν J1 J2 : ℕ) (hτ : μ + ν + J1 + J2 ≤ n) :
    LB n C μ ν J1 J2 ≤ Phi n C μ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + J1 + m + J2 + ν := ⟨n - (μ + ν + J1 + J2), by omega⟩
  have hI : Icc 1 (μ + J1 + m + J2 + ν) = Ioc 0 (μ + J1 + m + J2 + ν) := by
    ext; simp; omega
  unfold Phi LB
  dsimp only
  rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le (μ + J1 + m + J2)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le (μ + J1 + m)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le (μ + J1)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le μ) (by omega)]
  have e0 : Ioc 0 μ = Ioc 0 (0 + μ) := by simp
  rw [e0, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift]
  set N : ℕ := μ + J1 + m + J2 + ν with hN
  have s1 : ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ) + max (2 * (N : ℤ) - 2 - 3 * C) 0)
      ≤ ∑ j ∈ range μ, phiC N C μ ν ((0 + 1 + j : ℕ) : ℤ) :=
    sum_le_sum fun j hj => phi_low (by push_cast; omega) (by simp at hj; push_cast; omega)
      (by rw [hN]; push_cast; omega)
  have s2 : ∑ j ∈ range J1, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 +
      max (2 * (N : ℤ) - 2 - 3 * C - max (3 * (μ : ℤ) - ν) 0 - 2 * j) 0)
      ≤ ∑ j ∈ range J1, phiC N C μ ν ((μ + 1 + j : ℕ) : ℤ) := by
    refine sum_le_sum fun j hj => ?_
    have := phi_midL (n := N) (C := C) (μ := μ) (ν := ν) (c := ((μ + 1 + j : ℕ) : ℤ))
      (by push_cast; omega) (by simp at hj; rw [hN]; push_cast; omega) (by positivity)
    convert this using 4; push_cast; ring
  have s3 : ∑ j ∈ range m, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0)
      ≤ ∑ j ∈ range m, phiC N C μ ν ((μ + J1 + 1 + j : ℕ) : ℤ) := by
    refine sum_le_sum fun j hj => ?_
    have := phi_midL (n := N) (C := C) (μ := μ) (ν := ν) (c := ((μ + J1 + 1 + j : ℕ) : ℤ))
      (by push_cast; omega) (by simp at hj; rw [hN]; push_cast; omega) (by positivity)
    linarith [le_max_right (2 * (N : ℤ) - 2 - 3 * C - max (3 * (μ : ℤ) - ν) 0 -
      2 * (((μ + J1 + 1 + j : ℕ) : ℤ) - μ - 1)) 0]
  have s4 : ∑ j ∈ range J2, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 +
      max ((C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0 - 2 * ((J2 - 1 - j : ℕ) : ℤ)) 0)
      ≤ ∑ j ∈ range J2, phiC N C μ ν ((μ + J1 + m + 1 + j : ℕ) : ℤ) := by
    refine sum_le_sum fun j hj => ?_
    simp at hj
    have := phi_midR (n := N) (C := C) (μ := μ) (ν := ν) (c := ((μ + J1 + m + 1 + j : ℕ) : ℤ))
      (by push_cast; omega) (by rw [hN]; push_cast; omega) (by positivity)
    convert this using 4
    have e : ((J2 - 1 - j : ℕ) : ℤ) = J2 - 1 - j := by omega
    rw [hN, e]; push_cast; ring
  have s5 : ∑ j ∈ range ν, ((μ : ℤ) - ν - 1 + 2 * (j + 1) + max ((C : ℤ) - (μ + ν)) 0)
      ≤ ∑ j ∈ range ν, phiC N C μ ν ((μ + J1 + m + J2 + 1 + j : ℕ) : ℤ) := by
    refine sum_le_sum fun j hj => ?_
    simp at hj
    have := phi_high (n := N) (C := C) (μ := μ) (ν := ν) (c := ((μ + J1 + m + J2 + 1 + j : ℕ) : ℤ))
      (by rw [hN]; push_cast; omega) (by rw [hN]; push_cast; omega) (by positivity)
      (by rw [hN]; push_cast; omega)
    convert this using 3; rw [hN]; push_cast; ring
  have r4 : ∑ j ∈ range J2, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 +
      max ((C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0 - 2 * ((J2 - 1 - j : ℕ) : ℤ)) 0) =
      ∑ j ∈ range J2, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 +
      max ((C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0 - 2 * (j : ℤ)) 0) :=
    sum_range_reflect (fun j : ℕ => (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 +
      max ((C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0 - 2 * (j : ℤ)) 0)) J2
  rw [r4] at s4
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s1 s2 s3 s4 s5
  have g1 : ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ)) = μ - μ ^ 2 := by
    have := sum_range_two_mul μ
    rw [show ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ)) = - ∑ j ∈ range μ, (2 * (j : ℤ)) by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_; push_cast; ring, this]
    ring
  have g5 : ∑ j ∈ range ν, (2 * ((j : ℤ) + 1)) = ν * (ν + 1) := by
    rw [show ∑ j ∈ range ν, (2 * ((j : ℤ) + 1)) =
      ∑ j ∈ range ν, (2 * (j : ℤ)) + ∑ j ∈ range ν, (2 : ℤ) by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring, sum_range_two_mul]
    simp; ring
  rw [g1] at s1
  rw [g5] at s5
  have hN' : (N : ℤ) = μ + J1 + m + J2 + ν := by rw [hN]; push_cast; ring
  simp only [hN'] at s1 s2 s3 s4 s5 ⊢
  nlinarith [s1, s2, s3, s4, s5]


/-! ## Card-by-card upper bounds, for the strategies of the theorem -/

lemma phi_low_up {n C μ ν c : ℤ} (h1 : 1 ≤ c) (h2 : c ≤ μ) (hτ : μ + ν ≤ n) (hδ : 3 * μ ≤ ν + 2)
    (hU : 4 * μ ≤ 2 * n - C + 3) :
    phiC n C μ ν c ≤ 2 - 2 * c + max (2 * n - 2 - 3 * C) 0 := by
  unfold phiC aZ; omega

lemma phi_mid_up {n C μ ν c : ℤ} (h1 : μ + 1 < c) (h2 : c < n - ν) (hμ : 0 ≤ μ)
    (hu : 2 * n - 2 - 3 * C - max (3 * μ - ν) 0 ≤ 2)
    (hv : C - (μ + ν) - 1 - max (ν - 3 * μ) 0 ≤ 2) :
    phiC n C μ ν c ≤ -2 * μ + max (3 * μ - ν) 0 := by
  unfold phiC aZ; omega

lemma phi_midL_up {n C μ ν : ℤ} (h2 : μ + 1 < n - ν) (hμ : 0 ≤ μ)
    (hv : C - (μ + ν) - 1 - max (ν - 3 * μ) 0 ≤ 2) :
    phiC n C μ ν (μ + 1) ≤ -2 * μ + max (3 * μ - ν) 0 +
      max (2 * n - 2 - 3 * C - max (3 * μ - ν) 0) 0 := by
  unfold phiC aZ; omega

lemma phi_midR_up {n C μ ν : ℤ} (h2 : μ + 1 < n - ν) (hμ : 0 ≤ μ)
    (hu : 2 * n - 2 - 3 * C - max (3 * μ - ν) 0 ≤ 2) :
    phiC n C μ ν (n - ν) ≤ -2 * μ + max (3 * μ - ν) 0 +
      max (C - (μ + ν) - 1 - max (ν - 3 * μ) 0) 0 := by
  unfold phiC aZ; omega

lemma phi_high_up {n C μ ν c : ℤ} (h1 : n - ν < c) (h2 : c ≤ n) (hμ : 0 ≤ μ) (hτ : μ + ν ≤ n)
    (hδ : ν ≤ 3 * μ + 1) (hC : 3 * ν ≤ 3 * C + μ + 3) :
    phiC n C μ ν c ≤ μ - ν - 1 + 2 * (c - (n - ν)) + max (C - (μ + ν)) 0 := by
  unfold phiC aZ; omega

/-- Lemma `lem:reduced`(d) as an upper bound, when `u` and `v` are small: the first player's best
payoff is `B + μu⁺ + νv⁺ + (u - δ⁻)⁺ + (v - 1 - δ⁺)⁺`. -/
theorem Phi_le_LB (n C μ ν : ℕ) (hτ : μ + ν + 2 ≤ n) (h1 : 3 * μ ≤ ν + 2) (h2 : ν ≤ 3 * μ + 1)
    (hU : 4 * (μ : ℤ) ≤ 2 * n - C + 3)
    (hu : 2 * (n : ℤ) - 2 - 3 * C - max (3 * (μ : ℤ) - ν) 0 ≤ 2)
    (hv : (C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0 ≤ 2)
    (hC : 3 * (ν : ℤ) ≤ 3 * C + μ + 3) :
    Phi n C μ ν ≤ LB n C μ ν 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + 1 + m + 1 + ν := ⟨n - (μ + ν + 2), by omega⟩
  have hI : Icc 1 (μ + 1 + m + 1 + ν) = Ioc 0 (μ + 1 + m + 1 + ν) := by
    ext; simp; omega
  unfold Phi LB
  dsimp only
  rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le (μ + 1 + m + 1)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le (μ + 1 + m)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le (μ + 1)) (by omega),
    ← sum_Ioc_consecutive _ (Nat.zero_le μ) (by omega)]
  have e0 : Ioc 0 μ = Ioc 0 (0 + μ) := by simp
  rw [e0, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift]
  set N : ℕ := μ + 1 + m + 1 + ν with hN
  have hN' : (N : ℤ) = μ + 1 + m + 1 + ν := by rw [hN]; push_cast; ring
  have s1 : ∑ j ∈ range μ, phiC N C μ ν ((0 + 1 + j : ℕ) : ℤ) ≤
      ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ) + max (2 * (N : ℤ) - 2 - 3 * C) 0) :=
    sum_le_sum fun j hj => phi_low_up (by push_cast; omega) (by simp at hj; push_cast; omega)
      (by rw [hN']; omega) (by omega) hU
  have s2 : ∑ j ∈ range 1, phiC N C μ ν ((μ + 1 + j : ℕ) : ℤ) ≤
      -2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 + max (2 * (N : ℤ) - 2 - 3 * C - max (3 * (μ : ℤ) - ν) 0) 0 := by
    simp only [sum_range_one, add_zero]
    push_cast
    exact phi_midL_up (by rw [hN']; omega) (by positivity) hv
  have s3 : ∑ j ∈ range m, phiC N C μ ν ((μ + 1 + 1 + j : ℕ) : ℤ) ≤
      ∑ j ∈ range m, (-2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0) :=
    sum_le_sum fun j hj => phi_mid_up (by push_cast; omega) (by simp at hj; rw [hN']; push_cast; omega)
      (by positivity) hu hv
  have s4 : ∑ j ∈ range 1, phiC N C μ ν ((μ + 1 + m + 1 + j : ℕ) : ℤ) ≤
      -2 * (μ : ℤ) + max (3 * (μ : ℤ) - ν) 0 + max ((C : ℤ) - (μ + ν) - 1 - max ((ν : ℤ) - 3 * μ) 0) 0 := by
    simp only [sum_range_one, add_zero]
    have := phi_midR_up (n := N) (C := C) (μ := μ) (ν := ν) (by rw [hN']; omega) (by positivity) hu
    convert this using 2; rw [hN']; push_cast; ring
  have s5 : ∑ j ∈ range ν, phiC N C μ ν ((μ + 1 + m + 1 + 1 + j : ℕ) : ℤ) ≤
      ∑ j ∈ range ν, ((μ : ℤ) - ν - 1 + 2 * (j + 1) + max ((C : ℤ) - (μ + ν)) 0) := by
    refine sum_le_sum fun j hj => ?_
    simp at hj
    have := phi_high_up (n := N) (C := C) (μ := μ) (ν := ν) (c := ((μ + 1 + m + 1 + 1 + j : ℕ) : ℤ))
      (by rw [hN']; push_cast; omega) (by rw [hN']; push_cast; omega) (by positivity)
      (by rw [hN']; omega) (by omega) hC
    convert this using 3; rw [hN']; push_cast; ring
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s1 s3 s5
  have g1 : ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ)) = μ - μ ^ 2 := by
    have := sum_range_two_mul μ
    rw [show ∑ j ∈ range μ, (2 - 2 * ((0 + 1 + j : ℕ) : ℤ)) = - ∑ j ∈ range μ, (2 * (j : ℤ)) by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_; push_cast; ring, this]
    ring
  have g5 : ∑ j ∈ range ν, (2 * ((j : ℤ) + 1)) = ν * (ν + 1) := by
    rw [show ∑ j ∈ range ν, (2 * ((j : ℤ) + 1)) =
      ∑ j ∈ range ν, (2 * (j : ℤ)) + ∑ j ∈ range ν, (2 : ℤ) by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring, sum_range_two_mul]
    simp; ring
  rw [g1] at s1
  rw [g5] at s5
  simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero, hN'] at s1 s2 s3 s4 s5 ⊢
  nlinarith [s1, s2, s3, s4, s5]

/-! ## The bound for `n = 6k + s`, `k ≥ 5` (Lemma `lem:bound` with the exact `μ`) -/

/-- The bound of `LB` with six extra low cards and two extra high cards, in terms of `u`, `v`. -/
def Fexp (n μ ν u v dm dp : ℤ) : ℤ :=
  μ - μ ^ 2 + μ * max u 0 + ν * μ + ν * max v 0 + (n - μ - ν) * (-2 * μ + dm) +
    ∑ j ∈ range 6, max (u - dm - 2 * (j : ℤ)) 0 + ∑ j ∈ range 2, max (v - 1 - dp - 2 * (j : ℤ)) 0

lemma Fexp_neg {n μ ν u v dm dp : ℤ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hv : v ≤ 0) :
    μ - μ ^ 2 + μ * u + ν * μ + (n - μ - ν) * (-2 * μ + dm) ≤ Fexp n μ ν u v dm dp := by
  unfold Fexp
  have h1 := mul_le_mul_of_nonneg_left (le_max_left u 0) hμ
  have h2 := mul_nonneg hν (le_max_right v 0)
  have h3 : 0 ≤ ∑ j ∈ range 6, max (u - dm - 2 * (j : ℤ)) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ ∑ j ∈ range 2, max (v - 1 - dp - 2 * (j : ℤ)) 0 := sum_nonneg fun _ _ => le_max_right _ _
  linarith

lemma Fexp_pos {n μ ν u v dm dp : ℤ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ - μ ^ 2 + ν * μ + ν * v + (n - μ - ν) * (-2 * μ + dm) ≤ Fexp n μ ν u v dm dp := by
  unfold Fexp
  have h1 := mul_nonneg hμ (le_max_right u 0)
  have h2 := mul_le_mul_of_nonneg_left (le_max_left v 0) hν
  have h3 : 0 ≤ ∑ j ∈ range 6, max (u - dm - 2 * (j : ℤ)) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h4 : 0 ≤ ∑ j ∈ range 2, max (v - 1 - dp - 2 * (j : ℤ)) 0 := sum_nonneg fun _ _ => le_max_right _ _
  linarith

set_option hygiene false in
macro "solve_case" e0:term "," d:term "," G:term : tactic => `(tactic| (
  rcases le_or_gt ((k : ℤ) + $e0) μ with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hk)]
  rcases lt_or_eq_of_le (show μ ≤ k + $e0 - 1 by omega) with h' | h'
  · have h'' : μ ≤ k + $e0 - 2 := by omega
    have := HA (by omega)
    nlinarith [mul_nonneg (sub_nonneg.2 h'') hμ, mul_nonneg (sub_nonneg.2 h'') (sub_nonneg.2 hk)]
  subst h'
  have HF' := HF (by omega)
  obtain rfl : u = $G - 3 * v := by omega
  rcases (show v ≤ -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ 5 ≤ v by omega) with
    hv' | rfl | rfl | rfl | rfl | rfl | hv'
  · have := le_trans (Fexp_neg (u := $G - 3 * v) (v := v)
      (by omega : (0 : ℤ) ≤ k + $e0 - 1) (by omega : (0 : ℤ) ≤ 3 * (k + $e0 - 1) + $d) (by omega : v ≤ 0)) HF'
    norm_num at this
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ k + $e0 - 1) (by omega : (0 : ℤ) ≤ -1 - v)]
  all_goals try (simp only [Fexp, sum_range_succ, sum_range_zero] at HF'; norm_num at HF'; nlinarith)
  have := le_trans (Fexp_pos (u := $G - 3 * v) (v := v)
      (by omega : (0 : ℤ) ≤ k + $e0 - 1) (by omega : (0 : ℤ) ≤ 3 * (k + $e0 - 1) + $d)) HF'
  norm_num at this
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 3 * (k + $e0 - 1) + $d) (by omega : (0 : ℤ) ≤ v - 5)]))

set_option maxHeartbeats 1000000 in
lemma case_0_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 0) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -2, 4

set_option maxHeartbeats 1000000 in
lemma case_0_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 0) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 1

set_option maxHeartbeats 1000000 in
lemma case_0_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 0) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 0, 0, 10

set_option maxHeartbeats 1000000 in
lemma case_0_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 0) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 0, 1, 7

set_option maxHeartbeats 1000000 in
lemma case_1_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 1) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -2, 6

set_option maxHeartbeats 1000000 in
lemma case_1_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 1) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 3

set_option maxHeartbeats 1000000 in
lemma case_1_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 1) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 0, 0, 12

set_option maxHeartbeats 1000000 in
lemma case_1_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 1) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 0, 1, 9

set_option maxHeartbeats 1000000 in
lemma case_2_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 2) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -2, 8

set_option maxHeartbeats 1000000 in
lemma case_2_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 2) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 5

set_option maxHeartbeats 1000000 in
lemma case_2_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 2) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 0, 2

set_option maxHeartbeats 1000000 in
lemma case_2_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 2) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 0, 1, 11

set_option maxHeartbeats 1000000 in
lemma case_3_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 3) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -2, 10

set_option maxHeartbeats 1000000 in
lemma case_3_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 3) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 7

set_option maxHeartbeats 1000000 in
lemma case_3_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 3) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 0, 4

set_option maxHeartbeats 1000000 in
lemma case_3_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 3) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 1, 1

set_option maxHeartbeats 1000000 in
lemma case_4_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 4) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -2, 12

set_option maxHeartbeats 1000000 in
lemma case_4_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 4) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 9

set_option maxHeartbeats 1000000 in
lemma case_4_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 4) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 0, 6

set_option maxHeartbeats 1000000 in
lemma case_4_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 4) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 1, 3

set_option maxHeartbeats 1000000 in
lemma case_5_0 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 5) (hd : δ = -2) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 2, -2, 2

set_option maxHeartbeats 1000000 in
lemma case_5_1 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 5) (hd : δ = -1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, -1, 11

set_option maxHeartbeats 1000000 in
lemma case_5_2 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 5) (hd : δ = 0) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 0, 8

set_option maxHeartbeats 1000000 in
lemma case_5_3 (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s = 5) (hd : δ = 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  subst hs hd
  norm_num [eps] at HB HA hτ hu ⊢
  solve_case 1, 1, 5

theorem arith_large (k : ℤ) (s : ℕ) (δ μ C u v Φ : ℤ) (hk : 5 ≤ k)
    (hμ : 0 ≤ μ) (hν : 0 ≤ 3 * μ + δ) (hτ : 4 * μ + δ ≤ 6 * k + s)
    (hu : u = 2 * (6 * k + s) - 2 - 3 * C) (hv : v = C - (4 * μ + δ))
    (HB : μ - μ ^ 2 + (3 * μ + δ) * μ + (6 * k + s - (4 * μ + δ)) * (-2 * μ + max (-δ) 0) ≤ Φ)
    (HA : 4 * μ + δ + 2 ≤ 6 * k + s →
      -2 * μ ^ 2 - μ + max (-δ) 0 * (6 * k + s - (4 * μ + δ)) - (max (-δ) 0) ^ 2 ≤ Φ)
    (HF : 4 * μ + δ + 8 ≤ 6 * k + s →
      Fexp (6 * k + s) μ (3 * μ + δ) u v (max (-δ) 0) (max δ 0) ≤ Φ) (hs : s < 6) (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 1) :
    -2 * k ^ 2 + eps k s ≤ Φ := by
  interval_cases s <;>
  rcases (show δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 by omega) with hd | hd | hd | hd
  · exact case_0_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_0_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_0_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_0_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_1_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_1_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_1_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_1_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_2_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_2_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_2_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_2_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_3_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_3_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_3_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_3_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_4_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_4_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_4_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_4_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_5_0 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_5_1 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_5_2 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd
  · exact case_5_3 k _ δ μ C u v Φ hk hμ hν hτ hu hv HB HA HF rfl hd


/-! ## From `LB` to the three bounds of `arith_large` -/

lemma B_le_Phi (n C μ ν : ℕ) (hτ : μ + ν ≤ n) :
    (μ : ℤ) - μ ^ 2 + ν * μ + (n - (μ + ν)) * (-2 * μ + max (3 * (μ : ℤ) - ν) 0) ≤ Phi n C μ ν := by
  have h := LB_le_Phi n C μ ν 0 0 (by omega)
  unfold LB at h
  simp only [sum_range_zero, add_zero] at h
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℤ) μ) (le_max_right (2 * (n : ℤ) - 2 - 3 * C) 0)
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℤ) ν) (le_max_right ((C : ℤ) - (μ + ν)) 0)
  linarith

lemma A_le_Phi (n C μ ν : ℕ) (hτ : μ + ν + 2 ≤ n) (h1 : 3 * μ ≤ ν + 2) (h2 : ν ≤ 3 * μ + 1) :
    -2 * (μ : ℤ) ^ 2 - μ + max (3 * (μ : ℤ) - ν) 0 * (n - (μ + ν)) - (max (3 * (μ : ℤ) - ν) 0) ^ 2
      ≤ Phi n C μ ν := by
  have h := LB_le_Phi n C μ ν 0 2 (by omega)
  unfold LB at h
  simp only [sum_range_zero, sum_range_succ, zero_add, add_zero, Nat.cast_zero, Nat.cast_one,
    mul_zero, sub_zero, mul_one] at h
  have hu := mul_le_mul_of_nonneg_left (le_max_left (2 * (n : ℤ) - 2 - 3 * C) 0)
    (Nat.cast_nonneg (α := ℤ) μ)
  have hv := mul_le_mul_of_nonneg_left (le_max_left ((C : ℤ) - (μ + ν)) 0)
    (Nat.cast_nonneg (α := ℤ) μ)
  rcases (show (ν : ℤ) = 3 * μ - 2 ∨ (ν : ℤ) = 3 * μ - 1 ∨ (ν : ℤ) = 3 * μ ∨ (ν : ℤ) = 3 * μ + 1
    by omega) with e | e | e | e
  all_goals
    have k : (ν : ℤ) - 3 * μ ≤ 1 := by omega
    rw [e] at h hv ⊢
    norm_num at h hv ⊢
    first
    | (have key : -2 * max ((C : ℤ) - (μ + (3 * μ - 2))) 0 + max ((C : ℤ) - (μ + (3 * μ - 2)) - 1) 0
          + max ((C : ℤ) - (μ + (3 * μ - 2)) - 1 - 2) 0 ≥ -4 := by omega
       nlinarith)
    | (have key : -1 * max ((C : ℤ) - (μ + (3 * μ - 1))) 0 + max ((C : ℤ) - (μ + (3 * μ - 1)) - 1) 0
          + max ((C : ℤ) - (μ + (3 * μ - 1)) - 1 - 2) 0 ≥ -1 := by omega
       nlinarith)
    | nlinarith [le_max_right ((C : ℤ) - (μ + 3 * μ)) 0, le_max_right ((C : ℤ) - (μ + (3 * μ + 1))) 0,
        le_max_right ((C : ℤ) - (μ + 3 * μ) - 1) 0, le_max_right ((C : ℤ) - (μ + 3 * μ) - 1 - 2) 0,
        le_max_right ((C : ℤ) - (μ + (3 * μ + 1)) - 1 - 1) 0,
        le_max_right ((C : ℤ) - (μ + (3 * μ + 1)) - 1 - 1 - 2) 0]

lemma V2f_eq (k s : ℕ) (hs : s < 6) : V2f (6 * k + s) = -2 * (k : ℤ) ^ 2 + eps k s := by
  unfold V2f
  rw [show (6 * k + s) / 6 = k by omega, show (6 * k + s) % 6 = s by omega]

/-- Theorem `thm:worth2`, lower bound over the reduced strategies, for `n = 6k + s ≥ 30`. -/
theorem Phi_lower_large (k s C μ ν : ℕ) (hk : 5 ≤ k) (hs : s < 6) (hτ : μ + ν ≤ 6 * k + s)
    (h1 : 3 * μ ≤ ν + 2) (h2 : ν ≤ 3 * μ + 1) : V2f (6 * k + s) ≤ Phi (6 * k + s) C μ ν := by
  rw [V2f_eq k s hs]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, (ν : ℤ) = 3 * μ + δ := ⟨ν - 3 * μ, by ring⟩
  have hdm : 3 * (μ : ℤ) - ν = -δ := by omega
  have hdp : (ν : ℤ) - 3 * μ = δ := by omega
  refine arith_large (k : ℤ) s δ μ C (2 * ((6 * k + s : ℕ) : ℤ) - 2 - 3 * C)
    (C - (μ + (3 * μ + δ))) (Phi (6 * k + s) C μ ν) (by exact_mod_cast hk) (by positivity)
    (by omega) (by omega) (by push_cast; ring) (by ring) ?_ ?_ ?_ hs (by omega) (by omega)
  · have hB := B_le_Phi (6 * k + s) C μ ν hτ
    rw [hdm, hδ] at hB
    push_cast at hB
    linarith
  · intro h
    have hA := A_le_Phi (6 * k + s) C μ ν (by omega) h1 h2
    rw [hdm, hδ] at hA
    push_cast at hA
    linarith
  · intro h
    have hF := LB_le_Phi (6 * k + s) C μ ν 6 2 (by omega)
    unfold LB at hF
    dsimp only at hF
    rw [hdm, hdp, hδ] at hF
    unfold Fexp
    push_cast at hF ⊢
    linarith

/-! ## The strategies of the theorem -/

/-- `(C, μ, ν)` of Theorem `thm:worth2` for `n = 6k + s`. -/
def starF (k : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 | 1 | 2 => (4 * k, k, 3 * k)
  | 3 => (4 * k + 1, k, 3 * k)
  | 4 => (4 * k + 2, k, 3 * k)
  | _ => (4 * k + 3, k + 1, 3 * k + 2)

/-- `(C, μ, ν)` of Theorem `thm:worth2`: for `n = 6k + s ≠ 8` it is `(4k, k, 3k)` for `s ≤ 2`,
`(4k+1, k, 3k)` for `s = 3`, `(4k+2, k, 3k)` for `s = 4`, `(4k+3, k+1, 3k+2)` for `s = 5`;
for `n = 8` it is `(5, 1, 3)`. -/
def star (n : ℕ) : ℕ × ℕ × ℕ := if n = 8 then (5, 1, 3) else starF (n / 6) (n % 6)

lemma star_eq (n : ℕ) (h : n ≠ 8) : star n = starF (n / 6) (n % 6) := by
  simp [star, h]

lemma star_sum (n : ℕ) (hn : 3 ≤ n) : (star n).2.1 + (star n).2.2 ≤ n := by
  by_cases h8 : n = 8
  · subst h8; decide
  rw [star_eq n h8]
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e := Nat.div_add_mod n 6
  interval_cases hs : n % 6 <;> simp only [starF] <;> omega

lemma star_C (n : ℕ) (hn : 3 ≤ n) : (star n).1 ≤ n := by
  by_cases h8 : n = 8
  · subst h8; decide
  rw [star_eq n h8]
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e := Nat.div_add_mod n 6
  interval_cases hs : n % 6 <;> simp only [starF] <;> omega

/-- Theorem `thm:worth2`, upper bound: against `(C, μ, ν) = star n` the first player's best payoff
is at most `V₂(n)`, for `n = 6k + s ≥ 30`. -/
theorem Phi_star_large (k s : ℕ) (hk : 5 ≤ k) (hs : s < 6) :
    Phi (6 * k + s) (star (6 * k + s)).1 (star (6 * k + s)).2.1 (star (6 * k + s)).2.2
      ≤ V2f (6 * k + s) := by
  rw [V2f_eq k s hs, star_eq _ (by omega), show (6 * k + s) / 6 = k by omega,
    show (6 * k + s) % 6 = s by omega]
  interval_cases s <;> simp only [starF] <;>
    refine (Phi_le_LB _ _ _ _ (by omega) (by omega) (by omega) (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)).trans ?_ <;>
    unfold LB <;> dsimp only <;> simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero] <;>
    push_cast <;> ring_nf <;> norm_num [eps] <;> nlinarith

/-! ## Small decks, by kernel computation, and the combined statements -/

/-- Kernel check for one `n`: `V₂(n) ≤ Φ` over all reduced strategies, and `Φ ≤ V₂(n)` for
`star n`. -/
def checkN (n : ℕ) : Bool :=
  decide (PhiR n (star n).1 (star n).2.1 (star n).2.2 n ≤ V2 n) &&
  (List.range (n + 1)).all fun C => (List.range (n + 1)).all fun μ =>
    (List.range 4).all fun d => !(μ + (3 * μ + d - 2) ≤ n) ||
      decide (V2 n ≤ PhiR n C μ (3 * μ + d - 2) n)

set_option maxRecDepth 100000 in
/-- The computation behind Theorem `thm:worth2` for `3 ≤ n ≤ 30` (the paper's program
`kuhn_second.py` does this for `n < 72`). -/
theorem checks_small : (List.range 28).all (fun i => checkN (i + 3)) = true := by
  decide +kernel

lemma checkN_of_small {n : ℕ} (h3 : 3 ≤ n) (h30 : n ≤ 30) : checkN n = true := by
  have h := checks_small
  rw [List.all_eq_true] at h
  have := h (n - 3) (List.mem_range.2 (by omega))
  rwa [show n - 3 + 3 = n by omega] at this

/-- Theorem `thm:worth2`, lower bound over the reduced strategies: for every `n ≥ 3` and every
reduced strategy `(C, μ, ν)` with `ν - 3μ ∈ {-2, -1, 0, 1}`, the first player's best payoff is at
least `V₂(n)`. -/
theorem Phi_lower {n C μ ν : ℕ} (hn : 3 ≤ n) (hC : C ≤ n) (hτ : μ + ν ≤ n) (h1 : 3 * μ ≤ ν + 2)
    (h2 : ν ≤ 3 * μ + 1) : V2 n ≤ Phi n C μ ν := by
  rcases le_or_gt n 30 with h30 | h30
  · have h := checkN_of_small hn h30
    unfold checkN at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    have := h.2 C (by omega) μ (by omega) (ν + 2 - 3 * μ) (by omega)
    rw [show 3 * μ + (ν + 2 - 3 * μ) - 2 = ν by omega] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at this
    rw [Phi_eq_PhiR]
    rcases this with h' | h'
    · exact absurd hτ h'
    · exact h'
  · have e := Nat.div_add_mod n 6
    have hs : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hk : 5 ≤ n / 6 := by omega
    unfold V2
    simp only [show n ≠ 8 by omega, ↓reduceIte]
    have := Phi_lower_large (n / 6) (n % 6) C μ ν hk hs (by omega) h1 h2
    rwa [show 6 * (n / 6) + n % 6 = n by omega] at this

/-- Theorem `thm:worth2`, upper bound: for every `n ≥ 3` the first player's best payoff against
`star n` is at most `V₂(n)`. -/
theorem Phi_star {n : ℕ} (hn : 3 ≤ n) :
    Phi n (star n).1 (star n).2.1 (star n).2.2 ≤ V2 n := by
  rcases le_or_gt n 30 with h30 | h30
  · have h := checkN_of_small hn h30
    unfold checkN at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Phi_eq_PhiR]; exact h.1
  · have e := Nat.div_add_mod n 6
    have hs : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hk : 5 ≤ n / 6 := by omega
    unfold V2
    simp only [show n ≠ 8 by omega, ↓reduceIte]
    have := Phi_star_large (n / 6) (n % 6) hk hs
    rwa [show 6 * (n / 6) + n % 6 = n by omega] at this

end KNGaps.KuhnWorth2Arith
