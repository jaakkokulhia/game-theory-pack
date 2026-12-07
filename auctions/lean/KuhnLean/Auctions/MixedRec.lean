import KuhnLean.Auctions.MixedPhi

/-!
# The numbers of the recursion (`mx:eq:rec`): properties (i) and (ii) of Theorem `mx:thm:eq`

For the numbers `H(k) = MixedDefs.H x k`, `H(k - 1) = MixedDefs.Hm x k`,
`c(k) = MixedDefs.c x k` and `T = MixedDefs.T x` of the recursion `H(-1) = 0`,
`H(k) = min {S, φ(H(k - 1))}`, `S = x + 1`:

* the paragraph "The recursion" of the proof of Theorem 16: the numbers are nondecreasing
  (`Hm_mono`), strictly increasing up to `T` (`H_lt_H_succ`), `H(k) = φ(H(k - 1)) < S` for `k < T`
  (`H_eq_phi`), `T ≤ x` (`MixedDefs.T_le`), `H(k) = S` for `k ≥ T` (`MixedDefs.H_eq_of_le`);
* `thm16_i`: property (i), `(⌈H(k)⌉ - 1) c(k) ≤ S ≤ ⌊H(k)⌋ c(k)` for `k < T`, and `x c(T) ≤ S`;
* `thm16_ii`: property (ii), `c(0) ≥ c(1) ≥ ⋯ ≥ c(T) > 0` and `c(k) > 1` for `k < T`;
* `c_antitone`: with `c(k) = 0` for `k > T`, `c` is nonincreasing on all of `ℕ`;
* `T_eq_zero_iff`: `T = 0` iff `x ≤ 1` (by Lemma 15(c)), so `T ≥ 1` for `x ≥ 2`.
-/

namespace Auctions.MixedRec

open Auctions.MixedDefs Auctions.MixedPhi

variable {x : ℕ}

theorem S_pos (x : ℕ) : (0 : ℚ) < x + 1 := by positivity

/-- The numbers are nondecreasing: `H(k - 1) ≤ H(k)`. -/
theorem Hm_mono (x k : ℕ) : Hm x k ≤ Hm x (k + 1) := by
  rw [Hm_succ, H_def]
  refine le_min (Hm_le x k) ?_
  have := lt_phi (K := ℚ) (S := x + 1) (Nat.succ_pos x) (Hm x k)
  exact this.le

theorem Hm_monotone (x : ℕ) : Monotone (Hm x) := monotone_nat_of_le_succ (Hm_mono x)

theorem H_monotone (x : ℕ) : Monotone (H x) := fun _ _ h => Hm_monotone x (Nat.succ_le_succ h)

theorem Hm_nonneg (x k : ℕ) : 0 ≤ Hm x k := Hm_zero x ▸ Hm_monotone x (Nat.zero_le k)

theorem Hm_le_H (x k : ℕ) : Hm x k ≤ H x k := Hm_mono x k

theorem c_nonneg (x k : ℕ) : 0 ≤ c x k := by
  unfold c; linarith [Hm_le_H x k]

theorem H_eq_Hm_add_c (x k : ℕ) : H x k = Hm x k + c x k := by unfold c; ring

/-- `H(k - 1) < S` for `k ≤ T`. -/
theorem Hm_lt_of_le_T {k : ℕ} (hk : k ≤ T x) : Hm x k < x + 1 := by
  cases k with
  | zero => rw [Hm_zero]; exact S_pos x
  | succ k => rw [Hm_succ]; exact H_lt_of_lt_T (by omega)

/-- `H(k) = φ(H(k - 1))` for `k < T`. -/
theorem H_eq_phi {k : ℕ} (hk : k < T x) : H x k = phi (x + 1) (Hm x k) := by
  have h := H_lt_of_lt_T hk
  rw [H_def] at h ⊢
  rcases min_choice ((x : ℚ) + 1) (phi (x + 1) (Hm x k)) with h' | h'
  · rw [h'] at h; exact absurd h (lt_irrefl _)
  · exact h'

/-- `φ(H(T - 1)) ≥ S`. -/
theorem S_le_phi_T (x : ℕ) : (x : ℚ) + 1 ≤ phi (x + 1) (Hm x (T x)) := by
  have h := H_T x
  rw [H_def] at h
  rw [← h]
  exact min_le_right _ _

/-- `H(k) = S` for `k ≥ T`, in the form `H(k - 1) = S` for `k > T`. -/
theorem Hm_eq_of_lt {k : ℕ} (hk : T x < k) : Hm x k = x + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Hm_succ]; exact H_eq_of_le (by omega)

theorem c_T (x : ℕ) : c x (T x) = x + 1 - Hm x (T x) := by
  unfold c; rw [H_T]

/-- Property (i) of Theorem 16, first part: `(⌈H(k)⌉ - 1) c(k) ≤ S ≤ ⌊H(k)⌋ c(k)` for `k < T`. -/
theorem thm16_i_lt {k : ℕ} (hk : k < T x) :
    ((⌈H x k⌉ : ℚ) - 1) * c x k ≤ x + 1 ∧ (x : ℚ) + 1 ≤ (⌊H x k⌋ : ℚ) * c x k := by
  have ha : Hm x k < H x k := by
    rw [H_eq_phi hk]; exact lt_phi (K := ℚ) (S := x + 1) (Nat.succ_pos x) _
  have h := (lemma15_a (K := ℚ) (S := x + 1) (Nat.succ_pos x) ha).mp (H_eq_phi hk)
  push_cast at h
  exact h

/-- Property (i) of Theorem 16, second part: `x c(T) ≤ S`. -/
theorem thm16_i_T (x : ℕ) : (x : ℚ) * c x (T x) ≤ x + 1 := by
  have h := (lemma15_c (K := ℚ) x (Hm x (T x))).mp (by push_cast; exact S_le_phi_T x)
  push_cast at h
  rw [c_T]
  exact h

/-- Property (i) of Theorem 16. -/
theorem thm16_i (x : ℕ) :
    (∀ k < T x, ((⌈H x k⌉ : ℚ) - 1) * c x k ≤ x + 1 ∧ (x : ℚ) + 1 ≤ (⌊H x k⌋ : ℚ) * c x k) ∧
      (x : ℚ) * c x (T x) ≤ x + 1 :=
  ⟨fun _ hk => thm16_i_lt hk, thm16_i_T x⟩

theorem c_T_pos (x : ℕ) : 0 < c x (T x) := by
  rw [c_T]; linarith [Hm_lt_of_le_T (x := x) le_rfl]

theorem one_lt_c {k : ℕ} (hk : k < T x) : 1 < c x k := by
  have h := (thm16_i_lt hk).2
  have hfl : ⌊H x k⌋ ≤ (x : ℤ) := by
    have h1 : (⌊H x k⌋ : ℚ) < (x : ℤ) + 1 := by
      push_cast; exact lt_of_le_of_lt (Int.floor_le _) (H_lt_of_lt_T hk)
    have : ⌊H x k⌋ < (x : ℤ) + 1 := by exact_mod_cast h1
    omega
  have hflK : (⌊H x k⌋ : ℚ) ≤ x := by exact_mod_cast hfl
  have hc := c_nonneg x k
  by_contra hne
  push Not at hne
  have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
  nlinarith [mul_le_mul_of_nonneg_right hflK hc]

theorem floor_H_pos {k : ℕ} (hk : k < T x) : (1 : ℤ) ≤ ⌊H x k⌋ := by
  have h := (thm16_i_lt hk).2
  have hc := c_nonneg x k
  by_contra hne
  push Not at hne
  have : (⌊H x k⌋ : ℚ) ≤ 0 := by exact_mod_cast (by omega : ⌊H x k⌋ ≤ 0)
  nlinarith

/-- `c(k + 1) ≤ c(k)` for `k < T`. -/
theorem c_succ_le {k : ℕ} (hk : k < T x) : c x (k + 1) ≤ c x k := by
  have h1 := (thm16_i_lt hk).2
  have hfl1 := floor_H_pos hk
  have hc1 := c_nonneg x (k + 1)
  -- `F = ⌈H(k + 1)⌉ - 1 ≥ ⌊H(k)⌋` and `F c(k + 1) ≤ S`
  have hcpos : 0 < c x (k + 1) := by
    rcases lt_or_eq_of_le (show k + 1 ≤ T x by omega) with h | h
    · linarith [one_lt_c h]
    · rw [h]; exact c_T_pos x
  have hHlt : H x k < H x (k + 1) := by
    rw [H_eq_Hm_add_c x (k + 1), Hm_succ]; linarith
  have hF : ⌊H x k⌋ ≤ ⌈H x (k + 1)⌉ - 1 := by
    have : (⌊H x k⌋ : ℚ) < ⌈H x (k + 1)⌉ :=
      lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le hHlt (Int.le_ceil _))
    have : ⌊H x k⌋ < ⌈H x (k + 1)⌉ := by exact_mod_cast this
    omega
  have hFK : (⌊H x k⌋ : ℚ) ≤ (⌈H x (k + 1)⌉ : ℚ) - 1 := by exact_mod_cast hF
  have h2 : ((⌈H x (k + 1)⌉ : ℚ) - 1) * c x (k + 1) ≤ x + 1 := by
    rcases lt_or_eq_of_le (show k + 1 ≤ T x by omega) with h | h
    · exact (thm16_i_lt h).1
    · rw [h, H_T]
      have : ⌈((x : ℚ) + 1)⌉ = (x : ℤ) + 1 := by exact_mod_cast Int.ceil_natCast (x + 1)
      rw [this]; push_cast; simp only [add_sub_cancel_right]
      exact thm16_i_T x
  have hfl1K : (1 : ℚ) ≤ ⌊H x k⌋ := by exact_mod_cast hfl1
  nlinarith [mul_le_mul_of_nonneg_right hFK hc1]

/-- Property (ii) of Theorem 16: `c(0) ≥ c(1) ≥ ⋯ ≥ c(T) > 0`, and `c(k) > 1` for `k < T`. -/
theorem thm16_ii (x : ℕ) :
    (∀ k < T x, c x (k + 1) ≤ c x k) ∧ 0 < c x (T x) ∧ ∀ k < T x, 1 < c x k :=
  ⟨fun _ hk => c_succ_le hk, c_T_pos x, fun _ hk => one_lt_c hk⟩

theorem c_eq_zero {k : ℕ} (hk : T x < k) : c x k = 0 := by
  unfold c
  rw [H_eq_of_le (by omega), Hm_eq_of_lt hk]; ring

/-- `c` is nonincreasing on `ℕ` (with `c(k) = 0` for `k > T`). -/
theorem c_antitone (x : ℕ) : Antitone (c x) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rcases lt_or_ge k (T x) with hk | hk
  · exact c_succ_le hk
  · rw [c_eq_zero (by omega)]; exact c_nonneg x k

/-- The numbers increase strictly up to `T`. -/
theorem H_lt_H_succ {k : ℕ} (hk : k < T x) : H x k < H x (k + 1) := by
  rw [H_eq_Hm_add_c x (k + 1), Hm_succ]
  have : 0 < c x (k + 1) := by
    rcases lt_or_eq_of_le (show k + 1 ≤ T x by omega) with h | h
    · linarith [one_lt_c h]
    · rw [h]; exact c_T_pos x
  linarith

/-- `T = 0` iff `x ≤ 1`. -/
theorem T_eq_zero_iff (x : ℕ) : T x = 0 ↔ x ≤ 1 := by
  have key : T x = 0 ↔ (x : ℚ) + 1 ≤ phi (x + 1) (0 : ℚ) := by
    constructor
    · intro h
      have := S_le_phi_T x
      rw [h, Hm_zero] at this
      exact this
    · intro h
      have h0 : H x 0 = x + 1 := by
        rw [H_def, Hm_zero]; exact min_eq_left h
      exact Nat.le_zero.mp (Nat.find_min' (exists_H_eq x) h0)
  rw [key]
  have hc := lemma15_c (K := ℚ) x 0
  push_cast at hc
  rw [hc]
  constructor
  · intro h
    have : (x : ℚ) ≤ 1 := by
      by_contra hne; push Not at hne; nlinarith
    exact_mod_cast this
  · intro h
    have : (x : ℚ) ≤ 1 := by exact_mod_cast h
    nlinarith

theorem one_le_T {x : ℕ} (hx : 2 ≤ x) : 1 ≤ T x := by
  by_contra h
  have : T x = 0 := by omega
  have := (T_eq_zero_iff x).mp this
  omega

end Auctions.MixedRec
