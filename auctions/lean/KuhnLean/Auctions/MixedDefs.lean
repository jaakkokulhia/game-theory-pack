import Mathlib

/-!
# The numbers of the recursion of Theorem `mx:thm:eq` (Part III of the discrete auctions paper)

Definitions shared by the files on the symmetric equilibrium of the all-pay auction with two
bidders when ties are lost. Throughout `S = x + 1`.

* `phiV S a` and `phi S a`: the number `φ(a)` of Lemma `mx:lem:phi`, defined by the formula of its
  part (d): `φ(a) = max {v, a + S / v}`, where `v = phiV S a` is the least integer with
  `v ≥ max {1, ⌊a⌋}` and `v (v + 1 - a) > S`. It is defined in every linearly ordered field with a
  floor (used with `ℚ` and `ℝ`). The file `MixedPhi` proves that, for `0 ≤ a < S`, `φ(a)` is the
  least real (or rational) number `f > a` with `⌊f⌋ (f - a) ≥ S`, and parts (a) to (d) of the lemma.
* `Hm x k = H(k - 1)` and `H x k = H(k)`: the recursion (`mx:eq:rec`)
  `H(-1) = 0`, `H(k) = min {S, φ(H(k - 1))}`. It is applied for every `k`; once `H(k) = S` it stays
  at `S`, because `φ(a) > a` (`H_eq_of_le`), so for `T < k ≤ x` it gives `H(k) = S` as in the paper.
* `c x k = c(k) = H(k) - H(k - 1)`.
* `T x`: the first `k` with `H(k) = S`; it exists because `H x x = S` (`H_self`), so `T x ≤ x`.
-/

namespace Auctions.MixedDefs

section Phi
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The condition on the integer `v` of Lemma `mx:lem:phi`(d): `v ≥ max {1, ⌊a⌋}` and
`v (v + 1 - a) > S`. -/
def PhiPred (S : ℕ) (a : K) (v : ℕ) : Prop :=
  max 1 ⌊a⌋ ≤ (v : ℤ) ∧ (S : K) < v * (v + 1 - a)

instance (S : ℕ) (a : K) : DecidablePred (PhiPred S a) := fun _ => by
  unfold PhiPred; infer_instance

theorem phiPred_exists (S : ℕ) (a : K) : ∃ v, PhiPred S a v := by
  have hn : ⌊a⌋ ≤ (⌊a⌋.natAbs : ℤ) := Int.le_natAbs
  refine ⟨⌊a⌋.natAbs + S + 1, ?_, ?_⟩
  · refine max_le ?_ ?_ <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
  · have h1 : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
    have h2 : (⌊a⌋ : K) ≤ ((⌊a⌋.natAbs : ℕ) : K) := by
      have h3 : ((⌊a⌋ : ℤ) : K) ≤ (((⌊a⌋.natAbs : ℕ) : ℤ) : K) := Int.cast_le.mpr hn
      simpa using h3
    have hS : (0 : K) ≤ S := Nat.cast_nonneg S
    have hN : (0 : K) ≤ ((⌊a⌋.natAbs : ℕ) : K) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg (add_nonneg hN hS)
      (show (0 : K) ≤ ((⌊a⌋.natAbs : ℕ) : K) + S + 1 + 1 - a by linarith)]

/-- The integer `v` of Lemma `mx:lem:phi`(d): the least natural number `v ≥ max {1, ⌊a⌋}` with
`v (v + 1 - a) > S`. -/
def phiV (S : ℕ) (a : K) : ℕ := Nat.find (phiPred_exists S a)

/-- `φ(a) = max {v, a + S / v}` with `v = phiV S a` (Lemma `mx:lem:phi`(d); `MixedPhi` proves
that it is the least `f > a` with `⌊f⌋ (f - a) ≥ S` when `0 ≤ a < S`). -/
def phi (S : ℕ) (a : K) : K := max (phiV S a : K) (a + S / phiV S a)

theorem phiV_spec (S : ℕ) (a : K) : PhiPred S a (phiV S a) := Nat.find_spec (phiPred_exists S a)

theorem phiV_min {S : ℕ} {a : K} {w : ℕ} (hw : PhiPred S a w) : phiV S a ≤ w :=
  Nat.find_min' (phiPred_exists S a) hw

theorem one_le_phiV (S : ℕ) (a : K) : 1 ≤ phiV S a := by
  have h := (phiV_spec S a).1
  have h1 : (1 : ℤ) ≤ phiV S a := le_trans (le_max_left _ _) h
  exact_mod_cast h1

/-- `φ(a) > a`. -/
theorem lt_phi {S : ℕ} (hS : 0 < S) (a : K) : a < phi S a := by
  have hv : (1 : K) ≤ phiV S a := by exact_mod_cast one_le_phiV S a
  have hS' : (0 : K) < S := by exact_mod_cast hS
  have : 0 < (S : K) / phiV S a := div_pos hS' (by linarith)
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- `φ(a) ≥ min {S, a + 1}`: either `v ≥ S`, or `S / v > 1`. -/
theorem min_le_phi (S : ℕ) (a : K) : min (S : K) (a + 1) ≤ phi S a := by
  have hv : (1 : K) ≤ phiV S a := by exact_mod_cast one_le_phiV S a
  rcases le_or_gt S (phiV S a) with h | h
  · have h' : (S : K) ≤ phiV S a := by exact_mod_cast h
    exact le_trans (min_le_left _ _) (le_trans h' (le_max_left _ _))
  · have h' : (phiV S a : K) < S := by exact_mod_cast h
    have hpos : (0 : K) < phiV S a := by linarith
    have : 1 < (S : K) / phiV S a := by rw [lt_div_iff₀ hpos]; linarith
    exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_right _ _))

end Phi

/-- `Hm x k = H(k - 1)` in the recursion (`mx:eq:rec`) with `S = x + 1`:
`Hm x 0 = H(-1) = 0` and `Hm x (k + 1) = H(k) = min {S, φ(H(k - 1))}`. -/
def Hm (x : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => min ((x : ℚ) + 1) (phi (x + 1) (Hm x k))

/-- `H x k = H(k)`, the number of values that bid at most `k` in the symmetric equilibrium. -/
def H (x k : ℕ) : ℚ := Hm x (k + 1)

/-- `c x k = c(k) = H(k) - H(k - 1)`, the number of values that bid `k`. -/
def c (x k : ℕ) : ℚ := H x k - Hm x k

theorem Hm_zero (x : ℕ) : Hm x 0 = 0 := rfl

theorem Hm_succ (x k : ℕ) : Hm x (k + 1) = H x k := rfl

theorem H_def (x k : ℕ) : H x k = min ((x : ℚ) + 1) (phi (x + 1) (Hm x k)) := rfl

theorem H_le (x k : ℕ) : H x k ≤ x + 1 := min_le_left _ _

theorem Hm_le (x k : ℕ) : Hm x k ≤ x + 1 := by
  cases k with
  | zero => simp [Hm]; positivity
  | succ k => exact H_le x k

/-- `H(k) ≥ min {S, k + 1}`. -/
theorem min_le_H (x k : ℕ) : min ((x : ℚ) + 1) (k + 1) ≤ H x k := by
  induction k with
  | zero =>
    rw [H_def, Hm_zero]
    have h1 := min_le_phi (K := ℚ) (x + 1) 0
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at h1 ⊢
    exact le_min (min_le_left _ _) h1
  | succ k ih =>
    rw [H_def, Hm_succ]
    have h1 := min_le_phi (K := ℚ) (x + 1) (H x k)
    push_cast at h1 ⊢
    refine le_min (min_le_left _ _) ?_
    refine le_trans ?_ h1
    refine le_min (min_le_left _ _) ?_
    rcases le_total ((x : ℚ) + 1) (k + 1) with h | h
    · rw [min_eq_left h] at ih
      have := H_le x k
      have : H x k = x + 1 := le_antisymm this ih
      rw [this]
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right h] at ih
      exact le_trans (min_le_right _ _) (by linarith)

/-- `H(x) = S`. -/
theorem H_self (x : ℕ) : H x x = x + 1 := by
  refine le_antisymm (H_le x x) ?_
  have := min_le_H x x
  simpa using this

theorem exists_H_eq (x : ℕ) : ∃ k, H x k = x + 1 := ⟨x, H_self x⟩

/-- `T x`: the first `k` with `H(k) = S`, the highest bid of the symmetric equilibrium. -/
def T (x : ℕ) : ℕ := Nat.find (exists_H_eq x)

theorem H_T (x : ℕ) : H x (T x) = x + 1 := Nat.find_spec (exists_H_eq x)

theorem H_lt_of_lt_T {x k : ℕ} (hk : k < T x) : H x k < x + 1 :=
  lt_of_le_of_ne (H_le x k) (Nat.find_min (exists_H_eq x) hk)

theorem T_le (x : ℕ) : T x ≤ x := Nat.find_min' (exists_H_eq x) (H_self x)

/-- Once the recursion reaches `S` it stays there. -/
theorem H_eq_of_le {x k : ℕ} (hk : T x ≤ k) : H x k = x + 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact H_T x
  | succ k _ ih =>
    rw [H_def, Hm_succ, ih]
    refine min_eq_left ?_
    have := lt_phi (K := ℚ) (S := x + 1) (Nat.succ_pos x) ((x : ℚ) + 1)
    linarith

end Auctions.MixedDefs
