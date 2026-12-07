import KuhnLean.Auctions.MixedModel

/-!
# Lemma `mx:lem:sorted` (Lemma 14 of the discrete auctions paper)

Let `σ` be a symmetric equilibrium, under either tie rule. Then
* (a) `lemma14_a`: the value `0` makes only the bid `0`;
* (b) `lemma14_b`: no value makes a bid above itself;
* (c) `lemma14_c`: if `u < v`, every bid made by `u` is at most every bid made by `v`;
* (d) `lemma14_d`: for all `v` and `k` in `X`, the value `v` bids at most `k` with probability
  `min {1, max {0, H(k) - v}}`.

`eq_sorted` is the consequence (`mx:eq:sorted`): `σ(v)(k) = |[v, v + 1) ∩ [H(k - 1), H(k))|`, that
is, `σ` is the sorted strategy with its own numbers `H(k)`.

The probabilities lie in any linearly ordered field `K` (in particular `ℚ`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Auctions.MixedSorted

open Auctions.MixedModel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {r : TieRule} {x : ℕ} {σ : ℕ → ℕ → K}

/-- Lemma 14(a): the value `0` makes only the bid `0`. -/
theorem lemma14_a (h : IsSymEq r x σ) {b : ℕ} (hb : b ≤ x) (hpos : 0 < σ 0 b) : b = 0 := by
  have h1 := U_le h (Nat.zero_le x) hb hpos (Nat.zero_le x)
  simp only [U, Nat.cast_zero, zero_mul, mul_zero, zero_sub, sub_zero] at h1
  by_contra hne
  have h2 : (1 : K) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have h3 : (0 : K) < 2 * ((x : K) + 1) * b := by positivity
  linarith

/-- Lemma 14(b): no value makes a bid above itself. -/
theorem lemma14_b (h : IsSymEq r x σ) {v b : ℕ} (hv : v ≤ x) (hb : b ≤ x) (hpos : 0 < σ v b) :
    b ≤ v := by
  by_contra hlt
  push Not at hlt
  have h0 := U_le h hv hb hpos (Nat.zero_le x)
  have hW0 := W_nonneg (r := r) h.1 (Nat.zero_le x)
  have hWb := W_le (r := r) h.1 hb
  simp only [U, Nat.cast_zero, mul_zero, sub_zero] at h0
  have hvb : (v : K) + 1 ≤ b := by exact_mod_cast hlt
  have hv0 : (0 : K) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_nonneg hv0 hW0, mul_le_mul_of_nonneg_left hWb hv0,
    mul_le_mul_of_nonneg_left hvb (show (0 : K) ≤ 2 * ((x : K) + 1) by positivity)]

/-- Lemma 14(c): if `u < v`, every bid made by `u` is at most every bid made by `v`. -/
theorem lemma14_c (h : IsSymEq r x σ) {u v b b' : ℕ} (huv : u < v) (hv : v ≤ x) (hb : b ≤ x)
    (hb' : b' ≤ x) (hu : 0 < σ u b) (hv' : 0 < σ v b') : b ≤ b' := by
  by_contra hlt
  push Not at hlt
  have h1 := U_le h (huv.le.trans hv) hb hu hb'
  have h2 := U_le h hv hb' hv' hb
  simp only [U] at h1 h2
  have hbb : (b' : K) + 1 ≤ b := by exact_mod_cast hlt
  have huv' : (u : K) + 1 ≤ v := by exact_mod_cast huv
  have hu0 : (0 : K) ≤ u := Nat.cast_nonneg u
  have hS : (0 : K) < 2 * ((x : K) + 1) := by positivity
  have hD : 0 < W r x σ b - W r x σ b' := by
    by_contra hD
    push Not at hD
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hD, mul_le_mul_of_nonneg_left hbb hS.le]
  nlinarith [mul_pos (show (0 : K) < v - u by linarith) hD]

/-- Lemma 14(d): the value `v` bids at most `k` with probability `min {1, max {0, H(k) - v}}`. -/
theorem lemma14_d (h : IsSymEq r x σ) {v k : ℕ} (hv : v ≤ x) (hk : k ≤ x) :
    ∑ b ∈ range (k + 1), σ v b = clamp (H x σ k - v) := by
  have hσ := h.1
  set P : ℕ → K := fun w => ∑ b ∈ range (k + 1), σ w b with hPdef
  have hsplit : ∀ w ≤ x, P w + ∑ b ∈ Ico (k + 1) (x + 1), σ w b = 1 := by
    intro w hw
    rw [hPdef]
    dsimp only
    rw [sum_range_add_sum_Ico _ (by omega : k + 1 ≤ x + 1)]
    exact (hσ w hw).2
  have hrest_nonneg : ∀ w ≤ x, 0 ≤ ∑ b ∈ Ico (k + 1) (x + 1), σ w b := fun w hw =>
    sum_nonneg fun b hb => (hσ w hw).1 b (by have := mem_Ico.mp hb; omega)
  have hP_nonneg : ∀ w ≤ x, 0 ≤ P w := fun w hw =>
    sum_nonneg fun b hb => (hσ w hw).1 b (by have := mem_range.mp hb; omega)
  have hP_le : ∀ w ≤ x, P w ≤ 1 := fun w hw => by linarith [hsplit w hw, hrest_nonneg w hw]
  have hlow : ∀ w ≤ x, 0 < P w → ∃ b ≤ k, 0 < σ w b := by
    intro w hw hpos
    by_contra hne
    push Not at hne
    have : P w ≤ 0 := sum_nonpos fun b hb => hne b (by have := mem_range.mp hb; omega)
    linarith
  have hhigh : ∀ w ≤ x, P w < 1 → ∃ b, k < b ∧ b ≤ x ∧ 0 < σ w b := by
    intro w hw hlt
    by_contra hne
    push Not at hne
    have : ∑ b ∈ Ico (k + 1) (x + 1), σ w b ≤ 0 :=
      sum_nonpos fun b hb => by have := mem_Ico.mp hb; exact hne b (by omega) (by omega)
    linarith [hsplit w hw]
  have hkey : ∀ u w, u < w → w ≤ x → 0 < P w → P u = 1 := by
    intro u w huw hw hpos
    by_contra hne
    have hlt : P u < 1 := lt_of_le_of_ne (hP_le u (by omega)) hne
    obtain ⟨b, hbk, hbx, hb⟩ := hhigh u (by omega) hlt
    obtain ⟨b', hb'k, hb'⟩ := hlow w hw hpos
    have := lemma14_c h huw hw hbx (by omega) hb hb'
    omega
  have hP0 : P 0 = 1 := by
    have : ∑ b ∈ Ico (k + 1) (x + 1), σ 0 b = 0 := by
      apply sum_eq_zero
      intro b hb
      have hb' := mem_Ico.mp hb
      rcases lt_or_eq_of_le ((hσ 0 (Nat.zero_le x)).1 b (by omega)) with hlt | heq
      · have := lemma14_a h (by omega) hlt
        omega
      · exact heq.symm
    linarith [hsplit 0 (Nat.zero_le x)]
  set m := Nat.findGreatest (fun w => 0 < P w) x with hm
  have hm_spec : 0 < P m :=
    Nat.findGreatest_spec (P := fun w => 0 < P w) (Nat.zero_le x) (by rw [hP0]; exact one_pos)
  have hm_le : m ≤ x := Nat.findGreatest_le x
  have hm_great : ∀ w, m < w → w ≤ x → P w = 0 := by
    intro w hmw hwx
    have := Nat.findGreatest_is_greatest hmw hwx
    exact le_antisymm (not_lt.mp this) (hP_nonneg w hwx)
  have hbelow : ∀ w < m, P w = 1 := fun w hw => hkey w m hw hm_le hm_spec
  have hH : H x σ k = ∑ w ∈ range (x + 1), P w := by
    rw [H_eq_L_succ]
    simp only [L, c, hPdef]
    exact sum_comm
  have hsum : ∑ w ∈ range (x + 1), P w = m + P m := by
    rw [← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ x + 1), sum_range_succ,
      sum_congr rfl fun w hw => hbelow w (mem_range.mp hw),
      sum_congr rfl fun w hw => hm_great w (by have := mem_Ico.mp hw; omega)
        (by have := mem_Ico.mp hw; omega)]
    simp
  show P v = clamp (H x σ k - v)
  rw [hH, hsum]
  have hPm1 := hP_le m hm_le
  unfold clamp
  rcases lt_trichotomy v m with hvm | hvm | hvm
  · rw [hbelow v hvm]
    have : (v : K) + 1 ≤ m := by exact_mod_cast hvm
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · rw [hvm, add_sub_cancel_left, max_eq_right hm_spec.le, min_eq_right hPm1]
  · rw [hm_great v hvm hv]
    have : (m : K) + 1 ≤ v := by exact_mod_cast hvm
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- (`mx:eq:sorted`): a symmetric equilibrium is the sorted strategy with its own numbers:
`σ(v)(k) = |[v, v + 1) ∩ [H(k - 1), H(k))|`, where `H(k - 1) = L(k)`. -/
theorem eq_sorted (h : IsSymEq r x σ) {v k : ℕ} (hv : v ≤ x) (hk : k ≤ x) :
    σ v k = sorted (L x σ) v k := by
  have hσ := h.1
  unfold sorted
  rw [overlap_eq v (by rw [L_succ]; linarith [c_nonneg hσ hk])]
  have h1 := lemma14_d h hv hk
  rw [H_eq_L_succ] at h1
  have h2 : ∑ b ∈ range k, σ v b = clamp (L x σ k - v) := by
    cases k with
    | zero =>
      have hv0 : (0 : K) ≤ v := Nat.cast_nonneg v
      simp only [range_zero, sum_empty, L_zero, zero_sub, clamp]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    | succ k =>
      have := lemma14_d h hv (k := k) (by omega)
      rw [H_eq_L_succ] at this
      exact this
  rw [← h1, ← h2, sum_range_succ]
  ring

/-- A symmetric equilibrium is determined by its numbers `H(k)`: two symmetric equilibria with
the same numbers `L(k) = H(k - 1)` agree on `X × X`. -/
theorem eq_of_L_eq {r' : TieRule} {σ' : ℕ → ℕ → K} (h : IsSymEq r x σ) (h' : IsSymEq r' x σ')
    (hL : ∀ k ≤ x + 1, L x σ k = L x σ' k) {v k : ℕ} (hv : v ≤ x) (hk : k ≤ x) :
    σ v k = σ' v k := by
  rw [eq_sorted h hv hk, eq_sorted h' hv hk]
  unfold sorted
  rw [hL k (by omega), hL (k + 1) (by omega)]

end Auctions.MixedSorted
