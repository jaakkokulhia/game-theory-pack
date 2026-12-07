import KuhnLean.Auctions.MixedEq

/-!
# The numbers of the symmetric equilibrium for small `x`

Table `mx:tab:sym` and the example after Theorem `mx:thm:eq` (ties lost), checked in exact rational
arithmetic. The numbers are those of the recursion `(mx:eq:rec)` as defined in `MixedDefs`
(`H x k = H(k)`, `Hm x k = H(k - 1)`, `T x = T`).

* `step`, `step_top`, `T_eq`: one step of the recursion is checked through Lemma 15(a) (when
  `H(k) < S`) and Lemma 15(c) (when `H(k) = S`), and `T` through its definition, so that every
  number can be verified by `norm_num`.
* `table_H`: for `x ≤ 12`, the numbers `H(0), …, H(T)` are those listed in Table `mx:tab:sym`
  (`tableH`); `table_T`: the column `T` of the table.
* `example3`: for `x = 3` the numbers are `(2, 10/3, 4)`: the values 0 and 1 bid 0, the value 2 bids
  1, and the value 3 bids 1 with probability 1/3 and 2 with probability 2/3.

The column `E` of the table (the expected payment, defined in Theorem `mx:thm:cont`) is not treated
here.
-/

namespace Auctions.MixedTable

open Auctions.MixedDefs

/-- One step of the recursion below `S`: if `H(k - 1) = a` and `a < f < S` satisfies the
inequalities of Lemma 15(a), then `H(k) = f`. -/
theorem step {x k : ℕ} {a f : ℚ} (ha : Hm x k = a) (hf : a < f) (hfS : f < x + 1)
    (h1 : ((⌈f⌉ : ℚ) - 1) * (f - a) ≤ x + 1) (h2 : (x : ℚ) + 1 ≤ ⌊f⌋ * (f - a)) :
    Hm x (k + 1) = f := by
  have hphi : phi (x + 1) a = f :=
    ((MixedPhi.lemma15_a (K := ℚ) (S := x + 1) (Nat.succ_pos x) hf).mpr
      ⟨by push_cast; exact h1, by push_cast; exact h2⟩).symm
  rw [Hm_succ, H_def, ha, hphi, min_eq_right hfS.le]

/-- The step that reaches `S`: if `H(k - 1) = a` and `x (S - a) ≤ S`, then `H(k) = S`
(Lemma 15(c)). -/
theorem step_top {x k : ℕ} {a s : ℚ} (ha : Hm x k = a) (hs : (x : ℚ) + 1 = s)
    (h : (x : ℚ) * (x + 1 - a) ≤ x + 1) : Hm x (k + 1) = s := by
  have hphi : ((x + 1 : ℕ) : ℚ) ≤ phi (x + 1) a :=
    (MixedPhi.lemma15_c (K := ℚ) x a).mpr (by push_cast; exact h)
  rw [Nat.cast_add_one] at hphi
  rw [Hm_succ, H_def, ha, min_eq_left hphi, hs]

/-- `T = t` if `H(t) = S` and `H(k) < S` for `k < t`. -/
theorem T_eq {x t : ℕ} {s : ℚ} (ht : Hm x (t + 1) = s) (hs : (x : ℚ) + 1 = s)
    (hlt : ∀ k < t, Hm x (k + 1) < s) : T x = t := by
  unfold T
  rw [Nat.find_eq_iff]
  refine ⟨?_, fun k hk h => ?_⟩
  · show Hm x (t + 1) = (x : ℚ) + 1
    rw [ht, hs]
  · have h' : Hm x (k + 1) = (x : ℚ) + 1 := h
    have := hlt k hk
    rw [h', hs] at this
    exact lt_irrefl _ this

theorem row0 : T 0 = 0 ∧ (List.range (0 + 1)).map (H 0) = [1] := by
  have e1 : Hm 0 1 = 1 := step_top (Hm_zero 0) (by norm_num) (by norm_num)
  refine ⟨T_eq e1 (by norm_num) fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  · show [Hm 0 1] = _
    rw [e1]

theorem row1 : T 1 = 0 ∧ (List.range (0 + 1)).map (H 1) = [2] := by
  have e1 : Hm 1 1 = 2 := step_top (Hm_zero 1) (by norm_num) (by norm_num)
  refine ⟨T_eq e1 (by norm_num) fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
  · show [Hm 1 1] = _
    rw [e1]

theorem row2 : T 2 = 1 ∧ (List.range (1 + 1)).map (H 2) = [2, 3] := by
  have e1 : Hm 2 1 = 2 :=
    step (Hm_zero 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 2 2 = 3 := step_top e1 (by norm_num) (by norm_num)
  refine ⟨T_eq e2 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k; norm_num [e1]
  · show [Hm 2 1, Hm 2 2] = _
    rw [e1, e2]

theorem row3 : T 3 = 2 ∧ (List.range (2 + 1)).map (H 3) = [2, 10 / 3, 4] := by
  have e1 : Hm 3 1 = 2 :=
    step (Hm_zero 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 3 2 = 10 / 3 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 3 3 = 4 := step_top e2 (by norm_num) (by norm_num)
  refine ⟨T_eq e3 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2]
  · show [Hm 3 1, Hm 3 2, Hm 3 3] = _
    rw [e1, e2, e3]

theorem row4 : T 4 = 2 ∧ (List.range (2 + 1)).map (H 4) = [5 / 2, 4, 5] := by
  have e1 : Hm 4 1 = 5 / 2 :=
    step (Hm_zero 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 4 2 = 4 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 4 3 = 5 := step_top e2 (by norm_num) (by norm_num)
  refine ⟨T_eq e3 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2]
  · show [Hm 4 1, Hm 4 2, Hm 4 3] = _
    rw [e1, e2, e3]

theorem row5 : T 5 = 3 ∧ (List.range (3 + 1)).map (H 5) = [3, 9 / 2, 57 / 10, 6] := by
  have e1 : Hm 5 1 = 3 :=
    step (Hm_zero 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 5 2 = 9 / 2 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 5 3 = 57 / 10 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 5 4 = 6 := step_top e3 (by norm_num) (by norm_num)
  refine ⟨T_eq e4 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3]
  · show [Hm 5 1, Hm 5 2, Hm 5 3, Hm 5 4] = _
    rw [e1, e2, e3, e4]

theorem row6 : T 6 = 3 ∧ (List.range (3 + 1)).map (H 6) = [3, 19 / 4, 6, 7] := by
  have e1 : Hm 6 1 = 3 :=
    step (Hm_zero 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 6 2 = 19 / 4 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 6 3 = 6 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 6 4 = 7 := step_top e3 (by norm_num) (by norm_num)
  refine ⟨T_eq e4 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3]
  · show [Hm 6 1, Hm 6 2, Hm 6 3, Hm 6 4] = _
    rw [e1, e2, e3, e4]

theorem row7 : T 7 = 4 ∧ (List.range (4 + 1)).map (H 7) = [3, 5, 19 / 3, 157 / 21, 8] := by
  have e1 : Hm 7 1 = 3 :=
    step (Hm_zero 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 7 2 = 5 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 7 3 = 19 / 3 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 7 4 = 157 / 21 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 7 5 = 8 := step_top e4 (by norm_num) (by norm_num)
  refine ⟨T_eq e5 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4]
  · show [Hm 7 1, Hm 7 2, Hm 7 3, Hm 7 4, Hm 7 5] = _
    rw [e1, e2, e3, e4, e5]

theorem row8 : T 8 = 5 ∧ (List.range (5 + 1)).map (H 8) = [3, 5, 13 / 2, 109 / 14, 499 / 56, 9] := by
  have e1 : Hm 8 1 = 3 :=
    step (Hm_zero 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 8 2 = 5 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 8 3 = 13 / 2 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 8 4 = 109 / 14 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 8 5 = 499 / 56 :=
    step e4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : Hm 8 6 = 9 := step_top e5 (by norm_num) (by norm_num)
  refine ⟨T_eq e6 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4, e5]
  · show [Hm 8 1, Hm 8 2, Hm 8 3, Hm 8 4, Hm 8 5, Hm 8 6] = _
    rw [e1, e2, e3, e4, e5, e6]

theorem row9 : T 9 = 5 ∧ (List.range (5 + 1)).map (H 9) = [10 / 3, 16 / 3, 7, 33 / 4, 337 / 36, 10] := by
  have e1 : Hm 9 1 = 10 / 3 :=
    step (Hm_zero 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 9 2 = 16 / 3 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 9 3 = 7 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 9 4 = 33 / 4 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 9 5 = 337 / 36 :=
    step e4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : Hm 9 6 = 10 := step_top e5 (by norm_num) (by norm_num)
  refine ⟨T_eq e6 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4, e5]
  · show [Hm 9 1, Hm 9 2, Hm 9 3, Hm 9 4, Hm 9 5, Hm 9 6] = _
    rw [e1, e2, e3, e4, e5, e6]

theorem row10 : T 10 = 5 ∧ (List.range (5 + 1)).map (H 10) = [11 / 3, 88 / 15, 781 / 105, 7403 / 840, 10, 11] := by
  have e1 : Hm 10 1 = 11 / 3 :=
    step (Hm_zero 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 10 2 = 88 / 15 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 10 3 = 781 / 105 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 10 4 = 7403 / 840 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 10 5 = 10 :=
    step e4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : Hm 10 6 = 11 := step_top e5 (by norm_num) (by norm_num)
  refine ⟨T_eq e6 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4, e5]
  · show [Hm 10 1, Hm 10 2, Hm 10 3, Hm 10 4, Hm 10 5, Hm 10 6] = _
    rw [e1, e2, e3, e4, e5, e6]

theorem row11 : T 11 = 6 ∧ (List.range (6 + 1)).map (H 11) = [4, 6, 54 / 7, 190 / 21, 1076 / 105, 13096 / 1155, 12] := by
  have e1 : Hm 11 1 = 4 :=
    step (Hm_zero 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 11 2 = 6 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 11 3 = 54 / 7 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 11 4 = 190 / 21 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 11 5 = 1076 / 105 :=
    step e4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : Hm 11 6 = 13096 / 1155 :=
    step e5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e7 : Hm 11 7 = 12 := step_top e6 (by norm_num) (by norm_num)
  refine ⟨T_eq e7 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4, e5, e6]
  · show [Hm 11 1, Hm 11 2, Hm 11 3, Hm 11 4, Hm 11 5, Hm 11 6, Hm 11 7] = _
    rw [e1, e2, e3, e4, e5, e6, e7]

theorem row12 : T 12 = 6 ∧ (List.range (6 + 1)).map (H 12) = [4, 37 / 6, 8, 85 / 9, 967 / 90, 11807 / 990, 13] := by
  have e1 : Hm 12 1 = 4 :=
    step (Hm_zero 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 12 2 = 37 / 6 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 12 3 = 8 :=
    step e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : Hm 12 4 = 85 / 9 :=
    step e3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 : Hm 12 5 = 967 / 90 :=
    step e4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e6 : Hm 12 6 = 11807 / 990 :=
    step e5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e7 : Hm 12 7 = 13 := step_top e6 (by norm_num) (by norm_num)
  refine ⟨T_eq e7 (by norm_num) fun k hk => ?_, ?_⟩
  · interval_cases k <;> norm_num [e1, e2, e3, e4, e5, e6]
  · show [Hm 12 1, Hm 12 2, Hm 12 3, Hm 12 4, Hm 12 5, Hm 12 6, Hm 12 7] = _
    rw [e1, e2, e3, e4, e5, e6, e7]

/-- The numbers `H(0), …, H(T)` listed in Table `mx:tab:sym`, for `x ≤ 12`. -/
def tableH : ℕ → List ℚ
  | 0 => [1]
  | 1 => [2]
  | 2 => [2, 3]
  | 3 => [2, 10 / 3, 4]
  | 4 => [5 / 2, 4, 5]
  | 5 => [3, 9 / 2, 57 / 10, 6]
  | 6 => [3, 19 / 4, 6, 7]
  | 7 => [3, 5, 19 / 3, 157 / 21, 8]
  | 8 => [3, 5, 13 / 2, 109 / 14, 499 / 56, 9]
  | 9 => [10 / 3, 16 / 3, 7, 33 / 4, 337 / 36, 10]
  | 10 => [11 / 3, 88 / 15, 781 / 105, 7403 / 840, 10, 11]
  | 11 => [4, 6, 54 / 7, 190 / 21, 1076 / 105, 13096 / 1155, 12]
  | 12 => [4, 37 / 6, 8, 85 / 9, 967 / 90, 11807 / 990, 13]
  | _ => []

/-- Table `mx:tab:sym`: for `x ≤ 12`, the numbers `H(0), …, H(T)` of the symmetric equilibrium
(ties lost) are those of the table. -/
theorem table_H {x : ℕ} (hx : x ≤ 12) : (List.range (T x + 1)).map (H x) = tableH x := by
  interval_cases x
  · rw [row0.1]; exact row0.2
  · rw [row1.1]; exact row1.2
  · rw [row2.1]; exact row2.2
  · rw [row3.1]; exact row3.2
  · rw [row4.1]; exact row4.2
  · rw [row5.1]; exact row5.2
  · rw [row6.1]; exact row6.2
  · rw [row7.1]; exact row7.2
  · rw [row8.1]; exact row8.2
  · rw [row9.1]; exact row9.2
  · rw [row10.1]; exact row10.2
  · rw [row11.1]; exact row11.2
  · rw [row12.1]; exact row12.2

/-- The column `T` of Table `mx:tab:sym`, for `x = 0, …, 12`. -/
theorem table_T : (List.range 13).map T = [0, 0, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6] := by
  show [T 0, T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10, T 11, T 12] = _
  rw [row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1]

/-- The example after Theorem 16: for `x = 3` the numbers are `(2, 10/3, 4)`; the values 0 and 1
bid 0, the value 2 bids 1, and the value 3 bids 1 with probability 1/3 and 2 with probability 2/3. -/
theorem example3 : (T 3 = 2 ∧ (List.range 3).map (H 3) = [2, 10 / 3, 4]) ∧
    ∀ v ≤ 3, ∀ k ≤ 3, MixedEq.sigmaStar 3 v k =
      if v ≤ 1 then (if k = 0 then 1 else 0)
      else if v = 2 then (if k = 1 then 1 else 0)
      else (if k = 1 then 1 / 3 else if k = 2 then 2 / 3 else 0) := by
  refine ⟨row3, ?_⟩
  have e1 : Hm 3 1 = 2 :=
    step (Hm_zero 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : Hm 3 2 = 10 / 3 :=
    step e1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 : Hm 3 3 = 4 := step_top e2 (by norm_num) (by norm_num)
  have e4 : Hm 3 4 = 4 := by
    rw [Hm_succ, H_self]
    norm_num
  intro v hv k hk
  interval_cases v <;> interval_cases k <;>
    norm_num [MixedEq.sigmaStar, MixedModel.sorted, MixedModel.overlap, Hm_zero, e1, e2, e3, e4,
      min_def, max_def]

end Auctions.MixedTable
