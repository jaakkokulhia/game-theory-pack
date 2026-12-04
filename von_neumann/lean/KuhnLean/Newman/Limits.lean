import KuhnLean.Newman.Value
import KuhnLean.Newman.Family

/-!
# Newman's poker: Theorem 3(a) (upper bound) and 3(b), and the values stay below `1/7`

`V_b = aC b = 1 - u_b` is the value of the continuous game with the bets `1, …, b` (Theorem 2).
All statements are about what the second player can hold the first player to, so they need no
minimax theorem: they bound the value from above.

* `Wn_opt_le`: `W_{n,b}(u_b(2n-1)) ≤ V_b (2n-1)²/4`, by a discrete form of the midpoint
  inequality for convex functions, with no integrals.
* `thm3a_upper`: the second player can hold the first to `V_b (2n-1)²/4 ≤ n² V_b + b(b+3)/8`,
  summed over the deals; this is the upper bound of Theorem 3(a), slightly sharpened.
* `thm3b`: if `(b+1)(b+2) ≥ 6n`, then `W_{n,b'} = W_{n,b}` on `[0, 3n]` for every `b' ≥ b`, so the
  least value of `BR` does not change with `b'`.
* `aC_lt`: `V_b < 0.1376` for every `b`.
* `value_lt_seventh`: for `n ≥ 4` and every `b`, the second player can hold the first below
  `1/7` per deal; the values do not tend to Newman's `1/7`.
-/

namespace Newman

open Finset

variable {n b : ℕ}

/-! ### Discrete midpoint inequalities -/

lemma bluff_term_le (Y : ℚ) : max Y 0 ≤ ((max (Y + 1) 0) ^ 2 - (max (Y - 1) 0) ^ 2) / 4 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
  simp only [max_def]
  split_ifs <;> nlinarith [sq_nonneg (Y - 1)]

lemma value_term_le (X : ℚ) {q : ℚ} (hq : 0 < q) :
    max (X - q) 0 ≤ ((max X 0) ^ 2 - (max (X - 2 * q) 0) ^ 2) / (4 * q) := by
  rw [le_div_iff₀ (by positivity)]
  simp only [max_def]
  split_ifs <;> nlinarith [sq_nonneg (X - 2 * q)]

/-- `∑_{k<n} (2k - m)⁺ ≤ ((2n - 1 - m)⁺)²/4`. -/
lemma sum_bluff_le (n : ℕ) (m : ℚ) :
    ∑ k ∈ range n, max (2 * (k : ℚ) - m) 0 ≤ (max (2 * n - 1 - m) 0) ^ 2 / 4 := by
  set H : ℕ → ℚ := fun y => (max (2 * (y : ℚ) - 1 - m) 0) ^ 2 / 4
  have step : ∀ k ∈ range n, max (2 * (k : ℚ) - m) 0 ≤ H (k + 1) - H k := fun k _ => by
    have := bluff_term_le (2 * (k : ℚ) - m)
    simp only [H]; push_cast
    rw [show 2 * ((k : ℚ) + 1) - 1 - m = (2 * k - m) + 1 by ring,
      show 2 * (k : ℚ) - 1 - m = (2 * k - m) - 1 by ring, ← sub_div]
    exact this
  calc ∑ k ∈ range n, max (2 * (k : ℚ) - m) 0 ≤ ∑ k ∈ range n, (H (k + 1) - H k) :=
        sum_le_sum step
    _ = H n - H 0 := sum_range_sub H n
    _ ≤ H n := by have : 0 ≤ H 0 := by positivity
                  linarith

/-- `∑_{k<n} (m - (2k+1)q)⁺ ≤ m²/(4q)`. -/
lemma sum_value_le (n : ℕ) (m : ℚ) {q : ℚ} (hq : 0 < q) :
    ∑ k ∈ range n, max (m - (2 * k + 1) * q) 0 ≤ m ^ 2 / (4 * q) := by
  set F : ℕ → ℚ := fun y => -((max (m - 2 * q * y) 0) ^ 2 / (4 * q))
  have step : ∀ k ∈ range n, max (m - (2 * k + 1) * q) 0 ≤ F (k + 1) - F k := fun k _ => by
    have := value_term_le (m - 2 * q * k) hq
    simp only [F]; push_cast
    rw [show m - (2 * k + 1) * q = (m - 2 * q * k) - q by ring,
      show m - 2 * q * (k + 1) = (m - 2 * q * k) - 2 * q by ring, neg_sub_neg, ← sub_div]
    exact this
  calc ∑ k ∈ range n, max (m - (2 * k + 1) * q) 0 ≤ ∑ k ∈ range n, (F (k + 1) - F k) :=
        sum_le_sum step
    _ = F n - F 0 := sum_range_sub F n
    _ ≤ m ^ 2 / (4 * q) := by
        have h1 : F n ≤ 0 := by simp only [F]; have : 0 ≤ (max (m - 2 * q * n) 0) ^ 2 / (4 * q) :=
                                  by positivity
                                linarith
        have h2 : -F 0 ≤ m ^ 2 / (4 * q) := by
          simp only [F, Nat.cast_zero, mul_zero, sub_zero, neg_neg]
          apply div_le_div_of_nonneg_right _ (by positivity)
          rcases le_total m 0 with h | h
          · rw [max_eq_right h]; positivity
          · rw [max_eq_left h]
        linarith

/-- `∑_{s=1}^b c_s/q_s = 1/9 + 4 ∑_{s=2}^b ((s+1)(s+2))⁻² = 1/u_b - 1`. -/
lemma sum_cH_div_qH {b : ℕ} (hb : 1 ≤ b) : ∑ s ∈ Icc 1 b, cH s / qH s = uInv b - 1 := by
  induction b, hb using Nat.le_induction with
  | base => simp [cH, qH, uInv]; norm_num
  | succ b hb ih =>
    rw [Icc_succ, sum_insert (by simp), ih]
    unfold uInv
    rw [sum_Ico_succ_top hb]
    unfold cH qH
    rw [ite_F (by omega), ite_F (by omega)]
    push_cast
    field_simp
    ring

/-- `W_{n,b}(m) ≤ ((2n-1-m)⁺)²/4 + (m²/4)(1/u_b - 1)`. -/
theorem Wn_le (hb : 1 ≤ b) (m : ℚ) :
    Wn n b m ≤ (max (2 * n - 1 - m) 0) ^ 2 / 4 + m ^ 2 / 4 * (uInv b - 1) := by
  rw [Wn_eq_sum_hinge, sum_add_distrib, sum_comm]
  refine add_le_add (sum_bluff_le n m) ?_
  have hq : ∀ s ∈ Icc 1 b, 0 < qH s := fun s hs => by
    have := qH_ge_three (mem_Icc.1 hs).1; linarith
  calc ∑ s ∈ Icc 1 b, ∑ k ∈ range n, cH s * max (m - (2 * k + 1) * qH s) 0
      = ∑ s ∈ Icc 1 b, cH s * ∑ k ∈ range n, max (m - (2 * k + 1) * qH s) 0 := by
        simp_rw [mul_sum]
    _ ≤ ∑ s ∈ Icc 1 b, cH s * (m ^ 2 / (4 * qH s)) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (sum_value_le n m (hq s hs))
          (cH_pos s).le
    _ = m ^ 2 / 4 * ∑ s ∈ Icc 1 b, cH s / qH s := by
        rw [mul_sum]
        refine sum_congr rfl fun s hs => ?_
        have := (hq s hs).ne'
        field_simp
    _ = m ^ 2 / 4 * (uInv b - 1) := by rw [sum_cH_div_qH hb]

/-- At `m = u_b(2n-1)`: `W_{n,b}(m) ≤ V_b (2n-1)²/4`. -/
theorem Wn_opt_le (hb : 1 ≤ b) (hn : 1 ≤ n) :
    Wn n b (u b * (2 * n - 1)) ≤ aC b * (2 * n - 1) ^ 2 / 4 := by
  have hu0 := u_pos b
  have hu1 := u_le_one b
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have huI := u_mul_uInv b
  have e : 2 * (n : ℚ) - 1 - u b * (2 * n - 1) = (2 * n - 1) * (1 - u b) := by ring
  refine (Wn_le hb _).trans (le_of_eq ?_)
  rw [e, max_eq_left (mul_nonneg (by linarith) (by linarith)), aC]
  linear_combination (2 * (n : ℚ) - 1) ^ 2 * u b / 4 * huI

/-- **Theorem 3(a)**, upper bound (upper-value form, slightly sharpened): the second player can
hold the first player to `V_b (2n-1)²/4 ≤ n² V_b + b(b+3)/8`, summed over the deals. -/
theorem thm3a_upper (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ∃ γ, IsStrat2 n b γ ∧ BR n b γ ≤ aC b * (2 * n - 1) ^ 2 / 4 ∧
      BR n b γ ≤ n ^ 2 * aC b + b * (b + 3) / 8 := by
  have hu0 := u_pos b
  have hu1 := u_le_one b
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hm0 : 0 ≤ u b * (2 * n - 1) := mul_nonneg hu0.le (by linarith)
  have hm3 : u b * (2 * n - 1) ≤ 3 * n := by nlinarith
  refine ⟨gamM n (u b * (2 * n - 1)), gamM_strat _, ?_, ?_⟩ <;>
    rw [BR_gamM hb hm0 hm3]
  · exact Wn_opt_le hb hn
  · refine (Wn_opt_le hb hn).trans ?_
    have ha : 0 ≤ aC b := by unfold aC; linarith
    have : (0 : ℚ) ≤ b * (b + 3) / 8 := by positivity
    nlinarith

/-- The least amount to which the second player can hold the first is at most
`V_b (2n-1)²/4 ≤ n² V_b + b(b+3)/8`. -/
theorem thm3a_upper_least (hb : 1 ≤ b) (hn : 1 ≤ n) {v : ℚ} (hv : IsLeast (brValues n b) v) :
    v ≤ aC b * (2 * n - 1) ^ 2 / 4 ∧ v ≤ n ^ 2 * aC b + b * (b + 3) / 8 := by
  obtain ⟨γ, hγ, h1, h2⟩ := thm3a_upper hb hn
  exact ⟨(hv.2 ⟨γ, hγ, rfl⟩).trans h1, (hv.2 ⟨γ, hγ, rfl⟩).trans h2⟩

/-! ### Theorem 3(b) -/

/-- **Theorem 3(b)**: if `(b+1)(b+2) ≥ 6n`, then `W_{n,b'} = W_{n,b}` on `[0, 3n]` for every
`b' ≥ b`. -/
theorem Wn_sat (hb : 1 ≤ b) {b' : ℕ} (hbb : b ≤ b') (h6 : 6 * n ≤ (b + 1) * (b + 2)) {m : ℚ}
    (hm : m ≤ 3 * n) : Wn n b' m = Wn n b m := by
  rw [Wn_eq_sum_hinge, Wn_eq_sum_hinge]
  refine sum_congr rfl fun k _ => ?_
  have hsplit : Icc 1 b' = Icc 1 b ∪ Ioc b b' := by ext s; simp; omega
  have hdisj : Disjoint (Icc 1 b) (Ioc b b') := by
    rw [disjoint_left]; intro s h1 h2; simp at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hz : ∑ s ∈ Ioc b b', cH s * max (m - (2 * k + 1) * qH s) 0 = 0 := by
    refine sum_eq_zero fun s hs => ?_
    have hs' := mem_Ioc.1 hs
    have hq : qH s = ((s : ℚ) + 1) * ((s : ℚ) + 2) / 2 := by unfold qH; rw [ite_F (by omega)]
    have h6' : (6 : ℚ) * n ≤ ((b : ℚ) + 1) * ((b : ℚ) + 2) := by exact_mod_cast h6
    have hbs : (b : ℚ) + 1 ≤ s := by exact_mod_cast hs'.1
    have hb0 : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    have hk : (1 : ℚ) ≤ 2 * k + 1 := by have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith
    have hqs : ((b : ℚ) + 1) * ((b : ℚ) + 2) / 2 < qH s := by rw [hq]; nlinarith
    have : m < (2 * k + 1) * qH s := by nlinarith
    rw [max_eq_right (by linarith), mul_zero]
  rw [hz, add_zero]

/-- **Theorem 3(b)** (upper-value form): if `(b+1)(b+2) ≥ 6n`, the least amount to which the
second player can hold the first is the same for every bet limit `b' ≥ b`. -/
theorem thm3b (hb : 1 ≤ b) {b' : ℕ} (hbb : b ≤ b') (h6 : 6 * n ≤ (b + 1) * (b + 2)) (v : ℚ) :
    IsLeast (brValues n b') v ↔ IsLeast (brValues n b) v := by
  rw [isLeast_brValues_iff (by omega), isLeast_brValues_iff hb]
  rw [Set.image_congr fun m hm => Wn_sat hb hbb h6 (Set.mem_Icc.1 hm).2]

/-! ### `V_b` stays below `1/7` -/

lemma tail_term (s : ℕ) :
    1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) ≤
      (1 / ((s : ℚ) + 2) ^ 3 - 1 / ((s : ℚ) + 3) ^ 3) / 3 := by
  have ha : (0 : ℚ) < s + 2 := by positivity
  have e : (1 / ((s : ℚ) + 2) ^ 3 - 1 / ((s : ℚ) + 3) ^ 3) / 3 -
      1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) =
      1 / (3 * ((s : ℚ) + 2) ^ 3 * ((s : ℚ) + 3) ^ 3) := by
    field_simp; ring
  have : 0 < 1 / (3 * ((s : ℚ) + 2) ^ 3 * ((s : ℚ) + 3) ^ 3) := by positivity
  linarith

/-- The first four terms of `∑_s ((s+2)(s+3))⁻²` and a bound for the rest. -/
def tailBound : ℚ :=
  ∑ s ∈ Ico (1 : ℕ) 5, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) + 1 / (3 * 7 ^ 3)

lemma sum_le_tailBound_ge {b : ℕ} (hb : 5 ≤ b) :
    ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) ≤
      tailBound - 1 / (3 * ((b : ℚ) + 2) ^ 3) := by
  induction b, hb using Nat.le_induction with
  | base => unfold tailBound; norm_num
  | succ b hb ih =>
    rw [sum_Ico_succ_top (by omega)]
    have := tail_term b
    push_cast
    have e : (3 : ℚ) * ((b : ℚ) + 1 + 2) ^ 3 = 3 * ((b : ℚ) + 3) ^ 3 := by ring
    rw [e]
    have e2 : 1 / (3 * ((b : ℚ) + 2) ^ 3) = (1 / ((b : ℚ) + 2) ^ 3) / 3 := by
      rw [div_div, mul_comm]
    have e3 : 1 / (3 * ((b : ℚ) + 3) ^ 3) = (1 / ((b : ℚ) + 3) ^ 3) / 3 := by
      rw [div_div, mul_comm]
    rw [e2] at ih; rw [e3]
    linarith

lemma sum_le_tailBound (b : ℕ) :
    ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) ≤ tailBound := by
  calc ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2)
      ≤ ∑ s ∈ Ico 1 (b + 5), 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
          (fun _ _ _ => by positivity)
    _ ≤ tailBound - 1 / (3 * (((b + 5 : ℕ) : ℚ) + 2) ^ 3) := sum_le_tailBound_ge (by omega)
    _ ≤ tailBound := by
        have : (0 : ℚ) ≤ 1 / (3 * (((b + 5 : ℕ) : ℚ) + 2) ^ 3) := by positivity
        linarith

/-- `V_b < 0.1376` for every `b`: the continuous values stay a fixed margin below `1/7`. -/
theorem aC_lt (b : ℕ) : aC b < 86 / 625 := by
  have h := sum_le_tailBound b
  have hpos := uInv_pos b
  have hX : uInv b ≤ 10 / 9 + 4 * tailBound := by unfold uInv; linarith
  have hT : tailBound = 1 / 144 + 1 / 400 + 1 / 900 + 1 / 1764 + 1 / 1029 := by
    unfold tailBound; simp [sum_Ico_eq_sum_range, sum_range_succ]; norm_num
  rw [hT] at hX
  unfold aC u
  rw [sub_lt_comm, lt_div_iff₀ hpos]
  nlinarith

/-- **The values do not tend to `1/7`**: for every `n ≥ 2` and every `b`, the second player can
hold the first player to at most `0.1376 (n(n-1) + 1/4)`, summed over the deals; for `n ≥ 4` this
is below `n(n-1)/7`. -/
theorem value_lt_seventh (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ∃ γ, IsStrat2 n b γ ∧ BR n b γ ≤ 86 / 625 * (n * (n - 1) + 1 / 4) ∧
      (4 ≤ n → BR n b γ < n * (n - 1) / 7) := by
  obtain ⟨γ, hγ, h1, -⟩ := thm3a_upper hb hn
  have ha := aC_lt b
  have hsq : (2 * (n : ℚ) - 1) ^ 2 / 4 = n * (n - 1) + 1 / 4 := by ring
  have hpos : (0 : ℚ) ≤ n * (n - 1) + 1 / 4 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hle : BR n b γ ≤ 86 / 625 * (n * (n - 1) + 1 / 4) := by
    rw [mul_div_assoc, hsq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ha.le hpos)
  refine ⟨γ, hγ, hle, fun h4 => ?_⟩
  have : (4 : ℚ) ≤ n := by exact_mod_cast h4
  nlinarith

end Newman
