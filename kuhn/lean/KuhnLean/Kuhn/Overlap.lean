import KuhnLean.Kuhn.Payoff

/-!
# Overlap lengths

The strategies `x_n` and `y_n` give card `c` the length of the part of `[c-1, c]` that lies in an
interval `[a, b]`.  Summed over a run of cards, these lengths give the length of the part of a
longer interval in `[a, b]`; this turns the sums `f⁻` and `f⁺` of Lemma 1 into explicit
expressions.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The length of `[s, t] ∩ [a, b]`. -/
def len (s t a b : K) : K := max 0 (min t b - max s a)

omit [IsStrictOrderedRing K] in
lemma ov_eq_len (a b : K) (c : ℕ) : ov a b c = len ((c : K) - 1) c a b := rfl

lemma len_add {s t u : K} (a b : K) (h1 : s ≤ t) (h2 : t ≤ u) :
    len s t a b + len t u a b = len s u a b := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

lemma len_split {s t a b e : K} (h1 : a ≤ b) (h2 : b ≤ e) :
    len s t a b + len s t b e = len s t a e := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

omit [IsStrictOrderedRing K] in
lemma len_nonneg (s t a b : K) : 0 ≤ len s t a b := le_max_left _ _

lemma len_le_right {s t a b : K} (h : a ≤ b) : len s t a b ≤ b - a := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

lemma len_le_left {s t a b : K} (h : s ≤ t) : len s t a b ≤ t - s := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

/-- `len` when `[a, b]` lies in `[s, t]`. -/
lemma len_inner {s t a b : K} (h1 : s ≤ a) (h2 : a ≤ b) (h3 : b ≤ t) : len s t a b = b - a := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

/-- `len` when `[s, t]` lies in `[a, b]`. -/
lemma len_outer {s t a b : K} (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : len s t a b = t - s := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

/-- `len` when the intervals overlap with `a ≤ s ≤ b ≤ t`. -/
lemma len_low {s t a b : K} (h1 : a ≤ s) (h2 : s ≤ b) (h3 : b ≤ t) : len s t a b = b - s := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

/-- `len` when the intervals overlap with `s ≤ a ≤ t ≤ b`. -/
lemma len_high {s t a b : K} (h1 : s ≤ a) (h2 : a ≤ t) (h3 : t ≤ b) : len s t a b = t - a := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

lemma len_left {s t a b : K} (h : t ≤ a) : len s t a b = 0 := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

lemma len_right {s t a b : K} (h : b ≤ s) : len s t a b = 0 := by
  simp only [len, max_def, min_def]
  split_ifs <;> linarith

lemma sum_Ioc_ov (a b : K) {s t : ℕ} (h : s ≤ t) :
    ∑ d ∈ Ioc s t, ov a b d = len (s : K) t a b := by
  induction t, h using Nat.le_induction with
  | base => simp only [Ioc_self, sum_empty]; exact (len_right' ).symm
  | succ t hst ih =>
    have e : ((t + 1 : ℕ) : K) - 1 = t := by push_cast; ring
    rw [sum_Ioc_succ_top hst, ih, ov_eq_len, e,
      len_add a b (by exact_mod_cast hst : (s : K) ≤ t) (by push_cast; linarith)]
where
  len_right' {s a b : K} : len s s a b = 0 := by
    simp only [len, max_def, min_def]
    split_ifs <;> linarith

/-- `∑_{d<c} ov a b d = len 0 (c-1) a b`. -/
lemma lo_ov (a b : K) {c : ℕ} (hc : 1 ≤ c) : lo (ov a b) c = len 0 ((c : K) - 1) a b := by
  have e : Ico 1 c = Ioc 0 (c - 1) := by ext d; simp only [mem_Ico, mem_Ioc]; omega
  rw [lo, e, sum_Ioc_ov a b (Nat.zero_le _), Nat.cast_sub hc]
  simp

/-- `∑_{c<d≤n} ov a b d = len c n a b`. -/
lemma hi_ov (a b : K) {c n : ℕ} (hc : c ≤ n) : hi n (ov a b) c = len (c : K) n a b :=
  sum_Ioc_ov a b hc

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_add (f g : ℕ → K) (c : ℕ) : lo (fun d => f d + g d) c = lo f c + lo g c :=
  sum_add_distrib

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_add (n : ℕ) (f g : ℕ → K) (c : ℕ) :
    hi n (fun d => f d + g d) c = hi n f c + hi n g c :=
  sum_add_distrib

omit [IsStrictOrderedRing K] in
lemma ov_nonneg (a b : K) (c : ℕ) : 0 ≤ ov a b c := len_nonneg _ _ _ _

lemma ov_le_one (a b : K) (c : ℕ) : ov a b c ≤ 1 := by
  have := len_le_left (a := a) (b := b) (by linarith : (c : K) - 1 ≤ c)
  rw [ov_eq_len]; linarith

lemma ov_add {a b e : K} (h1 : a ≤ b) (h2 : b ≤ e) (c : ℕ) : ov a b c + ov b e c = ov a e c :=
  len_split h1 h2

lemma ov_pos {a b : K} {c : ℕ} (h : 0 < ov a b c) : a < c ∧ (c : K) - 1 < b := by
  rw [ov_eq_len] at h
  by_contra h'
  rw [not_and_or, not_lt, not_lt] at h'
  rcases h' with h' | h'
  · rw [len_left h'] at h; exact lt_irrefl _ h
  · rw [len_right h'] at h; exact lt_irrefl _ h

lemma ov_lt_one {a b : K} {c : ℕ} (h : ov a b c < 1) : (c : K) - 1 < a ∨ b < c := by
  by_contra h'
  rw [not_or, not_lt, not_lt] at h'
  rw [ov_eq_len, len_outer h'.1 (by linarith) h'.2] at h
  linarith

end Kuhn
