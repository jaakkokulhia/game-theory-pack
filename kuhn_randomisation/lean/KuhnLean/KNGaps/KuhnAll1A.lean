import KuhnLean.KNGaps.KuhnAllDefs

/-!
# Kuhn poker: the tools for the corollary on all optimal strategies for the bet 1

The section "All optimal strategies" of *Kuhn Poker with n Cards and Any Bet Size*, the parts of
the proofs of Lemma `lem:mixed` and Theorem `thm:all`(a) that Corollary `cor:all1` uses, for any
bet `β > 0` and any deck with a card strictly between `d₁` and `d₂` and a card above `d₂`
(`KuhnAll1.lean` proves the corollary).

* `sum_xo_bet`, `sum_xo_call`, `sum_xo_fold`: the partial sums of the probabilities of `x°_n`
  (`xo`).
* `zz_xo_low` to `ww_xo_high`: the signs of `z` and `w` against `x°_n`.
* `yn_bet`, `yn_call_low`, `yn_call_mid`, `yn_call_high`: the probabilities of `y_n` card by card.
* `bet_eq_yn`: if the lemma on `x°_n` holds and `x°_n` is optimal, every optimal strategy of the
  second player bets after a check as `y_n` does.
* `His`: the facts of Lemma `lem:his` about the best actions against `y_n` that are needed;
  `lemmaMixed_of`: with these facts, the lemma on `x°_n` holds; `optX_xo`: then `x°_n` is optimal.
* `moved`: `y_n` with some calling probability moved from the card `d₂` to the card `d₁ + 1`;
  `exists_moved`: such a strategy is optimal if the probability moved is small.
-/

namespace KNGaps.KuhnAll1

open Kuhn KNGaps.KuhnAll KNGaps.KuhnLemHis Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ## The partial sums of `x°_n` -/

section sums

omit [LinearOrder K] [IsStrictOrderedRing K]

lemma lo_eq_Ioc (f : ℕ → K) (c : ℕ) : lo f c = ∑ d ∈ Ioc 0 (c - 1), f d := by
  unfold lo
  refine sum_congr ?_ fun _ _ => rfl
  ext d; simp only [mem_Ico, mem_Ioc]; omega

lemma hi_eq_Ioc (f : ℕ → K) {c n : ℕ} (h : c ≤ n) :
    hi n f c = ∑ d ∈ Ioc 0 n, f d - ∑ d ∈ Ioc 0 c, f d := by
  unfold hi
  rw [← sum_Ioc_consecutive f (Nat.zero_le c) h]
  ring

end sums

variable [FloorRing K] {n : ℕ} {β : K}

section xosums

omit [IsStrictOrderedRing K]

/-- The sum of the betting probabilities of `x°_n` over the cards up to `m`. -/
lemma sum_xo_bet (h12 : dc1 n β ≤ dc2 n β) (m : ℕ) :
    ∑ c ∈ Ioc 0 m, (xo n β).bet c =
      ((min m (dc1 n β) : ℕ) : K) * rL n β + ((m - dc2 n β : ℕ) : K) * rH n β := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    simp only [xo]
    split_ifs with h1 h2
    · rw [show min (m + 1) (dc1 n β) = min m (dc1 n β) + 1 by omega,
        show m + 1 - dc2 n β = m - dc2 n β by omega]
      push_cast; ring
    · rw [show min (m + 1) (dc1 n β) = min m (dc1 n β) by omega,
        show m + 1 - dc2 n β = m - dc2 n β by omega]
      ring
    · rw [show min (m + 1) (dc1 n β) = min m (dc1 n β) by omega,
        show m + 1 - dc2 n β = m - dc2 n β + 1 by omega]
      push_cast; ring

/-- The sum of the probabilities of checking and calling of `x°_n` over the cards up to `m`. -/
lemma sum_xo_call (h12 : dc1 n β < dc2 n β) (m : ℕ) :
    ∑ c ∈ Ioc 0 m, (xo n β).call c =
      ((min m (dc2 n β - 1) - dc1 n β : ℕ) : K) * rM n β +
        ((min m (dc2 n β) - (dc2 n β - 1) : ℕ) : K) +
        ((m - dc2 n β : ℕ) : K) * (1 - rH n β) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    simp only [xo]
    split_ifs with h1 h2 h3
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β by omega,
        show min (m + 1) (dc2 n β) - (dc2 n β - 1) = min m (dc2 n β) - (dc2 n β - 1) by omega,
        show m + 1 - dc2 n β = m - dc2 n β by omega]
      ring
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β + 1 by omega,
        show min (m + 1) (dc2 n β) - (dc2 n β - 1) = min m (dc2 n β) - (dc2 n β - 1) by omega,
        show m + 1 - dc2 n β = m - dc2 n β by omega]
      push_cast; ring
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β by omega,
        show min (m + 1) (dc2 n β) - (dc2 n β - 1) = min m (dc2 n β) - (dc2 n β - 1) + 1 by omega,
        show m + 1 - dc2 n β = m - dc2 n β by omega]
      push_cast; ring
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β by omega,
        show min (m + 1) (dc2 n β) - (dc2 n β - 1) = min m (dc2 n β) - (dc2 n β - 1) by omega,
        show m + 1 - dc2 n β = m - dc2 n β + 1 by omega]
      push_cast; ring

/-- The sum of the probabilities of checking and folding of `x°_n` over the cards up to `m`. -/
lemma sum_xo_fold (h12 : dc1 n β < dc2 n β) (m : ℕ) :
    ∑ c ∈ Ioc 0 m, (xo n β).fold c =
      ((min m (dc1 n β) : ℕ) : K) * (1 - rL n β) +
        ((min m (dc2 n β - 1) - dc1 n β : ℕ) : K) * (1 - rM n β) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    simp only [xo]
    split_ifs with h1 h2
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β by omega,
        show min (m + 1) (dc1 n β) = min m (dc1 n β) + 1 by omega]
      push_cast; ring
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β + 1 by omega,
        show min (m + 1) (dc1 n β) = min m (dc1 n β) by omega]
      push_cast; ring
    · rw [show min (m + 1) (dc2 n β - 1) - dc1 n β = min m (dc2 n β - 1) - dc1 n β by omega,
        show min (m + 1) (dc1 n β) = min m (dc1 n β) by omega]
      ring

end xosums

/-! ## The signs of `z` and `w` against `x°_n` -/

section signs

/-- The identity that defines `r_L`: `(2 + β) d₁ r_L = β T r_H`. -/
lemma rL_mul (hβ : 0 < β) (hn : 1 ≤ n) :
    (2 + β) * dc1 n β * rL n β = β * ((n : K) - dc2 n β) * rH n β := by
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn
  have h1 : (0 : K) < dc1 n β := by
    have : 0 < dc1 n β := by unfold dc1; omega
    exact_mod_cast this
  rw [rL, TT, ← e1, ← e2]
  have : (2 + β) ≠ 0 := by positivity
  field_simp

/-- The identity that defines `r_M`: `2 (1 + β) M r_M = 2 M - β`. -/
lemma rM_mul (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) :
    2 * (1 + β) * ((dc2 n β : K) - dc1 n β - 1) * rM n β =
      2 * ((dc2 n β : K) - dc1 n β - 1) - β := by
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn
  have h1 : (0 : K) < (dc2 n β : K) - dc1 n β - 1 := by
    have : ((dc1 n β + 2 : ℕ) : K) ≤ dc2 n β := by exact_mod_cast h12
    push_cast at this
    linarith
  rw [rM, MM, ← e1, ← e2]
  have : (1 + β) ≠ 0 := by positivity
  field_simp

/-- The identity that defines `r_H`: `2 (1 + β) T (1 - r_H) = 2 M - β`. -/
lemma rH_mul (hβ : 0 < β) (hn : 1 ≤ n) (h2 : dc2 n β < n) :
    2 * (1 + β) * ((n : K) - dc2 n β) * (1 - rH n β) =
      2 * ((dc2 n β : K) - dc1 n β - 1) - β := by
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn
  have h1 : (0 : K) < (n : K) - dc2 n β := by
    have : (dc2 n β : K) < n := by exact_mod_cast h2
    linarith
  rw [rH, TT, MM, ← e1, ← e2]
  have : (1 + β) ≠ 0 := by positivity
  field_simp
  ring

/-- `T (1 - r_H) = M r_M`. -/
lemma rH_rM (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n) :
    ((n : K) - dc2 n β) * (1 - rH n β) = ((dc2 n β : K) - dc1 n β - 1) * rM n β := by
  have h1 := rM_mul hβ hn h12
  have h3 := rH_mul hβ hn h2
  have h4 : (0 : K) < 2 * (1 + β) := by positivity
  refine mul_left_cancel₀ h4.ne' ?_
  linear_combination h3 - h1

/-- `z > 0` against `x°_n` up to `d₁`. -/
lemma zz_xo_low (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hL : 0 < rL n β) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ dc1 n β) : 0 < zz n β (xo n β) d := by
  have k := rL_mul hβ hn
  rw [zz, hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_bet (by omega), sum_xo_bet (by omega),
    sum_xo_bet (by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_left (show d ≤ dc1 n β by omega), min_eq_left (show d - 1 ≤ dc1 n β by omega),
    show d - dc2 n β = 0 by omega, show d - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le,
    Nat.cast_sub hd1]
  push_cast
  have hdK : (d : K) ≤ dc1 n β := by exact_mod_cast hd
  have p1 : 0 ≤ β * ((dc1 n β : K) - d) * rL n β :=
    mul_nonneg (mul_nonneg hβ.le (by linarith)) hL.le
  have p2 : 0 < (2 + β) * ((dc1 n β : K) - d + 1) * rL n β :=
    mul_pos (mul_pos (by linarith) (by linarith)) hL
  linarith

/-- `z = 0` against `x°_n` from `d₁ + 1` to `d₂`. -/
lemma zz_xo_mid (hβ : 0 < β) (hn : 1 ≤ n) (h2 : dc2 n β < n) {d : ℕ} (hd1 : dc1 n β < d)
    (hd : d ≤ dc2 n β) : zz n β (xo n β) d = 0 := by
  have k := rL_mul hβ hn
  rw [zz, hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_bet (by omega), sum_xo_bet (by omega),
    sum_xo_bet (by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_right (show dc1 n β ≤ d by omega), min_eq_right (show dc1 n β ≤ d - 1 by omega),
    show d - dc2 n β = 0 by omega, show d - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le]
  push_cast
  linear_combination -k

/-- `z < 0` against `x°_n` above `d₂`. -/
lemma zz_xo_high (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hH : 0 < rH n β) {d : ℕ} (hd1 : dc2 n β < d) (hd : d ≤ n) : zz n β (xo n β) d < 0 := by
  have k := rL_mul hβ hn
  rw [zz, hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_bet (by omega), sum_xo_bet (by omega),
    sum_xo_bet (by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_right (show dc1 n β ≤ d by omega), min_eq_right (show dc1 n β ≤ d - 1 by omega),
    Nat.cast_sub h2.le, Nat.cast_sub hd1.le, show d - 1 - dc2 n β = d - (dc2 n β + 1) by omega,
    Nat.cast_sub (show dc2 n β + 1 ≤ d by omega)]
  push_cast
  have hdK : (dc2 n β : K) + 1 ≤ d := by exact_mod_cast hd1
  have p1 : 0 < β * ((d : K) - dc2 n β) * rH n β :=
    mul_pos (mul_pos hβ (by linarith)) hH
  have p2 : 0 ≤ (2 + β) * ((d : K) - dc2 n β - 1) * rH n β :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hH.le
  linarith

/-- `w < 0` against `x°_n` below `d₁`. -/
lemma ww_xo_low (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hL : rL n β < 1) {d : ℕ} (hd1 : 1 ≤ d) (hd : d < dc1 n β) : ww n β (xo n β) d < 0 := by
  have k1 := rM_mul hβ hn h12
  have k2 := rH_rM hβ hn h12 h2
  rw [ww, hi_eq_Ioc _ (by omega), hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_call (by omega),
    sum_xo_call (by omega), sum_xo_call (by omega), sum_xo_fold (by omega),
    sum_xo_fold (by omega), min_eq_right (show dc2 n β - 1 ≤ n by omega),
    min_eq_right (show dc2 n β ≤ n by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_left (show d ≤ dc2 n β - 1 by omega), min_eq_left (show d ≤ dc2 n β by omega),
    min_eq_left (show d ≤ dc1 n β by omega), min_eq_left (show d - 1 ≤ dc2 n β - 1 by omega),
    min_eq_left (show d - 1 ≤ dc2 n β by omega),
    show dc2 n β - 1 - dc1 n β = dc2 n β - (dc1 n β + 1) by omega,
    show dc2 n β - (dc2 n β - 1) = 1 by omega, show d - dc1 n β = 0 by omega,
    show d - (dc2 n β - 1) = 0 by omega, show d - dc2 n β = 0 by omega,
    show d - 1 - dc1 n β = 0 by omega, show d - 1 - (dc2 n β - 1) = 0 by omega,
    show d - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le,
    Nat.cast_sub (show dc1 n β + 1 ≤ dc2 n β by omega)]
  push_cast
  have hdK : (d : K) + 1 ≤ dc1 n β := by exact_mod_cast hd
  have p1 : 0 < ((dc1 n β : K) - d) * (1 - rL n β) := mul_pos (by linarith) (by linarith)
  have k3 : β * (((n : K) - dc2 n β) * (1 - rH n β)) =
    β * (((dc2 n β : K) - dc1 n β - 1) * rM n β) := by rw [k2]
  linarith

/-- `w(d₁) = 0` against `x°_n`. -/
lemma ww_xo_d1 (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n) :
    ww n β (xo n β) (dc1 n β) = 0 := by
  have k1 := rM_mul hβ hn h12
  have k2 := rH_rM hβ hn h12 h2
  have hd : 1 ≤ dc1 n β := by unfold dc1; omega
  rw [ww, hi_eq_Ioc _ (by omega), hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_call (by omega),
    sum_xo_call (by omega), sum_xo_call (by omega), sum_xo_fold (by omega),
    sum_xo_fold (by omega), min_eq_right (show dc2 n β - 1 ≤ n by omega),
    min_eq_right (show dc2 n β ≤ n by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_left (show dc1 n β ≤ dc2 n β - 1 by omega),
    min_eq_left (show dc1 n β ≤ dc2 n β by omega), min_self,
    min_eq_left (show dc1 n β - 1 ≤ dc2 n β - 1 by omega),
    min_eq_left (show dc1 n β - 1 ≤ dc2 n β by omega),
    show dc2 n β - 1 - dc1 n β = dc2 n β - (dc1 n β + 1) by omega,
    show dc2 n β - (dc2 n β - 1) = 1 by omega, show dc1 n β - dc1 n β = 0 by omega,
    show dc1 n β - (dc2 n β - 1) = 0 by omega, show dc1 n β - dc2 n β = 0 by omega,
    show dc1 n β - 1 - dc1 n β = 0 by omega, show dc1 n β - 1 - (dc2 n β - 1) = 0 by omega,
    show dc1 n β - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le,
    Nat.cast_sub (show dc1 n β + 1 ≤ dc2 n β by omega)]
  push_cast
  linear_combination β * k2 + k1

/-- `w > 0` against `x°_n` strictly between `d₁` and `d₂`. -/
lemma ww_xo_mid (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hM : 0 < rM n β) {d : ℕ} (hd1 : dc1 n β < d) (hd : d < dc2 n β) :
    0 < ww n β (xo n β) d := by
  have k1 := rM_mul hβ hn h12
  have k2 := rH_rM hβ hn h12 h2
  have hdK : (d : K) + 1 ≤ dc2 n β := by exact_mod_cast hd
  have hd1K : (dc1 n β : K) + 1 ≤ d := by exact_mod_cast hd1
  have hMK : (dc1 n β : K) + 2 ≤ dc2 n β := by exact_mod_cast h12
  have e : ww n β (xo n β) d =
      ((d : K) - dc1 n β) * (2 - (2 + 2 * β) * rM n β) + β * rM n β := by
    rw [ww, hi_eq_Ioc _ (by omega), hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_call (by omega),
      sum_xo_call (by omega), sum_xo_call (by omega), sum_xo_fold (by omega),
      sum_xo_fold (by omega), min_eq_right (show dc2 n β - 1 ≤ n by omega),
      min_eq_right (show dc2 n β ≤ n by omega), min_eq_right (show dc1 n β ≤ n by omega),
      min_eq_left (show d ≤ dc2 n β - 1 by omega), min_eq_left (show d ≤ dc2 n β by omega),
      min_eq_right (show dc1 n β ≤ d by omega), min_eq_left (show d - 1 ≤ dc2 n β - 1 by omega),
      min_eq_left (show d - 1 ≤ dc2 n β by omega),
      show dc2 n β - 1 - dc1 n β = dc2 n β - (dc1 n β + 1) by omega,
      show dc2 n β - (dc2 n β - 1) = 1 by omega,
      show d - (dc2 n β - 1) = 0 by omega, show d - dc2 n β = 0 by omega,
      show d - 1 - dc1 n β = d - (dc1 n β + 1) by omega,
      show d - 1 - (dc2 n β - 1) = 0 by omega,
      show d - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le, Nat.cast_sub hd1.le,
      Nat.cast_sub (show dc1 n β + 1 ≤ d by omega),
      Nat.cast_sub (show dc1 n β + 1 ≤ dc2 n β by omega)]
    push_cast
    linear_combination β * k2 + k1
  have hM0 : (0 : K) < (dc2 n β : K) - dc1 n β - 1 := by linarith
  have p : 0 < 2 - (2 + 2 * β) * rM n β := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos hM0.le hc
    linarith
  rw [e]
  have := mul_pos (by linarith : (0 : K) < (d : K) - dc1 n β) p
  have := mul_pos hβ hM
  linarith

/-- `w(d₂) = 0` against `x°_n`. -/
lemma ww_xo_d2 (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n) :
    ww n β (xo n β) (dc2 n β) = 0 := by
  have k2 := rH_rM hβ hn h12 h2
  rw [ww, hi_eq_Ioc _ (by omega), hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_call (by omega),
    sum_xo_call (by omega), sum_xo_call (by omega), sum_xo_fold (by omega),
    sum_xo_fold (by omega), min_eq_right (show dc2 n β - 1 ≤ n by omega),
    min_eq_right (show dc2 n β ≤ n by omega), min_eq_right (show dc1 n β ≤ n by omega),
    min_eq_right (show dc2 n β - 1 ≤ dc2 n β by omega), min_self,
    min_eq_right (show dc1 n β ≤ dc2 n β by omega), min_self,
    min_eq_left (show dc2 n β - 1 ≤ dc2 n β by omega),
    show dc2 n β - 1 - dc1 n β = dc2 n β - (dc1 n β + 1) by omega,
    show dc2 n β - (dc2 n β - 1) = 1 by omega, show dc2 n β - dc2 n β = 0 by omega,
    show dc2 n β - 1 - (dc2 n β - 1) = 0 by omega,
    show dc2 n β - 1 - dc2 n β = 0 by omega, Nat.cast_sub h2.le,
    Nat.cast_sub (show dc1 n β + 1 ≤ dc2 n β by omega)]
  push_cast
  linear_combination β * k2

/-- `w < 0` against `x°_n` above `d₂`. -/
lemma ww_xo_high (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hH : rH n β < 1) {d : ℕ} (hd1 : dc2 n β < d) (hd : d ≤ n) :
    ww n β (xo n β) d < 0 := by
  have k2 := rH_rM hβ hn h12 h2
  have hd1K : (dc2 n β : K) + 1 ≤ d := by exact_mod_cast hd1
  have e : ww n β (xo n β) d =
      β * (-1 - ((d : K) - dc2 n β) * (1 - rH n β) - ((d : K) - dc2 n β - 1) * (1 - rH n β)) := by
    rw [ww, hi_eq_Ioc _ (by omega), hi_eq_Ioc _ (by omega), lo_eq_Ioc, sum_xo_call (by omega),
      sum_xo_call (by omega), sum_xo_call (by omega), sum_xo_fold (by omega),
      sum_xo_fold (by omega), min_eq_right (show dc2 n β - 1 ≤ n by omega),
      min_eq_right (show dc2 n β ≤ n by omega), min_eq_right (show dc1 n β ≤ n by omega),
      min_eq_right (show dc2 n β - 1 ≤ d by omega), min_eq_right (show dc2 n β ≤ d by omega),
      min_eq_right (show dc1 n β ≤ d by omega), min_eq_right (show dc2 n β - 1 ≤ d - 1 by omega),
      min_eq_right (show dc2 n β ≤ d - 1 by omega),
      show dc2 n β - 1 - dc1 n β = dc2 n β - (dc1 n β + 1) by omega,
      show dc2 n β - (dc2 n β - 1) = 1 by omega,
      show d - 1 - dc2 n β = d - (dc2 n β + 1) by omega, Nat.cast_sub h2.le, Nat.cast_sub hd1.le,
      Nat.cast_sub (show dc2 n β + 1 ≤ d by omega),
      Nat.cast_sub (show dc1 n β + 1 ≤ dc2 n β by omega)]
    push_cast
    linear_combination β * k2
  rw [e]
  have p1 := mul_nonneg (by linarith : (0 : K) ≤ (d : K) - dc2 n β)
    (by linarith : (0 : K) ≤ 1 - rH n β)
  have p2 := mul_nonneg (by linarith : (0 : K) ≤ (d : K) - dc2 n β - 1)
    (by linarith : (0 : K) ≤ 1 - rH n β)
  exact mul_neg_of_pos_of_neg hβ (by linarith)

end signs

/-! ## The probabilities of `y_n` card by card -/

section yn

/-- Facts about `μ`, `ν` and the cards `d₁`, `d₂`. -/
lemma mu_nu_facts (hβ : 0 < β) (hn : 1 ≤ n) :
    0 ≤ mu n β ∧ 0 ≤ nu n β ∧ (2 + β) * mu n β = β * nu n β ∧ (1 + β) * nu n β = (n : K) - 1 ∧
      ((dc1 n β : ℕ) : K) = (⌊mu n β⌋₊ : K) + 1 ∧ ((dc2 n β : ℕ) : K) = (n : K) - ⌊nu n β⌋₊ ∧
      Int.fract (mu n β) = mu n β - ⌊mu n β⌋₊ ∧ Int.fract (nu n β) = nu n β - ⌊nu n β⌋₊ := by
  have hm : (0 : K) ≤ n - 1 := by
    have : (1 : K) ≤ n := by exact_mod_cast hn
    linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hμ0 : 0 ≤ mu n β := by unfold mu; positivity
  have hν0 : 0 ≤ nu n β := by unfold nu; positivity
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn
  refine ⟨hμ0, hν0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mu nu; field_simp
  · unfold nu; field_simp
  · rw [e1, d1, floor_cast hμ0]
  · rw [e2, d2, floor_cast hν0]
  · rw [← Int.self_sub_floor, floor_cast hμ0]
  · rw [← Int.self_sub_floor, floor_cast hν0]

/-- The betting probabilities of `y_n`: 1 below `d₁`, `φ` at `d₁`, 0 between `d₁` and `d₂`, `ψ` at
`d₂` and 1 above `d₂`. -/
lemma yn_bet (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β < dc2 n β) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ n) :
    (yn n β).bet d = if d < dc1 n β then 1 else if d = dc1 n β then Int.fract (mu n β) else
      if d < dc2 n β then 0 else if d = dc2 n β then Int.fract (nu n β) else 1 := by
  obtain ⟨hμ0, hν0, -, -, e1, e2, e3, e4⟩ := mu_nu_facts hβ hn
  have hX := Nat.floor_le hμ0
  have hX' := Nat.lt_floor_add_one (mu n β)
  have hY := Nat.floor_le hν0
  have hY' := Nat.lt_floor_add_one (nu n β)
  have c1 : (1 : K) ≤ d := by exact_mod_cast hd1
  have c2 : (d : K) ≤ n := by exact_mod_cast hd
  have hXn : (⌊mu n β⌋₊ : K) + 2 ≤ dc2 n β := by
    have : ((dc1 n β + 1 : ℕ) : K) ≤ dc2 n β := by exact_mod_cast h12
    push_cast at this; linarith
  change ov 0 (mu n β) d + ov ((n : K) - nu n β) n d = _
  rw [ov_eq_len, ov_eq_len]
  split_ifs with h1 h2 h3 h4
  · have k1 : (d : K) + 1 ≤ dc1 n β := by exact_mod_cast h1
    rw [len_outer (by linarith) (by linarith) (by linarith), len_left (by linarith)]
    ring
  · have k1 : (d : K) = dc1 n β := by rw [h2]
    rw [len_low (by linarith) (by linarith) (by linarith), len_left (by linarith), e3]
    linarith
  · have k1 : (dc1 n β : K) + 1 ≤ d := by
      have : dc1 n β + 1 ≤ d := by omega
      exact_mod_cast this
    have k2 : (d : K) + 1 ≤ dc2 n β := by exact_mod_cast h3
    rw [len_right (by linarith), len_left (by linarith)]
    ring
  · have k1 : (d : K) = dc2 n β := by rw [h4]
    rw [len_right (by linarith), len_high (by linarith) (by linarith) (by linarith), e4]
    linarith
  · have k1 : (dc2 n β : K) + 1 ≤ d := by
      have : dc2 n β + 1 ≤ d := by omega
      exact_mod_cast this
    rw [len_right (by linarith), len_outer (by linarith) (by linarith) (by linarith)]
    ring

/-- `y_n` folds with the cards up to `d₁`. -/
lemma yn_call_low (hβ : 0 < β) (hn : 1 ≤ n) {d : ℕ} (hd : d ≤ dc1 n β) :
    (yn n β).call d = 0 := by
  obtain ⟨hμ0, hν0, f1, f2, e1, e2, e3, e4⟩ := mu_nu_facts hβ hn
  have hX := Nat.floor_le hμ0
  have hdK : (d : K) ≤ dc1 n β := by exact_mod_cast hd
  have hla : lam n β = mu n β + nu n β := by unfold lam mu nu; field_simp; ring
  have := mul_nonneg hβ.le hμ0
  change ov ((n : K) - lam n β) n d = 0
  rw [ov_eq_len, len_left]
  linarith

/-- `y_n` calls with the cards above `d₂`. -/
lemma yn_call_high (hβ : 0 < β) (hn : 1 ≤ n) {d : ℕ} (hd1 : dc2 n β < d) (hd : d ≤ n) :
    (yn n β).call d = 1 := by
  obtain ⟨hμ0, hν0, f1, f2, e1, e2, e3, e4⟩ := mu_nu_facts hβ hn
  have hY := Nat.floor_le hν0
  have hdK : (dc2 n β : K) + 1 ≤ d := by exact_mod_cast hd1
  have hdn : (d : K) ≤ n := by exact_mod_cast hd
  have hla : lam n β = mu n β + nu n β := by unfold lam mu nu; field_simp; ring
  change ov ((n : K) - lam n β) n d = 1
  rw [ov_eq_len, len_outer (by linarith) (by linarith) hdn]
  ring

/-- `y_n` calls with the card `d₂` with a positive probability, and folds with the card `d₁ + 1`
with a positive probability. -/
lemma yn_call_mid (hβ : 0 < β) (hn : 2 ≤ n) :
    0 < (yn n β).call (dc2 n β) ∧ (yn n β).call (dc1 n β + 1) < 1 := by
  obtain ⟨hμ0, hν0, f1, f2, e1, e2, e3, e4⟩ := mu_nu_facts hβ (show 1 ≤ n by omega)
  have hX := Nat.floor_le hμ0
  have hY := Nat.floor_le hν0
  have hm : (0 : K) < n - 1 := by
    have : (2 : K) ≤ n := by exact_mod_cast hn
    linarith
  have hμ : 0 < mu n β := by unfold mu; positivity
  have hla : lam n β = mu n β + nu n β := by unfold lam mu nu; field_simp; ring
  have hβμ := mul_pos hβ hμ
  have hY0 : (0 : K) ≤ ⌊nu n β⌋₊ := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · change 0 < ov ((n : K) - lam n β) n (dc2 n β)
    exact ov_pos_of (by linarith) (by linarith) (by linarith)
  · change ov ((n : K) - lam n β) n (dc1 n β + 1) < 1
    unfold ov
    rw [max_lt_iff]
    refine ⟨one_pos, ?_⟩
    have k1 := min_le_left (((dc1 n β + 1 : ℕ) : K)) (n : K)
    have k2 := le_max_right (((dc1 n β + 1 : ℕ) : K) - 1) ((n : K) - lam n β)
    push_cast at k1 k2 ⊢
    linarith

end yn

/-! ## The second player's bets after a check -/

/-- The part of the proof of Theorem `thm:all`(a) that ends with `η₁ = φ` and `η₂ = ψ`: if the
lemma on `x°_n` holds, `x°_n` is optimal and there are cards strictly between `d₁` and `d₂` and
above `d₂`, then every optimal strategy of the second player bets after a check as `y_n` does.

Against `x°_n`, an optimal strategy bets with every card below `d₁` and above `d₂` and checks with
every card between, by the signs of `w`, and folds with card `1` and calls with card `n`, by the
signs of `z`. As `x°_n` must be indifferent between its two actions at the cards `1`, `d₁ + 1` and
`n`, the calls amount to `λ`, the bets to the same number, and `(2+β)(⌊μ⌋ + η₁) = β(⌊ν⌋ + η₂)`. -/
theorem bet_eq_yn (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hM : LemmaMixed n β) (hxo : OptX n β (xo n β)) {y : Second K} (hy : OptY n β y) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d ≤ n) : y.bet d = (yn n β).bet d := by
  obtain ⟨⟨hL0, hLH, hH1, hM0, hM1⟩, hx, -, -, hz1, -, hz3, hw1, hw2, hw3, -, -⟩ := hM
  obtain ⟨hs, hr⟩ := support_of_value hx hy.1 hxo.2 hy.2
  obtain ⟨hμ0, hν0, f1, f2, e1, e2, e3, e4⟩ := mu_nu_facts hβ hn
  have ha1 : 1 ≤ dc1 n β := by unfold dc1; omega
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  -- what `y` must do against `x°_n`
  have b1 : ∀ d, 1 ≤ d → d < dc1 n β → y.bet d = 1 := fun d h1 h2 => by
    have hd := mem d h1 (by omega)
    exact le_antisymm (hy.1 d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hr d hd).2.2.2 h') (not_le.2 (hw1 d h1 h2)))
  have b0 : ∀ d, dc1 n β < d → d < dc2 n β → y.bet d = 0 := fun d h1 h2 => by
    have hd := mem d (by omega) (by omega)
    exact le_antisymm (not_lt.1 fun h' => absurd ((hr d hd).2.2.1 h')
      (not_le.2 (hw2 d h1 h2))) (hy.1 d hd).2.2.1
  have b2 : ∀ d, dc2 n β < d → d ≤ n → y.bet d = 1 := fun d h1 h2 => by
    have hd := mem d (by omega) h2
    exact le_antisymm (hy.1 d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hr d hd).2.2.2 h') (not_le.2 (hw3 d h1 h2)))
  have g1 : y.call 1 = 0 := by
    have hd := mem 1 le_rfl hn
    exact le_antisymm (not_lt.1 fun h' => absurd ((hr 1 hd).1 h')
      (not_le.2 (hz1 1 le_rfl ha1))) (hy.1 1 hd).1
  have gn : y.call n = 1 := by
    have hd := mem n hn le_rfl
    exact le_antisymm (hy.1 n hd).2.1 (not_lt.1 fun h' =>
      absurd ((hr n hd).2.1 h') (not_le.2 (hz3 n h2 le_rfl)))
  -- the sums of the bets of `y`
  have l0 : lo y.bet (dc1 n β) = (dc1 n β : K) - 1 := by
    unfold lo
    rw [sum_Ico_const (a := 1) (b := dc1 n β) (v := 1) fun d h1 h2 => b1 d h1 h2,
      Nat.cast_sub ha1]
    simp
  have l1 : lo y.bet (dc1 n β + 1) = (dc1 n β : K) - 1 + y.bet (dc1 n β) := by
    rw [lo_succ _ ha1, l0]
  have l2 : lo y.bet (dc2 n β) = (dc1 n β : K) - 1 + y.bet (dc1 n β) := by
    unfold lo
    rw [← sum_Ico_consecutive _ (show 1 ≤ dc1 n β + 1 by omega)
        (show dc1 n β + 1 ≤ dc2 n β by omega),
      sum_Ico_const (a := dc1 n β + 1) (b := dc2 n β) (v := 0)
        fun d h1 h2 => b0 d (by omega) h2]
    rw [show ∑ d ∈ Ico 1 (dc1 n β + 1), y.bet d = lo y.bet (dc1 n β + 1) from rfl, l1]
    simp
  have h3 : hi n y.bet (dc2 n β) = (n : K) - dc2 n β := by
    unfold hi
    rw [sum_Ioc_const (a := dc2 n β) (b := n) (v := 1) fun d h1 h2 => b2 d h1 h2,
      Nat.cast_sub h2.le]
    simp
  have hτ : ∑ d ∈ Icc 1 n, y.bet d =
      (dc1 n β : K) - 1 + y.bet (dc1 n β) + y.bet (dc2 n β) + ((n : K) - dc2 n β) := by
    rw [sum_split3 _ (show 1 ≤ dc2 n β by omega) h2.le, l2, h3]
  have h1 : hi n y.bet (dc1 n β + 1) = y.bet (dc2 n β) + ((n : K) - dc2 n β) := by
    have := sum_split3 y.bet (show 1 ≤ dc1 n β + 1 by omega) (show dc1 n β + 1 ≤ n by omega)
    rw [hτ, l1, b0 (dc1 n β + 1) (by omega) (by omega)] at this
    linarith
  have ln : lo y.bet n =
      (dc1 n β : K) - 1 + y.bet (dc1 n β) + y.bet (dc2 n β) + ((n : K) - dc2 n β) - 1 := by
    have := sum_split3 y.bet hn le_rfl
    rw [hτ, hi_self, b2 n h2 le_rfl] at this
    linarith
  -- the sums of the calls of `y`
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ d ∈ Icc 1 n, y.call d := ⟨_, rfl⟩
  have hc1 : hi n y.call 1 = C := by
    have := sum_split3 y.call le_rfl hn
    rw [← hC, lo_one, g1] at this
    linarith
  have lcn : lo y.call n = C - 1 := by
    have := sum_split3 y.call hn le_rfl
    rw [← hC, hi_self, gn] at this
    linarith
  -- `x°_n` is indifferent between its two actions at the cards `1`, `d₁ + 1` and `n`
  have aB1 : 0 < (xo n β).bet 1 := by simp only [xo]; rw [ite_eq_left ha1]; exact hL0
  have aF1 : 0 < (xo n β).fold 1 := by
    simp only [xo]; rw [ite_eq_left ha1]; linarith
  have aKm : 0 < (xo n β).call (dc1 n β + 1) := by
    simp only [xo]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact hM0
  have aFm : 0 < (xo n β).fold (dc1 n β + 1) := by
    simp only [xo]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; linarith
  have aBn : 0 < (xo n β).bet n := by
    simp only [xo]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
  have aKn : 0 < (xo n β).call n := by
    simp only [xo]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith
  have le1 : ∀ c, WB n β y c ≤ Mx n β y c := fun c => le_max_left _ _
  have le2 : ∀ c, WK n β y c ≤ Mx n β y c := fun c => (le_max_left _ _).trans (le_max_right _ _)
  have le3 : ∀ c, WF n β y c ≤ Mx n β y c := fun c => (le_max_right _ _).trans (le_max_right _ _)
  have m1 := mem 1 le_rfl hn
  have mm := mem (dc1 n β + 1) (by omega) (by omega)
  have mn := mem n hn le_rfl
  have q1 : WB n β y 1 = WF n β y 1 :=
    le_antisymm ((le1 1).trans ((hs 1 m1).2.2 aF1)) ((le3 1).trans ((hs 1 m1).1 aB1))
  have q2 : WK n β y (dc1 n β + 1) = WF n β y (dc1 n β + 1) :=
    le_antisymm ((le2 _).trans ((hs _ mm).2.2 aFm)) ((le3 _).trans ((hs _ mm).2.1 aKm))
  have q3 : WB n β y n = WK n β y n :=
    le_antisymm ((le1 n).trans ((hs n mn).2.1 aKn)) ((le2 n).trans ((hs n mn).1 aBn))
  rw [WB, WF, lo_one, lo_one, hc1] at q1
  have u2 := WK_sub_WF n β y (dc1 n β + 1)
  rw [q2, l1, h1] at u2
  rw [WB, WK, lcn, ln, hi_self, hi_self] at q3
  push_cast at q1
  -- the three equations give `η₁ = φ` and `η₂ = ψ`
  have hCτ : C = (dc1 n β : K) - 1 + y.bet (dc1 n β) + y.bet (dc2 n β) + ((n : K) - dc2 n β) := by
    have : β * (C - ((dc1 n β : K) - 1 + y.bet (dc1 n β) + y.bet (dc2 n β) +
        ((n : K) - dc2 n β))) = 0 := by linear_combination q3
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hβ.ne'
    · linarith
  have k1 : (2 + 2 * β) * (y.bet (dc2 n β) + ((n : K) - dc2 n β) - nu n β) = 0 := by
    linear_combination -q1 - (2 + β) * hCτ + u2 - 2 * f2
  have v2 : y.bet (dc2 n β) = Int.fract (nu n β) := by
    rcases mul_eq_zero.1 k1 with h' | h'
    · linarith
    · rw [e4]; linarith
  have v1 : y.bet (dc1 n β) = Int.fract (mu n β) := by
    have : (2 + β) * ((dc1 n β : K) - 1 + y.bet (dc1 n β) - mu n β) = 0 := by
      rw [v2, e4, e2] at u2
      linear_combination -u2 - f1
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · rw [e3]; linarith
  rw [yn_bet hβ hn (by omega) hd1 hd]
  split_ifs with t1 t2 t3 t4
  · exact b1 d hd1 t1
  · rw [t2, v1]
  · exact b0 d (by omega) t3
  · rw [t4, v2]
  · exact b2 d (by omega) hd

/-! ## `x°_n` and `y_n` are best replies to each other -/

/-- The part of Lemma `lem:his` that the following arguments use: the best actions against `y_n`. -/
structure His (n : ℕ) (β : K) : Prop where
  low : ∀ c, 1 ≤ c → c ≤ dc1 n β →
    WB n β (yn n β) c = WF n β (yn n β) c ∧ WK n β (yn n β) c ≤ WF n β (yn n β) c
  mid : ∀ c, dc1 n β < c → c < dc2 n β →
    WK n β (yn n β) c = WF n β (yn n β) c ∧ WB n β (yn n β) c < WF n β (yn n β) c
  atd2 : WF n β (yn n β) (dc2 n β) ≤ WK n β (yn n β) (dc2 n β) ∧
    WB n β (yn n β) (dc2 n β) < WK n β (yn n β) (dc2 n β)
  high : ∀ c, dc2 n β < c → c ≤ n →
    WB n β (yn n β) c = WK n β (yn n β) c ∧ WF n β (yn n β) c ≤ WK n β (yn n β) c

/-- For `μ ≥ 1`, `His` is Lemma `lem:his`. -/
lemma his_of_mu (hβ : 0 < β) (hμ : 1 ≤ mu n β) : His n β := by
  obtain ⟨-, -, -, -, -, a1, a2, a3, b1, c1, c2, d1⟩ := lemma_his hβ hμ
  refine ⟨fun c h1 h2 => ⟨?_, ?_⟩, b1, ⟨?_, c2⟩,
    fun c h1 h2 => ⟨(d1 c h1 h2).1, (d1 c h1 h2).2.le⟩⟩
  · rw [(a1 c h1 h2).1, (a1 c h1 h2).2]
  · rcases h2.lt_or_eq with h | h
    · exact (a2 c h1 h).le
    · rw [h]
      have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) (Int.fract_nonneg (mu n β))
      linarith
  · have := mul_nonneg hβ.le (Int.fract_nonneg (nu n β))
    linarith

/-- `x°_n` is a strategy if its probabilities lie between 0 and 1. -/
lemma xo_isFirst (hr : 0 < rL n β ∧ rL n β < rH n β ∧ rH n β < 1 ∧ 0 < rM n β ∧ rM n β < 1) :
    IsFirst n (xo n β) := by
  obtain ⟨hL0, hLH, hH1, hM0, hM1⟩ := hr
  intro c _
  simp only [xo]
  split_ifs with h1 h2 h3 h4 <;>
    first | omega | (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | positivity | linarith)

omit [IsStrictOrderedRing K] in
/-- Against `y_n`, every action that `x°_n` takes is best at its card. -/
lemma xo_support (h : His n β) : ∀ c ∈ Icc 1 n,
    (0 < (xo n β).bet c → Mx n β (yn n β) c ≤ WB n β (yn n β) c) ∧
      (0 < (xo n β).call c → Mx n β (yn n β) c ≤ WK n β (yn n β) c) ∧
      (0 < (xo n β).fold c → Mx n β (yn n β) c ≤ WF n β (yn n β) c) := by
  intro c hc
  obtain ⟨c1, c2⟩ := mem_Icc.1 hc
  unfold Mx
  by_cases h1 : c ≤ dc1 n β
  · obtain ⟨k1, k2⟩ := h.low c c1 h1
    refine ⟨fun _ => ?_, fun h' => ?_, fun _ => ?_⟩
    · exact max_le le_rfl (max_le (k2.trans k1.symm.le) k1.symm.le)
    · simp only [xo] at h'
      rw [ite_eq_left h1] at h'
      exact absurd h' (lt_irrefl 0)
    · exact max_le k1.le (max_le k2 le_rfl)
  · by_cases h2 : c < dc2 n β
    · obtain ⟨k1, k2⟩ := h.mid c (by omega) h2
      refine ⟨fun h' => ?_, fun _ => ?_, fun _ => ?_⟩
      · simp only [xo] at h'
        rw [ite_eq_right h1, ite_eq_left h2.le] at h'
        exact absurd h' (lt_irrefl 0)
      · exact max_le (k2.le.trans k1.symm.le) (max_le le_rfl k1.symm.le)
      · exact max_le k2.le (max_le k1.le le_rfl)
    · by_cases h3 : c = dc2 n β
      · obtain ⟨k1, k2⟩ := h.atd2
        rw [← h3] at k1 k2
        refine ⟨fun h' => ?_, fun _ => ?_, fun h' => ?_⟩
        · simp only [xo] at h'
          rw [ite_eq_right h1, ite_eq_left h3.le] at h'
          exact absurd h' (lt_irrefl 0)
        · exact max_le k2.le (max_le le_rfl k1)
        · simp only [xo] at h'
          rw [ite_eq_right h1, ite_eq_right h2] at h'
          exact absurd h' (lt_irrefl 0)
      · obtain ⟨k1, k2⟩ := h.high c (by omega) c2
        refine ⟨fun _ => ?_, fun _ => ?_, fun h' => ?_⟩
        · exact max_le le_rfl (max_le k1.symm.le (k2.trans k1.symm.le))
        · exact max_le k1.le (max_le le_rfl k2)
        · simp only [xo] at h'
          rw [ite_eq_right h1, ite_eq_right h2] at h'
          exact absurd h' (lt_irrefl 0)

/-- Against `x°_n`, every action that `y_n` takes is best at its card. -/
lemma yn_support (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hr : 0 < rL n β ∧ rL n β < rH n β ∧ rH n β < 1 ∧ 0 < rM n β ∧ rM n β < 1) :
    ∀ d ∈ Icc 1 n, (0 < (yn n β).call d → zz n β (xo n β) d ≤ 0) ∧
      ((yn n β).call d < 1 → 0 ≤ zz n β (xo n β) d) ∧
      (0 < (yn n β).bet d → ww n β (xo n β) d ≤ 0) ∧
      ((yn n β).bet d < 1 → 0 ≤ ww n β (xo n β) d) := by
  obtain ⟨hL0, hLH, hH1, hM0, hM1⟩ := hr
  intro d hd
  obtain ⟨d1, d2⟩ := mem_Icc.1 hd
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases k1 : d ≤ dc1 n β
    · rw [yn_call_low hβ hn k1] at h
      exact absurd h (lt_irrefl 0)
    · by_cases k2 : d ≤ dc2 n β
      · exact (zz_xo_mid hβ hn h2 (by omega) k2).le
      · exact (zz_xo_high hβ hn h12 h2 (by linarith) (by omega) d2).le
  · by_cases k1 : d ≤ dc1 n β
    · exact (zz_xo_low hβ hn h12 h2 hL0 d1 k1).le
    · by_cases k2 : d ≤ dc2 n β
      · exact (zz_xo_mid hβ hn h2 (by omega) k2).ge
      · rw [yn_call_high hβ hn (by omega) d2] at h
        exact absurd h (lt_irrefl 1)
  · rw [yn_bet hβ hn (by omega) d1 d2] at h
    split_ifs at h with t1 t2 t3 t4
    · exact (ww_xo_low hβ hn h12 h2 (by linarith) d1 t1).le
    · rw [t2]; exact (ww_xo_d1 hβ hn h12 h2).le
    · exact absurd h (lt_irrefl 0)
    · rw [t4]; exact (ww_xo_d2 hβ hn h12 h2).le
    · exact (ww_xo_high hβ hn h12 h2 hH1 (by omega) d2).le
  · rw [yn_bet hβ hn (by omega) d1 d2] at h
    split_ifs at h with t1 t2 t3 t4
    · exact absurd h (lt_irrefl 1)
    · rw [t2]; exact (ww_xo_d1 hβ hn h12 h2).ge
    · exact (ww_xo_mid hβ hn h12 h2 hM0 (by omega) t3).le
    · rw [t4]; exact (ww_xo_d2 hβ hn h12 h2).ge
    · exact absurd h (lt_irrefl 1)

/-- The lemma on `x°_n` (`lem:mixed`) for one deck and one bet, from the facts `His` of Lemma
`lem:his`, if the probabilities of `x°_n` lie strictly between 0 and 1 and there are cards
strictly between `d₁` and `d₂` and above `d₂`. -/
theorem lemmaMixed_of (hβ : 0 < β) (hn : 1 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β < n)
    (hr : 0 < rL n β ∧ rL n β < rH n β ∧ rH n β < 1 ∧ 0 < rM n β ∧ rM n β < 1) (h : His n β) :
    LemmaMixed n β := by
  have hx := xo_isFirst (n := n) hr
  obtain ⟨s1, s2⟩ := saddle hx (yn_isSecond hβ hn) (xo_support h)
    (yn_support hβ hn h12 h2 hr)
  obtain ⟨hL0, hLH, hH1, hM0, hM1⟩ := id hr
  exact ⟨hr, hx, s1, s2, fun d h3 h4 => zz_xo_low hβ hn h12 h2 hL0 h3 h4,
    fun d h3 h4 => zz_xo_mid hβ hn h2 h3 h4,
    fun d h3 h4 => zz_xo_high hβ hn h12 h2 (by linarith) h3 h4,
    fun d h3 h4 => ww_xo_low hβ hn h12 h2 (by linarith) h3 h4,
    fun d h3 h4 => ww_xo_mid hβ hn h12 h2 hM0 h3 h4,
    fun d h3 h4 => ww_xo_high hβ hn h12 h2 hH1 h3 h4, ww_xo_d1 hβ hn h12 h2,
    ww_xo_d2 hβ hn h12 h2⟩

/-- If the lemma on `x°_n` holds and the first player has an optimal strategy, `x°_n` is optimal. -/
theorem optX_xo (hβ : 0 < β) (hn : 1 ≤ n) (hM : LemmaMixed n β) (hx : ∃ x, OptX n β x) :
    OptX n β (xo n β) := by
  obtain ⟨-, h1, h2, h3, -⟩ := hM
  obtain ⟨x, hx1, hx2⟩ := hx
  have hy := yn_isSecond (n := n) hβ hn
  exact ⟨h1, fun y hy' => (hx2 _ hy).trans ((h2 x hx1).trans (h3 y hy'))⟩

/-! ## A second optimal strategy of the second player -/

/-- `y_n` with the calling probability `t` moved from the card `d₂` to the card `d₁ + 1`. -/
def moved (n : ℕ) (β t : K) : Second K where
  call d := (yn n β).call d + (if d = dc1 n β + 1 then t else 0) -
    (if d = dc2 n β then t else 0)
  bet := (yn n β).bet

omit [IsStrictOrderedRing K] in
lemma moved_lo (t : K) (c : ℕ) : lo (moved n β t).call c = lo (yn n β).call c +
    (if dc1 n β + 1 ∈ Ico 1 c then t else 0) - (if dc2 n β ∈ Ico 1 c then t else 0) := by
  unfold lo moved
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq']

omit [IsStrictOrderedRing K] in
lemma moved_hi (t : K) (c : ℕ) : hi n (moved n β t).call c = hi n (yn n β).call c +
    (if dc1 n β + 1 ∈ Ioc c n then t else 0) - (if dc2 n β ∈ Ioc c n then t else 0) := by
  unfold hi moved
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq']

/-- The move changes `W_B` only at the cards from `d₁ + 1` to `d₂`, and by at most `(2 + 2β) t`
there. -/
lemma moved_WB (hβ : 0 < β) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β ≤ n) {t : K} (ht : 0 ≤ t)
    {c : ℕ} (hc1 : 1 ≤ c) :
    WB n β (moved n β t) c ≤ WB n β (yn n β) c +
      (if dc1 n β < c ∧ c ≤ dc2 n β then (2 + 2 * β) * t else 0) := by
  have hβt := mul_nonneg hβ.le ht
  have ha : 1 ≤ dc1 n β := by unfold dc1; omega
  rw [WB, WB, moved_lo, moved_hi]
  simp only [mem_Ico, mem_Ioc]
  split_ifs <;> first | omega | linarith

/-- The moved strategy is as good as `y_n` if the probability moved is so small that betting does
not become better than checking at any card from `d₁ + 1` to `d₂`. -/
lemma moved_optY (hβ : 0 < β) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β ≤ n)
    (hy : OptY n β (yn n β)) {t : K} (ht : 0 ≤ t) (t1 : t ≤ (yn n β).call (dc2 n β))
    (t2 : t ≤ 1 - (yn n β).call (dc1 n β + 1))
    (t3 : ∀ c ∈ Ioc (dc1 n β) (dc2 n β), WB n β (yn n β) c + (2 + 2 * β) * t ≤
      max (WK n β (yn n β) c) (WF n β (yn n β) c)) :
    OptY n β (moved n β t) := by
  have hs : IsSecond n (moved n β t) := by
    intro d hd
    obtain ⟨q1, q2, q3, q4⟩ := hy.1 d hd
    refine ⟨?_, ?_, q3, q4⟩
    · simp only [moved]
      split_ifs with s1 s2 s2
      · omega
      · linarith
      · rw [s2]; linarith
      · linarith
    · simp only [moved]
      split_ifs with s1 s2 s2
      · omega
      · rw [s1]; linarith
      · linarith
      · linarith
  refine ⟨hs, fun x hx => ?_⟩
  have hle : ∀ c ∈ Icc 1 n, Mx n β (moved n β t) c ≤ Mx n β (yn n β) c := by
    intro c hc
    obtain ⟨c1, c2⟩ := mem_Icc.1 hc
    have k := moved_WB (n := n) hβ h12 h2 ht c1
    have eK : WK n β (moved n β t) c = WK n β (yn n β) c := rfl
    have eF : WF n β (moved n β t) c = WF n β (yn n β) c := rfl
    unfold Mx
    rw [eK, eF]
    refine max_le ?_ (le_max_right _ _)
    split_ifs at k with s
    · exact (k.trans (t3 c (mem_Ioc.2 s))).trans (le_max_right _ _)
    · rw [add_zero] at k
      exact k.trans (le_max_left _ _)
  calc payoff n β x (moved n β t) ≤ ∑ c ∈ Icc 1 n, Mx n β (moved n β t) c := payoff_le_Mx _ hx
    _ ≤ ∑ c ∈ Icc 1 n, Mx n β (yn n β) c := sum_le_sum hle
    _ = payoff n β (bestX n β (yn n β)) (yn n β) := (payoff_bestX _).symm
    _ ≤ valueSum n β := hy.2 _ (bestX_isFirst _)

/-- A second optimal strategy: if `y_n` is optimal, some calling probability can be moved from the
card `d₂` to the card `d₁ + 1`. -/
theorem exists_moved (hβ : 0 < β) (hn : 2 ≤ n) (h12 : dc1 n β + 2 ≤ dc2 n β) (h2 : dc2 n β ≤ n)
    (h : His n β) (hy : OptY n β (yn n β)) : ∃ t, 0 < t ∧ OptY n β (moved n β t) := by
  obtain ⟨p1, p2⟩ := yn_call_mid hβ hn
  set f : ℕ → K := fun c => max (WK n β (yn n β) c) (WF n β (yn n β) c) - WB n β (yn n β) c
    with hf
  have hpos : ∀ c ∈ Ioc (dc1 n β) (dc2 n β), 0 < f c := by
    intro c hc
    obtain ⟨c1, c2⟩ := mem_Ioc.1 hc
    rw [hf]
    simp only [sub_pos]
    rcases c2.lt_or_eq with c3 | c3
    · exact lt_of_lt_of_le (h.mid c c1 c3).2 (le_max_right _ _)
    · rw [c3]; exact lt_of_lt_of_le h.atd2.2 (le_max_left _ _)
  obtain ⟨c0, hc0, hmin⟩ := (Ioc (dc1 n β) (dc2 n β)).exists_min_image f
    ⟨dc2 n β, mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  have hβ2 : (0 : K) < 2 + 2 * β := by linarith
  refine ⟨min (f c0 / (2 + 2 * β)) (min ((yn n β).call (dc2 n β))
    (1 - (yn n β).call (dc1 n β + 1))), ?_, ?_⟩
  · exact lt_min (div_pos (hpos c0 hc0) hβ2) (lt_min p1 (by linarith))
  · refine moved_optY hβ h12 h2 hy ?_ ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) fun c hc => ?_
    · exact le_min (div_pos (hpos c0 hc0) hβ2).le (le_min p1.le (by linarith))
    · have k1 := min_le_left (f c0 / (2 + 2 * β)) (min ((yn n β).call (dc2 n β))
        (1 - (yn n β).call (dc1 n β + 1)))
      rw [le_div_iff₀ hβ2] at k1
      have k2 := hmin c hc
      have k3 : f c = max (WK n β (yn n β) c) (WF n β (yn n β) c) - WB n β (yn n β) c := rfl
      linarith

end KNGaps.KuhnAll1
