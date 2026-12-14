import KuhnLean.KNGaps.KuhnAllDefs

/-!
# Kuhn poker with `n` cards and any bet: Lemma `lem:mixed`

The paper *Kuhn Poker with n Cards and Any Bet Size*, section "All optimal strategies", Lemma
`lem:mixed`: let `n ≥ n₁(β)` and `M = d₂ - d₁ - 1`, `T = n - d₂`,

  `r_M = (2M - β)/(2(1+β)M)`, `r_H = 1 - (2M - β)/(2(1+β)T)`, `r_L = βT r_H/((2+β)d₁)`.

Then `0 < r_L < r_H < 1` and `0 < r_M < 1`.  The strategy `x°_n` (`xo`) bets with probability `r_L`
and otherwise checks and folds with each card up to `d₁`; checks and calls with probability `r_M`
and otherwise checks and folds between `d₁` and `d₂`; checks and calls with `d₂`; and bets with
probability `r_H` and otherwise checks and calls above `d₂`.  `x°_n` and `y_n` are best replies to
each other, and against `x°_n`: `z > 0` up to `d₁`, `z = 0` from `d₁ + 1` to `d₂` and `z < 0` above
`d₂`; `w < 0` below `d₁` and above `d₂`, `w > 0` between them and `w(d₁) = w(d₂) = 0`.

* `lemma_mixed`: the lemma (the statement `LemmaMixed` of `KuhnAllDefs`), in every ordered field
  with a floor function.

The proof follows the paper.  `MixedAux.bounds_of_HH` has the inequalities `β < 2M`,
`2M - β < 2(1+β)T` and `βT < (2+β)d₁`, which give the bounds on the three probabilities
(`MixedAux.xo_ok`); the probabilities are constant on four blocks of cards (`MixedAux.pw`), so that
the sums in `z` and `w` are explicit, and the signs are `MixedAux.z_low` to `MixedAux.w_high`.  The
best replies follow from `KuhnLemHis.lemma_his` and the signs by `Kuhn.saddle`.
-/

namespace KNGaps.KuhnAll

open Kuhn KNGaps.KuhnLemHis Finset

namespace MixedAux

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The function on the cards that is `p` up to `A`, `q` strictly between `A` and `B`, `r` at `B`,
and `s` above `B`. -/
def pw (A B : ℕ) (p q r s : K) (c : ℕ) : K :=
  if c ≤ A then p else if c < B then q else if c = B then r else s

section pw

variable {n A B d : ℕ} {p q r s : K}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma pw_low (h : d ≤ A) : pw A B p q r s d = p := by
  rw [pw, ite_eq_left h]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma pw_mid (h1 : A < d) (h2 : d < B) : pw A B p q r s d = q := by
  rw [pw, ite_eq_right (by omega), ite_eq_left h2]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma pw_at (h : A < B) : pw A B p q r s B = r := by
  rw [pw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma pw_high (h1 : A < B) (h2 : B < d) : pw A B p q r s d = s := by
  rw [pw, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [LinearOrder K] [IsStrictOrderedRing K]

lemma lo_pw_low (hd1 : 1 ≤ d) (hd : d ≤ A + 1) : lo (pw A B p q r s) d = ((d : K) - 1) * p := by
  unfold lo
  rw [sum_Ico_const (a := 1) (b := d) (v := p) fun c _ h2 => pw_low (by omega), Nat.cast_sub hd1]
  simp

lemma lo_pw_mid (hd : A < d) (hdB : d ≤ B) :
    lo (pw A B p q r s) d = A * p + ((d : K) - 1 - A) * q := by
  have e := lo_pw_low (A := A) (B := B) (p := p) (q := q) (r := r) (s := s) (d := A + 1)
    (by omega) le_rfl
  unfold lo at e ⊢
  rw [← sum_Ico_consecutive _ (show 1 ≤ A + 1 by omega) (show A + 1 ≤ d by omega), e,
    sum_Ico_const (a := A + 1) (b := d) (v := q) fun c h1 h2 => pw_mid (by omega) (by omega),
    Nat.cast_sub (show A + 1 ≤ d by omega)]
  push_cast
  ring

lemma lo_pw_high (hAB : A < B) (hd : B < d) :
    lo (pw A B p q r s) d = A * p + ((B : K) - 1 - A) * q + r + ((d : K) - 1 - B) * s := by
  have e : lo (pw A B p q r s) (B + 1) = A * p + ((B : K) - 1 - A) * q + r := by
    rw [lo_succ _ (by omega), lo_pw_mid hAB le_rfl, pw_at hAB]
  unfold lo at e ⊢
  rw [← sum_Ico_consecutive _ (show 1 ≤ B + 1 by omega) (show B + 1 ≤ d by omega), e,
    sum_Ico_const (a := B + 1) (b := d) (v := s) fun c h1 h2 => pw_high hAB (by omega),
    Nat.cast_sub (show B + 1 ≤ d by omega)]
  push_cast
  ring

lemma hi_pw_high (hAB : A < B) (hd : B ≤ d) (hdn : d ≤ n) :
    hi n (pw A B p q r s) d = ((n : K) - d) * s := by
  unfold hi
  rw [sum_Ioc_const (a := d) (b := n) (v := s) fun c h1 h2 => pw_high hAB (by omega),
    Nat.cast_sub hdn]

lemma hi_pw_mid (hA : A ≤ d) (hd : d < B) (hBn : B ≤ n) :
    hi n (pw A B p q r s) d = ((B : K) - 1 - d) * q + r + ((n : K) - B) * s := by
  have hAB : A < B := by omega
  have e := hi_pw_high (n := n) (p := p) (q := q) (r := r) (s := s) hAB le_rfl hBn
  have e' : hi n (pw A B p q r s) (B - 1) = r + ((n : K) - B) * s := by
    rw [hi_pred _ (show B - 1 < n by omega), Nat.sub_add_cancel (by omega), e, pw_at hAB]
  unfold hi at e' ⊢
  rw [← sum_Ioc_consecutive _ (show d ≤ B - 1 by omega) (show B - 1 ≤ n by omega), e',
    sum_Ioc_const (a := d) (b := B - 1) (v := q) fun c h1 h2 => pw_mid (by omega) (by omega),
    Nat.cast_sub (show d ≤ B - 1 by omega), Nat.cast_sub (show 1 ≤ B by omega)]
  push_cast
  ring

lemma hi_pw_low (hd : d ≤ A) (hAB : A < B) (hBn : B ≤ n) :
    hi n (pw A B p q r s) d =
      ((A : K) - d) * p + ((B : K) - 1 - A) * q + r + ((n : K) - B) * s := by
  have e := hi_pw_mid (n := n) (p := p) (q := q) (r := r) (s := s) le_rfl hAB hBn
  unfold hi at e ⊢
  rw [← sum_Ioc_consecutive _ hd (show A ≤ n by omega), e,
    sum_Ioc_const (a := d) (b := A) (v := p) fun c h1 h2 => pw_low h2, Nat.cast_sub hd]
  ring

end pw

/-- What the computations use about the three probabilities, with `A = d₁` and `B = d₂`: they lie
strictly between 0 and 1, and the three equations `T(1 - r_H) = M r_M`, `(2+2β) M r_M = 2M - β` and
`(2+β) d₁ r_L = β T r_H`, where `M = B - 1 - A` and `T = n - B`. -/
structure XO (n : ℕ) (β rl rm rh : K) (A B : ℕ) : Prop where
  hβ : 0 < β
  hA : 1 ≤ A
  hAB : A + 2 ≤ B
  hBn : B + 1 ≤ n
  rl0 : 0 < rl
  rlh : rl < rh
  rh1 : rh < 1
  rm0 : 0 < rm
  rm1 : rm < 1
  eH : ((n : K) - B) * (1 - rh) = ((B : K) - 1 - A) * rm
  eM : (2 + 2 * β) * (((B : K) - 1 - A) * rm) = 2 * ((B : K) - 1 - A) - β
  eL : (2 + β) * (A * rl) = β * (((n : K) - B) * rh)

/-- The strategy `x°_n` through its cards and probabilities. -/
def xP (A B : ℕ) (rl rm rh : K) : First K :=
  ⟨pw A B rl 0 0 rh, pw A B 0 rm 1 (1 - rh), pw A B (1 - rl) (1 - rm) 0 0⟩

section signs

variable {n A B d : ℕ} {β rl rm rh : K}

lemma xP_isFirst (h : XO n β rl rm rh A B) : IsFirst n (xP A B rl rm rh) := by
  have h1 := h.rl0; have h2 := h.rlh; have h3 := h.rh1; have h4 := h.rm0; have h5 := h.rm1
  intro c _
  simp only [xP, pw]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `z > 0` up to `d₁`. -/
lemma z_low (h : XO n β rl rm rh A B) (hd1 : 1 ≤ d) (hd : d ≤ A) :
    0 < zz n β (xP A B rl rm rh) d := by
  have hAB := h.hAB; have hBn := h.hBn; have hβ := h.hβ; have eL := h.eL
  have c1 : (d : K) ≤ A := by exact_mod_cast hd
  rw [zz, xP, hi_pw_low hd (by omega) (by omega), lo_pw_low hd1 (by omega)]
  have k1 := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 c1) h.rl0.le)
  have k2 := mul_pos (by linarith : (0 : K) < 2 + β)
    (mul_pos (by linarith : (0 : K) < A - d + 1) h.rl0)
  linarith

/-- `z = 0` from `d₁ + 1` to `d₂`. -/
lemma z_mid (h : XO n β rl rm rh A B) (hd1 : A < d) (hd : d ≤ B) :
    zz n β (xP A B rl rm rh) d = 0 := by
  have hAB := h.hAB; have hBn := h.hBn; have eL := h.eL
  rw [zz, xP, lo_pw_mid hd1 hd]
  rcases hd.lt_or_eq with hd' | rfl
  · rw [hi_pw_mid hd1.le hd' (by omega)]; linarith
  · rw [hi_pw_high hd1 le_rfl (by omega)]; linarith

/-- `z < 0` above `d₂`. -/
lemma z_high (h : XO n β rl rm rh A B) (hd : B < d) (hdn : d ≤ n) :
    zz n β (xP A B rl rm rh) d < 0 := by
  have hAB := h.hAB; have hBn := h.hBn; have hβ := h.hβ; have eL := h.eL
  have c1 : (B : K) + 1 ≤ d := by exact_mod_cast hd
  have rh0 : 0 < rh := h.rl0.trans h.rlh
  rw [zz, xP, lo_pw_high (by omega) hd, hi_pw_high (by omega) hd.le hdn]
  have k1 := mul_pos hβ (mul_pos (by linarith : (0 : K) < d - B) rh0)
  have k2 := mul_nonneg (by linarith : (0 : K) ≤ 2 + β)
    (mul_nonneg (by linarith : (0 : K) ≤ d - 1 - B) rh0.le)
  linarith

/-- For the cards up to `d₁`, `w(d) = -2(d₁ - d)(1 - r_L)`. -/
lemma w_low_eq (h : XO n β rl rm rh A B) (hd1 : 1 ≤ d) (hd : d ≤ A) :
    ww n β (xP A B rl rm rh) d = -(2 * (((A : K) - d) * (1 - rl))) := by
  have hAB := h.hAB; have hBn := h.hBn; have eM := h.eM; have eH := h.eH
  rw [ww, xP, hi_pw_low hd (by omega) (by omega), lo_pw_low hd1 (by omega),
    hi_pw_low hd (by omega) (by omega)]
  linear_combination eM + β * eH

/-- For the cards between `d₁` and `d₂`, `M w(d) = (2+β) M (1 - r_M) - β (d₂ - d)`. -/
lemma w_mid_eq (h : XO n β rl rm rh A B) (hd1 : A < d) (hd : d < B) :
    ((B : K) - 1 - A) * ww n β (xP A B rl rm rh) d =
      (2 + β) * (((B : K) - 1 - A) * (1 - rm)) - β * ((B : K) - d) := by
  have hAB := h.hAB; have hBn := h.hBn; have eM := h.eM; have eH := h.eH
  rw [ww, xP, hi_pw_mid hd1.le hd (by omega), lo_pw_mid hd1 hd.le,
    hi_pw_mid hd1.le hd (by omega)]
  linear_combination ((B : K) - d) * eM + β * ((B : K) - 1 - A) * eH

/-- `w < 0` below `d₁`. -/
lemma w_low (h : XO n β rl rm rh A B) (hd1 : 1 ≤ d) (hd : d < A) :
    ww n β (xP A B rl rm rh) d < 0 := by
  have c1 : (d : K) < A := by exact_mod_cast hd
  rw [w_low_eq h hd1 hd.le]
  have := mul_pos (sub_pos.2 c1) (by linarith [h.rlh, h.rh1] : (0 : K) < 1 - rl)
  linarith

/-- `w(d₁) = 0`. -/
lemma w_d1 (h : XO n β rl rm rh A B) : ww n β (xP A B rl rm rh) A = 0 := by
  rw [w_low_eq h h.hA le_rfl]; ring

/-- `w > 0` between `d₁` and `d₂`. -/
lemma w_mid (h : XO n β rl rm rh A B) (hd1 : A < d) (hd : d < B) :
    0 < ww n β (xP A B rl rm rh) d := by
  have hAB := h.hAB; have hβ := h.hβ; have eM := h.eM
  have c1 : (A : K) + 1 ≤ d := by exact_mod_cast hd1
  have c3 : (A : K) + 2 ≤ B := by exact_mod_cast hAB
  have hM : (0 : K) < (B : K) - 1 - A := by linarith
  have e := w_mid_eq h hd1 hd
  have k : 0 < ((B : K) - 1 - A) * ww n β (xP A B rl rm rh) d := by
    rw [e]
    -- `(2+2β) M (1 - r_M) = β (2M + 1)`
    have e1 : (2 + 2 * β) * (((B : K) - 1 - A) * (1 - rm)) = β * (2 * ((B : K) - 1 - A) + 1) := by
      linear_combination -eM
    have k1 : 0 < ((B : K) - 1 - A) * (1 - rm) := mul_pos hM (by linarith [h.rm1])
    have k2 : β * ((B : K) - d) ≤ β * ((B : K) - 1 - A) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  exact (mul_pos_iff_of_pos_left hM).1 k

/-- `w(d₂) = 0`. -/
lemma w_d2 (h : XO n β rl rm rh A B) : ww n β (xP A B rl rm rh) B = 0 := by
  have hAB := h.hAB; have hBn := h.hBn; have eH := h.eH
  rw [ww, xP, hi_pw_high (by omega) le_rfl (by omega), lo_pw_mid (by omega) le_rfl,
    hi_pw_high (by omega) le_rfl (by omega)]
  linear_combination β * eH

/-- `w < 0` above `d₂`. -/
lemma w_high (h : XO n β rl rm rh A B) (hd : B < d) (hdn : d ≤ n) :
    ww n β (xP A B rl rm rh) d < 0 := by
  have hAB := h.hAB; have hBn := h.hBn; have hβ := h.hβ; have eH := h.eH
  have c1 : (B : K) + 1 ≤ d := by exact_mod_cast hd
  rw [ww, xP, hi_pw_high (by omega) hd.le hdn, lo_pw_high (by omega) hd,
    hi_pw_high (by omega) hd.le hdn]
  have k1 := mul_nonneg (by linarith : (0 : K) ≤ 2 * ((d : K) - B) - 1)
    (by linarith [h.rh1] : (0 : K) ≤ 1 - rh)
  have k2 := mul_nonneg hβ.le k1
  have k3 : β * (((n : K) - B) * (1 - rh)) = β * (((B : K) - 1 - A) * rm) := by rw [eH]
  linarith

end signs

section bounds

variable [FloorRing K] {n : ℕ} {β : K}

omit [FloorRing K] in
/-- The three inequalities of the proof of Lemma `lem:mixed`, for `d₁ = X + 1` and `d₂ = n - Y` with
`X = ⌊μ⌋` and `Y = ⌊ν⌋`: `β < 2M`, `2M - β < 2(1+β)T` and `βT < (2+β)d₁`. -/
lemma bounds_of_HH {μ ν la : K} {X Y L : ℕ} (h : HH n β μ ν la X Y L)
    (h1 : (1 + β) * (2 + β) ^ 2 ≤ β ^ 2 * ((n : K) - 1))
    (h0 : (2 + β) * (4 + β) ≤ 4 * ((n : K) - 1)) :
    β < 2 * ((n : K) - Y - 1 - (X + 1)) ∧
      2 * ((n : K) - Y - 1 - (X + 1)) - β < 2 * (1 + β) * Y ∧ β * Y < (2 + β) * (X + 1) := by
  have hβ := h.hβ; have hX := h.hX; have hX' := h.hX'; have hY := h.hY; have hY' := h.hY'
  have hμν := h.hμν; have hlan := h.hlan
  rw [h.hla] at hlan
  -- `(1+β)ν = n - 1`
  have hν : (1 + β) * ν = (n : K) - 1 := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- `β(2 + β) < 2(2 + β)M`, from `(2+β)M ≥ β(n-1) - (2+β)` and `β(n-1) ≥ (1+β)(2+β)²/β`
    have k1 : (2 + β) ^ 2 < 2 * (β * ((n : K) - 1)) := by
      have k : β * (2 + β) ^ 2 < β * (2 * (β * ((n : K) - 1))) := by
        have := mul_pos (by linarith : (0 : K) < 2 + β) (pow_pos h2β 2)
        linarith
      exact lt_of_mul_lt_mul_left k hβ.le
    have k2 : (2 + β) * ((X : K) + Y) ≤ 2 * ((n : K) - 1) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hX hY) h2β.le
      linarith
    have k3 : (2 + β) * β < (2 + β) * (2 * ((n : K) - Y - 1 - (X + 1))) := by
      linarith
    exact lt_of_mul_lt_mul_left k3 h2β.le
  · -- `2(1+β)T - (2M-β) > 4(n-1)/(2+β) - 4 - β ≥ 0`
    have k1 : (4 + 2 * β) * (ν - 1) < (4 + 2 * β) * Y :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have k2 : 4 + β ≤ 2 * μ + 2 * ν := by
      have : (2 + β) * (4 + β) ≤ (2 + β) * (2 * μ + 2 * ν) := by linarith
      exact le_of_mul_le_mul_left this h2β
    linarith
  · have k1 := mul_le_mul_of_nonneg_left hY hβ.le
    have k2 := mul_lt_mul_of_pos_left hX' h2β
    linarith

/-- For `n ≥ n₁(β)` the cards `d₁`, `d₂` and the probabilities `r_L`, `r_M`, `r_H` satisfy `XO`. -/
lemma xo_ok (hβ : 0 < β) (hn : n1 β ≤ n) :
    XO n β (rL n β) (rM n β) (rH n β) (dc1 n β) (dc2 n β) := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have h := hh_of hβ (KuhnLemMasses.conseq hβ hn0).1
  have hXY := h.hXY
  obtain ⟨-, e1, e2⟩ := dc_cast (n := n) hβ (by omega)
  -- the two bounds on `n`
  have hB : 3 + 3 * β / 2 + β ^ 2 / 4 ≤ (n : K) := (le_max_right _ _).trans hn0
  have hC : (1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2 ≤ (n : K) := (le_max_right _ _).trans hn
  have hC' : (1 + β) * (2 + β) ^ 2 ≤ β ^ 2 * ((n : K) - 1) := by
    have := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
    have e : β ^ 2 * ((1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2) =
        (1 + β) * (2 + β) ^ 2 + β ^ 2 * (β + 4) / 2 := by field_simp
    linarith [pow_pos hβ 2, pow_pos hβ 3]
  obtain ⟨b1, b2, b3⟩ := bounds_of_HH h hC' (by linarith)
  have c1 : ((dc1 n β : ℕ) : K) = (⌊mu n β⌋₊ : K) + 1 := by unfold dc1; push_cast; ring
  have c2 : ((dc2 n β : ℕ) : K) = (n : K) - ⌊nu n β⌋₊ := by
    unfold dc2; rw [Nat.cast_sub (by omega)]
  have eMM : MM n β = ((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ) := by rw [MM, ← e1, ← e2]; ring
  have eTT : TT n β = (n : K) - (dc2 n β : ℕ) := by rw [TT, ← e2]
  have eY : (⌊nu n β⌋₊ : K) = (n : K) - (dc2 n β : ℕ) := by rw [c2]; ring
  rw [← c1, ← c2] at b1 b2
  rw [← c1] at b3
  rw [eY] at b2 b3
  have hA : 1 ≤ dc1 n β := by unfold dc1; omega
  have hA0 : (0 : K) < (dc1 n β : ℕ) := by exact_mod_cast hA
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hM2 : β < 2 * (((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ)) := by linarith
  have hM : (0 : K) < ((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ) := by linarith
  have hT2 : 2 * (((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ)) - β <
      2 * (1 + β) * ((n : K) - (dc2 n β : ℕ)) := by linarith
  have hT : (0 : K) < (n : K) - (dc2 n β : ℕ) := by
    by_contra hc
    have := mul_nonneg (by linarith : (0 : K) ≤ 2 * (1 + β)) (neg_nonneg.2 (not_lt.1 hc))
    linarith
  have eM : rM n β = (2 * (((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ)) - β) /
      (2 * (1 + β) * (((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ))) := by rw [rM, eMM]
  have eH : rH n β = 1 - (2 * (((dc2 n β : ℕ) : K) - 1 - (dc1 n β : ℕ)) - β) /
      (2 * (1 + β) * ((n : K) - (dc2 n β : ℕ))) := by rw [rH, eMM, eTT]
  have eL : rL n β = β * ((n : K) - (dc2 n β : ℕ)) * rH n β / ((2 + β) * (dc1 n β : ℕ)) := by
    rw [rL, eTT, ← e1]
  have hAB : dc1 n β + 2 ≤ dc2 n β := by
    have : ((dc1 n β + 1 : ℕ) : K) < (dc2 n β : ℕ) := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  have hBn : dc2 n β + 1 ≤ n := by
    have : ((dc2 n β : ℕ) : K) < (n : ℕ) := by linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  generalize dc1 n β = A at *
  generalize dc2 n β = B at *
  have hH1 : rH n β < 1 := by
    have : 0 < (2 * ((B : K) - 1 - A) - β) / (2 * (1 + β) * ((n : K) - B)) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hH0 : 0 < rH n β := by
    have : (2 * ((B : K) - 1 - A) - β) / (2 * (1 + β) * ((n : K) - B)) < 1 := by
      rw [div_lt_one (by positivity)]; exact hT2
    linarith
  refine
    { hβ := hβ, hA := hA, hAB := hAB, hBn := hBn, rl0 := ?_, rlh := ?_, rh1 := hH1, rm0 := ?_,
      rm1 := ?_, eH := ?_, eM := ?_, eL := ?_ }
  · rw [eL]; positivity
  · rw [eL, div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right b3 hH0
    linarith
  · rw [eM]; exact div_pos (by linarith) (by positivity)
  · rw [eM, div_lt_one (by positivity)]
    have := mul_pos hβ hM
    linarith
  · rw [eH, eM]; field_simp; ring
  · rw [eM]; field_simp
  · rw [eL]; field_simp

omit [IsStrictOrderedRing K] in
/-- `x°_n`, written with `pw`. -/
lemma xo_eq : xo n β = xP (dc1 n β) (dc2 n β) (rL n β) (rM n β) (rH n β) := by
  unfold xo xP pw
  congr 1 <;> funext c <;> split_ifs <;> first | rfl | omega

end bounds

end MixedAux

open MixedAux in
/-- **Lemma `lem:mixed`.**  For every bet `β > 0` and every `n ≥ n₁(β)`: `0 < r_L < r_H < 1` and
`0 < r_M < 1`; `x°_n` is a strategy; `x°_n` and `y_n` are best replies to each other; and the
functions `z` and `w` against `x°_n` have the signs of the lemma (`LemmaMixed`). -/
theorem lemma_mixed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {n : ℕ} {β : K} (hβ : 0 < β) (hn : n1 β ≤ n) : LemmaMixed n β := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have hμ := (KuhnLemMasses.conseq hβ hn0).1
  have h := xo_ok hβ hn
  have hAB := h.hAB
  have ex := xo_eq (n := n) (β := β)
  have hx : IsFirst n (xo n β) := ex ▸ xP_isFirst h
  have hz1 : ∀ d, 1 ≤ d → d ≤ dc1 n β → 0 < zz n β (xo n β) d := fun d h1 h2 =>
    ex ▸ z_low h h1 h2
  have hz2 : ∀ d, dc1 n β < d → d ≤ dc2 n β → zz n β (xo n β) d = 0 := fun d h1 h2 =>
    ex ▸ z_mid h h1 h2
  have hz3 : ∀ d, dc2 n β < d → d ≤ n → zz n β (xo n β) d < 0 := fun d h1 h2 =>
    ex ▸ z_high h h1 h2
  have hw1 : ∀ d, 1 ≤ d → d < dc1 n β → ww n β (xo n β) d < 0 := fun d h1 h2 =>
    ex ▸ w_low h h1 h2
  have hw2 : ∀ d, dc1 n β < d → d < dc2 n β → 0 < ww n β (xo n β) d := fun d h1 h2 =>
    ex ▸ w_mid h h1 h2
  have hw3 : ∀ d, dc2 n β < d → d ≤ n → ww n β (xo n β) d < 0 := fun d h1 h2 =>
    ex ▸ w_high h h1 h2
  have hw4 : ww n β (xo n β) (dc1 n β) = 0 := ex ▸ w_d1 h
  have hw5 : ww n β (xo n β) (dc2 n β) = 0 := ex ▸ w_d2 h
  obtain ⟨-, hy, -⟩ := theorem1 hβ hn0
  obtain ⟨-, -, -, l1, l2, a1, a2, a3, b1, c1, c2, d1'⟩ := lemma_his hβ hμ
  have hφ := Int.fract_nonneg (mu n β)
  have hψ := Int.fract_nonneg (nu n β)
  -- `x°_n` uses only actions that are best against `y_n`
  have hxy : ∀ c ∈ Icc 1 n, (0 < (xo n β).bet c → Mx n β (yn n β) c ≤ WB n β (yn n β) c) ∧
      (0 < (xo n β).call c → Mx n β (yn n β) c ≤ WK n β (yn n β) c) ∧
      (0 < (xo n β).fold c → Mx n β (yn n β) c ≤ WF n β (yn n β) c) := by
    intro c hc
    rw [mem_Icc] at hc
    rw [ex]
    simp only [xP, Mx, max_le_iff]
    rcases le_or_gt c (dc1 n β) with k1 | k1
    · obtain ⟨t1, t2⟩ := a1 c hc.1 k1
      have t3 : WK n β (yn n β) c ≤ WF n β (yn n β) c := by
        rcases k1.lt_or_eq with k | rfl
        · exact (a2 c hc.1 k).le
        · have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) hφ
          linarith
      rw [pw_low k1, pw_low k1, pw_low k1]
      exact ⟨fun _ => ⟨le_rfl, by linarith, by linarith⟩, fun k => absurd k (lt_irrefl _),
        fun _ => ⟨by linarith, t3, le_rfl⟩⟩
    rcases lt_trichotomy c (dc2 n β) with k2 | k2 | k2
    · obtain ⟨t1, t2⟩ := b1 c k1 k2
      rw [pw_mid k1 k2, pw_mid k1 k2, pw_mid k1 k2]
      exact ⟨fun k => absurd k (lt_irrefl _), fun _ => ⟨by linarith, le_rfl, t1.ge⟩,
        fun _ => ⟨t2.le, t1.le, le_rfl⟩⟩
    · rw [k2, pw_at (by omega), pw_at (by omega), pw_at (by omega)]
      have := mul_nonneg hβ.le hψ
      exact ⟨fun k => absurd k (lt_irrefl _), fun _ => ⟨c2.le, le_rfl, by linarith⟩,
        fun k => absurd k (lt_irrefl _)⟩
    · obtain ⟨t1, t2⟩ := d1' c k2 hc.2
      rw [pw_high (by omega) k2, pw_high (by omega) k2, pw_high (by omega) k2]
      exact ⟨fun _ => ⟨le_rfl, t1.ge, by linarith⟩, fun _ => ⟨t1.le, le_rfl, t2.le⟩,
        fun k => absurd k (lt_irrefl _)⟩
  -- `y_n` calls, folds, bets and checks only where the signs of `z` and `w` allow it
  have hH := hh_of hβ hμ
  have eX : dc1 n β = ⌊mu n β⌋₊ + 1 := rfl
  have eY : dc2 n β + ⌊nu n β⌋₊ = n := by
    have := hH.hXY
    unfold dc2; omega
  have eL : dc0 n β + ⌊lam n β⌋₊ = n := by
    have := hH.hXL
    unfold dc0; omega
  have hyx : ∀ d ∈ Icc 1 n, (0 < (yn n β).call d → zz n β (xo n β) d ≤ 0) ∧
      ((yn n β).call d < 1 → 0 ≤ zz n β (xo n β) d) ∧
      (0 < (yn n β).bet d → ww n β (xo n β) d ≤ 0) ∧
      ((yn n β).bet d < 1 → 0 ≤ ww n β (xo n β) d) := by
    intro d hd
    rw [mem_Icc] at hd
    have hL' := hH.hL'; have hL := hH.hL; have hX' := hH.hX'; have hY := hH.hY
    have hY' := hH.hY'; have hX := hH.hX
    have c1' : (d : K) ≤ n := by exact_mod_cast hd.2
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · have k := (ov_pos h').1
      have k' : (n : K) < d + ⌊lam n β⌋₊ + 1 := by linarith
      have k2 : n ≤ d + ⌊lam n β⌋₊ := Nat.lt_succ_iff.1 (by exact_mod_cast k')
      rcases le_or_gt d (dc2 n β) with k3 | k3
      · exact (hz2 d (by omega) k3).le
      · exact (hz3 d k3 hd.2).le
    · rcases ov_lt_one h' with k | k
      · have k' : (d : K) + ⌊lam n β⌋₊ < n + 1 := by linarith
        have k2 : d + ⌊lam n β⌋₊ ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast k')
        rcases le_or_gt d (dc1 n β) with k3 | k3
        · exact (hz1 d hd.1 k3).le
        · exact (hz2 d k3 (by omega)).ge
      · linarith
    · change 0 < ov 0 (mu n β) d + ov ((n : K) - nu n β) n d at h'
      by_cases k : 0 < ov 0 (mu n β) d
      · have k' := (ov_pos k).2
        have k1 : (d : K) < ⌊mu n β⌋₊ + 1 + 1 := by linarith
        have k2 : d ≤ ⌊mu n β⌋₊ + 1 := Nat.lt_succ_iff.1 (by exact_mod_cast k1)
        rcases (show d ≤ dc1 n β by omega).lt_or_eq with k3 | rfl
        · exact (hw1 d hd.1 k3).le
        · exact hw4.le
      · have k' := (ov_pos (by linarith : 0 < ov ((n : K) - nu n β) n d)).1
        have k1 : (n : K) < d + ⌊nu n β⌋₊ + 1 := by linarith
        have k2 : n ≤ d + ⌊nu n β⌋₊ := Nat.lt_succ_iff.1 (by exact_mod_cast k1)
        rcases (show dc2 n β ≤ d by omega).lt_or_eq with k3 | k3
        · exact (hw3 d k3 hd.2).le
        · rw [← k3]; exact hw5.le
    · change ov 0 (mu n β) d + ov ((n : K) - nu n β) n d < 1 at h'
      have k1 := ov_lt_one
        (by linarith [ov_nonneg ((n : K) - nu n β) n d] : ov 0 (mu n β) d < 1)
      have k2 := ov_lt_one
        (by linarith [ov_nonneg (0 : K) (mu n β) d] : ov ((n : K) - nu n β) n d < 1)
      have e1 : ⌊mu n β⌋₊ + 1 ≤ d := by
        rcases k1 with k1 | k1
        · have : (1 : K) ≤ d := by exact_mod_cast hd.1
          linarith
        · have : (⌊mu n β⌋₊ : K) < d := by linarith
          exact_mod_cast this
      have e2 : d + ⌊nu n β⌋₊ ≤ n := by
        rcases k2 with k2 | k2
        · have : (d : K) + ⌊nu n β⌋₊ < n + 1 := by linarith
          exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
        · linarith
      rcases (show dc1 n β ≤ d by omega).lt_or_eq with k3 | k3
      · rcases (show d ≤ dc2 n β by omega).lt_or_eq with k4 | rfl
        · exact (hw2 d k3 k4).le
        · exact hw5.ge
      · rw [← k3]; exact hw4.ge
  obtain ⟨s1, s2⟩ := saddle hx hy hxy hyx
  exact ⟨⟨h.rl0, h.rlh, h.rh1, h.rm0, h.rm1⟩, hx, s1, s2, hz1, hz2, hz3, hw1, hw2, hw3, hw4, hw5⟩

end KNGaps.KuhnAll
