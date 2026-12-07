import KuhnLean.Kuhn.Pure

/-!
# Theorem 2: the second player's optimal strategies without randomisation, for every bet

* `OptX`, `OptY`: optimal strategies for the bet `β`, those that guarantee `valueSum n β`, which
  is `n(n-1)` times the value by Theorem 1 (`theorem1`) for `n ≥ n₀(β)`.
* `calls_total` (Lemma 5 of the paper, `lem:calls`): if an optimal strategy `x` of the first
  player bets with a card `P`, checks and folds with `P + 1`, and has `z > 0` and `w < 0` at every
  card up to `P`, then every optimal strategy of the second player calls with total probability
  `λ = 2(n-1)/(2+β)`.
* `bet_d1`, `bet_d2`: for `n ≥ n₁(β)`, every optimal strategy of the second player bets after a
  check with probability `φ` with card `d₁` and `ψ` with card `d₂`, the fractional parts of `μ`
  and `ν`.
* `theorem2`: for `n ≥ n₁(β)`, the second player has an optimal strategy without randomisation if
  and only if `μ` and `ν` are whole numbers, and then `y_n` is one (`yn_pure_any`); `theorem2_rat`:
  for a rational bet this means `n ≡ 1 (mod D₂(β))`; `rat_of_nu_int`: for an irrational bet it
  never happens.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section sums

omit [LinearOrder K] [IsStrictOrderedRing K]

/-- A sum over the cards, split at card `c`. -/
lemma sum_split3 (f : ℕ → K) {c n : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ n) :
    ∑ d ∈ Icc 1 n, f d = lo f c + f c + hi n f c := by
  have h : ∀ d ∈ Icc 1 n, f d = ((if d < c then f d else 0) + (if d = c then f d else 0)) +
      (if c < d then f d else 0) := by
    intro d _
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, filter_eq']
  simp only [show c ∈ Icc 1 n from mem_Icc.2 ⟨h1, h2⟩, ite_true, sum_singleton]
  unfold lo hi
  rw [show (Icc 1 n).filter (fun d => d < c) = Ico 1 c by
      ext d; simp only [mem_filter, mem_Icc, mem_Ico]; omega,
    show (Icc 1 n).filter (fun d => c < d) = Ioc c n by
      ext d; simp only [mem_filter, mem_Icc, mem_Ioc]; omega]

lemma lo_succ (f : ℕ → K) {c : ℕ} (h : 1 ≤ c) : lo f (c + 1) = lo f c + f c := by
  unfold lo; rw [sum_Ico_succ_top h]

lemma hi_pred (f : ℕ → K) {c n : ℕ} (h : c < n) : hi n f c = f (c + 1) + hi n f (c + 1) := by
  unfold hi
  rw [show Ioc c n = insert (c + 1) (Ioc (c + 1) n) by ext d; simp only [mem_insert, mem_Ioc]; omega,
    sum_insert (by simp)]

lemma lo_one (f : ℕ → K) : lo f 1 = 0 := by simp [lo]

lemma hi_self (n : ℕ) (f : ℕ → K) : hi n f n = 0 := by simp [hi]

/-- A sum of a function constant on an interval. -/
lemma sum_Ico_const {f : ℕ → K} {a b : ℕ} {v : K} (h : ∀ d, a ≤ d → d < b → f d = v) :
    ∑ d ∈ Ico a b, f d = ((b - a : ℕ) : K) * v := by
  rw [sum_congr rfl fun d hd => h d (mem_Ico.1 hd).1 (mem_Ico.1 hd).2, sum_const, Nat.card_Ico,
    nsmul_eq_mul]

lemma sum_Ioc_const {f : ℕ → K} {a b : ℕ} {v : K} (h : ∀ d, a < d → d ≤ b → f d = v) :
    ∑ d ∈ Ioc a b, f d = ((b - a : ℕ) : K) * v := by
  rw [sum_congr rfl fun d hd => h d (mem_Ioc.1 hd).1 (mem_Ioc.1 hd).2, sum_const, Nat.card_Ioc,
    nsmul_eq_mul]

end sums

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `W_K - W_F = (2+β)η⁻ - βη⁺`. -/
lemma WK_sub_WF (n : ℕ) (β : K) (y : Second K) (c : ℕ) :
    WK n β y c - WF n β y c = (2 + β) * lo y.bet c - β * hi n y.bet c := by
  unfold WK WF; ring

/-- The overlap of a card with an interval is positive if the card meets its interior. -/
lemma ov_pos_of {a b : K} {c : ℕ} (h1 : a < c) (h2 : (c : K) - 1 < b) (h3 : a < b) :
    0 < ov a b c := by
  unfold ov
  exact lt_max_of_lt_right (sub_pos.2 (lt_min (max_lt (by linarith) h1) (max_lt h2 h3)))

/-- The overlap of a card with an interval whose ends are whole numbers is 0 or 1. -/
lemma ov_int (A B : ℤ) (c : ℕ) : ov (A : K) (B : K) c = 0 ∨ ov (A : K) (B : K) c = 1 := by
  have e : ov (A : K) (B : K) c = ((max 0 (min (c : ℤ) B - max ((c : ℤ) - 1) A) : ℤ) : K) := by
    unfold ov; push_cast; rfl
  rw [e]
  rcases (by omega : max 0 (min (c : ℤ) B - max ((c : ℤ) - 1) A) = 0 ∨
      max 0 (min (c : ℤ) B - max ((c : ℤ) - 1) A) = 1) with h | h <;> rw [h] <;> simp

section lemma5

variable {n : ℕ} {β : K}

/-- Lemma 5 (`lem:calls`): if `x` and `y` are best replies to each other, `x` bets with card `P`
and checks and folds with card `P + 1`, and `z > 0` and `w < 0` at the cards up to `P`, then `y`
calls with total probability `λ`, that is `(2+β) ∑ γ = 2(n-1)`. -/
lemma calls_total (hβ : 0 < β) {P : ℕ} {x : First K} {y : Second K} (hy : IsSecond n y)
    (hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β y c ≤ WB n β y c) ∧
      (0 < x.call c → Mx n β y c ≤ WK n β y c) ∧ (0 < x.fold c → Mx n β y c ≤ WF n β y c))
    (hyx : ∀ d ∈ Icc 1 n, (0 < y.call d → zz n β x d ≤ 0) ∧ (y.call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < y.bet d → ww n β x d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n β x d))
    (hP1 : 1 ≤ P) (hPn : P + 1 ≤ n) (hB : 0 < x.bet P) (hF : 0 < x.fold (P + 1))
    (hz : ∀ d ∈ Icc 1 P, 0 < zz n β x d) (hw : ∀ d ∈ Icc 1 P, ww n β x d < 0) :
    (2 + β) * ∑ d ∈ Icc 1 n, y.call d = 2 * ((n : K) - 1) := by
  have hg : ∀ d, 1 ≤ d → d < P + 1 → y.call d = 0 := fun d h1 h2 => by
    have hd : d ∈ Icc 1 n := mem_Icc.2 ⟨h1, by omega⟩
    have k1 := (hyx d hd).1
    have k2 := (hy d hd).1
    by_contra h
    exact absurd (k1 (lt_of_le_of_ne k2 (Ne.symm h))) (not_le.2 (hz d (mem_Icc.2 ⟨h1, by omega⟩)))
  have he : ∀ d, 1 ≤ d → d < P + 1 → y.bet d = 1 := fun d h1 h2 => by
    have hd : d ∈ Icc 1 n := mem_Icc.2 ⟨h1, by omega⟩
    have k1 := (hyx d hd).2.2.2
    have k2 := (hy d hd).2.2.2
    by_contra h
    exact absurd (k1 (lt_of_le_of_ne k2 h)) (not_le.2 (hw d (mem_Icc.2 ⟨h1, by omega⟩)))
  have lc : ∀ c, c ≤ P + 1 → lo y.call c = 0 := fun c hc => by
    unfold lo; rw [sum_Ico_const (a := 1) (b := c) (v := 0) fun d h1 h2 => hg d h1 (by omega)]; simp
  have lb : ∀ c, 1 ≤ c → c ≤ P + 1 → lo y.bet c = (c : K) - 1 := fun c h0 hc => by
    unfold lo; rw [sum_Ico_const (a := 1) (b := c) (v := 1) fun d h1 h2 => he d h1 (by omega), Nat.cast_sub h0]
    simp
  have hs := sum_split3 y.call (n := n) hP1 (by omega)
  have hs' := sum_split3 y.call (show 1 ≤ P + 1 by omega) hPn
  have hPm : P ∈ Icc 1 n := mem_Icc.2 ⟨hP1, by omega⟩
  have hPm' : P + 1 ∈ Icc 1 n := mem_Icc.2 ⟨by omega, hPn⟩
  have k1 := (hxy P hPm).1 hB
  have k2 := (hxy (P + 1) hPm').2.2 hF
  have m1 : WF n β y P ≤ Mx n β y P := (le_max_right _ _).trans (le_max_right _ _)
  have m2 : WB n β y (P + 1) ≤ Mx n β y (P + 1) := le_max_left _ _
  have g0 := (hy (P + 1) hPm').1
  rw [WF, lb P hP1 (by omega)] at m1
  rw [WB, lc P (by omega)] at k1
  rw [WB, lc (P + 1) le_rfl] at m2
  rw [WF, lb (P + 1) (by omega) le_rfl] at k2
  rw [lc P (by omega), hg P hP1 (by omega)] at hs
  rw [lc (P + 1) le_rfl] at hs'
  push_cast at k2
  have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) g0
  nlinarith

end lemma5

section core

variable {n : ℕ} {β μ ν la π σ θ : K} {X Y L : ℕ}

lemma iden (h : Hyp n β μ ν la π σ θ X Y L) : β * (θ - σ) = 2 * σ - 2 * X - 2 := by
  linear_combination β * h.hθ - h.hσ

/-- `z > 0` against `x_n` at the cards below `π + 1`. -/
lemma z_low (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hdπ : (d : K) - 1 < π) :
    0 < zz n β (xS n π σ θ) d := by
  have hβ := h.hβ
  have hXYK : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hd1K : (1 : K) ≤ d := by exact_mod_cast hd1
  have hθY := h.Yθ
  have hπX := h.hπX
  have hdn : d ≤ n := by
    have : (d : K) ≤ n := by linarith [(Nat.cast_nonneg Y : (0 : K) ≤ Y)]
    exact_mod_cast this
  rw [zz, hi_xSbet hdn, lo_xSbet hd1, len_outer (le_refl (0 : K)) (by linarith) hdπ.le,
    len_left (show (d : K) - 1 ≤ θ by linarith [(Nat.cast_nonneg Y : (0 : K) ≤ Y)]),
    len_high (show (d : K) ≤ θ by linarith [(Nat.cast_nonneg Y : (0 : K) ≤ Y)]) h.hθn le_rfl]
  have k1 := mul_nonneg hβ.le (len_nonneg (d : K) n 0 π)
  have k2 := mul_lt_mul_of_pos_left hdπ (by linarith : (0 : K) < 2 + β)
  have := h.hπ
  nlinarith

/-- `z < 0` against `x_n` at the top card. -/
lemma z_top (h : Hyp n β μ ν la π σ θ X Y L) (hπ0 : 0 < π) : zz n β (xS n π σ θ) n < 0 := by
  have hβ := h.hβ
  have hXYK : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hn1 : 1 ≤ n := by have := h.hXY; omega
  rw [zz, hi_self, lo_xSbet hn1, len_inner (le_refl (0 : K)) hπ0.le
    (by linarith [h.hπX, (Nat.cast_nonneg Y : (0 : K) ≤ Y)])]
  have := len_nonneg (0 : K) ((n : K) - 1) θ n
  nlinarith

/-- `w < 0` against `x_n` at the cards below `d₁`, when `π ≤ d₁ - 1`. -/
lemma w_low (h : Hyp n β μ ν la π σ θ X Y L) (hπX : π ≤ X) {d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    ww n β (xS n π σ θ) d < 0 := by
  have hdn : d ≤ n := by have := h.hXY; omega
  have hdK : (d : K) ≤ X := by exact_mod_cast hdX
  have hY0 : (0 : K) ≤ Y := Nat.cast_nonneg Y
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd1, hi_ov _ _ hdn,
    len_left (show (d : K) - 1 ≤ σ by linarith [h.hXσ]),
    len_inner (show (d : K) ≤ σ by linarith [h.hXσ]) (by linarith [h.hσY, h.Yθ]) h.hθn]
  have hf : σ - X ≤ len (d : K) n π σ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [min_eq_right (by linarith [h.hσY] : σ ≤ (n : K))]
    linarith [max_le hdK hπX]
  linarith [iden h]

/-- `w > 0` against `x_n` at the cards strictly between `d₁` and `d₂`. -/
lemma w_mid (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : X + 2 ≤ d) (hd2 : d + Y + 1 ≤ n) :
    0 < ww n β (xS n π σ θ) d := by
  have hβ := h.hβ
  have hdn : d ≤ n := by omega
  have hd1' : 1 ≤ d := by omega
  have hdK : (X : K) + 2 ≤ d := by exact_mod_cast hd1
  have hd2K : (d : K) + Y + 1 ≤ n := by exact_mod_cast hd2
  have hθY := h.Yθ
  have hσθ : σ ≤ θ := by linarith [h.hσY]
  have hθσ : θ + σ = 2 * ((n : K) - Y) - 1 := by linarith [h.hθ]
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd1', hi_ov _ _ hdn]
  rcases le_total (d : K) σ with hds | hds
  · rw [len_left (show (d : K) - 1 ≤ σ by linarith), len_inner hds hσθ h.hθn,
      len_low (by linarith [h.hπX]) hds (by linarith [h.hσY])]
    linarith [iden h]
  · rw [len_right (a := π) hds, len_low hds (by linarith) h.hθn]
    rcases le_total ((d : K) - 1) σ with hds' | hds'
    · rw [len_left hds']
      nlinarith [mul_pos hβ (by linarith : (0 : K) < θ - d)]
    · rw [len_high (by linarith [h.hXσ]) hds' (by linarith)]
      nlinarith [mul_pos hβ (by linarith : (0 : K) < θ - d - (d - 1 - σ))]

/-- `w < 0` against `x_n` at the cards above `d₂`. -/
lemma w_high (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : n + 1 ≤ d + Y) (hdn : d ≤ n) :
    ww n β (xS n π σ θ) d < 0 := by
  have hβ := h.hβ
  have hd1' : 1 ≤ d := by have := h.hXY; omega
  have hdK : (n : K) + 1 ≤ d + Y := by exact_mod_cast hd1
  have hθY := h.Yθ
  have hσ0 : 0 ≤ σ := by linarith [h.hXσ, (Nat.cast_nonneg X : (0 : K) ≤ X)]
  have hθσ : θ + σ = 2 * ((n : K) - Y) - 1 := by linarith [h.hθ]
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd1', hi_ov _ _ hdn,
    len_right (a := π) (show σ ≤ (d : K) by linarith [h.hσY])]
  rcases le_total (d : K) θ with hdθ | hdθ
  · rw [len_high hσ0 (by linarith [h.hσY]) (by linarith), len_low (by linarith [h.hσY]) hdθ h.hθn]
    nlinarith [mul_pos hβ (by linarith : (0 : K) < d - 1 - σ - (θ - d))]
  · rw [len_right (a := σ) hdθ]
    rcases le_total ((d : K) - 1) θ with hdθ' | hdθ'
    · rw [len_high hσ0 (by linarith [h.hσY]) hdθ']
      nlinarith [mul_pos hβ (by linarith [h.hσY] : (0 : K) < d - 1 - σ)]
    · rw [len_inner hσ0 (by linarith [h.hσY]) hdθ']
      nlinarith [mul_pos hβ (by linarith [h.hσY] : (0 : K) < θ - σ)]

/-- The comparison of `W_B` and `W_K` at card `d₂ + 1` in the proof of Theorem 2. -/
lemma tau_ge {β C l g H T Y n : K} (hβ : 0 < β) (hs : C = l + g + H) (hg : g ≤ 1)
    (hH : H ≤ Y - 1)
    (t : n - 1 + β * l - (2 + β) * H ≤ 2 * (n - Y + 1) - n - 1 + β * (T - (Y - 1))) :
    C ≤ T + Y := by
  have q1 := mul_nonneg hβ.le (sub_nonneg.2 hg)
  have q2 := mul_nonneg (by linarith : (0 : K) ≤ 2 + 2 * β) (sub_nonneg.2 hH)
  have : β * (C - (T + Y)) ≤ 0 := by subst hs; nlinarith
  by_contra hc
  exact absurd this (not_le.2 (mul_pos hβ (by linarith)))

/-- The heart of Theorem 2: if `π ≤ d₁ - 1` and `σ ≥ d₁ + 1`, then every strategy `y` that is a
best reply to `x_n`, and to which `x_n` is a best reply, bets after a check with probability
`φ = μ - ⌊μ⌋` with card `d₁` and `ψ = ν - ⌊ν⌋` with card `d₂`. -/
theorem core [FloorRing K] (h : Hyp n β μ ν la π σ θ X Y L) (hπX : π ≤ X)
    (hXσ : (X : K) + 2 ≤ σ) (hσY : σ < (n : K) - Y - 1) (hθn : θ < n) {y : Second K}
    (hy : IsSecond n y)
    (hxy : ∀ c ∈ Icc 1 n, (0 < (xS n π σ θ).bet c → Mx n β y c ≤ WB n β y c) ∧
      (0 < (xS n π σ θ).call c → Mx n β y c ≤ WK n β y c) ∧
      (0 < (xS n π σ θ).fold c → Mx n β y c ≤ WF n β y c))
    (hyx : ∀ d ∈ Icc 1 n, (0 < y.call d → zz n β (xS n π σ θ) d ≤ 0) ∧
      (y.call d < 1 → 0 ≤ zz n β (xS n π σ θ) d) ∧
      (0 < y.bet d → ww n β (xS n π σ θ) d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n β (xS n π σ θ) d)) :
    y.bet (X + 1) = μ - X ∧ y.bet (n - Y) = ν - Y := by
  have hβ := h.hβ
  have hXY := h.hXY
  have hXYK : (X : K) + Y + 2 ≤ n := by exact_mod_cast hXY
  have hY0 : (0 : K) ≤ Y := Nat.cast_nonneg Y
  have hX0 : (0 : K) ≤ X := Nat.cast_nonneg X
  have hθY := h.Yθ
  have hθσ : θ + σ = 2 * ((n : K) - Y) - 1 := by linarith [h.hθ]
  have hπ0 : 0 < π := by
    have := h.hπ
    have : 0 < β * ((n : K) - θ) := mul_pos hβ (by linarith)
    nlinarith
  have hY1 : 1 ≤ Y := by
    have : (0 : K) < Y := by
      have := h.hμν
      have := h.hμ1
      have : β * μ < β * ν := by nlinarith
      have : μ < ν := lt_of_mul_lt_mul_left this hβ.le
      linarith [h.hY']
    exact_mod_cast this
  -- the card `P = ⌈π⌉`
  obtain ⟨P, hP⟩ : ∃ P, P = ⌈π⌉₊ := ⟨_, rfl⟩
  have hPπ : π ≤ P := hP ▸ Nat.le_ceil π
  have hPπ' : (P : K) < π + 1 := hP ▸ Nat.ceil_lt_add_one hπ0.le
  have hPX : P ≤ X := hP ▸ Nat.ceil_le.2 hπX
  have hP1 : 1 ≤ P := by
    have : (0 : K) < P := lt_of_lt_of_le hπ0 hPπ
    exact_mod_cast this
  -- the card `d₂ = n - Y` and its neighbours
  have hXY3 : X + Y + 3 ≤ n := by
    have : ((X + Y + 3 : ℕ) : K) < n := by push_cast; linarith
    exact (Nat.cast_lt.1 this).le
  obtain ⟨c2, hc2⟩ : ∃ c, c = n - Y := ⟨_, rfl⟩
  rw [← hc2]
  have hc2K : (c2 : K) = n - Y := by rw [hc2, Nat.cast_sub (by omega)]
  have hc2m : ((c2 - 1 : ℕ) : K) = n - Y - 1 := by rw [Nat.cast_sub (by omega), hc2K]; simp
  have hc2p : ((c2 + 1 : ℕ) : K) = n - Y + 1 := by push_cast; rw [hc2K]
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  -- the actions of `x_n` used below
  have aP : 0 < (xS n π σ θ).bet P := by
    have := ov_pos_of (a := 0) (b := π) (c := P) (by linarith) (by linarith) hπ0
    have := ov_nonneg θ (n : K) P
    simp only [xS]; linarith
  have aP1 : 0 < (xS n π σ θ).fold (P + 1) := by
    rw [xS_fold]
    have : (P : K) ≤ X := by exact_mod_cast hPX
    exact ov_pos_of (by push_cast; linarith) (by push_cast; linarith) (by linarith)
  have aX2 : 0 < (xS n π σ θ).fold (X + 2) := by
    rw [xS_fold]
    exact ov_pos_of (by push_cast; linarith [h.hπX]) (by push_cast; linarith)
      (by linarith [h.hπX])
  have aY1 : 0 < (xS n π σ θ).call (c2 - 1) := by
    rw [xS_call]
    exact ov_pos_of (by rw [hc2m]; linarith) (by rw [hc2m]; linarith) (by linarith)
  have aY2 : 0 < (xS n π σ θ).call (c2 + 1) := by
    rw [xS_call]
    exact ov_pos_of (by rw [hc2p]; linarith) (by rw [hc2p]; linarith) (by linarith)
  have an : 0 < (xS n π σ θ).bet n := by
    have := ov_pos_of (a := θ) (b := n) (c := n) hθn (by linarith) hθn
    have := ov_nonneg 0 π n
    simp only [xS]; linarith
  -- what `y` must do
  have b1 : ∀ d, 1 ≤ d → d ≤ X → y.bet d = 1 := fun d h1 h2 => by
    have hd := mem d h1 (by omega)
    exact le_antisymm (hy d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hyx d hd).2.2.2 h') (not_le.2 (w_low h hπX h1 h2)))
  have b0 : ∀ d, X + 2 ≤ d → d + Y + 1 ≤ n → y.bet d = 0 := fun d h1 h2 => by
    have hd := mem d (by omega) (by omega)
    exact le_antisymm (not_lt.1 fun h' => absurd ((hyx d hd).2.2.1 h')
      (not_le.2 (w_mid h h1 h2))) (hy d hd).2.2.1
  have b2 : ∀ d, n + 1 ≤ d + Y → d ≤ n → y.bet d = 1 := fun d h1 h2 => by
    have hd := mem d (by omega) h2
    exact le_antisymm (hy d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hyx d hd).2.2.2 h') (not_le.2 (w_high h h1 h2)))
  have gn : y.call n = 1 := by
    have hd := mem n (by omega) le_rfl
    exact le_antisymm (hy n hd).2.1 (not_lt.1 fun h' =>
      absurd ((hyx n hd).2.1 h') (not_le.2 (z_top h hπ0)))
  -- Lemma 5: the calls total `λ`
  have hC := calls_total hβ hy hxy hyx hP1 (by omega) aP aP1
    (fun d hd => z_low h (mem_Icc.1 hd).1 (by
      have : (d : K) ≤ P := by exact_mod_cast (mem_Icc.1 hd).2
      linarith))
    (fun d hd => w_low h hπX (mem_Icc.1 hd).1 (by have := (mem_Icc.1 hd).2; omega))
  set C := ∑ d ∈ Icc 1 n, y.call d with hCdef
  -- the bets of `y` below and above the cards that matter
  have l1 : lo y.bet (X + 2) = X + y.bet (X + 1) := by
    rw [show X + 2 = X + 1 + 1 by ring, lo_succ _ (by omega)]
    unfold lo
    rw [sum_Ico_const (a := 1) (b := X + 1) (v := 1) fun d h1 h2 => b1 d h1 (by omega)]
    simp
  have l2 : lo y.bet (c2 - 1) = X + y.bet (X + 1) := by
    unfold lo
    rw [← sum_Ico_consecutive _ (show 1 ≤ X + 2 by omega) (show X + 2 ≤ c2 - 1 by omega),
      sum_Ico_const (a := X + 2) (b := c2 - 1) (v := 0) fun d h1 h2 => b0 d h1 (by omega)]
    rw [show ∑ d ∈ Ico 1 (X + 2), y.bet d = lo y.bet (X + 2) from rfl, l1]; simp
  have l3 : lo y.bet c2 = X + y.bet (X + 1) := by
    have := lo_succ y.bet (show 1 ≤ c2 - 1 by omega)
    rw [Nat.sub_add_cancel (by omega), l2, b0 (c2 - 1) (by omega) (by omega)] at this
    rw [this]; ring
  have k3 : hi n y.bet c2 = Y := by
    unfold hi
    rw [sum_Ioc_const (a := c2) (b := n) (v := 1) fun d h1 h2 => b2 d (by omega) h2,
      show n - c2 = Y by omega]
    ring
  have k2 : hi n y.bet (c2 - 1) = y.bet c2 + Y := by
    have := hi_pred y.bet (show c2 - 1 < n by omega)
    rw [Nat.sub_add_cancel (by omega), k3] at this
    exact this
  have k1 : hi n y.bet (X + 2) = y.bet c2 + Y := by
    unfold hi
    rw [← sum_Ioc_consecutive _ (show X + 2 ≤ c2 - 1 by omega) (show c2 - 1 ≤ n by omega),
      sum_Ioc_const (a := X + 2) (b := c2 - 1) (v := 0) fun d h1 h2 => b0 d (by omega) (by omega)]
    rw [show ∑ d ∈ Ioc (c2 - 1) n, y.bet d = hi n y.bet (c2 - 1) from rfl, k2]; simp
  have hτ : ∑ d ∈ Icc 1 n, y.bet d = X + y.bet (X + 1) + y.bet c2 + Y := by
    rw [sum_split3 _ (show 1 ≤ c2 by omega) (show c2 ≤ n by omega), l3, k3]
  have ln : lo y.bet n = X + y.bet (X + 1) + y.bet c2 + Y - 1 := by
    have := sum_split3 y.bet (show 1 ≤ n by omega) le_rfl
    rw [hτ, hi_self, b2 n (by omega) le_rfl] at this
    linarith
  have lc3 : lo y.bet (c2 + 1) = X + y.bet (X + 1) + y.bet c2 := by
    rw [lo_succ _ (by omega), l3]
  have kc3 : hi n y.bet (c2 + 1) = Y - 1 := by
    have := hi_pred y.bet (show c2 < n by omega)
    rw [k3, b2 (c2 + 1) (by omega) (by omega)] at this
    linarith
  -- the calls of `y` at the top card and at `d₂ + 1`
  have lcn : lo y.call n = C - 1 := by
    have := sum_split3 y.call (show 1 ≤ n by omega) le_rfl
    rw [hi_self, gn] at this
    linarith
  have hs3 := sum_split3 y.call (show 1 ≤ c2 + 1 by omega) (show c2 + 1 ≤ n by omega)
  have hH : hi n y.call (c2 + 1) ≤ Y - 1 := by
    unfold hi
    have : ∑ d ∈ Ioc (c2 + 1) n, y.call d ≤ ∑ d ∈ Ioc (c2 + 1) n, (1 : K) :=
      sum_le_sum fun d hd => (hy d (mem d (by have := (mem_Ioc.1 hd).1; omega)
        (mem_Ioc.1 hd).2)).2.1
    rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, show n - (c2 + 1) = Y - 1 by omega,
      Nat.cast_sub hY1] at this
    simpa using this
  have hH0 : 0 ≤ hi n y.call (c2 + 1) :=
    sum_nonneg fun d hd => (hy d (mem d (by have := (mem_Ioc.1 hd).1; omega)
      (mem_Ioc.1 hd).2)).1
  have g3 := hy (c2 + 1) (mem _ (by omega) (by omega))
  -- `x_n` is a best reply: four comparisons
  have t1 : WK n β y n ≤ WB n β y n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((hxy n (mem _ (by omega) le_rfl)).1 an)
  have t2 : WB n β y (c2 + 1) ≤ WK n β y (c2 + 1) :=
    (le_max_left _ _).trans ((hxy _ (mem _ (by omega) (by omega))).2.1 aY2)
  have t3 : WK n β y (X + 2) ≤ WF n β y (X + 2) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((hxy _ (mem _ (by omega) (by omega))).2.2 aX2)
  have t4 : WF n β y (c2 - 1) ≤ WK n β y (c2 - 1) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((hxy _ (mem _ (by omega) (by omega))).2.1 aY1)
  have u3 := WK_sub_WF n β y (X + 2)
  have u4 := WK_sub_WF n β y (c2 - 1)
  rw [l1, k1] at u3
  rw [l2, k2] at u4
  rw [WK, WB, ln, lcn, hi_self, hi_self] at t1
  rw [WK, WB, lc3, kc3, hc2p] at t2
  -- `τ ≤ C` at the top card, `τ ≥ C` at `d₂ + 1`
  have hτC : X + y.bet (X + 1) + y.bet c2 + Y ≤ C := by
    have : β * ((X : K) + y.bet (X + 1) + y.bet c2 + Y - 1) ≤ β * (C - 1) := by linarith
    linarith [le_of_mul_le_mul_left this hβ]
  have hCτ : C ≤ X + y.bet (X + 1) + y.bet c2 + Y := by
    have := tau_ge hβ hs3 g3.2.1 hH (n := (n : K)) (Y := (Y : K))
      (T := X + y.bet (X + 1) + y.bet c2) (by linarith)
    linarith
  -- the two equations
  have hsum : (X : K) + y.bet (X + 1) + y.bet c2 + Y = μ + ν := by
    have := h.hlan
    rw [h.hla] at this
    have : (2 + β) * ((X : K) + y.bet (X + 1) + y.bet c2 + Y) = (2 + β) * (μ + ν) := by
      rw [← le_antisymm hCτ hτC]; linarith
    exact mul_left_cancel₀ (by linarith) this
  have hmid : (2 + β) * ((X : K) + y.bet (X + 1)) = β * (y.bet c2 + Y) := by linarith
  have key : (2 + 2 * β) * (y.bet (X + 1) - (μ - X)) = 0 := by linear_combination hmid - h.hμν + β * hsum
  have e1v : y.bet (X + 1) = μ - X := by
    rcases mul_eq_zero.1 key with h' | h'
    · linarith
    · linarith
  exact ⟨e1v, by linarith⟩

end core

section theorem2

variable [FloorRing K] {n : ℕ} {β : K}

/-- An optimal strategy of the first player for the bet `β`: it guarantees `valueSum n β` over
the deals, which is `n(n-1)` times the value for `n ≥ n₀(β)` (`theorem1`). -/
def OptX (n : ℕ) (β : K) (x : First K) : Prop :=
  IsFirst n x ∧ ∀ y, IsSecond n y → valueSum n β ≤ payoff n β x y

/-- An optimal strategy of the second player for the bet `β`. -/
def OptY (n : ℕ) (β : K) (y : Second K) : Prop :=
  IsSecond n y ∧ ∀ x, IsFirst n x → payoff n β x y ≤ valueSum n β

lemma xn_optX (hβ : 0 < β) (hn : n0 β ≤ n) : OptX n β (xn n β) := by
  obtain ⟨hx, -, -, h2, h3⟩ := theorem1 hβ hn
  exact ⟨hx, fun y hy => h3 ▸ h2 y hy⟩

lemma yn_optY (hβ : 0 < β) (hn : n0 β ≤ n) : OptY n β (yn n β) := by
  obtain ⟨-, hy, h1, -, h3⟩ := theorem1 hβ hn
  exact ⟨hy, fun x hx => h3 ▸ h1 x hx⟩

/-- `n₁(β) = max(n₀(β), (1+β)(2+β)²/β² + (β+4)/2)`. -/
def n1 (β : K) : K := max (n0 β) ((1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2)

/-- The identities of Lemma 3 (`lem:masses`) that the proofs of Theorems 2 and 3 use. -/
lemma masses (hβ : 0 < β) (hn : n0 β ≤ n) :
    sig n β - (⌊mu n β⌋₊ + 1) = β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) +
      β * ((mu n β - ⌊mu n β⌋₊) + (nu n β - ⌊nu n β⌋₊)) / (1 + β) ∧
    ((n : K) - ⌊nu n β⌋₊ - 1) - sig n β = (2 * β * n - 4 - 6 * β - β ^ 2) /
      (2 * ((1 + β) * (2 + β))) + ((mu n β - ⌊mu n β⌋₊) + (nu n β - ⌊nu n β⌋₊)) / (1 + β) ∧
    ((⌊mu n β⌋₊ : K) + 1) - piK n β =
      β ^ 2 * (2 * n - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) +
      (1 - (mu n β - ⌊mu n β⌋₊)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) +
      β * (nu n β - ⌊nu n β⌋₊) / (1 + β) ∧
    (n : K) - tht n β = (4 * n - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
      ((2 + β) * (1 - (nu n β - ⌊nu n β⌋₊)) + (1 - (mu n β - ⌊mu n β⌋₊))) / (1 + β) := by
  have h := hyp_of_le hβ hn
  have hμ0 : 0 ≤ mu n β := by linarith [h.hμ1]
  have hν0 : 0 ≤ nu n β := le_trans (Nat.cast_nonneg _) h.hY
  have hd1 : d1 n β = (⌊mu n β⌋₊ : K) + 1 := by rw [d1, floor_cast hμ0]
  have hd2 : d2 n β = (n : K) - ⌊nu n β⌋₊ := by rw [d2, floor_cast hν0]
  have h1β : (1 + β) ≠ 0 := by positivity
  have h2β : (2 + β) ≠ 0 := by positivity
  have eσ : sig n β = (2 * β * ((n : K) - ⌊nu n β⌋₊) + 2 * ((⌊mu n β⌋₊ : K) + 1) - β) /
      (2 + 2 * β) := by rw [sig, hd1, hd2]
  have eθ : tht n β = 2 * ((n : K) - ⌊nu n β⌋₊) - 1 - sig n β := by rw [tht, hd2]
  have eπ : piK n β = β * ((n : K) - tht n β) / (2 + β) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eσ]; unfold mu nu; field_simp; ring
  · rw [eσ]; unfold mu nu; field_simp; ring
  · rw [eπ, eθ, eσ]; unfold mu nu; field_simp; ring
  · rw [eθ, eσ]; unfold mu nu; field_simp; ring

/-- For `n ≥ n₀(β)`: `σ < d₂ - 1` and `θ < n`. -/
lemma strict0 (hβ : 0 < β) (hn : n0 β ≤ n) :
    sig n β < (n : K) - ⌊nu n β⌋₊ - 1 ∧ tht n β < n := by
  have h := hyp_of_le hβ hn
  obtain ⟨-, i2, -, i4⟩ := masses hβ hn
  have hA : 4 + β + 2 / β ≤ (n : K) := (le_max_left _ _).trans hn
  have hB : 3 + 3 * β / 2 + β ^ 2 / 4 ≤ (n : K) := (le_max_right _ _).trans hn
  have hA' : 4 * β + β ^ 2 + 2 ≤ β * n := by
    have := mul_le_mul_of_nonneg_left hA hβ.le
    have e : β * (4 + β + 2 / β) = 4 * β + β ^ 2 + 2 := by field_simp
    linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have hφ := h.hX
  have hφ' := h.hX'
  have hψ := h.hY
  have hψ' := h.hY'
  constructor
  · have t1 : 0 < (2 * β * n - 4 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_pos (by nlinarith) (by positivity)
    have t2 : 0 ≤ ((mu n β - ⌊mu n β⌋₊) + (nu n β - ⌊nu n β⌋₊)) / (1 + β) :=
      div_nonneg (by linarith) h1β.le
    linarith
  · have t1 : 0 ≤ (4 * (n : K) - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 < ((2 + β) * (1 - (nu n β - ⌊nu n β⌋₊)) + (1 - (mu n β - ⌊mu n β⌋₊))) /
        (1 + β) :=
      div_pos (by nlinarith) h1β
    linarith

/-- For `n ≥ n₁(β)`: `d₁ - π ≥ 1` and `σ - d₁ ≥ 1`. -/
lemma strict1 (hβ : 0 < β) (hn : n1 β ≤ n) :
    piK n β ≤ ⌊mu n β⌋₊ ∧ (⌊mu n β⌋₊ : K) + 2 ≤ sig n β := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have h := hyp_of_le hβ hn0
  obtain ⟨i1, -, i3, -⟩ := masses hβ hn0
  have hC : (1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2 ≤ (n : K) := (le_max_right _ _).trans hn
  have hC' : (1 + β) * (2 + β) ^ 2 + β ^ 2 * (β + 4) / 2 ≤ β ^ 2 * n := by
    have := mul_le_mul_of_nonneg_left hC (sq_nonneg β)
    have e : β ^ 2 * ((1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2) =
        (1 + β) * (2 + β) ^ 2 + β ^ 2 * (β + 4) / 2 := by field_simp
    linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have hD : (0 : K) < (1 + β) * (2 + β) := by positivity
  have hφ := h.hX
  have hφ' := h.hX'
  have hψ := h.hY
  have hψ' := h.hY'
  constructor
  · have t1 : 1 ≤ β ^ 2 * (2 * n - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have t2 : 0 ≤ (1 - (mu n β - ⌊mu n β⌋₊)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hD.le
    have t3 : 0 ≤ β * (nu n β - ⌊nu n β⌋₊) / (1 + β) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) h1β.le
    linarith
  · have t1 : 1 ≤ β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_pos hβ 2, pow_pos hβ 3]
    have t2 : 0 ≤ β * ((mu n β - ⌊mu n β⌋₊) + (nu n β - ⌊nu n β⌋₊)) / (1 + β) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) h1β.le
    linarith

/-- For `n ≥ n₁(β)`, every optimal strategy of the second player bets after a check with
probability `φ` with card `d₁ = ⌊μ⌋ + 1` and `ψ` with card `d₂ = n - ⌊ν⌋`. -/
theorem bet_d1_d2 (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second K} (hy : OptY n β y) :
    y.bet (⌊mu n β⌋₊ + 1) = Int.fract (mu n β) ∧
      y.bet (n - ⌊nu n β⌋₊) = Int.fract (nu n β) := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have h := hyp_of_le hβ hn0
  obtain ⟨s1, s2⟩ := strict0 hβ hn0
  obtain ⟨s3, s4⟩ := strict1 hβ hn
  have hx := xn_optX hβ hn0
  obtain ⟨hs, hr⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  have hμ0 : 0 ≤ mu n β := by linarith [h.hμ1]
  have hν0 : 0 ≤ nu n β := le_trans (Nat.cast_nonneg _) h.hY
  rw [← Int.self_sub_floor, ← Int.self_sub_floor, floor_cast hμ0, floor_cast hν0]
  exact core h s3 s4 s1 s2 hy.1 hs hr

/-- With whole numbers `μ` and `ν` (and `n ≥ n₀(β)`), `y_n` does not randomise. -/
lemma yn_pure_any (hβ : 0 < β) (hn : n0 β ≤ n) (h1 : Int.fract (mu n β) = 0)
    (h2 : Int.fract (nu n β) = 0) : IsPure2 n (yn n β) := by
  have h := hyp_of_le hβ hn
  have hμ0 : 0 ≤ mu n β := by linarith [h.hμ1]
  obtain ⟨A, eμ⟩ : ∃ A : ℤ, mu n β = A := ⟨⌊mu n β⌋, by rw [← Int.self_sub_floor] at h1; linarith⟩
  obtain ⟨B, eν⟩ : ∃ B : ℤ, nu n β = B := ⟨⌊nu n β⌋, by rw [← Int.self_sub_floor] at h2; linarith⟩
  have hla := h.la_lt
  intro d hd
  obtain ⟨hd1, hdn⟩ := mem_Icc.1 hd
  refine ⟨?_, ?_⟩
  · have e : (n : K) - lam n β = ((n - A - B : ℤ) : K) := by
      rw [h.hla, eμ, eν]; push_cast; ring
    change ov ((n : K) - lam n β) n d = 0 ∨ ov ((n : K) - lam n β) n d = 1
    rw [e, show (n : K) = ((n : ℤ) : K) by simp]
    exact ov_int _ _ d
  · change ov 0 (mu n β) d + ov ((n : K) - nu n β) n d = 0 ∨
      ov 0 (mu n β) d + ov ((n : K) - nu n β) n d = 1
    have hle : mu n β ≤ (n : K) - nu n β := by linarith [h.hla]
    have hnn : (n : K) - nu n β ≤ n := by linarith [le_trans (Nat.cast_nonneg _) h.hY]
    have e1 := ov_add hμ0 hle d
    have e2 := ov_add (hμ0.trans hle) hnn d
    have e3 : ov 0 (n : K) d = 1 := by
      have q1 : (1 : K) ≤ d := by exact_mod_cast hd1
      have q2 : (d : K) ≤ n := by exact_mod_cast hdn
      unfold ov
      rw [min_eq_left q2, max_eq_left (show (0 : K) ≤ (d : K) - 1 by linarith)]
      norm_num
    have e4 : ov (mu n β) ((n : K) - nu n β) d = 0 ∨ ov (mu n β) ((n : K) - nu n β) d = 1 := by
      rw [show (n : K) - nu n β = ((n - B : ℤ) : K) by rw [eν]; push_cast; ring, eμ]
      exact ov_int _ _ d
    rcases e4 with e4 | e4
    · right; linarith
    · left; linarith

/-- Theorem 2: for `n ≥ n₁(β)`, the second player has an optimal strategy without
randomisation if and only if `μ` and `ν` are whole numbers. -/
theorem theorem2 (hβ : 0 < β) (hn : n1 β ≤ n) :
    (∃ y, IsPure2 n y ∧ OptY n β y) ↔ Int.fract (mu n β) = 0 ∧ Int.fract (nu n β) = 0 := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  refine ⟨fun ⟨y, hp, hy⟩ => ?_, fun ⟨h1, h2⟩ => ⟨_, yn_pure_any hβ hn0 h1 h2, yn_optY hβ hn0⟩⟩
  have h := hyp_of_le hβ hn0
  have hXY := h.hXY
  obtain ⟨e1, e2⟩ := bet_d1_d2 hβ hn hy
  have k1 := (hp (⌊mu n β⌋₊ + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).2
  have k2 := (hp (n - ⌊nu n β⌋₊) (mem_Icc.2 ⟨by omega, by omega⟩)).2
  rw [e1] at k1
  rw [e2] at k2
  refine ⟨k1.resolve_right fun h' => ?_, k2.resolve_right fun h' => ?_⟩
  · exact absurd (Int.fract_lt_one (mu n β)) (by rw [h']; exact lt_irrefl 1)
  · exact absurd (Int.fract_lt_one (nu n β)) (by rw [h']; exact lt_irrefl 1)

/-- Theorem 2, the strategy: with whole numbers `μ` and `ν`, `y_n` is optimal and pure. -/
theorem theorem2_yn (hβ : 0 < β) (hn : n0 β ≤ n) (h1 : Int.fract (mu n β) = 0)
    (h2 : Int.fract (nu n β) = 0) : IsPure2 n (yn n β) ∧ OptY n β (yn n β) :=
  ⟨yn_pure_any hβ hn h1 h2, yn_optY hβ hn⟩

/-- Theorem 2 for an irrational bet: `ν` is never a whole number, for `n ≥ 2`. -/
theorem nu_not_int (hβ : 0 < β) (hn : 2 ≤ n) (hirr : ∀ q : ℚ, β ≠ q) :
    Int.fract (nu n β) ≠ 0 := by
  intro h
  rw [← Int.self_sub_floor, sub_eq_zero] at h
  set B := ⌊nu n β⌋
  have h1β : (1 + β) ≠ 0 := by positivity
  have hm : (1 : K) ≤ (n : K) - 1 := by
    have : (2 : K) ≤ n := by exact_mod_cast hn
    linarith
  have hB : (B : K) ≠ 0 := by
    rw [← h]; unfold nu; exact div_ne_zero (by linarith) h1β
  apply hirr (((n : ℚ) - 1) / B - 1)
  have : (B : K) * (1 + β) = (n : K) - 1 := by rw [← h]; unfold nu; field_simp
  push_cast
  field_simp
  linarith

end theorem2

section rational

/-- A rational multiple of a whole number is whole if and only if its denominator divides the
whole number. -/
lemma fract_mul_nat_eq_zero (q : ℚ) (m : ℕ) : Int.fract (q * m) = 0 ↔ q.den ∣ m := by
  constructor
  · intro h
    rw [← Int.self_sub_floor, sub_eq_zero] at h
    have e : (q.num : ℚ) * m = ⌊q * m⌋ * q.den := by
      rw [← h, ← Rat.mul_den_eq_num]; ring
    have e' : q.num * (m : ℤ) = ⌊q * m⌋ * q.den := by exact_mod_cast e
    have hd : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨⌊q * m⌋, by rw [mul_comm, e']; ring⟩
    have hc : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact q.reduced
    exact Int.natCast_dvd_natCast.1 (hc.dvd_of_dvd_mul_right hd)
  · rintro ⟨k, rfl⟩
    rw [show q * ((q.den * k : ℕ) : ℚ) = ((q.num * k : ℤ) : ℚ) by
      push_cast; rw [← Rat.mul_den_eq_num]; ring]
    exact Int.fract_intCast _

/-- `D₂(β)`, the least common denominator of `h = β/((1+β)(2+β))` and `1 - k = 1/(1+β)`. -/
def D2 (β : ℚ) : ℕ := Nat.lcm (β / ((1 + β) * (2 + β))).den (1 / (1 + β)).den

/-- Theorem 2 for a rational bet: for `n ≥ n₁(β)`, the second player has an optimal strategy
without randomisation if and only if `n ≡ 1 (mod D₂(β))`. -/
theorem theorem2_rat {n : ℕ} {β : ℚ} (hβ : 0 < β) (hn : n1 β ≤ n) :
    (∃ y : Second ℚ, IsPure2 n y ∧ OptY n β y) ↔ D2 β ∣ n - 1 := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by
    have : (4 : ℚ) ≤ n := le_trans (by have : 0 < 2 / β := by positivity
                                       linarith) ((le_max_left _ _).trans hn0)
    exact_mod_cast (show (1 : ℚ) ≤ n by linarith)
  have em : mu n β = β / ((1 + β) * (2 + β)) * ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hn1]; unfold mu; push_cast; ring
  have en : nu n β = 1 / (1 + β) * ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hn1]; unfold nu; push_cast; ring
  rw [theorem2 hβ hn, D2, Nat.lcm_dvd_iff, em, en, fract_mul_nat_eq_zero, fract_mul_nat_eq_zero]

end rational

end Kuhn
