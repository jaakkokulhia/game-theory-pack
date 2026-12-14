import KuhnLean.LimRand.Statements

/-!
# Theorem `thm:worth`(a): the strategy with totals that are multiples of `1/k`

The strategy of the proof is `xS n a s t` (the shape of `x_n`): with the cards as the intervals
`[c-1, c]`, the first player bets on `[0, a]`, checks and folds on `[a, s]`, checks and calls on
`[s, t]` and bets on `[t, n]`. In the notation of the paper `a = b_L`, `s = d₂ - 1 - k_M` and
`t = n - b_H`; when `ka`, `ks` and `kt` are whole numbers its behavioural probabilities are
multiples of `1/k` (`behav_xS`).

* `Par n X Y a s t`: `0 ≤ a ≤ X`, `X + 1 ≤ s ≤ n - Y - 1` and `n - Y ≤ t ≤ n` (with `d₁ = X + 1`,
  `d₂ = n - Y`).
* `w_d1`, `w_d2`, `w_low`, ...: the values of `w` card by card. At the card where the folding and
  the calling meet, `w ≥ 0`, and above `t`, `w ≤ 0`, whatever the lengths of the runs.
* `Lx_xS`: `L(x) = 0`; `z_term_xS`: the terms of `R(x)` in `z` vanish when `β(n - t) = (2+β)a`;
  `Rx_xS_le`: `R(x) ≤ W₁²/4 + |W₁| + W₂²/(4β) + |W₂|` when `|W₁| ≤ 2(d₁ - a)`.
-/

namespace LimRand.WorthA

open Kuhn Finset KNGaps.KuhnWorthBets

/-- The conditions on the boundaries of the strategy `xS n a s t`. -/
structure Par (n X Y : ℕ) (a s t : ℝ) : Prop where
  a0 : 0 ≤ a
  aX : a ≤ X
  s1 : (X : ℝ) + 1 ≤ s
  s2 : s ≤ (n : ℝ) - Y - 1
  t1 : (n : ℝ) - Y ≤ t
  t2 : t ≤ n

section w

variable {n X Y : ℕ} {β a s t : ℝ}

lemma ww_xS {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ww n β (xS n a s t) d =
      β * (len (d : ℝ) n s t - len 0 ((d : ℝ) - 1) s t) - 2 * len (d : ℝ) n a s := by
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd1, hi_ov _ _ hdn]

/-- `w` at the cards up to `d₁`. -/
lemma w_le_d1 (hp : Par n X Y a s t) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X + 1) :
    ww n β (xS n a s t) d = β * (t - s) - 2 * (s - max (d : ℝ) a) := by
  have hdK : (d : ℝ) ≤ X + 1 := by exact_mod_cast hd
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have ht2 := hp.t2
  have hdn : d ≤ n := by
    have : (d : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [ww_xS hd1 hdn, len_inner (by linarith) (by linarith) ht2, len_left (by linarith)]
  rcases le_total a (d : ℝ) with h | h
  · rw [len_low h (by linarith) (by linarith), max_eq_left h]; ring
  · rw [len_inner h (by linarith [hp.aX]) (by linarith), max_eq_right h]; ring

lemma w_d1 (hp : Par n X Y a s t) :
    ww n β (xS n a s t) (X + 1) = β * (t - s) - 2 * (s - (X + 1)) := by
  rw [w_le_d1 hp (by omega) le_rfl, max_eq_left (by push_cast; linarith [hp.aX])]
  push_cast; ring

/-- `w(d₁ - i) = W₁ - 2i` down to the card where the betting starts. -/
lemma w_low (hp : Par n X Y a s t) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X + 1) (ha : a ≤ d) :
    ww n β (xS n a s t) d = ww n β (xS n a s t) (X + 1) - 2 * ((X : ℝ) + 1 - d) := by
  rw [w_le_d1 hp hd1 hd, w_d1 hp, max_eq_left ha]; ring

/-- Below that, `w = W₁ - 2(d₁ - a)`. -/
lemma w_lowB (hp : Par n X Y a s t) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X + 1) (ha : (d : ℝ) ≤ a) :
    ww n β (xS n a s t) d = ww n β (xS n a s t) (X + 1) - 2 * ((X : ℝ) + 1 - a) := by
  rw [w_le_d1 hp hd1 hd, w_d1 hp, max_eq_right ha]; ring

/-- `w(d₁ + i) = W₁ + 2i` while the cards fold. -/
lemma w_midF (hp : Par n X Y a s t) {d : ℕ} (hd1 : X + 1 ≤ d) (hds : (d : ℝ) ≤ s) :
    ww n β (xS n a s t) d = ww n β (xS n a s t) (X + 1) + 2 * ((d : ℝ) - (X + 1)) := by
  have hdK : (X : ℝ) + 1 ≤ d := by exact_mod_cast hd1
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hs2 := hp.s2; have ht1 := hp.t1; have ht2 := hp.t2; have haX := hp.aX
  have hdn : d ≤ n := by
    have : (d : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [ww_xS (by omega) hdn, len_inner hds (by linarith) ht2, len_left (by linarith),
    len_low (by linarith) hds (by linarith), w_d1 hp]
  ring

lemma w_d2 (hp : Par n X Y a s t) (hYn : Y < n) :
    ww n β (xS n a s t) (n - Y) = β * (t + s + 1 - 2 * ((n : ℝ) - Y)) := by
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have ht2 := hp.t2
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hc : ((n - Y : ℕ) : ℝ) = n - Y := Nat.cast_sub hYn.le
  rw [ww_xS (by omega) (by omega), hc, len_low (by linarith) (by linarith) ht2,
    len_high (by linarith) (by linarith) (by linarith), len_right (by linarith)]
  ring

/-- `w(d₂ - i) = W₂ + 2βi` while the cards call. -/
lemma w_midK (hp : Par n X Y a s t) (hYn : Y < n) {d : ℕ} (hds : s ≤ (d : ℝ) - 1)
    (hd : d + Y ≤ n) :
    ww n β (xS n a s t) d = ww n β (xS n a s t) (n - Y) + 2 * β * ((n : ℝ) - Y - d) := by
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have ht2 := hp.t2
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hdK : (d : ℝ) + Y ≤ n := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  rw [ww_xS hd1 (by omega), len_low (by linarith) (by linarith) ht2,
    len_high (by linarith) (by linarith) (by linarith), len_right (by linarith), w_d2 hp hYn]
  ring

/-- At the card where the folding and the calling meet, `w ≥ 0`. -/
lemma w_midT {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (h1 : (d : ℝ) - 1 ≤ s)
    (h2 : s ≤ d) (hβ : 0 < β) : 0 ≤ ww n β (xS n a s t) d := by
  rw [ww_xS hd1 hdn, len_left h1, len_right h2]
  have := len_nonneg (d : ℝ) n s t
  nlinarith

/-- `w(d₂ + i) = W₂ - 2βi` while the cards call. -/
lemma w_topK (hp : Par n X Y a s t) (hYn : Y < n) {d : ℕ} (hd : n ≤ d + Y) (hdt : (d : ℝ) ≤ t)
    (hdn : d ≤ n) :
    ww n β (xS n a s t) d = ww n β (xS n a s t) (n - Y) - 2 * β * ((d : ℝ) - (n - Y)) := by
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have ht2 := hp.t2
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hdK : (n : ℝ) ≤ d + Y := by exact_mod_cast hd
  rw [ww_xS (by omega) hdn, len_low (by linarith) hdt ht2,
    len_high (by linarith) (by linarith) (by linarith), len_right (by linarith), w_d2 hp hYn]
  ring

/-- Where the cards bet above `t`, `w ≤ 0`. -/
lemma w_topB (hp : Par n X Y a s t) (hYn : Y < n) {d : ℕ} (hd : n ≤ d + Y) (htd : t ≤ (d : ℝ))
    (hdn : d ≤ n)
    (hβ : 0 < β) : ww n β (xS n a s t) d ≤ 0 := by
  have hs2 := hp.s2
  have hdK : (n : ℝ) ≤ d + Y := by exact_mod_cast hd
  rw [ww_xS (by omega) hdn, len_right htd, len_right (show s ≤ (d : ℝ) by linarith)]
  have := len_nonneg 0 ((d : ℝ) - 1) s t
  nlinarith

end w

/-! ### The strategy, `L(x) = 0` and the bound of `R(x)` -/

section bound

variable {n X Y L : ℕ} {β μ ν la π σ θ a s t : ℝ}

lemma ov_zero_left {u v : ℝ} {c : ℕ} (h : (c : ℝ) ≤ u) : ov u v c = 0 := by
  rw [ov_eq_len]; exact len_left h

lemma ov_zero_right {u v : ℝ} {c : ℕ} (h : v ≤ (c : ℝ) - 1) : ov u v c = 0 := by
  rw [ov_eq_len]; exact len_right h

lemma ov_full {u v : ℝ} {c : ℕ} (h1 : u ≤ (c : ℝ) - 1) (h2 : (c : ℝ) ≤ v) : ov u v c = 1 := by
  rw [ov_eq_len, len_outer h1 (by linarith) h2]; ring

lemma xS_sum (hp : Par n X Y a s t) {c : ℕ} (hc : c ∈ Icc 1 n) :
    (xS n a s t).bet c + (xS n a s t).call c + (xS n a s t).fold c = 1 := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hc
  have h1' : (1 : ℝ) ≤ c := by exact_mod_cast h1
  have h2' : (c : ℝ) ≤ n := by exact_mod_cast h2
  have hs1 := hp.s1; have hs2 := hp.s2; have ht2 := hp.t2; have haX := hp.aX; have ht1 := hp.t1
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  simp only [xS]
  rw [show ov 0 a c + ov t n c + ov s t c + ov a s c =
      ((ov 0 a c + ov a s c) + ov s t c) + ov t n c by ring,
    ov_add hp.a0 (by linarith) c, ov_add (by linarith) (by linarith) c,
    ov_add (by linarith) ht2 c, ov_full (by linarith) h2']

lemma xS_isFirst (hp : Par n X Y a s t) : IsFirst n (xS n a s t) := fun _ hc =>
  ⟨add_nonneg (ov_nonneg _ _ _) (ov_nonneg _ _ _), ov_nonneg _ _ _, ov_nonneg _ _ _, xS_sum hp hc⟩

lemma Lcard_zero {M WB WK WF b c f : ℝ} (hs : b + c + f = 1) (hb : b = 0 ∨ WB = M)
    (hc : c = 0 ∨ WK = M) (hf : f = 0 ∨ WF = M) : M - (b * WB + c * WK + f * WF) = 0 := by
  have e : M - (b * WB + c * WK + f * WF) = b * (M - WB) + c * (M - WK) + f * (M - WF) := by
    linear_combination (-M) * hs
  rw [e]
  rcases hb with h1 | h1 <;> rcases hc with h2 | h2 <;> rcases hf with h3 | h3 <;>
    simp [h1, h2, h3]

/-- Every action of the strategy is a best reply to `y_n`: `L(x) = 0`. -/
theorem Lx_xS (h : Hyp n β μ ν la π σ θ X Y L) (hp : Par n X Y a s t) :
    Lx n β (yS n μ ν la) (xS n a s t) = 0 := by
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨hmx, hB, hK, hF⟩ := his h hc
  have hXY := h.hXY
  obtain ⟨hc1, hcn⟩ := mem_Icc.1 hc
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have haX := hp.aX
  unfold Lcard
  rw [hmx]
  refine Lcard_zero (xS_sum hp hc) ?_ ?_ ?_
  · rcases (by omega : c ≤ X + 1 ∨ n < c + Y ∨ (X + 2 ≤ c ∧ c + Y ≤ n)) with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inr (hB (Or.inl h1))
    · exact Or.inr (hB (Or.inr h1))
    · left
      have k1 : (X : ℝ) + 2 ≤ c := by exact_mod_cast h1
      have k2 : (c : ℝ) + Y ≤ n := by exact_mod_cast h2
      simp only [xS]
      rw [ov_zero_right (by linarith), ov_zero_left (by linarith)]; ring
  · rcases (by omega : c ≤ X + 1 ∨ X + 2 ≤ c) with h1 | h1
    · left
      have k1 : (c : ℝ) ≤ X + 1 := by exact_mod_cast h1
      exact ov_zero_left (by linarith)
    · exact Or.inr (hK h1)
  · rcases (by omega : c + Y < n ∨ n ≤ c + Y) with h1 | h1
    · exact Or.inr (hF h1)
    · left
      have k1 : (n : ℝ) ≤ c + Y := by exact_mod_cast h1
      exact ov_zero_right (by linarith)

/-- If `β(n - t) = (2+β)a`, then `z > 0` only where `y_n` folds and `z < 0` only where it calls:
the terms of `R(x)` in `z` vanish. -/
lemma z_term_xS (h : Hyp n β μ ν la π σ θ X Y L) (hp : Par n X Y a s t)
    (hz : β * ((n : ℝ) - t) = (2 + β) * a) {d : ℕ} (hd : d ∈ Icc 1 n) :
    (yS n μ ν la).call d * max 0 (zz n β (xS n a s t) d) +
      (1 - (yS n μ ν la).call d) * max 0 (-zz n β (xS n a s t) d) = 0 := by
  have hβ := h.hβ
  obtain ⟨hd1, hdn⟩ := mem_Icc.1 hd
  set x : First ℝ := xS n a s t with hx
  have bet01 : ∀ c, 0 ≤ x.bet c := fun c => add_nonneg (ov_nonneg _ _ _) (ov_nonneg _ _ _)
  have hXL := h.hXL
  have hYL : Y + 1 ≤ L := by
    have : (Y : ℝ) + 1 < L + 1 := by linarith [h.hY, h.hla, h.hμ1, h.hL']
    have : ((Y + 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  have zmono : ∀ e, 1 ≤ e → e < n → zz n β x (e + 1) ≤ zz n β x e := fun e h1 h2 => by
    rw [zz_succ x h1 h2]
    have := mul_nonneg hβ.le (bet01 (e + 1))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + β) (bet01 e)
    linarith
  have z0 : zz n β x (n - L) = 0 := by
    have hc : ((n - L : ℕ) : ℝ) = n - L := Nat.cast_sub (by omega)
    have k1 : (X : ℝ) + L + 2 ≤ n := by exact_mod_cast hXL
    have k2 : (Y : ℝ) + 1 ≤ L := by exact_mod_cast hYL
    have haX := hp.aX; have ht1 := hp.t1; have ha0 := hp.a0
    rw [hx, zz, hi_xSbet (by omega), lo_xSbet (by omega), hc,
      len_right (show a ≤ (n : ℝ) - L by linarith), len_inner (by linarith) hp.t2 le_rfl,
      len_inner le_rfl ha0 (show a ≤ (n : ℝ) - L - 1 by linarith),
      len_left (show (n : ℝ) - L - 1 ≤ t by linarith)]
    linarith
  have a1 : 0 < (yS n μ ν la).call d → zz n β x d ≤ 0 := fun hp' => by
    have := yS_call_pos h hp'
    rw [← z0]
    exact chain_ge zmono (show 1 ≤ n - L by omega) (show n - L ≤ d by omega) hdn
  have a2 : (yS n μ ν la).call d < 1 → 0 ≤ zz n β x d := fun hp' => by
    have := yS_call_lt h hdn hp'
    rw [← z0]
    exact chain_ge zmono hd1 (show d ≤ n - L by omega) (by omega)
  have g0 : 0 ≤ (yS n μ ν la).call d := ov_nonneg _ _ _
  have g1 : (yS n μ ν la).call d ≤ 1 := ov_le_one _ _ _
  rcases lt_trichotomy (zz n β x d) 0 with hz' | hz' | hz'
  · have e : (yS n μ ν la).call d = 1 :=
      le_antisymm g1 (not_lt.1 fun hp' => absurd (a2 hp') (not_le.2 hz'))
    rw [e, max_eq_left hz'.le]; ring
  · rw [hz']; simp
  · have e : (yS n μ ν la).call d = 0 :=
      le_antisymm (not_lt.1 fun hp' => absurd (a1 hp') (not_le.2 hz')) g0
    rw [e, max_eq_left (show -zz n β x d ≤ 0 by linarith)]; ring

/-- **The bound of `R(x)`.** If `β(n - t) = (2+β)a` and `|W₁| ≤ 2(d₁ - a)`, then
`R(x) ≤ W₁²/4 + |W₁| + W₂²/(4β) + |W₂|` with `W₁ = w(d₁)` and `W₂ = w(d₂)`. -/
theorem Rx_xS_le (h : Hyp n β μ ν la π σ θ X Y L) (hp : Par n X Y a s t)
    (hz : β * ((n : ℝ) - t) = (2 + β) * a) {W1 W2 : ℝ}
    (e1 : ww n β (xS n a s t) (X + 1) = W1) (e2 : ww n β (xS n a s t) (n - Y) = W2)
    (hW1 : |W1| ≤ 2 * ((X : ℝ) + 1 - a)) :
    Rx n β (xS n a s t) (yS n μ ν la) ≤ W1 ^ 2 / 4 + |W1| + W2 ^ 2 / (4 * β) + |W2| := by
  have hβ := h.hβ
  have h2β : 0 < 2 * β := by linarith
  have hXY := h.hXY
  have hYn : Y < n := by omega
  set x : First ℝ := xS n a s t with hx
  set y : Second ℝ := yS n μ ν la with hy
  set f : ℕ → ℝ := fun d => y.bet d * max 0 (ww n β x d) + (1 - y.bet d) * max 0 (-ww n β x d)
    with hf
  have hR : Rx n β x y = ∑ d ∈ Ioc 0 n, f d := by
    rw [show Ioc 0 n = Icc 1 n by ext d; simp only [mem_Icc, mem_Ioc]; omega, Rx]
    refine sum_congr rfl fun d hd => ?_
    have := z_term_xS h hp hz hd
    simp only [Rcard, hf]
    rw [← hx, ← hy] at this
    linarith
  have hsplit : ∑ d ∈ Ioc 0 n, f d = ∑ d ∈ Ioc 0 X, f d + f (X + 1) +
      ∑ d ∈ Ioc (X + 1) (n - Y - 1), f d + f (n - Y) + ∑ d ∈ Ioc (n - Y) n, f d := by
    have i2 : ∑ d ∈ Ioc 0 (n - Y), f d = ∑ d ∈ Ioc 0 (n - Y - 1), f d + f (n - Y) := by
      have := sum_Ioc_succ_top (show 0 ≤ n - Y - 1 by omega) f
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [← sum_Ioc_consecutive f (Nat.zero_le (n - Y)) (Nat.sub_le n Y), i2,
      ← sum_Ioc_consecutive f (Nat.zero_le (X + 1)) (show X + 1 ≤ n - Y - 1 by omega),
      sum_Ioc_succ_top (Nat.zero_le X)]
  -- below `d₁`
  have s1 : ∑ d ∈ Ioc 0 X, f d ≤ (max 0 W1) ^ 2 / (2 * 2) := by
    refine rho_down (by norm_num) (Nat.zero_le X) fun d hd1 hd2 => ?_
    simp only [hf]
    rw [hy, yS_bet_low h hd1 hd2, one_mul, sub_self, zero_mul, add_zero]
    rcases le_total a (d : ℝ) with hb | hb
    · rw [hx, w_low hp (by omega) (by omega) hb, ← hx, e1]
    · have hneg : ww n β x d ≤ 0 := by
        rw [hx, w_lowB hp (by omega) (by omega) hb, ← hx, e1]
        linarith [le_abs_self W1]
      rw [max_eq_left hneg]
      exact le_max_left _ _
  -- at `d₁`
  have s2 : f (X + 1) ≤ |W1| := by
    simp only [hf]
    rw [e1, hy, yS_bet_d1 h]
    exact mix_le (by linarith [h.hX]) (by linarith [h.hX'])
  -- between `d₁` and `d₂`
  have s3 : ∑ d ∈ Ioc (X + 1) (n - Y - 1), f d ≤
      (max 0 (-W1)) ^ 2 / (2 * 2) + (max 0 (-W2)) ^ 2 / (2 * (2 * β)) := by
    have hle : ∀ d ∈ Ioc (X + 1) (n - Y - 1), f d ≤
        max 0 (-W1 - 2 * ((d : ℝ) - ((X + 1 : ℕ) : ℝ))) +
          max 0 (-W2 - 2 * β * (((n - Y - 1 : ℕ) : ℝ) + 1 - d)) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Ioc.1 hd
      simp only [hf]
      rw [hy, yS_bet_mid h (by omega) (by omega), zero_mul, zero_add, sub_zero, one_mul]
      rcases le_or_gt (d : ℝ) s with hc | hc
      · rw [hx, w_midF hp (by omega) hc, ← hx, e1]
        refine le_add_of_le_of_nonneg (le_of_eq ?_) (le_max_left _ _)
        congr 1; push_cast; ring
      rcases le_or_gt s ((d : ℝ) - 1) with hc' | hc'
      · rw [hx, w_midK hp hYn hc' (by omega), ← hx, e2]
        refine le_add_of_nonneg_of_le (le_max_left _ _) (le_of_eq ?_)
        congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · have hpos : 0 ≤ ww n β x d := by
          rw [hx]; exact w_midT (by omega) (by omega) hc'.le hc.le hβ
        rw [max_eq_left (by linarith : -ww n β x d ≤ 0)]
        exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    refine (sum_le_sum hle).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (rho_up (by norm_num) (by omega) fun d _ _ => le_rfl)
      (rho_down h2β (by omega) fun d _ _ => le_rfl)
  -- at `d₂`
  have s4 : f (n - Y) ≤ |W2| := by
    simp only [hf]
    rw [e2, hy, yS_bet_d2 h (by omega)]
    exact mix_le (by linarith [h.hY]) (by linarith [h.hY'])
  -- above `d₂`
  have s5 : ∑ d ∈ Ioc (n - Y) n, f d ≤ (max 0 W2) ^ 2 / (2 * (2 * β)) := by
    refine rho_up h2β (Nat.sub_le n Y) fun d hd1 hd2 => ?_
    simp only [hf]
    rw [hy, yS_bet_top h (by omega) hd2, one_mul, sub_self, zero_mul, add_zero]
    rcases le_total (d : ℝ) t with hb | hb
    · rw [hx, w_topK hp hYn (by omega) hb hd2, ← hx, e2, Nat.cast_sub hYn.le]
    · have hneg : ww n β x d ≤ 0 := by
        rw [hx]; exact w_topB hp hYn (by omega) hb hd2 hβ
      rw [max_eq_left hneg]
      exact le_max_left _ _
  have r1 := rho_halves W1 (2 * 2)
  have r2 := rho_halves W2 (2 * (2 * β))
  rw [hR, hsplit]
  have c1 : W1 ^ 2 / (2 * 2) = W1 ^ 2 / 4 := by norm_num
  have c2 : W2 ^ 2 / (2 * (2 * β)) = W2 ^ 2 / (4 * β) := by congr 1; ring
  linarith

end bound

/-! ### Probabilities that are multiples of `1/k` -/

section grid

lemma zero_grid (k : ℕ) : (0 : ℝ) ∈ grid k := ⟨0, Nat.zero_le _, by simp⟩

lemma one_grid {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ∈ grid k :=
  ⟨k, le_rfl, by rw [div_self (by positivity)]⟩

/-- The part of a card in an interval whose ends are multiples of `1/k` is a multiple of `1/k`. -/
lemma ov_grid {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : ∃ i : ℤ, (k : ℝ) * u = i)
    (hv : ∃ i : ℤ, (k : ℝ) * v = i) (c : ℕ) : ov u v c ∈ grid k := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨i', hi'⟩ := hv
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set m : ℤ := max 0 (min ((k : ℤ) * c) i' - max ((k : ℤ) * c - k) i) with hm
  have e : (k : ℝ) * ov u v c = m := by
    rw [hm, ov]
    push_cast
    rw [mul_max_of_nonneg _ _ hk'.le, mul_sub, mul_min_of_nonneg _ _ hk'.le,
      mul_max_of_nonneg _ _ hk'.le, hi, hi', mul_zero, mul_sub, mul_one]
  have h0 := ov_nonneg u v c
  have h1 := ov_le_one u v c
  have m0 : 0 ≤ m := le_max_left _ _
  have mk : m ≤ k := by
    have : (m : ℝ) ≤ k := by rw [← e]; nlinarith
    exact_mod_cast this
  refine ⟨m.toNat, by omega, ?_⟩
  have e2 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg m0
  rw [e2, ← e]
  field_simp

variable {n X Y : ℕ} {a s t : ℝ}

/-- If `ka`, `ks` and `kt` are whole numbers, the behavioural probabilities of `xS n a s t` are
multiples of `1/k`: it bets or folds with the cards up to `d₁`, calls or folds with the cards
from `d₁ + 1` to `d₂` and bets or calls with the cards above `d₂`. -/
theorem behav_xS (hp : Par n X Y a s t) {k : ℕ} (hk : 1 ≤ k) (ha : ∃ i : ℤ, (k : ℝ) * a = i)
    (hs : ∃ i : ℤ, (k : ℝ) * s = i) (ht : ∃ i : ℤ, (k : ℝ) * t = i) :
    Behav1 n (grid k) (xS n a s t) := by
  have h0 : ∃ i : ℤ, (k : ℝ) * 0 = i := ⟨0, by simp⟩
  have hn : ∃ i : ℤ, (k : ℝ) * n = i := ⟨k * n, by push_cast; ring⟩
  intro c hc
  have hsum := xS_sum hp hc
  obtain ⟨hc1, hcn⟩ := mem_Icc.1 hc
  have hs1 := hp.s1; have hs2 := hp.s2; have ht1 := hp.t1; have haX := hp.aX
  simp only [xS] at hsum ⊢
  rcases (by omega : c ≤ X + 1 ∨ (X + 2 ≤ c ∧ c + Y ≤ n) ∨ n < c + Y) with h1 | ⟨h1, h2⟩ | h1
  · have k1 : (c : ℝ) ≤ X + 1 := by exact_mod_cast h1
    have z1 : ov t n c = 0 := ov_zero_left (by linarith)
    have z2 : ov s t c = 0 := ov_zero_left (by linarith)
    refine ⟨ov 0 a c, ov_grid hk h0 ha c, 0, zero_grid k, by rw [z1, add_zero], by rw [z2]; ring,
      ?_⟩
    rw [z1, z2] at hsum
    linarith
  · have k1 : (X : ℝ) + 2 ≤ c := by exact_mod_cast h1
    have k2 : (c : ℝ) + Y ≤ n := by exact_mod_cast h2
    have z1 : ov 0 a c = 0 := ov_zero_right (by linarith)
    have z2 : ov t n c = 0 := ov_zero_left (by linarith)
    refine ⟨0, zero_grid k, ov s t c, ov_grid hk hs ht c, by rw [z1, z2]; ring, by ring, ?_⟩
    rw [z1, z2] at hsum
    linarith
  · have k1 : (n : ℝ) < c + Y := by exact_mod_cast h1
    have k1' : (n : ℝ) + 1 ≤ c + Y := by exact_mod_cast h1
    have z1 : ov 0 a c = 0 := ov_zero_right (by linarith)
    have z2 : ov a s c = 0 := ov_zero_right (by linarith)
    refine ⟨ov t n c, ov_grid hk ht hn c, 1, one_grid hk, by rw [z1, zero_add], ?_,
      by rw [z2]; ring⟩
    rw [z1, z2] at hsum
    linarith

end grid

/-! ### The choice of `t` and `j`, and the certificate -/

section cert

/-- **Theorem `thm:worth`(a), as a certificate.** For every rational bet `β > 0`, every `k ≥ 1` and
every `n ≥ n₃(β)`, the first player has a strategy with `k` outcomes that wins at least
`n(n-1)V(n) - C₁(β, k)` over the `n(n-1)` deals against every strategy of the second player. -/
theorem cert_ak {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n3 β ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    n0 (β : ℝ) ≤ n ∧ ∃ x : First ℝ, IsFirst n x ∧ Behav1 n (grid k) x ∧
      ∀ y, IsSecond n y → valueSum n (β : ℝ) - (C1k β k : ℝ) ≤ payoff n (β : ℝ) x y := by
  have hN := (N3_iff_le hβ).2 hn
  have hb : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.2 hβ
  have hn0 : n0 (β : ℝ) ≤ n := by
    rw [cast_n0]
    have h1 : n0 β ≤ (n : ℚ) := (le_max_left _ _).trans hN.ge_n1
    exact_mod_cast h1
  refine ⟨hn0, ?_⟩
  have h := hyp_of_le hb hn0
  obtain ⟨hX1, hY1, hM3⟩ := groups hb hn0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (0 : ℝ) < 2 + 2 * (β : ℝ) := by linarith
  have h2 : (0 : ℝ) < 2 + (β : ℝ) := by linarith
  -- the constants in `ℝ`
  have hr : (β : ℝ) * rr β = (2 + (β : ℝ)) * pp β := by exact_mod_cast beta_mul_rr hβ
  have hA : (pp β : ℝ) + rr β = 2 * (AA β : ℝ) := by exact_mod_cast pp_add_rr hβ
  have hA0 : (0 : ℝ) ≤ (AA β : ℝ) := by exact_mod_cast (AA_pos hβ).le
  have hδ : (2 + 2 * (β : ℝ)) * (del β : ℝ) = (2 + (β : ℝ)) * (1 / 2 + (AA β : ℝ)) := by
    have e : (2 + 2 * β) * del β = (2 + β) * (1 / 2 + AA β) := by
      rw [del]; field_simp
    have e' := congrArg (Rat.cast : ℚ → ℝ) e
    push_cast at e'
    exact e'
  -- the four inequalities
  have I1 : 1 + (2 - (β : ℝ)) / (2 + 2 * β) + (del β : ℝ) ≤ nu n (β : ℝ) - mu n (β : ℝ) := by
    have i := hN.i1
    rw [one_sub_tE hβ] at i
    have i' := (Rat.cast_le (K := ℝ)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu, nu]; field_simp; ring
  have I2 : 1 + (2 + (β : ℝ)) / 4 + β / (2 + 2 * β) + β * (del β : ℝ) / (2 + β) ≤
      β * mu n (β : ℝ) / (2 + β) := by
    have i := hN.i2
    rw [tH_sub_tA hβ] at i
    have i' := (Rat.cast_le (K := ℝ)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  have I3 : 2 + (β : ℝ) + (2 + 2 * β) * ((AA β : ℝ) + (del β : ℝ)) ≤
      2 * (1 + β) * mu n (β : ℝ) := by
    have i := hN.i3
    rw [tG] at i
    have i' := (Rat.cast_le (K := ℝ)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  have I4 : (AA β : ℝ) + (del β : ℝ) + β / (2 + 2 * β) ≤ β * mu n (β : ℝ) := by
    have i := hN.i4
    rw [tG] at i
    have i' := (Rat.cast_le (K := ℝ)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  set X := ⌊mu n (β : ℝ)⌋₊ with hXdef
  set Y := ⌊nu n (β : ℝ)⌋₊ with hYdef
  set M : ℝ := (n : ℝ) - Y - X - 2 with hMdef
  -- the choice of `t` and `j` (here `t'`)
  obtain ⟨t', j, hj, hW⟩ := choice (Y := (k : ℝ) * Y)
    (M := (k : ℝ) * M - ((k : ℝ) - 1) * β / 2) hb (one_le_pp hβ) hr hA
  set B : ℝ := (rr β : ℝ) * t' / k with hB
  set jj : ℝ := (j : ℝ) / k with hjj
  set bL : ℝ := (pp β : ℝ) * t' / k with hbL
  set W1 : ℝ := (2 + 2 * (β : ℝ)) * Y - (2 + 2 * β) * B + (2 + β) * jj + β - 2 * M with hW1
  have eW : W1 = ((2 + 2 * (β : ℝ)) * ((k : ℝ) * Y) - (2 + 2 * β) * ((rr β : ℝ) * t') +
      (2 + β) * j + β - 2 * ((k : ℝ) * M - ((k : ℝ) - 1) * β / 2)) / k := by
    rw [hW1, hB, hjj]; field_simp; ring
  have hWk : |W1| ≤ (2 + (β : ℝ)) / (2 * k) := by
    rw [eW, abs_div, abs_of_pos hk', div_le_div_iff₀ hk' (by positivity)]
    nlinarith
  have hWb : |W1| ≤ (2 + (β : ℝ)) / 2 :=
    hWk.trans (div_le_div_of_nonneg_left h2.le (by norm_num) (by linarith))
  have hjk : |jj| ≤ (AA β : ℝ) / k := by
    rw [hjj, abs_div, abs_of_pos hk']
    exact div_le_div_of_nonneg_right hj hk'.le
  have hjA : |jj| ≤ (AA β : ℝ) := hjk.trans (div_le_self hA0 hk1)
  have hz : (β : ℝ) * B = (2 + β) * bL := by
    rw [hB, hbL]; field_simp; linear_combination (t' : ℝ) * hr
  have hm := rest_eq h
  obtain ⟨g1, g2, g3, g4⟩ := bounds (φ := mu n (β : ℝ) - X) (ψ := nu n (β : ℝ) - Y)
    (T := (Y : ℝ)) (M := M) hb h.hμν (by linarith [h.hX]) (by linarith [h.hX'])
    (by linarith [h.hY]) (by linarith [h.hY']) (by ring) (by rw [hMdef]; linear_combination hm)
    hδ hz hjA hWb I1 I2 I3 I4
  -- the strategy
  set kM : ℝ := Y - B + jj with hkM
  have hp : Par n X Y bL ((n : ℝ) - Y - 1 - kM) ((n : ℝ) - B) := by
    have hX' := h.hX'
    obtain ⟨j1, j2⟩ := abs_le.1 hjA
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < (2 + (β : ℝ)) * bL := by rw [← hz]; positivity
      exact (pos_of_mul_pos_right this h2.le).le
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  set x : First ℝ := xS n bL ((n : ℝ) - Y - 1 - kM) ((n : ℝ) - B) with hx
  have hXY := h.hXY
  have hYn : Y < n := by omega
  have e1 : ww n (β : ℝ) x (X + 1) = W1 := by
    rw [hx, w_d1 hp, hW1, hkM, hMdef]; ring
  have e2 : ww n (β : ℝ) x (n - Y) = -((β : ℝ) * jj) := by
    rw [hx, w_d2 hp hYn, hkM]; ring
  have hWa : |W1| ≤ 2 * ((X : ℝ) + 1 - bL) := by
    have := h.hX'
    linarith
  have hR : Rx n (β : ℝ) x (yn n β) ≤
      W1 ^ 2 / 4 + |W1| + (-((β : ℝ) * jj)) ^ 2 / (4 * β) + |-((β : ℝ) * jj)| :=
    Rx_xS_le h hp (by rw [← hz]; ring) e1 e2 hWa
  have hL : Lx n (β : ℝ) (yn n β) x = 0 := Lx_xS h hp
  -- the grid
  have hg : Behav1 n (grid k) x := by
    refine behav_xS hp hk ⟨pp β * t', ?_⟩ ⟨k * (n - Y - 1) - k * Y + rr β * t' - j, ?_⟩
      ⟨k * n - rr β * t', ?_⟩
    · rw [hbL]; push_cast; field_simp
    · rw [hkM, hB, hjj]; push_cast; field_simp; ring
    · rw [hB]; push_cast; field_simp
  refine ⟨x, xS_isFirst hp, hg, fun y hy => le_trans ?_ (guar_le x hy)⟩
  rw [guar_eq_opt hb hn0 x (yn_optY hb hn0), hL]
  -- the constant
  have aW2 : |-((β : ℝ) * jj)| ≤ (β : ℝ) * (AA β : ℝ) / k := by
    rw [abs_neg, abs_mul, abs_of_pos hb, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hjk hb.le
  have q1 : W1 ^ 2 / 4 ≤ ((2 + (β : ℝ)) ^ 2 / 16) / k ^ 2 := by
    have : W1 ^ 2 ≤ ((2 + (β : ℝ)) / (2 * k)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hWk 2
    calc W1 ^ 2 / 4 ≤ ((2 + (β : ℝ)) / (2 * k)) ^ 2 / 4 :=
          div_le_div_of_nonneg_right this (by norm_num)
      _ = ((2 + (β : ℝ)) ^ 2 / 16) / k ^ 2 := by field_simp; ring
  have q2 : (-((β : ℝ) * jj)) ^ 2 / (4 * β) ≤ ((β : ℝ) * (AA β : ℝ) ^ 2 / 4) / k ^ 2 := by
    have : (-((β : ℝ) * jj)) ^ 2 ≤ ((β : ℝ) * (AA β : ℝ) / k) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) aW2 2
    calc (-((β : ℝ) * jj)) ^ 2 / (4 * β) ≤ ((β : ℝ) * (AA β : ℝ) / k) ^ 2 / (4 * β) :=
          div_le_div_of_nonneg_right this (by positivity)
      _ = ((β : ℝ) * (AA β : ℝ) ^ 2 / 4) / k ^ 2 := by field_simp
  have hC : (C1k β k : ℝ) = ((2 + (β : ℝ)) / 2 + β * (AA β : ℝ)) / k +
      ((2 + (β : ℝ)) ^ 2 / 16 + β * (AA β : ℝ) ^ 2 / 4) / k ^ 2 := by
    rw [C1k]; push_cast; ring
  have q3 : ((2 + (β : ℝ)) / 2 + β * (AA β : ℝ)) / k =
      (2 + (β : ℝ)) / (2 * k) + (β : ℝ) * (AA β : ℝ) / k := by field_simp
  have q4 : ((2 + (β : ℝ)) ^ 2 / 16 + β * (AA β : ℝ) ^ 2 / 4) / k ^ 2 =
      ((2 + (β : ℝ)) ^ 2 / 16) / k ^ 2 + ((β : ℝ) * (AA β : ℝ) ^ 2 / 4) / k ^ 2 := by ring
  rw [hC, q3, q4]
  linarith

end cert

end LimRand.WorthA
