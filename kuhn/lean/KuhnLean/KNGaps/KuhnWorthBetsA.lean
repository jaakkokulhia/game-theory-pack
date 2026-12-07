import KuhnLean.Kuhn.Periodic

/-!
# Kuhn poker with any bet: the pure strategy behind Theorem `thm:worthbets`(a)

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:worthbets`, first half of the
proof of Theorem `thm:worthbets`(a).

* Lemma `lem:near` for every bet (the paper states it for the bet 1 and notes that its proof holds
  for every bet): `guar` is the guarantee of a strategy of the first player over the `n(n-1)` deals,
  `Lx` and `Rx` are the numbers `L(x)` and `R(x)`; `guar_eq` is the identity
  `guar = ∑_c max(W_B, W_K, W_F)(c) - L(x) - R(x)`, and `guar_eq_opt` is
  `guar = n(n-1)V(n) - L(x) - R(x)` for an optimal `y`; `lemma_near` is the lemma.
* The strategy of the proof is `xw n X Y b_L k_M b_H = Kuhn.canon n X Y b_L k_M b_H .F .K` with
  `d₁ = X + 1` and `d₂ = n - Y`: it bets with the cards `1, …, b_L`, checks and folds with
  `b_L + 1, …, d₁` and with the lowest `M - k_M` of the cards between `d₁` and `d₂`, checks and
  calls with the remaining `k_M` cards below `d₂`, with `d₂` and with the next `k_H = Y - b_H`
  cards, and bets with the highest `b_H` cards.
* `w_d1_d2`: `W₁ = w(d₁)` and `W₂ = w(d₂)`; `w_low`, `w_lowB`, `w_midF`, `w_midK`, `w_topK`,
  `w_topB`: the values of `w` card by card.
* `Lx_canon`: `L(x) = 0`; `z_term`: the terms of `R(x)` in `z` vanish; `Rx_canon_le`:
  `R(x) ≤ W₁²/4 + |W₁| + W₂²/(4β) + |W₂|`.
-/

namespace KNGaps.KuhnWorthBets

open Kuhn Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Lemma `lem:near` for every bet -/

section near

variable {n : ℕ} {β : K}

/-- The guarantee of a strategy `x` of the first player, summed over the `n(n-1)` deals: what the
first player wins against the second player's best reply, chosen card by card (`guar_le`,
`guar_attained`). -/
def guar (n : ℕ) (β : K) (x : First K) : K := payoff n β x never + ∑ d ∈ Icc 1 n, Mn n β x d

/-- The guarantee is a lower bound of the winnings against every strategy of the second player. -/
lemma guar_le (x : First K) {y : Second K} (hy : IsSecond n y) : guar n β x ≤ payoff n β x y :=
  Mn_le_payoff x hy

/-- The guarantee is attained by a pure strategy of the second player. -/
lemma guar_attained (x : First K) : payoff n β x (bestY n β x) = guar n β x := payoff_bestY x

/-- The loss of `x` at card `c` against `y`: `max(W_B, W_K, W_F)(c) - W_{x(c)}(c)`. -/
def Lcard (n : ℕ) (β : K) (y : Second K) (x : First K) (c : ℕ) : K :=
  Mx n β y c - (x.bet c * WB n β y c + x.call c * WK n β y c + x.fold c * WF n β y c)

/-- `L(x)`. -/
def Lx (n : ℕ) (β : K) (y : Second K) (x : First K) : K := ∑ c ∈ Icc 1 n, Lcard n β y x c

/-- The term of `R(x)` at card `d`: `γz⁺ + (1-γ)z⁻ + ηw⁺ + (1-η)w⁻`. -/
def Rcard (n : ℕ) (β : K) (x : First K) (y : Second K) (d : ℕ) : K :=
  y.call d * max 0 (zz n β x d) + (1 - y.call d) * max 0 (-zz n β x d) +
    y.bet d * max 0 (ww n β x d) + (1 - y.bet d) * max 0 (-ww n β x d)

/-- `R(x)`. -/
def Rx (n : ℕ) (β : K) (x : First K) (y : Second K) : K := ∑ d ∈ Icc 1 n, Rcard n β x y d

lemma maxsub (z : K) : max 0 z - max 0 (-z) = z := by
  rcases le_total 0 z with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma minmax (z : K) : min 0 z = -max 0 (-z) := by
  rcases le_total 0 z with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]

/-- The identity behind Lemma `lem:near`: the guarantee of `x` is
`∑_c max(W_B, W_K, W_F)(c) - L(x) - R(x)`, for any strategies `x` and `y`. -/
theorem guar_eq (n : ℕ) (β : K) (x : First K) (y : Second K) :
    guar n β x = ∑ c ∈ Icc 1 n, Mx n β y c - Lx n β y x - Rx n β x y := by
  have h1 := payoff_eq_W n β x y
  have h2 := payoff_eq_zw n β x y
  have hL : ∑ c ∈ Icc 1 n, Mx n β y c - Lx n β y x = payoff n β x y := by
    rw [h1, Lx, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold Lcard; ring
  have hR : Rx n β x y = ∑ d ∈ Icc 1 n, (y.call d * zz n β x d + y.bet d * ww n β x d) -
      ∑ d ∈ Icc 1 n, Mn n β x d := by
    rw [Rx, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold Rcard Mn
    rw [minmax, minmax]
    have a := maxsub (zz n β x d)
    have b := maxsub (ww n β x d)
    linear_combination y.call d * a + y.bet d * b
  rw [hL, hR, h2, guar]; ring

section opt

variable [FloorRing K]

/-- If `y` is an optimal strategy of the second player and `n ≥ n₀(β)`, the most the first player
can win against it is `n(n-1)V(n)`. -/
lemma sum_Mx_opt (hβ : 0 < β) (hn : n0 β ≤ n) {y : Second K} (hy : OptY n β y) :
    ∑ c ∈ Icc 1 n, Mx n β y c = valueSum n β := by
  have hx := xn_optX hβ hn
  refine le_antisymm ?_ ?_
  · rw [← payoff_bestX]; exact hy.2 _ (bestX_isFirst y)
  · exact (hx.2 y hy.1).trans (payoff_le_Mx y hx.1)

/-- For every bet `β > 0` and `n ≥ n₀(β)`: the guarantee of a strategy `x` of the first player,
summed over the deals, is `n(n-1)V(n) - L(x) - R(x)`, for every optimal strategy `y` of the second
player. -/
theorem guar_eq_opt (hβ : 0 < β) (hn : n0 β ≤ n) (x : First K) {y : Second K} (hy : OptY n β y) :
    guar n β x = valueSum n β - Lx n β y x - Rx n β x y := by
  rw [guar_eq n β x y, sum_Mx_opt hβ hn hy]

/-- Lemma `lem:near` for every bet `β > 0` and `n ≥ n₀(β)`: if a strategy `x` of the first player
guarantees at least `n(n-1)V(n) - ε` over the deals and `y` is an optimal strategy of the second
player, then `L(x) + R(x) ≤ ε`. -/
theorem lemma_near (hβ : 0 < β) (hn : n0 β ≤ n) {x : First K} {y : Second K} (hy : OptY n β y)
    {ε : K} (h : valueSum n β - ε ≤ guar n β x) : Lx n β y x + Rx n β x y ≤ ε := by
  rw [guar_eq_opt hβ hn x hy] at h
  linarith

end opt

end near

/-! ### The sums `ρ(W, a) = ∑_{i ≥ 1} (|W| - ai)⁺ ≤ W²/(2a)` -/

section rho

/-- One step of the telescoping sum. -/
lemma rho_step {a : K} (ha : 0 < a) (v : K) :
    max 0 (v - a) ≤ (max 0 v) ^ 2 / (2 * a) - (max 0 (v - a)) ^ 2 / (2 * a) := by
  rw [← sub_div, le_div_iff₀ (by positivity)]
  rcases le_total (v - a) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 v)]
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ v)]; nlinarith

/-- `∑_{s < d ≤ t} (w - a (d - s))⁺ ≤ (w⁺)²/(2a)`. -/
lemma rho_up {a w : K} (ha : 0 < a) {s t : ℕ} (hst : s ≤ t) {f : ℕ → K}
    (hf : ∀ d, s < d → d ≤ t → f d ≤ max 0 (w - a * ((d : K) - s))) :
    ∑ d ∈ Ioc s t, f d ≤ (max 0 w) ^ 2 / (2 * a) := by
  have key : ∀ t', s ≤ t' → t' ≤ t → ∑ d ∈ Ioc s t', f d ≤
      (max 0 w) ^ 2 / (2 * a) - (max 0 (w - a * ((t' : K) - s))) ^ 2 / (2 * a) := by
    intro t' h1
    induction t', h1 using Nat.le_induction with
    | base => intro _; simp
    | succ t' h1 ih =>
      intro h2
      rw [sum_Ioc_succ_top h1]
      have i := ih (by omega)
      have f1 := hf (t' + 1) (by omega) h2
      have r := rho_step ha (w - a * ((t' : K) - s))
      have e : w - a * ((t' : K) - s) - a = w - a * (((t' + 1 : ℕ) : K) - s) := by push_cast; ring
      rw [e] at r
      linarith
  have k := key t hst le_rfl
  have : 0 ≤ (max 0 (w - a * ((t : K) - s))) ^ 2 / (2 * a) := by positivity
  linarith

/-- `∑_{s < d ≤ t} (w - a (t + 1 - d))⁺ ≤ (w⁺)²/(2a)`. -/
lemma rho_down {a w : K} (ha : 0 < a) {s t : ℕ} (hst : s ≤ t) {f : ℕ → K}
    (hf : ∀ d, s < d → d ≤ t → f d ≤ max 0 (w - a * ((t : K) + 1 - d))) :
    ∑ d ∈ Ioc s t, f d ≤ (max 0 w) ^ 2 / (2 * a) := by
  have key : ∀ t', s ≤ t' → t' ≤ t → ∑ d ∈ Ioc s t', f d ≤
      (max 0 (w - a * ((t : K) - t'))) ^ 2 / (2 * a) := by
    intro t' h1
    induction t', h1 using Nat.le_induction with
    | base => intro _; simp only [Ioc_self, sum_empty]; positivity
    | succ t' h1 ih =>
      intro h2
      rw [sum_Ioc_succ_top h1]
      have i := ih (by omega)
      have f1 := hf (t' + 1) (by omega) h2
      have r := rho_step ha (w - a * ((t : K) - ((t' + 1 : ℕ) : K)))
      have e : w - a * ((t : K) - ((t' + 1 : ℕ) : K)) - a = w - a * ((t : K) - t') := by
        push_cast; ring
      have e' : w - a * ((t : K) + 1 - ((t' + 1 : ℕ) : K)) = w - a * ((t : K) - t') := by
        push_cast; ring
      rw [e] at r
      rw [e'] at f1
      linarith
  have k := key t hst le_rfl
  simpa using k

/-- The two halves of `ρ(W, a)`: `((W⁺)² + (W⁻)²)/(2a) = W²/(2a)`. -/
lemma rho_halves (w b : K) : (max 0 w) ^ 2 / b + (max 0 (-w)) ^ 2 / b = w ^ 2 / b := by
  rcases le_total 0 w with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

end rho

/-! ### The values of `w` against the strategy of the proof -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A function that grows by `s` from each number to the next on `[a, b]` is affine there. -/
lemma affine_of_step {f : ℕ → K} {a b : ℕ} {s : K} (h : ∀ d, a ≤ d → d < b → f (d + 1) = f d + s)
    {d e : ℕ} (had : a ≤ d) (hde : d ≤ e) (heb : e ≤ b) : f e = f d + s * ((e : K) - d) := by
  induction e, hde using Nat.le_induction with
  | base => ring
  | succ e hde ih =>
    rw [h e (by omega) (by omega), ih (by omega)]
    push_cast; ring

section wvalues

variable {n X Y bL kM bH : ℕ} {β : K}

/-- The strategy of the proof: the canonical strategy that checks and folds with `d₁` and checks and
calls with `d₂`. -/
abbrev xw (n X Y bL kM bH : ℕ) : First K := canon n X Y bL kM bH .F .K

/-- `w(d₁) = W₁ = (2+β)k_M + βk_H + β - 2M` and `w(d₂) = W₂ = -β(k_M - k_H)`, where `k_H = Y - b_H`
and `M = n - Y - X - 2`. -/
lemma w_d1_d2 (hv : CValid n X Y bL kM bH .F .K) :
    ww n β (xw (K := K) n X Y bL kM bH) (X + 1) =
      (2 + β) * kM + β * ((Y : K) - bH) + β - 2 * ((n : K) - Y - X - 2) ∧
    ww n β (xw (K := K) n X Y bL kM bH) (n - Y) = -β * ((kM : K) - (Y - bH)) := by
  have hs := canon_shape (K := K) hv
  obtain ⟨c1k, -⟩ := canon_d1 (K := K) hv
  obtain ⟨c2k, c2f⟩ := canon_d2 (K := K) hv
  have h1 := hv.kM_le; have h2 := hv.bH_le; have h3 := hv.hM
  have e1 : ((Y - bH : ℕ) : K) = Y - bH := Nat.cast_sub h2
  have e2 : ((n - Y - X - 2 - kM : ℕ) : K) = n - Y - X - 2 - kM := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  constructor
  · rw [shape_w1 hs h3, canon_mid_call hv, canon_hi_call hv, c2k, canon_mid_fold hv, c2f, e1, e2]
    simp [Act.ind]; ring
  · rw [shape_w2 hs h3, canon_hi_call hv, c1k, canon_mid_call hv, e1]
    simp [Act.ind]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma xw_low_fold (hv : CValid n X Y bL kM bH .F .K) {c : ℕ} (h1 : bL < c) (h2 : c ≤ X + 1) :
    (xw (K := K) n X Y bL kM bH).fold c = 1 := by
  rw [canon_fold]
  rcases (by omega : c ≤ X ∨ c = X + 1) with h | h
  · rw [canonAct_low h]; simp [Act.ind, show ¬ c ≤ bL by omega]
  · subst h; rw [canonAct_d1 hv]; simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma xw_low_call (hv : CValid n X Y bL kM bH .F .K) {c : ℕ} (h2 : c ≤ X + 1) :
    (xw (K := K) n X Y bL kM bH).call c = 0 := by
  rw [canon_call]
  rcases (by omega : c ≤ X ∨ c = X + 1) with h | h
  · rw [canonAct_low h]; split_ifs <;> simp_all
  · subst h; rw [canonAct_d1 hv]; simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma xw_call (hv : CValid n X Y bL kM bH .F .K) {c : ℕ} (h1 : n < c + kM + Y + 1)
    (h2 : c + bH ≤ n) :
    (xw (K := K) n X Y bL kM bH).call c = 1 ∧ (xw (K := K) n X Y bL kM bH).fold c = 0 := by
  rw [canon_call, canon_fold]
  rcases (by omega : c + Y < n ∨ c + Y = n ∨ n < c + Y) with h | h | h
  · rw [canonAct_midK hv h1 h]; simp
  · rw [canonAct_d2 hv h]; simp
  · rw [canonAct_topK hv h h2]; simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d₁ - i) = W₁ - 2i` for `0 ≤ i ≤ d₁ - b_L`. -/
lemma w_low (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : bL ≤ d)
    (hd3 : d ≤ X + 1) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (X + 1) - 2 * ((X : K) + 1 - d) := by
  have h3 := hv.hM
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := d) (b := X + 1) (s := 2)
    (fun c h1 h2 => by
      rw [ww_succ _ (by omega) (by omega), xw_low_fold hv (by omega) (by omega),
        xw_low_call hv (by omega), xw_low_call hv (by omega)]
      ring) le_rfl hd3 le_rfl
  rw [this]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- With the cards up to `b_L`, `w = W₁ - 2(d₁ - b_L)`. -/
lemma w_lowB (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ bL) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (X + 1) - 2 * ((X : K) + 1 - bL) := by
  have h3 := hv.hM
  have h4 := hv.bL_le
  simp only [Act.ind] at h4
  norm_num at h4
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := d) (b := bL) (s := 0)
    (fun c h1 h2 => by
      have hf : (xw (K := K) n X Y bL kM bH).fold (c + 1) = 0 := by
        rw [canon_fold, canonAct_low (by omega)]; simp [Act.ind, show c + 1 ≤ bL by omega]
      rw [ww_succ _ (by omega) (by omega), hf, xw_low_call hv (by omega), xw_low_call hv (by omega)]
      ring) le_rfl hd2 le_rfl
  rw [← w_low hv (by omega) le_rfl (by omega), this]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d₁ + i) = W₁ + 2i` for `0 ≤ i ≤ M - k_M`. -/
lemma w_midF (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : X + 1 ≤ d)
    (hd2 : d + kM + Y + 1 ≤ n) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (X + 1) + 2 * ((d : K) - (X + 1)) := by
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := X + 1) (b := d) (s := 2)
    (fun c h1 h2 => by
      have hf : (xw (K := K) n X Y bL kM bH).fold (c + 1) = 1 := by
        rw [canon_fold, canonAct_midF hv (by omega) (by omega)]; simp
      have hk : ∀ e, X + 1 ≤ e → e + kM + Y + 1 ≤ n → (xw (K := K) n X Y bL kM bH).call e = 0 := by
        intro e h3 h4
        rcases (by omega : e = X + 1 ∨ X + 2 ≤ e) with h | h
        · exact xw_low_call hv (by omega)
        · rw [canon_call, canonAct_midF hv h h4]; simp
      rw [ww_succ _ (by omega) (by omega), hf, hk c h1 (by omega), hk (c + 1) (by omega) (by omega)]
      ring) le_rfl hd1 le_rfl
  rw [this]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d₂ - i) = W₂ + 2βi` for `0 ≤ i ≤ k_M`. -/
lemma w_midK (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : n ≤ d + kM + Y) (hd2 : d + Y ≤ n) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (n - Y) + 2 * β * ((n : K) - Y - d) := by
  have h3 := hv.hM; have h4 := hv.kM_le; have h5 := hv.bH_le
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := d) (b := n - Y)
    (s := -(2 * β))
    (fun c h1 h2 => by
      obtain ⟨k1, -⟩ := xw_call (K := K) hv (c := c) (by omega) (by omega)
      obtain ⟨k2, k3⟩ := xw_call (K := K) hv (c := c + 1) (by omega) (by omega)
      rw [ww_succ _ (by omega) (by omega), k1, k2, k3]
      ring) le_rfl (show d ≤ n - Y by omega) le_rfl
  rw [this, Nat.cast_sub (by omega)]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d₂ + i) = W₂ - 2βi` for `0 ≤ i ≤ k_H`. -/
lemma w_topK (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : n ≤ d + Y) (hd2 : d + bH ≤ n) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (n - Y) - 2 * β * ((d : K) - (n - Y)) := by
  have h3 := hv.hM; have h4 := hv.kM_le; have h5 := hv.bH_le
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := n - Y) (b := d)
    (s := -(2 * β))
    (fun c h1 h2 => by
      obtain ⟨k1, -⟩ := xw_call (K := K) hv (c := c) (by omega) (by omega)
      obtain ⟨k2, k3⟩ := xw_call (K := K) hv (c := c + 1) (by omega) (by omega)
      rw [ww_succ _ (by omega) (by omega), k1, k2, k3]
      ring) le_rfl (show n - Y ≤ d by omega) le_rfl
  rw [this, Nat.cast_sub (by omega)]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w = W₂ - 2βk_H - β` with the highest `b_H` cards. -/
lemma w_topB (hv : CValid n X Y bL kM bH .F .K) {d : ℕ} (hd1 : n < d + bH) (hd2 : d ≤ n) :
    ww n β (xw (K := K) n X Y bL kM bH) d =
      ww n β (xw (K := K) n X Y bL kM bH) (n - Y) - 2 * β * ((Y : K) - bH) - β := by
  have h3 := hv.hM; have h4 := hv.kM_le; have h5 := hv.bH_le
  have hb : ∀ c, n < c + bH → (xw (K := K) n X Y bL kM bH).call c = 0 ∧
      (xw (K := K) n X Y bL kM bH).fold c = 0 := fun c hc => by
    rw [canon_call, canon_fold, canonAct_topB hv hc]; simp
  have := affine_of_step (f := ww n β (xw (K := K) n X Y bL kM bH)) (a := n - bH + 1) (b := d)
    (s := 0)
    (fun c h1 h2 => by
      rw [ww_succ _ (by omega) (by omega), (hb c (by omega)).1, (hb (c + 1) (by omega)).1,
        (hb (c + 1) (by omega)).2]
      ring) le_rfl (show n - bH + 1 ≤ d by omega) le_rfl
  obtain ⟨k1, -⟩ := xw_call (K := K) hv (c := n - bH) (by omega) (by omega)
  rw [this, ww_succ _ (by omega) (by omega), k1, (hb (n - bH + 1) (by omega)).1,
    (hb (n - bH + 1) (by omega)).2, w_topK hv (by omega) (by omega), Nat.cast_sub (by omega)]
  ring

end wvalues

/-! ### `L(x) = 0` and the bound of `R(x)` -/

section bound

variable {n X Y L bL kM bH : ℕ} {β μ ν la π σ θ : K}

/-- Every action of the strategy is best against `y_n`: `L(x) = 0`. -/
lemma Lx_canon (h : Hyp n β μ ν la π σ θ X Y L) (hv : CValid n X Y bL kM bH .F .K) :
    Lx n β (yS n μ ν la) (xw n X Y bL kM bH) = 0 := by
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨hmx, hB, hK, hF⟩ := his h hc
  unfold Lcard
  rw [canon_bet, canon_call, canon_fold, hmx]
  rcases ha : canonAct n X Y bL kM bH .F .K c with _ | _ | _
  · rw [hB (canonAct_B hv ha)]; simp
  · rcases canonAct_K hv ha with h1 | ⟨-, h1⟩
    · rw [hK h1]; simp
    · exact absurd h1 (by decide)
  · rcases canonAct_F hv ha with h1 | ⟨-, h1⟩
    · rw [hF h1]; simp
    · exact absurd h1 (by decide)

/-- `z > 0` only where `y_n` folds and `z < 0` only where `y_n` calls: the terms of `R(x)` in `z`
vanish. -/
lemma z_term (h : Hyp n β μ ν la π σ θ X Y L) (hv : CValid n X Y bL kM bH .F .K)
    (hz : β * bH = (2 + β) * bL) {d : ℕ} (hd : d ∈ Icc 1 n) :
    (yS n μ ν la).call d * max 0 (zz n β (xw n X Y bL kM bH) d) +
      (1 - (yS n μ ν la).call d) * max 0 (-zz n β (xw n X Y bL kM bH) d) = 0 := by
  have hβ := h.hβ
  have hs := canon_shape (K := K) hv
  have hM := hv.hM
  obtain ⟨hd1, hdn⟩ := mem_Icc.1 hd
  set x : First K := xw n X Y bL kM bH with hx
  have bet01 : ∀ c, 0 ≤ x.bet c := fun c => by
    rw [hx, canon_bet]; split_ifs <;> norm_num
  have hXL := h.hXL
  have hYL : Y + 1 ≤ L := by
    have : (Y : K) + 1 < L + 1 := by linarith [h.hY, h.hla, h.hμ1, h.hL']
    have : ((Y + 1 : ℕ) : K) < ((L + 1 : ℕ) : K) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  have zmono : ∀ e, 1 ≤ e → e < n → zz n β x (e + 1) ≤ zz n β x e := fun e h1 h2 => by
    rw [zz_succ x h1 h2]
    have := mul_nonneg hβ.le (bet01 (e + 1))
    have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) (bet01 e)
    linarith
  have z0 : zz n β x (n - L) = 0 := by
    rw [shape_z hs hM (by omega) (by omega), canon_hi_bet hv, canon_lo_bet hv, hz]
    ring
  have a1 : 0 < (yS n μ ν la).call d → zz n β x d ≤ 0 := fun hp => by
    have := yS_call_pos h hp
    rw [← z0]
    exact chain_ge zmono (show 1 ≤ n - L by omega) (show n - L ≤ d by omega) hdn
  have a2 : (yS n μ ν la).call d < 1 → 0 ≤ zz n β x d := fun hp => by
    have := yS_call_lt h hdn hp
    rw [← z0]
    exact chain_ge zmono hd1 (show d ≤ n - L by omega) (by omega)
  have g0 : 0 ≤ (yS n μ ν la).call d := ov_nonneg _ _ _
  have g1 : (yS n μ ν la).call d ≤ 1 := ov_le_one _ _ _
  rcases lt_trichotomy (zz n β x d) 0 with hz' | hz' | hz'
  · have e : (yS n μ ν la).call d = 1 :=
      le_antisymm g1 (not_lt.1 fun hp => absurd (a2 hp) (not_le.2 hz'))
    rw [e, max_eq_left hz'.le]; ring
  · rw [hz']; simp
  · have e : (yS n μ ν la).call d = 0 :=
      le_antisymm (not_lt.1 fun hp => absurd (a1 hp) (not_le.2 hz')) g0
    rw [e, max_eq_left (show -zz n β x d ≤ 0 by linarith)]; ring

/-- A card where the second player bets with probability `e` contributes at most `|w|`. -/
lemma mix_le {e w : K} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    e * max 0 w + (1 - e) * max 0 (-w) ≤ |w| := by
  rcases le_total 0 w with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h]; nlinarith
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h]; nlinarith

/-- **The bound of `R(x)`.** If `β b_H = (2+β) b_L`, `d₁ - b_L ≥ |W₁|/2` and `k_H ≥ |W₂|/(2β)`, then
`R(x) ≤ W₁²/4 + |W₁| + W₂²/(4β) + |W₂|`, with `W₁ = w(d₁)` and `W₂ = w(d₂)`. -/
theorem Rx_canon_le (h : Hyp n β μ ν la π σ θ X Y L) (hv : CValid n X Y bL kM bH .F .K)
    (hz : β * bH = (2 + β) * bL) {W1 W2 : K}
    (e1 : ww n β (xw (K := K) n X Y bL kM bH) (X + 1) = W1)
    (e2 : ww n β (xw (K := K) n X Y bL kM bH) (n - Y) = W2)
    (hW1 : |W1| ≤ 2 * ((X : K) + 1 - bL)) (hW2 : |W2| ≤ 2 * β * ((Y : K) - bH)) :
    Rx n β (xw n X Y bL kM bH) (yS n μ ν la) ≤
      W1 ^ 2 / 4 + |W1| + W2 ^ 2 / (4 * β) + |W2| := by
  have hβ := h.hβ
  have h2β : 0 < 2 * β := by linarith
  have hX := hv.hX; have hY := hv.hY; have hM := hv.hM; have hkM := hv.kM_le; have hbH := hv.bH_le
  have hbL : bL ≤ X := by have := hv.bL_le; simpa [Act.ind] using this
  set x : First K := xw n X Y bL kM bH with hx
  set y : Second K := yS n μ ν la with hy
  set f : ℕ → K := fun d => y.bet d * max 0 (ww n β x d) + (1 - y.bet d) * max 0 (-ww n β x d)
    with hf
  have hR : Rx n β x y = ∑ d ∈ Ioc 0 n, f d := by
    rw [show Ioc 0 n = Icc 1 n by ext d; simp only [mem_Icc, mem_Ioc]; omega, Rx]
    refine sum_congr rfl fun d hd => ?_
    have := z_term h hv hz hd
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
    rcases le_total bL d with hb | hb
    · rw [hx, w_low hv (by omega) hb (by omega), ← hx, e1]
    · have hneg : ww n β x d ≤ 0 := by
        rw [hx, w_lowB hv (by omega) hb, ← hx, e1]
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
        max 0 (-W1 - 2 * ((d : K) - ((X + 1 : ℕ) : K))) +
          max 0 (-W2 - 2 * β * (((n - Y - 1 : ℕ) : K) + 1 - d)) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Ioc.1 hd
      simp only [hf]
      rw [hy, yS_bet_mid h (by omega) (by omega), zero_mul, zero_add, sub_zero, one_mul]
      rcases (by omega : d + kM + Y + 1 ≤ n ∨ n ≤ d + kM + Y) with hc | hc
      · rw [hx, w_midF hv (by omega) hc, ← hx, e1]
        refine le_add_of_le_of_nonneg (le_of_eq ?_) (le_max_left _ _)
        congr 1; push_cast; ring
      · rw [hx, w_midK hv hc (by omega), ← hx, e2]
        refine le_add_of_nonneg_of_le (le_max_left _ _) (le_of_eq ?_)
        congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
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
    rcases (by omega : d + bH ≤ n ∨ n < d + bH) with hb | hb
    · rw [hx, w_topK hv (by omega) hb, ← hx, e2, Nat.cast_sub (by omega)]
    · have hneg : ww n β x d ≤ 0 := by
        rw [hx, w_topB hv hb hd2, ← hx, e2]
        linarith [le_abs_self W2]
      rw [max_eq_left hneg]
      exact le_max_left _ _
  have r1 := rho_halves W1 (2 * 2)
  have r2 := rho_halves W2 (2 * (2 * β))
  rw [hR, hsplit]
  have c1 : W1 ^ 2 / (2 * 2) = W1 ^ 2 / 4 := by norm_num
  have c2 : W2 ^ 2 / (2 * (2 * β)) = W2 ^ 2 / (4 * β) := by congr 1; ring
  linarith

end bound

end KNGaps.KuhnWorthBets
