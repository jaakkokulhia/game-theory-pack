import KuhnLean.Kuhn.Second

/-!
# Theorem 3: the first player's optimal strategies without randomisation, for every bet

* `Act`, `ofAct`: pure strategies of the first player, given by an action at each card.
* `canon`: the canonical strategies of the paper, with parameters `b_L`, `k_M`, `b_H`, `a₁`, `a₂`.
* `Shape`: a strategy that never checks and calls below `d₁`, never bets from `d₁ + 1` to `d₂` and
  never checks and folds above `d₂`; `shape_z`, `shape_w1`, `shape_w2`: for such a strategy, `z`
  between `d₁` and `d₂` and `w` at `d₁` and `d₂` depend only on its totals over the three groups.
* `ww_succ`, `zz_succ`: how `w` and `z` change from one card to the next.
* `his_low`, `his_d1`, `his_mid`, `his_d2`, `his_top`: the strict comparisons of Lemma 2 behind
  the actions a best reply to `y_n` may take.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The three actions of the first player with a card: bet, check and call, check and fold. -/
inductive Act
  | B
  | K
  | F
  deriving DecidableEq

/-- The pure strategy that takes the action `a c` with card `c`. -/
def ofAct (a : ℕ → Act) : First K :=
  ⟨fun c => if a c = .B then 1 else 0, fun c => if a c = .K then 1 else 0,
    fun c => if a c = .F then 1 else 0⟩

lemma ofAct_isFirst (n : ℕ) (a : ℕ → Act) : IsFirst n (ofAct (K := K) a) := by
  intro c _
  simp only [ofAct]
  cases a c <;> norm_num

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma ofAct_pure (n : ℕ) (a : ℕ → Act) : IsPure1 n (ofAct (K := K) a) := by
  intro c _
  simp only [ofAct]
  cases a c <;> simp

section steps

variable {n : ℕ} {β : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d+1) - w(d) = 2F(d+1) - β(K(d) + K(d+1))`. -/
lemma ww_succ (x : First K) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    ww n β x (d + 1) = ww n β x d + 2 * x.fold (d + 1) - β * (x.call d + x.call (d + 1)) := by
  have e1 := hi_pred x.call hdn
  have e2 := hi_pred x.fold hdn
  have e3 := lo_succ x.call hd1
  unfold ww
  rw [e1, e2, e3]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `z(d+1) - z(d) = -βB(d+1) - (2+β)B(d)`. -/
lemma zz_succ (x : First K) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    zz n β x (d + 1) = zz n β x d - β * x.bet (d + 1) - (2 + β) * x.bet d := by
  have e1 := hi_pred x.bet hdn
  have e3 := lo_succ x.bet hd1
  unfold zz
  rw [e1, e3]
  ring

omit [Field K] [IsStrictOrderedRing K] in
/-- A function that does not decrease from one card to the next does not decrease. -/
lemma chain_le {f : ℕ → K} {a b : ℕ} (h : ∀ d, a ≤ d → d < b → f d ≤ f (d + 1)) {d e : ℕ}
    (had : a ≤ d) (hde : d ≤ e) (heb : e ≤ b) : f d ≤ f e := by
  induction e, hde using Nat.le_induction with
  | base => exact le_rfl
  | succ e hde ih => exact (ih (by omega)).trans (h e (by omega) (by omega))

omit [Field K] [IsStrictOrderedRing K] in
/-- A function that does not increase from one card to the next does not increase. -/
lemma chain_ge {f : ℕ → K} {a b : ℕ} (h : ∀ d, a ≤ d → d < b → f (d + 1) ≤ f d) {d e : ℕ}
    (had : a ≤ d) (hde : d ≤ e) (heb : e ≤ b) : f e ≤ f d := by
  induction e, hde using Nat.le_induction with
  | base => exact le_rfl
  | succ e hde ih => exact (h e (by omega) (by omega)).trans (ih (by omega))

end steps

/-- A strategy of the first player that never checks and calls with the cards up to `X`, never
bets with the cards from `X + 2` to `n - Y`, and never checks and folds with the cards above
`n - Y`. With `X = d₁ - 1` and `n - Y = d₂`, these are the strategies that use only actions
that are best against `y_n` away from `d₁`. -/
structure Shape (n X Y : ℕ) (x : First K) : Prop where
  first : IsFirst n x
  low : ∀ c, 1 ≤ c → c ≤ X → x.call c = 0
  mid : ∀ c, X + 2 ≤ c → c + Y ≤ n → x.bet c = 0
  top : ∀ c, n + 1 ≤ c + Y → c ≤ n → x.fold c = 0

section shape

variable {n X Y : ℕ} {β : K} {x : First K}

omit [IsStrictOrderedRing K]

/-- Between `d₁` and `d₂`, `z` depends only on the bets up to `d₁` and above `d₂`. -/
lemma shape_z (hs : Shape n X Y x) (hXY : X + Y + 3 ≤ n) {d : ℕ} (hd1 : X + 2 ≤ d)
    (hd2 : d + Y ≤ n) :
    zz n β x d = β * hi n x.bet (n - Y) - (2 + β) * lo x.bet (X + 2) := by
  have e1 : lo x.bet d = lo x.bet (X + 2) := by
    unfold lo
    rw [← sum_Ico_consecutive _ (show 1 ≤ X + 2 by omega) hd1,
      sum_Ico_const (a := X + 2) (b := d) (v := 0) fun c h1 h2 => hs.mid c h1 (by omega)]
    simp
  have e2 : hi n x.bet d = hi n x.bet (n - Y) := by
    unfold hi
    rw [← sum_Ioc_consecutive _ (show d ≤ n - Y by omega) (show n - Y ≤ n by omega),
      sum_Ioc_const (a := d) (b := n - Y) (v := 0) fun c h1 h2 => hs.mid c (by omega) (by omega)]
    simp
  rw [zz, e1, e2]

/-- `w` at `d₁` through the totals above it. -/
lemma shape_w1 (hs : Shape n X Y x) (hXY : X + Y + 3 ≤ n) :
    ww n β x (X + 1) = β * ((∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c) + x.call (n - Y) +
      hi n x.call (n - Y)) - 2 * ((∑ c ∈ Ioc (X + 1) (n - Y - 1), x.fold c) + x.fold (n - Y)) := by
  have l0 : lo x.call (X + 1) = 0 := by
    unfold lo
    rw [sum_Ico_const (a := 1) (b := X + 1) (v := 0) fun c h1 h2 => hs.low c h1 (by omega)]
    simp
  have split : ∀ f : ℕ → K, hi n f (X + 1) =
      (∑ c ∈ Ioc (X + 1) (n - Y - 1), f c) + f (n - Y) + hi n f (n - Y) := fun f => by
    have := hi_pred f (show n - Y - 1 < n by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    unfold hi at *
    rw [← sum_Ioc_consecutive _ (show X + 1 ≤ n - Y - 1 by omega) (show n - Y - 1 ≤ n by omega),
      this]
    ring
  have h0 : hi n x.fold (n - Y) = 0 := by
    unfold hi
    rw [sum_Ioc_const (a := n - Y) (b := n) (v := 0) fun c h1 h2 => hs.top c (by omega) h2]
    simp
  rw [ww, l0, split, split, h0]
  ring

/-- `w` at `d₂` through the totals below and above it. -/
lemma shape_w2 (hs : Shape n X Y x) (hXY : X + Y + 3 ≤ n) :
    ww n β x (n - Y) = β * (hi n x.call (n - Y) - x.call (X + 1) -
      ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c) := by
  have l0 : lo x.call (n - Y) = x.call (X + 1) + ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c := by
    unfold lo
    rw [← sum_Ico_consecutive _ (show 1 ≤ X + 1 by omega) (show X + 1 ≤ n - Y by omega),
      sum_Ico_const (a := 1) (b := X + 1) (v := 0) fun c h1 h2 => hs.low c h1 (by omega),
      sum_eq_sum_Ico_succ_bot (show X + 1 < n - Y by omega),
      show Ico (X + 1 + 1) (n - Y) = Ioc (X + 1) (n - Y - 1) by
        ext c; simp only [mem_Ico, mem_Ioc]; omega]
    simp
  have h0 : hi n x.fold (n - Y) = 0 := by
    unfold hi
    rw [sum_Ioc_const (a := n - Y) (b := n) (v := 0) fun c h1 h2 => hs.top c (by omega) h2]
    simp
  rw [ww, l0, h0]
  ring

end shape

section strict

variable {n : ℕ} {β μ ν la π σ θ : K} {X Y L : ℕ}

/-- Lemma 2(a), strictly: below `d₁`, checking and calling is worse than checking and folding. -/
lemma his_low (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ X) :
    WK n β (yS n μ ν la) c < WF n β (yS n μ ν la) c := by
  have hcn : c ≤ n := by have := h.hXY; omega
  have c1 : (1 : K) ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) ≤ X := by exact_mod_cast hc
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX; have hβ := h.hβ; have := h.nu_lt
  have hν0 : 0 ≤ ν := le_trans (Nat.cast_nonneg _) h.hY
  have := h.la_lt; have := h.hla
  have e3 : lo (yS n μ ν la).bet c = (c : K) - 1 := by
    rw [lo_ySbet hc1, len_outer (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet c = (μ - c) + ν := by
    rw [hi_ySbet hcn, len_low (by linarith) (by linarith) (by linarith),
      len_inner (by linarith) (by linarith) le_rfl]
    ring
  rw [WK, WF, e3, e4]
  have := mul_le_mul_of_nonneg_left (c2.trans hX) hβ.le
  linarith [h.hμν]

/-- Lemma 2(a) at `d₁`: `W_K(d₁) - W_F(d₁) = -(2+β)φ`. -/
lemma his_d1 (h : Hyp n β μ ν la π σ θ X Y L) :
    WK n β (yS n μ ν la) (X + 1) - WF n β (yS n μ ν la) (X + 1) = -((2 + β) * (μ - X)) := by
  have hcn : X + 1 ≤ n := by have := h.hXY; omega
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX; have hX' := h.hX'
  have hν0 : 0 ≤ ν := le_trans (Nat.cast_nonneg _) h.hY
  have e3 : lo (yS n μ ν la).bet (X + 1) = X := by
    rw [lo_ySbet (by omega), len_outer (le_refl _) (by push_cast; linarith)
      (by push_cast; linarith), len_left (by push_cast; linarith)]
    push_cast; ring
  have e4 : hi n (yS n μ ν la).bet (X + 1) = ν := by
    rw [hi_ySbet hcn, len_right (by push_cast; linarith),
      len_inner (by push_cast; linarith) (by linarith [h.nu_lt]) le_rfl]
    ring
  rw [WK_sub_WF, e3, e4]
  linear_combination h.hμν

/-- Lemma 2(b), strictly: between `d₁` and `d₂`, betting is worse than checking and folding. -/
lemma his_mid (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc1 : X + 2 ≤ c) (hc : c + Y + 1 ≤ n) :
    WB n β (yS n μ ν la) c < WF n β (yS n μ ν la) c := by
  have hcn : c ≤ n := by omega
  have hc0 : 1 ≤ c := by omega
  have c1 : (X : K) + 2 ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) + Y + 1 ≤ n := by exact_mod_cast hc
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have kf : WF n β (yS n μ ν la) c = 2 * (c : K) - n - 1 - 2 * μ := (his_b h hc1 hc).2.1
  rw [kf]
  rcases lt_trichotomy (c + L) n with hcL | hcL | hcL
  · have c5 : (c : K) + L + 1 ≤ n := by exact_mod_cast hcL
    have e1 : lo (yS n μ ν la).call c = 0 := by
      rw [yS_call, lo_ov _ _ hc0, len_left]; linarith
    have e2 : hi n (yS n μ ν la).call c = la := by
      rw [yS_call, hi_ov _ _ hcn, len_inner] <;> linarith
    rw [WB, e1, e2]
    linarith [h.hlan]
  · have c5 : (c : K) + L = n := by exact_mod_cast hcL
    have e1 : lo (yS n μ ν la).call c = 0 := by
      rw [yS_call, lo_ov _ _ hc0, len_left]; linarith
    have e2 : hi n (yS n μ ν la).call c = L := by
      rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
    rw [WB, e1, e2]
    have := mul_pos hβ (by linarith : (0 : K) < L - la + 1)
    have := mul_nonneg hβ.le (by linarith [h.hμ1] : (0 : K) ≤ 2 * μ - 1)
    linarith [h.hμν, h.hla]
  · have c5 : (n : K) + 1 ≤ c + L := by exact_mod_cast hcL
    have e1 : lo (yS n μ ν la).call c = (c : K) - 1 - (n - la) := by
      rw [yS_call, lo_ov _ _ hc0, len_high] <;> linarith
    have e2 : hi n (yS n μ ν la).call c = (n : K) - c := by
      rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
    rw [WB, e1, e2]
    have := mul_le_mul_of_nonneg_left (by linarith : ν ≤ (n : K) - c) hβ.le
    linarith [h.hμν, h.hla]

/-- Lemma 2(c), strictly: at `d₂`, betting is worse than checking and calling, and
`W_K(d₂) - W_F(d₂) = βψ`. -/
lemma his_d2 (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : c + Y = n) :
    WB n β (yS n μ ν la) c < WK n β (yS n μ ν la) c ∧
      WK n β (yS n μ ν la) c - WF n β (yS n μ ν la) c = β * (ν - Y) := by
  have hXY := h.hXY
  have hcn : c ≤ n := by omega
  have hc0 : 1 ≤ c := by omega
  have c1 : (X : K) + 2 ≤ c := by
    have : X + 2 ≤ c := by omega
    exact_mod_cast this
  have c2 : (c : K) + Y = n := by exact_mod_cast hc
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have hμ1 := h.hμ1; have hla := h.hla
  have e3 : lo (yS n μ ν la).bet c = μ := by
    rw [lo_ySbet hc0, len_inner (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet c = Y := by
    rw [hi_ySbet hcn, len_right (by linarith), len_outer (by linarith) (by linarith) le_rfl]
    linarith
  have e1 : lo (yS n μ ν la).call c = (c : K) - 1 - (n - la) := by
    rw [yS_call, lo_ov _ _ hc0, len_high] <;> linarith
  have e2 : hi n (yS n μ ν la).call c = (n : K) - c := by
    rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
  refine ⟨?_, ?_⟩
  · rw [WB, WK, e1, e2, e3, e4]
    have := mul_lt_mul_of_pos_left hY' hβ
    have hβc : β * c + β * Y = β * n := by rw [← mul_add, c2]
    linarith [h.hμν]
  · rw [WK_sub_WF, e3, e4]
    linear_combination h.hμν

/-- Lemma 2(d), strictly: above `d₂`, checking and folding is worse than checking and calling. -/
lemma his_top (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : n < c + Y) (hcn : c ≤ n) :
    WF n β (yS n μ ν la) c < WK n β (yS n μ ν la) c := by
  have hXY := h.hXY
  have hc0 : 1 ≤ c := by omega
  have c1 : (X : K) + 3 ≤ c := by
    have : X + 3 ≤ c := by omega
    exact_mod_cast this
  have c2 : (n : K) + 1 ≤ c + Y := by exact_mod_cast hc
  have c3 : (c : K) ≤ n := by exact_mod_cast hcn
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have hμ1 := h.hμ1; have hla := h.hla
  have e3 : lo (yS n μ ν la).bet c = μ + ((c : K) - 1 - (n - ν)) := by
    rw [lo_ySbet hc0, len_inner (le_refl _) (by linarith) (by linarith), len_high] <;> linarith
  have e4 : hi n (yS n μ ν la).bet c = (n : K) - c := by
    rw [hi_ySbet hcn, len_right (by linarith), len_outer (by linarith) (by linarith) le_rfl]
    ring
  have := WK_sub_WF n β (yS n μ ν la) c
  rw [e3, e4] at this
  have := mul_le_mul_of_nonneg_left (by linarith : (n : K) - c ≤ ν - 1)
    (by linarith : (0 : K) ≤ 2 + 2 * β)
  linarith [h.hμν]

/-- The bets of `y_n` after a check, card by card. -/
lemma yS_bet_low (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X) :
    (yS n μ ν la).bet d = 1 := by
  have c1 : (1 : K) ≤ d := by exact_mod_cast hd1
  have c2 : (d : K) ≤ X := by exact_mod_cast hd
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX
  change ov 0 μ d + ov ((n : K) - ν) n d = 1
  rw [ov_eq_len, ov_eq_len, len_outer (by linarith) (by linarith) (by linarith),
    len_left (by linarith)]
  ring

lemma yS_bet_d1 (h : Hyp n β μ ν la π σ θ X Y L) : (yS n μ ν la).bet (X + 1) = μ - X := by
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX; have hX' := h.hX'
  change ov 0 μ (X + 1) + ov ((n : K) - ν) n (X + 1) = μ - X
  rw [ov_eq_len, ov_eq_len, len_low (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith), len_left (by push_cast; linarith)]
  push_cast; ring

lemma yS_bet_mid (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : X + 2 ≤ d)
    (hd : d + Y + 1 ≤ n) : (yS n μ ν la).bet d = 0 := by
  have c1 : (X : K) + 2 ≤ d := by exact_mod_cast hd1
  have c2 : (d : K) + Y + 1 ≤ n := by exact_mod_cast hd
  have hY' := h.hY'; have hX' := h.hX'
  change ov 0 μ d + ov ((n : K) - ν) n d = 0
  rw [ov_eq_len, ov_eq_len, len_right (by linarith), len_left (by linarith)]
  ring

lemma yS_bet_d2 (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : d + Y = n) :
    (yS n μ ν la).bet d = ν - Y := by
  have hXY := h.hXY
  have c1 : (X : K) + 2 ≤ d := by
    have : X + 2 ≤ d := by omega
    exact_mod_cast this
  have c2 : (d : K) + Y = n := by exact_mod_cast hd
  have hY' := h.hY'; have hY := h.hY; have hX' := h.hX'
  change ov 0 μ d + ov ((n : K) - ν) n d = ν - Y
  rw [ov_eq_len, ov_eq_len, len_right (by linarith), len_high (by linarith) (by linarith)
    (by linarith)]
  linarith

lemma yS_bet_top (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : n < d + Y) (hdn : d ≤ n) :
    (yS n μ ν la).bet d = 1 := by
  have hXY := h.hXY
  have c1 : (X : K) + 3 ≤ d := by
    have : X + 3 ≤ d := by omega
    exact_mod_cast this
  have c2 : (n : K) + 1 ≤ d + Y := by exact_mod_cast hd
  have c3 : (d : K) ≤ n := by exact_mod_cast hdn
  have hY := h.hY; have hX' := h.hX'
  change ov 0 μ d + ov ((n : K) - ν) n d = 1
  rw [ov_eq_len, ov_eq_len, len_right (by linarith), len_outer (by linarith) (by linarith) c3]
  ring

/-- `y_n` calls only from `d₀ = n - L` on, and calls fully above `d₀`. -/
lemma yS_call_pos (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : 0 < (yS n μ ν la).call d) :
    n ≤ d + L := by
  have := (ov_pos hd).1
  have : (n : K) < d + L + 1 := by linarith [h.hL']
  have : n < d + L + 1 := by exact_mod_cast this
  omega

lemma yS_call_lt (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hdn : d ≤ n)
    (hd : (yS n μ ν la).call d < 1) : d + L ≤ n := by
  have c3 : (d : K) ≤ n := by exact_mod_cast hdn
  rcases ov_lt_one hd with h1 | h1
  · have : (d : K) < n - L + 1 := by linarith [h.hL]
    have : d + L < n + 1 := by
      have : ((d + L : ℕ) : K) < n + 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  · linarith

lemma yS_call_d0 (h : Hyp n β μ ν la π σ θ X Y L) :
    (yS n μ ν la).call (n - L) < 1 ∧ (yS n μ ν la).call (n - L + 1) = 1 := by
  have hXL := h.hXL
  have hL1 : 1 ≤ L := by
    have : (0 : K) < L := by linarith [h.hL', h.hla, h.hμ1, le_trans (Nat.cast_nonneg Y) h.hY]
    exact_mod_cast this
  have e : ((n - L : ℕ) : K) = n - L := by rw [Nat.cast_sub (by omega)]
  have e' : ((n - L + 1 : ℕ) : K) = n - L + 1 := by push_cast; rw [e]
  have hL := h.hL; have hL' := h.hL'; have := h.la_lt
  have hL1K : (1 : K) ≤ L := by exact_mod_cast hL1
  rw [yS_call, ov_eq_len, ov_eq_len, e, e',
    len_high (by linarith) (by linarith) (by linarith),
    len_outer (by linarith) (by linarith) (by linarith)]
  constructor <;> linarith

end strict

/-- `1` if the action is `a`, else `0`. -/
def Act.ind (b a : Act) : ℕ := if b = a then 1 else 0

/-- The actions of the canonical strategy with parameters `b_L`, `k_M`, `b_H`, `a₁`, `a₂`, with
`d₁ = X + 1` and `d₂ = n - Y`: it bets with the lowest cards and checks and folds with the rest
of the cards below `d₁`, betting `b_L` times together with card `d₁`; takes `a₁` with card `d₁`;
checks and folds with the lowest and checks and calls with the highest `k_M` of the cards between
`d₁` and `d₂`; takes `a₂` with card `d₂`; and checks and calls with the lowest and bets with the
highest `b_H` of the cards above `d₂`. -/
def canonAct (n X Y bL kM bH : ℕ) (a1 a2 : Act) (c : ℕ) : Act :=
  if c + a1.ind .B ≤ bL then .B
  else if c ≤ X then .F
  else if c = X + 1 then a1
  else if c + kM + Y + 1 ≤ n then .F
  else if c + Y < n then .K
  else if c + Y = n then a2
  else if c + bH ≤ n then .K
  else .B

/-- The canonical strategy. -/
def canon (n X Y bL kM bH : ℕ) (a1 a2 : Act) : First K := ofAct (canonAct n X Y bL kM bH a1 a2)

/-- What a canonical strategy needs of its parameters: at most `X` bets below `d₁`, at most
`M = n - Y - X - 2` calls between `d₁` and `d₂`, at most `Y` bets above `d₂`, and no bet at `d₂`;
and the sizes of the groups, `X ≥ 1`, `Y ≥ 1`, `M ≥ 1`. -/
structure CValid (n X Y bL kM bH : ℕ) (a1 a2 : Act) : Prop where
  hX : 1 ≤ X
  hY : 1 ≤ Y
  hM : X + Y + 3 ≤ n
  bL_le : bL ≤ X + a1.ind .B
  bL_ge : a1.ind .B ≤ bL
  kM_le : kM + X + Y + 2 ≤ n
  bH_le : bH ≤ Y
  a2_ne : a2 ≠ .B

section canon

variable {n X Y bL kM bH : ℕ} {a1 a2 : Act}

lemma ind_le (b a : Act) : b.ind a ≤ 1 := by unfold Act.ind; split_ifs <;> omega

lemma canonAct_low {c : ℕ} (hc : c ≤ X) :
    canonAct n X Y bL kM bH a1 a2 c = if c + a1.ind .B ≤ bL then .B else .F := by
  unfold canonAct; split_ifs <;> rfl

lemma canonAct_d1 (hv : CValid n X Y bL kM bH a1 a2) :
    canonAct n X Y bL kM bH a1 a2 (X + 1) = a1 := by
  have := hv.bL_le
  unfold canonAct; split_ifs <;> first | rfl | omega

lemma canonAct_midF (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ} (hc1 : X + 2 ≤ c)
    (hc2 : c + kM + Y + 1 ≤ n) : canonAct n X Y bL kM bH a1 a2 c = .F := by
  have := hv.bL_le; have := ind_le a1 .B
  unfold canonAct; split_ifs <;> first | rfl | omega

lemma canonAct_midK (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ} (hc1 : n < c + kM + Y + 1)
    (hc2 : c + Y < n) : canonAct n X Y bL kM bH a1 a2 c = .K := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.kM_le
  unfold canonAct; split_ifs <;> first | rfl | omega

lemma canonAct_d2 (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ} (hc : c + Y = n) :
    canonAct n X Y bL kM bH a1 a2 c = a2 := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.kM_le
  unfold canonAct; split_ifs <;> first | rfl | omega

lemma canonAct_topK (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ} (hc1 : n < c + Y)
    (hc2 : c + bH ≤ n) : canonAct n X Y bL kM bH a1 a2 c = .K := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.kM_le
  unfold canonAct; split_ifs <;> first | rfl | omega

lemma canonAct_topB (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ} (hc1 : n < c + bH) :
    canonAct n X Y bL kM bH a1 a2 c = .B := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.kM_le; have := hv.bH_le
  unfold canonAct; split_ifs <;> first | rfl | omega

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_bet (c : ℕ) : (canon (K := K) n X Y bL kM bH a1 a2).bet c =
    if canonAct n X Y bL kM bH a1 a2 c = .B then 1 else 0 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_call (c : ℕ) : (canon (K := K) n X Y bL kM bH a1 a2).call c =
    if canonAct n X Y bL kM bH a1 a2 c = .K then 1 else 0 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_fold (c : ℕ) : (canon (K := K) n X Y bL kM bH a1 a2).fold c =
    if canonAct n X Y bL kM bH a1 a2 c = .F then 1 else 0 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma ite_act (a b : Act) : (if a = b then (1 : K) else 0) = ((a.ind b : ℕ) : K) := by
  unfold Act.ind; split_ifs <;> simp

lemma canon_shape (hv : CValid n X Y bL kM bH a1 a2) :
    Shape n X Y (canon (K := K) n X Y bL kM bH a1 a2) := by
  have := hv.a2_ne
  refine ⟨ofAct_isFirst n _, fun c h1 h2 => ?_, fun c h1 h2 => ?_, fun c h1 h2 => ?_⟩
  · rw [canon_call, canonAct_low h2]; split_ifs <;> simp_all
  · rw [canon_bet]
    rcases (by omega : c + Y = n ∨ c + kM + Y + 1 ≤ n ∨ (n < c + kM + Y + 1 ∧ c + Y < n)) with
      h | h | h
    · rw [canonAct_d2 hv h]; simp [this]
    · rw [canonAct_midF hv h1 h]; simp
    · rw [canonAct_midK hv h.1 h.2]; simp
  · rw [canon_fold]
    rcases (by omega : c + bH ≤ n ∨ n < c + bH) with h | h
    · rw [canonAct_topK hv (by omega) h]; simp
    · rw [canonAct_topB hv h]; simp

/-- The canonical strategy bets `b_L` times with the cards up to `d₁`. -/
lemma canon_lo_bet (hv : CValid n X Y bL kM bH a1 a2) :
    lo (canon (K := K) n X Y bL kM bH a1 a2).bet (X + 2) = bL := by
  have h1 := hv.bL_le; have h2 := hv.bL_ge
  rw [show X + 2 = X + 1 + 1 by ring, lo_succ _ (by omega), canon_bet (X + 1), canonAct_d1 hv,
    ite_act]
  unfold lo
  rw [← sum_Ico_consecutive _ (show 1 ≤ bL - a1.ind .B + 1 by omega)
      (show bL - a1.ind .B + 1 ≤ X + 1 by omega),
    sum_Ico_const (a := 1) (b := bL - a1.ind .B + 1) (v := 1) fun c h3 h4 => by
      rw [canon_bet, canonAct_low (c := c) (by omega)]; split_ifs <;> simp_all; omega,
    sum_Ico_const (a := bL - a1.ind .B + 1) (b := X + 1) (v := 0) fun c h3 h4 => by
      rw [canon_bet, canonAct_low (c := c) (by omega)]; split_ifs <;> simp_all; omega]
  rw [Nat.add_sub_cancel, Nat.cast_sub h2]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The canonical strategy bets `b_H` times with the cards above `d₂`. -/
lemma canon_hi_bet (hv : CValid n X Y bL kM bH a1 a2) :
    hi n (canon (K := K) n X Y bL kM bH a1 a2).bet (n - Y) = bH := by
  have := hv.bH_le; have := hv.hM
  unfold hi
  rw [← sum_Ioc_consecutive _ (show n - Y ≤ n - bH by omega) (show n - bH ≤ n by omega),
    sum_Ioc_const (a := n - Y) (b := n - bH) (v := 0) fun c h3 h4 => by
      rw [canon_bet, canonAct_topK hv (by omega) (by omega)]; simp,
    sum_Ioc_const (a := n - bH) (b := n) (v := 1) fun c h3 h4 => by
      rw [canon_bet, canonAct_topB hv (by omega)]; simp]
  rw [show n - (n - bH) = bH by omega]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The canonical strategy checks and calls `Y - b_H` times above `d₂`. -/
lemma canon_hi_call (hv : CValid n X Y bL kM bH a1 a2) :
    hi n (canon (K := K) n X Y bL kM bH a1 a2).call (n - Y) = ((Y - bH : ℕ) : K) := by
  have := hv.bH_le; have := hv.hM
  unfold hi
  rw [← sum_Ioc_consecutive _ (show n - Y ≤ n - bH by omega) (show n - bH ≤ n by omega),
    sum_Ioc_const (a := n - Y) (b := n - bH) (v := 1) fun c h3 h4 => by
      rw [canon_call, canonAct_topK hv (by omega) (by omega)]; simp,
    sum_Ioc_const (a := n - bH) (b := n) (v := 0) fun c h3 h4 => by
      rw [canon_call, canonAct_topB hv (by omega)]; simp]
  rw [show n - bH - (n - Y) = Y - bH by omega]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The canonical strategy checks and calls `k_M` times between `d₁` and `d₂` ... -/
lemma canon_mid_call (hv : CValid n X Y bL kM bH a1 a2) :
    ∑ c ∈ Ioc (X + 1) (n - Y - 1), (canon (K := K) n X Y bL kM bH a1 a2).call c = kM := by
  have := hv.kM_le
  rw [← sum_Ioc_consecutive _ (show X + 1 ≤ n - Y - 1 - kM by omega)
      (show n - Y - 1 - kM ≤ n - Y - 1 by omega),
    sum_Ioc_const (a := X + 1) (b := n - Y - 1 - kM) (v := 0) fun c h3 h4 => by
      rw [canon_call, canonAct_midF hv (by omega) (by omega)]; simp,
    sum_Ioc_const (a := n - Y - 1 - kM) (b := n - Y - 1) (v := 1) fun c h3 h4 => by
      rw [canon_call, canonAct_midK hv (by omega) (by omega)]; simp]
  rw [show n - Y - 1 - (n - Y - 1 - kM) = kM by omega]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- ... and checks and folds `M - k_M` times there. -/
lemma canon_mid_fold (hv : CValid n X Y bL kM bH a1 a2) :
    ∑ c ∈ Ioc (X + 1) (n - Y - 1), (canon (K := K) n X Y bL kM bH a1 a2).fold c =
      ((n - Y - X - 2 - kM : ℕ) : K) := by
  have := hv.kM_le
  rw [← sum_Ioc_consecutive _ (show X + 1 ≤ n - Y - 1 - kM by omega)
      (show n - Y - 1 - kM ≤ n - Y - 1 by omega),
    sum_Ioc_const (a := X + 1) (b := n - Y - 1 - kM) (v := 1) fun c h3 h4 => by
      rw [canon_fold, canonAct_midF hv (by omega) (by omega)]; simp,
    sum_Ioc_const (a := n - Y - 1 - kM) (b := n - Y - 1) (v := 0) fun c h3 h4 => by
      rw [canon_fold, canonAct_midK hv (by omega) (by omega)]; simp]
  rw [show n - Y - 1 - kM - (X + 1) = n - Y - X - 2 - kM by omega]
  ring

/-- `1` if `k ≥ 1`, else `0`. -/
def ipos (k : ℕ) : K := if 1 ≤ k then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_d1 (hv : CValid n X Y bL kM bH a1 a2) :
    (canon (K := K) n X Y bL kM bH a1 a2).call (X + 1) = a1.ind .K ∧
      (canon (K := K) n X Y bL kM bH a1 a2).fold (X + 1) = a1.ind .F := by
  rw [canon_call, canon_fold, canonAct_d1 hv, ite_act, ite_act]; simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_d2 (hv : CValid n X Y bL kM bH a1 a2) :
    (canon (K := K) n X Y bL kM bH a1 a2).call (n - Y) = a2.ind .K ∧
      (canon (K := K) n X Y bL kM bH a1 a2).fold (n - Y) = a2.ind .F := by
  have := hv.hM
  rw [canon_call, canon_fold, canonAct_d2 hv (by omega), ite_act, ite_act]; simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_d1p (hv : CValid n X Y bL kM bH a1 a2) :
    (canon (K := K) n X Y bL kM bH a1 a2).fold (X + 2) = ipos (n - Y - X - 2 - kM) ∧
      (canon (K := K) n X Y bL kM bH a1 a2).call (X + 2) = 1 - ipos (n - Y - X - 2 - kM) := by
  have := hv.hM; have := hv.kM_le
  rw [canon_call, canon_fold, ipos]
  rcases (by omega : X + 2 + kM + Y + 1 ≤ n ∨ n < X + 2 + kM + Y + 1) with h | h
  · rw [canonAct_midF hv le_rfl h]; simp [show 1 ≤ n - Y - X - 2 - kM by omega]
  · rw [canonAct_midK hv h (by omega)]; simp [show ¬ 1 ≤ n - Y - X - 2 - kM by omega]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_d2m (hv : CValid n X Y bL kM bH a1 a2) :
    (canon (K := K) n X Y bL kM bH a1 a2).call (n - Y - 1) = ipos kM := by
  have := hv.hM; have := hv.kM_le
  rw [canon_call, ipos]
  rcases Nat.eq_zero_or_pos kM with h | h
  · rw [canonAct_midF hv (by omega) (by omega)]; simp [h]
  · rw [canonAct_midK hv (by omega) (by omega)]; simp [show 1 ≤ kM by omega]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma canon_d2p (hv : CValid n X Y bL kM bH a1 a2) :
    (canon (K := K) n X Y bL kM bH a1 a2).call (n - Y + 1) = ipos (Y - bH) := by
  have := hv.hM; have := hv.bH_le; have := hv.hY
  rw [canon_call, ipos]
  rcases (by omega : n - Y + 1 + bH ≤ n ∨ n < n - Y + 1 + bH) with h | h
  · rw [canonAct_topK hv (by omega) h]; simp [show 1 ≤ Y - bH by omega]
  · rw [canonAct_topB hv h]; simp [show ¬ 1 ≤ Y - bH by omega]

end canon

section six

variable {n X Y : ℕ} {β : K} {x : First K}

omit [IsStrictOrderedRing K] in
/-- For a strategy of the right shape, `w` at the six cards around `d₁` and `d₂`, through its
totals over the three groups and its actions at those cards. -/
lemma shape_six (hs : Shape n X Y x) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X + Y + 3 ≤ n) :
    ww n β x (X + 1) = β * ((∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c) + x.call (n - Y) +
      hi n x.call (n - Y)) - 2 * ((∑ c ∈ Ioc (X + 1) (n - Y - 1), x.fold c) + x.fold (n - Y)) ∧
    ww n β x (n - Y) = β * (hi n x.call (n - Y) - x.call (X + 1) -
      ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c) ∧
    ww n β x X = ww n β x (X + 1) - 2 * x.fold (X + 1) + β * x.call (X + 1) ∧
    ww n β x (X + 2) = ww n β x (X + 1) + 2 * x.fold (X + 2) -
      β * (x.call (X + 1) + x.call (X + 2)) ∧
    ww n β x (n - Y - 1) = ww n β x (n - Y) - 2 * x.fold (n - Y) +
      β * (x.call (n - Y - 1) + x.call (n - Y)) ∧
    ww n β x (n - Y + 1) = ww n β x (n - Y) - β * (x.call (n - Y) + x.call (n - Y + 1)) := by
  refine ⟨shape_w1 hs hXY, shape_w2 hs hXY, ?_, ?_, ?_, ?_⟩
  · have := ww_succ (β := β) x hX (show X < n by omega)
    rw [hs.low X hX le_rfl] at this
    linear_combination -this
  · have := ww_succ (β := β) x (show 1 ≤ X + 1 by omega) (show X + 1 < n by omega)
    rw [show X + 1 + 1 = X + 2 by ring] at this
    linear_combination this
  · have := ww_succ (β := β) x (show 1 ≤ n - Y - 1 by omega) (show n - Y - 1 < n by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    linear_combination -this
  · have := ww_succ (β := β) x (show 1 ≤ n - Y by omega) (show n - Y < n by omega)
    rw [hs.top (n - Y + 1) (by omega) (by omega)] at this
    linear_combination this

end six

/-- The conditions of Theorem 3(a) on `w` at the cards `d₁ - 1, d₁, d₁ + 1` and
`d₂ - 1, d₂, d₂ + 1`, with `d₁ = X + 1`, `d₂ = n - Y` and the fractional parts `φ`, `ψ`. -/
def WCond (n : ℕ) (β : K) (X Y : ℕ) (φ ψ : K) (x : First K) : Prop :=
  ww n β x X ≤ 0 ∧ ww n β x (n - Y + 1) ≤ 0 ∧ 0 ≤ ww n β x (X + 2) ∧ 0 ≤ ww n β x (n - Y - 1) ∧
    (0 < φ → ww n β x (X + 1) = 0) ∧ (φ = 0 → 0 ≤ ww n β x (X + 1)) ∧
    (0 < ψ → ww n β x (n - Y) = 0) ∧ (ψ = 0 → 0 ≤ ww n β x (n - Y))

section canon_opt

variable {n X Y bL kM bH : ℕ} {a1 a2 : Act}

lemma canonAct_B (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ}
    (h : canonAct n X Y bL kM bH a1 a2 c = .B) : c ≤ X + 1 ∨ n < c + Y := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.bH_le; have := hv.a2_ne
  unfold canonAct at h; split_ifs at h <;> simp_all <;> omega

lemma canonAct_K (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ}
    (h : canonAct n X Y bL kM bH a1 a2 c = .K) : X + 2 ≤ c ∨ (c = X + 1 ∧ a1 = .K) := by
  have := hv.bL_le; have := ind_le a1 .B
  unfold canonAct at h; split_ifs at h <;> simp_all <;> omega

lemma canonAct_F (hv : CValid n X Y bL kM bH a1 a2) {c : ℕ}
    (h : canonAct n X Y bL kM bH a1 a2 c = .F) : c + Y < n ∨ (c + Y = n ∧ a2 = .F) := by
  have := hv.bL_le; have := ind_le a1 .B; have := hv.kM_le
  unfold canonAct at h; split_ifs at h <;> simp_all <;> omega

variable {β μ ν la π σ θ : K} {L : ℕ}

/-- A canonical strategy that meets the conditions of Theorem 3(a) and `y_n` are best replies to
each other, card by card. -/
theorem canon_saddle (h : Hyp n β μ ν la π σ θ X Y L) (hv : CValid n X Y bL kM bH a1 a2)
    (ha1 : a1 = .K → μ = X) (ha2 : a2 = .F → ν = Y) (hz : β * bH = (2 + β) * bL)
    (hw : WCond n β X Y (μ - X) (ν - Y) (canon (K := K) n X Y bL kM bH a1 a2)) :
    (∀ c ∈ Icc 1 n, (0 < (canon (K := K) n X Y bL kM bH a1 a2).bet c →
        Mx n β (yS n μ ν la) c ≤ WB n β (yS n μ ν la) c) ∧
      (0 < (canon (K := K) n X Y bL kM bH a1 a2).call c →
        Mx n β (yS n μ ν la) c ≤ WK n β (yS n μ ν la) c) ∧
      (0 < (canon (K := K) n X Y bL kM bH a1 a2).fold c →
        Mx n β (yS n μ ν la) c ≤ WF n β (yS n μ ν la) c)) ∧
    (∀ d ∈ Icc 1 n, (0 < (yS n μ ν la).call d → zz n β (canon (K := K) n X Y bL kM bH a1 a2) d ≤ 0) ∧
      ((yS n μ ν la).call d < 1 → 0 ≤ zz n β (canon (K := K) n X Y bL kM bH a1 a2) d) ∧
      (0 < (yS n μ ν la).bet d → ww n β (canon (K := K) n X Y bL kM bH a1 a2) d ≤ 0) ∧
      ((yS n μ ν la).bet d < 1 → 0 ≤ ww n β (canon (K := K) n X Y bL kM bH a1 a2) d)) := by
  have hβ := h.hβ
  have hs := canon_shape (K := K) hv
  have hX1 := hv.hX; have hY1 := hv.hY; have hM := hv.hM; have hkM := hv.kM_le
  set x := canon (K := K) n X Y bL kM bH a1 a2 with hx
  refine ⟨fun c hc => ?_, fun d hd => ?_⟩
  · -- `x` uses only actions that are best against `y_n`
    obtain ⟨hmx, hB, hK, hF⟩ := his h hc
    have hc' := mem_Icc.1 hc
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
    · have ha : canonAct n X Y bL kM bH a1 a2 c = .B := by
        by_contra hne; simp [hx, canon_bet, hne] at hp
      rw [hmx, hB (canonAct_B hv ha)]
    · have ha : canonAct n X Y bL kM bH a1 a2 c = .K := by
        by_contra hne; simp [hx, canon_call, hne] at hp
      rcases canonAct_K hv ha with h1 | ⟨rfl, h1⟩
      · rw [hmx, hK h1]
      · have e := his_d1 h
        have h0 : μ - X = 0 := by rw [ha1 h1]; ring
        rw [h0, mul_zero, neg_zero, sub_eq_zero] at e
        rw [hmx, e, hF (by omega)]
    · have ha : canonAct n X Y bL kM bH a1 a2 c = .F := by
        by_contra hne; simp [hx, canon_fold, hne] at hp
      rcases canonAct_F hv ha with h1 | ⟨h1, h2⟩
      · rw [hmx, hF h1]
      · have e := (his_d2 h h1).2
        have h0 : ν - Y = 0 := by rw [ha2 h2]; ring
        rw [h0, mul_zero, sub_eq_zero] at e
        rw [hmx, ← e, hK (by omega)]
  · obtain ⟨hd1, hdn⟩ := mem_Icc.1 hd
    -- the bets of `x` are 0 or 1
    have bet01 : ∀ c, 0 ≤ x.bet c := fun c => by
      rw [hx, canon_bet]; split_ifs <;> norm_num
    have call01 : ∀ c, 0 ≤ x.call c := fun c => by
      rw [hx, canon_call]; split_ifs <;> norm_num
    have fold01 : ∀ c, 0 ≤ x.fold c := fun c => by
      rw [hx, canon_fold]; split_ifs <;> norm_num
    -- `z` does not increase, and vanishes at `d₀ = n - L`
    have hXL := h.hXL
    have hYL : Y + 1 ≤ L := by
      have : (Y : K) + 1 < L + 1 := by
        linarith [h.hY, h.hla, h.hμ1, h.hL']
      have : ((Y + 1 : ℕ) : K) < ((L + 1 : ℕ) : K) := by push_cast; linarith
      have := Nat.cast_lt.1 this
      omega
    have zmono : ∀ e, 1 ≤ e → e < n → zz n β x (e + 1) ≤ zz n β x e := fun e h1 h2 => by
      rw [zz_succ x h1 h2]
      have := mul_nonneg hβ.le (bet01 (e + 1))
      have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) (bet01 e)
      linarith
    have z0 : zz n β x (n - L) = 0 := by
      rw [shape_z hs hM (by omega) (by omega), hx, canon_hi_bet hv, canon_lo_bet hv, hz]
      ring
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
    · have := yS_call_pos h hp
      rw [← z0]
      exact chain_ge zmono (show 1 ≤ n - L by omega) (show n - L ≤ d by omega) hdn
    · have := yS_call_lt h hdn hp
      rw [← z0]
      exact chain_ge zmono hd1 (show d ≤ n - L by omega) (by omega)
    all_goals
      -- `w`, card by card
      revert hp
      have wup : ∀ e, 1 ≤ e → e < n → x.call e = 0 → x.call (e + 1) = 0 →
          ww n β x e ≤ ww n β x (e + 1) := fun e h1 h2 h3 h4 => by
        rw [ww_succ x h1 h2, h3, h4]
        linarith [fold01 (e + 1)]
      have wdown : ∀ e, 1 ≤ e → e < n → x.fold (e + 1) = 0 →
          ww n β x (e + 1) ≤ ww n β x e := fun e h1 h2 h3 => by
        rw [ww_succ x h1 h2, h3]
        nlinarith [mul_nonneg hβ.le (add_nonneg (call01 e) (call01 (e + 1)))]
      obtain ⟨w0, w2p, w1p, w2m, w1a, w1b, w2a, w2b⟩ := hw
      have hφ0 : 0 ≤ μ - X := by linarith [h.hX]
      have hψ0 : 0 ≤ ν - Y := by linarith [h.hY]
      rcases (by omega : d ≤ X ∨ d = X + 1 ∨ (X + 2 ≤ d ∧ d + Y + 1 ≤ n) ∨ d + Y = n ∨
          n < d + Y) with r | r | r | r | r
      · rw [yS_bet_low h hd1 r]
        have : ww n β x d ≤ ww n β x X := chain_le (a := 1) (b := X)
          (fun e h1 h2 => wup e h1 (by omega) (hs.low e h1 h2.le) (hs.low (e + 1) (by omega) h2))
          hd1 r le_rfl
        intro; linarith
      · subst r
        rw [yS_bet_d1 h]
        rcases hφ0.eq_or_lt with e | e
        · first | (intro h'; rw [← e] at h'; exact absurd h' (lt_irrefl 0)) | (intro; exact w1b e.symm)
        · first | (intro; exact (w1a e).le) | (intro; exact (w1a e).ge)
      · rw [yS_bet_mid h r.1 r.2]
        have : 0 ≤ ww n β x d := by
          rcases le_total d (n - Y - 1 - kM) with r' | r'
          · refine w1p.trans (chain_le (a := X + 2) (b := n - Y - 1 - kM) (fun e h1 h2 => ?_)
              le_rfl r.1 r')
            refine wup e (by omega) (by omega) ?_ ?_
            · rw [hx, canon_call, canonAct_midF hv h1 (by omega)]; simp
            · rw [hx, canon_call, canonAct_midF hv (by omega) (by omega)]; simp
          · refine w2m.trans (chain_ge (a := n - Y - 1 - kM) (b := n - Y - 1) (fun e h1 h2 => ?_)
              r' (by omega) le_rfl)
            refine wdown e (by omega) (by omega) ?_
            rw [hx, canon_fold, canonAct_midK hv (by omega) (by omega)]; simp
        first | (intro h'; exact absurd h' (lt_irrefl 0)) | (intro; exact this)
      · rw [yS_bet_d2 h r]
        have r' : d = n - Y := by omega
        subst r'
        rcases hψ0.eq_or_lt with e | e
        · first | (intro h'; rw [← e] at h'; exact absurd h' (lt_irrefl 0)) | (intro; exact w2b e.symm)
        · first | (intro; exact (w2a e).le) | (intro; exact (w2a e).ge)
      · rw [yS_bet_top h r hdn]
        have : ww n β x d ≤ ww n β x (n - Y + 1) := chain_ge (a := n - Y + 1) (b := n)
          (fun e h1 h2 => wdown e (by omega) h2 (hs.top (e + 1) (by omega) (by omega)))
          le_rfl (by omega) hdn
        intro; linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A sum of zeros and ones is a whole number, at most the number of terms. -/
lemma sum_01_nat {s : Finset ℕ} {f : ℕ → K} (h : ∀ c ∈ s, f c = 0 ∨ f c = 1) :
    ∃ k : ℕ, ∑ c ∈ s, f c = k ∧ k ≤ s.card := by
  classical
  refine ⟨(s.filter (fun c => f c = 1)).card, ?_, card_filter_le _ _⟩
  rw [← sum_boole]
  exact sum_congr rfl fun c hc => by rcases h c hc with e | e <;> simp [e]

/-- A strategy without randomisation takes one action at each card. -/
lemma pure_act {x : First K} (hx : IsFirst n x) (hp : IsPure1 n x) {c : ℕ} (hc : c ∈ Icc 1 n) :
    ∃ a : Act, x.bet c = (a.ind .B : K) ∧ x.call c = (a.ind .K : K) ∧
      x.fold c = (a.ind .F : K) := by
  obtain ⟨b1, b2, b3⟩ := hp c hc
  obtain ⟨-, -, -, hs⟩ := hx c hc
  rcases b1 with e1 | e1 <;> rcases b2 with e2 | e2 <;> rcases b3 with e3 | e3 <;>
    rw [e1, e2, e3] at hs <;> norm_num at hs <;>
    first
    | (refine ⟨.B, ?_⟩; simp [Act.ind, e1, e2, e3]; done)
    | (refine ⟨.K, ?_⟩; simp [Act.ind, e1, e2, e3]; done)
    | (refine ⟨.F, ?_⟩; simp [Act.ind, e1, e2, e3])

/-- The converse: a strategy without randomisation that is a best reply to `y_n`, and to which
`y_n` is a best reply, yields a canonical strategy that meets the conditions of Theorem 3(a). -/
theorem pure_canon (h : Hyp n β μ ν la π σ θ X Y L) {x : First K} (hx : IsFirst n x)
    (hp : IsPure1 n x)
    (hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β (yS n μ ν la) c ≤ WB n β (yS n μ ν la) c) ∧
      (0 < x.call c → Mx n β (yS n μ ν la) c ≤ WK n β (yS n μ ν la) c) ∧
      (0 < x.fold c → Mx n β (yS n μ ν la) c ≤ WF n β (yS n μ ν la) c))
    (hyx : ∀ d ∈ Icc 1 n, (0 < (yS n μ ν la).call d → zz n β x d ≤ 0) ∧
      ((yS n μ ν la).call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < (yS n μ ν la).bet d → ww n β x d ≤ 0) ∧ ((yS n μ ν la).bet d < 1 → 0 ≤ ww n β x d)) :
    ∃ bL kM bH : ℕ, ∃ a1 a2 : Act, CValid n X Y bL kM bH a1 a2 ∧ (a1 = .K → μ = X) ∧
      (a2 = .F → ν = Y) ∧ β * bH = (2 + β) * bL ∧
      WCond n β X Y (μ - X) (ν - Y) (canon (K := K) n X Y bL kM bH a1 a2) := by
  have hβ := h.hβ
  have hXL := h.hXL
  have hXY := h.hXY
  -- the sizes of the groups
  have hX1 : 1 ≤ X := by
    have : (0 : K) < X := by linarith [h.hX', h.hμ1]
    exact_mod_cast this
  have hY1 : 1 ≤ Y := by
    have : (0 : K) < Y := by
      have := h.hμν
      have := h.hμ1
      have : β * μ < β * ν := by nlinarith
      have : μ < ν := lt_of_mul_lt_mul_left this hβ.le
      linarith [h.hY']
    exact_mod_cast this
  have hYL : Y + 1 ≤ L := by
    have : (Y : K) + 1 < L + 1 := by linarith [h.hY, h.hla, h.hμ1, h.hL']
    have : ((Y + 1 : ℕ) : K) < ((L + 1 : ℕ) : K) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  have hM : X + Y + 3 ≤ n := by omega
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have Mxs : ∀ c, WB n β (yS n μ ν la) c ≤ Mx n β (yS n μ ν la) c ∧
      WK n β (yS n μ ν la) c ≤ Mx n β (yS n μ ν la) c ∧
      WF n β (yS n μ ν la) c ≤ Mx n β (yS n μ ν la) c := fun c =>
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  -- `x` has the right shape
  have hs : Shape n X Y x := by
    refine ⟨hx, fun c h1 h2 => ?_, fun c h1 h2 => ?_, fun c h1 h2 => ?_⟩
    · rcases (hp c (mem c h1 (by omega))).2.1 with e | e
      · exact e
      · have := (hxy c (mem c h1 (by omega))).2.1 (by rw [e]; norm_num)
        have := his_low h h1 h2
        linarith [(Mxs c).2.2]
    · rcases (hp c (mem c (by omega) (by omega))).1 with e | e
      · exact e
      · have := (hxy c (mem c (by omega) (by omega))).1 (by rw [e]; norm_num)
        rcases (by omega : c + Y + 1 ≤ n ∨ c + Y = n) with r | r
        · linarith [his_mid h h1 r, (Mxs c).2.2]
        · linarith [(his_d2 h r).1, (Mxs c).2.1]
    · rcases (hp c (mem c (by omega) h2)).2.2 with e | e
      · exact e
      · have := (hxy c (mem c (by omega) h2)).2.2 (by rw [e]; norm_num)
        linarith [his_top h h1 h2, (Mxs c).2.1]
  -- the actions at `d₁` and `d₂`
  obtain ⟨a1, e1b, e1k, e1f⟩ := pure_act hx hp (mem (X + 1) (by omega) (by omega))
  obtain ⟨a2, e2b, e2k, e2f⟩ := pure_act hx hp (mem (n - Y) (by omega) (by omega))
  have ha1 : a1 = .K → μ = X := fun ha => by
    rw [ha] at e1k
    have := (hxy (X + 1) (mem _ (by omega) (by omega))).2.1 (by rw [e1k]; simp [Act.ind])
    have := his_d1 h
    have : (2 + β) * (μ - X) ≤ 0 := by linarith [(Mxs (X + 1)).2.2]
    have : μ - X ≤ 0 := by nlinarith
    linarith [h.hX]
  have ha2 : a2 = .F → ν = Y := fun ha => by
    rw [ha] at e2f
    have := (hxy (n - Y) (mem _ (by omega) (by omega))).2.2 (by rw [e2f]; simp [Act.ind])
    have := (his_d2 h (show n - Y + Y = n by omega)).2
    have : β * (ν - Y) ≤ 0 := by linarith [(Mxs (n - Y)).2.1]
    have : ν - Y ≤ 0 := by nlinarith
    linarith [h.hY]
  have ha2' : a2 ≠ .B := fun ha => by
    rw [ha, hs.mid (n - Y) (by omega) (by omega)] at e2b
    simp [Act.ind] at e2b
  -- the totals over the groups
  have p01 : ∀ c ∈ Icc 1 n, (x.bet c = 0 ∨ x.bet c = 1) ∧ (x.call c = 0 ∨ x.call c = 1) ∧
      (x.fold c = 0 ∨ x.fold c = 1) := hp
  obtain ⟨bL, hbL, -⟩ := sum_01_nat (s := Ico 1 (X + 2)) (f := x.bet)
    fun c hc => (p01 c (mem c (mem_Ico.1 hc).1 (by have := (mem_Ico.1 hc).2; omega))).1
  obtain ⟨kM, hkM, hkM'⟩ := sum_01_nat (s := Ioc (X + 1) (n - Y - 1)) (f := x.call)
    fun c hc => (p01 c (mem c (by have := (mem_Ioc.1 hc).1; omega)
      (by have := (mem_Ioc.1 hc).2; omega))).2.1
  obtain ⟨bH, hbH, hbH'⟩ := sum_01_nat (s := Ioc (n - Y) n) (f := x.bet)
    fun c hc => (p01 c (mem c (by have := (mem_Ioc.1 hc).1; omega) (mem_Ioc.1 hc).2)).1
  rw [Nat.card_Ioc] at hkM' hbH'
  have hlo : lo x.bet (X + 2) = bL := hbL
  have hhi : hi n x.bet (n - Y) = bH := hbH
  have lo1 : lo x.bet (X + 2) = lo x.bet (X + 1) + a1.ind .B := by
    rw [show X + 2 = X + 1 + 1 by ring, lo_succ _ (by omega), e1b]
  have lo1a : 0 ≤ lo x.bet (X + 1) := sum_nonneg fun c hc =>
    (hx c (mem c (mem_Ico.1 hc).1 (by have := (mem_Ico.1 hc).2; omega))).1
  have lo1b : lo x.bet (X + 1) ≤ X := by
    have : lo x.bet (X + 1) ≤ ∑ c ∈ Ico 1 (X + 1), (1 : K) := sum_le_sum fun c hc => by
      rcases (p01 c (mem c (mem_Ico.1 hc).1 (by have := (mem_Ico.1 hc).2; omega))).1 with e | e <;>
        norm_num [e]
    simpa using this
  have hv : CValid n X Y bL kM bH a1 a2 := by
    refine ⟨hX1, hY1, hM, ?_, ?_, by omega, by omega, ha2'⟩
    · have : (bL : K) ≤ X + a1.ind .B := by rw [← hlo, lo1]; linarith
      exact_mod_cast this
    · have : ((a1.ind .B : ℕ) : K) ≤ bL := by rw [← hlo, lo1]; linarith
      exact_mod_cast this
  -- `z` at `d₀` and `d₀ + 1`
  have hz : β * bH = (2 + β) * bL := by
    obtain ⟨c1, c2⟩ := yS_call_d0 h
    have z1 := (hyx (n - L) (mem _ (by omega) (by omega))).2.1 c1
    have z2 := (hyx (n - L + 1) (mem _ (by omega) (by omega))).1 (by rw [c2]; norm_num)
    rw [shape_z hs hM (by omega) (by omega), hhi, hlo] at z1 z2
    linarith
  refine ⟨bL, kM, bH, a1, a2, hv, ha1, ha2, hz, ?_⟩
  -- the six values of `w`, for `x` and for the canonical strategy
  have hs' := canon_shape (K := K) hv
  obtain ⟨u1, u2, u0, u1p, u2m, u2p⟩ := shape_six (β := β) hs hX1 hY1 hM
  obtain ⟨v1, v2, v0, v1p, v2m, v2p⟩ := shape_six (β := β) hs' hX1 hY1 hM
  obtain ⟨c1k, c1f⟩ := canon_d1 (K := K) hv
  obtain ⟨c2k, c2f⟩ := canon_d2 (K := K) hv
  obtain ⟨c1pf, c1pk⟩ := canon_d1p (K := K) hv
  have c2mk := canon_d2m (K := K) hv
  have c2pk := canon_d2p (K := K) hv
  have hmc := canon_mid_call (K := K) hv
  have hmf := canon_mid_fold (K := K) hv
  have htc := canon_hi_call (K := K) hv
  -- `x` checks and folds or checks and calls between `d₁` and `d₂`, and bets or checks and calls
  -- above `d₂`
  have midsum : ∀ c ∈ Ioc (X + 1) (n - Y - 1), x.fold c = 1 - x.call c := fun c hc => by
    have hc' := mem_Ioc.1 hc
    obtain ⟨-, -, -, e⟩ := hx c (mem c (by omega) (by omega))
    rw [hs.mid c (by omega) (by omega)] at e
    linarith
  have hmf' : ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.fold c = ((n - Y - X - 2 - kM : ℕ) : K) := by
    rw [sum_congr rfl midsum, sum_sub_distrib, hkM, sum_const, Nat.card_Ioc, nsmul_eq_mul,
      mul_one, show n - Y - X - 2 - kM = (n - Y - 1 - (X + 1)) - kM by omega,
      Nat.cast_sub (show kM ≤ n - Y - 1 - (X + 1) by omega),
      Nat.cast_sub (show X + 1 ≤ n - Y - 1 by omega)]
  have htc' : hi n x.call (n - Y) = ((Y - bH : ℕ) : K) := by
    have : ∀ c ∈ Ioc (n - Y) n, x.call c = 1 - x.bet c := fun c hc => by
      have hc' := mem_Ioc.1 hc
      obtain ⟨-, -, -, e⟩ := hx c (mem c (by omega) hc'.2)
      rw [hs.top c (by omega) hc'.2] at e
      linarith
    unfold hi
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
      show ∑ c ∈ Ioc (n - Y) n, x.bet c = hi n x.bet (n - Y) from rfl, hhi,
      show n - (n - Y) = Y by omega, Nat.cast_sub (by omega)]
  have ew1 : ww n β (canon (K := K) n X Y bL kM bH a1 a2) (X + 1) = ww n β x (X + 1) := by
    rw [v1, u1, hmc, hmf, htc, c2k, c2f, hkM, hmf', htc', e2k, e2f]
  have ew2 : ww n β (canon (K := K) n X Y bL kM bH a1 a2) (n - Y) = ww n β x (n - Y) := by
    rw [v2, u2, htc, c1k, hmc, htc', e1k, hkM]
  -- the conditions for `x`, from `y_n` being a best reply to it
  have wx0 := (hyx X (mem X hX1 (by omega))).2.2.1 (by rw [yS_bet_low h hX1 le_rfl]; norm_num)
  have wx1p := (hyx (X + 2) (mem _ (by omega) (by omega))).2.2.2
    (by rw [yS_bet_mid h le_rfl (by omega)]; norm_num)
  have wx2m := (hyx (n - Y - 1) (mem _ (by omega) (by omega))).2.2.2
    (by rw [yS_bet_mid h (by omega) (by omega)]; norm_num)
  have wx2p := (hyx (n - Y + 1) (mem _ (by omega) (by omega))).2.2.1
    (by rw [yS_bet_top h (by omega) (by omega)]; norm_num)
  have wx1 := hyx (X + 1) (mem _ (by omega) (by omega))
  have wx2 := hyx (n - Y) (mem _ (by omega) (by omega))
  rw [yS_bet_d1 h] at wx1
  rw [yS_bet_d2 h (by omega)] at wx2
  have hφ1 : μ - X < 1 := by linarith [h.hX']
  have hψ1 : ν - Y < 1 := by linarith [h.hY']
  -- comparisons at `d₁ + 1`, `d₂ - 1` and `d₂ + 1`
  have f1 : x.fold (X + 2) ≤ ipos (n - Y - X - 2 - kM) := by
    have hle : x.fold (X + 2) ≤ ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.fold c :=
      single_le_sum (fun c hc => (hx c (mem c (by have := (mem_Ioc.1 hc).1; omega)
        (by have := (mem_Ioc.1 hc).2; omega))).2.2.1) (mem_Ioc.2 ⟨by omega, by omega⟩)
    rw [hmf'] at hle
    unfold ipos
    rcases (p01 (X + 2) (mem _ (by omega) (by omega))).2.2 with e | e
    · rw [e]; split_ifs <;> norm_num
    · rw [e] at hle ⊢
      have : 1 ≤ n - Y - X - 2 - kM := by exact_mod_cast hle
      simp [this]
  have k1 : x.call (X + 2) = 1 - x.fold (X + 2) := by
    linarith [midsum (X + 2) (mem_Ioc.2 ⟨by omega, by omega⟩)]
  have k2 : x.call (n - Y - 1) ≤ ipos kM := by
    have hle : x.call (n - Y - 1) ≤ ∑ c ∈ Ioc (X + 1) (n - Y - 1), x.call c :=
      single_le_sum (fun c hc => (hx c (mem c (by have := (mem_Ioc.1 hc).1; omega)
        (by have := (mem_Ioc.1 hc).2; omega))).2.1) (mem_Ioc.2 ⟨by omega, by omega⟩)
    rw [hkM] at hle
    unfold ipos
    rcases (p01 (n - Y - 1) (mem _ (by omega) (by omega))).2.1 with e | e
    · rw [e]; split_ifs <;> norm_num
    · rw [e] at hle ⊢
      have : 1 ≤ kM := by exact_mod_cast hle
      simp [this]
  have k3 : x.call (n - Y + 1) ≤ ipos (Y - bH) := by
    have hle : x.call (n - Y + 1) ≤ hi n x.call (n - Y) :=
      single_le_sum (fun c hc => (hx c (mem c (by have := (mem_Ioc.1 hc).1; omega)
        (mem_Ioc.1 hc).2)).2.1) (mem_Ioc.2 ⟨by omega, by omega⟩)
    rw [htc'] at hle
    unfold ipos
    rcases (p01 (n - Y + 1) (mem _ (by omega) (by omega))).2.1 with e | e
    · rw [e]; split_ifs <;> norm_num
    · rw [e] at hle ⊢
      have : 1 ≤ Y - bH := by exact_mod_cast hle
      simp [this]
  refine ⟨?_, ?_, ?_, ?_, fun hφ => ?_, fun hφ => ?_, fun hψ => ?_, fun hψ => ?_⟩
  · rw [v0, ew1, c1f, c1k, ← e1f, ← e1k, ← u0]; exact wx0
  · rw [v2p, ew2, c2k, c2pk]
    rw [u2p, e2k] at wx2p
    linarith [mul_le_mul_of_nonneg_left k3 hβ.le]
  · rw [v1p, ew1, c1k, c1pf, c1pk]
    rw [u1p, e1k, k1] at wx1p
    linarith [mul_le_mul_of_nonneg_left f1 (by linarith : (0 : K) ≤ 2 + β)]
  · rw [v2m, ew2, c2f, c2k, c2mk]
    rw [u2m, e2f, e2k] at wx2m
    linarith [mul_le_mul_of_nonneg_left k2 hβ.le]
  · rw [ew1]; exact le_antisymm (wx1.2.2.1 hφ) (wx1.2.2.2 hφ1)
  · rw [ew1]; exact wx1.2.2.2 hφ1
  · rw [ew2]; exact le_antisymm (wx2.2.2.1 hψ) (wx2.2.2.2 hψ1)
  · rw [ew2]; exact wx2.2.2.2 hψ1

end canon_opt

/-! ### The conditions in closed form -/

/-- The conditions of Theorem 3(a) in terms of `w(d₁)`, `w(d₂)` and the indicators `[M - k_M > 0]`,
`[k_M > 0]` and `[k_H > 0]`. -/
def CritW (β φ ψ w1 w2 pF pK pH : K) (a1 a2 : Act) : Prop :=
  w1 - 2 * (a1.ind .F : K) + β * (a1.ind .K : K) ≤ 0 ∧
  w2 - β * ((a2.ind .K : K) + pH) ≤ 0 ∧
  0 ≤ w1 + 2 * pF - β * ((a1.ind .K : K) + (1 - pF)) ∧
  0 ≤ w2 - 2 * (a2.ind .F : K) + β * (pK + (a2.ind .K : K)) ∧
  (0 < φ → w1 = 0) ∧ (φ = 0 → 0 ≤ w1) ∧ (0 < ψ → w2 = 0) ∧ (ψ = 0 → 0 ≤ w2)

/-- The conditions of Theorem 3(a) for the canonical strategy with `M - k_M = fM` folds between
`d₁` and `d₂`, `k_M` calls there and `k_H` calls above `d₂`, as in the proof of Theorem 3(b). -/
def Crit (β φ ψ : K) (fM kM kH : ℕ) (a1 a2 : Act) : Prop :=
  CritW β φ ψ (β * ((kM : K) + (a2.ind .K : K) + (kH : K)) - 2 * ((fM : K) + (a2.ind .F : K)))
    (β * ((kH : K) - (kM : K) - (a1.ind .K : K))) (ipos fM) (ipos kM) (ipos kH) a1 a2

section crit

variable {n X Y bL kM bH : ℕ} {a1 a2 : Act} {β φ ψ : K}

/-- For a canonical strategy, the conditions on `w` are those of `Crit`. -/
lemma wcond_iff (hv : CValid n X Y bL kM bH a1 a2) :
    WCond n β X Y φ ψ (canon (K := K) n X Y bL kM bH a1 a2) ↔
      Crit β φ ψ (n - Y - X - 2 - kM) kM (Y - bH) a1 a2 := by
  obtain ⟨v1, v2, v0, v1p, v2m, v2p⟩ := shape_six (β := β) (canon_shape (K := K) hv) hv.hX hv.hY hv.hM
  obtain ⟨c1k, c1f⟩ := canon_d1 (K := K) hv
  obtain ⟨c2k, c2f⟩ := canon_d2 (K := K) hv
  obtain ⟨c1pf, c1pk⟩ := canon_d1p (K := K) hv
  rw [canon_mid_call hv, canon_hi_call hv, c2k, canon_mid_fold hv, c2f] at v1
  rw [canon_hi_call hv, c1k, canon_mid_call hv] at v2
  rw [c1f, c1k] at v0
  rw [c1pf, c1k, c1pk] at v1p
  rw [c2f, canon_d2m hv, c2k] at v2m
  rw [c2k, canon_d2p hv] at v2p
  replace v2 : ww n β (canon (K := K) n X Y bL kM bH a1 a2) (n - Y) =
      β * (((Y - bH : ℕ) : K) - kM - a1.ind .K) := by rw [v2]; ring
  unfold WCond Crit CritW
  rw [v0, v1p, v2m, v2p, v1, v2]

end crit

/-- A canonical strategy that meets the conditions of Theorem 3(a), with `X = ⌊μ⌋`, `Y = ⌊ν⌋`,
`φ = μ - ⌊μ⌋` and `ψ = ν - ⌊ν⌋`. -/
def Good (n : ℕ) (β : K) (X Y : ℕ) (φ ψ : K) (bL kM bH : ℕ) (a1 a2 : Act) : Prop :=
  CValid n X Y bL kM bH a1 a2 ∧ (a1 = .K → φ = 0) ∧ (a2 = .F → ψ = 0) ∧
    β * bH = (2 + β) * bL ∧ Crit β φ ψ (n - Y - X - 2 - kM) kM (Y - bH) a1 a2

section theorem3a

variable [FloorRing K] {n : ℕ} {β : K}

/-- The condition of Theorem 3(a) for the deck size `n` and the bet `β`. -/
def PureCond (n : ℕ) (β : K) : Prop :=
  ∃ bL kM bH : ℕ, ∃ a1 a2 : Act, Good n β ⌊mu n β⌋₊ ⌊nu n β⌋₊ (mu n β - ⌊mu n β⌋₊)
    (nu n β - ⌊nu n β⌋₊) bL kM bH a1 a2

/-- A canonical strategy that meets the conditions of Theorem 3(a) is optimal. -/
theorem canon_optX (hβ : 0 < β) (hn : n0 β ≤ n) {bL kM bH : ℕ} {a1 a2 : Act}
    (hg : Good n β ⌊mu n β⌋₊ ⌊nu n β⌋₊ (mu n β - ⌊mu n β⌋₊) (nu n β - ⌊nu n β⌋₊) bL kM bH a1 a2) :
    OptX n β (canon (K := K) n ⌊mu n β⌋₊ ⌊nu n β⌋₊ bL kM bH a1 a2) := by
  have h := hyp_of_le hβ hn
  obtain ⟨hv, ha1, ha2, hz, hc⟩ := hg
  have hw := (wcond_iff hv).2 hc
  have ey : yn n β = yS n (mu n β) (nu n β) (lam n β) := rfl
  have hy1 : IsSecond n (yn n β) := yn_isSecond hβ (by have := h.hXY; omega)
  obtain ⟨hxy, hyx⟩ := canon_saddle h hv (fun e => (sub_eq_zero.1 (ha1 e)))
    (fun e => (sub_eq_zero.1 (ha2 e))) hz hw
  rw [← ey] at hxy hyx
  obtain ⟨s1, s2⟩ := saddle (ofAct_isFirst n _) hy1 hxy hyx
  obtain ⟨hx0, -, -, -, h3⟩ := theorem1 hβ hn
  refine ⟨ofAct_isFirst n _, fun y hy => ?_⟩
  calc valueSum n β = payoff n β (xn n β) (yn n β) := h3.symm
    _ ≤ _ := s1 _ hx0
    _ ≤ _ := s2 y hy

/-- **Theorem 3(a).** For `n ≥ n₀(β)`, the first player has an optimal strategy without
randomisation if and only if some canonical strategy meets the conditions; it is then optimal. -/
theorem theorem3a (hβ : 0 < β) (hn : n0 β ≤ n) :
    (∃ x, IsPure1 n x ∧ OptX n β x) ↔ PureCond n β := by
  refine ⟨fun ⟨x, hp, hx⟩ => ?_, fun ⟨bL, kM, bH, a1, a2, hg⟩ =>
    ⟨_, ofAct_pure n _, canon_optX hβ hn hg⟩⟩
  have h := hyp_of_le hβ hn
  have hy := yn_optY hβ hn
  obtain ⟨hxy, hyx⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  obtain ⟨bL, kM, bH, a1, a2, hv, ha1, ha2, hz, hw⟩ := pure_canon h hx.1 hp hxy hyx
  exact ⟨bL, kM, bH, a1, a2, hv, fun e => sub_eq_zero.2 (ha1 e), fun e => sub_eq_zero.2 (ha2 e),
    hz, (wcond_iff hv).1 hw⟩

end theorem3a

end Kuhn
