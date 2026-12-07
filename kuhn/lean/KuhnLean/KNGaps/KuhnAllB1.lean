import KuhnLean.KNGaps.KuhnAllDefs
import KuhnLean.Kuhn.First

/-!
# Kuhn poker: which strategies of the first player are optimal

The description in part (b) of Theorem `thm:all` of *Kuhn Poker with n Cards and Any Bet Size*: for
`n ≥ n₀(β)`, a strategy of the first player is optimal if and only if it satisfies the conditions
`CondB` (`optX_iff`).  The theorem states this from `n₁(β)` on; `n₀(β)`, the bound of Theorem
`thm:first`(a) on the strategies that do not randomise, is enough.

As `y_n` is optimal, a strategy `x` of the first player is optimal if and only if `x` and `y_n` are
best replies to each other.  Lemma `lem:his` (`lemma_his`) tells which actions are best against
`y_n` at each card.  If `x` uses only these, `z` is constant from `d₁ + 1` to `d₂` (`zz_mid`), so
that `y_n` calls and folds as a best reply if and only if `β b_H = (2 + β) b_L`; the conditions on
`w` say that `y_n` bets and checks as a best reply.
-/

namespace KNGaps.KuhnAll.BAux

open Kuhn KNGaps.KuhnLemHis Finset

variable {n : ℕ} {β : ℝ}

/-! ## The cards `d₀`, `d₁`, `d₂` and the strategy `y_n`, card by card -/

/-- The order of the cards: `2 ≤ d₁ < d₀ < d₂ < n`. -/
lemma cards (hβ : 0 < β) (hn : n0 β ≤ n) :
    2 ≤ dc1 n β ∧ dc1 n β < dc0 n β ∧ dc0 n β < dc2 n β ∧ dc2 n β < n := by
  have h := hyp_of_le hβ hn
  obtain ⟨-, -, -, h1, h2, -⟩ := lemma_his hβ h.hμ1
  have hX1 : 1 ≤ ⌊mu n β⌋₊ := by
    have : (0 : ℝ) < ⌊mu n β⌋₊ := by linarith [h.hX', h.hμ1]
    exact_mod_cast this
  have hY1 : 1 ≤ ⌊nu n β⌋₊ := by
    have : (0 : ℝ) < ⌊nu n β⌋₊ := by
      have := h.hμν
      have := h.hμ1
      have : β * mu n β < β * nu n β := by nlinarith
      have : mu n β < nu n β := lt_of_mul_lt_mul_left this hβ.le
      linarith [h.hY']
    exact_mod_cast this
  have hXY := h.hXY
  refine ⟨?_, h1, h2, ?_⟩
  · unfold dc1; omega
  · unfold dc2; omega

lemma yn_eq (n : ℕ) (β : ℝ) : yn n β = yS n (mu n β) (nu n β) (lam n β) := rfl

lemma fract_mu (hβ : 0 < β) (hn : n0 β ≤ n) : Int.fract (mu n β) = mu n β - ⌊mu n β⌋₊ := by
  have h := hyp_of_le hβ hn
  rw [← Int.self_sub_floor, floor_cast (by linarith [h.hμ1])]

lemma fract_nu (hβ : 0 < β) (hn : n0 β ≤ n) : Int.fract (nu n β) = nu n β - ⌊nu n β⌋₊ := by
  have h := hyp_of_le hβ hn
  rw [← Int.self_sub_floor, floor_cast (le_trans (Nat.cast_nonneg _) h.hY)]

/-- The bets of `y_n` after a check. -/
lemma yn_bet (hβ : 0 < β) (hn : n0 β ≤ n) :
    (∀ d, 1 ≤ d → d < dc1 n β → (yn n β).bet d = 1) ∧
    (yn n β).bet (dc1 n β) = Int.fract (mu n β) ∧
    (∀ d, dc1 n β < d → d < dc2 n β → (yn n β).bet d = 0) ∧
    (yn n β).bet (dc2 n β) = Int.fract (nu n β) ∧
    (∀ d, dc2 n β < d → d ≤ n → (yn n β).bet d = 1) := by
  have h := hyp_of_le hβ hn
  have hXY := h.hXY
  rw [yn_eq, fract_mu hβ hn, fract_nu hβ hn]
  unfold dc1 dc2
  exact ⟨fun d h1 h2 => yS_bet_low h h1 (by omega), yS_bet_d1 h,
    fun d h1 h2 => yS_bet_mid h (by omega) (by omega), yS_bet_d2 h (by omega),
    fun d h1 h2 => yS_bet_top h (by omega) h2⟩

/-- The calls of `y_n`: only from `d₀` on, for sure above `d₀`, and not for sure at `d₀`. -/
lemma yn_call (hβ : 0 < β) (hn : n0 β ≤ n) :
    (∀ d, 0 < (yn n β).call d → dc0 n β ≤ d) ∧
    (∀ d, d ≤ n → (yn n β).call d < 1 → d ≤ dc0 n β) ∧
    (yn n β).call (dc0 n β) < 1 ∧ (yn n β).call (dc0 n β + 1) = 1 := by
  have h := hyp_of_le hβ hn
  have hXL := h.hXL
  rw [yn_eq]
  unfold dc0
  refine ⟨fun d hd => ?_, fun d h1 h2 => ?_, (yS_call_d0 h).1, (yS_call_d0 h).2⟩
  · have := yS_call_pos h hd; omega
  · have := yS_call_lt h h1 h2; omega

/-! ## `z` between `d₁` and `d₂` -/

/-- If the first player never bets with the cards from `d₁ + 1` to `d₂`, then `z` is constant there,
equal to `β b_H - (2 + β) b_L`. -/
lemma zz_mid {x : First ℝ} (hd2n : dc2 n β ≤ n)
    (hmid : ∀ c, dc1 n β < c → c < dc2 n β → x.bet c = 0) (hd2 : x.bet (dc2 n β) = 0) {d : ℕ}
    (h1 : dc1 n β < d) (h2 : d ≤ dc2 n β) :
    zz n β x d = β * bH n β x - (2 + β) * bL n β x := by
  have h0 : ∀ c, dc1 n β < c → c ≤ dc2 n β → x.bet c = 0 := fun c k1 k2 => by
    rcases k2.lt_or_eq with k | k
    · exact hmid c k1 k
    · rw [k]; exact hd2
  have e1 : lo x.bet d = bL n β x := by
    unfold lo bL
    rw [show Icc 1 (dc1 n β) = Ico 1 (dc1 n β + 1) by ext c; simp only [mem_Icc, mem_Ico]; omega,
      ← sum_Ico_consecutive _ (show 1 ≤ dc1 n β + 1 by omega) (show dc1 n β + 1 ≤ d by omega),
      sum_Ico_const (a := dc1 n β + 1) (b := d) (v := 0) fun c k1 k2 => h0 c (by omega) (by omega)]
    simp
  have e2 : hi n x.bet d = bH n β x := by
    unfold hi bH
    rw [← sum_Ioc_consecutive _ h2 hd2n,
      sum_Ioc_const (a := d) (b := dc2 n β) (v := 0) fun c k1 k2 => h0 c (by omega) k2]
    simp
  rw [zz, e1, e2]

/-! ## The equivalence -/

/-- An optimal strategy of the first player satisfies the conditions `CondB`. -/
lemma condB_of_optX (hβ : 0 < β) (hn : n0 β ≤ n) {x : First ℝ} (hx : OptX n β x) :
    CondB n β x := by
  have h := hyp_of_le hβ hn
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn
  have hy := yn_optY hβ hn
  obtain ⟨hxy, hyx⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  obtain ⟨-, -, -, -, -, -, a2, a3, b1, b2, b3, d1⟩ := lemma_his hβ h.hμ1
  obtain ⟨y1, y2, y3, y4, y5⟩ := yn_bet hβ hn
  obtain ⟨-, -, y6, y7⟩ := yn_call hβ hn
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have Mxs : ∀ c, WB n β (yn n β) c ≤ Mx n β (yn n β) c ∧
      WK n β (yn n β) c ≤ Mx n β (yn n β) c ∧ WF n β (yn n β) c ≤ Mx n β (yn n β) c := fun c =>
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  -- an action that is not best is not used
  have kB : ∀ c, 1 ≤ c → c ≤ n → WB n β (yn n β) c < Mx n β (yn n β) c → x.bet c = 0 :=
    fun c k1 k2 k3 => by
      by_contra k
      exact absurd ((hxy c (mem c k1 k2)).1 (lt_of_le_of_ne (hx.1 c (mem c k1 k2)).1 (Ne.symm k)))
        (not_le.2 k3)
  have kK : ∀ c, 1 ≤ c → c ≤ n → WK n β (yn n β) c < Mx n β (yn n β) c → x.call c = 0 :=
    fun c k1 k2 k3 => by
      by_contra k
      exact absurd ((hxy c (mem c k1 k2)).2.1
        (lt_of_le_of_ne (hx.1 c (mem c k1 k2)).2.1 (Ne.symm k))) (not_le.2 k3)
  have kF : ∀ c, 1 ≤ c → c ≤ n → WF n β (yn n β) c < Mx n β (yn n β) c → x.fold c = 0 :=
    fun c k1 k2 k3 => by
      by_contra k
      exact absurd ((hxy c (mem c k1 k2)).2.2
        (lt_of_le_of_ne (hx.1 c (mem c k1 k2)).2.2.1 (Ne.symm k))) (not_le.2 k3)
  have hφ0 := Int.fract_nonneg (mu n β)
  have hψ0 := Int.fract_nonneg (nu n β)
  have hφ1 := Int.fract_lt_one (mu n β)
  have hψ1 := Int.fract_lt_one (nu n β)
  have hmid : ∀ c, dc1 n β < c → c < dc2 n β → x.bet c = 0 := fun c k1 k2 =>
    kB c (by omega) (by omega) ((b1 c k1 k2).2.trans_le (Mxs c).2.2)
  have hd2 : x.bet (dc2 n β) = 0 := kB _ (by omega) (by omega) (b3.trans_le (Mxs _).2.1)
  have w1 := hyx (dc1 n β) (mem _ (by omega) (by omega))
  have w2 := hyx (dc2 n β) (mem _ (by omega) (by omega))
  rw [y2] at w1
  rw [y4] at w2
  refine
    { low := fun c k1 k2 => kK c k1 (by omega) ((a2 c k1 k2).trans_le (Mxs c).2.2)
      atd1 := fun hφ => ?_
      mid := hmid
      atd2 := hd2
      atd2' := fun hψ => ?_
      high := fun c k1 k2 => kF c (by omega) k2 ((d1 c k1 k2).2.trans_le (Mxs c).2.1)
      bets := ?_
      w_low := fun d k1 k2 =>
        (hyx d (mem d k1 (by omega))).2.2.1 (by rw [y1 d k1 k2]; exact one_pos)
      w_mid := fun d k1 k2 => ?_
      w_high := fun d k1 k2 =>
        (hyx d (mem d (by omega) k2)).2.2.1 (by rw [y5 d k1 k2]; exact one_pos)
      w_d1 := fun hφ => le_antisymm (w1.2.2.1 hφ) (w1.2.2.2 hφ1)
      w_d2 := fun hψ => le_antisymm (w2.2.2.1 hψ) (w2.2.2.2 hψ1) }
  · refine kK _ (by omega) (by omega) (lt_of_lt_of_le ?_ (Mxs _).2.2)
    have : 0 < (2 + β) * Int.fract (mu n β) :=
      mul_pos (by linarith) (lt_of_le_of_ne hφ0 (Ne.symm hφ))
    linarith
  · refine kF _ (by omega) (by omega) (lt_of_lt_of_le ?_ (Mxs _).2.1)
    have : 0 < β * Int.fract (nu n β) := mul_pos hβ (lt_of_le_of_ne hψ0 (Ne.symm hψ))
    linarith
  · have z1 := (hyx (dc0 n β) (mem _ (by omega) (by omega))).2.1 y6
    have z2 := (hyx (dc0 n β + 1) (mem _ (by omega) (by omega))).1 (by rw [y7]; exact one_pos)
    rw [zz_mid (by omega) hmid hd2 (by omega) (by omega)] at z1 z2
    linarith
  · rcases k1.lt_or_eq with r1 | r1
    · rcases k2.lt_or_eq with r2 | r2
      · exact (hyx d (mem d (by omega) (by omega))).2.2.2 (by rw [y3 d r1 r2]; exact one_pos)
      · rw [r2]; exact w2.2.2.2 hψ1
    · rw [← r1]; exact w1.2.2.2 hφ1

/-- A strategy of the first player that satisfies the conditions `CondB` is optimal. -/
lemma optX_of_condB (hβ : 0 < β) (hn : n0 β ≤ n) {x : First ℝ} (hx : IsFirst n x)
    (hc : CondB n β x) : OptX n β x := by
  have h := hyp_of_le hβ hn
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn
  obtain ⟨-, -, -, -, -, a1, a2, a3, b1, b2, b3, d1⟩ := lemma_his hβ h.hμ1
  obtain ⟨y1, y2, y3, y4, y5⟩ := yn_bet hβ hn
  obtain ⟨y6, y7, -, -⟩ := yn_call hβ hn
  have hφ0 := Int.fract_nonneg (mu n β)
  have hψ0 := Int.fract_nonneg (nu n β)
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  -- `x` uses only actions that are best against `y_n`
  have hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β (yn n β) c ≤ WB n β (yn n β) c) ∧
      (0 < x.call c → Mx n β (yn n β) c ≤ WK n β (yn n β) c) ∧
      (0 < x.fold c → Mx n β (yn n β) c ≤ WF n β (yn n β) c) := fun c hcm => by
    obtain ⟨k1, k2⟩ := mem_Icc.1 hcm
    unfold Mx
    rcases lt_trichotomy c (dc1 n β) with r | r | r
    · obtain ⟨e1, e2⟩ := a1 c k1 r.le
      have e3 := a2 c k1 r
      refine ⟨fun _ => ?_, fun hp => ?_, fun _ => ?_⟩
      · exact max_le le_rfl (max_le (by linarith) (by linarith))
      · exact absurd hp (by rw [hc.low c k1 r]; exact lt_irrefl 0)
      · exact max_le (by linarith) (max_le e3.le le_rfl)
    · subst r
      obtain ⟨e1, e2⟩ := a1 _ k1 le_rfl
      have e3 : WK n β (yn n β) (dc1 n β) ≤ WF n β (yn n β) (dc1 n β) := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + β) hφ0
        linarith
      refine ⟨fun _ => ?_, fun hp => ?_, fun _ => ?_⟩
      · exact max_le le_rfl (max_le (by linarith) (by linarith))
      · have hφ : Int.fract (mu n β) = 0 := by
          by_contra hφ
          exact absurd hp (by rw [hc.atd1 hφ]; exact lt_irrefl 0)
        rw [hφ, mul_zero, sub_eq_zero] at a3
        exact max_le (by linarith) (max_le le_rfl (by linarith))
      · exact max_le (by linarith) (max_le e3 le_rfl)
    · rcases lt_trichotomy c (dc2 n β) with s | s | s
      · obtain ⟨e1, e2⟩ := b1 c r s
        refine ⟨fun hp => ?_, fun _ => ?_, fun _ => ?_⟩
        · exact absurd hp (by rw [hc.mid c r s]; exact lt_irrefl 0)
        · exact max_le (by linarith) (max_le le_rfl e1.ge)
        · exact max_le e2.le (max_le e1.le le_rfl)
      · subst s
        have e3 : WF n β (yn n β) (dc2 n β) ≤ WK n β (yn n β) (dc2 n β) := by
          have := mul_nonneg hβ.le hψ0
          linarith
        refine ⟨fun hp => ?_, fun _ => ?_, fun hp => ?_⟩
        · exact absurd hp (by rw [hc.atd2]; exact lt_irrefl 0)
        · exact max_le b3.le (max_le le_rfl e3)
        · have hψ : Int.fract (nu n β) = 0 := by
            by_contra hψ
            exact absurd hp (by rw [hc.atd2' hψ]; exact lt_irrefl 0)
          rw [hψ, mul_zero, sub_eq_zero] at b2
          exact max_le (by linarith) (max_le b2.le le_rfl)
      · obtain ⟨e1, e2⟩ := d1 c s k2
        refine ⟨fun _ => ?_, fun _ => ?_, fun hp => ?_⟩
        · exact max_le le_rfl (max_le e1.ge (by linarith))
        · exact max_le e1.le (max_le le_rfl e2.le)
        · exact absurd hp (by rw [hc.high c s k2]; exact lt_irrefl 0)
  -- `z` does not increase, and vanishes at `d₀`
  have z0 : zz n β x (dc0 n β) = 0 := by
    rw [zz_mid (by omega) hc.mid hc.atd2 c2 c3.le, hc.bets, sub_self]
  have zmono : ∀ e, 1 ≤ e → e < n → zz n β x (e + 1) ≤ zz n β x e := fun e h1 h2 => by
    rw [zz_succ x h1 h2]
    have := mul_nonneg hβ.le (hx (e + 1) (mem _ (by omega) (by omega))).1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + β) (hx e (mem _ h1 h2.le)).1
    linarith
  -- `y_n` is a best reply to `x`
  have hyx : ∀ d ∈ Icc 1 n, (0 < (yn n β).call d → zz n β x d ≤ 0) ∧
      ((yn n β).call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < (yn n β).bet d → ww n β x d ≤ 0) ∧ ((yn n β).bet d < 1 → 0 ≤ ww n β x d) :=
    fun d hd => by
    obtain ⟨k1, k2⟩ := mem_Icc.1 hd
    refine ⟨fun hp => ?_, fun hp => ?_, ?_⟩
    · rw [← z0]
      exact chain_ge zmono (by omega) (y6 d hp) k2
    · rw [← z0]
      exact chain_ge zmono k1 (y7 d k2 hp) (by omega)
    rcases lt_trichotomy d (dc1 n β) with r | r | r
    · rw [y1 d k1 r]
      exact ⟨fun _ => hc.w_low d k1 r, fun hp => absurd hp (lt_irrefl 1)⟩
    · subst r
      rw [y2]
      exact ⟨fun hp => (hc.w_d1 hp).le, fun _ => hc.w_mid _ le_rfl (by omega)⟩
    · rcases lt_trichotomy d (dc2 n β) with s | s | s
      · rw [y3 d r s]
        exact ⟨fun hp => absurd hp (lt_irrefl 0), fun _ => hc.w_mid d r.le s.le⟩
      · subst s
        rw [y4]
        exact ⟨fun hp => (hc.w_d2 hp).le, fun _ => hc.w_mid _ r.le le_rfl⟩
      · rw [y5 d s k2]
        exact ⟨fun _ => hc.w_high d s k2, fun hp => absurd hp (lt_irrefl 1)⟩
  obtain ⟨hx0, hy0, -, -, h3⟩ := theorem1 hβ hn
  obtain ⟨s1, s2⟩ := saddle hx hy0 hxy hyx
  refine ⟨hx, fun y hy => ?_⟩
  calc valueSum n β = payoff n β (xn n β) (yn n β) := h3.symm
    _ ≤ _ := s1 _ hx0
    _ ≤ _ := s2 y hy

/-- **Theorem `thm:all`(b), the description**, for `n ≥ n₀(β)`: a strategy of the first player is
optimal if and only if it satisfies the conditions `CondB`. -/
theorem optX_iff (hβ : 0 < β) (hn : n0 β ≤ n) {x : First ℝ} (hx : IsFirst n x) :
    OptX n β x ↔ CondB n β x :=
  ⟨condB_of_optX hβ hn, optX_of_condB hβ hn hx⟩

end KNGaps.KuhnAll.BAux
