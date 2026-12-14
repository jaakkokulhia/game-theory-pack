import KuhnLean.LimRand.Statements

/-!
# Lemma `lem:optimal`: the optimal strategies of the first player

Lemma `lem:optimal` of *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect
Randomisation*: for `β > 0` and `n ≥ n₀(β)`, or the bet 1 and `n ∈ {4, 6}`, a strategy of the first
player is optimal if and only if it satisfies the conditions `CondB` (`lem_optimal`).

For `n ≥ n₀(β)` this is `KNGaps.KuhnAll.BAux.optX_iff` of the earlier paper. Its proof uses only
that `y_n` is optimal, that some strategy of the first player is optimal, and the conclusions of
Lemma 14 of the earlier paper (the best replies to `y_n`, with `d₁ < d₀ < d₂`), together with the
description of `y_n` card by card. The structure `HisFacts` collects these facts, and
`optX_iff_of_his` redoes the proof from them. For the bet 1 and `n ∈ {4, 6}`, where `μ < 1`, the
facts are checked by exact computation (`his4`, `his6`), and `y_n` is optimal by Corollary 25 of
the earlier paper (`cor_all1`).

Also: `x_n` is optimal on these decks (`xn_optX'`), and `0 < π < d₁ ≤ σ ≤ d₂ - 1 < d₂ ≤ θ < n`
(`masses'`), which Theorem `thm:first` uses.
-/

namespace LimRand.Optimal

open Kuhn KNGaps.KuhnLemHis KNGaps.KuhnAll Finset

/-- The facts about `y_n` that the proof of Lemma `lem:optimal` uses: `β > 0`, the order of the
cards `1 ≤ d₁ < d₀ < d₂ < n`, the conclusions of Lemma 14 of the earlier paper (`lemma_his`), the
bets and calls of `y_n` card by card, the optimality of `y_n`, and that some strategy of the first
player is optimal. -/
structure HisFacts (n : ℕ) (β : ℝ) : Prop where
  hβ : 0 < β
  c1 : 1 ≤ dc1 n β
  c2 : dc1 n β < dc0 n β
  c3 : dc0 n β < dc2 n β
  c4 : dc2 n β < n
  a1 : ∀ c, 1 ≤ c → c ≤ dc1 n β →
    WB n β (yn n β) c = 1 - n ∧ WF n β (yn n β) c = 1 - n
  a2 : ∀ c, 1 ≤ c → c < dc1 n β → WK n β (yn n β) c < WF n β (yn n β) c
  a3 : WK n β (yn n β) (dc1 n β) - WF n β (yn n β) (dc1 n β) = -(2 + β) * Int.fract (mu n β)
  b1 : ∀ c, dc1 n β < c → c < dc2 n β →
    WK n β (yn n β) c = WF n β (yn n β) c ∧ WB n β (yn n β) c < WF n β (yn n β) c
  b2 : WK n β (yn n β) (dc2 n β) - WF n β (yn n β) (dc2 n β) = β * Int.fract (nu n β)
  b3 : WB n β (yn n β) (dc2 n β) < WK n β (yn n β) (dc2 n β)
  d1 : ∀ c, dc2 n β < c → c ≤ n →
    WB n β (yn n β) c = WK n β (yn n β) c ∧ WF n β (yn n β) c < WK n β (yn n β) c
  y1 : ∀ d, 1 ≤ d → d < dc1 n β → (yn n β).bet d = 1
  y2 : (yn n β).bet (dc1 n β) = Int.fract (mu n β)
  y3 : ∀ d, dc1 n β < d → d < dc2 n β → (yn n β).bet d = 0
  y4 : (yn n β).bet (dc2 n β) = Int.fract (nu n β)
  y5 : ∀ d, dc2 n β < d → d ≤ n → (yn n β).bet d = 1
  y6 : ∀ d, 1 ≤ d → d ≤ n → 0 < (yn n β).call d → dc0 n β ≤ d
  y7 : ∀ d, 1 ≤ d → d ≤ n → (yn n β).call d < 1 → d ≤ dc0 n β
  y8 : (yn n β).call (dc0 n β) < 1
  y9 : (yn n β).call (dc0 n β + 1) = 1
  optY : OptY n β (yn n β)
  optX : ∃ x, OptX n β x

section general

variable {n : ℕ} {β : ℝ}

/-- An optimal strategy of the first player satisfies `CondB` (the proof of
`KNGaps.KuhnAll.BAux.condB_of_optX`, from `HisFacts`). -/
lemma condB_of_optX' (h : HisFacts n β) {x : First ℝ} (hx : OptX n β x) : CondB n β x := by
  have hβ := h.hβ
  have c1 := h.c1
  have c2 := h.c2
  have c3 := h.c3
  have c4 := h.c4
  have hy := h.optY
  obtain ⟨hxy, hyx⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have Mxs : ∀ c, WB n β (yn n β) c ≤ Mx n β (yn n β) c ∧
      WK n β (yn n β) c ≤ Mx n β (yn n β) c ∧ WF n β (yn n β) c ≤ Mx n β (yn n β) c := fun c =>
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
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
    kB c (by omega) (by omega) ((h.b1 c k1 k2).2.trans_le (Mxs c).2.2)
  have hd2 : x.bet (dc2 n β) = 0 := kB _ (by omega) (by omega) (h.b3.trans_le (Mxs _).2.1)
  have w1 := hyx (dc1 n β) (mem _ (by omega) (by omega))
  have w2 := hyx (dc2 n β) (mem _ (by omega) (by omega))
  rw [h.y2] at w1
  rw [h.y4] at w2
  have a3 := h.a3
  have b2 := h.b2
  refine
    { low := fun c k1 k2 => kK c k1 (by omega) ((h.a2 c k1 k2).trans_le (Mxs c).2.2)
      atd1 := fun hφ => ?_
      mid := hmid
      atd2 := hd2
      atd2' := fun hψ => ?_
      high := fun c k1 k2 => kF c (by omega) k2 ((h.d1 c k1 k2).2.trans_le (Mxs c).2.1)
      bets := ?_
      w_low := fun d k1 k2 =>
        (hyx d (mem d k1 (by omega))).2.2.1 (by rw [h.y1 d k1 k2]; exact one_pos)
      w_mid := fun d k1 k2 => ?_
      w_high := fun d k1 k2 =>
        (hyx d (mem d (by omega) k2)).2.2.1 (by rw [h.y5 d k1 k2]; exact one_pos)
      w_d1 := fun hφ => le_antisymm (w1.2.2.1 hφ) (w1.2.2.2 hφ1)
      w_d2 := fun hψ => le_antisymm (w2.2.2.1 hψ) (w2.2.2.2 hψ1) }
  · refine kK _ (by omega) (by omega) (lt_of_lt_of_le ?_ (Mxs _).2.2)
    have : 0 < (2 + β) * Int.fract (mu n β) :=
      mul_pos (by linarith) (lt_of_le_of_ne hφ0 (Ne.symm hφ))
    linarith
  · refine kF _ (by omega) (by omega) (lt_of_lt_of_le ?_ (Mxs _).2.1)
    have : 0 < β * Int.fract (nu n β) := mul_pos hβ (lt_of_le_of_ne hψ0 (Ne.symm hψ))
    linarith
  · have z1 := (hyx (dc0 n β) (mem _ (by omega) (by omega))).2.1 h.y8
    have z2 := (hyx (dc0 n β + 1) (mem _ (by omega) (by omega))).1 (by rw [h.y9]; exact one_pos)
    rw [BAux.zz_mid (by omega) hmid hd2 (by omega) (by omega)] at z1 z2
    linarith
  · rcases k1.lt_or_eq with r1 | r1
    · rcases k2.lt_or_eq with r2 | r2
      · exact (hyx d (mem d (by omega) (by omega))).2.2.2 (by rw [h.y3 d r1 r2]; exact one_pos)
      · rw [r2]; exact w2.2.2.2 hψ1
    · rw [← r1]; exact w1.2.2.2 hφ1

/-- A strategy of the first player that satisfies `CondB` is optimal (the proof of
`KNGaps.KuhnAll.BAux.optX_of_condB`, from `HisFacts`). -/
lemma optX_of_condB' (h : HisFacts n β) {x : First ℝ} (hx : IsFirst n x)
    (hc : CondB n β x) : OptX n β x := by
  have hβ := h.hβ
  have c1 := h.c1
  have c2 := h.c2
  have c3 := h.c3
  have c4 := h.c4
  have a3 := h.a3
  have b2 := h.b2
  have b3 := h.b3
  have hφ0 := Int.fract_nonneg (mu n β)
  have hψ0 := Int.fract_nonneg (nu n β)
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β (yn n β) c ≤ WB n β (yn n β) c) ∧
      (0 < x.call c → Mx n β (yn n β) c ≤ WK n β (yn n β) c) ∧
      (0 < x.fold c → Mx n β (yn n β) c ≤ WF n β (yn n β) c) := fun c hcm => by
    obtain ⟨k1, k2⟩ := mem_Icc.1 hcm
    unfold Mx
    rcases lt_trichotomy c (dc1 n β) with r | r | r
    · obtain ⟨e1, e2⟩ := h.a1 c k1 r.le
      have e3 := h.a2 c k1 r
      refine ⟨fun _ => ?_, fun hp => ?_, fun _ => ?_⟩
      · exact max_le le_rfl (max_le (by linarith) (by linarith))
      · exact absurd hp (by rw [hc.low c k1 r]; exact lt_irrefl 0)
      · exact max_le (by linarith) (max_le e3.le le_rfl)
    · subst r
      obtain ⟨e1, e2⟩ := h.a1 _ k1 le_rfl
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
      · obtain ⟨e1, e2⟩ := h.b1 c r s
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
      · obtain ⟨e1, e2⟩ := h.d1 c s k2
        refine ⟨fun _ => ?_, fun _ => ?_, fun hp => ?_⟩
        · exact max_le le_rfl (max_le e1.ge (by linarith))
        · exact max_le e1.le (max_le le_rfl e2.le)
        · exact absurd hp (by rw [hc.high c s k2]; exact lt_irrefl 0)
  have z0 : zz n β x (dc0 n β) = 0 := by
    rw [BAux.zz_mid (by omega) hc.mid hc.atd2 c2 c3.le, hc.bets, sub_self]
  have zmono : ∀ e, 1 ≤ e → e < n → zz n β x (e + 1) ≤ zz n β x e := fun e h1 h2 => by
    rw [zz_succ x h1 h2]
    have := mul_nonneg hβ.le (hx (e + 1) (mem _ (by omega) (by omega))).1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + β) (hx e (mem _ h1 h2.le)).1
    linarith
  have hyx : ∀ d ∈ Icc 1 n, (0 < (yn n β).call d → zz n β x d ≤ 0) ∧
      ((yn n β).call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < (yn n β).bet d → ww n β x d ≤ 0) ∧ ((yn n β).bet d < 1 → 0 ≤ ww n β x d) :=
    fun d hd => by
    obtain ⟨k1, k2⟩ := mem_Icc.1 hd
    refine ⟨fun hp => ?_, fun hp => ?_, ?_⟩
    · rw [← z0]
      exact chain_ge zmono (by omega) (h.y6 d k1 k2 hp) k2
    · rw [← z0]
      exact chain_ge zmono k1 (h.y7 d k1 k2 hp) (by omega)
    rcases lt_trichotomy d (dc1 n β) with r | r | r
    · rw [h.y1 d k1 r]
      exact ⟨fun _ => hc.w_low d k1 r, fun hp => absurd hp (lt_irrefl 1)⟩
    · subst r
      rw [h.y2]
      exact ⟨fun hp => (hc.w_d1 hp).le, fun _ => hc.w_mid _ le_rfl (by omega)⟩
    · rcases lt_trichotomy d (dc2 n β) with s | s | s
      · rw [h.y3 d r s]
        exact ⟨fun hp => absurd hp (lt_irrefl 0), fun _ => hc.w_mid d r.le s.le⟩
      · subst s
        rw [h.y4]
        exact ⟨fun hp => (hc.w_d2 hp).le, fun _ => hc.w_mid _ r.le le_rfl⟩
      · rw [h.y5 d s k2]
        exact ⟨fun _ => hc.w_high d s k2, fun hp => absurd hp (lt_irrefl 1)⟩
  obtain ⟨x0, hx0⟩ := h.optX
  obtain ⟨s1, s2⟩ := saddle hx h.optY.1 hxy hyx
  refine ⟨hx, fun y hy => ?_⟩
  calc valueSum n β ≤ payoff n β x0 (yn n β) := hx0.2 _ h.optY.1
    _ ≤ _ := s1 _ hx0.1
    _ ≤ _ := s2 y hy

/-- From `HisFacts`: a strategy of the first player is optimal if and only if it satisfies
`CondB`. -/
theorem optX_iff_of_his (h : HisFacts n β) {x : First ℝ} (hx : IsFirst n x) :
    OptX n β x ↔ CondB n β x :=
  ⟨condB_of_optX' h, optX_of_condB' h hx⟩

end general

/-! ## The bet 1 with four and six cards: exact computation -/

section small

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-- The facts `HisFacts` for the bet 1 and four cards (`d₁ = 1`, `d₀ = 2`, `d₂ = 3`,
`φ = ψ = 1/2`), by exact computation; `y_n` is optimal by `cor_all1`. -/
lemma his4 : HisFacts 4 1 := by
  have e0 : dc0 4 (1:ℝ) = 2 := by norm_num [dc0, lam]
  have e1 : dc1 4 (1:ℝ) = 1 := by norm_num [dc1, mu]
  have e2 : dc2 4 (1:ℝ) = 3 := by norm_num [dc2, nu]
  have fm : Int.fract (mu 4 (1:ℝ)) = 1 / 2 := by norm_num [mu, Int.fract]
  have fn : Int.fract (nu 4 (1:ℝ)) = 1 / 2 := by norm_num [nu, Int.fract]
  have hc := KNGaps.KuhnAllMain.cor_all1 (n := 4) (by norm_num)
  refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hc.1.2, hc.1.1⟩ <;>
  (try simp only [e0, e1, e2, fm, fn]) <;>
  first
  | (norm_num; done)
  | (intro c h1 h2; interval_cases c <;>
      norm_num [WB, WK, WF, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, yn, ov, lam, mu, nu]; done)
  | (intro c h1 h2 h3; interval_cases c <;> norm_num [yn, ov, lam, mu, nu] at h3 ⊢; done)
  | (norm_num [WB, WK, WF, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, yn, ov, lam, mu, nu]; done)

/-- The facts `HisFacts` for the bet 1 and six cards (`d₁ = 1`, `d₀ = 3`, `d₂ = 4`, `φ = 5/6`,
`ψ = 1/2`), by exact computation. -/
lemma his6 : HisFacts 6 1 := by
  have e0 : dc0 6 (1:ℝ) = 3 := by norm_num [dc0, lam]
  have e1 : dc1 6 (1:ℝ) = 1 := by norm_num [dc1, mu]
  have e2 : dc2 6 (1:ℝ) = 4 := by norm_num [dc2, nu]
  have fm : Int.fract (mu 6 (1:ℝ)) = 5 / 6 := by norm_num [mu, Int.fract]
  have fn : Int.fract (nu 6 (1:ℝ)) = 1 / 2 := by norm_num [nu, Int.fract]
  have hc := KNGaps.KuhnAllMain.cor_all1 (n := 6) (by norm_num)
  refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hc.1.2, hc.1.1⟩ <;>
  (try simp only [e0, e1, e2, fm, fn]) <;>
  first
  | (norm_num; done)
  | (intro c h1 h2; interval_cases c <;>
      norm_num [WB, WK, WF, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, yn, ov, lam, mu, nu]; done)
  | (intro c h1 h2 h3; interval_cases c <;> norm_num [yn, ov, lam, mu, nu] at h3 ⊢; done)
  | (norm_num [WB, WK, WF, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, yn, ov, lam, mu, nu]; done)


/-- `d₁`, `d₂`, `σ`, `θ` and `π` for the bet 1 and four cards. -/
lemma vals4 : d1 4 (1:ℝ) = 1 ∧ d2 4 (1:ℝ) = 3 ∧ sig 4 (1:ℝ) = 7 / 4 ∧ tht 4 (1:ℝ) = 13 / 4 ∧
    piK 4 (1:ℝ) = 1 / 4 := by
  have e1 : d1 4 (1:ℝ) = 1 := by norm_num [d1, mu]
  have e2 : d2 4 (1:ℝ) = 3 := by norm_num [d2, nu]
  have es : sig 4 (1:ℝ) = 7 / 4 := by rw [sig, e1, e2]; norm_num
  have et : tht 4 (1:ℝ) = 13 / 4 := by rw [tht, es, e2]; norm_num
  refine ⟨e1, e2, es, et, ?_⟩
  rw [piK, et]; norm_num

lemma xn4_isFirst : IsFirst 4 (xn 4 (1:ℝ)) := by
  obtain ⟨-, -, es, et, ep⟩ := vals4
  intro c hc
  obtain ⟨h1, h2⟩ := mem_Icc.1 hc
  interval_cases c <;> norm_num [xn, ov, es, et, ep]

/-- `x_4` satisfies `CondB` for the bet 1. -/
lemma xn4_condB : CondB 4 1 (xn 4 (1:ℝ)) := by
  obtain ⟨-, -, es, et, ep⟩ := vals4
  have e1 : dc1 4 (1:ℝ) = 1 := by norm_num [dc1, mu]
  have e2 : dc2 4 (1:ℝ) = 3 := by norm_num [dc2, nu]
  have fm : Int.fract (mu 4 (1:ℝ)) = 1 / 2 := by norm_num [mu, Int.fract]
  have fn : Int.fract (nu 4 (1:ℝ)) = 1 / 2 := by norm_num [nu, Int.fract]
  constructor <;> (try simp only [e1, e2, fm, fn]) <;>
  first
  | (norm_num [xn, ov, es, et, ep]; done)
  | (intro c h1 h2; interval_cases c <;>
      norm_num [ww, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, xn, ov, es, et, ep]; done)
  | (intro _; norm_num [ww, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, xn, ov, es, et, ep]; done)
  | (norm_num [bL, bH, e1, e2, sum_Ioc_succ_top, sum_Icc_succ_top, xn, ov, es, et, ep]; done)


/-- `d₁`, `d₂`, `σ`, `θ` and `π` for the bet 1 and six cards. -/
lemma vals6 : d1 6 (1:ℝ) = 1 ∧ d2 6 (1:ℝ) = 4 ∧ sig 6 (1:ℝ) = 9 / 4 ∧ tht 6 (1:ℝ) = 19 / 4 ∧
    piK 6 (1:ℝ) = 5 / 12 := by
  have e1 : d1 6 (1:ℝ) = 1 := by norm_num [d1, mu]
  have e2 : d2 6 (1:ℝ) = 4 := by norm_num [d2, nu]
  have es : sig 6 (1:ℝ) = 9 / 4 := by rw [sig, e1, e2]; norm_num
  have et : tht 6 (1:ℝ) = 19 / 4 := by rw [tht, es, e2]; norm_num
  refine ⟨e1, e2, es, et, ?_⟩
  rw [piK, et]; norm_num

lemma xn6_isFirst : IsFirst 6 (xn 6 (1:ℝ)) := by
  obtain ⟨-, -, es, et, ep⟩ := vals6
  intro c hc
  obtain ⟨h1, h2⟩ := mem_Icc.1 hc
  interval_cases c <;> norm_num [xn, ov, es, et, ep]

/-- `x_6` satisfies `CondB` for the bet 1. -/
lemma xn6_condB : CondB 6 1 (xn 6 (1:ℝ)) := by
  obtain ⟨-, -, es, et, ep⟩ := vals6
  have e1 : dc1 6 (1:ℝ) = 1 := by norm_num [dc1, mu]
  have e2 : dc2 6 (1:ℝ) = 4 := by norm_num [dc2, nu]
  have fm : Int.fract (mu 6 (1:ℝ)) = 5 / 6 := by norm_num [mu, Int.fract]
  have fn : Int.fract (nu 6 (1:ℝ)) = 1 / 2 := by norm_num [nu, Int.fract]
  constructor <;> (try simp only [e1, e2, fm, fn]) <;>
  first
  | (norm_num [xn, ov, es, et, ep]; done)
  | (intro c h1 h2; interval_cases c <;>
      norm_num [ww, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, xn, ov, es, et, ep]; done)
  | (intro _; norm_num [ww, lo, hi, sum_Ioc_succ_top, sum_Ico_succ_top, xn, ov, es, et, ep]; done)
  | (norm_num [bL, bH, e1, e2, sum_Ioc_succ_top, sum_Icc_succ_top, xn, ov, es, et, ep]; done)

end small

/-! ## The decks of Lemma `lem:optimal` -/

variable {n : ℕ} {β : ℝ}

/-- On the decks `Deck0`: `β > 0`, `n ≥ 1` and `1 ≤ d₁ < d₀ < d₂ < n`. -/
theorem cards' (hd : Deck0 n β) :
    0 < β ∧ 1 ≤ n ∧ 1 ≤ dc1 n β ∧ dc1 n β < dc0 n β ∧ dc0 n β < dc2 n β ∧ dc2 n β < n := by
  rcases hd with ⟨hβ, hn⟩ | ⟨rfl, rfl | rfl⟩
  · obtain ⟨c1, c2, c3, c4⟩ := BAux.cards hβ hn
    exact ⟨hβ, by omega, by omega, c2, c3, c4⟩
  · exact ⟨one_pos, by norm_num, his4.c1, his4.c2, his4.c3, his4.c4⟩
  · exact ⟨one_pos, by norm_num, his6.c1, his6.c2, his6.c3, his6.c4⟩

/-- **Lemma `lem:optimal`.** For `β > 0` and `n ≥ n₀(β)`, or the bet 1 and `n ∈ {4, 6}`, a
strategy of the first player is optimal if and only if it satisfies the conditions (i) and (ii) of
the lemma (`CondB`). For `n ≥ n₀(β)` this is `KNGaps.KuhnAll.BAux.optX_iff` of the earlier
paper; for the bet 1 and `n ∈ {4, 6}` its proof is redone from the facts `his4`, `his6`. -/
theorem lem_optimal : LemOptimal := by
  intro n β hd x hx
  rcases hd with ⟨hβ, hn⟩ | ⟨rfl, rfl | rfl⟩
  · exact BAux.optX_iff hβ hn hx
  · exact optX_iff_of_his his4 hx
  · exact optX_iff_of_his his6 hx

/-- On the decks `Deck0`, the strategy `x_n` is optimal: for `n ≥ n₀(β)` by Theorem 2 of the
earlier paper (`Kuhn.xn_optX`), for the bet 1 and `n ∈ {4, 6}` by `CondB`. -/
theorem xn_optX' : ∀ n β, Deck0 n β → OptX n β (xn n β) := by
  intro n β hd
  rcases hd with ⟨hβ, hn⟩ | ⟨rfl, rfl | rfl⟩
  · exact Kuhn.xn_optX hβ hn
  · exact optX_of_condB' his4 xn4_isFirst xn4_condB
  · exact optX_of_condB' his6 xn6_isFirst xn6_condB

/-- On the decks `Deck0`: `0 < π < d₁ ≤ σ ≤ d₂ - 1 < d₂ ≤ θ < n`. For `n ≥ n₀(β)` from Lemma 15
of the earlier paper (`lemma_masses`), for the bet 1 and `n ∈ {4, 6}` by computation. -/
theorem masses' (hd : Deck0 n β) :
    0 < piK n β ∧ piK n β < dc1 n β ∧ (dc1 n β : ℝ) ≤ sig n β ∧
      sig n β ≤ (dc2 n β : ℝ) - 1 ∧ (dc2 n β : ℝ) ≤ tht n β ∧ tht n β < n := by
  obtain ⟨hβ, hn1, -⟩ := cards' hd
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn1
  rw [e1, e2]
  have key : 0 < piK n β → tht n β < n := fun hp => by
    by_contra hc
    have : β * ((n : ℝ) - tht n β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
    have : piK n β ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (by linarith)
    linarith
  have tl : sig n β ≤ d2 n β - 1 → d2 n β ≤ tht n β := fun h => by
    rw [tht]; linarith
  rcases hd with ⟨-, hn⟩ | ⟨rfl, rfl | rfl⟩
  · obtain ⟨-, p0, p1, p2, p3, -⟩ := (KNGaps.KuhnLemMasses.lemma_masses (n := n) hβ).2.2.2.2.2 hn
    exact ⟨p0, p1, p2, p3, tl p3, key p0⟩
  · obtain ⟨a, b, c, d, e⟩ := vals4
    rw [a, b, c, d, e]; norm_num
  · obtain ⟨a, b, c, d, e⟩ := vals6
    rw [a, b, c, d, e]; norm_num

end LimRand.Optimal
