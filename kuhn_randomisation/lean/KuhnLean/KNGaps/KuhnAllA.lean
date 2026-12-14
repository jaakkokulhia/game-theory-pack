import KuhnLean.KNGaps.KuhnMixed

/-!
# Kuhn poker with `n` cards and any bet: all optimal strategies of the second player

The paper *Kuhn Poker with n Cards and Any Bet Size*, section "All optimal strategies", Theorem
`thm:all` (a): let `β > 0` and `n ≥ n₁(β)`.  A strategy `(γ, η)` of the second player is optimal if
and only if it bets after a check as `y_n` does, folds to a bet with every card up to `d₁` and calls
with every card above `d₂`, and its calls satisfy `Γ(d₂) = μ + ψ`, `γ(d₂) ≥ ψ` and
`(2+β)Γ(c) + βΓ(c-1) ≤ 2(c - 1 - μ)` for `d₁ < c < d₂`, where `Γ(c) = γ(1) + ⋯ + γ(c)`.  The
optimal strategies of the second player form a polytope of dimension `d₂ - d₁ - 1`.

* `thm_all_a`: the equivalence, and the dimension of the affine hull of the set of the optimal
  strategies as vectors of `2n` probabilities (the statement `Theorem24a` of `KuhnAllDefs`).
* `opt2_polytope`: the set of these vectors is a polytope, that is, it is bounded and consists of
  the solutions of finitely many linear inequalities (for every `n` and `β`).

The proof follows the paper.  `x°_n` is optimal (`AAux.xo_optX`, from `lemma_mixed`), so an optimal
strategy `y` of the second player and `x°_n` use only best actions against each other
(`Kuhn.support_of_value`): the signs of `z` and `w` against `x°_n` give the folds and calls outside
the cards `d₁ + 1, …, d₂` and the bets (`AAux.shape_of_opt`; the bets with `d₁` and `d₂` are
`Kuhn.bet_d1_d2`), and the indifference of `x°_n` gives the total of the calls and the inequalities
(`AAux.cond_of_opt`).  Conversely, against a strategy that satisfies the conditions the first player
can win no more with any card than against `y_n` (`AAux.Mx_le`).  For the dimension, the differences
of optimal strategies are combinations of the changes `e_p - e_{p+1}` of the calls, `d₁ < p < d₂`
(`AAux.dv_decomp`), which are independent; and each of these changes, times a small number, can be
added to an optimal strategy that satisfies every condition strictly (`AAux.exists_strict`,
`AAux.exists_move`).
-/

namespace KNGaps.KuhnAll

open Kuhn KNGaps.KuhnLemHis Finset Filter Topology

namespace AAux

variable {n : ℕ} {β : ℝ}

/-! ### Partial sums over the cards -/

/-- The sum of `f` over the cards up to `c`. -/
def ps (f : ℕ → ℝ) (c : ℕ) : ℝ := ∑ d ∈ Icc 1 c, f d

lemma Gam_eq (y : Second ℝ) (c : ℕ) : Gam y c = ps y.call c := rfl

lemma ps_zero (f : ℕ → ℝ) : ps f 0 = 0 := by simp [ps]

lemma ps_succ (f : ℕ → ℝ) (c : ℕ) : ps f (c + 1) = ps f c + f (c + 1) := by
  unfold ps; rw [sum_Icc_succ_top (by omega)]

lemma ps_pred (f : ℕ → ℝ) {c : ℕ} (hc : 1 ≤ c) : ps f c = ps f (c - 1) + f c := by
  have := ps_succ f (c - 1)
  rwa [Nat.sub_add_cancel hc] at this

lemma lo_eq_ps (f : ℕ → ℝ) {c : ℕ} (hc : 1 ≤ c) : lo f c = ps f (c - 1) := by
  have e : Ico 1 c = Icc 1 (c - 1) := by ext d; simp only [mem_Ico, mem_Icc]; omega
  unfold lo ps
  rw [e]

lemma hi_eq_ps (f : ℕ → ℝ) {c : ℕ} (hc : c ≤ n) : hi n f c = ps f n - ps f c := by
  unfold hi ps
  have e : ∀ m, Icc 1 m = Ioc 0 m := fun m => by ext d; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, e, ← sum_Ioc_consecutive _ (Nat.zero_le c) hc]
  ring

lemma ps_eq_zero {f : ℕ → ℝ} {c : ℕ} (h : ∀ d, 1 ≤ d → d ≤ c → f d = 0) : ps f c = 0 :=
  sum_eq_zero fun d hd => h d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2

/-- A partial sum of a function that is constant on the cards above `b`. -/
lemma ps_const {f : ℕ → ℝ} {b c : ℕ} {v : ℝ} (hbc : b ≤ c)
    (h : ∀ d, b < d → d ≤ c → f d = v) : ps f c = ps f b + ((c : ℝ) - b) * v := by
  induction c, hbc using Nat.le_induction with
  | base => ring
  | succ c hbc ih =>
    rw [ps_succ, ih fun d h1 h2 => h d h1 (by omega), h (c + 1) (by omega) le_rfl]
    push_cast; ring

lemma ps_add_smul (f g : ℕ → ℝ) (t : ℝ) (c : ℕ) :
    ps (fun d => f d + t * g d) c = ps f c + t * ps g c := by
  unfold ps; rw [sum_add_distrib, mul_sum]

/-! ### The cards and the numbers `μ`, `ν` -/

/-- The relations between `μ`, `ν` and the cards `d₁`, `d₀`, `d₂`. -/
structure Facts (n : ℕ) (β : ℝ) : Prop where
  hβ : 0 < β
  hA : 1 ≤ dc1 n β
  hAC : dc1 n β < dc0 n β
  hCB : dc0 n β < dc2 n β
  hBn : dc2 n β < n
  hμ : mu n β = dc1 n β - 1 + Int.fract (mu n β)
  hν : nu n β = n - dc2 n β + Int.fract (nu n β)
  hμν : (2 + β) * mu n β = β * nu n β
  hm : (1 + β) * nu n β = n - 1

lemma facts (hβ : 0 < β) (hn : n1 β ≤ n) : Facts n β := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have hμ := (KuhnLemMasses.conseq hβ hn0).1
  have hx := MixedAux.xo_ok hβ hn
  have h := hh_of hβ hμ
  obtain ⟨-, e1, e2, l1, l2, -⟩ := lemma_his hβ hμ
  have hBn := hx.hBn
  refine ⟨hβ, hx.hA, l1, l2, by omega, ?_, ?_, h.hμν, ?_⟩
  · rw [e1, d1]; linarith [Int.self_sub_floor (mu n β)]
  · rw [e2, d2]; linarith [Int.self_sub_floor (nu n β)]
  · have := h.hlan; rw [h.hla] at this; linarith [h.hμν]

/-- `x°_n` is optimal. -/
lemma xo_optX (hβ : 0 < β) (hn : n1 β ≤ n) : OptX n β (xo n β) := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hx, -, -, -, h3⟩ := theorem1 hβ hn0
  obtain ⟨-, h1, h2, h4, -⟩ := lemma_mixed hβ hn
  exact ⟨h1, fun y hy => by linarith [h2 _ hx, h4 y hy]⟩

/-! ### The winnings against a strategy whose calls total `λ` -/

/-- If the calls total `λ`, then `W_B(c) = 1 - n + (2+β)Γ(c) + βΓ(c-1)` for every card `c`. -/
lemma WB_eq {y : Second ℝ} (hC : (2 + β) * Gam y n = 2 * ((n : ℝ) - 1)) {c : ℕ} (hc1 : 1 ≤ c)
    (hcn : c ≤ n) : WB n β y c = 1 - n + (2 + β) * Gam y c + β * Gam y (c - 1) := by
  rw [WB, lo_eq_ps _ hc1, hi_eq_ps _ hcn]
  simp only [Gam_eq] at hC ⊢
  linarith

/-- The bets after a check of `y_n`, and of every optimal strategy: 1 below `d₁`, `φ` at `d₁`, 0
between `d₁` and `d₂`, `ψ` at `d₂` and 1 above `d₂`. -/
structure Shape (n : ℕ) (β : ℝ) (f : ℕ → ℝ) : Prop where
  low : ∀ d, 1 ≤ d → d < dc1 n β → f d = 1
  at1 : f (dc1 n β) = Int.fract (mu n β)
  mid : ∀ d, dc1 n β < d → d < dc2 n β → f d = 0
  at2 : f (dc2 n β) = Int.fract (nu n β)
  high : ∀ d, dc2 n β < d → d ≤ n → f d = 1

lemma Shape.eq {f g : ℕ → ℝ} (hf : Shape n β f) (hg : Shape n β g) {d : ℕ} (h1 : 1 ≤ d)
    (h2 : d ≤ n) : f d = g d := by
  rcases lt_trichotomy d (dc1 n β) with h | h | h
  · rw [hf.low d h1 h, hg.low d h1 h]
  · rw [h, hf.at1, hg.at1]
  rcases lt_trichotomy d (dc2 n β) with h' | h' | h'
  · rw [hf.mid d h h', hg.mid d h h']
  · rw [h', hf.at2, hg.at2]
  · rw [hf.high d h' h2, hg.high d h' h2]

/-- The bets below a card between `d₁ + 1` and `d₂` total `μ`. -/
lemma Shape.lo_eq (F : Facts n β) {f : ℕ → ℝ} (hf : Shape n β f) {c : ℕ} (h1 : dc1 n β < c)
    (h2 : c ≤ dc2 n β) : lo f c = mu n β := by
  have hA := F.hA
  have hμ := F.hμ
  rw [lo_eq_ps _ (by omega), ps_const (b := dc1 n β) (v := 0) (by omega) fun d k1 k2 =>
    hf.mid d k1 (by omega), ps_pred _ hA, hf.at1, ps_const (b := 0) (v := 1) (Nat.zero_le _)
    fun d k1 k2 => hf.low d k1 (by omega), ps_zero, Nat.cast_sub hA]
  push_cast
  linarith

/-- The bets above `d₂` total `n - d₂`. -/
lemma Shape.hi_eq (F : Facts n β) {f : ℕ → ℝ} (hf : Shape n β f) :
    hi n f (dc2 n β) = n - dc2 n β := by
  have hBn := F.hBn
  rw [hi_eq_ps _ hBn.le, ps_const (b := dc2 n β) (v := 1) hBn.le hf.high]
  ring

/-- With no calls up to `d₁`, `Γ(c) = 0` there. -/
lemma Gam_low {y : Second ℝ} (h : ∀ d, 1 ≤ d → d ≤ dc1 n β → y.call d = 0) {c : ℕ}
    (hc : c ≤ dc1 n β) : Gam y c = 0 :=
  ps_eq_zero fun d h1 h2 => h d h1 (h2.trans hc)

/-- With every call above `d₂`, `Γ(c) = Γ(d₂) + c - d₂` there. -/
lemma Gam_high {y : Second ℝ} (h : ∀ d, dc2 n β < d → d ≤ n → y.call d = 1) {c : ℕ}
    (hc : dc2 n β ≤ c) (hcn : c ≤ n) : Gam y c = Gam y (dc2 n β) + ((c : ℝ) - dc2 n β) := by
  rw [Gam_eq, Gam_eq, ps_const (b := dc2 n β) (v := 1) hc fun d h1 h2 => h d h1 (h2.trans hcn)]
  ring

/-- `W_F(c) = 2c - n - 1 - 2μ` for `d₁ < c ≤ d₂`. -/
lemma Shape.WF_mid (F : Facts n β) {y : Second ℝ} (hf : Shape n β y.bet) {c : ℕ}
    (h1 : dc1 n β < c) (h2 : c ≤ dc2 n β) :
    WF n β y c = 2 * (c : ℝ) - n - 1 - 2 * mu n β := by
  rw [WF, hf.lo_eq F h1 h2]

/-- `W_K(d₂) = 2d₂ - n - 1 + β(μ - (n - d₂))`. -/
lemma Shape.WK_d2 (F : Facts n β) {y : Second ℝ} (hf : Shape n β y.bet) :
    WK n β y (dc2 n β) =
      2 * (dc2 n β : ℝ) - n - 1 + β * (mu n β - (n - dc2 n β)) := by
  rw [WK, hf.lo_eq F (F.hAC.trans F.hCB) le_rfl, hf.hi_eq F]

/-- `W_B(d₂) - W_K(d₂) = β(ψ - γ(d₂))`, for bets of this shape and calls with `Γ(n) = λ` and
`Γ(d₂) = μ + ψ`. -/
lemma WB_d2 (F : Facts n β) {y : Second ℝ} (hf : Shape n β y.bet)
    (hC : (2 + β) * Gam y n = 2 * ((n : ℝ) - 1))
    (hB : Gam y (dc2 n β) = mu n β + Int.fract (nu n β)) :
    WB n β y (dc2 n β) - WK n β y (dc2 n β) =
      β * (Int.fract (nu n β) - y.call (dc2 n β)) := by
  have h1 : 1 ≤ dc2 n β := by have := F.hA; have := F.hAC; have := F.hCB; omega
  have hp := ps_pred y.call h1
  rw [WB_eq hC h1 F.hBn.le, hf.WK_d2 F, hB]
  have hp' : Gam y (dc2 n β - 1) = mu n β + Int.fract (nu n β) - y.call (dc2 n β) := by
    rw [← hB]; simp only [Gam_eq]; linarith
  rw [hp']
  have hBK : (dc2 n β : ℝ) = n - nu n β + Int.fract (nu n β) := by linarith [F.hν]
  rw [hBK]
  linear_combination F.hμν + 2 * F.hm

/-! ### The equivalence -/

/-- What an optimal strategy of the second player does outside the calls with `d₁ + 1, …, d₂`, from
the signs of `z` and `w` against `x°_n` and from `Kuhn.bet_d1_d2`. -/
lemma shape_of_opt (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second ℝ} (hy : OptY n β y) :
    Shape n β y.bet ∧ (∀ d, 1 ≤ d → d ≤ dc1 n β → y.call d = 0) ∧
      (∀ d, dc2 n β < d → d ≤ n → y.call d = 1) := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  obtain ⟨-, -, -, -, hz1, hz2, hz3, hw1, hw2, hw3, -, -⟩ := lemma_mixed hβ hn
  have hx := xo_optX hβ hn
  obtain ⟨-, hr⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  obtain ⟨b1, b2⟩ := bet_d1_d2 hβ hn hy
  have mem : ∀ d, 1 ≤ d → d ≤ n → d ∈ Icc 1 n := fun d h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  refine ⟨⟨fun d h1 h2 => ?_, b1, fun d h1 h2 => ?_, b2, fun d h1 h2 => ?_⟩, fun d h1 h2 => ?_,
    fun d h1 h2 => ?_⟩
  · have hd := mem d h1 (by omega)
    exact le_antisymm (hy.1 d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hr d hd).2.2.2 h') (not_le.2 (hw1 d h1 h2)))
  · have hd := mem d (by omega) (by omega)
    exact le_antisymm (not_lt.1 fun h' => absurd ((hr d hd).2.2.1 h')
      (not_le.2 (hw2 d h1 h2))) (hy.1 d hd).2.2.1
  · have hd := mem d (by omega) h2
    exact le_antisymm (hy.1 d hd).2.2.2 (not_lt.1 fun h' =>
      absurd ((hr d hd).2.2.2 h') (not_le.2 (hw3 d h1 h2)))
  · have hd := mem d h1 (by omega)
    exact le_antisymm (not_lt.1 fun h' => absurd ((hr d hd).1 h')
      (not_le.2 (hz1 d h1 h2))) (hy.1 d hd).1
  · have hd := mem d (by omega) h2
    exact le_antisymm (hy.1 d hd).2.1 (not_lt.1 fun h' =>
      absurd ((hr d hd).2.1 h') (not_le.2 (hz3 d h1 h2)))

/-- The calls of an optimal strategy total `λ`, because `x°_n` is indifferent with card 1; and
checking is best against it with the cards `d₁ + 1, …, d₂`, with which `x°_n` checks. -/
lemma total_of_opt (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second ℝ} (hy : OptY n β y) :
    (2 + β) * Gam y n = 2 * ((n : ℝ) - 1) ∧
      (∀ c, dc1 n β < c → c < dc2 n β → WB n β y c ≤ WF n β y c) ∧
      WB n β y (dc2 n β) ≤ WK n β y (dc2 n β) := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  obtain ⟨hf, hg0, hg1⟩ := shape_of_opt hβ hn hy
  obtain ⟨⟨p1, p2, p3, p4, p5⟩, -⟩ := lemma_mixed hβ hn
  have hx := xo_optX hβ hn
  obtain ⟨hs, -⟩ := support_of_value hx.1 hy.1 hx.2 hy.2
  have mem : ∀ d, 1 ≤ d → d ≤ n → d ∈ Icc 1 n := fun d h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  refine ⟨?_, fun c h1 h2 => ?_, ?_⟩
  · -- with card 1 the first player is indifferent between betting and checking and folding
    have h1n : 1 ≤ n := by omega
    have a1 : 0 < (xo n β).bet 1 := by simp only [xo, ite_eq_left hA]; exact p1
    have a2 : 0 < (xo n β).fold 1 := by simp only [xo, ite_eq_left hA]; linarith
    have k1 := (hs 1 (mem 1 le_rfl h1n)).1 a1
    have k2 := (hs 1 (mem 1 le_rfl h1n)).2.2 a2
    have m1 : WF n β y 1 ≤ Mx n β y 1 := (le_max_right _ _).trans (le_max_right _ _)
    have m2 : WB n β y 1 ≤ Mx n β y 1 := le_max_left _ _
    rw [WF, lo_one] at m1 k2
    rw [WB, lo_one, hi_eq_ps _ h1n] at m2 k1
    have e : ps y.call 1 = 0 := ps_eq_zero fun d h1 h2 => hg0 d h1 (by omega)
    rw [e] at m2 k1
    simp only [Gam_eq]
    push_cast at m1 k2
    linarith
  · have a : 0 < (xo n β).fold c := by
      simp only [xo, ite_eq_right (show ¬ c ≤ dc1 n β by omega), ite_eq_left h2]; linarith
    exact (le_max_left _ _).trans ((hs c (mem c (by omega) (by omega))).2.2 a)
  · have a : 0 < (xo n β).call (dc2 n β) := by
      simp only [xo, ite_eq_right (show ¬ dc2 n β ≤ dc1 n β by omega),
        ite_eq_right (lt_irrefl (dc2 n β)), ite_true]
      exact one_pos
    exact (le_max_left _ _).trans ((hs _ (mem _ (by omega) hBn.le)).2.1 a)

/-- Every optimal strategy of the second player satisfies the conditions of part (a). -/
lemma cond_of_opt (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second ℝ} (hy : OptY n β y) :
    CondA n β y := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hf, hg0, hg1⟩ := shape_of_opt hβ hn hy
  obtain ⟨hf', -, -⟩ := shape_of_opt hβ hn (yn_optY hβ hn0)
  obtain ⟨hC, hm, h2⟩ := total_of_opt hβ hn hy
  have hB : Gam y (dc2 n β) = mu n β + Int.fract (nu n β) := by
    have e := Gam_high hg1 hBn.le le_rfl
    have : (2 + β) * Gam y n = (2 + β) * (mu n β + nu n β) := by
      linarith [F.hμν, F.hm]
    have := mul_left_cancel₀ (by linarith : (2 + β) ≠ 0) this
    linarith [F.hν]
  refine ⟨fun d h1 h2 => hf.eq hf' h1 h2, hg0, hg1, hB, ?_, fun c h1 h2 => ?_⟩
  · have k := WB_d2 F hf hC hB
    have : β * (Int.fract (nu n β) - y.call (dc2 n β)) ≤ 0 := by linarith
    by_contra hc
    have := mul_pos hβ (sub_pos.2 (not_le.1 hc))
    linarith
  · have k := hm c h1 h2
    rw [WB_eq hC (by omega) (by omega), hf.WF_mid F h1 h2.le] at k
    linarith

/-- The total of the calls under the conditions of part (a). -/
lemma CondA.total_all (F : Facts n β) {y : Second ℝ} (h : CondA n β y) :
    (2 + β) * Gam y n = 2 * ((n : ℝ) - 1) := by
  rw [Gam_high h.high F.hBn.le le_rfl, h.total]
  have := F.hν
  have e : mu n β + Int.fract (nu n β) + ((n : ℝ) - dc2 n β) = mu n β + nu n β := by linarith
  rw [e]
  linear_combination F.hμν + 2 * F.hm

/-- Against a strategy that satisfies the conditions of part (a), the first player can win no more
with any card than against `y_n`. -/
lemma Mx_le (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second ℝ} (h : CondA n β y) {c : ℕ}
    (hc : c ∈ Icc 1 n) : Mx n β y c ≤ Mx n β (yn n β) c := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have hY := yn_optY hβ hn0
  obtain ⟨hf', -, -⟩ := shape_of_opt hβ hn hY
  have h' := cond_of_opt hβ hn hY
  have hC := CondA.total_all F h
  have hC' := CondA.total_all F h'
  rw [mem_Icc] at hc
  -- the bets after a check are those of `y_n`
  have el : lo y.bet c = lo (yn n β).bet c := sum_congr rfl fun d hd => by
    rw [mem_Ico] at hd; exact h.bet d hd.1 (by omega)
  have eh : hi n y.bet c = hi n (yn n β).bet c := sum_congr rfl fun d hd => by
    rw [mem_Ioc] at hd; exact h.bet d (by omega) hd.2
  have eK : WK n β y c = WK n β (yn n β) c := by rw [WK, WK, el, eh]
  have eF : WF n β y c = WF n β (yn n β) c := by rw [WF, WF, el]
  have m1 : WB n β (yn n β) c ≤ Mx n β (yn n β) c := le_max_left _ _
  have m2 : WK n β (yn n β) c ≤ Mx n β (yn n β) c :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : WF n β (yn n β) c ≤ Mx n β (yn n β) c :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [show Mx n β y c = max (WB n β y c) (max (WK n β y c) (WF n β y c)) from rfl, eK, eF]
  refine max_le ?_ (max_le m2 m3)
  rcases le_or_gt c (dc1 n β) with h1 | h1
  · refine le_trans (le_of_eq ?_) m1
    rw [WB_eq hC hc.1 hc.2, WB_eq hC' hc.1 hc.2, Gam_low h.low h1, Gam_low h'.low h1,
      Gam_low h.low (by omega : c - 1 ≤ dc1 n β), Gam_low h'.low (by omega : c - 1 ≤ dc1 n β)]
  rcases lt_trichotomy c (dc2 n β) with h2 | h2 | h2
  · refine le_trans ?_ m3
    rw [WB_eq hC hc.1 hc.2, hf'.WF_mid F h1 h2.le]
    linarith [h.mid c h1 h2]
  · refine le_trans ?_ m2
    have hf : Shape n β y.bet := by
      refine ⟨fun d k1 k2 => ?_, ?_, fun d k1 k2 => ?_, ?_, fun d k1 k2 => ?_⟩
      · rw [h.bet d k1 (by omega), hf'.low d k1 k2]
      · rw [h.bet _ hA (by omega), hf'.at1]
      · rw [h.bet d (by omega) (by omega), hf'.mid d k1 k2]
      · rw [h.bet _ (by omega) hBn.le, hf'.at2]
      · rw [h.bet d (by omega) k2, hf'.high d k1 k2]
    have k := WB_d2 F hf hC h.total
    rw [← h2, eK] at k
    have := mul_nonneg hβ.le (sub_nonneg.2 h.d2)
    rw [← h2] at this
    linarith
  · refine le_trans (le_of_eq ?_) m1
    rw [WB_eq hC hc.1 hc.2, WB_eq hC' hc.1 hc.2, Gam_high h.high h2.le hc.2,
      Gam_high h'.high h2.le hc.2, Gam_high h.high (by omega : dc2 n β ≤ c - 1) (by omega),
      Gam_high h'.high (by omega : dc2 n β ≤ c - 1) (by omega), h.total, h'.total]

/-- A strategy that satisfies the conditions of part (a) is optimal. -/
lemma opt_of_cond (hβ : 0 < β) (hn : n1 β ≤ n) {y : Second ℝ} (hy : IsSecond n y)
    (h : CondA n β y) : OptY n β y := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  refine ⟨hy, fun x hx => ?_⟩
  calc payoff n β x y ≤ ∑ c ∈ Icc 1 n, Mx n β y c := payoff_le_Mx y hx
    _ ≤ ∑ c ∈ Icc 1 n, Mx n β (yn n β) c := sum_le_sum fun c hc => Mx_le hβ hn h hc
    _ = payoff n β (bestX n β (yn n β)) (yn n β) := (payoff_bestX _).symm
    _ ≤ valueSum n β := (yn_optY hβ hn0).2 _ (bestX_isFirst _)

/-! ### A strategy that satisfies the conditions strictly -/

/-- A strategy that satisfies the conditions of part (a), with every call between `d₁ + 1` and `d₂`
strictly between 0 and 1 and every inequality strict. -/
structure StrictA (n : ℕ) (β : ℝ) (y : Second ℝ) : Prop where
  sec : IsSecond n y
  cond : CondA n β y
  pos : ∀ c, dc1 n β < c → c ≤ dc2 n β → 0 < y.call c
  lt : ∀ c, dc1 n β < c → c ≤ dc2 n β → y.call c < 1
  d2 : Int.fract (nu n β) < y.call (dc2 n β)
  mid : ∀ c, dc1 n β < c → c < dc2 n β →
    (2 + β) * Gam y c + β * Gam y (c - 1) < 2 * ((c : ℝ) - 1 - mu n β)

/-- The strategy `y` with its calls changed by `t` times `δ`. -/
def moved (y : Second ℝ) (δ : ℕ → ℝ) (t : ℝ) : Second ℝ := ⟨fun d => y.call d + t * δ d, y.bet⟩

/-- A strict inequality persists for small positive `t`. -/
lemma ev_lt {a b : ℝ} (m : ℝ) (h : a < b) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * m < b := by
  have hf : ContinuousAt (fun t : ℝ => a + t * m) 0 := by fun_prop
  have := hf.eventually_lt (continuousAt_const (y := b)) (by simpa using h)
  exact this.filter_mono nhdsWithin_le_nhds

lemma ev_gt {a b : ℝ} (m : ℝ) (h : b < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), b < a + t * m := by
  have hf : ContinuousAt (fun t : ℝ => a + t * m) 0 := by fun_prop
  have := (continuousAt_const (y := b)).eventually_lt hf (by simpa using h)
  exact this.filter_mono nhdsWithin_le_nhds

/-- Let `y` satisfy the conditions of part (a), and let `δ` be changes of the calls with the cards
`d₁ + 1, …, d₂`, with sum zero.  If the inequalities hold strictly for `y`, and `δ` points inwards
wherever a call of `y` is 0 or 1, then `y` moved by a small multiple of `δ` satisfies the conditions
strictly. -/
lemma exists_move (F : Facts n β) {y : Second ℝ} (hy : IsSecond n y) (hc : CondA n β y)
    {δ : ℕ → ℝ} (h0 : ∀ d, d ≤ dc1 n β → δ d = 0) (h1 : ∀ d, dc2 n β < d → δ d = 0)
    (hs : ps δ (dc2 n β) = 0)
    (hpos : ∀ c, dc1 n β < c → c ≤ dc2 n β → 0 < y.call c ∨ 0 < δ c)
    (hlt : ∀ c, dc1 n β < c → c ≤ dc2 n β → y.call c < 1 ∨ δ c < 0)
    (hd2 : Int.fract (nu n β) < y.call (dc2 n β))
    (hmid : ∀ c, dc1 n β < c → c < dc2 n β →
      (2 + β) * Gam y c + β * Gam y (c - 1) < 2 * ((c : ℝ) - 1 - mu n β)) :
    ∃ t > 0, StrictA n β (moved y δ t) := by
  have hBn := F.hBn
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have mem : ∀ c, dc1 n β < c → c ≤ dc2 n β → c ∈ Icc 1 n := fun c k1 k2 =>
    mem_Icc.2 ⟨by omega, by omega⟩
  have E1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioc (dc1 n β) (dc2 n β), 0 < y.call c + t * δ c := by
    rw [eventually_all_finset]
    intro c hcm
    rw [mem_Ioc] at hcm
    rcases hpos c hcm.1 hcm.2 with k | k
    · exact ev_gt _ k
    · filter_upwards [ht] with t ht'
      have := (hy c (mem c hcm.1 hcm.2)).1
      have := mul_pos ht' k
      linarith
  have E2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioc (dc1 n β) (dc2 n β), y.call c + t * δ c < 1 := by
    rw [eventually_all_finset]
    intro c hcm
    rw [mem_Ioc] at hcm
    rcases hlt c hcm.1 hcm.2 with k | k
    · exact ev_lt _ k
    · filter_upwards [ht] with t ht'
      have := (hy c (mem c hcm.1 hcm.2)).2.1
      have := mul_neg_of_pos_of_neg ht' k
      linarith
  have E3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Int.fract (nu n β) < y.call (dc2 n β) + t * δ (dc2 n β) :=
    ev_gt _ hd2
  have E4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c ∈ Ioo (dc1 n β) (dc2 n β),
      ((2 + β) * Gam y c + β * Gam y (c - 1)) + t * ((2 + β) * ps δ c + β * ps δ (c - 1)) <
        2 * ((c : ℝ) - 1 - mu n β) := by
    rw [eventually_all_finset]
    intro c hcm
    rw [mem_Ioo] at hcm
    exact ev_lt _ (hmid c hcm.1 hcm.2)
  obtain ⟨t, ⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩⟩ := ((((ht.and E1).and E2).and E3).and E4).exists
  have eG : ∀ c, Gam (moved y δ t) c = Gam y c + t * ps δ c := fun c => ps_add_smul _ _ _ _
  have mid : ∀ c, dc1 n β < c → c < dc2 n β →
      (2 + β) * Gam (moved y δ t) c + β * Gam (moved y δ t) (c - 1) <
        2 * ((c : ℝ) - 1 - mu n β) := fun c k1 k2 => by
    rw [eG, eG]
    linarith [t4 c (mem_Ioo.2 ⟨k1, k2⟩)]
  have low : ∀ d, d ≤ dc1 n β → (moved y δ t).call d = y.call d := fun d k => by
    simp only [moved, h0 d k]; ring
  have high : ∀ d, dc2 n β < d → (moved y δ t).call d = y.call d := fun d k => by
    simp only [moved, h1 d k]; ring
  have pos : ∀ c, dc1 n β < c → c ≤ dc2 n β → 0 < (moved y δ t).call c := fun c k1 k2 =>
    t1 c (mem_Ioc.2 ⟨k1, k2⟩)
  have lt : ∀ c, dc1 n β < c → c ≤ dc2 n β → (moved y δ t).call c < 1 := fun c k1 k2 =>
    t2 c (mem_Ioc.2 ⟨k1, k2⟩)
  refine ⟨t, t0, ⟨fun d hd => ?_, ⟨hc.bet, fun d k1 k2 => ?_, fun d k1 k2 => ?_, ?_, t3.le,
    fun c k1 k2 => (mid c k1 k2).le⟩, pos, lt, t3, mid⟩⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hy d hd
    rcases le_or_gt d (dc1 n β) with k1 | k1
    · rw [low d k1]; exact ⟨g1, g2, g3, g4⟩
    rcases le_or_gt d (dc2 n β) with k2 | k2
    · exact ⟨(pos d k1 k2).le, (lt d k1 k2).le, g3, g4⟩
    · rw [high d k2]; exact ⟨g1, g2, g3, g4⟩
  · rw [low d k2, hc.low d k1 k2]
  · rw [high d k1, hc.high d k1 k2]
  · rw [eG, hs, hc.total]; ring

/-- The calls of `y_n` are below 1 up to `d₀` and positive above `d₀`. -/
lemma yn_call (hβ : 0 < β) (hn : n1 β ≤ n) {c : ℕ} (hcn : c ≤ n) :
    (c ≤ dc0 n β → (yn n β).call c < 1) ∧ (dc0 n β < c → 0 < (yn n β).call c) := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have h := hh_of hβ (KuhnLemMasses.conseq hβ hn0).1
  have hXL := h.hXL
  have hL := h.hL; have hL' := h.hL'
  have eL : (dc0 n β : ℝ) = n - ⌊lam n β⌋₊ := by
    unfold dc0; rw [Nat.cast_sub (by omega)]
  have hla0 : 0 < lam n β := by linarith [h.hla, h.hμ1, h.hY, Nat.cast_nonneg (α := ℝ) ⌊nu n β⌋₊]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have k' : (c : ℝ) ≤ dc0 n β := by exact_mod_cast k
    change max 0 (min (c : ℝ) n - max ((c : ℝ) - 1) ((n : ℝ) - lam n β)) < 1
    refine max_lt one_pos ?_
    have := min_le_left (c : ℝ) n
    have := le_max_right ((c : ℝ) - 1) ((n : ℝ) - lam n β)
    linarith
  · have k' : (dc0 n β : ℝ) + 1 ≤ c := by exact_mod_cast k
    have k2 : (c : ℝ) ≤ n := by exact_mod_cast hcn
    exact ov_pos_of (by linarith) (by linarith) (by linarith)

/-- The direction in which the paper moves the calls of `y_n`: up with the cards `d₁ + 1, …, d₀` and
down with the cards `d₀ + 1, …, d₂`. -/
noncomputable def dir (n : ℕ) (β : ℝ) (d : ℕ) : ℝ :=
  if d ≤ dc1 n β then 0 else if d ≤ dc0 n β then (dc2 n β : ℝ) - dc0 n β
  else if d ≤ dc2 n β then -((dc0 n β : ℝ) - dc1 n β) else 0

/-- There is a strategy that satisfies the conditions of part (a) strictly. -/
lemma exists_strict (hβ : 0 < β) (hn : n1 β ≤ n) : ∃ y, StrictA n β y := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  have hY := yn_optY hβ hn0
  obtain ⟨hf, -, -⟩ := shape_of_opt hβ hn hY
  have hc := cond_of_opt hβ hn hY
  have hC := CondA.total_all F hc
  have p1 : (0 : ℝ) < (dc2 n β : ℝ) - dc0 n β := sub_pos.2 (by exact_mod_cast hCB)
  have p2 : (0 : ℝ) < (dc0 n β : ℝ) - dc1 n β := sub_pos.2 (by exact_mod_cast hAC)
  have d1 : ∀ d, d ≤ dc1 n β → dir n β d = 0 := fun d k => by
    rw [dir, ite_eq_left k]
  have d2 : ∀ d, dc1 n β < d → d ≤ dc0 n β → dir n β d = (dc2 n β : ℝ) - dc0 n β :=
    fun d k1 k2 => by rw [dir, ite_eq_right (by omega), ite_eq_left k2]
  have d3 : ∀ d, dc0 n β < d → d ≤ dc2 n β → dir n β d = -((dc0 n β : ℝ) - dc1 n β) :=
    fun d k1 k2 => by
      rw [dir, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left k2]
  have d4 : ∀ d, dc2 n β < d → dir n β d = 0 := fun d k => by
    rw [dir, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hs : ps (dir n β) (dc2 n β) = 0 := by
    rw [ps_const (b := dc0 n β) (v := -((dc0 n β : ℝ) - dc1 n β)) hCB.le d3,
      ps_const (b := dc1 n β) (v := (dc2 n β : ℝ) - dc0 n β) hAC.le d2,
      ps_eq_zero fun d _ k => d1 d k]
    ring
  obtain ⟨-, -, -, -, -, -, -, -, b1, -, b2, -⟩ :=
    lemma_his hβ (KuhnLemMasses.conseq hβ hn0).1
  have q1 : ∀ c, dc1 n β < c → c ≤ dc2 n β → 0 < (yn n β).call c ∨ 0 < dir n β c := by
    intro c k1 k2
    rcases le_or_gt c (dc0 n β) with k | k
    · right; rw [d2 c k1 k]; exact p1
    · left; exact (yn_call hβ hn (by omega)).2 k
  have q2 : ∀ c, dc1 n β < c → c ≤ dc2 n β → (yn n β).call c < 1 ∨ dir n β c < 0 := by
    intro c k1 k2
    rcases le_or_gt c (dc0 n β) with k | k
    · left; exact (yn_call hβ hn (by omega)).1 k
    · right; rw [d3 c k k2]; linarith
  have q3 : Int.fract (nu n β) < (yn n β).call (dc2 n β) := by
    have k := WB_d2 F hf hC hc.total
    by_contra h
    have := mul_nonneg hβ.le (sub_nonneg.2 (not_lt.1 h))
    linarith
  have q4 : ∀ c, dc1 n β < c → c < dc2 n β →
      (2 + β) * Gam (yn n β) c + β * Gam (yn n β) (c - 1) < 2 * ((c : ℝ) - 1 - mu n β) := by
    intro c k1 k2
    have k := (b1 c k1 k2).2
    rw [WB_eq hC (by omega) (by omega), hf.WF_mid F k1 k2.le] at k
    linarith
  obtain ⟨t, -, ht⟩ := exists_move F hY.1 hc d1 d4 hs q1 q2 q3 q4
  exact ⟨_, ht⟩

/-! ### The dimension -/

/-- The vector of changes `δ` of the calls. -/
def dv (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin n → Fin 2 → ℝ) where
  toFun δ := fun d => ![δ (d + 1), 0]
  map_add' f g := by ext d i; fin_cases i <;> simp
  map_smul' t f := by ext d i; fin_cases i <;> simp

/-- The change `e_p - e_{p+1}`: one more call with card `p`, one fewer with card `p + 1`. -/
def bv (p d : ℕ) : ℝ := if d = p then 1 else if d = p + 1 then -1 else 0

/-- The partial sums of `e_p - e_{p+1}`. -/
lemma ps_bv {p : ℕ} (hp : 1 ≤ p) (c : ℕ) : ps (bv p) c = if c = p then 1 else 0 := by
  induction c with
  | zero => rw [ps_zero, ite_eq_right (by omega)]
  | succ c ih =>
    rw [ps_succ, ih]
    unfold bv
    split_ifs <;> first | omega | norm_num

/-- A combination of the changes `e_p - e_{p+1}`, `p = A + 1, …, A + k`, at card `c`. -/
lemma sum_bv (s : ℕ → ℝ) (A k c : ℕ) :
    ∑ i ∈ range k, s (A + 1 + i) * bv (A + 1 + i) c =
      (if A < c ∧ c ≤ A + k then s c else 0) -
        (if A + 1 < c ∧ c ≤ A + 1 + k then s (c - 1) else 0) := by
  induction k with
  | zero => rw [range_zero, sum_empty, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  | succ k ih =>
    rw [sum_range_succ, ih]
    unfold bv
    split_ifs <;> first
      | omega
      | ring1
      | (rw [show A + 1 + k = c by omega]; ring1)
      | (rw [show A + 1 + k = c - 1 by omega]; ring1)

/-- A change of the calls with the cards `A + 1, …, B` with sum zero is a combination of the changes
`e_p - e_{p+1}`; the coefficients are the partial sums. -/
lemma dv_decomp {A B : ℕ} (hAB : A < B) {δ : ℕ → ℝ} (h0 : ∀ d, 1 ≤ d → d ≤ A → δ d = 0)
    (h1 : ∀ d, B < d → d ≤ n → δ d = 0) (hs : ps δ B = 0) :
    dv n δ = ∑ i ∈ range (B - A - 1), ps δ (A + 1 + i) • dv n (bv (A + 1 + i)) := by
  have key : ∀ c, 1 ≤ c → c ≤ n →
      δ c = ∑ i ∈ range (B - A - 1), ps δ (A + 1 + i) * bv (A + 1 + i) c := fun c k1 k2 => by
    rw [sum_bv (ps δ) A (B - A - 1) c]
    have hp := ps_pred δ k1
    rcases le_or_gt c A with k | k
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), h0 c k1 k]; ring
    rcases lt_trichotomy c B with k' | k' | k'
    · rw [ite_eq_left (by omega)]
      by_cases k3 : A + 1 < c
      · rw [ite_eq_left (by omega)]; linarith
      · rw [ite_eq_right (by omega)]
        have : ps δ (c - 1) = 0 := ps_eq_zero fun d j1 j2 => h0 d j1 (by omega)
        linarith
    · subst k'
      rw [ite_eq_right (by omega)]
      by_cases k3 : A + 1 < c
      · rw [ite_eq_left (by omega)]; linarith
      · rw [ite_eq_right (by omega)]
        have : ps δ (c - 1) = 0 := ps_eq_zero fun d j1 j2 => h0 d j1 (by omega)
        linarith
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), h1 c k' k2]; ring
  ext d i
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simpa [dv] using key (d + 1) (by omega) (by omega)
  · simp [dv]

end AAux

open AAux in
/-- **Theorem `thm:all` (a).**  For every bet `β > 0` and every `n ≥ n₁(β)`: a strategy of the
second player is optimal if and only if it satisfies the conditions `CondA`; and the affine hull of
the set `Opt2 n β` of the optimal strategies, as vectors, has dimension `d₂ - d₁ - 1`. -/
theorem thm_all_a {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n1 β ≤ n) : Theorem24a n β := by
  have F := facts hβ hn
  have hBn := F.hBn; have hAC := F.hAC; have hCB := F.hCB; have hA := F.hA
  refine ⟨fun y hy => ⟨fun h => cond_of_opt hβ hn h, fun h => opt_of_cond hβ hn hy h⟩, ?_⟩
  set k := dc2 n β - dc1 n β - 1 with hk
  set b : Fin k → (Fin n → Fin 2 → ℝ) := fun i => dv n (bv (dc1 n β + 1 + i)) with hb
  -- the changes `e_p - e_{p+1}` are linearly independent
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : dv n (∑ i, g i • bv (dc1 n β + 1 + i)) = 0 := by
      rw [map_sum, ← hg]
      exact sum_congr rfl fun i _ => by rw [map_smul]
    have h2 : ∀ c, 1 ≤ c → c ≤ n → (∑ i, g i • bv (dc1 n β + 1 + i)) c = 0 := fun c k1 k2 => by
      have := congr_fun (congr_fun h1 ⟨c - 1, by omega⟩) 0
      simpa [dv, Nat.sub_add_cancel k1] using this
    have h3 : ps (∑ i, g i • bv (dc1 n β + 1 + i)) (dc1 n β + 1 + j) = 0 :=
      ps_eq_zero fun d k1 k2 => h2 d k1 (by omega)
    have h4 : ps (∑ i, g i • bv (dc1 n β + 1 + i)) (dc1 n β + 1 + j) =
        ∑ i, g i * ps (bv (dc1 n β + 1 + i)) (dc1 n β + 1 + j) := by
      unfold ps
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [mul_sum]
    rw [h4] at h3
    rw [← h3]
    rw [sum_eq_single j]
    · rw [ps_bv (by omega), ite_eq_left rfl, mul_one]
    · intro i _ hij
      rw [ps_bv (by omega), ite_eq_right, mul_zero]
      intro h
      exact hij (Fin.ext (by omega))
    · simp
  -- they span the directions of the set of optimal strategies
  have hspan : vectorSpan ℝ (Opt2 n β) = Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v hv
      obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := Set.mem_vsub.1 hv
      have c1 := cond_of_opt hβ hn hy
      have c2 := cond_of_opt hβ hn hy'
      have e : vec2 n y -ᵥ vec2 n y' = dv n (fun d => y.call d - y'.call d) := by
        ext d i
        fin_cases i
        · simp [vec2, dv]
        · simp [vec2, dv, c1.bet (d + 1) (by omega) (by omega),
            c2.bet (d + 1) (by omega) (by omega)]
      rw [e, dv_decomp (A := dc1 n β) (B := dc2 n β) (by omega)
        (fun d k1 k2 => by rw [c1.low d k1 k2, c2.low d k1 k2, sub_self])
        (fun d k1 k2 => by rw [c1.high d k1 k2, c2.high d k1 k2, sub_self])]
      · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨i, mem_range.1 hi⟩, rfl⟩
      · have := c1.total
        have := c2.total
        simp only [Gam_eq] at *
        have e2 : ps (fun d => y.call d - y'.call d) (dc2 n β) =
            ps y.call (dc2 n β) - ps y'.call (dc2 n β) := by
          unfold ps; rw [sum_sub_distrib]
        rw [e2]; linarith
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨y, hy⟩ := exists_strict hβ hn
      obtain ⟨t, t0, ht⟩ := exists_move F hy.sec hy.cond (δ := bv (dc1 n β + 1 + i))
        (fun d k1 => by unfold bv; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (fun d k1 => by unfold bv; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        (by rw [ps_bv (by omega), ite_eq_right (by omega)])
        (fun c k1 k2 => Or.inl (hy.pos c k1 k2)) (fun c k1 k2 => Or.inl (hy.lt c k1 k2))
        hy.d2 hy.mid
      have m1 : vec2 n (moved y (bv (dc1 n β + 1 + i)) t) ∈ Opt2 n β :=
        ⟨_, opt_of_cond hβ hn ht.sec ht.cond, rfl⟩
      have m2 : vec2 n y ∈ Opt2 n β := ⟨_, opt_of_cond hβ hn hy.sec hy.cond, rfl⟩
      have m3 := vsub_mem_vectorSpan ℝ m1 m2
      have e : vec2 n (moved y (bv (dc1 n β + 1 + i)) t) -ᵥ vec2 n y = t • b i := by
        ext d j
        fin_cases j
        · simp [vec2, moved, hb, dv]
        · simp [vec2, moved, hb, dv]
      rw [e] at m3
      have m4 := Submodule.smul_mem _ t⁻¹ m3
      rwa [smul_smul, inv_mul_cancel₀ t0.ne', one_smul] at m4
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  omega

/-! ### The set of optimal strategies is a polytope -/

namespace AAux

variable {n : ℕ} {β : ℝ}

/-- The strategy of the second player with the vector `v`. -/
noncomputable def ofVec (v : Fin n → Fin 2 → ℝ) : Second ℝ :=
  ⟨fun d => if h : d - 1 < n then v ⟨d - 1, h⟩ 0 else 0,
   fun d => if h : d - 1 < n then v ⟨d - 1, h⟩ 1 else 0⟩

lemma vec2_ofVec (v : Fin n → Fin 2 → ℝ) : vec2 n (ofVec v) = v := by
  ext d i
  fin_cases i <;> simp [vec2, ofVec]

/-- The strategy of the first player that takes the action `s c` with each card: `0` for a bet, `1`
for a check and call, `2` for a check and fold. -/
noncomputable def pure1 (s : Fin n → Fin 3) : First ℝ :=
  ⟨fun c => if h : c - 1 < n then (if s ⟨c - 1, h⟩ = 0 then 1 else 0) else 0,
   fun c => if h : c - 1 < n then (if s ⟨c - 1, h⟩ = 1 then 1 else 0) else 0,
   fun c => if h : c - 1 < n then (if s ⟨c - 1, h⟩ = 2 then 1 else 0) else 0⟩

lemma pure1_isFirst (s : Fin n → Fin 3) : IsFirst n (pure1 s) := by
  intro c hc
  rw [mem_Icc] at hc
  have h : c - 1 < n := by omega
  simp only [pure1, dite_eq_left h]
  generalize s ⟨c - 1, h⟩ = a
  fin_cases a <;> simp

/-- The sum over the cards as a sum over `Fin n`. -/
lemma sum_cards (g : ℕ → ℝ) : ∑ d ∈ Icc 1 n, g d = ∑ c : Fin n, g (c + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun c => g (c + 1)) n, range_eq_Ico,
    sum_Ico_add' (fun c => g c) 0 n 1]
  congr 1

/-- Against every strategy of the second player, some strategy `pure1 s` does as well as any. -/
lemma exists_pure1 (y : Second ℝ) :
    ∃ s : Fin n → Fin 3, payoff n β (pure1 s) y = ∑ c ∈ Icc 1 n, Mx n β y c := by
  classical
  refine ⟨fun c => if WB n β y (c + 1) = Mx n β y (c + 1) then 0 else
    if WK n β y (c + 1) = Mx n β y (c + 1) then 1 else 2, ?_⟩
  rw [← payoff_bestX, payoff_eq_W, payoff_eq_W]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_Icc] at hc
  have h : c - 1 < n := by omega
  simp only [pure1, bestX, dite_eq_left h, Nat.sub_add_cancel hc.1]
  by_cases h1 : WB n β y c = Mx n β y c
  · simp [h1]
  · by_cases h2 : WK n β y c = Mx n β y c
    · simp [h1, h2]
    · simp [h1, h2]

/-- The linear part of the payoff of `x` as a function of the vector of the second player. -/
noncomputable def payL (n : ℕ) (β : ℝ) (x : First ℝ) : (Fin n → Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ d : Fin n, (v d 0 * zz n β x (d + 1) + v d 1 * ww n β x (d + 1))
  map_add' v v' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun d _ => by simp only [Pi.add_apply]; ring
  map_smul' t v := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun d _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The payoff is an affine function of the vector of the second player. -/
lemma payoff_vec (x : First ℝ) (y : Second ℝ) :
    payoff n β x y = payoff n β x never + payL n β x (vec2 n y) := by
  rw [payoff_eq_zw, sum_cards]
  rfl

/-- The coordinate `(d, j)` of a vector. -/
noncomputable def coord (n : ℕ) (p : Fin n × Fin 2) : (Fin n → Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_apply (p : Fin n × Fin 2) (v : Fin n → Fin 2 → ℝ) : coord n p v = v p.1 p.2 := rfl

end AAux

open AAux in
/-- The second player's optimal strategies, as vectors, form a polytope: the set `Opt2 n β` is
bounded, and it is the set of the solutions of finitely many linear inequalities. -/
theorem opt2_polytope (n : ℕ) (β : ℝ) :
    Bornology.IsBounded (Opt2 n β) ∧
      ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin n → Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ),
        Opt2 n β = {v | ∀ i, f i v ≤ b i} := by
  have hb : ∀ y : Second ℝ, IsSecond n y → ∀ d j, 0 ≤ vec2 n y d j ∧ vec2 n y d j ≤ 1 := by
    intro y hy d j
    obtain ⟨h1, h2, h3, h4⟩ := hy (d + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    fin_cases j
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨?_, (Fin n × Fin 2) ⊕ (Fin n × Fin 2) ⊕ (Fin n → Fin 3), inferInstance,
    Sum.elim (coord n) (Sum.elim (fun p => -coord n p) fun s => payL n β (pure1 s)),
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0)
      fun s => valueSum n β - payoff n β (pure1 s) never), ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro d
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    obtain ⟨h1, h2⟩ := hb y hy.1 d j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h2⟩
  · ext v
    constructor
    · rintro ⟨y, hy, rfl⟩ (p | p | s)
      · exact (hb y hy.1 p.1 p.2).2
      · have := (hb y hy.1 p.1 p.2).1
        simp only [Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply, coord_apply]
        linarith
      · have := hy.2 _ (pure1_isFirst s)
        rw [payoff_vec] at this
        simp only [Sum.elim_inr]
        linarith
    · intro hv
      have hv1 : ∀ d j, v d j ≤ 1 := fun d j => hv (Sum.inl (d, j))
      have hv0 : ∀ d j, 0 ≤ v d j := fun d j => by
        have := hv (Sum.inr (Sum.inl (d, j)))
        simp only [Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply, coord_apply] at this
        linarith
      refine ⟨ofVec v, ⟨fun d hd => ?_, fun x hx => ?_⟩, (vec2_ofVec v).symm⟩
      · rw [mem_Icc] at hd
        have h : d - 1 < n := by omega
        simp only [ofVec, dite_eq_left h]
        exact ⟨hv0 _ _, hv1 _ _, hv0 _ _, hv1 _ _⟩
      · obtain ⟨s, hs⟩ := exists_pure1 (n := n) (β := β) (ofVec v)
        have h1 := hv (Sum.inr (Sum.inr s))
        simp only [Sum.elim_inr] at h1
        have h2 := payoff_le_Mx (β := β) (ofVec v) hx
        have e := payoff_vec (n := n) (β := β) (pure1 s) (ofVec v)
        rw [vec2_ofVec] at e
        linarith

end KNGaps.KuhnAll
