import KuhnLean.LimRand.Optimal

/-!
# Theorem `thm:first`: the first player's optimal strategies with limited randomisation

Theorem `thm:first` of *Kuhn Poker with n Cards: Optimal Play with Limited and Imperfect
Randomisation*, for `β > 0` and `n ≥ n₀(β)`, or the bet 1 and `n ∈ {4, 6}` (`Deck0`), when
`φ > 0` and `ψ > 0`:

* (a) every optimal strategy of the first player bets with total probability `π` with the cards up
  to `d₁` and `n - θ` with the cards above `d₂`, and checks and calls with total probability
  `d₂ - 1 - σ` with the cards between `d₁` and `d₂` (`thm_first_a`);
* (b) for `S ⊆ [0, 1]` with `0, 1 ∈ S`, the first player has an optimal strategy with
  probabilities in `S` if and only if these totals are sums of `d₁`, `T` and `M` elements of `S`
  (`thm_first_b`);
* (c) the first player has an optimal strategy with `k` outcomes if and only if `kπ` and `kσ` are
  whole numbers, and `x_n` is then one (`thm_first_c`).

The proofs follow the paper, from Lemma `lem:optimal` (`LimRand.Optimal.lem_optimal`), the
optimality of `x_n` (`xn_optX'`), the inequalities `0 < π < d₁ ≤ σ ≤ d₂ - 1 < d₂ ≤ θ < n`
(`masses'`), and the formulas `eq:w` (`Kuhn.ww`) and `eq:wstep` (`Kuhn.ww_succ`). In (b), the
summands of the middle total are put in increasing order of the cards with `Tuple.sort`.
-/

namespace LimRand.First

open Kuhn KNGaps.KuhnLemHis KNGaps.KuhnAll Finset LimRand.Optimal

/-! ## Sums over intervals of cards -/

/-- A sum over the cards `m, …, m + N - 1` as a sum over `range N`. -/
lemma sum_shift (m N : ℕ) (g : ℕ → ℝ) :
    ∑ c ∈ Ico m (m + N), g c = ∑ i ∈ range N, g (m + i) := by
  rw [sum_Ico_eq_sum_range]; simp

lemma Icc_eq (a : ℕ) : Icc 1 a = Ico 1 (1 + a) := by ext c; simp only [mem_Icc, mem_Ico]; omega

lemma Ioc_eq {b n : ℕ} (h : b ≤ n) : Ioc b n = Ico (b + 1) (b + 1 + (n - b)) := by
  ext c; simp only [mem_Ico, mem_Ioc]; omega

lemma Ioo_eq {a b : ℕ} (h : a < b) : Ioo a b = Ico (a + 1) (a + 1 + (b - a - 1)) := by
  ext c; simp only [mem_Ico, mem_Ioo]; omega

/-! ## `w` at `d₁` and `d₂`, and `b_H` -/

/-- For a strategy that never checks and calls up to `a`, never bets from `a + 1` to `b`, and
checks and calls with `b` and never folds above `b`: with `k_M` and `k_H` its probabilities of
checking and calling summed over the cards between `a` and `b` and above `b`,
`w(b) = β(k_H - k_M)`, `w(a) = β(k_M + 1 + k_H) - 2(b - a - 1 - k_M)` and
`b_H = (n - b) - k_H`. -/
lemma totals {n a b : ℕ} {β : ℝ} {x : First ℝ} (hx : IsFirst n x) (h1 : 1 ≤ a) (hab : a < b)
    (hbn : b ≤ n) (hlow : ∀ c, 1 ≤ c → c ≤ a → x.call c = 0)
    (hmid : ∀ c, a < c → c < b → x.bet c = 0) (hb1 : x.bet b = 0) (hb2 : x.fold b = 0)
    (hhigh : ∀ c, b < c → c ≤ n → x.fold c = 0) :
    ww n β x b = β * (∑ c ∈ Ioc b n, x.call c - ∑ c ∈ Ioo a b, x.call c) ∧
    ww n β x a = β * (∑ c ∈ Ioo a b, x.call c + 1 + ∑ c ∈ Ioc b n, x.call c) -
      2 * (((b : ℝ) - a - 1) - ∑ c ∈ Ioo a b, x.call c) ∧
    ∑ c ∈ Ioc b n, x.bet c = ((n : ℝ) - b) - ∑ c ∈ Ioc b n, x.call c := by
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have sum1 : ∀ c, 1 ≤ c → c ≤ n → x.bet c + x.call c + x.fold c = 1 := fun c k1 k2 =>
    (hx c (mem c k1 k2)).2.2.2
  have loA : lo x.call a = 0 := by
    unfold lo
    exact sum_eq_zero fun c hc => hlow c (mem_Ico.1 hc).1 (mem_Ico.1 hc).2.le
  have loB : lo x.call b = ∑ c ∈ Ioo a b, x.call c := by
    unfold lo
    rw [← sum_Ico_consecutive _ (show 1 ≤ a + 1 by omega) (show a + 1 ≤ b by omega),
      sum_eq_zero fun c hc => hlow c (mem_Ico.1 hc).1 (by have := (mem_Ico.1 hc).2; omega),
      zero_add, show Ico (a + 1) b = Ioo a b by ext c; simp only [mem_Ico, mem_Ioo]; omega]
  have hiF : ∑ c ∈ Ioc b n, x.fold c = 0 :=
    sum_eq_zero fun c hc => hhigh c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2
  have split : ∀ f : ℕ → ℝ, hi n f a = f b + ∑ c ∈ Ioo a b, f c + ∑ c ∈ Ioc b n, f c := by
    intro f
    unfold hi
    rw [← sum_Ioc_consecutive _ hab.le hbn, ← insert_right_Ioo hab, sum_insert (by simp)]
  have callb : x.call b = 1 := by have := sum1 b (by omega) hbn; linarith
  have foldMid : ∑ c ∈ Ioo a b, x.fold c = ((b : ℝ) - a - 1) - ∑ c ∈ Ioo a b, x.call c := by
    have e : ∀ c ∈ Ioo a b, x.fold c = 1 - x.call c := fun c hc => by
      obtain ⟨k1, k2⟩ := mem_Ioo.1 hc
      have := sum1 c (by omega) (by omega)
      rw [hmid c k1 k2] at this
      linarith
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one]
    have : ((b - a - 1 : ℕ) : ℝ) = (b : ℝ) - a - 1 := by
      have k : b - a - 1 + a + 1 = b := by omega
      have := congrArg (Nat.cast (R := ℝ)) k
      push_cast at this
      linarith
    rw [this]
  refine ⟨?_, ?_, ?_⟩
  · unfold ww
    rw [loB, show hi n x.fold b = 0 from hiF]
    unfold hi
    ring
  · unfold ww
    rw [loA, split, split, callb, hb2, foldMid, hiF]
    ring
  · have e : ∀ c ∈ Ioc b n, x.bet c = 1 - x.call c := fun c hc => by
      obtain ⟨k1, k2⟩ := mem_Ioc.1 hc
      have := sum1 c (by omega) k2
      rw [hhigh c k1 k2] at this
      linarith
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
      Nat.cast_sub hbn]

/-! ## The numbers `σ`, `θ`, `π` in terms of the cards -/

variable {n : ℕ} {β : ℝ}

/-- `d₂ - 1 - σ = (2M - β)/(2 + 2β)`, `θ = 2d₂ - 1 - σ` and `(2 + β)π = β(n - θ)`. -/
lemma sig_eq (hβ : 0 < β) (hn : 1 ≤ n) :
    (dc2 n β : ℝ) - 1 - sig n β =
        (2 * ((dc2 n β : ℝ) - dc1 n β - 1) - β) / (2 + 2 * β) ∧
      tht n β = 2 * (dc2 n β : ℝ) - 1 - sig n β ∧
      (2 + β) * piK n β = β * ((n : ℝ) - tht n β) := by
  obtain ⟨-, e1, e2⟩ := dc_cast hβ hn
  refine ⟨?_, by rw [tht, e2], ?_⟩
  · rw [sig, e1, e2]
    field_simp
    ring
  · rw [piK]
    field_simp

/-- The totals of an optimal strategy (part (a), in the form used below): for a strategy with the
structure of `CondB` and `w(d₁) = w(d₂) = 0`, `k_M = k_H = d₂ - 1 - σ` and `b_H = n - θ`. -/
lemma totals_eq (hd : Deck0 n β) {x : First ℝ} (hx : IsFirst n x)
    (hlow : ∀ c, 1 ≤ c → c ≤ dc1 n β → x.call c = 0)
    (hmid : ∀ c, dc1 n β < c → c < dc2 n β → x.bet c = 0) (hb1 : x.bet (dc2 n β) = 0)
    (hb2 : x.fold (dc2 n β) = 0) (hhigh : ∀ c, dc2 n β < c → c ≤ n → x.fold c = 0)
    (w1 : ww n β x (dc1 n β) = 0) (w2 : ww n β x (dc2 n β) = 0) :
    ∑ c ∈ Ioo (dc1 n β) (dc2 n β), x.call c = (dc2 n β : ℝ) - 1 - sig n β ∧
      ∑ c ∈ Ioc (dc2 n β) n, x.call c = (dc2 n β : ℝ) - 1 - sig n β ∧
      bH n β x = (n : ℝ) - tht n β := by
  obtain ⟨hβ, hn1, c1, c2, c3, c4⟩ := cards' hd
  obtain ⟨t1, t2, t3⟩ := totals (β := β) hx c1 (c2.trans c3) c4.le hlow hmid hb1 hb2 hhigh
  obtain ⟨s1, s2, -⟩ := sig_eq hβ hn1
  rw [w2] at t1
  rw [w1] at t2
  have kHM : ∑ c ∈ Ioc (dc2 n β) n, x.call c = ∑ c ∈ Ioo (dc1 n β) (dc2 n β), x.call c := by
    have := (mul_eq_zero.1 t1.symm).resolve_left hβ.ne'
    linarith
  have kM : ∑ c ∈ Ioo (dc1 n β) (dc2 n β), x.call c = (dc2 n β : ℝ) - 1 - sig n β := by
    rw [s1, eq_div_iff (by linarith)]
    rw [kHM] at t2
    linarith
  refine ⟨kM, kHM.trans kM, ?_⟩
  unfold bH
  rw [t3, kHM, kM, s2]
  ring

/-! ## Part (a) -/

/-- **Theorem `thm:first`(a).** On the decks `Deck0`, if `φ > 0` and `ψ > 0`, every optimal
strategy of the first player bets with total probability `π` with the cards up to `d₁` and
`n - θ` with the cards above `d₂`, and checks and calls with total probability `d₂ - 1 - σ`
with the cards between `d₁` and `d₂`. -/
theorem thm_first_a : ThmFirstA := by
  intro n β hd hφ hψ x hx
  obtain ⟨hβ, hn1, c1, c2, c3, c4⟩ := cards' hd
  have hc := (lem_optimal n β hd x hx.1).1 hx
  have hlow : ∀ c, 1 ≤ c → c ≤ dc1 n β → x.call c = 0 := fun c k1 k2 => by
    rcases k2.lt_or_eq with k | k
    · exact hc.low c k1 k
    · rw [k]; exact hc.atd1 hφ.ne'
  obtain ⟨kM, -, eH⟩ := totals_eq hd hx.1 hlow hc.mid hc.atd2 (hc.atd2' hψ.ne') hc.high
    (hc.w_d1 hφ) (hc.w_d2 hψ)
  obtain ⟨-, -, s3⟩ := sig_eq hβ hn1
  refine ⟨?_, eH, kM⟩
  have b := hc.bets
  rw [eH] at b
  have : (2 + β) * bL n β x = (2 + β) * piK n β := by rw [← b, s3]
  exact mul_left_cancel₀ (by linarith) this

/-! ## Part (b) -/

/-- A function on `ℕ` with non-increasing differences on `[a, b]` that is non-negative at `a`
and `b` is non-negative on `[a, b]`. -/
lemma nonneg_of_concave {f : ℕ → ℝ} {a b : ℕ}
    (hc : ∀ d, a ≤ d → d + 1 < b → f (d + 2) - f (d + 1) ≤ f (d + 1) - f d)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : ∀ e, a ≤ e → e ≤ b → 0 ≤ f e := by
  have mono : ∀ i j, a ≤ i → i ≤ j → j < b → f (j + 1) - f j ≤ f (i + 1) - f i := by
    intro i j hi hij hjb
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have := hc j (by omega) (by omega)
      have := ih (by omega)
      rw [show j + 1 + 1 = j + 2 by ring]
      linarith
  intro e hae heb
  rcases heb.lt_or_eq with h | h
  · rcases le_or_gt (f (e + 1) - f e) 0 with k | k
    · have : f b ≤ f e := chain_ge (a := e) (b := b) (fun d k1 k2 => by
        have := mono e d hae k1 k2
        linarith) le_rfl h.le le_rfl
      linarith
    · have : f a ≤ f e := chain_le (a := a) (b := e) (fun d k1 k2 => by
        have := mono d e k1 k2.le h
        linarith) le_rfl hae le_rfl
      linarith
  · rw [h]; exact hb

/-- The strategy of part (b): with the cards up to `a` bet with the probabilities `fL` and
otherwise check and fold; with the cards between `a` and `b` check, and call with the
probabilities `h`; with `b` check and call; with the cards above `b` bet with the probabilities
`fH` and otherwise check and call. -/
noncomputable def build (a b : ℕ) (fL fH h : ℕ → ℝ) : First ℝ where
  bet c := if c ≤ a then fL (c - 1) else if c ≤ b then 0 else fH (c - b - 1)
  call c := if c ≤ a then 0 else if c < b then h (c - a - 1) else if c = b then 1
    else 1 - fH (c - b - 1)
  fold c := if c ≤ a then 1 - fL (c - 1) else if c < b then 1 - h (c - a - 1) else 0

/-- The summands of a sum of `M` elements of `S`, put in increasing order. -/
lemma sorted_sumOf {S : Set ℝ} {M : ℕ} {t : ℝ} (h : SumOf S M t) :
    ∃ g : ℕ → ℝ, (∀ i < M, g i ∈ S) ∧ ∑ i ∈ range M, g i = t ∧
      (∀ i j, i ≤ j → j < M → g i ≤ g j) := by
  obtain ⟨f, hf, hs⟩ := h
  let F : Fin M → ℝ := fun i => f i
  let p := Tuple.sort F
  let G : ℕ → ℝ := fun i => if hi : i < M then F (p ⟨i, hi⟩) else 1
  refine ⟨G, fun i hi => ?_, ?_, fun i j hij hj => ?_⟩
  · simp only [G, hi, ↓reduceDIte, F]
    exact hf _ (p ⟨i, hi⟩).2
  · rw [← hs, sum_range, sum_range]
    simp only [G, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact Equiv.sum_comp p F
  · simp only [G, hj, lt_of_le_of_lt hij hj, ↓reduceDIte]
    exact Tuple.monotone_sort F (show (⟨i, lt_of_le_of_lt hij hj⟩ : Fin M) ≤ ⟨j, hj⟩ from hij)

/-- `d₂ - d₁ - 1` as a real number. -/
lemma natsub_cast {a b : ℕ} (h : a < b) : ((b - a - 1 : ℕ) : ℝ) = (b : ℝ) - a - 1 := by
  have k : b - a - 1 + a + 1 = b := by omega
  have := congrArg (Nat.cast (R := ℝ)) k
  push_cast at this
  linarith

/-- **Theorem `thm:first`(b).** On the decks `Deck0`, if `φ > 0` and `ψ > 0`, and `S ⊆ [0, 1]`
contains 0 and 1: the first player has an optimal strategy with behavioural probabilities in `S`
if and only if `π`, `n - θ` and `d₂ - 1 - σ` are sums of `d₁`, `T = n - d₂` and
`M = d₂ - d₁ - 1` elements of `S`. -/
theorem thm_first_b : ThmFirstB := by
  intro n β hd hφ hψ S hS h0 h1
  obtain ⟨hβ, hn1, c1, c2, c3, c4⟩ := cards' hd
  obtain ⟨s1, s2, s3⟩ := sig_eq hβ hn1
  constructor
  · rintro ⟨x, hb, hx⟩
    obtain ⟨eL, eH, eM⟩ := thm_first_a n β hd hφ hψ x hx
    have hc := (lem_optimal n β hd x hx.1).1 hx
    refine ⟨⟨fun i => x.bet (1 + i), fun i hi => ?_, ?_⟩,
      ⟨fun i => x.bet (dc2 n β + 1 + i), fun i hi => ?_, ?_⟩,
      ⟨fun i => x.call (dc1 n β + 1 + i), fun i hi => ?_, ?_⟩⟩
    · obtain ⟨s, hs, t, ht, e1, -, -⟩ := hb (1 + i) (mem_Icc.2 ⟨by omega, by omega⟩)
      show x.bet (1 + i) ∈ S
      rw [e1]; exact hs
    · rw [← eL, bL, Icc_eq, sum_shift]
    · obtain ⟨s, hs, t, ht, e1, -, -⟩ := hb (dc2 n β + 1 + i) (mem_Icc.2 ⟨by omega, by omega⟩)
      show x.bet (dc2 n β + 1 + i) ∈ S
      rw [e1]; exact hs
    · rw [← eH, bH, Ioc_eq c4.le, sum_shift]
    · have m1 : dc1 n β < dc1 n β + 1 + i := by omega
      have m2 : dc1 n β + 1 + i < dc2 n β := by omega
      obtain ⟨s, hs, t, ht, e1, e2, -⟩ := hb (dc1 n β + 1 + i) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hc.mid _ m1 m2] at e1
      show x.call (dc1 n β + 1 + i) ∈ S
      rw [e2, ← e1, sub_zero, one_mul]; exact ht
    · rw [← eM, Ioo_eq (c2.trans c3), sum_shift]
  · rintro ⟨⟨fL, fLS, fLs⟩, ⟨fH, fHS, fHs⟩, hM⟩
    obtain ⟨g, gS, gs, gmono⟩ := sorted_sumOf hM
    have hab : dc1 n β < dc2 n β := c2.trans c3
    set a := dc1 n β with ha
    set b := dc2 n β with hb'
    set x := build a b fL fH g with hxdef
    have xlow : ∀ c, c ≤ a → x.bet c = fL (c - 1) ∧ x.call c = 0 ∧ x.fold c = 1 - fL (c - 1) :=
      fun c hc => by simp only [x, build, hc, ↓reduceIte]; simp
    have xmid : ∀ c, a < c → c < b →
        x.bet c = 0 ∧ x.call c = g (c - a - 1) ∧ x.fold c = 1 - g (c - a - 1) := fun c k1 k2 => by
      simp only [x, build, show ¬ c ≤ a by omega, show c ≤ b by omega, k2, ↓reduceIte]; simp
    have xb : x.bet b = 0 ∧ x.call b = 1 ∧ x.fold b = 0 := by
      simp only [x, build, show ¬ b ≤ a by omega, le_refl, lt_irrefl, ↓reduceIte]; simp
    have xhigh : ∀ c, b < c →
        x.bet c = fH (c - b - 1) ∧ x.call c = 1 - fH (c - b - 1) ∧ x.fold c = 0 := fun c k => by
      simp only [x, build, show ¬ c ≤ a by omega, show ¬ c ≤ b by omega,
        show ¬ c < b by omega, show c ≠ b by omega, ↓reduceIte]; simp
    have bnd : ∀ v ∈ S, 0 ≤ v ∧ v ≤ 1 := fun v hv => hS hv
    have hxF : IsFirst n x := by
      intro c hc
      obtain ⟨k1, k2⟩ := mem_Icc.1 hc
      rcases le_or_gt c a with r | r
      · obtain ⟨e1, e2, e3⟩ := xlow c r
        have := bnd _ (fLS (c - 1) (by omega))
        rw [e1, e2, e3]
        exact ⟨this.1, le_rfl, by linarith, by ring⟩
      rcases lt_trichotomy c b with s | s | s
      · obtain ⟨e1, e2, e3⟩ := xmid c r s
        have := bnd _ (gS (c - a - 1) (by omega))
        rw [e1, e2, e3]
        exact ⟨le_rfl, this.1, by linarith, by ring⟩
      · subst s
        rw [xb.1, xb.2.1, xb.2.2]
        norm_num
      · obtain ⟨e1, e2, e3⟩ := xhigh c s
        have := bnd _ (fHS (c - b - 1) (by omega))
        rw [e1, e2, e3]
        exact ⟨this.1, by linarith, le_rfl, by ring⟩
    refine ⟨x, fun c hc => ?_, ?_⟩
    · obtain ⟨k1, k2⟩ := mem_Icc.1 hc
      rcases le_or_gt c a with r | r
      · obtain ⟨e1, e2, e3⟩ := xlow c r
        exact ⟨_, fLS (c - 1) (by omega), 0, h0, e1, by rw [e2]; ring, by rw [e3]; ring⟩
      rcases lt_trichotomy c b with s | s | s
      · obtain ⟨e1, e2, e3⟩ := xmid c r s
        exact ⟨0, h0, _, gS (c - a - 1) (by omega), e1, by rw [e2]; ring, by rw [e3]; ring⟩
      · subst s
        exact ⟨0, h0, 1, h1, xb.1, by rw [xb.2.1]; ring, by rw [xb.2.2]; ring⟩
      · obtain ⟨e1, e2, e3⟩ := xhigh c s
        exact ⟨_, fHS (c - b - 1) (by omega), 1, h1, e1, by rw [e2]; ring, by rw [e3]; ring⟩
    -- the totals
    have hlow : ∀ c, 1 ≤ c → c ≤ a → x.call c = 0 := fun c _ k => (xlow c k).2.1
    have hmid : ∀ c, a < c → c < b → x.bet c = 0 := fun c k1 k2 => (xmid c k1 k2).1
    have hhigh : ∀ c, b < c → c ≤ n → x.fold c = 0 := fun c k _ => (xhigh c k).2.2
    obtain ⟨t1, t2, t3⟩ := totals (β := β) hxF c1 hab c4.le hlow hmid xb.1 xb.2.2 hhigh
    have kM : ∑ c ∈ Ioo a b, x.call c = (b : ℝ) - 1 - sig n β := by
      rw [← gs, Ioo_eq hab, sum_shift]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(xmid (a + 1 + i) (by omega) (by omega)).2.1]
      congr 1
      omega
    have eH : ∑ c ∈ Ioc b n, x.bet c = (n : ℝ) - tht n β := by
      rw [← fHs, Ioc_eq c4.le, sum_shift]
      refine sum_congr rfl fun i hi => ?_
      rw [(xhigh (b + 1 + i) (by omega)).1]
      congr 1
      omega
    have eL : ∑ c ∈ Icc 1 a, x.bet c = piK n β := by
      rw [← fLs, Icc_eq, sum_shift]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(xlow (1 + i) (by omega)).1]
      congr 1
      omega
    have kH : ∑ c ∈ Ioc b n, x.call c = (b : ℝ) - 1 - sig n β := by
      rw [s2] at eH
      linarith
    have s1' : (2 + 2 * β) * ((b : ℝ) - 1 - sig n β) = 2 * ((b : ℝ) - a - 1) - β := by
      rw [s1]; field_simp
    have w2 : ww n β x b = 0 := by rw [t1, kH, kM]; ring
    have w1 : ww n β x a = 0 := by rw [t2, kH, kM]; linarith
    have hm : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c k1 k2 => mem_Icc.2 ⟨k1, k2⟩
    -- `w` between `d₁` and `d₂`: `K` does not decrease and `F` does not increase
    have Kmono : ∀ c c', a ≤ c → c ≤ c' → c' ≤ b → x.call c ≤ x.call c' := by
      intro c c' k1 k2 k3
      have nn : 0 ≤ x.call c' := (hxF c' (hm c' (by omega) (by omega))).2.1
      rcases k1.lt_or_eq with r | r
      · rcases k3.lt_or_eq with s | s
        · rw [(xmid c r (by omega)).2.1, (xmid c' (by omega) s).2.1]
          exact gmono _ _ (by omega) (by omega)
        · rcases (show c < b ∨ c = b by omega) with u | u
          · rw [(xmid c r u).2.1, s, xb.2.1]
            exact (bnd _ (gS _ (by omega))).2
          · rw [u, s]
      · rw [← r, (xlow a le_rfl).2.1]; exact nn
    have Fanti : ∀ c c', a < c → c ≤ c' → c' ≤ b → x.fold c' ≤ x.fold c := by
      intro c c' k1 k2 k3
      have nn : 0 ≤ x.fold c := (hxF c (hm c (by omega) (by omega))).2.2.1
      rcases k3.lt_or_eq with s | s
      · rw [(xmid c k1 (by omega)).2.2, (xmid c' (by omega) s).2.2]
        linarith [gmono (c - a - 1) (c' - a - 1) (by omega) (by omega)]
      · rw [s, xb.2.2]; exact nn
    refine (lem_optimal n β hd x hxF).2 ?_
    exact
      { low := fun c k1 k2 => hlow c k1 k2.le
        atd1 := fun _ => (xlow a le_rfl).2.1
        mid := hmid
        atd2 := xb.1
        atd2' := fun _ => xb.2.2
        high := hhigh
        bets := by
          unfold bH bL
          rw [eH, eL, s3]
        w_low := fun d k1 k2 => by
          rw [← w1]
          refine chain_le (a := 1) (b := a) (fun e e1 e2 => ?_) k1 k2.le le_rfl
          rw [ww_succ x e1 (by omega), hlow e e1 e2.le, hlow (e + 1) (by omega) (by omega)]
          have := (hxF (e + 1) (hm _ (by omega) (by omega))).2.2.1
          linarith
        w_mid := fun d k1 k2 => by
          refine nonneg_of_concave (a := a) (b := b) (fun e e1 e2 => ?_) w1.ge w2.ge d k1 k2
          rw [show e + 2 = e + 1 + 1 by ring, ww_succ x (by omega) (by omega),
            ww_succ x (by omega) (by omega)]
          have := Kmono e (e + 1 + 1) e1 (by omega) (by omega)
          have := Fanti (e + 1) (e + 1 + 1) (by omega) (by omega) (by omega)
          nlinarith
        w_high := fun d k1 k2 => by
          rw [← w2]
          refine chain_ge (a := b) (b := n) (fun e e1 e2 => ?_) le_rfl k1.le k2
          rw [ww_succ x (by omega) e2, hhigh (e + 1) (by omega) (by omega)]
          have := (hxF e (hm _ (by omega) (by omega))).2.1
          have := (hxF (e + 1) (hm _ (by omega) (by omega))).2.1
          nlinarith
        w_d1 := fun _ => w1
        w_d2 := fun _ => w2 }

/-! ## Part (c) -/

/-- `k r` is a whole number. -/
def Whole (k : ℕ) (r : ℝ) : Prop := ∃ z : ℤ, (k : ℝ) * r = z

lemma whole_int (k : ℕ) (z : ℤ) : Whole k z := ⟨k * z, by push_cast; ring⟩

lemma whole_add {k : ℕ} {r s : ℝ} (hr : Whole k r) (hs : Whole k s) : Whole k (r + s) := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨w, hw⟩ := hs
  exact ⟨z + w, by rw [mul_add, hz, hw]; push_cast; ring⟩

lemma whole_sub {k : ℕ} {r s : ℝ} (hr : Whole k r) (hs : Whole k s) : Whole k (r - s) := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨w, hw⟩ := hs
  exact ⟨z - w, by rw [mul_sub, hz, hw]; push_cast; ring⟩

lemma whole_max {k : ℕ} {r s : ℝ} (hr : Whole k r) (hs : Whole k s) : Whole k (max r s) := by
  rcases le_total r s with h | h
  · rw [max_eq_right h]; exact hs
  · rw [max_eq_left h]; exact hr

lemma whole_min {k : ℕ} {r s : ℝ} (hr : Whole k r) (hs : Whole k s) : Whole k (min r s) := by
  rcases le_total r s with h | h
  · rw [min_eq_left h]; exact hr
  · rw [min_eq_right h]; exact hs

lemma whole_ov {k : ℕ} {p q : ℝ} (hp : Whole k p) (hq : Whole k q) (c : ℕ) :
    Whole k (ov p q c) := by
  unfold ov
  have hc : Whole k (c : ℝ) := by exact_mod_cast whole_int k c
  have h0 : Whole k 0 := by exact_mod_cast whole_int k 0
  have h1 : Whole k 1 := by exact_mod_cast whole_int k 1
  exact whole_max h0 (whole_sub (whole_min hc hq) (whole_max (whole_sub hc h1) hp))

/-- A number in `[0, 1]` whose `k` multiple is whole is a multiple of `1/k` in `[0, 1]`. -/
lemma grid_of_whole {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hw : Whole k r) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    r ∈ grid k := by
  obtain ⟨z, hz⟩ := hw
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  have z0 : (0 : ℝ) ≤ z := by rw [← hz]; positivity
  have e : ((z.toNat : ℕ) : ℝ) = z := by
    have : (0 : ℤ) ≤ z := by exact_mod_cast z0
    exact_mod_cast Int.toNat_of_nonneg this
  refine ⟨z.toNat, ?_, ?_⟩
  · have : ((z.toNat : ℕ) : ℝ) ≤ k := by rw [e, ← hz]; nlinarith
    exact_mod_cast this
  · rw [e, ← hz]; field_simp

/-- A sum of `N` multiples of `1/k` has a whole `k` multiple. -/
lemma whole_of_sumOf {k : ℕ} (hk : 1 ≤ k) {N : ℕ} {t : ℝ} (h : SumOf (grid k) N t) :
    Whole k t := by
  obtain ⟨f, hf, hs⟩ := h
  rw [← hs]
  have kne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  clear hs
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    rw [sum_range_succ]
    refine whole_add (ih fun i hi => hf i (by omega)) ?_
    obtain ⟨j, -, hj⟩ := hf N (by omega)
    exact ⟨j, by rw [hj]; field_simp; push_cast; ring⟩

/-- A number in `[0, N]` whose `k` multiple is whole is a sum of `N` multiples of `1/k` in
`[0, 1]`. -/
lemma sumOf_of_whole {k : ℕ} (hk : 1 ≤ k) {N : ℕ} {t : ℝ} (hw : Whole k t) (h0 : 0 ≤ t)
    (h1 : t ≤ N) : SumOf (grid k) N t := by
  obtain ⟨z, hz⟩ := hw
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  have z0 : (0 : ℝ) ≤ z := by rw [← hz]; positivity
  have zi : (0 : ℤ) ≤ z := by exact_mod_cast z0
  set j := z.toNat with hj
  have e : (j : ℝ) = k * t := by rw [hz, hj]; exact_mod_cast Int.toNat_of_nonneg zi
  have jle : j ≤ k * N := by
    have : (j : ℝ) ≤ k * N := by rw [e]; nlinarith
    exact_mod_cast this
  set q := j / k
  set r := j % k
  have hqr : k * q + r = j := Nat.div_add_mod j k
  have rlt : r < k := Nat.mod_lt j (by omega)
  let f : ℕ → ℝ := fun i => if i < q then 1 else if i = q then (r : ℝ) / k else 0
  have part : ∀ m, ∑ i ∈ range m, f i = if m ≤ q then (m : ℝ) else q + r / k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      by_cases h1 : m + 1 ≤ q
      · simp only [f, show m ≤ q by omega, h1, show m < q by omega, ↓reduceIte]
        push_cast; ring
      · by_cases h2 : m = q
        · simp only [f, h2, le_refl, lt_irrefl, ↓reduceIte]
          rw [h2] at h1
          simp [h1]
        · simp only [f, show ¬ m ≤ q by omega, h1, show ¬ m < q by omega, h2, ↓reduceIte]
          ring
  refine ⟨f, fun i _ => ?_, ?_⟩
  · simp only [f]
    split_ifs
    · exact ⟨k, le_rfl, by field_simp⟩
    · exact ⟨r, rlt.le, rfl⟩
    · exact ⟨0, Nat.zero_le _, by simp⟩
  · rw [part]
    have te : t = (j : ℝ) / k := by rw [e]; field_simp
    split_ifs with h
    · have hq : q = N := by
        have : q ≤ N := Nat.div_le_of_le_mul jle
        omega
      have : r = 0 := by
        have : k * q ≤ k * N := Nat.mul_le_mul_left k (by omega)
        rw [hq] at hqr
        omega
      rw [te, ← hqr, hq, this]
      push_cast; field_simp; ring
    · rw [te, ← hqr]
      push_cast; field_simp

lemma ov_pos {p q : ℝ} {c : ℕ} (h : 0 < ov p q c) : p < c ∧ (c : ℝ) - 1 < q := by
  unfold ov at h
  rcases lt_max_iff.1 h with h | h
  · exact absurd h (lt_irrefl 0)
  · constructor <;>
    linarith [min_le_left (c : ℝ) q, min_le_right (c : ℝ) q, le_max_left ((c : ℝ) - 1) p,
      le_max_right ((c : ℝ) - 1) p]

lemma ov_eq_zero {p q : ℝ} {c : ℕ} (h : q ≤ (c : ℝ) - 1 ∨ (c : ℝ) ≤ p) : ov p q c = 0 := by
  unfold ov
  refine max_eq_left ?_
  rcases h with h | h <;>
  linarith [min_le_left (c : ℝ) q, min_le_right (c : ℝ) q, le_max_left ((c : ℝ) - 1) p,
      le_max_right ((c : ℝ) - 1) p]

lemma ov_nonneg (p q : ℝ) (c : ℕ) : 0 ≤ ov p q c := le_max_left _ _

/-- **Theorem `thm:first`(c).** On the decks `Deck0`, if `φ > 0` and `ψ > 0`: the first player
has an optimal strategy with `k` outcomes (behavioural probabilities that are multiples of
`1/k`) if and only if `kπ` and `kσ` are whole numbers, and `x_n` is then one. -/
theorem thm_first_c : ThmFirstC := by
  intro n β hd hφ hψ k hk
  obtain ⟨hβ, hn1, c1, c2, c3, c4⟩ := cards' hd
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := masses' hd
  obtain ⟨-, s2, -⟩ := sig_eq hβ hn1
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  have g0 : (0 : ℝ) ∈ grid k := ⟨0, Nat.zero_le _, by simp⟩
  have g1 : (1 : ℝ) ∈ grid k := ⟨k, le_rfl, by field_simp⟩
  have gS : grid k ⊆ Set.Icc 0 1 := by
    rintro t ⟨j, hj, rfl⟩
    have : (j : ℝ) ≤ k := by exact_mod_cast hj
    exact ⟨by positivity, by rw [div_le_one kpos]; exact this⟩
  have hab : dc1 n β < dc2 n β := c2.trans c3
  have wθ : Whole k (tht n β) ↔ Whole k (sig n β) := by
    rw [s2]
    constructor
    · intro h
      have := whole_sub (whole_int k (2 * (dc2 n β : ℤ) - 1)) h
      push_cast at this
      rwa [show 2 * (dc2 n β : ℝ) - 1 - (2 * (dc2 n β : ℝ) - 1 - sig n β) = sig n β by ring]
        at this
    · intro h
      have := whole_sub (whole_int k (2 * (dc2 n β : ℤ) - 1)) h
      push_cast at this
      exact this
  refine ⟨?_, fun hπ hσ => ⟨?_, xn_optX' n β hd⟩⟩
  · rw [thm_first_b n β hd hφ hψ (grid k) gS g0 g1]
    constructor
    · rintro ⟨hL, -, hM⟩
      refine ⟨whole_of_sumOf hk hL, ?_⟩
      have := whole_sub (whole_int k ((dc2 n β : ℤ) - 1)) (whole_of_sumOf hk hM)
      push_cast at this
      rwa [show (dc2 n β : ℝ) - 1 - ((dc2 n β : ℝ) - 1 - sig n β) = sig n β by ring] at this
    · rintro ⟨hπ, hσ⟩
      refine ⟨sumOf_of_whole hk hπ p0.le p1.le, ?_, ?_⟩
      · refine sumOf_of_whole hk (whole_sub (by exact_mod_cast whole_int k n) (wθ.2 hσ))
          (by linarith) ?_
        rw [Nat.cast_sub c4.le]; linarith
      · have := whole_sub (whole_int k ((dc2 n β : ℤ) - 1)) hσ
        push_cast at this
        refine sumOf_of_whole hk this (by linarith) ?_
        rw [natsub_cast hab]; linarith
  · have hx := (xn_optX' n β hd).1
    have wπ : Whole k (piK n β) := hπ
    have wθ' : Whole k (tht n β) := wθ.2 hσ
    have wn : Whole k (n : ℝ) := by exact_mod_cast whole_int k n
    have w0 : Whole k 0 := by exact_mod_cast whole_int k 0
    intro c hc
    obtain ⟨k1, k2⟩ := mem_Icc.1 hc
    obtain ⟨b0, k0, f0, hsum⟩ := hx c hc
    have wb : Whole k ((xn n β).bet c) := whole_add (whole_ov w0 wπ c) (whole_ov wθ' wn c)
    have wk : Whole k ((xn n β).call c) := whole_ov hσ wθ' c
    have gb : (xn n β).bet c ∈ grid k := grid_of_whole hk wb b0 (by linarith)
    have gk : (xn n β).call c ∈ grid k := grid_of_whole hk wk k0 (by linarith)
    by_cases hf : (xn n β).fold c = 0
    · exact ⟨_, gb, 1, g1, rfl, by linarith, by rw [hf]; ring⟩
    by_cases hk' : (xn n β).call c = 0
    · exact ⟨_, gb, 0, g0, rfl, by rw [hk']; ring, by linarith⟩
    -- both checking and calling and checking and folding: the card contains `σ`, no bet
    have kp : 0 < (xn n β).call c := lt_of_le_of_ne k0 (Ne.symm hk')
    have fp : 0 < (xn n β).fold c := lt_of_le_of_ne f0 (Ne.symm hf)
    obtain ⟨u1, -⟩ := ov_pos (p := sig n β) (q := tht n β) kp
    obtain ⟨-, u2⟩ := ov_pos (p := piK n β) (q := sig n β) fp
    have cd1 : dc1 n β + 1 ≤ c := by
      have : (dc1 n β : ℝ) < c := by linarith
      have := (Nat.cast_lt (α := ℝ)).1 this
      omega
    have cd1' : ((dc1 n β + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast cd1
    push_cast at cd1'
    have hb0 : (xn n β).bet c = 0 := by
      change ov 0 (piK n β) c + ov (tht n β) n c = 0
      rw [ov_eq_zero (Or.inl (by linarith)), ov_eq_zero (Or.inr (by linarith)), add_zero]
    exact ⟨0, g0, _, gk, hb0, by ring, by rw [hb0] at hsum; linarith⟩

end LimRand.First
