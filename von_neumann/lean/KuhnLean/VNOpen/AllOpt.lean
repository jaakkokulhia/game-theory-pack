import KuhnLean.VNOpen.AllOptC

/-!
# All optimal strategies with raises

The theorem on all optimal strategies of the game with alternating bids and any number of raises
(label `oq:thm:allopt`, chapter "Alternating bids with any number of raises" of the paper). Hands
are uniform on `[0, 1]`; strategies are measurable and may randomise.

* `OptCond s K bet call ℓ` (in `AllOptA.lean`): the conditions (a), (b), (c) of the theorem for the
  player who faces the `ℓ`th bet, in terms of the realisation weights of the strategy.
* `optimal1_iff`, `optimal2_iff`: **the theorem**. A strategy is optimal (it guarantees the value
  `β_1`) if and only if the conditions hold at every bet that the player faces, and for the first
  player also the condition on the start.
* `guarantee1_iff_isEqC`, `guarantee2_iff_isEqC`: a strategy guarantees the value if and only if it
  belongs to an equilibrium, so that both meanings of "optimal" agree.
* `optimal1_iff_given`, `optimal2_iff_given`: the same with the probabilities in (a) and (b) taken
  given that the player reaches the bet (`OptCondGiven`). This makes no difference, as by (a) and
  the condition on the start almost every hand above `t_{ℓ-1}` reaches the `ℓ`th bet.
* `optCond_strat1C`, `optCond_strat2C`: the strategies of the theorem on raises satisfy the
  conditions.

The hypotheses `GainFormulas` and `WeightFormulas` (formulas for the gains, and the weights of the
strategies of the theorem on raises) and `RaiseStatement` (the theorem on raises, label
`oq:thm:raise`) are proved in other files.

The proof. By the exchange argument a strategy of the second player is optimal if and only if it
forms an equilibrium with the first player's strategy of the theorem on raises. This means that
almost every hand uses best plans only, for both players. Best plans against the strategies of the
theorem are exactly the allowed ones (`allowed_of_best`), which gives (a), the first part of (b) and
the condition on the start; the rest of (b) and (c) follows from the best replies of the other
player (`conds_of_best`). Conversely the allowed plans are best against every strategy that
satisfies the conditions (`best_of_allowed`).
-/

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen.Raise

namespace AllOptAux

variable {K : ℕ} {s : ℕ → ℝ}

/-! ## The two players -/

section players

variable (hs : Stakes K s) (hG : GainFormulas K s) {ξ : ℝ → Plan1 K → ℝ} {η : ℝ → Plan2 K → ℝ}

lemma ae_ne_t (K : ℕ) (s : ℕ → ℝ) : ∀ᵐ x : ℝ, ∀ ℓ ≤ K, x ≠ t s K ℓ := by
  rw [ae_all_iff]
  intro ℓ
  have : ∀ᵐ x : ℝ, x ≠ t s K ℓ := by simp [ae_iff]
  filter_upwards [this] with x hx _ using hx

include hs hG

/-- The first player's strategies that satisfy the conditions are best replies to the second
player's. -/
lemma best1 (hξ : IsStrat ξ) (hη : IsStrat η) (hc : Conds K 0 s (bet2 η) (call2 η))
    (hp : Pre K 1 s (bet1 ξ) (call1 ξ)) :
    ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, ξ x p ≠ 0 →
      ∀ p', (game K s).gain1 η p' x ≤ (game K s).gain1 η p x := by
  have T := table hs (by norm_num) (wt2 hη) hc (gn1 hs hG hη)
  have ha := allowed_of_pre (r := 0) (π := π1 K) (by norm_num) hξ hp
  filter_upwards [ha, ae_ne_t K s] with x hx hne h0 h1 p hp p'
  rw [← G1_plan, ← G1_plan]
  exact best_of_allowed hs (by norm_num) T h0 h1 hne (legal1 p) (hx h0 h1 p hp) (legal1 p')

/-- The second player's strategies that satisfy the conditions are best replies to the first
player's. -/
lemma best2 (hξ : IsStrat ξ) (hη : IsStrat η) (hc : Conds K 1 s (bet1 ξ) (call1 ξ))
    (hp : Pre K 0 s (bet2 η) (call2 η)) :
    ∀ᵐ z : ℝ, 0 < z → z < 1 → ∀ q, η z q ≠ 0 →
      ∀ q', (game K s).gain2 ξ q z ≤ (game K s).gain2 ξ q' z := by
  have T := table hs (by norm_num) (wt1 hξ) hc (gn2 hG hξ)
  have ha := allowed_of_pre (r := 1) (π := π2 K) (by norm_num) hη hp
  filter_upwards [ha, ae_ne_t K s] with z hz hne h0 h1 q hq q'
  have := best_of_allowed hs (by norm_num) T h0 h1 hne (legal2 q) (hz h0 h1 q hq) (legal2 q')
  rw [G2_plan, G2_plan] at this
  linarith

variable (hW : WeightFormulas K s)

include hW

/-- A strategy of the first player that is a best reply to `strat2C` satisfies the part `Pre` of the
conditions. -/
lemma pre1 (hξ : IsStrat ξ) (hη0 : IsStrat (pureS (strat2C s K)))
    (h : ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, ξ x p ≠ 0 → ∀ p',
      (game K s).gain1 (pureS (strat2C s K)) p' x ≤ (game K s).gain1 (pureS (strat2C s K)) p x) :
    Pre K 1 s (bet1 ξ) (call1 ξ) := by
  have hg := gn1 hs hG hη0
  have hw := wt2 hη0
  have he := explicit2 hW
  have T := table hs (by norm_num) hw (he.conds hs (by norm_num) hw) hg
  have S := strict hs (by norm_num) hw he hg
  refine pre_of_allowed (r := 0) (π := π1 K) hs (by norm_num) hξ (fun p => (legal1 p).2.1) ?_
  filter_upwards [h, ae_ne_t K s] with x hx hne h0 h1 p hp
  refine allowed_of_best hs (by norm_num) T S h0 h1 hne (legal1 p) fun j e hl => ?_
  have := hx h0 h1 p hp (toPlan1 K (j, e))
  rw [← G1_plan, ← G1_plan, toPlan1_of_legal hl] at this
  exact this

/-- A strategy of the second player that is a best reply to `strat1C` satisfies the part `Pre`. -/
lemma pre2 (hη : IsStrat η) (hξ0 : IsStrat (pureS (strat1C s K)))
    (h : ∀ᵐ z : ℝ, 0 < z → z < 1 → ∀ q, η z q ≠ 0 → ∀ q',
      (game K s).gain2 (pureS (strat1C s K)) q z ≤ (game K s).gain2 (pureS (strat1C s K)) q' z) :
    Pre K 0 s (bet2 η) (call2 η) := by
  have hg := gn2 hG hξ0
  have hw := wt1 hξ0
  have he := explicit1 hW
  have T := table hs (by norm_num) hw (he.conds hs (by norm_num) hw) hg
  have S := strict hs (by norm_num) hw he hg
  refine pre_of_allowed (r := 1) (π := π2 K) hs (by norm_num) hη (fun q => (legal2 q).2.1) ?_
  filter_upwards [h, ae_ne_t K s] with z hz hne h0 h1 q hq
  refine allowed_of_best hs (by norm_num) T S h0 h1 hne (legal2 q) fun j e hl => ?_
  have := hz h0 h1 q hq (toPlan2 K (j, e))
  have e1 := G2_plan (s := s) (pureS (strat1C s K)) (toPlan2 K (j, e)) z
  rw [toPlan2_of_legal hl] at e1
  simp only at e1
  rw [G2_plan, e1]
  linarith

/-- If `strat1C` is a best reply to a strategy of the second player that satisfies `Pre`, this
strategy satisfies all the conditions. -/
lemma conds2 (hη : IsStrat η) (hp : Pre K 0 s (bet2 η) (call2 η))
    (h : ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, pureS (strat1C s K) x p ≠ 0 → ∀ p',
      (game K s).gain1 η p' x ≤ (game K s).gain1 η p x) :
    Conds K 0 s (bet2 η) (call2 η) := by
  have hg := gn1 hs hG hη
  refine conds_of_best hs (by norm_num) (wt2 hη) hp hg ?_
  refine best_of_ae (J := fun x => (π1 K (strat1C s K x)).1)
    (E := fun x => (π1 K (strat1C s K x)).2) hs (by norm_num) (explicit1 hW) (fun ℓ x => ?_)
    (fun ℓ x => ?_) (fun x => ?_) (fun j e hl => ?_) hg.last ?_
  · have := sum_pureS (strat1C s K) x fun p => if ℓ < (π1 K p).1 then (1 : ℝ) else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this
  · have := sum_pureS (strat1C s K) x fun p =>
      if (π1 K p).1 = ℓ ∧ (π1 K p).2 = true then (1 : ℝ) else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this
  · exact ⟨(legal1 _).1, (legal1 _).2.1⟩
  · have e1 : G1 K s η j e = (game K s).gain1 η (toPlan1 K (j, e)) := by
      funext x
      unfold G1
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      have := hl.2.2 h1
      rw [h2] at this
      exact Bool.false_ne_true this
    rw [e1]
    exact HandGame.continuousOn_gain1 (game K s) hη _
  · filter_upwards [h] with x hx h0 h1 j e hl
    have := hx h0 h1 (strat1C s K x) (by simp [pureS]) (toPlan1 K (j, e))
    rw [← G1_plan, ← G1_plan, toPlan1_of_legal hl] at this
    exact this

/-- If `strat2C` is a best reply to a strategy of the first player that satisfies `Pre`, this
strategy satisfies all the conditions. -/
lemma conds1 (hξ : IsStrat ξ) (hp : Pre K 1 s (bet1 ξ) (call1 ξ))
    (h : ∀ᵐ z : ℝ, 0 < z → z < 1 → ∀ q, pureS (strat2C s K) z q ≠ 0 → ∀ q',
      (game K s).gain2 ξ q z ≤ (game K s).gain2 ξ q' z) :
    Conds K 1 s (bet1 ξ) (call1 ξ) := by
  have hg := gn2 hG hξ
  refine conds_of_best hs (by norm_num) (wt1 hξ) hp hg ?_
  refine best_of_ae (J := fun x => (π2 K (strat2C s K x)).1)
    (E := fun x => (π2 K (strat2C s K x)).2) hs (by norm_num) (explicit2 hW) (fun ℓ x => ?_)
    (fun ℓ x => ?_) (fun x => ?_) (fun j e hl => ?_) hg.last ?_
  · have := sum_pureS (strat2C s K) x fun q => if ℓ < (π2 K q).1 then (1 : ℝ) else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this
  · have := sum_pureS (strat2C s K) x fun q =>
      if (π2 K q).1 = ℓ ∧ (π2 K q).2 = true then (1 : ℝ) else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this
  · exact ⟨(legal2 _).1, (legal2 _).2.1⟩
  · exact (HandGame.continuousOn_gain2 (game K s) hξ _).neg
  · filter_upwards [h] with z hz h0 h1 j e hl
    have := hz h0 h1 (strat2C s K z) (by simp [pureS]) (toPlan2 K (j, e))
    have e1 := G2_plan (s := s) ξ (toPlan2 K (j, e)) z
    rw [toPlan2_of_legal hl] at e1
    simp only at e1
    rw [G2_plan, e1]
    linarith

end players

end AllOptAux

/-! ## The theorem -/

section theorems

open AllOptAux

variable {K : ℕ} {s : ℕ → ℝ}

/-- From the hands of `(0, 1]` to the hands of `(0, 1)`. -/
private lemma ae_Ioo {Q : ℝ → Prop} (h : ∀ᵐ x ∂μ01, Q x) : ∀ᵐ x : ℝ, 0 < x → x < 1 → Q x := by
  have := (ae_restrict_iff' measurableSet_Ioc).1 h
  filter_upwards [this] with x hx h0 h1 using hx ⟨h0, h1.le⟩

/-- A strategy of the second player that guarantees the value forms an equilibrium with
`strat1C`. -/
private lemma isEqC_of_guarantee2 (hR : RaiseStatement s K) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η)
    (h : ∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) :
    (game K s).IsEqC (pureS (strat1C s K)) η := by
  obtain ⟨-, -, -, -, heq, hval, -⟩ := hR
  have e : ∀ η', IsStrat η' → β s K 1 ≤ (game K s).payC (pureS (strat1C s K)) η' := by
    intro η' hη'
    have := heq.best2 η' hη'
    rwa [hval] at this
  exact ⟨heq.strat1, hη, fun ξ' hξ' => (h ξ' hξ').trans (e η hη),
    fun η' hη' => (h _ heq.strat1).trans (e η' hη')⟩

/-- A strategy of the first player that guarantees the value forms an equilibrium with `strat2C`. -/
private lemma isEqC_of_guarantee1 (hR : RaiseStatement s K) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ)
    (h : ∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) :
    (game K s).IsEqC ξ (pureS (strat2C s K)) := by
  obtain ⟨-, -, -, -, heq, hval, -⟩ := hR
  have e : ∀ ξ', IsStrat ξ' → (game K s).payC ξ' (pureS (strat2C s K)) ≤ β s K 1 := by
    intro ξ' hξ'
    have := heq.best1 ξ' hξ'
    rwa [hval] at this
  exact ⟨hξ, heq.strat2, fun ξ' hξ' => (e ξ' hξ').trans (h _ heq.strat2),
    fun η' hη' => (e ξ hξ).trans (h η' hη')⟩

/-- **All optimal strategies of the second player** (label `oq:thm:allopt`). A strategy of the
second player is optimal, that is, it guarantees that the first player gains at most the value `β_1`
of the game, if and only if the conditions (a), (b), (c) hold at every bet that the second player
faces. -/
theorem optimal2_iff (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s)
    (hR : RaiseStatement s K) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ → OptCond s K (bet2 η) (call2 η) ℓ := by
  have hξ0 := hR.2.2.2.2.1.strat1
  have hη0 := hR.2.2.2.2.1.strat2
  constructor
  · intro h
    have hEq := isEqC_of_guarantee2 hR hη h
    have hp := pre2 hs hG hW hη hξ0 (ae_Ioo hEq.ae2)
    have hc := conds2 hs hG hW hη hp (ae_Ioo hEq.ae1)
    exact fun ℓ h1 h2 h3 => hc.faced ℓ h1 h2 (by have := Nat.odd_iff.1 h3; omega)
  · intro h ξ hξ
    have hc : Conds K 0 s (bet2 η) (call2 η) := ⟨fun h0 => by omega, fun h0 => by omega,
      fun h0 => by omega, fun ℓ h1 h2 h3 => h ℓ h1 h2 (Nat.odd_iff.2 (by omega))⟩
    have hc0 := (explicit1 hW).conds hs (by norm_num) (wt1 hξ0)
    have e1 := payC_le1 (game K s) hξ0 hξ hη (best1 hs hG hξ0 hη hc hc0.pre)
    have e2 := payC_le2 (game K s) hξ0 hη hη0 (best2 hs hG hξ0 hη hc0 hc.pre)
    rw [hR.2.2.2.2.2.1] at e2
    exact e1.trans e2

/-- **All optimal strategies of the first player** (label `oq:thm:allopt`). A strategy of the first
player is optimal, that is, it guarantees the value `β_1` of the game, if and only if, almost
everywhere, the first player bets with the hands below `β_1` and above `t_1` and checks with those
between, and the conditions (a), (b), (c) hold at every bet that the first player faces. -/
theorem optimal1_iff (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s)
    (hR : RaiseStatement s K) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔
      (∀ᵐ x : ℝ, 0 < x → x < β s K 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, t s K 1 < x → x < 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, β s K 1 < x → x < t s K 1 → call1 ξ 0 x = 1) ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → OptCond s K (bet1 ξ) (call1 ξ) ℓ := by
  have hξ0 := hR.2.2.2.2.1.strat1
  have hη0 := hR.2.2.2.2.1.strat2
  constructor
  · intro h
    have hEq := isEqC_of_guarantee1 hR hξ h
    have hp := pre1 hs hG hW hξ hη0 (ae_Ioo hEq.ae1)
    have hc := conds1 hs hG hW hξ hp (ae_Ioo hEq.ae2)
    rw [← t_zero]
    exact ⟨hc.low rfl, hc.high rfl, hc.mid rfl,
      fun ℓ h1 h2 h3 => hc.faced ℓ (by omega) h2 (by have := Nat.even_iff.1 h3; omega)⟩
  · rintro ⟨h1, h2, h3, h4⟩ η hη
    rw [← t_zero] at h1 h3
    have hc : Conds K 1 s (bet1 ξ) (call1 ξ) := ⟨fun _ => h1, fun _ => h2, fun _ => h3,
      fun ℓ h5 h6 h7 => h4 ℓ (by omega) h6 (Nat.even_iff.2 (by omega))⟩
    have hc0 := (explicit2 hW).conds hs (by norm_num) (wt2 hη0)
    have e1 := payC_le2 (game K s) hξ hη0 hη (best2 hs hG hξ hη0 hc hc0.pre)
    have e2 := payC_le1 (game K s) hξ hξ0 hη0 (best1 hs hG hξ hη0 hc0 hc.pre)
    rw [hR.2.2.2.2.2.1] at e2
    exact e2.trans e1

/-- A strategy of the second player guarantees the value if and only if it belongs to an
equilibrium. -/
theorem guarantee2_iff_isEqC (hR : RaiseStatement s K) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔ ∃ ξ, (game K s).IsEqC ξ η := by
  refine ⟨fun h => ⟨_, isEqC_of_guarantee2 hR hη h⟩, ?_⟩
  rintro ⟨ξ, h⟩ ξ' hξ'
  obtain ⟨-, -, -, -, heq, hval, -⟩ := hR
  have e1 := h.best1 ξ' hξ'
  have e2 := h.best2 _ heq.strat2
  have e3 := heq.best1 ξ h.strat1
  linarith

/-- A strategy of the first player guarantees the value if and only if it belongs to an
equilibrium. -/
theorem guarantee1_iff_isEqC (hR : RaiseStatement s K) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔ ∃ η, (game K s).IsEqC ξ η := by
  refine ⟨fun h => ⟨_, isEqC_of_guarantee1 hR hξ h⟩, ?_⟩
  rintro ⟨η, h⟩ η' hη'
  obtain ⟨-, -, -, -, heq, hval, -⟩ := hR
  have e1 := h.best2 η' hη'
  have e2 := h.best1 _ heq.strat1
  have e3 := heq.best2 η h.strat2
  linarith

/-- The first player's strategy of the theorem on raises satisfies the conditions. -/
theorem optCond_strat1C (hs : Stakes K s) (hW : WeightFormulas K s) (hR : RaiseStatement s K)
    {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : Even ℓ) :
    OptCond s K (bet1 (pureS (strat1C s K))) (call1 (pureS (strat1C s K))) ℓ :=
  ((explicit1 hW).conds hs (by norm_num) (wt1 hR.2.2.2.2.1.strat1)).faced ℓ (by omega) h2
    (by have := Nat.even_iff.1 h3; omega)

/-- The second player's strategy of the theorem on raises satisfies the conditions. -/
theorem optCond_strat2C (hs : Stakes K s) (hW : WeightFormulas K s) (hR : RaiseStatement s K)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : Odd ℓ) :
    OptCond s K (bet2 (pureS (strat2C s K))) (call2 (pureS (strat2C s K))) ℓ :=
  ((explicit2 hW).conds hs (by norm_num) (wt2 hR.2.2.2.2.1.strat2)).faced ℓ h1 h2
    (by have := Nat.odd_iff.1 h3; omega)

end theorems

/-! ## The conditions with probabilities given that the bet is reached -/

/-- The conditions `OptCond` with the probabilities in (a) and (b) taken given that the player
reaches the `ℓ`th bet, which happens with the probability `bet (ℓ - 1) y` with the hand `y`. -/
structure OptCondGiven (s : ℕ → ℝ) (K : ℕ) (bet call : ℕ → ℝ → ℝ) (ℓ : ℕ) : Prop where
  /-- (a) the player who reaches the `ℓ`th bet makes the next one with almost every hand above
  `t_{ℓ+1}` -/
  bets : ∀ᵐ y : ℝ, t s K (ℓ + 1) < y → y < 1 → bet (ℓ + 1) y = bet (ℓ - 1) y
  /-- (a) and calls with almost every hand in `(t_ℓ, t_{ℓ+1})` -/
  calls : ∀ᵐ y : ℝ, t s K ℓ < y → y < t s K (ℓ + 1) → call ℓ y = bet (ℓ - 1) y
  /-- (b) the player calls with almost no hand below `t_{ℓ-1}` -/
  no_call : ∀ᵐ y : ℝ, 0 < y → y < t s K (ℓ - 1) → call ℓ y = 0
  /-- (b) the integral from `z` to `t_ℓ` of the probability of a call is at least
  `s_{ℓ-1} (t_ℓ - z) / s_ℓ`, for `t_{ℓ-1} ≤ z ≤ t_ℓ` -/
  call_ge : ∀ z, t s K (ℓ - 1) ≤ z → z ≤ t s K ℓ →
    s (ℓ - 1) / s ℓ * (t s K ℓ - z) ≤ ∫ y in z..t s K ℓ, call ℓ y / bet (ℓ - 1) y
  /-- (b) with equality for `z = t_{ℓ-1}` -/
  call_eq : ∫ y in t s K (ℓ - 1)..t s K ℓ, call ℓ y / bet (ℓ - 1) y =
    s (ℓ - 1) / s ℓ * (t s K ℓ - t s K (ℓ - 1))
  /-- (c) the hands below `t_ℓ` with which the player makes the `(ℓ+1)`th bet have the total measure
  `β_{ℓ+1}` -/
  bluffs : ∫ y in (0 : ℝ)..t s K ℓ, bet (ℓ + 1) y = β s K (ℓ + 1)

section given

open AllOptAux

variable {K : ℕ} {s : ℕ → ℝ}

/-- If almost all hands above `t_{ℓ-1}` reach the `ℓ`th bet, the two forms of the conditions
agree. -/
private lemma optCond_iff_given (hs : Stakes K s) {bet call : ℕ → ℝ → ℝ} {ℓ : ℕ} (h2 : ℓ ≤ K)
    (h : ∀ᵐ y : ℝ, t s K (ℓ - 1) < y → y < 1 → bet (ℓ - 1) y = 1) :
    OptCond s K bet call ℓ ↔ OptCondGiven s K bet call ℓ := by
  have h3 := t_mono hs (i := ℓ - 1) (j := ℓ) (by omega) (by omega)
  have h4 := t_mono hs (i := ℓ) (j := ℓ + 1) (by omega) (by omega)
  have h5 := t_lt_one hs h2
  have h6 := t_le_one hs (ℓ := ℓ + 1) (by omega)
  have hint : ∀ z, t s K (ℓ - 1) ≤ z → z ≤ t s K ℓ →
      ∫ y in z..t s K ℓ, call ℓ y / bet (ℓ - 1) y = ∫ y in z..t s K ℓ, call ℓ y := by
    intro z hz hz1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h] with y hy hyI
    rw [Set.uIoc_of_le hz1] at hyI
    rw [hy (hz.trans_lt hyI.1) (hyI.2.trans_lt h5), div_one]
  constructor
  · intro H
    refine ⟨?_, ?_, H.no_call, fun z hz hz1 => ?_, ?_, H.bluffs⟩
    · filter_upwards [H.bets, h] with y e1 e2 ha hb
      rw [e1 ha hb, e2 (by linarith) hb]
    · filter_upwards [H.calls, h] with y e1 e2 ha hb
      rw [e1 ha hb, e2 (by linarith) (by linarith)]
    · rw [hint z hz hz1]; exact H.call_ge z hz hz1
    · rw [hint _ le_rfl h3]; exact H.call_eq
  · intro H
    refine ⟨?_, ?_, H.no_call, fun z hz hz1 => ?_, ?_, H.bluffs⟩
    · filter_upwards [H.bets, h] with y e1 e2 ha hb
      rw [e1 ha hb, e2 (by linarith) hb]
    · filter_upwards [H.calls, h] with y e1 e2 ha hb
      rw [e1 ha hb, e2 (by linarith) (by linarith)]
    · rw [← hint z hz hz1]; exact H.call_ge z hz hz1
    · rw [← hint _ le_rfl h3]; exact H.call_eq

/-- The theorem for the second player, with probabilities given that the bet is reached. -/
theorem optimal2_iff_given (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s)
    (hR : RaiseStatement s K) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    (∀ ξ, IsStrat ξ → (game K s).payC ξ η ≤ β s K 1) ↔
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Odd ℓ → OptCondGiven s K (bet2 η) (call2 η) ℓ := by
  rw [optimal2_iff hs hG hW hR hη]
  -- every hand reaches the first bet, and almost all hands above `t_{ℓ-1}` the `ℓ`th one
  have h1 : ∀ᵐ y : ℝ, t s K (1 - 1) < y → y < 1 → bet2 η (1 - 1) y = 1 := ae_of_all _ fun y _ _ =>
    (sum_ite_one_iff (hη.2 y).1 (hη.2 y).2 _).2 fun q _ => by
      have := Nat.odd_iff.1 q.2
      omega
  have hreach : ∀ ℓ, 3 ≤ ℓ → OptCond s K (bet2 η) (call2 η) (ℓ - 2) →
      ∀ᵐ y : ℝ, t s K (ℓ - 1) < y → y < 1 → bet2 η (ℓ - 1) y = 1 := by
    intro ℓ hℓ H
    have := H.bets
    rwa [show ℓ - 2 + 1 = ℓ - 1 by omega] at this
  constructor
  · intro H ℓ hℓ hℓK hodd
    have ho := Nat.odd_iff.1 hodd
    refine (optCond_iff_given hs hℓK ?_).1 (H ℓ hℓ hℓK hodd)
    rcases hℓ.lt_or_eq with h | rfl
    · exact hreach ℓ (by omega) (H (ℓ - 2) (by omega) (by omega) (Nat.odd_iff.2 (by omega)))
    · exact h1
  · intro H ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro hℓ hℓK hodd
      have ho := Nat.odd_iff.1 hodd
      refine (optCond_iff_given hs hℓK ?_).2 (H ℓ hℓ hℓK hodd)
      rcases hℓ.lt_or_eq with h | rfl
      · exact hreach ℓ (by omega) (ih (ℓ - 2) (by omega) (by omega) (by omega)
          (Nat.odd_iff.2 (by omega)))
      · exact h1

/-- The theorem for the first player, with probabilities given that the bet is reached. -/
theorem optimal1_iff_given (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s)
    (hR : RaiseStatement s K) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    (∀ η, IsStrat η → β s K 1 ≤ (game K s).payC ξ η) ↔
      (∀ᵐ x : ℝ, 0 < x → x < β s K 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, t s K 1 < x → x < 1 → bet1 ξ 1 x = 1) ∧
      (∀ᵐ x : ℝ, β s K 1 < x → x < t s K 1 → call1 ξ 0 x = 1) ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → Even ℓ → OptCondGiven s K (bet1 ξ) (call1 ξ) ℓ := by
  rw [optimal1_iff hs hG hW hR hξ]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun _ => ?_
  -- almost all hands above `t_{ℓ-1}` reach the `ℓ`th bet
  have hreach : ∀ ℓ, 4 ≤ ℓ → OptCond s K (bet1 ξ) (call1 ξ) (ℓ - 2) →
      ∀ᵐ y : ℝ, t s K (ℓ - 1) < y → y < 1 → bet1 ξ (ℓ - 1) y = 1 := by
    intro ℓ hℓ H
    have := H.bets
    rwa [show ℓ - 2 + 1 = ℓ - 1 by omega] at this
  constructor
  · intro H ℓ hℓ hℓK heven
    have ho := Nat.even_iff.1 heven
    refine (optCond_iff_given hs hℓK ?_).1 (H ℓ hℓ hℓK heven)
    rcases hℓ.lt_or_eq with h | rfl
    · exact hreach ℓ (by omega) (H (ℓ - 2) (by omega) (by omega) (Nat.even_iff.2 (by omega)))
    · exact h1
  · intro H ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro hℓ hℓK heven
      have ho := Nat.even_iff.1 heven
      refine (optCond_iff_given hs hℓK ?_).2 (H ℓ hℓ hℓK heven)
      rcases hℓ.lt_or_eq with h | rfl
      · exact hreach ℓ (by omega) (ih (ℓ - 2) (by omega) (by omega) (by omega)
          (Nat.even_iff.2 (by omega)))
      · exact h1

end given

end VNOpen.Raise
