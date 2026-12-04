import KuhnLean.KNGaps.NewmanContGame

/-!
# Newman's continuous model with whole-number bets: the equilibrium of Theorem `thm:cont`

Continuation of `NewmanContGame`.  The first player's guarantee (`first_guarantee`: `β*` wins at
least `W(β*, γ*)` against every strategy `γ`), the value (`W_star`: `W(β*, γ*) = 1 - u_b`), the
second player's guarantee (`second_guarantee`), and the main theorem `thm_cont`.

The first player's guarantee is the paper's argument from the second player's side: for each bet
`s ≥ 1`, calling `s` with the hand `y` instead of folding changes the first player's winnings by
`h_s(y) = ∫_{act x = s} ((1+s) sgn(x-y) - 1) dx`, which is `≥ 0` for `y ≤ t_s` and `≤ 0` for
`y ≥ t_s` (`(s+2)β_s = s w_s`); so `γ*` minimises each bet's contribution.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open KNGaps.NewmanContNum KNGaps.NewmanContGame
open VNGeneral.Bets (sgn measurable_sgn sgn_cases abs_sgn_le integrable_of_bdd)

noncomputable section

namespace KNGaps.NewmanContEq

variable {b : ℕ∞}

/-- The uniform distribution on `(0, 1]`. -/
abbrev μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

lemma μ_real_univ : μ.real univ = 1 := by simp [μ]

/-- The payoff of the option `s` (`0` = check). -/
def opt (s : ℕ) (g x y : ℝ) : ℝ := if s = 0 then sgn (x - y) else betPay s g x y

/-- The part of the payoff that comes from the hands `x` with the action `s`. -/
def Fs (b : ℕ∞) (γ : ℕ → ℝ → ℝ) (s : ℕ) (x y : ℝ) : ℝ := if act b x = s then opt s (γ s y) x y else 0

/-- Its integral over the second player's hand. -/
def G (b : ℕ∞) (γ : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ) : ℝ := ∫ y, Fs b γ s x y ∂μ

lemma abs_opt_le (s : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (x y : ℝ) : |opt s g x y| ≤ s + 2 := by
  unfold opt; split_ifs
  · have := abs_sgn_le (x - y); have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
  · exact abs_betPay_le s hg0 hg1 x y

lemma abs_Fs_le {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) (x y : ℝ) : |Fs b γ s x y| ≤ s + 2 := by
  unfold Fs; split_ifs
  · exact abs_opt_le s ((hγ s).2 y).1 ((hγ s).2 y).2 x y
  · simp; positivity

lemma measurable_Fs (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) :
    Measurable (Function.uncurry (Fs b γ s)) := by
  show Measurable fun q : ℝ × ℝ => if act b q.1 = s then opt s (γ s q.2) q.1 q.2 else 0
  have hset : MeasurableSet {q : ℝ × ℝ | act b q.1 = s} :=
    ((measurable_act hb).comp measurable_fst) (measurableSet_singleton s)
  refine Measurable.ite hset ?_ measurable_const
  by_cases h : s = 0
  · simp only [opt, h, if_true]; exact measurable_sgn_sub
  · simp only [opt, h, if_false, betPay]
    have hg : Measurable fun q : ℝ × ℝ => γ s q.2 := (hγ s).1.comp measurable_snd
    exact (measurable_const.sub hg).add (hg.mul (measurable_const.mul measurable_sgn_sub))

lemma integrable_Fs (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) :
    Integrable (Function.uncurry (Fs b γ s)) (μ.prod μ) :=
  integrable_of_bdd (measurable_Fs hb hγ s) _ fun q => abs_Fs_le hγ s q.1 q.2

lemma integrable_Fs_right (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) (x : ℝ) :
    Integrable (fun y => Fs b γ s x y) μ :=
  integrable_of_bdd ((measurable_Fs hb hγ s).comp measurable_prodMk_left) _ fun y => abs_Fs_le hγ s x y

lemma integrable_G (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) : Integrable (G b γ s) μ :=
  (integrable_Fs hb hγ s).integral_prod_left

lemma payoff_bStar (γ : ℕ → ℝ → ℝ) (x y : ℝ) :
    payoff (bStar b) γ x y = opt (act b x) (γ (act b x) y) x y := by
  unfold payoff
  rw [tsum_bStar, tsum_bStar_mul b x (fun s => betPay s (γ s y) x y)]
  unfold opt; split_ifs <;> ring

/-- The bound on the hands with the action `s`. -/
def Bnd (b : ℕ∞) (s : ℕ) : ℝ := ((s : ℝ) + 2) * (bet b s + w b s) + (if s = 0 then 2 else 0)

lemma summable_Bnd (hb : 1 ≤ b) : Summable (Bnd b) := by
  have h1 := (summable_bet_mul hb).add (summable_w_mul hb)
  have h2 : Summable fun s : ℕ => (if s = 0 then (2 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun s hs => by
      simp only [Finset.mem_singleton] at hs; simp [hs]
  refine (h1.add h2).congr fun s => ?_
  simp only [Bnd]; ring

lemma measureReal_act (hb : 1 ≤ b) (s : ℕ) :
    ((s : ℝ) + 2) * μ.real (act b ⁻¹' {s}) ≤ Bnd b s := by
  have hm : MeasurableSet (act b ⁻¹' {s}) := measurable_act hb (measurableSet_singleton s)
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    have : μ.real (act b ⁻¹' {0}) ≤ 1 := by
      rw [← μ_real_univ]; exact measureReal_mono (subset_univ _)
    have hB : Bnd b 0 = 2 := by simp [Bnd, bet_zero, w_zero]
    rw [hB]; simp only [Nat.cast_zero, zero_add]; linarith
  · rw [measureReal_restrict_apply hm]
    have h1 : volume.real (act b ⁻¹' {s} ∩ Ioc 0 1) ≤ bet b s + w b s := by
      rw [act_preimage hb h]
      refine (measureReal_mono inter_subset_left (by
        exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
          ⟨measure_Ioc_lt_top, measure_Ioc_lt_top⟩) |>.ne)).trans ?_
      refine (measureReal_union_le _ _).trans ?_
      rw [Real.volume_real_Ioc_of_le (p_mono b (Nat.sub_le s 1)),
        Real.volume_real_Ioc_of_le (v_mono b (Nat.sub_le s 1)), p_sub_p h, v_sub_v]
    have : ((s : ℝ) + 2) * volume.real (act b ⁻¹' {s} ∩ Ioc 0 1) ≤ ((s : ℝ) + 2) * (bet b s + w b s) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Bnd, if_neg (by omega), add_zero]
    exact this

lemma norm_G_le (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) (x : ℝ) :
    ‖G b γ s x‖ ≤ ((s : ℝ) + 2) * (act b ⁻¹' {s}).indicator 1 x := by
  by_cases h : act b x = s
  · have hx : x ∈ act b ⁻¹' {s} := h
    rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    calc ‖G b γ s x‖ ≤ ((s : ℝ) + 2) * μ.real univ :=
          norm_integral_le_of_norm_le_const (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs]; exact abs_Fs_le hγ s x y)
      _ = (s : ℝ) + 2 := by rw [μ_real_univ, mul_one]
  · have hx : x ∉ act b ⁻¹' {s} := h
    rw [indicator_of_notMem hx]
    simp [G, Fs, h]

lemma integral_norm_G_le (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) :
    ∫ x, ‖G b γ s x‖ ∂μ ≤ Bnd b s := by
  have hm : MeasurableSet (act b ⁻¹' {s}) := measurable_act hb (measurableSet_singleton s)
  calc ∫ x, ‖G b γ s x‖ ∂μ ≤ ∫ x, ((s : ℝ) + 2) * (act b ⁻¹' {s}).indicator 1 x ∂μ :=
        integral_mono (integrable_G hb hγ s).norm
          (((integrable_const (1 : ℝ)).indicator hm).const_mul _) (norm_G_le hb hγ s)
    _ = ((s : ℝ) + 2) * μ.real (act b ⁻¹' {s}) := by
        rw [MeasureTheory.integral_const_mul, integral_indicator_one hm]
    _ ≤ Bnd b s := measureReal_act hb s

lemma summable_term (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) :
    Summable fun s => ∫ x, G b γ s x ∂μ :=
  Summable.of_norm_bounded (g := Bnd b) (summable_Bnd hb) fun s =>
    (MeasureTheory.norm_integral_le_integral_norm _).trans (integral_norm_G_le hb hγ s)

/-- `W(β*, γ) = ∑_s ∫∫_{act x = s} payoff`. -/
lemma W_bStar_eq (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) :
    W (bStar b) γ = ∑' s, ∫ x, G b γ s x ∂μ := by
  unfold W
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hin : ∀ x, ∫ y in (0 : ℝ)..1, payoff (bStar b) γ x y = ∑' s, G b γ s x := fun x => by
    rw [intervalIntegral.integral_of_le zero_le_one, tsum_eq_single (act b x)]
    · unfold G
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [payoff_bStar, Fs, if_true]
    · intro s hs; simp [G, Fs, Ne.symm hs]
  simp_rw [hin]
  rw [← integral_tsum_of_summable_integral_norm (integrable_G hb hγ)]
  exact Summable.of_nonneg_of_le (fun s => integral_nonneg fun x => norm_nonneg _)
    (integral_norm_G_le hb hγ) (summable_Bnd hb)

/-! ### Integrals over the hands with the action `s ≥ 1` -/

lemma piece1_sub (hb : 1 ≤ b) (s : ℕ) : Ioc (p b (s - 1)) (p b s) ⊆ Ioc 0 1 := fun x hx =>
  ⟨lt_of_le_of_lt (p_nonneg b _) hx.1, hx.2.trans ((p_le_aa hb s).trans (by unfold aa; linarith [u_pos b]))⟩

lemma piece2_sub (hb : 1 ≤ b) (s : ℕ) : Ioc (v b (s - 1)) (v b s) ⊆ Ioc 0 1 := fun x hx =>
  ⟨lt_of_le_of_lt (by have := cc_le_v hb (s - 1); unfold cc at this; linarith [u_le b]) hx.1,
    hx.2.trans (v_le_one b s)⟩

lemma integral_piece {lo hi : ℝ} (hsub : Ioc lo hi ⊆ Ioc 0 1) (hle : lo ≤ hi) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume lo hi) :
    Integrable ((Ioc lo hi).indicator f) μ ∧ ∫ x, (Ioc lo hi).indicator f x ∂μ = ∫ x in lo..hi, f x := by
  have hr : (volume.restrict (Ioc (0 : ℝ) 1)).restrict (Ioc lo hi) = volume.restrict (Ioc lo hi) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub]
  have hon : IntegrableOn f (Ioc lo hi) μ := by
    rw [IntegrableOn, hr]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hf
  refine ⟨hon.integrable_indicator measurableSet_Ioc, ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, hr, intervalIntegral.integral_of_le hle]

/-- The integral over the hands with the action `s ≥ 1` is the sum of the integrals over the
bluffing interval and the value interval. -/
lemma integral_act (hb : 1 ≤ b) {s : ℕ} (hs : 1 ≤ s) {f : ℝ → ℝ}
    (hf : ∀ lo hi, IntervalIntegrable f volume lo hi) :
    ∫ x, (if act b x = s then f x else 0) ∂μ =
      (∫ x in p b (s - 1)..p b s, f x) + ∫ x in v b (s - 1)..v b s, f x := by
  set I1 := Ioc (p b (s - 1)) (p b s)
  set I2 := Ioc (v b (s - 1)) (v b s)
  have hdis : ∀ x, x ∈ I1 → x ∉ I2 := fun x h1 h2 => by
    have := cc_le_v hb (s - 1)
    linarith [h1.2, h2.1, p_le_aa hb s, aa_lt_cc b]
  have hpt : ∀ x, (if act b x = s then f x else 0) = I1.indicator f x + I2.indicator f x := fun x => by
    have hiff : act b x = s ↔ x ∈ I1 ∪ I2 := by
      rw [← act_preimage hb hs]; rfl
    by_cases h1 : x ∈ I1
    · rw [if_pos (hiff.2 (Or.inl h1)), indicator_of_mem h1, indicator_of_notMem (hdis x h1), add_zero]
    · by_cases h2 : x ∈ I2
      · rw [if_pos (hiff.2 (Or.inr h2)), indicator_of_mem h2, indicator_of_notMem h1, zero_add]
      · rw [if_neg (fun h => by rcases hiff.1 h with h | h <;> contradiction),
          indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  obtain ⟨i1, e1⟩ := integral_piece (piece1_sub hb s) (p_mono b (Nat.sub_le s 1)) (hf _ _)
  obtain ⟨i2, e2⟩ := integral_piece (piece2_sub hb s) (v_mono b (Nat.sub_le s 1)) (hf _ _)
  simp_rw [hpt]
  rw [integral_add i1 i2, e1, e2]

/-! ### The first player's guarantee -/

/-- `∫_lo^hi ((1+s) sgn(x-y) - 1) dx`. -/
def kint (s : ℕ) (lo hi y : ℝ) : ℝ := (1 + s) * (|hi - y| - |lo - y|) - (hi - lo)

lemma integral_k (s : ℕ) (lo hi y : ℝ) :
    ∫ x in lo..hi, ((1 + (s : ℝ)) * sgn (x - y) - 1) = kint s lo hi y := by
  have hi1 : IntervalIntegrable (fun x => (1 + (s : ℝ)) * sgn (x - y)) volume lo hi :=
    (ii_of_bdd (measurable_sgn.comp (measurable_id.sub measurable_const)) 1
      (fun x => abs_sgn_le _) lo hi).const_mul _
  rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_sgn_sub, intervalIntegral.integral_const, kint]
  simp

/-- The sign of `h_s`. -/
lemma kint_sign {s : ℕ} {P0 P1 V0 V1 t y : ℝ} (hP : P0 ≤ P1) (hV : V0 ≤ V1) (h1 : P1 ≤ t)
    (h2 : t ≤ V0) (hrel : ((s : ℝ) + 2) * (P1 - P0) = s * (V1 - V0)) :
    (y ≤ t → 0 ≤ kint s P0 P1 y + kint s V0 V1 y) ∧ (t ≤ y → kint s P0 P1 y + kint s V0 V1 y ≤ 0) := by
  have hs : (0 : ℝ) ≤ 1 + s := by positivity
  unfold kint
  constructor
  · intro hy
    rw [abs_of_nonneg (by linarith : 0 ≤ V1 - y), abs_of_nonneg (by linarith : 0 ≤ V0 - y)]
    have ha : -(P1 - P0) ≤ |P1 - y| - |P0 - y| := by
      have := abs_sub_abs_le_abs_sub (P0 - y) (P1 - y)
      have e : |(P0 - y) - (P1 - y)| = P1 - P0 := by
        rw [show (P0 - y) - (P1 - y) = -(P1 - P0) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left ha hs
    nlinarith
  · intro hy
    rw [abs_of_nonpos (by linarith : P1 - y ≤ 0), abs_of_nonpos (by linarith : P0 - y ≤ 0)]
    have ha : |V1 - y| - |V0 - y| ≤ V1 - V0 := by
      have := abs_sub_abs_le_abs_sub (V1 - y) (V0 - y)
      have e : |(V1 - y) - (V0 - y)| = V1 - V0 := by
        rw [show (V1 - y) - (V0 - y) = V1 - V0 by ring, abs_of_nonneg (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left ha hs
    nlinarith

/-- For each bet, `γ*` gives the first player no more than any `γ`. -/
lemma term_ge (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) (s : ℕ) :
    ∫ x, G b (gStar b) s x ∂μ ≤ ∫ x, G b γ s x ∂μ := by
  rcases Nat.eq_zero_or_pos s with h0 | hs
  · subst h0; exact le_of_eq (by simp [G, Fs, opt])
  have hs0 : s ≠ 0 := by omega
  let k : ℝ → ℝ → ℝ := fun x y => (1 + (s : ℝ)) * sgn (x - y) - 1
  let D : ℝ → ℝ → ℝ := fun x y => if act b x = s then (γ s y - gStar b s y) * k x y else 0
  have hD : ∀ x, G b γ s x - G b (gStar b) s x = ∫ y, D x y ∂μ := fun x => by
    unfold G
    rw [← integral_sub (integrable_Fs_right hb hγ s x) (integrable_Fs_right hb (isStrat2_gStar b) s x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Fs, opt, hs0, if_false, betPay, D, k]
    split_ifs <;> ring
  have hDm : Measurable (Function.uncurry D) := by
    show Measurable fun q : ℝ × ℝ => if act b q.1 = s then (γ s q.2 - gStar b s q.2) * k q.1 q.2 else 0
    refine Measurable.ite (((measurable_act hb).comp measurable_fst) (measurableSet_singleton s)) ?_
      measurable_const
    have hg : Measurable fun q : ℝ × ℝ => γ s q.2 := (hγ s).1.comp measurable_snd
    have hg' : Measurable fun q : ℝ × ℝ => gStar b s q.2 := (measurable_gStar b s).comp measurable_snd
    simp only [k]
    exact (hg.sub hg').mul ((measurable_const.mul measurable_sgn_sub).sub measurable_const)
  have hDb : ∀ q : ℝ × ℝ, |Function.uncurry D q| ≤ (s : ℝ) + 2 := fun q => by
    simp only [Function.uncurry, D, k]
    split_ifs
    · have h1 := (hγ s).2 q.2
      have h2 := gStar_mem b s q.2
      have h3 := abs_sgn_le (q.1 - q.2)
      rw [abs_mul]
      have hk : |(1 + (s : ℝ)) * sgn (q.1 - q.2) - 1| ≤ s + 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + s), abs_one]
        nlinarith
      have hg : |γ s q.2 - gStar b s q.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |γ s q.2 - gStar b s q.2| * |(1 + (s : ℝ)) * sgn (q.1 - q.2) - 1|
          ≤ 1 * ((s : ℝ) + 2) := mul_le_mul hg hk (abs_nonneg _) zero_le_one
        _ = (s : ℝ) + 2 := one_mul _
    · simp; positivity
  have hDi : Integrable (Function.uncurry D) (μ.prod μ) := integrable_of_bdd hDm _ hDb
  -- `h_s(y)`
  let hh : ℝ → ℝ := fun y => ∫ x, (if act b x = s then k x y else 0) ∂μ
  have hhy : ∀ y, ∫ x, D x y ∂μ = (γ s y - gStar b s y) * hh y := fun y => by
    simp only [hh, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [D]; split_ifs <;> ring
  have hhval : ∀ y, hh y = kint s (p b (s - 1)) (p b s) y + kint s (v b (s - 1)) (v b s) y := fun y => by
    simp only [hh]
    rw [integral_act hb hs (f := fun x => k x y) (fun lo hi =>
      (ii_of_bdd (measurable_sgn.comp (measurable_id.sub measurable_const)) 1
        (fun x => abs_sgn_le _) lo hi |>.const_mul _).sub intervalIntegrable_const)]
    simp only [k]
    rw [integral_k, integral_k]
  have hsub : ∫ x, G b γ s x ∂μ - ∫ x, G b (gStar b) s x ∂μ = ∫ y, (γ s y - gStar b s y) * hh y ∂μ := by
    rw [← integral_sub (integrable_G hb hγ s) (integrable_G hb (isStrat2_gStar b) s)]
    simp_rw [hD]
    rw [integral_integral_swap hDi]
    simp_rw [hhy]
  have hnn : 0 ≤ ∫ y, (γ s y - gStar b s y) * hh y ∂μ := by
    refine integral_nonneg fun y => ?_
    rw [hhval]
    have hrel : ((s : ℝ) + 2) * (p b s - p b (s - 1)) = s * (v b s - v b (s - 1)) := by
      rw [p_sub_p hs, v_sub_v, bet_mul]
    have hsg := kint_sign (y := y) (p_mono b (Nat.sub_le s 1)) (v_mono b (Nat.sub_le s 1))
      ((p_le_aa hb s).trans (aa_lt_tt b hs).le) (tt_le_v b hs) hrel
    have h1 := (hγ s).2 y
    unfold gStar
    split_ifs with ht
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hsg.2 ht.le)
    · exact mul_nonneg (by linarith) (hsg.1 (not_lt.1 ht))
  linarith

/-- **The first player's guarantee**: against every strategy of the second player, `β*` wins at
least `W(β*, γ*)`. -/
theorem first_guarantee (hb : 1 ≤ b) {γ : ℕ → ℝ → ℝ} (hγ : IsStrat2 γ) :
    W (bStar b) (gStar b) ≤ W (bStar b) γ := by
  rw [W_bStar_eq hb (isStrat2_gStar b), W_bStar_eq hb hγ]
  exact Summable.tsum_le_tsum (term_ge hb hγ) (summable_term hb (isStrat2_gStar b)) (summable_term hb hγ)

/-! ### The value -/

lemma integral_lin (α β c d : ℝ) : ∫ x in α..β, (c * x + d) = c / 2 * (β ^ 2 - α ^ 2) + d * (β - α) := by
  have hi : IntervalIntegrable (fun x : ℝ => c * x) volume α β :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp; ring

lemma G_gStar (hb : 1 ≤ b) (s : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    G b (gStar b) s x = if act b x = s then (if s = 0 then 2 * x - 1 else Pstar b s x) else 0 := by
  unfold G
  by_cases h : act b x = s
  · simp only [Fs, h, if_true]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases h0 : s = 0
    · simp only [opt, h0, if_true]; exact integral_check hx.1.le hx.2
    · simp only [opt, h0, if_false]; exact integral_betPay_gStar b s hx.1.le hx.2
  · simp [Fs, h]

lemma Pstar_cont (b : ℕ∞) (s : ℕ) : Continuous (Pstar b s) := by unfold Pstar; fun_prop

/-- What the hands with the action `s` win against `γ*`. -/
theorem term_gStar (hb : 1 ≤ b) (s : ℕ) :
    ∫ x, G b (gStar b) s x ∂μ = T b s + (if s = 0 then (cc b - aa b) * (cc b + aa b - 1) else 0) := by
  have hcongr : ∫ x, G b (gStar b) s x ∂μ =
      ∫ x, (if act b x = s then (if s = 0 then 2 * x - 1 else Pstar b s x) else 0) ∂μ :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => G_gStar hb s hx)
  rw [hcongr]
  rcases Nat.eq_zero_or_pos s with h0 | hs
  · -- the checking hands: `(a, c]` up to a null set
    subst h0
    simp only [if_true, T, bet_zero, w_zero, Nat.cast_zero, zero_add, one_mul]
    have hae : (fun x => if act b x = 0 then 2 * x - 1 else 0) =ᵐ[μ]
        (Ioc (aa b) (cc b)).indicator (fun x => 2 * x - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne (aa b)),
        ae_restrict_of_ae (ae_ne 1)] with x hx ha h1
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
      by_cases h : act b x = 0
      · obtain ⟨h1, h2⟩ := act_zero_mem hb hx' h
        rw [if_pos h, indicator_of_mem (show x ∈ Ioc (aa b) (cc b) from
          ⟨lt_of_le_of_ne h1 (Ne.symm ha), h2⟩)]
      · rw [if_neg h, indicator_of_notMem (fun hm => h (act_eq_zero_of_check hb hm))]
    have hsub : Ioc (aa b) (cc b) ⊆ Ioc 0 1 := fun x hx =>
      ⟨(aa_pos b).trans hx.1, hx.2.trans (cc_lt_one b).le⟩
    rw [integral_congr_ae hae, (integral_piece hsub (aa_lt_cc b).le
      (Continuous.intervalIntegrable (by fun_prop) _ _)).2]
    have := integral_lin (aa b) (cc b) 2 (-1)
    simp only [show ∀ x : ℝ, 2 * x - 1 = 2 * x + -1 from fun x => by ring]
    rw [this]; simp; ring
  · have hs0 : s ≠ 0 := by omega
    simp only [hs0, if_false, add_zero]
    rw [integral_act hb hs (fun lo hi => (Pstar_cont b s).intervalIntegrable lo hi)]
    -- bluffs: `Pstar = 1 - 2u`
    have h1 : ∫ x in p b (s - 1)..p b s, Pstar b s x = (p b s - p b (s - 1)) * (1 - 2 * u b) := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1 - 2 * u b) fun x hx => ?_]
      · simp; ring
      rw [uIcc_of_le (p_mono b (Nat.sub_le s 1))] at hx
      rw [Pstar_eq]; exact max_eq_left (L_le_bluff b s (hx.2.trans (p_le_aa hb s)))
    -- value bets: `Pstar = L_s`
    have h2 : ∫ x in v b (s - 1)..v b s, Pstar b s x = ∫ x in v b (s - 1)..v b s, L b s x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (v_mono b (Nat.sub_le s 1))] at hx
      rw [Pstar_eq]; refine max_eq_right ?_
      rw [← L_tt b s]; exact L_mono b s ((tt_le_v b hs).trans hx.1)
    have h3 : ∫ x in v b (s - 1)..v b s, L b s x =
        2 * (1 + s) / 2 * (v b s ^ 2 - v b (s - 1) ^ 2) + (-(1 + s) - s * tt b s) * (v b s - v b (s - 1)) := by
      rw [← integral_lin]; congr 1; funext x; unfold L; ring
    rw [h1, h2, h3, p_sub_p hs]
    unfold T bet v w tt
    field_simp
    ring

/-- **The value**: `W(β*, γ*) = 1 - u_b`. -/
theorem W_star (hb : 1 ≤ b) : W (bStar b) (gStar b) = 1 - u b := by
  rw [W_bStar_eq hb (isStrat2_gStar b)]
  simp_rw [term_gStar hb]
  have h := (hasSum_T hb).add (hasSum_ite_eq 0 ((cc b - aa b) * (cc b + aa b - 1)))
  rw [h.tsum_eq, value_identity]

/-! ### The second player's guarantee -/

lemma summable_β {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) (x : ℝ) : Summable fun s => β s x := by
  obtain ⟨-, hnn, hzero, hsum, -⟩ := hβ
  have hβ0 : β 0 x = 0 := hzero 0 x (fun h => by have := h.1; omega)
  refine Summable.of_nonneg_of_le (fun s => hnn s x) (fun s => ?_) (hsum x)
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h; simp [hβ0]
  · have : (1 : ℝ) ≤ s := by exact_mod_cast h
    nlinarith [hnn s x]

/-- **The second player's guarantee**: against every strategy of the first player, `γ*` concedes
at most `1 - u_b`.  (If the first player's winnings are not integrable, which can happen only with
unbounded bets, the Lean integral is `0 ≤ 1 - u_b`.) -/
theorem second_guarantee (hb : 1 ≤ b) {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 b β) :
    W β (gStar b) ≤ 1 - u b := by
  have hval : ∫ x in (0 : ℝ)..1, Mfun b x = 1 - u b := by rw [← W_bStar_gStar_eq hb, W_star hb]
  by_cases hI : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, payoff β (gStar b) x y) volume 0 1
  · rw [W, ← hval]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hI (ii_Mfun hb) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne 0),
      ae_restrict_of_ae (ae_ne 1)] with x hx h0 h1
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
    rw [inner_eq b hβ hx.1 hx.2]
    obtain ⟨hc, hbet⟩ := best_reply_pt hb hx'
    have hβs := summable_β hβ x
    obtain ⟨-, hnn, hzero, hsum, hT⟩ := hβ
    set M := Mfun b x
    have hs1 : Summable fun s => β s x * Pstar b s x := by
      have hB : Summable fun s : ℕ => (2 * (s : ℝ) + 2) * β s x := by
        refine ((hsum x).mul_left 2 |>.add (hβs.mul_left 2)).congr fun s => by ring
      refine Summable.of_norm_bounded (g := fun s : ℕ => (2 * (s : ℝ) + 2) * β s x) hB fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn s x), mul_comm]
      exact mul_le_mul_of_nonneg_right (Pstar_le b s hx.1 hx.2) (hnn s x)
    have hle : ∑' s, β s x * Pstar b s x ≤ ∑' s, β s x * M := by
      refine Summable.tsum_le_tsum (fun s => ?_) hs1 (hβs.mul_right M)
      by_cases ha : Allowed b s
      · exact mul_le_mul_of_nonneg_left (hbet s ha) (hnn s x)
      · rw [hzero s x ha]; simp
    rw [tsum_mul_right] at hle
    have h1T : 0 ≤ 1 - ∑' s, β s x := by linarith [hT x]
    have := mul_le_mul_of_nonneg_left hc h1T
    linarith
  · rw [W, intervalIntegral.integral_undef hI]
    linarith [u_le b]

/-! ### Theorem `thm:cont` -/

/-- **Theorem `thm:cont`** (equilibrium and value).  For every bet limit `b ∈ {1, 2, …} ∪ {∞}`
(`1 ≤ b : ℕ∞`), the strategies `β*` (check on `(a, c]`, bet `s` on `(v_{s-1}, v_s]`, bluff with
`s` on an interval of length `β_s` in `(0, a]`) and `γ*` (call `s` iff `y > t_s`) are strategies,
`β*` guarantees the first player at least `1 - u_b` against every strategy of the second player,
`γ*` holds the first player to at most `1 - u_b` against every strategy of the first player, and `W(β*, γ*) = 1 - u_b`:
an equilibrium, and the value is `V_b = a_b = 1 - u_b`. -/
theorem thm_cont (hb : 1 ≤ b) :
    IsStrat1 b (bStar b) ∧ IsStrat2 (gStar b) ∧ W (bStar b) (gStar b) = 1 - u b ∧
      (∀ γ, IsStrat2 γ → 1 - u b ≤ W (bStar b) γ) ∧
      (∀ β, IsStrat1 b β → W β (gStar b) ≤ 1 - u b) :=
  ⟨isStrat1_bStar hb, isStrat2_gStar b, W_star hb,
    fun _ hγ => (W_star hb).symm.le.trans (first_guarantee hb hγ),
    fun _ hβ => second_guarantee hb hβ⟩

end KNGaps.NewmanContEq
