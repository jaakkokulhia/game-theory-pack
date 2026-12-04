import KuhnLean.VNOpen.BC

/-!
# The remark after Proposition `oq:prop:bc`: other bets and raises

The paper remarks after the proposition that the same form of strategies gives an equilibrium, with
value equal to the frequency of bluffs, for the bets `1` and `3` with raises of the same size, where
the value is `26659/251284`, and for the bets `1/2` and `2`, where it is `1259/12234`, and that for
raises of the size of the pot it fails.

* `bets_one_three`, `bets_half_two`: the two equilibria.
* `not_isEqC`: if the stake `r₁` after a raise of the smaller bet exceeds the stake `s₂` after the
  larger bet, no strategies of this form are an equilibrium; `pot_fails`: in particular none are
  with raises of the size of the pot for bets `b₁ < b₂ < 2 + 3 b₁`, such as `1` and `2`, `1` and
  `3`, `1/2` and `2`.
* `pot_one_five`: for the bets `1` and `5` with raises of the size of the pot the same form does
  give an equilibrium, with value `2288/24779`, the frequency of bluffs.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.BC

/-! ## The bets `1` and `3`, and `1/2` and `2` -/

/-- Cut points for the bets `1` and `3` with raises by the amount of the bet. -/
def cuts13 : Cuts where
  A := 5525 / 125642
  B := 26659 / 251284
  C := 192119 / 251284
  D := 198749 / 251284
  E := 20479 / 22844
  F := 5281 / 5711
  D₁ := 50767 / 125642
  E₁ := 109389 / 251284
  F₁ := 212009 / 251284
  D₂ := 80717 / 125642
  E₂ := 82007 / 125642
  F₂ := 5496 / 5711

lemma solves_cuts13 : cuts13.Solves (1 + 1) (1 + 2 * 1) (1 + 3) (1 + 2 * 3) := by
  constructor <;> norm_num [cuts13]

/-- The bets `1` and `3`: an equilibrium of the same form, whose value `26659/251284 ≈ 0.10609` is
the first player's frequency of bluffs. -/
theorem bets_one_three :
    (sizeGame 1 3).IsEqC (pureS (first cuts13)) (pureS (second cuts13)) ∧
    (sizeGame 1 3).payC (pureS (first cuts13)) (pureS (second cuts13)) = 26659 / 251284 ∧
    volume (bluffs (first cuts13)) = ENNReal.ofReal (26659 / 251284) ∧
    |(26659 / 251284 : ℝ) - 0.10609| < 0.000005 :=
  ⟨isEqC solves_cuts13, payC_eq_B solves_cuts13, volume_bluffs solves_cuts13, by
    rw [abs_lt]; constructor <;> norm_num⟩

/-- Cut points for the bets `1/2` and `2` with raises by the amount of the bet. -/
def cutsHalf2 : Cuts where
  A := 259 / 12234
  B := 1259 / 12234
  C := 8939 / 12234
  D := 4562 / 6117
  E := 5117 / 6117
  F := 1789 / 2039
  D₁ := 1727 / 6117
  E₁ := 1273 / 4078
  F₁ := 9679 / 12234
  D₂ := 13493 / 24468
  E₂ := 3467 / 6117
  F₂ := 1914 / 2039

lemma solves_cutsHalf2 : cutsHalf2.Solves (1 + 1 / 2) (1 + 2 * (1 / 2)) (1 + 2) (1 + 2 * 2) := by
  constructor <;> norm_num [cutsHalf2]

/-- The bets `1/2` and `2`: an equilibrium of the same form, whose value `1259/12234 ≈ 0.10291` is
the first player's frequency of bluffs. -/
theorem bets_half_two :
    (sizeGame (1 / 2) 2).IsEqC (pureS (first cutsHalf2)) (pureS (second cutsHalf2)) ∧
    (sizeGame (1 / 2) 2).payC (pureS (first cutsHalf2)) (pureS (second cutsHalf2)) =
      1259 / 12234 ∧
    volume (bluffs (first cutsHalf2)) = ENNReal.ofReal (1259 / 12234) ∧
    |(1259 / 12234 : ℝ) - 0.10291| < 0.000005 :=
  ⟨isEqC solves_cutsHalf2, payC_eq_B solves_cutsHalf2, volume_bluffs solves_cutsHalf2, by
    rw [abs_lt]; constructor <;> norm_num⟩

/-! ## Raises of the size of the pot -/

/-- The game with the bets `b₁` and `b₂` and raises of the size of the pot: after the bet `b` and
the call the pot is `2 + 2 b`, and the raise by this amount gives the stake `3 + 3 b`. -/
def potGame (b₁ b₂ : ℝ) : HandGame Plan1 Plan2 :=
  game (1 + b₁) (3 + 3 * b₁) (1 + b₂) (3 + 3 * b₂)

/-- Cut points for the bets `1` and `5` with raises of the size of the pot. -/
def cutsPot15 : Cuts where
  A := 1148 / 24779
  B := 2288 / 24779
  C := 19739 / 24779
  D := 21461 / 24779
  E := 23183 / 24779
  F := 23981 / 24779
  D₁ := 9785 / 24779
  E₁ := 22027 / 49558
  F₁ := 22322 / 24779
  D₂ := 18353 / 24779
  E₂ := 37105 / 49558
  F₂ := 24380 / 24779

lemma solves_cutsPot15 : cutsPot15.Solves (1 + 1) (3 + 3 * 1) (1 + 5) (3 + 3 * 5) := by
  constructor <;> norm_num [cutsPot15]

/-- The bets `1` and `5` with raises of the size of the pot: an equilibrium of the same form. -/
theorem pot_one_five :
    (potGame 1 5).IsEqC (pureS (first cutsPot15)) (pureS (second cutsPot15)) ∧
    (potGame 1 5).payC (pureS (first cutsPot15)) (pureS (second cutsPot15)) = 2288 / 24779 ∧
    volume (bluffs (first cutsPot15)) = ENNReal.ofReal (2288 / 24779) :=
  ⟨isEqC solves_cutsPot15, payC_eq_B solves_cutsPot15, volume_bluffs solves_cutsPot15⟩

/-- A property of almost every hand holds for some hand in every interval. -/
private lemma exists_between {Q : ℝ → Prop} (h : ∀ᵐ x ∂μ01, Q x) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ x, a < x ∧ x < b ∧ Q x := by
  by_contra hc
  push Not at hc
  have hsub : Set.Ioo a b ⊆ Set.Ioc 0 1 := fun x hx => ⟨lt_of_le_of_lt ha hx.1, hx.2.le.trans hb⟩
  have h' : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), Q x := ae_restrict_of_ae_restrict_of_subset hsub h
  rw [ae_restrict_iff' measurableSet_Ioo] at h'
  have h0 : volume (Set.Ioo a b) = 0 := by
    refine measure_mono_null (fun x hx => ?_) h'
    exact fun hQ => hc x hx.1 hx.2 (hQ hx)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- **Where the form fails.** If the stake `r₁` after a raise of the smaller bet exceeds the stake
`s₂` after the larger bet, no pair of strategies of the form of the proposition in which the first
player bets the smaller amount and calls a raise with some hands, and the larger amount and folds to
a raise with some higher hands, and the second player calls the smaller bet with some hands, is an
equilibrium. The order of the cut points of different players is arbitrary. -/
theorem not_isEqC {s₁ r₁ s₂ r₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h₁ : s₁ < r₁) (h₂ : s₂ < r₁)
    {c : Cuts} (hA : 0 ≤ c.A) (hAB : c.A ≤ c.B) (hBC : c.B ≤ c.C) (hCD : c.C ≤ c.D) (hDE : c.D < c.E)
    (hEF : c.E < c.F) (hF : c.F ≤ 1)
    (hD₁ : 0 ≤ c.D₁) (hDE₁ : c.D₁ ≤ c.E₁) (hEF₁ : c.E₁ < c.F₁) (hF₁ : c.F₁ ≤ 1)
    (hD₂ : 0 ≤ c.D₂) (hDE₂ : c.D₂ ≤ c.E₂) (hEF₂ : c.E₂ ≤ c.F₂) (hF₂ : c.F₂ ≤ 1) :
    ¬ (game s₁ r₁ s₂ r₂).IsEqC (pureS (first c)) (pureS (second c)) := by
  intro h
  have hr₁ : 0 < r₁ := lt_of_le_of_lt hs₁ h₁
  -- the second player does not call the smaller bet with a hand above `E`
  have hFE : c.F₁ ≤ c.E := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy1, hy2, hy⟩ := exists_between h.ae2 (a := max c.E c.E₁) (b := c.F₁)
      (le_max_of_le_left (by linarith)) (max_lt hlt hEF₁) hF₁
    have hyE := (le_max_left c.E c.E₁).trans_lt hy1
    have hyE₁ := (le_max_right c.E c.E₁).trans_lt hy1
    have e : second c y = (.call, react c.D₂ c.E₂ c.F₂ y) := by
      unfold second
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      unfold react
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hy2]
    have := hy (second c y) (by simp [pureS]) (.raise, react c.D₂ c.E₂ c.F₂ y)
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [e, gain2_first hA hAB hBC hCD hDE.le hEF.le hF hyI,
      gain2_first hA hAB hBC hCD hDE.le hEF.le hF hyI] at this
    simp only [betPart, betFold, betStake] at this
    rw [min_eq_right (by linarith : c.A ≤ y), min_eq_right (by linarith : c.D ≤ y),
      min_eq_right (by linarith : c.C ≤ y), min_eq_right (by linarith : c.E ≤ y)] at this
    simp at this
    have := mul_pos (sub_pos.2 h₁) (sub_pos.2 hDE)
    linarith
  -- a hand `x'` above `E` with which the larger bet is best
  obtain ⟨x', hx1, hx2, hx'⟩ := exists_between h.ae1 (a := c.E) (b := c.F) (by linarith) hEF hF
  have e' : first c x' = .bet2fold := by
    unfold first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hx2]
  have g' := hx' .bet2fold (by simp [pureS, e']) .bet1call
  -- a hand `x` below `E`, close to `E`, with which the smaller bet is best
  have hδ : 0 < (r₁ - s₂) / (s₂ + 1) * (x' - c.E) :=
    mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨x, hx3, hx4, hx⟩ := exists_between h.ae1
    (a := max c.D (c.E - (r₁ - s₂) / (s₂ + 1) * (x' - c.E))) (b := c.E)
    (le_max_of_le_left (by linarith)) (max_lt hDE (by linarith)) (by linarith)
  have hxD := (le_max_left _ _).trans_lt hx3
  have hxδ := (le_max_right _ _).trans_lt hx3
  have e : first c x = .bet1call := by
    unfold first
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left hx4]
  have g := hx .bet1call (by simp [pureS, e]) .bet2fold
  have hx'I : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [gain1_bet1call, gain1_bet2fold, (gain1_react hD₁ hDE₁ hEF₁.le hF₁ hx'I).2,
    (gain1_react hD₂ hDE₂ hEF₂ hF₂ hx'I).1] at g'
  rw [gain1_bet1call, gain1_bet2fold, (gain1_react hD₁ hDE₁ hEF₁.le hF₁ hxI).2,
    (gain1_react hD₂ hDE₂ hEF₂ hF₂ hxI).1] at g
  rw [min_eq_right (by linarith : c.F₁ ≤ x'), min_eq_right (by linarith : c.E₁ ≤ x'),
    min_eq_right (by linarith : c.D₁ ≤ x')] at g'
  -- from `x` to `x'` the larger bet gains at most `2 s₂ (x' - x)`
  have k2 : (min x' c.F₂ - min x' c.E₂) - (min x c.F₂ - min x c.E₂) ≤ x' - x := by
    have a1 : min x c.E₂ ≤ min x' c.E₂ := min_le_min_right _ (by linarith)
    have a2 : min x' c.F₂ ≤ min x c.F₂ + (x' - x) := by
      rcases le_total x c.F₂ with k | k
      · rw [min_eq_left k]; linarith [min_le_left x' c.F₂]
      · rw [min_eq_right k]; linarith [min_le_right x' c.F₂]
    linarith
  -- and the smaller bet at least `2 r₁ (x' - E)`
  have k1 : min x c.F₁ - min x c.E₁ ≤ c.F₁ - c.E₁ := by
    rcases le_total x c.E₁ with k | k
    · rw [min_eq_left k, min_eq_left (k.trans hEF₁.le)]; linarith
    · rw [min_eq_right k]; linarith [min_le_right x c.F₁]
  have k3 : min x c.E₁ - min x c.D₁ ≤ c.E₁ - c.D₁ := by
    rcases le_total x c.D₁ with k | k
    · rw [min_eq_left k, min_eq_left (k.trans hDE₁)]; linarith
    · rw [min_eq_right k]; linarith [min_le_right x c.E₁]
  have k4 : x - min x c.F₁ ≤ c.E - c.F₁ := by
    rcases le_total x c.F₁ with k | k
    · rw [min_eq_left k]; linarith
    · rw [min_eq_right k]; linarith
  have m1 := mul_le_mul_of_nonneg_left k1 hs₁
  have m2 := mul_le_mul_of_nonneg_left k2 hs₂
  have m3 := mul_le_mul_of_nonneg_left (add_le_add k3 k4) hr₁.le
  have m4 : s₂ * (x' - x) < r₁ * (x' - c.E) := by
    have a1 : (r₁ - s₂) / (s₂ + 1) * (x' - c.E) * (s₂ + 1) = (r₁ - s₂) * (x' - c.E) := by
      have : s₂ + 1 ≠ 0 := by linarith
      field_simp
    have a2 := mul_le_mul_of_nonneg_left
      (by linarith : c.E - x ≤ (r₁ - s₂) / (s₂ + 1) * (x' - c.E)) hs₂
    linarith
  linarith

/-- Raises of the size of the pot: for bets with `b₂ < 2 + 3 b₁` the form of the proposition does
not give an equilibrium; for example for the bets `1` and `2`, `1` and `3`, and `1/2` and `2`. -/
theorem pot_fails {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : 0 < b₂) (h : b₂ < 2 + 3 * b₁) {c : Cuts}
    (hA : 0 ≤ c.A) (hAB : c.A ≤ c.B) (hBC : c.B ≤ c.C) (hCD : c.C ≤ c.D) (hDE : c.D < c.E)
    (hEF : c.E < c.F) (hF : c.F ≤ 1)
    (hD₁ : 0 ≤ c.D₁) (hDE₁ : c.D₁ ≤ c.E₁) (hEF₁ : c.E₁ < c.F₁) (hF₁ : c.F₁ ≤ 1)
    (hD₂ : 0 ≤ c.D₂) (hDE₂ : c.D₂ ≤ c.E₂) (hEF₂ : c.E₂ ≤ c.F₂) (hF₂ : c.F₂ ≤ 1) :
    ¬ (potGame b₁ b₂).IsEqC (pureS (first c)) (pureS (second c)) :=
  not_isEqC (by linarith) (by linarith) (by linarith) (by linarith) hA hAB hBC hCD hDE hEF hF
    hD₁ hDE₁ hEF₁ hF₁ hD₂ hDE₂ hEF₂ hF₂

end VNOpen.BC
