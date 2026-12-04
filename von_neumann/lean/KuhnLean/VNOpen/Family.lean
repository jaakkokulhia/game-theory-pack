import KuhnLean.VNOpen.HandGame

/-!
# All good strategies of the game with alternating bids

The proposition `oq:prop:family` of the paper *Solutions to twenty-eight problems on von Neumann
poker*, and the remark after its proof on the strategy of the footnote in Section 19.16 of the book.

In the game, with hands uniform on `[0, 1]` and amounts `a > b > 0`, the first player bids high, the
amount `a`, or low, the amount `b`. After a low bid the hands are compared for `b`; after a high bid
the second player either sees, and the hands are compared for `a`, or passes and pays `b`. A
strategy of the second player is a measurable function `σ`, the probability with which the hand `y`
sees a high bid. A strategy is good if it guarantees its player the value of the game.

* `game`, `mix`, `Good2`, `Good`, `IsValue`: the game, the strategies, good strategies, the value.
* `u`, `v`, `rho`, `w`, `footnote`: the cut points, the first player's good strategy, the cut point
  and the strategy of the footnote.
* `family`: `σ` is good if and only if `σ = 0` almost everywhere on `[0, u)`, `σ = 1` almost
  everywhere on `(v, 1]`, and `∫_z^v σ ≥ (b/a) (v - z)` for `u ≤ z ≤ v` with equality for `z = u`.
* `good_footnote`: the pure strategy that sees exactly above `v - (b/a) (v - u)` is good.
* `isValue`, `value_eq`, `equilibrium_value`: the value of the game is
  `b u = (a - b) b² / (a (a + 3 b))`, the payment at the equilibrium of `rho` and `footnote`.
* `good_iff_isEqC`: `σ` is good if and only if it forms an equilibrium with `rho`.
* `good1_iff`: the first player's good strategies are those that agree with `rho` almost everywhere.

The proof of `family` follows the paper. Against `rho`, seeing with the hand `y` instead of passing
changes the first player's expected payment by `2 a (u - R y)`, where `R y` is the measure of the
hands below `y` that bid high (`gain2_rho`). Against `σ`, bidding high instead of low with the hand
`x` gains `H x`, which is continuous (`gain1_true`, `gain1_false`, `continuous_H`).
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.Family

/-! ## Good strategies and the value -/

section general

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- `r` is the value of the game `G`: the first player has a strategy that receives at least `r`
against every strategy of the second player, and the second player has a strategy against which
every strategy of the first player receives at most `r`. -/
def IsValue (G : HandGame P Q) (r : ℝ) : Prop :=
  (∃ ξ, IsStrat ξ ∧ ∀ η, IsStrat η → r ≤ G.payC ξ η) ∧
    ∃ η, IsStrat η ∧ ∀ ξ, IsStrat ξ → G.payC ξ η ≤ r

/-- `η` is a good strategy of the second player: it guarantees the second player the value of the
game. For some number `r`, some strategy of the first player receives at least `r` against every
strategy of the second player, and `η` holds every strategy of the first player to at most `r`. -/
def Good2 (G : HandGame P Q) (η : ℝ → Q → ℝ) : Prop :=
  IsStrat η ∧ ∃ r : ℝ, (∃ ξ, IsStrat ξ ∧ ∀ η', IsStrat η' → r ≤ G.payC ξ η') ∧
    ∀ ξ, IsStrat ξ → G.payC ξ η ≤ r

/-- `ξ` is a good strategy of the first player: for some number `r`, it receives at least `r`
against every strategy of the second player, and some strategy of the second player holds every
strategy of the first player to at most `r`. -/
def Good1 (G : HandGame P Q) (ξ : ℝ → P → ℝ) : Prop :=
  IsStrat ξ ∧ ∃ r : ℝ, (∃ η, IsStrat η ∧ ∀ ξ', IsStrat ξ' → G.payC ξ' η ≤ r) ∧
    ∀ η, IsStrat η → r ≤ G.payC ξ η

/-- A game has at most one value. -/
lemma IsValue.unique {G : HandGame P Q} {r r' : ℝ} (h : IsValue G r) (h' : IsValue G r') :
    r = r' := by
  obtain ⟨⟨ξ, hξ, h1⟩, η, hη, h2⟩ := h
  obtain ⟨⟨ξ', hξ', h1'⟩, η', hη', h2'⟩ := h'
  exact le_antisymm ((h1 η' hη').trans (h2' ξ hξ)) ((h1' η hη).trans (h2 ξ' hξ'))

/-- The second player's good strategies are those that guarantee the value. -/
lemma good2_iff_of_isValue {G : HandGame P Q} {r : ℝ} (h : IsValue G r) {η : ℝ → Q → ℝ} :
    Good2 G η ↔ IsStrat η ∧ ∀ ξ, IsStrat ξ → G.payC ξ η ≤ r := by
  constructor
  · rintro ⟨hη, r', h1, h2⟩
    have hr : IsValue G r' := ⟨h1, η, hη, h2⟩
    rw [h.unique hr]
    exact ⟨hη, h2⟩
  · rintro ⟨hη, h2⟩
    exact ⟨hη, r, h.1, h2⟩

/-- The first player's good strategies are those that guarantee the value. -/
lemma good1_iff_of_isValue {G : HandGame P Q} {r : ℝ} (h : IsValue G r) {ξ : ℝ → P → ℝ} :
    Good1 G ξ ↔ IsStrat ξ ∧ ∀ η, IsStrat η → r ≤ G.payC ξ η := by
  constructor
  · rintro ⟨hξ, r', h1, h2⟩
    have hr : IsValue G r' := ⟨⟨ξ, hξ, h2⟩, h1⟩
    rw [h.unique hr]
    exact ⟨hξ, h2⟩
  · rintro ⟨hξ, h2⟩
    exact ⟨hξ, r, h.2, h2⟩

/-- The payment at an equilibrium is the value. -/
lemma isValue_of_isEqC {G : HandGame P Q} {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (h : G.IsEqC ξ η) :
    IsValue G (G.payC ξ η) :=
  ⟨⟨ξ, h.strat1, h.best2⟩, η, h.strat2, h.best1⟩

/-- **Exchange.** If `(ρ, η₀)` is an equilibrium, then `η` is good if and only if `(ρ, η)` is an
equilibrium. -/
theorem good2_iff_isEqC {G : HandGame P Q} {ρ : ℝ → P → ℝ} {η₀ : ℝ → Q → ℝ} (h0 : G.IsEqC ρ η₀)
    {η : ℝ → Q → ℝ} : Good2 G η ↔ G.IsEqC ρ η := by
  constructor
  · intro h
    obtain ⟨hη, h2⟩ := (good2_iff_of_isValue (isValue_of_isEqC h0)).1 h
    have h3 : G.payC ρ η = G.payC ρ η₀ := le_antisymm (h2 ρ h0.strat1) (h0.best2 η hη)
    exact ⟨h0.strat1, hη, fun ξ hξ => (h2 ξ hξ).trans h3.ge,
      fun η' hη' => h3.le.trans (h0.best2 η' hη')⟩
  · intro h
    exact ⟨h.strat2, _, ⟨ρ, h.strat1, h.best2⟩, h.best1⟩

/-- **Exchange** for the first player. -/
theorem good1_iff_isEqC {G : HandGame P Q} {ρ : ℝ → P → ℝ} {η₀ : ℝ → Q → ℝ} (h0 : G.IsEqC ρ η₀)
    {ξ : ℝ → P → ℝ} : Good1 G ξ ↔ G.IsEqC ξ η₀ := by
  constructor
  · intro h
    obtain ⟨hξ, h2⟩ := (good1_iff_of_isValue (isValue_of_isEqC h0)).1 h
    have h3 : G.payC ξ η₀ = G.payC ρ η₀ := le_antisymm (h0.best1 ξ hξ) (h2 η₀ h0.strat2)
    exact ⟨hξ, h0.strat2, fun ξ' hξ' => (h0.best1 ξ' hξ').trans h3.ge,
      fun η' hη' => h3.le.trans (h2 η' hη')⟩
  · intro h
    exact ⟨h.strat1, _, ⟨η₀, h.strat2, h.best1⟩, h.best2⟩

/-- A probability vector supported on the maximisers of `f` gives an average of `f` at least that of
every other probability vector. -/
private lemma avg_le' {P : Type*} [Fintype P] {α β f : P → ℝ} (hα : (∀ p, 0 ≤ α p) ∧ ∑ p, α p = 1)
    (hβ : (∀ p, 0 ≤ β p) ∧ ∑ p, β p = 1) (h : ∀ p, β p ≠ 0 → ∀ p', f p' ≤ f p) :
    ∑ p, α p * f p ≤ ∑ p, β p * f p := by
  have h1 : ∀ p', f p' ≤ ∑ p, β p * f p := by
    intro p'
    calc f p' = ∑ p, β p * f p' := by rw [← sum_mul, hβ.2, one_mul]
      _ ≤ ∑ p, β p * f p := by
        refine sum_le_sum fun p _ => ?_
        by_cases h0 : β p = 0
        · rw [h0]; simp
        · exact mul_le_mul_of_nonneg_left (h p h0 p') (hβ.1 p)
  calc ∑ p, α p * f p ≤ ∑ p, α p * ∑ p, β p * f p :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h1 p) (hα.1 p)
    _ = ∑ p, β p * f p := by rw [← sum_mul, hα.2, one_mul]

/-- **Best replies at almost every hand suffice.** If each player uses, with almost every hand, only
plans that are best with this hand, the strategies form an equilibrium. -/
theorem isEqC_of_ae (G : HandGame P Q) {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ} (hξ : IsStrat ξ)
    (hη : IsStrat η)
    (h1 : ∀ᵐ x ∂μ01, ∀ p, ξ x p ≠ 0 → ∀ p', G.gain1 η p' x ≤ G.gain1 η p x)
    (h2 : ∀ᵐ y ∂μ01, ∀ q, η y q ≠ 0 → ∀ q', G.gain2 ξ q y ≤ G.gain2 ξ q' y) :
    G.IsEqC ξ η := by
  refine ⟨hξ, hη, fun ξ' hξ' => ?_, fun η' hη' => ?_⟩
  · rw [G.payC_eq1 hη, G.payC_eq1 hη, integral01, integral01]
    refine integral_mono_ae ?_ ?_ ?_
    · exact integrable_finsetSum _ fun p _ => G.integrable_mul_gain1 hξ' hη p p
    · exact integrable_finsetSum _ fun p _ => G.integrable_mul_gain1 hξ hη p p
    · filter_upwards [h1] with x hx
      exact avg_le' (hξ'.2 x) (hξ.2 x) hx
  · rw [G.payC_eq2 hξ hη, G.payC_eq2 hξ hη', integral01, integral01]
    refine integral_mono_ae ?_ ?_ ?_
    · exact integrable_finsetSum _ fun q _ => G.integrable_mul_gain2 hξ hη q q
    · exact integrable_finsetSum _ fun q _ => G.integrable_mul_gain2 hξ hη' q q
    · filter_upwards [h2] with y hy
      have := avg_le' (f := fun q => -G.gain2 ξ q y) (hη'.2 y) (hη.2 y)
        fun q hq q' => neg_le_neg (hy q hq q')
      simp only [mul_neg, sum_neg_distrib] at this
      linarith

end general

/-! ## The game, the cut points and the strategies -/

/-- The game with alternating bids. The first player's plan `true` is the high bid, the amount `a`,
and `false` is the low bid, the amount `b`. The second player's plan `true` is to see a high bid and
`false` is to pass it. After a high bid that is passed the first player receives `b`; after a high
bid that is seen the hands are compared for `a`; after a low bid they are compared for `b`. -/
def game (a b : ℝ) : HandGame Bool Bool where
  fold p q := if p = true ∧ q = false then b else 0
  stake p q := if p = true then (if q = true then a else 0) else b

/-- The strategy that uses the plan `true` with the probability `σ x` if the hand is `x`: for the
first player `σ x` is the probability of a high bid, for the second player that of seeing a high
bid. These are all the strategies of either player (`isStrat_iff`). -/
def mix (σ : ℝ → ℝ) : ℝ → Bool → ℝ := fun x p => if p = true then σ x else 1 - σ x

/-- The lower cut point. -/
def u (a b : ℝ) : ℝ := (a - b) * b / (a * (a + 3 * b))

/-- The upper cut point. -/
def v (a b : ℝ) : ℝ := (a ^ 2 + 2 * a * b - b ^ 2) / (a * (a + 3 * b))

/-- The cut point of the footnote in Section 19.16. -/
def w (a b : ℝ) : ℝ := v a b - b / a * (v a b - u a b)

/-- The first player's good strategy: to bid high exactly with the hands below `u` and above `v`. -/
def rho (a b : ℝ) : ℝ → ℝ := fun x => if x < u a b ∨ v a b < x then 1 else 0

/-- The strategy of the footnote: to see exactly above `v - (b/a) (v - u)`. -/
def footnote (a b : ℝ) : ℝ → ℝ := fun y => if w a b < y then 1 else 0

/-- `σ` is a good strategy of the second player: it guarantees the second player the value of the
game. -/
def Good (a b : ℝ) (σ : ℝ → ℝ) : Prop := Good2 (game a b) (mix σ)

/-! ### Strategies -/

lemma mix_true (σ : ℝ → ℝ) (x : ℝ) : mix σ x true = σ x := rfl

lemma mix_false (σ : ℝ → ℝ) (x : ℝ) : mix σ x false = 1 - σ x := rfl

lemma isStrat_mix {σ : ℝ → ℝ} (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) :
    IsStrat (mix σ) := by
  refine ⟨fun p => ?_, fun x => ⟨fun p => ?_, ?_⟩⟩
  · cases p
    · exact measurable_const.sub hσ
    · exact hσ
  · cases p
    · rw [mix_false]; linarith [(h01 x).2]
    · rw [mix_true]; exact (h01 x).1
  · rw [Fintype.sum_bool, mix_true, mix_false]; ring

/-- The strategies of either player are the functions `mix σ` with `σ` measurable and with values in
`[0, 1]`. -/
lemma isStrat_iff {η : ℝ → Bool → ℝ} :
    IsStrat η ↔ ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) ∧ η = mix σ := by
  constructor
  · intro h
    refine ⟨fun x => η x true, h.1 true, fun x => ?_, ?_⟩
    · have h1 := (h.2 x).1
      have h2 := (h.2 x).2
      rw [Fintype.sum_bool] at h2
      exact ⟨h1 true, by linarith [h1 false]⟩
    · funext x p
      have h2 := (h.2 x).2
      rw [Fintype.sum_bool] at h2
      cases p
      · rw [mix_false]; linarith
      · rw [mix_true]
  · rintro ⟨σ, h1, h2, rfl⟩
    exact isStrat_mix h1 h2

lemma measurable_rho (a b : ℝ) : Measurable (rho a b) :=
  Measurable.ite (measurableSet_Iio.union measurableSet_Ioi) measurable_const measurable_const

lemma rho_mem (a b x : ℝ) : rho a b x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rho; split_ifs <;> constructor <;> norm_num

lemma measurable_footnote (a b : ℝ) : Measurable (footnote a b) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma footnote_mem (a b x : ℝ) : footnote a b x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold footnote; split_ifs <;> constructor <;> norm_num

/-! ### The cut points -/

section cuts

variable {a b : ℝ}

/-- `u : (1 - v) = (a - b) : (a + b)`. -/
lemma u_ratio (hb : 0 < b) (hab : b < a) : (a + b) * u a b = (a - b) * (1 - v a b) := by
  have ha : 0 < a := hb.trans hab
  unfold u v
  field_simp
  ring

/-- `(v - u) : (1 - v) = a : b`. -/
lemma v_sub_u_ratio (hb : 0 < b) (hab : b < a) : b * (v a b - u a b) = a * (1 - v a b) := by
  have ha : 0 < a := hb.trans hab
  unfold u v
  field_simp
  ring

/-- `b u + (a + b) (1 - v) = b`. -/
lemma u_v_sum (hb : 0 < b) (hab : b < a) : b * u a b + (a + b) * (1 - v a b) = b := by
  have ha : 0 < a := hb.trans hab
  unfold u v
  field_simp
  ring

lemma u_pos (hb : 0 < b) (hab : b < a) : 0 < u a b := by
  have ha : 0 < a := hb.trans hab
  have h : 0 < a - b := sub_pos.2 hab
  unfold u
  positivity

lemma v_lt_one (hb : 0 < b) (hab : b < a) : v a b < 1 := by
  have ha : 0 < a := hb.trans hab
  unfold v
  rw [div_lt_one (by positivity)]
  nlinarith

lemma u_lt_v (hb : 0 < b) (hab : b < a) : u a b < v a b := by
  have ha : 0 < a := hb.trans hab
  have h1 := v_sub_u_ratio hb hab
  have h2 : 0 < a * (1 - v a b) := mul_pos ha (by linarith [v_lt_one hb hab])
  rw [← h1] at h2
  have := pos_of_mul_pos_right h2 hb.le
  linarith

/-- The length of `[w, v]` is `1 - v`. -/
lemma w_eq (hb : 0 < b) (hab : b < a) : w a b = v a b - (1 - v a b) := by
  have ha : 0 < a := hb.trans hab
  unfold w
  have h1 := v_sub_u_ratio hb hab
  have : b / a * (v a b - u a b) = 1 - v a b := by
    rw [div_mul_eq_mul_div, h1]; field_simp
  rw [this]

lemma u_lt_w (hb : 0 < b) (hab : b < a) : u a b < w a b := by
  have ha : 0 < a := hb.trans hab
  have h1 := v_sub_u_ratio hb hab
  have h2 := u_lt_v hb hab
  rw [w_eq hb hab]
  -- `a (1 - v) = b (v - u) < a (v - u)`
  have h3 : a * (1 - v a b) < a * (v a b - u a b) := by
    rw [← h1]; exact mul_lt_mul_of_pos_right hab (sub_pos.2 h2)
  have := lt_of_mul_lt_mul_left h3 ha.le
  linarith

lemma w_lt_v (hb : 0 < b) (hab : b < a) : w a b < v a b := by
  rw [w_eq hb hab]; linarith [v_lt_one hb hab]

end cuts

/-! ### The gains -/

section gains

variable {a b : ℝ} {σ : ℝ → ℝ}

lemma intervalIntegrable_of_mem (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) :
    IntervalIntegrable σ volume s t :=
  HandGame.intervalIntegrable_strat (isStrat_mix hσ h01) true s t

lemma integral_mix_false (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) :
    ∫ y in s..t, mix σ y false = (t - s) - ∫ y in s..t, σ y := by
  simp only [mix_false]
  rw [intervalIntegral.integral_sub (by simp) (intervalIntegrable_of_mem hσ h01 s t)]
  simp

lemma integral_split (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (s t r : ℝ) :
    ∫ y in s..t, σ y = (∫ y in r..t, σ y) - ∫ y in r..s, σ y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_of_mem hσ h01 r s)
    (intervalIntegrable_of_mem hσ h01 s t)]
  ring

/-- What bidding high instead of low gains with the hand `x` against `σ`. -/
def H (a b : ℝ) (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * a * (∫ y in (0 : ℝ)..x, σ y) - 2 * b * x + 2 * b - (a + b) * ∫ y in (0 : ℝ)..1, σ y

lemma gain1_false (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (game a b).gain1 (mix σ) false x = b * (2 * x - 1) := by
  rw [HandGame.gain1_eq _ (isStrat_mix hσ h01) false hx, Fintype.sum_bool,
    integral_mix_false hσ h01, integral_mix_false hσ h01, integral_mix_false hσ h01]
  simp only [mix_true, integral_split hσ h01 x 1 0, game, Bool.false_eq_true, false_and, ite_false]
  ring

lemma gain1_true (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game a b).gain1 (mix σ) true x = b * (2 * x - 1) + H a b σ x := by
  rw [HandGame.gain1_eq _ (isStrat_mix hσ h01) true hx, Fintype.sum_bool,
    integral_mix_false hσ h01, integral_mix_false hσ h01, integral_mix_false hσ h01]
  simp only [mix_true, integral_split hσ h01 x 1 0, game, Bool.false_eq_true, and_false, and_true,
    ite_true, ite_false, H, reduceCtorEq]
  ring

/-- `H z = H v - 2 (a ∫_z^v σ - b (v - z))`. -/
lemma H_eq (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    H a b σ z = H a b σ (v a b) - 2 * (a * (∫ y in z..v a b, σ y) - b * (v a b - z)) := by
  rw [integral_split hσ h01 z (v a b) 0]
  unfold H; ring

lemma continuous_H (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (H a b σ) := by
  have h : Continuous fun x => ∫ y in (0 : ℝ)..x, σ y :=
    HandGame.continuous_primitive_strat (isStrat_mix hσ h01) true 0
  unfold H
  fun_prop

/-- What seeing a high bid instead of passing with the hand `y` changes, when the first player bids
high with the probabilities `σ`. -/
lemma gain2_sub (hσ : Measurable σ) (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (game a b).gain2 (mix σ) true y - (game a b).gain2 (mix σ) false y =
      (a - b) * (∫ x in (0 : ℝ)..1, σ x) - 2 * a * ∫ x in (0 : ℝ)..y, σ x := by
  rw [HandGame.gain2_eq _ (isStrat_mix hσ h01) true hy,
    HandGame.gain2_eq _ (isStrat_mix hσ h01) false hy, Fintype.sum_bool, Fintype.sum_bool]
  simp only [mix_true, integral_split hσ h01 y 1 0, game, Bool.false_eq_true, and_false, and_true,
    ite_true, ite_false, reduceCtorEq]
  ring

end gains

section rho

variable {a b : ℝ}

lemma integral_rho_low {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ u a b) : ∫ x in (0 : ℝ)..y, rho a b x = y := by
  have e : ∫ x in (0 : ℝ)..y, rho a b x = ∫ _x in (0 : ℝ)..y, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ u a b := by simp [ae_iff]
    filter_upwards [hne] with x hx hxI
    rw [Set.uIoc_of_le h0] at hxI
    unfold rho
    rw [ite_eq_left (Or.inl (lt_of_le_of_ne (hxI.2.trans h) hx))]
  rw [e]; simp

lemma integral_rho_mid (hb : 0 < b) (hab : b < a) {y : ℝ} (h1 : u a b ≤ y) (h2 : y ≤ v a b) :
    ∫ x in (0 : ℝ)..y, rho a b x = u a b := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem (measurable_rho a b) (rho_mem a b) 0 (u a b))
    (intervalIntegrable_of_mem (measurable_rho a b) (rho_mem a b) (u a b) y),
    integral_rho_low (u_pos hb hab).le le_rfl]
  have e : ∫ x in u a b..y, rho a b x = ∫ _x in u a b..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hxI => ?_)
    rw [Set.uIoc_of_le h1] at hxI
    unfold rho
    rw [ite_eq_right]
    rintro (h | h)
    · exact absurd hxI.1 (not_lt.2 h.le)
    · exact absurd h (not_lt.2 (hxI.2.trans h2))
  rw [e]; simp

lemma integral_rho_high (hb : 0 < b) (hab : b < a) {y : ℝ} (h1 : v a b ≤ y) :
    ∫ x in (0 : ℝ)..y, rho a b x = u a b + (y - v a b) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem (measurable_rho a b) (rho_mem a b) 0 (v a b))
    (intervalIntegrable_of_mem (measurable_rho a b) (rho_mem a b) (v a b) y),
    integral_rho_mid hb hab (u_lt_v hb hab).le le_rfl]
  have e : ∫ x in v a b..y, rho a b x = ∫ _x in v a b..y, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hxI => ?_)
    rw [Set.uIoc_of_le h1] at hxI
    unfold rho
    rw [ite_eq_left (Or.inr hxI.1)]
  rw [e]; simp

/-- Against `rho`, seeing a high bid instead of passing with the hand `y` changes the first player's
expected payment by `2 a (u - R y)`, where `R y` is the measure of the high bids below `y`. -/
lemma gain2_rho (hb : 0 < b) (hab : b < a) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (game a b).gain2 (mix (rho a b)) true y - (game a b).gain2 (mix (rho a b)) false y =
      2 * a * (u a b - ∫ x in (0 : ℝ)..y, rho a b x) := by
  rw [gain2_sub (measurable_rho a b) (rho_mem a b) hy,
    integral_rho_high hb hab (v_lt_one hb hab).le]
  linear_combination (-1 : ℝ) * u_ratio hb hab

end rho

/-! ### The equilibria `(rho, σ)` -/

section main

variable {a b : ℝ} {σ : ℝ → ℝ}

/-- The conditions of the proposition (written out in `family`). -/
structure Cond (a b : ℝ) (σ : ℝ → ℝ) : Prop where
  low : ∀ᵐ y ∂volume.restrict (Set.Ico 0 (u a b)), σ y = 0
  high : ∀ᵐ y ∂volume.restrict (Set.Ioc (v a b) 1), σ y = 1
  le : ∀ z ∈ Set.Icc (u a b) (v a b), b / a * (v a b - z) ≤ ∫ y in z..v a b, σ y
  eq : ∫ y in u a b..v a b, σ y = b / a * (v a b - u a b)

/-- A continuous function that is nonnegative almost everywhere on an interval is nonnegative on its
closure. -/
private lemma nonneg_of_ae {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c < d)
    (h : ∀ᵐ x : ℝ, x ∈ Set.Ioo c d → 0 ≤ f x) {x : ℝ} (hx : x ∈ Set.Icc c d) : 0 ≤ f x := by
  have hcl : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
  have hsub : Set.Ioo c d ⊆ {x | 0 ≤ f x} := by
    intro z hz
    by_contra hneg
    have hopen : IsOpen (Set.Ioo c d ∩ {x | f x < 0}) :=
      isOpen_Ioo.inter (isOpen_lt hf continuous_const)
    have hne : (Set.Ioo c d ∩ {x | f x < 0}).Nonempty := ⟨z, hz, not_le.1 (show ¬0 ≤ f z from hneg)⟩
    have hpos := hopen.measure_pos volume hne
    have hzero : volume (Set.Ioo c d ∩ {x | f x < 0}) = 0 := by
      rw [ae_iff] at h
      refine measure_mono_null (fun z hz => ?_) h
      simp only [Set.mem_ofPred_eq, Classical.not_imp, not_le]
      exact hz
    exact absurd hzero hpos.ne'
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo hcd.ne] at this
  exact this hx

lemma integral_of_low (hlow : ∀ᵐ y ∂volume.restrict (Set.Ico 0 (u a b)), σ y = 0)
    {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ u a b) : ∫ y in (0 : ℝ)..x, σ y = 0 := by
  rw [ae_restrict_iff' measurableSet_Ico] at hlow
  have hne : ∀ᵐ x : ℝ, x ≠ u a b := by simp [ae_iff]
  have e : ∫ y in (0 : ℝ)..x, σ y = ∫ _y in (0 : ℝ)..x, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hlow, hne] with y hy hyne hyI
    rw [Set.uIoc_of_le h0] at hyI
    exact hy ⟨hyI.1.le, lt_of_le_of_ne (hyI.2.trans hx) hyne⟩
  rw [e]; simp

lemma integral_of_high (hhigh : ∀ᵐ y ∂volume.restrict (Set.Ioc (v a b) 1), σ y = 1)
    {x : ℝ} (h0 : v a b ≤ x) (hx : x ≤ 1) : ∫ y in v a b..x, σ y = x - v a b := by
  rw [ae_restrict_iff' measurableSet_Ioc] at hhigh
  have e : ∫ y in v a b..x, σ y = ∫ _y in v a b..x, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hhigh] with y hy hyI
    rw [Set.uIoc_of_le h0] at hyI
    exact hy ⟨hyI.1, hyI.2.trans hx⟩
  rw [e]; simp

/-- Necessity: at an equilibrium with `rho` the conditions hold. -/
theorem cond_of_isEqC (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : (game a b).IsEqC (mix (rho a b)) (mix σ)) :
    Cond a b σ := by
  have ha : 0 < a := hb.trans hab
  have hu := u_pos hb hab
  have huv := u_lt_v hb hab
  have hv := v_lt_one hb hab
  have h1 := h.ae1
  have h2 := h.ae2
  rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  -- the second player's best replies
  have low : ∀ᵐ y ∂volume.restrict (Set.Ico 0 (u a b)), σ y = 0 := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [h2, hne] with y hy hy0 hyI
    have hyp : 0 < y := lt_of_le_of_ne hyI.1 (Ne.symm hy0)
    have hy1 : y ≤ 1 := by linarith [hyI.2]
    by_contra hs
    have h3 := hy ⟨hyp, hy1⟩ true hs false
    have h4 := gain2_rho hb hab (y := y) ⟨hyI.1, hy1⟩
    rw [integral_rho_low hyI.1 hyI.2.le] at h4
    have h5 : 0 < 2 * a * (u a b - y) := mul_pos (by linarith) (by linarith [hyI.2])
    linarith
  have high : ∀ᵐ y ∂volume.restrict (Set.Ioc (v a b) 1), σ y = 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h2] with y hy hyI
    have hyp : 0 < y := by linarith [hyI.1]
    by_contra hs
    have h3 := hy ⟨hyp, hyI.2⟩ false (by rw [mix_false]; exact fun h0 => hs (by linarith)) true
    have h4 := gain2_rho hb hab (y := y) ⟨hyp.le, hyI.2⟩
    rw [integral_rho_high hb hab hyI.1.le] at h4
    have h5 : 0 < 2 * a * (y - v a b) := mul_pos (by linarith) (by linarith [hyI.1])
    linarith
  -- the first player's best replies
  have hc := continuous_H (a := a) (b := b) hσ h01
  have Hlow : ∀ x ∈ Set.Icc 0 (u a b), 0 ≤ H a b σ x := by
    intro x hx
    refine nonneg_of_ae hc hu ?_ hx
    filter_upwards [h1] with x hx hxI
    have hx1 : x ≤ 1 := by linarith [hxI.2]
    have h3 := hx ⟨hxI.1, hx1⟩ true
      (by rw [mix_true]; unfold rho; rw [ite_eq_left (Or.inl hxI.2)]; exact one_ne_zero) false
    rw [gain1_true hσ h01 ⟨hxI.1.le, hx1⟩, gain1_false hσ h01 ⟨hxI.1.le, hx1⟩] at h3
    linarith
  have Hmid : ∀ x ∈ Set.Icc (u a b) (v a b), H a b σ x ≤ 0 := by
    intro x hx
    have := nonneg_of_ae (f := fun x => -H a b σ x) hc.neg huv ?_ hx
    · linarith
    filter_upwards [h1] with x hx hxI
    have hx0 : 0 < x := by linarith [hxI.1]
    have hx1 : x ≤ 1 := by linarith [hxI.2]
    have h3 := hx ⟨hx0, hx1⟩ false
      (by
        rw [mix_false]; unfold rho
        rw [ite_eq_right (by rintro (h | h) <;> linarith [hxI.1, hxI.2])]
        norm_num) true
    rw [gain1_true hσ h01 ⟨hx0.le, hx1⟩, gain1_false hσ h01 ⟨hx0.le, hx1⟩] at h3
    linarith
  have Hhigh : ∀ x ∈ Set.Icc (v a b) 1, 0 ≤ H a b σ x := by
    intro x hx
    refine nonneg_of_ae hc hv ?_ hx
    filter_upwards [h1] with x hx hxI
    have hx0 : 0 < x := by linarith [hxI.1]
    have h3 := hx ⟨hx0, hxI.2.le⟩ true
      (by rw [mix_true]; unfold rho; rw [ite_eq_left (Or.inr hxI.1)]; exact one_ne_zero) false
    rw [gain1_true hσ h01 ⟨hx0.le, hxI.2.le⟩, gain1_false hσ h01 ⟨hx0.le, hxI.2.le⟩] at h3
    linarith
  have Hu : H a b σ (u a b) = 0 :=
    le_antisymm (Hmid _ ⟨le_rfl, huv.le⟩) (Hlow _ ⟨hu.le, le_rfl⟩)
  have Hv : H a b σ (v a b) = 0 :=
    le_antisymm (Hmid _ ⟨huv.le, le_rfl⟩) (Hhigh _ ⟨le_rfl, hv.le⟩)
  have e1 := H_eq (a := a) (b := b) hσ h01
  refine ⟨low, high, fun z hz => ?_, ?_⟩
  · have h3 := Hmid z hz
    rw [e1 z, Hv] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith
  · have h3 := Hu
    rw [e1 (u a b), Hv] at h3
    rw [div_mul_eq_mul_div, eq_div_iff ha.ne']
    linarith

/-- `(b/a) (v - u) = 1 - v`. -/
lemma mass_eq (hb : 0 < b) (hab : b < a) : b / a * (v a b - u a b) = 1 - v a b := by
  have ha : 0 < a := hb.trans hab
  rw [div_mul_eq_mul_div, v_sub_u_ratio hb hab]; field_simp

/-- The measure of the hands below `x ≤ u` with which `σ` sees. -/
lemma Cond.integral_low (h : Cond a b σ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ u a b) :
    ∫ y in (0 : ℝ)..x, σ y = 0 := integral_of_low h.low h0 hx

lemma Cond.integral_v (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) :
    ∫ y in (0 : ℝ)..v a b, σ y = 1 - v a b := by
  rw [← mass_eq hb hab, ← h.eq, integral_split hσ h01 (u a b) (v a b) 0,
    h.integral_low (u_pos hb hab).le le_rfl, sub_zero]

lemma Cond.integral_high (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) {x : ℝ} (h0 : v a b ≤ x) (hx : x ≤ 1) :
    ∫ y in (0 : ℝ)..x, σ y = 1 - v a b + (x - v a b) := by
  have := integral_of_high h.high h0 hx
  rw [integral_split hσ h01 (v a b) x 0, h.integral_v hb hab hσ h01] at this
  linarith

/-- Below `u` a high bid gains `2 b (u - x)` against `σ`. -/
lemma Cond.H_low (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ u a b) :
    H a b σ x = 2 * b * (u a b - x) := by
  unfold H
  rw [h.integral_low h0 hx, h.integral_high hb hab hσ h01 (v_lt_one hb hab).le le_rfl]
  linear_combination (-2 : ℝ) * u_v_sum hb hab

lemma Cond.H_v (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) : H a b σ (v a b) = 0 := by
  unfold H
  rw [h.integral_v hb hab hσ h01, h.integral_high hb hab hσ h01 (v_lt_one hb hab).le le_rfl]
  ring

/-- Between `u` and `v` a high bid does not gain against `σ`. -/
lemma Cond.H_mid (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) {x : ℝ} (h0 : u a b ≤ x)
    (hx : x ≤ v a b) : H a b σ x ≤ 0 := by
  have ha : 0 < a := hb.trans hab
  rw [H_eq hσ h01, h.H_v hb hab hσ h01]
  have := h.le x ⟨h0, hx⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at this
  linarith

/-- Above `v` a high bid gains `2 (a - b) (x - v)` against `σ`. -/
lemma Cond.H_high (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) {x : ℝ} (h0 : v a b ≤ x) (hx : x ≤ 1) :
    H a b σ x = 2 * (a - b) * (x - v a b) := by
  unfold H
  rw [h.integral_high hb hab hσ h01 h0 hx,
    h.integral_high hb hab hσ h01 (v_lt_one hb hab).le le_rfl]
  ring

/-- Sufficiency: under the conditions `(rho, σ)` is an equilibrium. -/
theorem isEqC_of_cond (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) :
    (game a b).IsEqC (mix (rho a b)) (mix σ) := by
  have ha : 0 < a := hb.trans hab
  have Hlow := fun x => Cond.H_low (x := x) hb hab hσ h01 h
  have Hmid := fun x => Cond.H_mid (x := x) hb hab hσ h01 h
  have Hhigh := fun x => Cond.H_high (x := x) hb hab hσ h01 h
  obtain ⟨low, high, -, -⟩ := h
  refine isEqC_of_ae _ (isStrat_mix (measurable_rho a b) (rho_mem a b)) (isStrat_mix hσ h01) ?_ ?_
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx p hp p' => ?_
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hT := gain1_true (a := a) (b := b) hσ h01 hx'
    have hF := gain1_false (a := a) (b := b) hσ h01 hx'
    by_cases hr : x < u a b ∨ v a b < x
    · have hH : 0 ≤ H a b σ x := by
        rcases hr with hr | hr
        · rw [Hlow x hx.1.le hr.le]
          exact mul_nonneg (by linarith) (by linarith)
        · rw [Hhigh x hr.le hx.2]
          exact mul_nonneg (by linarith) (by linarith)
      have hp' : p = true := by
        by_contra h0
        rw [Bool.not_eq_true] at h0
        rw [h0, mix_false] at hp
        unfold rho at hp
        rw [ite_eq_left hr] at hp
        exact hp (by ring)
      subst hp'
      cases p'
      · rw [hT, hF]; linarith
      · exact le_rfl
    · push Not at hr
      have hH := Hmid x hr.1 hr.2
      have hp' : p = false := by
        by_contra h0
        rw [Bool.not_eq_false] at h0
        rw [h0, mix_true] at hp
        unfold rho at hp
        rw [ite_eq_right (by push Not; exact hr)] at hp
        exact hp rfl
      subst hp'
      cases p'
      · exact le_rfl
      · rw [hT, hF]; linarith
  · rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ico] at low
    rw [ae_restrict_iff' measurableSet_Ioc] at high
    filter_upwards [low, high] with y hlow hhigh hy q hq q'
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hG := gain2_rho hb hab hy'
    by_cases h1 : y < u a b
    · have hs := hlow ⟨hy.1.le, h1⟩
      have hq' : q = false := by
        by_contra h0
        rw [Bool.not_eq_false] at h0
        rw [h0, mix_true] at hq
        exact hq hs
      subst hq'
      rw [integral_rho_low hy.1.le h1.le] at hG
      have : 0 ≤ 2 * a * (u a b - y) := mul_nonneg (by linarith) (by linarith)
      cases q'
      · exact le_rfl
      · linarith
    · by_cases h2 : v a b < y
      · have hs := hhigh ⟨h2, hy.2⟩
        have hq' : q = true := by
          by_contra h0
          rw [Bool.not_eq_true] at h0
          rw [h0, mix_false] at hq
          exact hq (by rw [hs]; ring)
        subst hq'
        rw [integral_rho_high hb hab h2.le] at hG
        have : 0 ≤ 2 * a * (y - v a b) := mul_nonneg (by linarith) (by linarith)
        cases q'
        · linarith
        · exact le_rfl
      · push Not at h1 h2
        rw [integral_rho_mid hb hab h1 h2, sub_self, mul_zero] at hG
        cases q <;> cases q' <;> linarith

/-- `(rho, σ)` is an equilibrium if and only if the conditions hold. -/
theorem isEqC_iff_cond (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) :
    (game a b).IsEqC (mix (rho a b)) (mix σ) ↔ Cond a b σ :=
  ⟨cond_of_isEqC hb hab hσ h01, isEqC_of_cond hb hab hσ h01⟩

end main

/-! ### The proposition -/

section proposition

variable {a b : ℝ} {σ : ℝ → ℝ}

lemma integral_footnote_high {z : ℝ} (h1 : w a b ≤ z) (h2 : z ≤ v a b) :
    ∫ y in z..v a b, footnote a b y = v a b - z := by
  have e : ∫ y in z..v a b, footnote a b y = ∫ _y in z..v a b, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hxI => ?_)
    rw [Set.uIoc_of_le h2] at hxI
    unfold footnote
    rw [ite_eq_left (lt_of_le_of_lt h1 hxI.1)]
  rw [e]; simp

lemma integral_footnote_low (hb : 0 < b) (hab : b < a) {z : ℝ} (h1 : z ≤ w a b) :
    ∫ y in z..v a b, footnote a b y = b / a * (v a b - u a b) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem (measurable_footnote a b) (footnote_mem a b) z (w a b))
    (intervalIntegrable_of_mem (measurable_footnote a b) (footnote_mem a b) (w a b) (v a b)),
    integral_footnote_high le_rfl (w_lt_v hb hab).le]
  have e : ∫ y in z..w a b, footnote a b y = ∫ _y in z..w a b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hxI => ?_)
    rw [Set.uIoc_of_le h1] at hxI
    unfold footnote
    rw [ite_eq_right (not_lt.2 hxI.2)]
  rw [e]
  unfold w
  simp

/-- The strategy of the footnote satisfies the conditions. -/
theorem cond_footnote (hb : 0 < b) (hab : b < a) : Cond a b (footnote a b) := by
  have ha : 0 < a := hb.trans hab
  have hba : b / a < 1 := (div_lt_one ha).2 hab
  have hba0 : 0 < b / a := div_pos hb ha
  refine ⟨?_, ?_, fun z hz => ?_, integral_footnote_low hb hab (u_lt_w hb hab).le⟩
  · rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_of_all _ fun y hy => ?_
    unfold footnote
    rw [ite_eq_right (not_lt.2 (hy.2.trans (u_lt_w hb hab)).le)]
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun y hy => ?_
    unfold footnote
    rw [ite_eq_left ((w_lt_v hb hab).trans hy.1)]
  · rcases le_total z (w a b) with h | h
    · rw [integral_footnote_low hb hab h]
      exact mul_le_mul_of_nonneg_left (by linarith [hz.1]) hba0.le
    · rw [integral_footnote_high h hz.2]
      have : 0 ≤ v a b - z := by linarith [hz.2]
      nlinarith

/-- The strategies `rho` and that of the footnote form an equilibrium. -/
theorem isEqC_footnote (hb : 0 < b) (hab : b < a) :
    (game a b).IsEqC (mix (rho a b)) (mix (footnote a b)) :=
  isEqC_of_cond hb hab (measurable_footnote a b) (footnote_mem a b) (cond_footnote hb hab)

/-- A strategy of the second player is good if and only if it forms an equilibrium with `rho`. -/
theorem good_iff_isEqC (hb : 0 < b) (hab : b < a) :
    Good a b σ ↔ (game a b).IsEqC (mix (rho a b)) (mix σ) :=
  good2_iff_isEqC (isEqC_footnote hb hab)

/-- **Proposition (all good strategies of the second player).** Let `a > b > 0`, and let the
strategy `σ` of the second player see a high bid with the probability `σ y` if the hand is `y`. Then
`σ` is good if and only if `σ = 0` almost everywhere on `[0, u)`, `σ = 1` almost everywhere on
`(v, 1]`, and `∫_z^v σ ≥ (b/a) (v - z)` for `u ≤ z ≤ v`, with equality for `z = u`. -/
theorem family (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ y, σ y ∈ Set.Icc (0 : ℝ) 1) :
    Good a b σ ↔
      (∀ᵐ y ∂volume.restrict (Set.Ico 0 (u a b)), σ y = 0) ∧
      (∀ᵐ y ∂volume.restrict (Set.Ioc (v a b) 1), σ y = 1) ∧
      (∀ z, u a b ≤ z → z ≤ v a b → b / a * (v a b - z) ≤ ∫ y in z..v a b, σ y) ∧
      ∫ y in u a b..v a b, σ y = b / a * (v a b - u a b) := by
  rw [good_iff_isEqC hb hab, isEqC_iff_cond hb hab hσ h01]
  exact ⟨fun h => ⟨h.low, h.high, fun z h1 h2 => h.le z ⟨h1, h2⟩, h.eq⟩,
    fun h => ⟨h.1, h.2.1, fun z hz => h.2.2.1 z hz.1 hz.2, h.2.2.2⟩⟩

/-- **The pure strategy of the footnote is good**: it sees exactly above `v - (b/a) (v - u)`. -/
theorem good_footnote (hb : 0 < b) (hab : b < a) : Good a b (footnote a b) :=
  (good_iff_isEqC hb hab).2 (isEqC_footnote hb hab)

/-! ### The value -/

private lemma integral_max_low {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..1, max (c - x) 0 = c ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => max (c - x) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..c, max (c - x) 0 = ∫ x in (0 : ℝ)..c, (c - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h0] at hx
    exact max_eq_left (by linarith [hx.2])
  have e2 : ∫ x in c..(1 : ℝ), max (c - x) 0 = ∫ _x in c..(1 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h1] at hx
    exact max_eq_right (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

private lemma integral_max_high {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..1, max (x - c) 0 = (1 - c) ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => max (x - c) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..c, max (x - c) 0 = ∫ _x in (0 : ℝ)..c, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h0] at hx
    exact max_eq_right (by linarith [hx.2])
  have e2 : ∫ x in c..(1 : ℝ), max (x - c) 0 = ∫ x in c..(1 : ℝ), (x - c) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h1] at hx
    exact max_eq_left (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

/-- The payment when `rho` meets a strategy that satisfies the conditions is `b u`. -/
theorem payC_of_cond (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ x, σ x ∈ Set.Icc (0 : ℝ) 1) (h : Cond a b σ) :
    (game a b).payC (mix (rho a b)) (mix σ) = b * u a b := by
  have hu := u_pos hb hab
  have huv := u_lt_v hb hab
  have hv := v_lt_one hb hab
  rw [HandGame.payC_eq1 _ (isStrat_mix hσ h01)]
  have e : ∫ x in (0 : ℝ)..1, ∑ p, mix (rho a b) x p * (game a b).gain1 (mix σ) p x =
      ∫ x in (0 : ℝ)..1, (b * (2 * x - 1) + 2 * b * max (u a b - x) 0 +
        2 * (a - b) * max (x - v a b) 0) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [Fintype.sum_bool, mix_true, mix_false]
    rw [gain1_true hσ h01 hx, gain1_false hσ h01 hx]
    unfold rho
    by_cases h1 : x < u a b
    · rw [ite_eq_left (Or.inl h1), h.H_low hb hab hσ h01 hx.1 h1.le, max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
    · by_cases h2 : v a b < x
      · rw [ite_eq_left (Or.inr h2), h.H_high hb hab hσ h01 h2.le hx.2,
          max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [ite_eq_right (by rintro (h | h) <;> contradiction)]
        push Not at h1 h2
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
  have hc1 : Continuous fun x : ℝ => b * (2 * x - 1) := by fun_prop
  have hc2 : Continuous fun x : ℝ => 2 * b * max (u a b - x) 0 := by fun_prop
  have hc3 : Continuous fun x : ℝ => 2 * (a - b) * max (x - v a b) 0 := by fun_prop
  have hc12 : Continuous fun x : ℝ => b * (2 * x - 1) + 2 * b * max (u a b - x) 0 := by fun_prop
  rw [e, intervalIntegral.integral_add (hc12.intervalIntegrable _ _)
    (hc3.intervalIntegrable _ _), intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_max_low hu.le (huv.trans hv).le, integral_max_high (hu.trans huv).le hv.le]
  have e0 : ∫ x in (0 : ℝ)..1, (2 * x - 1) = 0 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_const_mul]
    simp
  rw [e0]
  linear_combination (u a b) * u_v_sum hb hab - (1 - v a b) * u_ratio hb hab

/-- The value as a function of the amounts. -/
lemma value_eq (a b : ℝ) : b * u a b = (a - b) * b ^ 2 / (a * (a + 3 * b)) := by
  unfold u; ring

/-- **The value.** The first player's strategy `rho` and the strategy of the footnote form an
equilibrium in which the first player's expected payment is `b u`. -/
theorem equilibrium_value (hb : 0 < b) (hab : b < a) :
    (game a b).IsEqC (mix (rho a b)) (mix (footnote a b)) ∧
      (game a b).payC (mix (rho a b)) (mix (footnote a b)) = b * u a b :=
  ⟨isEqC_footnote hb hab,
    payC_of_cond hb hab (measurable_footnote a b) (footnote_mem a b) (cond_footnote hb hab)⟩

/-- **The value of the game** is `b u`. -/
theorem isValue (hb : 0 < b) (hab : b < a) : IsValue (game a b) (b * u a b) := by
  have h := isValue_of_isEqC (isEqC_footnote hb hab)
  rwa [(equilibrium_value hb hab).2] at h

/-- The second player's good strategies are those against which the first player receives at most
`b u`, whatever the first player does. -/
theorem good_iff_value (hb : 0 < b) (hab : b < a) (hσ : Measurable σ)
    (h01 : ∀ y, σ y ∈ Set.Icc (0 : ℝ) 1) :
    Good a b σ ↔ ∀ ξ, IsStrat ξ → (game a b).payC ξ (mix σ) ≤ b * u a b := by
  unfold Good
  rw [good2_iff_of_isValue (isValue hb hab)]
  exact ⟨fun h => h.2, fun h => ⟨isStrat_mix hσ h01, h⟩⟩

end proposition

/-! ### The first player's good strategy -/

section first

variable {a b : ℝ} {τ : ℝ → ℝ}

/-- Against the strategy of the footnote a high bid loses strictly between `u` and `v`. -/
lemma H_footnote_neg (hb : 0 < b) (hab : b < a) {x : ℝ} (h1 : u a b < x) (h2 : x < v a b) :
    H a b (footnote a b) x < 0 := by
  have ha : 0 < a := hb.trans hab
  rw [H_eq (measurable_footnote a b) (footnote_mem a b),
    (cond_footnote hb hab).H_v hb hab (measurable_footnote a b) (footnote_mem a b)]
  rcases le_total x (w a b) with h | h
  · rw [integral_footnote_low hb hab h]
    have e : a * (b / a * (v a b - u a b)) = b * (v a b - u a b) := by field_simp
    rw [e]
    have : 0 < b * (x - u a b) := mul_pos hb (by linarith)
    linarith
  · rw [integral_footnote_high h h2.le]
    have : 0 < (a - b) * (v a b - x) := mul_pos (by linarith) (by linarith)
    linarith

/-- **The first player has one good strategy**: a strategy that bids high with the probability `τ x`
if the hand is `x` is good if and only if it agrees with `rho` almost everywhere. -/
theorem good1_iff (hb : 0 < b) (hab : b < a) (hτ : Measurable τ)
    (h01 : ∀ x, τ x ∈ Set.Icc (0 : ℝ) 1) :
    Good1 (game a b) (mix τ) ↔ ∀ᵐ x ∂volume.restrict (Set.Icc 0 1), τ x = rho a b x := by
  have hfm := measurable_footnote a b
  have hf01 := footnote_mem a b
  have hc := cond_footnote hb hab
  have hne : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by simp [ae_iff]
  constructor
  · intro h
    have h1 := ((good1_iff_isEqC (isEqC_footnote hb hab)).1 h).ae1
    rw [ae_restrict_iff' measurableSet_Ioc] at h1
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h1, hne 0, hne (u a b), hne (v a b)] with x hx h0 hu hv hxI
    have hxI' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0), hxI.2⟩
    have hT := gain1_true (a := a) (b := b) hfm hf01 hxI
    have hF := gain1_false (a := a) (b := b) hfm hf01 hxI
    have pos : 0 < H a b (footnote a b) x → τ x = 1 := by
      intro hH
      by_contra hs
      have := hx hxI' false (by rw [mix_false]; exact fun h0 => hs (by linarith)) true
      rw [hT, hF] at this
      linarith
    rcases lt_or_gt_of_ne hu with hu | hu
    · unfold rho
      rw [ite_eq_left (Or.inl hu)]
      refine pos ?_
      rw [hc.H_low hb hab hfm hf01 hxI.1 hu.le]
      exact mul_pos (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne hv with hv | hv
      · unfold rho
        rw [ite_eq_right (by rintro (h | h) <;> linarith)]
        by_contra hs
        have := hx hxI' true hs false
        rw [hT, hF] at this
        linarith [H_footnote_neg hb hab hu hv]
      · unfold rho
        rw [ite_eq_left (Or.inr hv)]
        refine pos ?_
        rw [hc.H_high hb hab hfm hf01 hv.le hxI.2]
        exact mul_pos (by linarith) (by linarith)
  · intro h
    rw [good1_iff_of_isValue (isValue hb hab)]
    refine ⟨isStrat_mix hτ h01, fun η hη => ?_⟩
    have e : (game a b).payC (mix τ) η = (game a b).payC (mix (rho a b)) η := by
      rw [HandGame.payC_eq1 _ hη, HandGame.payC_eq1 _ hη]
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at h
      filter_upwards [h] with x hx hxI
      rw [Set.uIoc_of_le zero_le_one] at hxI
      simp only [mix, hx ⟨hxI.1.le, hxI.2⟩]
    rw [e, ← (equilibrium_value hb hab).2]
    exact (isEqC_footnote hb hab).best2 η hη

end first

end VNOpen.Family
