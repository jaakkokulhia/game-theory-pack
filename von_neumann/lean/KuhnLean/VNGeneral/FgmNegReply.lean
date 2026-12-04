import KuhnLean.VNGeneral.FgmDefs

/-!
# Lemma `lem:fgm-reply`: the second player's reply to a two-interval betting set

Hands with the density `h(x,y) = 1 + θ(1-2x)(1-2y)`, `-1 ≤ θ < 0`.
The first player bets exactly with the hands of `S = (a₀,a) ∪ (κ,1]`, and
`ℓ(y) = b Pr(X>κ | Y=y) - (b+2) Pr(a₀<X<a | Y=y)`.
-/

namespace VNGeneral.FgmNegReply

open MeasureTheory Set VNGeneral.FgmDefs

noncomputable section

/-- `P θ y u v = ∫_u^v h(x,y) dx = (v-u) + θ(1-2y)(g v - g u)`; for `u ≤ v` it is
`Pr(u < X < v | Y = y)`, and `P θ y t 1 = Pr(X > t | Y = y)`. -/
def P (θ y u v : ℝ) : ℝ := (v - u) + θ * (1 - 2 * y) * (g v - g u)

lemma P_eq_integral (θ y u v : ℝ) : ∫ x in u..v, h θ x y = P θ y u v := integral_h_x θ y u v

lemma P_add (θ y u v w : ℝ) : P θ y u v + P θ y v w = P θ y u w := by unfold P; ring

lemma P_self (θ y u : ℝ) : P θ y u u = 0 := by unfold P; ring

lemma P_nonneg {θ y u v : ℝ} (hθ : |θ| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) : 0 ≤ P θ y u v := by
  have e : P θ y u v = (v - u) * (1 + θ * (1 - 2 * y) * (1 - u - v)) := by unfold P g; ring
  rw [e]
  apply mul_nonneg (by linarith)
  have a1 : |1 - 2 * y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have a2 : |1 - u - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have : |θ * (1 - 2 * y) * (1 - u - v)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hθ a1 (abs_nonneg _) zero_le_one
    have := mul_le_mul (le_trans this (by norm_num)) a2 (abs_nonneg _) zero_le_one
    linarith
  linarith [neg_abs_le (θ * (1 - 2 * y) * (1 - u - v))]

/-- The comparison line `ℓ(y) = b Pr(X>κ|y) - (b+2) Pr(a₀<X<a|y)`. -/
def ell (θ b a₀ a κ y : ℝ) : ℝ := b * P θ y κ 1 - (b + 2) * P θ y a₀ a

/-- Betting exactly with the hands of `(a₀,a) ∪ (κ,1]`. -/
def betS (a₀ a κ : ℝ) : ℝ → ℝ := fun x => if (a₀ < x ∧ x < a) ∨ κ < x then 1 else 0

/-- Calling exactly with the hands above `y₀`. -/
def callAbove (y₀ : ℝ) : ℝ → ℝ := fun y => if y₀ < y then 1 else 0

lemma isStrategy_betS (a₀ a κ : ℝ) : IsStrategy (betS a₀ a κ) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold betS
    exact Measurable.ite ((measurableSet_Ioi.inter measurableSet_Iio).union measurableSet_Ioi)
      measurable_const measurable_const
  · unfold betS; split_ifs <;> norm_num

lemma isStrategy_callAbove (y₀ : ℝ) : IsStrategy (callAbove y₀) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold callAbove
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · unfold callAbove; split_ifs <;> norm_num

lemma ii_ind (θ y : ℝ) (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (u v : ℝ) :
    IntervalIntegrable (fun x => (if x ∈ s then (1:ℝ) else 0) * h θ x y) volume u v :=
  intervalIntegrable_bdd_mul (m := fun x => if x ∈ s then (1:ℝ) else 0)
    (k := fun x => h θ x y) (Measurable.ite hs measurable_const measurable_const) 1
    (fun x => by split_ifs <;> norm_num) (by unfold h; fun_prop) u v

/-- `∫_0^t 1_{(u,v)} h dx`. -/
lemma integral_ind_Ioo (θ y : ℝ) {u v t : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, (if x ∈ Ioo u v then (1:ℝ) else 0) * h θ x y =
      P θ y u (max u (min t v)) := by
  have hii := ii_ind θ y (Ioo u v) measurableSet_Ioo
  rcases le_total t u with htu | hut
  · rw [max_eq_left (le_trans (min_le_left _ _) htu), P_self]
    rw [intervalIntegral_congr_Ioo ht (f' := fun _ => 0) (fun x hx => by
      simp [show ¬ (u < x) from not_lt.mpr (le_trans hx.2.le htu)])]
    simp
  rcases le_total t v with htv | hvt
  · rw [min_eq_left htv, max_eq_right hut,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 u) (hii u t),
      intervalIntegral_congr_Ioo hu (f' := fun _ => 0) (fun x hx => by
        simp [show ¬ (u < x) from not_lt.mpr hx.2.le]),
      intervalIntegral_congr_Ioo hut (f' := fun x => h θ x y) (fun x hx => by
        simp [hx.1, lt_of_lt_of_le hx.2 htv]), P_eq_integral]
    simp
  · rw [min_eq_right hvt, max_eq_right huv,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 u) (hii u t),
      ← intervalIntegral.integral_add_adjacent_intervals (hii u v) (hii v t),
      intervalIntegral_congr_Ioo hu (f' := fun _ => 0) (fun x hx => by
        simp [show ¬ (u < x) from not_lt.mpr hx.2.le]),
      intervalIntegral_congr_Ioo huv (f' := fun x => h θ x y) (fun x hx => by
        simp [hx.1, hx.2]),
      intervalIntegral_congr_Ioo hvt (f' := fun _ => 0) (fun x hx => by
        simp [show ¬ (x < v) from not_lt.mpr hx.1.le]), P_eq_integral]
    simp

/-- `∫_0^t 1_{(κ,∞)} h dx`. -/
lemma integral_ind_Ioi (θ y : ℝ) {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, (if x ∈ Ioi κ then (1:ℝ) else 0) * h θ x y = P θ y κ (max κ t) := by
  have hii := ii_ind θ y (Ioi κ) measurableSet_Ioi
  rcases le_total t κ with htk | hkt
  · rw [max_eq_left htk, P_self]
    rw [intervalIntegral_congr_Ioo ht (f' := fun _ => 0) (fun x hx => by
      simp [show ¬ (κ < x) from not_lt.mpr (le_trans hx.2.le htk)])]
    simp
  · rw [max_eq_right hkt,
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 κ) (hii κ t),
      intervalIntegral_congr_Ioo hκ (f' := fun _ => 0) (fun x hx => by
        simp [show ¬ (κ < x) from not_lt.mpr hx.2.le]),
      intervalIntegral_congr_Ioo hkt (f' := fun x => h θ x y) (fun x hx => by
        simp [hx.1]), P_eq_integral]
    simp

/-- `F(t) = ∫_0^t β_S h dx`. -/
lemma integral_betS (θ y : ℝ) {a₀ a κ t : ℝ} (h0 : 0 ≤ a₀) (h1 : a₀ ≤ a) (h2 : a ≤ κ)
    (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, betS a₀ a κ x * h θ x y =
      P θ y a₀ (max a₀ (min t a)) + P θ y κ (max κ t) := by
  have e : (fun x => betS a₀ a κ x * h θ x y) = fun x =>
      (if x ∈ Ioo a₀ a then (1:ℝ) else 0) * h θ x y +
        (if x ∈ Ioi κ then (1:ℝ) else 0) * h θ x y := by
    funext x
    unfold betS
    by_cases hx1 : a₀ < x ∧ x < a
    · have : ¬ κ < x := fun h => by linarith [hx1.2]
      simp [hx1, this]
    · by_cases hx2 : κ < x
      · simp [hx1, hx2]
      · have : x ∉ Ioo a₀ a := fun h => hx1 h
        simp [hx1, hx2, this]
  rw [e, intervalIntegral.integral_add (ii_ind θ y _ measurableSet_Ioo 0 t)
    (ii_ind θ y _ measurableSet_Ioi 0 t), integral_ind_Ioo θ y h0 h1 ht,
    integral_ind_Ioi θ y (le_trans h0 (le_trans h1 h2)) ht]

/-- The comparison `z(y)` against `S`, in closed form. -/
lemma z_betS (θ b : ℝ) {a₀ a κ y : ℝ} (h0 : 0 ≤ a₀) (h1 : a₀ ≤ a) (h2 : a ≤ κ) (h3 : κ ≤ 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    z θ b (betS a₀ a κ) y =
      b * (P θ y a₀ a + P θ y κ 1 - (P θ y a₀ (max a₀ (min y a)) + P θ y κ (max κ y)))
        - (b + 2) * (P θ y a₀ (max a₀ (min y a)) + P θ y κ (max κ y)) := by
  rw [z_eq θ b (isStrategy_betS a₀ a κ) hy,
    ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_strat_h_x θ y (isStrategy_betS a₀ a κ) 0 1)
      (intervalIntegrable_strat_h_x θ y (isStrategy_betS a₀ a κ) 0 y),
    integral_betS θ y h0 h1 h2 zero_le_one, integral_betS θ y h0 h1 h2 hy.1,
    min_eq_right (le_trans h2 h3), max_eq_right h1, max_eq_right h3]

/-- **Lemma `lem:fgm-reply`.** Let `0 ≤ a₀ < a ≤ κ < 1` with `a₀ + a ≤ 1`, and let the first
player bet exactly with the hands of `S = (a₀,a) ∪ (κ,1]`. Then `ℓ` is a strictly decreasing
linear function, `z ≥ ℓ` on `[0,a]`, `z = ℓ` on `[a,κ]`, `z ≤ ℓ` on `[κ,1]`; and if `ℓ(y₀) = 0`
with `a ≤ y₀ ≤ κ`, calling exactly with the hands above `y₀` is a best reply to `S`. -/
theorem fgm_reply {θ b a₀ a κ : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b)
    (h0 : 0 ≤ a₀) (h1 : a₀ < a) (h2 : a ≤ κ) (h3 : κ < 1) (hsum : a₀ + a ≤ 1) :
    (∀ y, ell θ b a₀ a κ y = ell θ b a₀ a κ 0 +
        2 * θ * (b * g κ + (b + 2) * (g a - g a₀)) * y) ∧
    2 * θ * (b * g κ + (b + 2) * (g a - g a₀)) < 0 ∧
    StrictAnti (ell θ b a₀ a κ) ∧
    (∀ y ∈ Icc (0:ℝ) 1, y ≤ a → ell θ b a₀ a κ y ≤ z θ b (betS a₀ a κ) y) ∧
    (∀ y ∈ Icc (0:ℝ) 1, a ≤ y → y ≤ κ → z θ b (betS a₀ a κ) y = ell θ b a₀ a κ y) ∧
    (∀ y ∈ Icc (0:ℝ) 1, κ ≤ y → z θ b (betS a₀ a κ) y ≤ ell θ b a₀ a κ y) ∧
    (∀ y₀, a ≤ y₀ → y₀ ≤ κ → ell θ b a₀ a κ y₀ = 0 →
      ∀ γ', IsStrategy γ' → W θ b (betS a₀ a κ) (callAbove y₀) ≤ W θ b (betS a₀ a κ) γ') := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set c := 2 * θ * (b * g κ + (b + 2) * (g a - g a₀)) with hc
  have hlin : ∀ y, ell θ b a₀ a κ y = ell θ b a₀ a κ 0 + c * y := by
    intro y; simp only [ell, P, hc, g]; ring
  have hneg : c < 0 := by
    have hgk : 0 < g κ := by unfold g; nlinarith
    have hga : 0 ≤ g a - g a₀ := by
      have : g a - g a₀ = (a - a₀) * (1 - a - a₀) := by unfold g; ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    have : 0 < b * g κ + (b + 2) * (g a - g a₀) := by
      have := mul_pos hb hgk; nlinarith
    rw [hc]; nlinarith
  have hanti : StrictAnti (ell θ b a₀ a κ) := by
    intro y y' hyy'
    rw [hlin y, hlin y']; nlinarith
  have hzle : ∀ y ∈ Icc (0:ℝ) 1, y ≤ a → ell θ b a₀ a κ y ≤ z θ b (betS a₀ a κ) y := by
    intro y hy hya
    rw [z_betS θ b h0 h1.le h2 h3.le hy, max_eq_left (le_trans hya h2), P_self, ell,
      min_eq_left hya]
    rcases le_total y a₀ with hya0 | hya0
    · rw [max_eq_left hya0, P_self]
      have := P_nonneg hθ1 hy h0 h1.le (by linarith)
      nlinarith
    · rw [max_eq_right hya0]
      have := P_nonneg hθ1 hy (by linarith : 0 ≤ y) hya (by linarith)
      have e := P_add θ y a₀ y a
      nlinarith
  have hzeq : ∀ y ∈ Icc (0:ℝ) 1, a ≤ y → y ≤ κ → z θ b (betS a₀ a κ) y = ell θ b a₀ a κ y := by
    intro y hy hay hyk
    rw [z_betS θ b h0 h1.le h2 h3.le hy, max_eq_left hyk, P_self, ell, min_eq_right hay,
      max_eq_right h1.le]
    ring
  have hzge : ∀ y ∈ Icc (0:ℝ) 1, κ ≤ y → z θ b (betS a₀ a κ) y ≤ ell θ b a₀ a κ y := by
    intro y hy hky
    rw [z_betS θ b h0 h1.le h2 h3.le hy, max_eq_right hky, ell, min_eq_right (le_trans h2 hky),
      max_eq_right h1.le]
    have := P_nonneg hθ1 hy (by linarith) hky hy.2
    have e := P_add θ y κ y 1
    nlinarith
  refine ⟨hlin, hneg, hanti, hzle, hzeq, hzge, ?_⟩
  intro y₀ hay₀ hy₀k hell γ' hγ'
  have hS := isStrategy_betS a₀ a κ
  have hC := isStrategy_callAbove y₀
  rw [← sub_nonneg, W_sub_W_call θ b hS hC hγ']
  unfold μ
  refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
  have hg := hγ'.2 y
  unfold callAbove
  split_ifs with hyy
  · -- above `y₀`: `z ≤ ℓ ≤ 0`
    have hl : ell θ b a₀ a κ y < 0 := by rw [← hell]; exact hanti hyy
    have hz : z θ b (betS a₀ a κ) y ≤ 0 := by
      rcases le_total y κ with hyk | hyk
      · rw [hzeq y hy (by linarith) hyk]; exact hl.le
      · exact le_trans (hzge y hy hyk) hl.le
    nlinarith
  · -- at or below `y₀`: `z ≥ ℓ ≥ 0`
    have hyy' : y ≤ y₀ := not_lt.mp hyy
    have hl : 0 ≤ ell θ b a₀ a κ y := by rw [← hell]; exact hanti.antitone hyy'
    have hz : 0 ≤ z θ b (betS a₀ a κ) y := by
      rcases le_total y a with hya | hya
      · exact le_trans hl (hzle y hy hya)
      · rw [hzeq y hy hya (le_trans hyy' hy₀k)]; exact hl
    nlinarith

end

end VNGeneral.FgmNegReply
