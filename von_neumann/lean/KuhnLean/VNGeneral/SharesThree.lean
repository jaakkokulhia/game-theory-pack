import KuhnLean.VNGeneral.SharesGame

/-!
# Three shares: Theorem `thm:three`

The hands are two of three shares: `(X, Y)` is uniform on the triangle `x, y ≥ 0`, `x + y ≤ 1`,
with the density `2` there (`shareDens 3`).  For `0 < b < 2`, with `Q = 12 + 20b - b²`,
`a = 2b(2-b)/Q`, `d = b(b+10)/Q`, `κ = (4+10b)/Q`, the strategies "bet iff `x < a` or `x > κ`"
and "call iff `y > d`" form an equilibrium, and the value is `b(2-b)²/Q`.

Also the remarks after the theorem: the cut points and value for `b = 1`, and the best bet, the
root in `(0,2)` of `b³ - 38b² - 36b + 24`, with interval bounds for it and for the value there.
-/

namespace VNGeneral.SharesThree

open MeasureTheory Set Function intervalIntegral VNGeneral.SharesGame

noncomputable section

/-- `Q = 12 + 20b - b²`. -/
def Q (b : ℝ) : ℝ := 12 + 20 * b - b ^ 2
/-- The upper end `a` of the bluffing interval. -/
def a (b : ℝ) : ℝ := 2 * b * (2 - b) / Q b
/-- The calling level `d`. -/
def d (b : ℝ) : ℝ := b * (b + 10) / Q b
/-- The lower end `κ` of the value-betting interval. -/
def κ (b : ℝ) : ℝ := (4 + 10 * b) / Q b

/-- The first player's strategy: bet iff `x < a` or `x > κ`. -/
def betS (b : ℝ) (x : ℝ) : ℝ := if x < a b ∨ κ b < x then 1 else 0
/-- The second player's strategy: call iff `y > d`. -/
def callS (b : ℝ) (y : ℝ) : ℝ := if d b < y then 1 else 0

/-- The value `b(2-b)²/(12+20b-b²)`. -/
def V3 (b : ℝ) : ℝ := b * (2 - b) ^ 2 / (12 + 20 * b - b ^ 2)

theorem shareDens3 (x y : ℝ) :
    shareDens 3 x y = if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then 2 else 0 := by
  unfold shareDens; norm_num

theorem dens3 : Dens (shareDens 3) := shareDens_dens le_rfl

theorem betS_strat (b : ℝ) : IsStrat (betS b) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold betS
    exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).union
      (measurableSet_lt measurable_const measurable_id)) measurable_const measurable_const
  · unfold betS; split_ifs <;> norm_num

theorem callS_strat (b : ℝ) : IsStrat (callS b) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold callS
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  · unfold callS; split_ifs <;> norm_num

/-! ### The order `0 < a < d < κ < 1/2` and identities -/

section order
variable {b : ℝ} (h0 : 0 < b) (h2 : b < 2)
include h0 h2

theorem Q_pos : 0 < Q b := by unfold Q; nlinarith

theorem a_pos : 0 < a b := by
  unfold a; have := Q_pos h0 h2; apply div_pos <;> nlinarith

theorem a_lt_d : a b < d b := by
  unfold a d; have := Q_pos h0 h2; rw [div_lt_div_iff_of_pos_right this]; nlinarith

theorem d_lt_κ : d b < κ b := by
  unfold d κ; have := Q_pos h0 h2; rw [div_lt_div_iff_of_pos_right this]; nlinarith

theorem κ_lt_half : κ b < 1 / 2 := by
  unfold κ; have := Q_pos h0 h2; rw [div_lt_iff₀ this]; unfold Q; nlinarith

/-- `(b+2)d - b = (2-b)a`, so the bluffing comparison vanishes at `a`. -/
theorem id_a : (b + 2) * d b - b = (2 - b) * a b := by
  unfold a d; have := (Q_pos h0 h2).ne'; field_simp; unfold Q; ring

/-- `3κ = 1 + d`. -/
theorem id_κ : 3 * κ b = 1 + d b := by
  unfold κ d; have := (Q_pos h0 h2).ne'; field_simp; unfold Q; ring

/-- `b(1-κ) - (b+2)a = b d`, so the calling comparison vanishes at `d`. -/
theorem id_d : b * (1 - κ b) - (b + 2) * a b = b * d b := by
  unfold a d κ; have := (Q_pos h0 h2).ne'; field_simp; unfold Q; ring

end order

/-- The closing tactic for one piece of a piecewise integrand. -/
macro "piece" : tactic => `(tactic| (
  intro t ht
  obtain ⟨_, _⟩ := ht
  simp only [shareDens3, callS, betS, dpay, sg]
  split_ifs <;> first
    | (exfalso; linarith)
    | (exfalso; obtain ⟨_, _, _⟩ := ‹_ ∧ _ ∧ _›; linarith)
    | (exfalso; apply ‹¬(_ ∧ _ ∧ _)›; exact ⟨by linarith, by linarith, by linarith⟩)
    | (exfalso; rcases ‹_ ∨ _› with _ | _ <;> linarith)
    | (exfalso; apply ‹¬(_ ∨ _)›; first | (left; linarith) | (right; linarith))
    | ring))

/-! ### `Δ̃_γ` against "call iff `y > d`" -/

section Dt
variable {b : ℝ} (h0 : 0 < b) (h2 : b < 2)
include h0 h2

theorem Dt_low {x : ℝ} (hx0 : 0 ≤ x) (hxd : x < d b) :
    Dt (shareDens 3) b (callS b) x = 2 * ((b - 2) * x + (b + 2) * d b - b) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_Dt dens3 b (callS_strat b) x
  refine (pc_cons hg hx0 (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg hxd.le (h := fun _ => 4) (by piece) (int_const _ _ _)
    (pc_cons hg (show d b ≤ 1 - x by linarith) (h := fun _ => -2 * b) (by piece)
      (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _))))).trans
    ?_
  ring

theorem Dt_mid {x : ℝ} (hdx : d b ≤ x) (hx : x ≤ 1 / 2) :
    Dt (shareDens 3) b (callS b) x = 2 * b * (3 * x - 1 - d b) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_Dt dens3 b (callS_strat b) x
  refine (pc_cons hg (show 0 ≤ d b by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg hdx (h := fun _ => 2 * b) (by piece) (int_const _ _ _)
    (pc_cons hg (show x ≤ 1 - x by linarith) (h := fun _ => -2 * b) (by piece)
      (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _))))).trans
    ?_
  ring

theorem Dt_high {x : ℝ} (hx : 1 / 2 ≤ x) (hxd : x ≤ 1 - d b) :
    Dt (shareDens 3) b (callS b) x = 2 * b * (1 - x - d b) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_Dt dens3 b (callS_strat b) x
  refine (pc_cons hg (show 0 ≤ d b by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg (show d b ≤ 1 - x by linarith) (h := fun _ => 2 * b) (by piece) (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)))).trans
    ?_
  ring

theorem Dt_top {x : ℝ} (hxd : 1 - d b ≤ x) (hx1 : x ≤ 1) :
    Dt (shareDens 3) b (callS b) x = 0 := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_Dt dens3 b (callS_strat b) x
  refine (pc_cons hg (show 0 ≤ 1 - x by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _))).trans
    ?_
  ring

end Dt

/-! ### `z̃_β` against "bet iff `x < a` or `x > κ`" -/

section zt
variable {b : ℝ} (h0 : 0 < b) (h2 : b < 2)
include h0 h2

theorem zt_low {y : ℝ} (hy0 : 0 ≤ y) (hya : y < a b) :
    zt (shareDens 3) b (betS b) y = 2 * (b * (a b + 1 - κ b) - (3 * b + 2) * y) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_zt dens3 b (betS_strat b) y
  refine (pc_cons hg hy0 (h := fun _ => -2 * (b + 2)) (by piece) (int_const _ _ _)
    (pc_cons hg hya.le (h := fun _ => 2 * b) (by piece) (int_const _ _ _)
    (pc_cons hg (show a b ≤ κ b by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg (show κ b ≤ 1 - y by linarith) (h := fun _ => 2 * b) (by piece)
      (int_const _ _ _)
    (pc_one (show 1 - y ≤ 1 by linarith) (h := fun _ => 0) (by piece)
      (int_const _ _ _)))))).trans ?_
  ring

theorem zt_mid {y : ℝ} (hay : a b ≤ y) (hyk : y ≤ κ b) :
    zt (shareDens 3) b (betS b) y = 2 * (b * (1 - y - κ b) - (b + 2) * a b) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_zt dens3 b (betS_strat b) y
  refine (pc_cons hg (show 0 ≤ a b by linarith) (h := fun _ => -2 * (b + 2)) (by piece)
      (int_const _ _ _)
    (pc_cons hg (show a b ≤ κ b by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg (show κ b ≤ 1 - y by linarith) (h := fun _ => 2 * b) (by piece)
      (int_const _ _ _)
    (pc_one (show 1 - y ≤ 1 by linarith) (h := fun _ => 0) (by piece)
      (int_const _ _ _))))).trans ?_
  ring

theorem zt_high {y : ℝ} (hky : κ b < y) (hy : y ≤ 1 / 2) :
    zt (shareDens 3) b (betS b) y =
      2 * (b * (1 - 2 * y) - (b + 2) * (a b + y - κ b)) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have hg := bm_zt dens3 b (betS_strat b) y
  refine (pc_cons hg (show 0 ≤ a b by linarith) (h := fun _ => -2 * (b + 2)) (by piece)
      (int_const _ _ _)
    (pc_cons hg (show a b ≤ κ b by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg hky.le (h := fun _ => -2 * (b + 2)) (by piece) (int_const _ _ _)
    (pc_cons hg (show y ≤ 1 - y by linarith) (h := fun _ => 2 * b) (by piece)
      (int_const _ _ _)
    (pc_one (show 1 - y ≤ 1 by linarith) (h := fun _ => 0) (by piece)
      (int_const _ _ _)))))).trans ?_
  ring

omit h2 in
theorem zt_top {y : ℝ} (hy : 1 / 2 ≤ y) : zt (shareDens 3) b (betS b) y ≤ 0 := by
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := 0) (b := 1) zero_le_one
    (f := fun x => -(betS b x * shareDens 3 x y * ((1 + b) * sg x y - 1))) (fun x => by
      have hb := (betS_strat b).2 x
      simp only [shareDens3, sg]
      split_ifs with h1 h3 h4 <;> first
        | (exfalso; obtain ⟨_, _, _⟩ := h1; linarith)
        | nlinarith [hb.1])
  rw [intervalIntegral.integral_neg] at h
  unfold zt; linarith

end zt

/-! ### The equilibrium and the value -/

section main
variable {b : ℝ} (h0 : 0 < b) (h2 : b < 2)
include h0 h2

omit h0 h2 in
theorem betS_low {x : ℝ} (hx : x < a b) : betS b x = 1 := by simp [betS, hx]
omit h0 h2 in
theorem betS_high {x : ℝ} (hx : κ b < x) : betS b x = 1 := by simp [betS, hx]
omit h0 h2 in
theorem betS_mid {x : ℝ} (h1 : a b ≤ x) (h3 : x ≤ κ b) : betS b x = 0 := by
  simp [betS, not_lt.2 h1, not_lt.2 h3]
omit h0 h2 in
theorem callS_low {y : ℝ} (hy : y ≤ d b) : callS b y = 0 := by simp [callS, not_lt.2 hy]
omit h0 h2 in
theorem callS_high {y : ℝ} (hy : d b < y) : callS b y = 1 := by simp [callS, hy]

omit h0 h2 in
theorem betS_pure (b x : ℝ) : betS b x = 0 ∨ betS b x = 1 := by
  unfold betS; split_ifs <;> simp
omit h0 h2 in
theorem callS_pure (b y : ℝ) : callS b y = 0 ∨ callS b y = 1 := by
  unfold callS; split_ifs <;> simp

/-- The first player's criterion: betting exactly below `a` and above `κ` is a best reply. -/
theorem crit1 : ∀ x ∈ Icc (0:ℝ) 1,
    (0 < Dt (shareDens 3) b (callS b) x → betS b x = 1) ∧
      (Dt (shareDens 3) b (callS b) x < 0 → betS b x = 0) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have ia := id_a h0 h2; have ik := id_κ h0 h2
  intro x ⟨hx0, hx1⟩
  rcases lt_or_ge x (d b) with hxd | hxd
  · rw [Dt_low h0 h2 hx0 hxd]
    rcases lt_or_ge x (a b) with hxa | hxa
    · exact ⟨fun _ => betS_low hxa, fun h => by nlinarith⟩
    · exact ⟨fun h => by nlinarith, fun _ => betS_mid hxa (by linarith)⟩
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [Dt_mid h0 h2 hxd hxh]
    rcases lt_or_ge (κ b) x with hxk | hxk
    · exact ⟨fun _ => betS_high hxk, fun h => by nlinarith⟩
    · exact ⟨fun h => by nlinarith, fun _ => betS_mid (by linarith) hxk⟩
  · refine ⟨fun _ => betS_high (by linarith), fun h => ?_⟩
    exfalso
    rcases le_or_gt x (1 - d b) with hx2 | hx2
    · rw [Dt_high h0 h2 hxh.le hx2] at h; nlinarith
    · rw [Dt_top h0 h2 hx2.le hx1] at h; linarith

/-- The second player's criterion: calling exactly above `d` is a best reply. -/
theorem crit2 : ∀ y ∈ Icc (0:ℝ) 1,
    (zt (shareDens 3) b (betS b) y < 0 → callS b y = 1) ∧
      (0 < zt (shareDens 3) b (betS b) y → callS b y = 0) := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  have id := id_d h0 h2
  intro y ⟨hy0, hy1⟩
  rcases lt_or_ge y (a b) with hya | hya
  · rw [zt_low h0 h2 hy0 hya]
    exact ⟨fun h => by nlinarith, fun _ => callS_low (by linarith)⟩
  rcases le_or_gt y (κ b) with hyk | hyk
  · rw [zt_mid h0 h2 hya hyk]
    rcases le_or_gt y (d b) with hyd | hyd
    · exact ⟨fun h => by nlinarith, fun _ => callS_low hyd⟩
    · exact ⟨fun _ => callS_high hyd, fun h => by nlinarith⟩
  refine ⟨fun _ => callS_high (by linarith), fun h => ?_⟩
  exfalso
  rcases le_or_gt y (1 / 2) with hyh | hyh
  · rw [zt_high h0 h2 hyk hyh] at h; nlinarith
  · linarith [zt_top h0 hyh.le]

theorem equilibrium : IsEquilibrium (shareDens 3) b (betS b) (callS b) :=
  isEquilibrium_of_criterion dens3 b (betS_strat b) (callS_strat b) (crit1 h0 h2) (crit2 h0 h2)

omit h0 h2 in
theorem W0_three : W0 (shareDens 3) = 0 := W0_eq_zero dens3 (shareDens_symm 3)

theorem value_eq : W (shareDens 3) b (betS b) (callS b) = V3 b := by
  have := a_pos h0 h2; have := a_lt_d h0 h2; have := d_lt_κ h0 h2; have := κ_lt_half h0 h2
  rw [W_eq_Dt dens3 b (betS_strat b) (callS_strat b), W0_three, zero_add]
  have hg := bm_beta_Dt dens3 b (betS_strat b) (callS_strat b)
  have e : ∫ x in (0:ℝ)..1, betS b x * Dt (shareDens 3) b (callS b) x =
      (2 * ((b + 2) * d b - b) * (a b - 0) + 2 * (b - 2) * ((a b ^ 2 - 0 ^ 2) / 2)) +
      (0 * (κ b - a b) +
      ((-(2 * b * (1 + d b))) * (1 / 2 - κ b) + 6 * b * (((1 / 2) ^ 2 - κ b ^ 2) / 2) +
      ((2 * b * (1 - d b)) * (1 - d b - 1 / 2) + (-(2 * b)) * (((1 - d b) ^ 2 - (1 / 2) ^ 2) / 2) +
      0 * (1 - (1 - d b))))) := by
    refine pc_cons hg (show (0:ℝ) ≤ a b by linarith)
      (h := fun x => 2 * ((b + 2) * d b - b) + 2 * (b - 2) * x)
      (fun x hx => by
        simp only
        rw [betS_low hx.2, Dt_low h0 h2 hx.1.le (by linarith [hx.2])]; ring)
      (int_lin _ _ _ _) ?_
    refine pc_cons hg (show a b ≤ κ b by linarith) (h := fun _ => 0)
      (fun x hx => by
        simp only
        rw [betS_mid hx.1.le hx.2.le]; ring)
      (int_const _ _ _) ?_
    refine pc_cons hg (show κ b ≤ 1 / 2 by linarith)
      (h := fun x => -(2 * b * (1 + d b)) + 6 * b * x)
      (fun x hx => by
        simp only
        rw [betS_high hx.1, Dt_mid h0 h2 (by linarith [hx.1]) hx.2.le]; ring)
      (int_lin _ _ _ _) ?_
    refine pc_cons hg (show (1:ℝ) / 2 ≤ 1 - d b by linarith)
      (h := fun x => 2 * b * (1 - d b) + (-(2 * b)) * x)
      (fun x hx => by
        simp only
        rw [betS_high (by linarith [hx.1]), Dt_high h0 h2 hx.1.le hx.2.le]; ring)
      (int_lin _ _ _ _) ?_
    exact pc_one (show 1 - d b ≤ 1 by linarith) (h := fun _ => 0)
      (fun x hx => by
        simp only
        rw [Dt_top h0 h2 hx.1.le hx.2.le]; ring)
      (int_const _ _ _)
  rw [e]
  have hQ := (Q_pos h0 h2).ne'
  have hV : V3 b = b * (2 - b) ^ 2 / Q b := rfl
  rw [hV]
  unfold a d κ
  generalize hq : Q b = q at hQ ⊢
  unfold Q at hq
  field_simp
  rw [← hq]
  ring

/-- **Theorem `thm:three`.**  For two of three shares and `0 < b < 2`: `a < d < κ < 1/2`; the
pure strategies "bet iff `x < a` or `x > κ`" and "call iff `y > d`" form an equilibrium; the
first guarantees `V = b(2-b)²/(12+20b-b²)` against every strategy, the second concedes at most
`V` against every strategy, and `V` is the value. -/
theorem thm_three :
    a b < d b ∧ d b < κ b ∧ κ b < 1 / 2 ∧
    IsEquilibrium (shareDens 3) b (betS b) (callS b) ∧
    W (shareDens 3) b (betS b) (callS b) = V3 b ∧
    Guarantees (shareDens 3) b (betS b) (V3 b) ∧
    Concedes (shareDens 3) b (callS b) (V3 b) ∧
    IsValue (shareDens 3) b (V3 b) := by
  have he := equilibrium h0 h2
  have hv := value_eq h0 h2
  have := he.isValue
  rw [hv] at this
  exact ⟨a_lt_d h0 h2, d_lt_κ h0 h2, κ_lt_half h0 h2, he, hv, this⟩

end main

/-! ### The remarks after the theorem -/

/-- For `b = 1` the cut points are `2/31`, `11/31`, `14/31` and the value is `1/31`. -/
theorem b_one : a 1 = 2 / 31 ∧ d 1 = 11 / 31 ∧ κ 1 = 14 / 31 ∧ V3 1 = 1 / 31 := by
  unfold a d κ V3 Q; norm_num

/-- The cubic `b³ - 38b² - 36b + 24` whose root in `(0,2)` is the best bet. -/
def pb (b : ℝ) : ℝ := b ^ 3 - 38 * b ^ 2 - 36 * b + 24

theorem pb_strictAnti : StrictAntiOn pb (Icc 0 2) := by
  intro x ⟨hx0, hx2⟩ y ⟨hy0, hy2⟩ hxy
  unfold pb
  have : x ^ 3 - 38 * x ^ 2 - 36 * x + 24 - (y ^ 3 - 38 * y ^ 2 - 36 * y + 24) =
    (y - x) * (36 + 38 * (x + y) - (x ^ 2 + x * y + y ^ 2)) := by ring
  have h1 : 0 < y - x := by linarith
  have h2 : 0 < 36 + 38 * (x + y) - (x ^ 2 + x * y + y ^ 2) := by nlinarith
  nlinarith

theorem den_pos {b : ℝ} (h0 : 0 ≤ b) (h2 : b ≤ 2) : 0 < 12 + 20 * b - b ^ 2 := by nlinarith

/-- `dV/db = (2-b)(b³ - 38b² - 36b + 24)/Q²`. -/
theorem hasDerivAt_V3 {b : ℝ} (h : 12 + 20 * b - b ^ 2 ≠ 0) :
    HasDerivAt V3 ((2 - b) * pb b / (12 + 20 * b - b ^ 2) ^ 2) b := by
  have hn := (hasDerivAt_id' b).mul (((hasDerivAt_const b (2:ℝ)).sub (hasDerivAt_id' b)).pow 2)
  have hd := (((hasDerivAt_id' b).const_mul (20:ℝ)).const_add (12:ℝ)).sub (hasDerivAt_pow 2 b)
  have e : V3 = fun b => b * (2 - b) ^ 2 / (12 + 20 * b - b ^ 2) := rfl
  rw [e]
  convert hn.div hd h using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  unfold pb; push_cast; field_simp; ring

/-- The best bet: the cubic has exactly one root `b₀` in `(0,2)`, `0.45281402 < b₀ < 0.45281403`
(so `b₀ = 0.4528` to four places), and `b₀` is the unique maximiser of the value
`b(2-b)²/(12+20b-b²)` over `0 < b < 2`; the maximal value lies in `(0.051984, 0.051985)`, which is
`0.05198` to five places. -/
theorem best_bet : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < 2 ∧ pb b₀ = 0 ∧
    (∀ b, 0 < b → b < 2 → pb b = 0 → b = b₀) ∧
    (∀ b, 0 < b → b < 2 → b ≠ b₀ → V3 b < V3 b₀) ∧
    45281402 / 100000000 < b₀ ∧ b₀ < 45281403 / 100000000 ∧
    51984 / 1000000 < V3 b₀ ∧ V3 b₀ < 51985 / 1000000 := by
  have hcont : Continuous pb := by unfold pb; fun_prop
  have hl : 0 < pb (45281402 / 100000000 : ℝ) := by simp only [pb]; norm_num
  have hu : pb (45281403 / 100000000 : ℝ) < 0 := by simp only [pb]; norm_num
  obtain ⟨b₀, ⟨hb1, hb2⟩, hb⟩ : ∃ b₀ ∈ Icc (45281402 / 100000000 : ℝ) (45281403 / 100000000 : ℝ), pb b₀ = 0 :=
    intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨hu.le, hl.le⟩
  have hl0 : 0 < (45281402 / 100000000 : ℝ) := by norm_num
  have hu2 : (45281403 / 100000000 : ℝ) < 2 := by norm_num
  have hb1' : (45281402 / 100000000 : ℝ) < b₀ := lt_of_le_of_ne hb1 (by rintro rfl; linarith)
  have hb2' : b₀ < (45281403 / 100000000 : ℝ) := lt_of_le_of_ne hb2 (by rintro rfl; linarith)
  have hb0 : 0 < b₀ := by linarith
  have hb02 : b₀ < 2 := by linarith
  have huniq : ∀ b, 0 < b → b < 2 → pb b = 0 → b = b₀ := by
    intro b h0 h2 hp
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := pb_strictAnti ⟨h0.le, h2.le⟩ ⟨hb0.le, hb02.le⟩ h; linarith
    · have := pb_strictAnti ⟨hb0.le, hb02.le⟩ ⟨h0.le, h2.le⟩ h; linarith
  have hderiv : ∀ x, 0 ≤ x → x ≤ 2 →
      deriv V3 x = (2 - x) * pb x / (12 + 20 * x - x ^ 2) ^ 2 := fun x h0 h2 =>
    (hasDerivAt_V3 (den_pos h0 h2).ne').deriv
  have hcV : ∀ p q : ℝ, 0 ≤ p → q ≤ 2 → ContinuousOn V3 (Icc p q) := by
    intro p q hp hq x hx
    exact (hasDerivAt_V3 (den_pos (hp.trans hx.1) (hx.2.trans hq)).ne').continuousAt
      |>.continuousWithinAt
  have hinc : StrictMonoOn V3 (Icc 0 b₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b₀) (hcV 0 b₀ le_rfl hb02.le) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [hderiv x hx.1.le (by linarith [hx.2])]
    have hp : 0 < pb x := by
      have := pb_strictAnti ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hb0.le, hb02.le⟩ hx.2; linarith
    have hq := den_pos hx.1.le (by linarith [hx.2])
    exact div_pos (mul_pos (by linarith [hx.2]) hp) (by positivity)
  have hdec : StrictAntiOn V3 (Icc b₀ 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc b₀ 2) (hcV b₀ 2 hb0.le le_rfl) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [hderiv x (by linarith [hx.1]) hx.2.le]
    have hp : pb x < 0 := by
      have := pb_strictAnti ⟨hb0.le, hb02.le⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1; linarith
    have hq := den_pos (by linarith [hx.1]) hx.2.le
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.2]) hp) (by positivity)
  refine ⟨b₀, hb0, hb02, hb, huniq, fun b h0 h2 hne => ?_, hb1', hb2', ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact hinc ⟨h0.le, h.le⟩ ⟨hb0.le, le_rfl⟩ h
    · exact hdec ⟨le_rfl, hb02.le⟩ ⟨h.le, h2.le⟩ h
  · -- lower bound: `V3 (45281402 / 100000000 : ℝ) < V3 b₀` and a numerical bound on `V3 (45281402 / 100000000 : ℝ)`
    have h1 : V3 (45281402 / 100000000 : ℝ) < V3 b₀ := hinc ⟨hl0.le, hb1'.le⟩ ⟨hb0.le, le_rfl⟩ hb1'
    have h2 : 51984 / 1000000 < V3 (45281402 / 100000000 : ℝ) := by simp only [V3]; norm_num
    linarith
  · -- upper bound: `b₀ (2-b₀)² ≤ (45281403 / 100000000 : ℝ) (2-(45281402 / 100000000 : ℝ))²` and `12 + 20 b₀ - b₀² ≥ 12 + 20 (45281402 / 100000000 : ℝ) - l²`
    have hD := den_pos hb0.le hb02.le
    unfold V3
    rw [div_lt_iff₀ hD]
    have e1 : b₀ * (2 - b₀) ^ 2 ≤ (45281403 / 100000000 : ℝ) * (2 - (45281402 / 100000000 : ℝ)) ^ 2 := by
      have : (2 - b₀) ^ 2 ≤ (2 - (45281402 / 100000000 : ℝ)) ^ 2 := by nlinarith
      exact mul_le_mul hb2'.le this (sq_nonneg _) (by linarith)
    have e2 : 12 + 20 * (45281402 / 100000000 : ℝ) - (45281402 / 100000000 : ℝ) ^ 2 ≤ 12 + 20 * b₀ - b₀ ^ 2 := by nlinarith
    have e3 : (45281403 / 100000000 : ℝ) * (2 - (45281402 / 100000000 : ℝ)) ^ 2 < 51985 / 1000000 * (12 + 20 * (45281402 / 100000000 : ℝ) - (45281402 / 100000000 : ℝ) ^ 2) := by
      norm_num
    nlinarith

end

end VNGeneral.SharesThree
