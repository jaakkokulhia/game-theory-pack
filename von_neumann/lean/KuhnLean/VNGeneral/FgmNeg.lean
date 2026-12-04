import KuhnLean.VNGeneral.FgmNegZeta

/-!
# Theorem `thm:fgm`(c) and (d): the equilibrium for negative dependence

Hands with the Farlie–Gumbel–Morgenstern density `h(x,y) = 1 + θ(1-2x)(1-2y)`,
`-1 ≤ θ < 0`, bet `b > 0`. With `d*` the zero of `ζ` (part (b)) and `a₀ < a < d* < κ` the
numbers of part (a) for `d*`:

* (c) the first player betting exactly with the hands of `(a₀,a) ∪ (κ,1]` and the second player
  calling exactly with the hands above `d*` form an equilibrium, certified by the value
  `V = ∫_S Δ_{d*}`; every equilibrium agrees with it almost everywhere.
* (d) the first player bets with the lowest hands (`a₀ = 0`) iff `(b+2)(1-d*)(1-θd*) ≤ 2`.
-/

namespace VNGeneral.FgmNeg

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmNegReply
  VNGeneral.FgmNegCubic VNGeneral.FgmNegZeta

noncomputable section

open Classical in
/-- The calling level `d*`, the zero of `ζ` in `(0,1)`. -/
def dstar (θ b : ℝ) : ℝ := if h : ∃ d, d ∈ Ioo (0:ℝ) 1 ∧ ζ θ b d = 0 then h.choose else 1 / 2

lemma dstar_spec {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    dstar θ b ∈ Ioo (0:ℝ) 1 ∧ ζ θ b (dstar θ b) = 0 := by
  have h := (ζ_existsUnique_zero hθ hθ0 hb).exists
  unfold dstar
  simp only [h, dite_true]
  exact h.choose_spec

/-- `a₀`, `a`, `κ` belonging to `d*`. -/
def a₀s (θ b : ℝ) : ℝ := a₀f θ b (dstar θ b)
def as (θ b : ℝ) : ℝ := af θ b (dstar θ b)
def κs (θ b : ℝ) : ℝ := κf θ b (dstar θ b)

/-- The first player's equilibrium strategy: bet exactly with the hands of `(a₀,a) ∪ (κ,1]`. -/
def βstar (θ b : ℝ) : ℝ → ℝ := betS (a₀s θ b) (as θ b) (κs θ b)

/-- The second player's equilibrium strategy: call exactly with the hands above `d*`. -/
def γstar (θ b : ℝ) : ℝ → ℝ := callAbove (dstar θ b)

/-- The value: the integral of `Δ_{d*}` over the first player's betting hands. -/
def V (θ b : ℝ) : ℝ := ∫ x, βstar θ b x * Δd θ b (dstar θ b) x ∂μ

/-- On `(0,1] \ {d}`, betting exactly with `(a₀,a) ∪ (κ,1]` is betting exactly where
`Δ_d > 0`. -/
lemma betS_eq_ind {θ b d a₀ a κ x : ℝ} (S : RootSpec θ b d a₀ a κ) (hx : x ∈ Icc (0:ℝ) 1)
    (hx0 : x ≠ 0) (hxd : x ≠ d) :
    betS a₀ a κ x = if 0 < Δd θ b d x then 1 else 0 := by
  obtain ⟨h0, h01, had, _, hiff, hκd, hκ1, hκiff⟩ := S
  have hdκ : d < κ := lt_of_le_of_lt (le_max_left _ _) hκd
  have hx0' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  unfold betS
  rcases lt_or_gt_of_ne hxd with hlt | hgt
  · have hκx : ¬ κ < x := by linarith
    by_cases hc : a₀ < x ∧ x < a
    · simp [hc, (hiff x hx0' hlt).mpr hc]
    · have : ¬ 0 < Δd θ b d x := fun h => hc ((hiff x hx0' hlt).mp h)
      simp [hc, hκx, this]
  · have hn : ¬ (a₀ < x ∧ x < a) := fun h => by linarith [h.2]
    by_cases hc : κ < x
    · simp [hc, (hκiff x hgt hx.2).mpr hc]
    · have : ¬ 0 < Δd θ b d x := fun h => hc ((hκiff x hgt hx.2).mp h)
      simp [hn, hc, this]

/-- The hands where `Δ_d` vanishes form a null set. -/
lemma ae_Δd_ne_zero {θ b d : ℝ} (hθ0 : θ < 0) (hb : 0 < b) :
    ∀ᵐ x ∂μ, x ≠ d → Δd θ b d x ≠ 0 := by
  have hpz := cub_zeros_finite (c₂ := 6 * θ)
    (c₁ := -2 * (1 + θ) - (b + 2) * (1 - d) * (2 * θ * d))
    (c₀ := 2 - (b + 2) * (1 - d) * (1 - θ * d)) (by linarith : (-4 * θ) ≠ 0)
  have hqz := cub_zeros_finite (c₂ := 6 * b * θ)
    (c₁ := b * (-2 * (1 + θ)) - b * (1 - d) * (2 * θ * d))
    (c₀ := b * (2 - (1 - d) * (1 - θ * d))) (by nlinarith : (-4 * b * θ) ≠ 0)
  have hE := (hpz.union hqz).measure_zero (volume : Measure ℝ)
  have hae := (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hE
  unfold μ
  refine ae_restrict_of_ae ?_
  filter_upwards [hae] with x hx _
  simp only [mem_union, mem_ofPred_eq, not_or] at hx
  obtain ⟨hpx, hqx⟩ := hx
  rw [← pfun_eq_cub] at hpx
  rw [← neg_qfun_eq_cub, neg_eq_zero] at hqx
  unfold Δd
  split_ifs
  · exact hpx
  · exact hqx

/-- The data of the equilibrium: `0 ≤ a₀ < a < d* < κ < 1`, `a₀ + a ≤ 1`, `ℓ(d*) = 0`. -/
lemma star_facts {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    RootSpec θ b (dstar θ b) (a₀s θ b) (as θ b) (κs θ b) ∧ a₀s θ b < as θ b ∧
      dstar θ b < κs θ b ∧ ell θ b (a₀s θ b) (as θ b) (κs θ b) (dstar θ b) = 0 := by
  obtain ⟨hd, hz⟩ := dstar_spec hθ hθ0 hb
  have S := rt_spec hθ hθ0 hb hd.1 hd.2
  have hell : ell θ b (a₀s θ b) (as θ b) (κs θ b) (dstar θ b) = 0 := by
    rw [← hz, ζ_eq_ell]; rfl
  refine ⟨S, ?_, ?_, hell⟩
  · obtain ⟨h0, h01, had, _, _, hκd, hκ1, _⟩ := S
    refine lt_of_le_of_ne h01 (fun heq => ?_)
    have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hκ0 : 0 < κs θ b := lt_of_le_of_lt (le_max_left _ _) hκd |>.trans' hd.1
    unfold ell at hell
    rw [show a₀s θ b = as θ b from heq, P_self] at hell
    have e : P θ (dstar θ b) (κs θ b) 1 =
        (1 - κs θ b) * (1 - θ * (1 - 2 * dstar θ b) * κs θ b) := by unfold P g; ring
    have h1 : θ * (1 - 2 * dstar θ b) ≤ 1 := by
      have := mul3_le_one hθ1 (abs_one_sub_two_mul_le hd.1.le hd.2.le)
        (by norm_num : |(1:ℝ)| ≤ 1)
      linarith
    have h2 : θ * (1 - 2 * dstar θ b) * κs θ b ≤ κs θ b := by nlinarith
    have hκ1s : κs θ b < 1 := hκ1
    have : 0 < P θ (dstar θ b) (κs θ b) 1 := by
      rw [e]; apply mul_pos <;> nlinarith
    have := mul_pos hb this
    linarith
  · exact lt_of_le_of_lt (le_max_left _ _) S.2.2.2.2.2.1

/-- The sign of the second player's comparison against `S`: positive below `d*`, negative
above. -/
lemma z_sign {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) :
    (y < dstar θ b → 0 < z θ b (βstar θ b) y) ∧ (dstar θ b < y → z θ b (βstar θ b) y < 0) := by
  obtain ⟨S, hlt, hdκ, hell⟩ := star_facts hθ hθ0 hb
  obtain ⟨h0, _, had, hsum, _, _, hκ1, _⟩ := S
  obtain ⟨_, _, hanti, hzle, hzeq, hzge, _⟩ :=
    fgm_reply hθ hθ0 hb h0 hlt (by linarith) hκ1 hsum
  refine ⟨fun hyd => ?_, fun hyd => ?_⟩
  · have hl : 0 < ell θ b (a₀s θ b) (as θ b) (κs θ b) y := by rw [← hell]; exact hanti hyd
    unfold βstar
    rcases le_total y (as θ b) with hya | hya
    · exact lt_of_lt_of_le hl (hzle y hy hya)
    · rw [hzeq y hy hya (by linarith)]; exact hl
  · have hl : ell θ b (a₀s θ b) (as θ b) (κs θ b) y < 0 := by rw [← hell]; exact hanti hyd
    unfold βstar
    rcases le_total y (κs θ b) with hyk | hyk
    · rw [hzeq y hy (by linarith) hyk]; exact hl
    · exact lt_of_le_of_lt (hzge y hy hyk) hl

/-- Against calling above `d*`, `(β* - β) Δ ≥ 0` almost everywhere. -/
lemma bet_gap_nonneg {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) {β : ℝ → ℝ}
    (hβ : IsStrategy β) :
    ∀ᵐ x ∂μ, 0 ≤ (βstar θ b x - β x) * Δ θ b (γstar θ b) x ∧
      Δ θ b (γstar θ b) x = Δd θ b (dstar θ b) x ∧
      βstar θ b x = if 0 < Δd θ b (dstar θ b) x then 1 else 0 := by
  obtain ⟨S, _, _, _⟩ := star_facts hθ hθ0 hb
  obtain ⟨hd, _⟩ := dstar_spec hθ hθ0 hb
  filter_upwards [ae_mem_μ, ae_ne_μ 0, ae_ne_μ (dstar θ b)] with x hx hx0 hxd
  have hΔ : Δ θ b (γstar θ b) x = Δd θ b (dstar θ b) x :=
    Δ_callAbove θ b hd.1.le hd.2.le hx hxd
  have hβs : βstar θ b x = if 0 < Δd θ b (dstar θ b) x then 1 else 0 := betS_eq_ind S hx hx0 hxd
  refine ⟨?_, hΔ, hβs⟩
  rw [hΔ, hβs]
  have := hβ.2 x
  split_ifs with hc
  · nlinarith
  · push Not at hc; nlinarith

/-- Against `S`, `(γ - γ*) z ≥ 0` almost everywhere. -/
lemma call_gap_nonneg {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) {γ : ℝ → ℝ}
    (hγ : IsStrategy γ) :
    ∀ᵐ y ∂μ, 0 ≤ (γ y - γstar θ b y) * z θ b (βstar θ b) y ∧
      (y ≠ dstar θ b → z θ b (βstar θ b) y ≠ 0) := by
  filter_upwards [ae_mem_μ] with y hy
  obtain ⟨hlo, hhi⟩ := z_sign hθ hθ0 hb hy
  have := hγ.2 y
  unfold γstar callAbove
  refine ⟨?_, fun hne => ?_⟩
  · split_ifs with hc
    · nlinarith [hhi hc]
    · rcases eq_or_lt_of_le (not_lt.mp hc) with heq | hlt
      · rw [heq]
        -- at `y = d*` the comparison is `ℓ(d*) = 0`
        obtain ⟨S, hlt', hdκ, hell⟩ := star_facts hθ hθ0 hb
        obtain ⟨h0, _, had, hsum, _, _, hκ1, _⟩ := S
        obtain ⟨_, _, _, _, hzeq, _, _⟩ := fgm_reply hθ hθ0 hb h0 hlt' (by linarith) hκ1 hsum
        rw [heq] at hy
        unfold βstar
        rw [hzeq _ hy had.le hdκ.le, hell]; simp
      · nlinarith [hlo hlt]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlo hlt).ne'
    · exact (hhi hgt).ne

/-- **Theorem `thm:fgm`(c).** For `-1 ≤ θ < 0` and `b > 0`: with `d*` the zero of `ζ` and
`a₀ < a < d* < κ` its numbers from part (a), the pure strategies "bet exactly with the hands of
`(a₀,a) ∪ (κ,1]`" and "call exactly with the hands above `d*`" form an equilibrium; the first
guarantees `V = ∫_S Δ_{d*}` against every strategy and the second concedes at most `V` against
every strategy; and every equilibrium agrees with this one almost everywhere. -/
theorem fgm_c {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    a₀s θ b < as θ b ∧ as θ b < dstar θ b ∧ dstar θ b < κs θ b ∧
    (∀ x, βstar θ b x = 0 ∨ βstar θ b x = 1) ∧ (∀ y, γstar θ b y = 0 ∨ γstar θ b y = 1) ∧
    (∀ γ, IsStrategy γ → V θ b ≤ W θ b (βstar θ b) γ) ∧
    (∀ β, IsStrategy β → W θ b β (γstar θ b) ≤ V θ b) ∧
    W θ b (βstar θ b) (γstar θ b) = V θ b ∧
    IsEquilibrium θ b (βstar θ b) (γstar θ b) ∧
    (∀ β γ, IsEquilibrium θ b β γ →
      (∀ᵐ x ∂μ, β x = βstar θ b x) ∧ (∀ᵐ y ∂μ, γ y = γstar θ b y)) := by
  obtain ⟨S, hlt, hdκ, hell⟩ := star_facts hθ hθ0 hb
  have had : as θ b < dstar θ b := S.2.2.1
  have hβs : IsStrategy (βstar θ b) := isStrategy_betS _ _ _
  have hγs : IsStrategy (γstar θ b) := isStrategy_callAbove _
  -- the value is attained
  have hval : W θ b (βstar θ b) (γstar θ b) = V θ b := by
    rw [W_eq_bet θ b hβs hγs, W0_eq_zero, zero_add, V]
    refine integral_congr_ae ?_
    filter_upwards [bet_gap_nonneg hθ hθ0 hb hβs] with x hx
    rw [hx.2.1]
  -- the second player concedes at most `V`
  have hsecond : ∀ β, IsStrategy β → W θ b β (γstar θ b) ≤ V θ b := by
    intro β hβ
    rw [← hval, ← sub_nonneg, W_sub_W_bet θ b hβ hβs hγs]
    exact integral_nonneg_of_ae ((bet_gap_nonneg hθ hθ0 hb hβ).mono fun x hx => hx.1)
  -- the first player guarantees `V`
  have hfirst : ∀ γ, IsStrategy γ → V θ b ≤ W θ b (βstar θ b) γ := by
    intro γ hγ
    rw [← hval, ← sub_nonneg, W_sub_W_call θ b hβs hγs hγ]
    exact integral_nonneg_of_ae ((call_gap_nonneg hθ hθ0 hb hγ).mono fun x hx => hx.1)
  have hpureβ : ∀ x, βstar θ b x = 0 ∨ βstar θ b x = 1 := by
    intro x; unfold βstar betS; split_ifs <;> simp
  have hpureγ : ∀ y, γstar θ b y = 0 ∨ γstar θ b y = 1 := by
    intro y; unfold γstar callAbove; split_ifs <;> simp
  refine ⟨hlt, had, hdκ, hpureβ, hpureγ, hfirst, hsecond, hval,
    ⟨hβs, hγs, fun β' hβ' => by rw [hval]; exact hsecond β' hβ',
      fun γ' hγ' => by rw [hval]; exact hfirst γ' hγ'⟩, ?_⟩
  -- uniqueness
  rintro β γ ⟨hβ, hγ, hbr1, hbr2⟩
  have e1 : W θ b β (γstar θ b) = V θ b := by
    have := hbr1 (βstar θ b) hβs
    have := hfirst γ hγ
    have := hbr2 (γstar θ b) hγs
    have := hsecond β hβ
    linarith
  have e2 : W θ b (βstar θ b) γ = V θ b := by
    have := hbr1 (βstar θ b) hβs
    have := hfirst γ hγ
    have := hbr2 (γstar θ b) hγs
    have := hsecond β hβ
    linarith
  constructor
  · have hzero : ∫ x, (βstar θ b x - β x) * Δ θ b (γstar θ b) x ∂μ = 0 := by
      rw [← W_sub_W_bet θ b hβ hβs hγs, hval, e1, sub_self]
    have hint : Integrable (fun x => (βstar θ b x - β x) * Δ θ b (γstar θ b) x) μ := by
      refine ((integrable_bet θ b hβs hγs).sub (integrable_bet θ b hβ hγs)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      ((bet_gap_nonneg hθ hθ0 hb hβ).mono fun x hx => hx.1) hint).mp hzero
    filter_upwards [hae, bet_gap_nonneg hθ hθ0 hb hβ, ae_Δd_ne_zero (d := dstar θ b) hθ0 hb,
      ae_ne_μ (dstar θ b)] with x hx hx2 hx3 hxd
    have hΔ0 : Δ θ b (γstar θ b) x ≠ 0 := by rw [hx2.2.1]; exact hx3 hxd
    have : βstar θ b x - β x = 0 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact h
      · exact absurd h hΔ0
    linarith
  · have hzero : ∫ y, (γ y - γstar θ b y) * z θ b (βstar θ b) y ∂μ = 0 := by
      rw [← W_sub_W_call θ b hβs hγs hγ, hval, e2, sub_self]
    have hint : Integrable (fun y => (γ y - γstar θ b y) * z θ b (βstar θ b) y) μ := by
      refine ((integrable_call θ b hβs hγ).sub (integrable_call θ b hβs hγs)).congr
        (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply]; ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      ((call_gap_nonneg hθ hθ0 hb hγ).mono fun y hy => hy.1) hint).mp hzero
    filter_upwards [hae, call_gap_nonneg hθ hθ0 hb hγ, ae_ne_μ (dstar θ b)] with y hy hy2 hyd
    have : γ y - γstar θ b y = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · exact h
      · exact absurd h (hy2.2 hyd)
    linarith

/-- The value of the game is the integral of `Δ_{d*}` over the first player's betting hands,
`V = ∫_{(a₀,a)} Δ_{d*} + ∫_{(κ,1)} Δ_{d*}` (with `W₀ = 0`). -/
theorem V_eq_integral_betting {θ b : ℝ} :
    V θ b = ∫ x in (0:ℝ)..1, βstar θ b x * Δd θ b (dstar θ b) x := by
  rw [V, integral_μ_eq]

end

end VNGeneral.FgmNeg
