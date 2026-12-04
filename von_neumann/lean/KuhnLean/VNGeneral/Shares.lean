import KuhnLean.VNGeneral.SharesThree

/-!
# `N` shares: Proposition `prop:shares`

The hands are two coordinates `X = X₁`, `Y = X₂` of a point distributed uniformly on the simplex
in `ℝᴺ`.  For `N ≥ 3` they have the joint density `shareDens N`; for `N = 2` the hand `X` is
uniform on `[0,1]` and `Y = 1 - X` (no joint density), and the payoff is `W2` below.

Proposition `prop:shares`: the value is zero if and only if `b ≥ 2^(N-1) - 2`, and then betting
exactly with the hands above `1/2` and calling exactly with the hands above `1/2` form an
equilibrium in pure strategies.

For `b < 2^(N-1) - 2` the note argues with the existence of an optimal strategy of the second
player (Sion's minimax theorem).  Here a stronger statement is proved without it: an explicit
strategy of the first player guarantees a positive amount `ε` against every strategy of the second
(`shares_pos`), so the lower value, hence any value, is positive.
-/

namespace VNGeneral.Shares

open MeasureTheory Set Function intervalIntegral VNGeneral.SharesGame

noncomputable section

/-- Bet (or call) exactly with the hands above `1/2`. -/
def half (t : ℝ) : ℝ := if 1 / 2 < t then 1 else 0

theorem half_strat : IsStrat half := by
  refine ⟨?_, fun x => ?_⟩
  · unfold half
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  · unfold half; split_ifs <;> norm_num

theorem half_pure (t : ℝ) : half t = 0 ∨ half t = 1 := by unfold half; split_ifs <;> simp

/-! ### Two shares -/

/-- The first player's expected winnings for two shares: `X` uniform on `[0,1]`, `Y = 1 - X`. -/
def W2 (b : ℝ) (β γ : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, pay b (β x) (γ (1 - x)) x (1 - x)

theorem bm_pay2 (b : ℝ) {β γ : ℝ → ℝ} (hβ : IsStrat β) (hγ : IsStrat γ) :
    BM (fun x => pay b (β x) (γ (1 - x)) x (1 - x)) := by
  refine ⟨?_, 4 + |b|, fun x => ?_⟩
  · have h1 : Measurable (fun x : ℝ => sg x (1 - x)) :=
      measurable_sg.comp (measurable_id.prodMk (measurable_const.sub measurable_id))
    have h2 : Measurable (fun x : ℝ => γ (1 - x)) :=
      hγ.1.comp (measurable_const.sub measurable_id)
    unfold pay
    exact ((measurable_const.sub hβ.1).mul h1).add (hβ.1.mul ((measurable_const.sub h2).add
      (h2.mul (measurable_const.mul h1))))
  · show |pay b (β x) (γ (1 - x)) x (1 - x)| ≤ _
    rw [pay_eq]
    have := abs_sg_le x (1 - x)
    have := abs_dpay_le b (hγ.2 (1 - x)) x (1 - x)
    have := abs_strat_le hβ x
    calc |sg x (1 - x) + β x * dpay b (γ (1 - x)) x (1 - x)|
        ≤ |sg x (1 - x)| + |β x| * |dpay b (γ (1 - x)) x (1 - x)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 1 * (3 + |b|) := by gcongr
      _ = 4 + |b| := by ring

theorem IsStrat.bm {β : ℝ → ℝ} (hβ : IsStrat β) : BM β := ⟨hβ.1, 1, abs_strat_le hβ⟩

theorem bm_comp_sub {γ : ℝ → ℝ} (hγ : IsStrat γ) : BM (fun x => γ (1 - x)) :=
  ⟨hγ.1.comp (measurable_const.sub measurable_id), 1, fun _ => abs_strat_le hγ _⟩

/-- Against "call above `1/2`" the first player wins at most `0` (two shares). -/
theorem two_concedes {b : ℝ} (hb : 0 ≤ b) {β : ℝ → ℝ} (hβ : IsStrat β) : W2 b β half ≤ 0 := by
  have hg := bm_pay2 b hβ half_strat
  unfold W2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.ii 0 (1 / 2)) (hg.ii (1 / 2) 1)]
  have e1 : ∫ x in (0:ℝ)..1 / 2, pay b (β x) (half (1 - x)) x (1 - x) =
      ∫ x in (0:ℝ)..1 / 2, (-1 - b * β x) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [pay, half, sg]; split_ifs <;> first | (exfalso; linarith) | ring)
  have e2 : ∫ x in (1 / 2 : ℝ)..1, pay b (β x) (half (1 - x)) x (1 - x) =
      ∫ x in (1 / 2 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [pay, half, sg]; split_ifs <;> first | (exfalso; linarith) | ring)
  have i1 : ∫ x in (0:ℝ)..1 / 2, (-1 - b * β x) ≤ ∫ x in (0:ℝ)..1 / 2, (-1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const.sub (((IsStrat.bm hβ).ii 0 (1 / 2)).const_mul b)) intervalIntegrable_const
      (fun x _ => by nlinarith [(hβ.2 x).1])
  rw [e1, e2]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at i1 ⊢
  linarith

/-- "Bet above `1/2`" guarantees the first player at least `0` (two shares). -/
theorem two_guarantees {b : ℝ} (hb : 0 ≤ b) {γ : ℝ → ℝ} (hγ : IsStrat γ) : 0 ≤ W2 b half γ := by
  have hg := bm_pay2 b half_strat hγ
  unfold W2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.ii 0 (1 / 2)) (hg.ii (1 / 2) 1)]
  have e1 : ∫ x in (0:ℝ)..1 / 2, pay b (half x) (γ (1 - x)) x (1 - x) =
      ∫ x in (0:ℝ)..1 / 2, (-1 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [pay, half, sg]; split_ifs <;> first | (exfalso; linarith) | ring)
  have e2 : ∫ x in (1 / 2 : ℝ)..1, pay b (half x) (γ (1 - x)) x (1 - x) =
      ∫ x in (1 / 2 : ℝ)..1, (1 + b * γ (1 - x)) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [pay, half, sg]; split_ifs <;> first | (exfalso; linarith) | ring)
  have i2 : ∫ x in (1 / 2 : ℝ)..1, (1 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, (1 + b * γ (1 - x)) :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_const.add (((bm_comp_sub hγ).ii (1 / 2) 1).const_mul b))
      (fun x _ => by nlinarith [(hγ.2 (1 - x)).1])
  rw [e1, e2]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at i2 ⊢
  linarith

/-- **Proposition `prop:shares`, `N = 2`.**  For every bet `b ≥ 0` (and `2^(2-1) - 2 = 0`), betting
exactly above `1/2` and calling exactly above `1/2` form an equilibrium in pure strategies: the
first guarantees `0` against every strategy, the second concedes at most `0` against every
strategy, and the payoff is `0`. -/
theorem shares_two {b : ℝ} (hb : 0 ≤ b) :
    (∀ γ, IsStrat γ → 0 ≤ W2 b half γ) ∧ (∀ β, IsStrat β → W2 b β half ≤ 0) ∧
      W2 b half half = 0 := by
  refine ⟨fun γ hγ => two_guarantees hb hγ, fun β hβ => two_concedes hb hβ, ?_⟩
  exact le_antisymm (two_concedes hb half_strat) (two_guarantees hb half_strat)

/-! ### `N ≥ 3` shares: the density in terms of `k = N - 3` -/

theorem shareDensK (k : ℕ) (x y : ℝ) : shareDens (k + 3) x y =
    if 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 then ((k:ℝ) + 2) * ((k:ℝ) + 1) * (1 - x - y) ^ k else 0 := by
  unfold shareDens
  rw [Nat.add_sub_cancel]
  push_cast
  split_ifs <;> ring

theorem int_cpow (C c p q : ℝ) (k : ℕ) :
    ∫ t in p..q, C * (c - t) ^ k = C * (((c - p) ^ (k + 1) - (c - q) ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_const_mul, int_pow_sub]

/-- The closing tactic for one piece of a piecewise integrand. -/
macro "piece" : tactic => `(tactic| (
  intro t ht
  obtain ⟨_, _⟩ := ht
  simp only [shareDensK, half, dpay, sg]
  split_ifs <;> first
    | (exfalso; linarith)
    | (exfalso; obtain ⟨_, _, _⟩ := ‹_ ∧ _ ∧ _›; linarith)
    | (exfalso; apply ‹¬(_ ∧ _ ∧ _)›; exact ⟨by linarith, by linarith, by linarith⟩)
    | ring))

section K
variable (k : ℕ) (b : ℝ)

theorem Dt_half_low {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    Dt (shareDens (k + 3)) b half x =
      ((k:ℝ) + 2) * (1 / 2 - x) ^ (k + 1) * (2 ^ (k + 2) - 2 - b) := by
  have hg := bm_Dt (shareDens_dens (N := k + 3) (by omega)) b half_strat x
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  refine (pc_cons hg hx0 (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_cons hg hx.le (h := fun t => (2 * ((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - x) - t) ^ k)
      (by piece) (int_cpow _ _ _ _ _)
    (pc_cons hg (show 1 / 2 ≤ 1 - x by linarith)
      (h := fun t => (-b * ((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - x) - t) ^ k) (by piece)
      (int_cpow _ _ _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece)
      (int_const _ _ _))))).trans ?_
  rw [show (1:ℝ) - x - x = 2 * (1 / 2 - x) by ring, show (1:ℝ) - x - 1 / 2 = 1 / 2 - x by ring,
    sub_self, zero_pow (Nat.succ_ne_zero k), mul_pow, pow_succ 2 (k + 1)]
  field_simp
  ring

theorem Dt_half_high {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Dt (shareDens (k + 3)) b half x = 0 := by
  have hg := bm_Dt (shareDens_dens (N := k + 3) (by omega)) b half_strat x
  refine (pc_cons hg (show 0 ≤ 1 - x by linarith) (h := fun _ => 0) (by piece) (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece)
      (int_const _ _ _))).trans ?_
  ring

/-- Against any `γ`, a bet with a hand above `1/2` gains: `Δ̃_γ(x) ≥ 0`. -/
theorem Dt_nonneg_high (hb : 0 ≤ b) {γ : ℝ → ℝ} (hγ : IsStrat γ) {x : ℝ} (hx : 1 / 2 < x) :
    0 ≤ Dt (shareDens (k + 3)) b γ x := by
  refine intervalIntegral.integral_nonneg_of_forall zero_le_one fun y => ?_
  have hq := hγ.2 y
  simp only [shareDensK, dpay, sg]
  split_ifs with h1 h2 <;> first
    | (exfalso; obtain ⟨_, _, _⟩ := h1; linarith)
    | (ring_nf; positivity)
    | (obtain ⟨_, _, _⟩ := h1
       have : 0 ≤ (1 - x - y) ^ k := pow_nonneg (by linarith) _
       have : 0 ≤ ((k:ℝ) + 2) * ((k:ℝ) + 1) * (1 - x - y) ^ k := by positivity
       apply mul_nonneg this; nlinarith [hq.1])

end K

/-- **Proposition `prop:shares`, `N ≥ 3`, `b ≥ 2^(N-1) - 2`.**  Betting exactly above `1/2` and
calling exactly above `1/2` form an equilibrium in pure strategies, with the payoff `0`; the
first strategy guarantees `0`, the second concedes at most `0`, so the value is `0`. -/
theorem shares_zero {N : ℕ} (hN : 3 ≤ N) {b : ℝ} (hcrit : (2:ℝ) ^ (N - 1) - 2 ≤ b) :
    IsEquilibrium (shareDens N) b half half ∧ W (shareDens N) b half half = 0 ∧
      Guarantees (shareDens N) b half 0 ∧ Concedes (shareDens N) b half 0 ∧
      IsValue (shareDens N) b 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega] at hcrit
  have hb : 0 ≤ b := by
    have : (2:ℝ) ^ 2 ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hf := shareDens_dens hN
  have hW0 : W0 (shareDens (k + 3)) = 0 := W0_eq_zero hf (shareDens_symm _)
  have hcon : Concedes (shareDens (k + 3)) b half 0 := by
    intro β hβ
    rw [W_eq_Dt hf b hβ half_strat, hW0, zero_add]
    have := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) zero_le_one
      (f := fun x => -(β x * Dt (shareDens (k + 3)) b half x)) (fun x hx => by
        rcases lt_or_ge x (1 / 2) with h | h
        · rw [Dt_half_low k b hx.1 h]
          have hP : 0 ≤ ((k:ℝ) + 2) * (1 / 2 - x) ^ (k + 1) :=
            mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
          have := mul_nonneg (hβ.2 x).1 hP
          nlinarith
        · rw [Dt_half_high k b h hx.2]; simp)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hgua : Guarantees (shareDens (k + 3)) b half 0 := by
    intro γ hγ
    rw [W_eq_Dt hf b half_strat hγ, hW0, zero_add]
    refine intervalIntegral.integral_nonneg_of_forall zero_le_one fun x => ?_
    unfold half
    split_ifs with h
    · simpa using Dt_nonneg_high k b hb hγ h
    · simp
  have hW : W (shareDens (k + 3)) b half half = 0 :=
    le_antisymm (hcon half half_strat) (hgua half half_strat)
  refine ⟨⟨half_strat, half_strat, fun β hβ => by rw [hW]; exact hcon β hβ,
    fun γ hγ => by rw [hW]; exact hgua γ hγ⟩, hW, hgua, hcon, ⟨half, half_strat, hgua⟩,
    ⟨half, half_strat, hcon⟩⟩

/-! ### Sanity checks on the density -/

theorem dens_k (k : ℕ) : Dens (shareDens (k + 3)) := shareDens_dens (by omega)

/-- The marginal density of one share: `∫₀¹ f(x,y) dy = (N-1)(1-x)^(N-2)` for `0 ≤ x ≤ 1`. -/
theorem marginal (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ y in (0:ℝ)..1, shareDens (k + 3) x y = ((k:ℝ) + 2) * (1 - x) ^ (k + 1) := by
  have hg : BM (fun y => shareDens (k + 3) x y) := by
    obtain ⟨M, hM⟩ := (dens_k k).bdd
    exact ⟨(dens_k k).meas_left x, M, hM x⟩
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  refine (pc_cons hg (show (0:ℝ) ≤ 1 - x by linarith)
    (h := fun t => (((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - x) - t) ^ k) (fun t ht => by
      obtain ⟨_, _⟩ := ht
      simp only [shareDensK]
      split_ifs with h
      · ring
      · exact absurd ⟨hx0, by linarith, by linarith⟩ h)
    (int_cpow _ _ _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (fun t ht => by
      obtain ⟨_, _⟩ := ht
      simp only [shareDensK]
      split_ifs with h
      · exfalso; linarith [h.2.2]
      · rfl)
    (int_const _ _ _))).trans ?_
  rw [sub_zero, sub_self, zero_pow (Nat.succ_ne_zero k)]
  field_simp
  ring

/-- The density has total mass `1`. -/
theorem total_mass (k : ℕ) :
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, shareDens (k + 3) x y = 1 := by
  rw [intervalIntegral.integral_congr (g := fun x => ((k:ℝ) + 2) * (1 - x) ^ (k + 1))
    (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      exact marginal k hx.1 hx.2)]
  rw [int_cpow]
  have hk : ((k:ℝ) + 2) ≠ 0 := by positivity
  push_cast
  rw [sub_zero, sub_self, zero_pow (by omega), one_pow]
  field_simp
  ring

/-! ### `N ≥ 3` shares, `b < 2^(N-1) - 2`: a positive guarantee -/

/-- The first player's strategy used for the positive guarantee: bet with probability `λ` below
`1/2` and always above `1/2`. -/
def betL (lam : ℝ) (x : ℝ) : ℝ := if x < 1 / 2 then lam else if 1 / 2 < x then 1 else 0

theorem betL_strat {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : IsStrat (betL lam) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold betL
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  · unfold betL; split_ifs <;> constructor <;> linarith

/-- The strategy that never calls. -/
def never (_ : ℝ) : ℝ := 0

theorem never_strat : IsStrat never := ⟨measurable_const, fun _ => by simp [never]⟩

theorem Dt0_eq (f : ℝ → ℝ → ℝ) (b x : ℝ) : Dt0 f x = Dt f b never x := by
  unfold Dt0 Dt never dpay; congr 1; funext y; ring

/-- The closing tactic for one piece, with `betL` and `never`. -/
macro "piece'" : tactic => `(tactic| (
  intro t ht
  obtain ⟨_, _⟩ := ht
  simp only [shareDensK, betL, never, dpay, sg]
  split_ifs <;> first
    | (exfalso; linarith)
    | (exfalso; obtain ⟨_, _, _⟩ := ‹_ ∧ _ ∧ _›; linarith)
    | (exfalso; apply ‹¬(_ ∧ _ ∧ _)›; exact ⟨by linarith, by linarith, by linarith⟩)
    | ring))

section pos
variable (k : ℕ) (b : ℝ)


theorem Dt0_low {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    Dt0 (shareDens (k + 3)) x = 2 * ((k:ℝ) + 2) * 2 ^ (k + 1) * (1 / 2 - x) ^ (k + 1) := by
  rw [Dt0_eq _ 0]
  have hg := bm_Dt (dens_k k) 0 never_strat x
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  refine (pc_cons hg hx0 (h := fun _ => 0) (by piece') (int_const _ _ _)
    (pc_cons hg (show x ≤ 1 - x by linarith)
      (h := fun t => (2 * ((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - x) - t) ^ k)
      (by piece') (int_cpow _ _ _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece')
      (int_const _ _ _)))).trans ?_
  rw [show (1:ℝ) - x - x = 2 * (1 / 2 - x) by ring, sub_self, zero_pow (Nat.succ_ne_zero k),
    mul_pow]
  field_simp
  ring

theorem Dt0_high {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) : Dt0 (shareDens (k + 3)) x = 0 := by
  rw [Dt0_eq _ 0]
  have hg := bm_Dt (dens_k k) 0 never_strat x
  refine (pc_cons hg (show 0 ≤ 1 - x by linarith) (h := fun _ => 0) (by piece') (int_const _ _ _)
    (pc_one (show 1 - x ≤ 1 by linarith) (h := fun _ => 0) (by piece')
      (int_const _ _ _))).trans ?_
  ring

/-- `∫₀¹ β_λ Δ̃⁰ = λ`. -/
theorem int_betL_Dt0 {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∫ x in (0:ℝ)..1, betL lam x * Dt0 (shareDens (k + 3)) x = lam := by
  have hg : BM (fun x => betL lam x * Dt0 (shareDens (k + 3)) x) := by
    have := bm_beta_Dt (dens_k k) 0 (betL_strat h0 h1) never_strat
    simpa only [← Dt0_eq] using this
  have hk : ((k:ℝ) + 2) ≠ 0 := by positivity
  refine (pc_cons hg (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (h := fun x => (lam * (2 * ((k:ℝ) + 2) * 2 ^ (k + 1))) * ((1 / 2) - x) ^ (k + 1))
    (fun x hx => by
      simp only
      rw [Dt0_low k hx.1.le hx.2]
      rw [show betL lam x = lam by
        unfold betL; split_ifs <;> first | rfl | (exfalso; linarith [hx.2])]; ring)
    (int_cpow _ _ _ _ _)
    (pc_one (show (1:ℝ) / 2 ≤ 1 by norm_num) (h := fun _ => 0)
      (fun x hx => by
        simp only
        rw [Dt0_high k hx.1.le hx.2.le]; ring)
      (int_const _ _ _))).trans ?_
  rw [sub_self, zero_pow (by omega), sub_zero, sub_zero, pow_succ (1 / 2 : ℝ) (k + 1)]
  have key : (2:ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  push_cast
  field_simp
  linear_combination (2 * (k:ℝ) + 4) * lam * key

theorem zt_high' {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {y : ℝ} (hy : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    zt (shareDens (k + 3)) b (betL lam) y =
      -(lam * (b + 2) * ((k:ℝ) + 2)) * (1 - y) ^ (k + 1) := by
  have hg := bm_zt (dens_k k) b (betL_strat h0 h1) y
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  refine (pc_cons hg (show 0 ≤ 1 - y by linarith)
    (h := fun t => (-(lam * (b + 2) * ((k:ℝ) + 2) * ((k:ℝ) + 1))) * ((1 - y) - t) ^ k)
    (by piece') (int_cpow _ _ _ _ _)
    (pc_one (show 1 - y ≤ 1 by linarith) (h := fun _ => 0) (by piece')
      (int_const _ _ _))).trans ?_
  rw [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero k)]
  field_simp
  ring

theorem zt_low' {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    zt (shareDens (k + 3)) b (betL lam) y =
      ((k:ℝ) + 2) * (-(lam * (b + 2)) * ((1 - y) ^ (k + 1) - (1 - 2 * y) ^ (k + 1)) +
        lam * b * ((1 - 2 * y) ^ (k + 1) - (1 / 2 - y) ^ (k + 1)) + b * (1 / 2 - y) ^ (k + 1)) := by
  have hg := bm_zt (dens_k k) b (betL_strat h0 h1) y
  have hk : ((k:ℝ) + 1) ≠ 0 := by positivity
  refine (pc_cons hg hy0
    (h := fun t => (-(lam * (b + 2) * ((k:ℝ) + 2) * ((k:ℝ) + 1))) * ((1 - y) - t) ^ k)
    (by piece') (int_cpow _ _ _ _ _)
    (pc_cons hg hy (h := fun t => (lam * b * ((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - y) - t) ^ k)
    (by piece') (int_cpow _ _ _ _ _)
    (pc_cons hg (show 1 / 2 ≤ 1 - y by linarith)
      (h := fun t => (b * ((k:ℝ) + 2) * ((k:ℝ) + 1)) * ((1 - y) - t) ^ k)
    (by piece') (int_cpow _ _ _ _ _)
    (pc_one (show 1 - y ≤ 1 by linarith) (h := fun _ => 0) (by piece')
      (int_const _ _ _))))).trans ?_
  rw [show (1:ℝ) - y - 0 = 1 - y by ring, show (1:ℝ) - y - y = 1 - 2 * y by ring,
    show (1:ℝ) - y - 1 / 2 = 1 / 2 - y by ring, sub_self, zero_pow (Nat.succ_ne_zero k)]
  field_simp
  ring

theorem zt_lower (hb : 0 ≤ b) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) :
    ((k:ℝ) + 2) * (b * (1 / 2 - y) ^ (k + 1) - lam * (b + 2)) ≤
      zt (shareDens (k + 3)) b (betL lam) y := by
  rw [zt_low' k b h0 h1 hy0 hy]
  have hA : (1 - y) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hB : 0 ≤ (1 - 2 * y) ^ (k + 1) := pow_nonneg (by linarith) _
  have hBC : (1 / 2 - y) ^ (k + 1) ≤ (1 - 2 * y) ^ (k + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlb : 0 ≤ lam * (b + 2) := by positivity
  have e1 : lam * (b + 2) * ((1 - y) ^ (k + 1) - (1 - 2 * y) ^ (k + 1)) ≤ lam * (b + 2) :=
    mul_le_of_le_one_right hlb (by linarith)
  have e2 : 0 ≤ lam * b * ((1 - 2 * y) ^ (k + 1) - (1 / 2 - y) ^ (k + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem lb_mul {g z l : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) (hl : l ≤ 0) (hz : l ≤ z) : l ≤ g * z := by
  rcases le_or_gt 0 z with h | h
  · nlinarith [hg.1]
  · nlinarith [hg.2]

end pos

/-- **Proposition `prop:shares`, `N ≥ 3`, `b < 2^(N-1) - 2`.**  The strategy that bets with
probability `λ` below `1/2` and always above `1/2`, for a suitable `λ > 0`, guarantees the first
player a positive amount `ε` against every strategy of the second.  Hence the lower value is
positive, and no strategy of the second player concedes at most `0`. -/
theorem shares_pos {N : ℕ} (hN : 3 ≤ N) {b : ℝ} (hb : 0 < b) (hcrit : b < (2:ℝ) ^ (N - 1) - 2) :
    ∃ β, IsStrat β ∧ ∃ ε, 0 < ε ∧ Guarantees (shareDens N) b β ε := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega] at hcrit
  have hf := shareDens_dens hN
  have key : (2:ℝ) ^ (k + 2) * (1 / 2) ^ (k + 2) = 1 := by rw [← mul_pow]; norm_num
  have hhalf : 0 < ((1:ℝ) / 2) ^ (k + 2) := by positivity
  set C := 1 - (b + 2) * (1 / 2) ^ (k + 2) with hCdef
  have hC : 0 < C := by
    have : (b + 2) * (1 / 2) ^ (k + 2) < 2 ^ (k + 2) * (1 / 2) ^ (k + 2) :=
      mul_lt_mul_of_pos_right (by linarith) hhalf
    linarith
  have hC1 : C ≤ 1 := by have : 0 ≤ (b + 2) * (1 / 2) ^ (k + 2) := by positivity
                         linarith
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  set δ := C / (2 * ((k:ℝ) + 2) * (b + 2)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδc : 2 * ((k:ℝ) + 2) * (b + 2) * δ = C := by
    rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 / 8 := by
    have : (8:ℝ) ≤ 2 * ((k:ℝ) + 2) * (b + 2) := by nlinarith
    nlinarith
  set lam := b * δ ^ (k + 1) / (b + 2) with hlamdef
  have hpow : δ ^ (k + 1) ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
  have hpow0 : 0 < δ ^ (k + 1) := by positivity
  have hlam0 : 0 < lam := by positivity
  have hlamb : lam * (b + 2) = b * δ ^ (k + 1) := by rw [hlamdef]; field_simp
  have hlam1 : lam ≤ 1 := by
    rw [hlamdef, div_le_one (by linarith)]; nlinarith
  refine ⟨betL lam, betL_strat hlam0.le hlam1, lam * C / 2, by positivity, fun γ hγ => ?_⟩
  rw [W_eq_zt hf b (betL_strat hlam0.le hlam1) hγ, W0_eq_zero hf (shareDens_symm _), zero_add,
    int_betL_Dt0 k hlam0.le hlam1]
  -- the three pieces of `∫ γ z̃`
  have hg := bm_gamma_zt hf b (betL_strat hlam0.le hlam1) hγ
  set p := 1 / 2 - δ with hp
  have hp0 : 0 ≤ p := by linarith
  clear_value p lam δ C
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.ii 0 p) (hg.ii p 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.ii p (1 / 2)) (hg.ii (1 / 2) 1)]
  have i1 : 0 ≤ ∫ y in (0:ℝ)..p, γ y * zt (shareDens (k + 3)) b (betL lam) y := by
    refine intervalIntegral.integral_nonneg hp0 fun y hy => ?_
    have hz := zt_lower k b hb.le hlam0.le hlam1 hy.1 (by linarith [hy.2])
    have : δ ^ (k + 1) ≤ (1 / 2 - y) ^ (k + 1) :=
      pow_le_pow_left₀ hδ0.le (by linarith [hy.2]) _
    have : 0 ≤ ((k:ℝ) + 2) * (b * (1 / 2 - y) ^ (k + 1) - lam * (b + 2)) := by
      apply mul_nonneg hk2.le; rw [hlamb]; nlinarith
    exact mul_nonneg (hγ.2 y).1 (by linarith)
  have i2 : ∫ y in p..(1 / 2), (-(((k:ℝ) + 2) * (lam * (b + 2)))) ≤
      ∫ y in p..(1 / 2), γ y * zt (shareDens (k + 3)) b (betL lam) y := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg.ii _ _) fun y hy => ?_
    have hz := zt_lower k b hb.le hlam0.le hlam1 (by linarith [hy.1]) hy.2
    have : 0 ≤ ((k:ℝ) + 2) * (b * (1 / 2 - y) ^ (k + 1)) :=
      mul_nonneg hk2.le (mul_nonneg hb.le (pow_nonneg (by linarith [hy.2]) _))
    refine lb_mul (hγ.2 y) (by
      have : 0 ≤ ((k:ℝ) + 2) * (lam * (b + 2)) := by positivity
      linarith) (by nlinarith)
  have i3 : ∫ y in (1 / 2 : ℝ)..1, (-(lam * (b + 2) * ((k:ℝ) + 2))) * (1 - y) ^ (k + 1) ≤
      ∫ y in (1 / 2 : ℝ)..1, γ y * zt (shareDens (k + 3)) b (betL lam) y := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop) (hg.ii _ _) fun y hy => ?_
    rw [zt_high' k b hlam0.le hlam1 hy.1 hy.2]
    have : 0 ≤ lam * (b + 2) * ((k:ℝ) + 2) * (1 - y) ^ (k + 1) :=
      mul_nonneg (by positivity) (pow_nonneg (by linarith [hy.2]) _)
    nlinarith [(hγ.2 y).2]
  rw [int_cpow, intervalIntegral.integral_const, smul_eq_mul] at *
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_pow (by omega), sub_zero,
    show k + 1 + 1 = k + 2 by omega] at i3
  have e3 : -(lam * (b + 2) * ((k:ℝ) + 2)) * ((1 / 2) ^ (k + 2) / (((k + 1 : ℕ) : ℝ) + 1)) =
      -(lam * (b + 2) * (1 / 2) ^ (k + 2)) := by
    push_cast; field_simp; ring
  rw [e3] at i3
  have e2 : (1 / 2 - p) = δ := by rw [hp]; ring
  rw [e2] at i2
  have t1 : ((k:ℝ) + 2) * (lam * (b + 2)) * δ = lam * C / 2 := by
    linear_combination (lam / 2) * hδc
  have t2 : lam * C = lam - lam * (b + 2) * (1 / 2) ^ (k + 2) := by rw [hCdef]; ring
  linarith

/-- **Proposition `prop:shares`, `N ≥ 3`.**  Whenever the game has a value `V` (certified by
strategies of both players), `V = 0` if and only if `b ≥ 2^(N-1) - 2`.  If `b ≥ 2^(N-1) - 2` the
value exists and is `0`, and betting exactly above `1/2` and calling exactly above `1/2` form an
equilibrium in pure strategies.  If `b < 2^(N-1) - 2` the first player can guarantee a positive
amount; in particular `0` is not the value. -/
theorem prop_shares {N : ℕ} (hN : 3 ≤ N) {b : ℝ} (hb : 0 < b) :
    (IsValue (shareDens N) b 0 ↔ (2:ℝ) ^ (N - 1) - 2 ≤ b) ∧
    (∀ V, IsValue (shareDens N) b V → (V = 0 ↔ (2:ℝ) ^ (N - 1) - 2 ≤ b)) ∧
    ((2:ℝ) ^ (N - 1) - 2 ≤ b →
      IsEquilibrium (shareDens N) b half half ∧ W (shareDens N) b half half = 0) ∧
    (b < (2:ℝ) ^ (N - 1) - 2 → ∃ β, IsStrat β ∧ ∃ ε, 0 < ε ∧ Guarantees (shareDens N) b β ε) := by
  have hneg : b < (2:ℝ) ^ (N - 1) - 2 → ∀ V, IsValue (shareDens N) b V → 0 < V := by
    intro h V ⟨_, γ, hγ, hc⟩
    obtain ⟨β, hβ, ε, hε, hg⟩ := shares_pos hN hb h
    have := hg γ hγ; have := hc β hβ
    linarith
  have hiff : ∀ V, IsValue (shareDens N) b V → (V = 0 ↔ (2:ℝ) ^ (N - 1) - 2 ≤ b) := by
    intro V hV
    constructor
    · intro h0
      by_contra h
      have := hneg (lt_of_not_ge h) V hV
      linarith
    · intro h
      exact hV.unique (shares_zero hN h).2.2.2.2
  refine ⟨⟨fun h => (hiff 0 h).1 rfl, fun h => (shares_zero hN h).2.2.2.2⟩, hiff,
    fun h => ⟨(shares_zero hN h).1, (shares_zero hN h).2.1⟩, fun h => shares_pos hN hb h⟩

/-- For three shares the critical bet is `2`. -/
theorem three_critical : (2:ℝ) ^ (3 - 1) - 2 = 2 := by norm_num

/-- The best bet for three shares over all bets `b > 0`: with `b₀` the root in `(0,2)` of
`b³ - 38b² - 36b + 24`, the value of the game with any other bet is smaller than with `b₀`
(for `b ≥ 2` it is `0`, Proposition `prop:shares`). -/
theorem three_best_bet : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < 2 ∧ SharesThree.pb b₀ = 0 ∧
    IsValue (shareDens 3) b₀ (SharesThree.V3 b₀) ∧
    ∀ b V, 0 < b → b ≠ b₀ → IsValue (shareDens 3) b V → V < SharesThree.V3 b₀ := by
  obtain ⟨b₀, h0, h2, hp, -, hmax, -, -, hlo, -⟩ := SharesThree.best_bet
  refine ⟨b₀, h0, h2, hp, (SharesThree.thm_three h0 h2).2.2.2.2.2.2.2, fun b V hb hne hV => ?_⟩
  rcases lt_or_ge b 2 with hb2 | hb2
  · rw [hV.unique (SharesThree.thm_three hb hb2).2.2.2.2.2.2.2]
    exact hmax b hb hb2 hne
  · have hz := (shares_zero (N := 3) le_rfl (b := b) (by norm_num; linarith)).2.2.2.2
    rw [hV.unique hz]
    linarith

end

end VNGeneral.Shares
