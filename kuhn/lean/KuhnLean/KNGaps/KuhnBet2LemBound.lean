import KuhnLean.KNGaps.KuhnBet2LemReduced

/-!
# Lemma `lem:bound` of the Kuhn paper

Section `sec:pw2`, the bet 1, with the notation of `KNGaps.KuhnBet2LemReduced`.  For
`δ ∈ {-2, -1, 0, 1}` let `μ₀ = ⌈(2n - 2 - 3δ)/12⌉` (`mu0`), `Γ₁ = 2n - 2 - 3δ - 12(μ₀ - 1)`
(`Gam1`), `A(μ, δ) = -2μ² - μ + δ⁻(n - 4μ - δ)` (`Af`), `r_δ = 4, 1, 0, 0` for `δ = -2, -1, 0, 1`
(`rd`) and
`ρ(Γ, δ) = min_{v ∈ ℤ} (10((Γ - 3v)⁻ + 3v⁻) + δv⁺ + Σ(Γ - 3v + 2 - δ⁻) + Σ'(v - 1 - δ⁺))` (`rho`).

`lemma_bound`: for `n ≥ 32` with `μ₀ ≥ 11` (for every `δ`), `Γ₁` lies between 1 and 12, and the
first player's best payoff against every reduced strategy is at least the least of the numbers
`0`, `B(μ₀, δ)`, `A(μ₀ - 1, δ) + ρ(Γ₁, δ)` and `A(μ₀ - 2, δ) - r_δ` over the four values of `δ`
(`lowBound`).  The proof is the paper's, from Lemma `lem:reduced` (`lemma_reduced`); the check of
small `v` behind `δv⁺ + Σ'(v - 1 - δ⁺) ≥ -r_δ` is replaced by a general argument (`rd_le`).
-/

namespace KNGaps.KuhnBet2LemBound

open Finset Kuhn KNGaps.KuhnWorth2 KNGaps.KuhnWorth2Arith KNGaps.KuhnBet2LemReduced

/-- `μ₀ = ⌈(2n - 2 - 3δ)/12⌉`. -/
def mu0 (n : ℕ) (δ : ℤ) : ℤ := ⌈((2 * (n : ℤ) - 2 - 3 * δ : ℤ) : ℚ) / 12⌉

/-- `Γ₁ = 2n - 2 - 3δ - 12(μ₀ - 1)`. -/
def Gam1 (n : ℕ) (δ : ℤ) : ℤ := 2 * (n : ℤ) - 2 - 3 * δ - 12 * (mu0 n δ - 1)

/-- `A(μ, δ) = -2μ² - μ + δ⁻(n - 4μ - δ)` for `n` cards. -/
def Af (n μ δ : ℤ) : ℤ := -2 * μ ^ 2 - μ + dneg δ * (n - 4 * μ - δ)

/-- `r_δ`: `4, 1, 0, 0` for `δ = -2, -1, 0, 1`. -/
def rd (δ : ℤ) : ℤ := if δ = -2 then 4 else if δ = -1 then 1 else 0

/-- `10((Γ - 3v)⁻ + 3v⁻) + δv⁺ + Σ(Γ - 3v + 2 - δ⁻) + Σ'(v - 1 - δ⁺)`, with `x⁻ = max(-x, 0)`
and `x⁺ = max(x, 0)`: the function of `v` whose least value is `ρ(Γ, δ)`. -/
def rhoF (Γ δ v : ℤ) : ℤ :=
  10 * (max (-(Γ - 3 * v)) 0 + 3 * max (-v) 0) + δ * max v 0 + Sig (Γ - 3 * v + 2 - dneg δ) +
    Sig' (v - 1 - dpos δ)

/-- `ρ(Γ, δ) = min_{v ∈ ℤ} rhoF Γ δ v`, the infimum over all whole numbers `v`.  For `δ ≥ -2` the
values are bounded below (`rhoF_lower`), so this is a lower bound of every value (`rho_le`) and is
itself a value (`rho_attained`). -/
noncomputable def rho (Γ δ : ℤ) : ℤ := ⨅ v : ℤ, rhoF Γ δ v

/-- For one `δ`: the least of `B(μ₀, δ)`, `A(μ₀ - 1, δ) + ρ(Γ₁, δ)` and `A(μ₀ - 2, δ) - r_δ`. -/
noncomputable def candD (n : ℕ) (δ : ℤ) : ℤ :=
  min (Bf n (mu0 n δ) δ)
    (min (Af n (mu0 n δ - 1) δ + rho (Gam1 n δ) δ) (Af n (mu0 n δ - 2) δ - rd δ))

/-- The bound of Lemma `lem:bound`: the least of the numbers `0`, `B(μ₀, δ)`,
`A(μ₀ - 1, δ) + ρ(Γ₁, δ)` and `A(μ₀ - 2, δ) - r_δ` over `δ ∈ {-2, -1, 0, 1}`. -/
noncomputable def lowBound (n : ℕ) : ℤ :=
  min 0 (min (min (candD n (-2)) (candD n (-1))) (min (candD n 0) (candD n 1)))

/-! ## `μ₀`, `Γ₁`, `Σ` and `ρ` -/

lemma mu0_spec (n : ℕ) (δ : ℤ) :
    12 * (mu0 n δ - 1) < 2 * (n : ℤ) - 2 - 3 * δ ∧ 2 * (n : ℤ) - 2 - 3 * δ ≤ 12 * mu0 n δ := by
  unfold mu0
  set X : ℤ := 2 * (n : ℤ) - 2 - 3 * δ
  have h1 := Int.le_ceil ((X : ℚ) / 12)
  have h2 := Int.ceil_lt_add_one ((X : ℚ) / 12)
  constructor
  · have : ((12 * (⌈(X : ℚ) / 12⌉ - 1) : ℤ) : ℚ) < (X : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · have : (X : ℚ) ≤ ((12 * ⌈(X : ℚ) / 12⌉ : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

/-- `Γ₁` lies between 1 and 12. -/
lemma Gam1_range (n : ℕ) (δ : ℤ) : 1 ≤ Gam1 n δ ∧ Gam1 n δ ≤ 12 := by
  have := mu0_spec n δ
  unfold Gam1
  omega

/-- The first two terms of `Σ(x)`. -/
lemma Sig_ge (x : ℤ) : max (x - 2) 0 + max (x - 4) 0 ≤ Sig x := by
  rcases le_or_gt x 2 with h | h
  · have := Sig_nonneg x
    omega
  · unfold Sig
    have h2 : range 2 ⊆ range x.toNat := range_subset_range.2 (by omega)
    have := sum_le_sum_of_subset_of_nonneg h2
      (fun j _ _ => le_max_right (x - 2 * ((j : ℤ) + 1)) 0)
    simp only [sum_range_succ, sum_range_zero] at this
    norm_num at this
    linarith

/-- `δv⁺ + Σ'(v - 1 - δ⁺) ≥ -r_δ` for every whole number `v` (the paper: "as a check of small `v`
shows"). -/
lemma rd_le (δ v : ℤ) (h1 : -2 ≤ δ) (h2 : δ ≤ 1) :
    -rd δ ≤ δ * max v 0 + Sig' (v - 1 - dpos δ) := by
  unfold Sig'
  rcases (show δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 by omega) with rfl | rfl | rfl | rfl
  · have e1 : dpos (-2) = 0 := by norm_num [dpos]
    have e2 : rd (-2) = 4 := by norm_num [rd]
    rw [e1, e2]
    have := Sig_ge (v - 1 - 0)
    omega
  · have e1 : dpos (-1) = 0 := by norm_num [dpos]
    have e2 : rd (-1) = 1 := by norm_num [rd]
    rw [e1, e2]
    have := Sig_nonneg (v - 1 - 0)
    omega
  · have e1 : dpos 0 = 0 := by norm_num [dpos]
    have e2 : rd 0 = 0 := by norm_num [rd]
    rw [e1, e2]
    have := Sig_nonneg (v - 1 - 0)
    omega
  · have e1 : dpos 1 = 1 := by norm_num [dpos]
    have e2 : rd 1 = 0 := by norm_num [rd]
    rw [e1, e2]
    have := Sig_nonneg (v - 1 - 1)
    omega

lemma rhoF_lower (Γ δ v : ℤ) (hδ : -2 ≤ δ) : -max Γ 0 ≤ rhoF Γ δ v := by
  unfold rhoF
  have h1 := Sig_nonneg (Γ - 3 * v + 2 - dneg δ)
  have h2 := Sig'_nonneg (v - 1 - dpos δ)
  have h3 : -2 * max v 0 ≤ δ * max v 0 := mul_le_mul_of_nonneg_right hδ (le_max_right v 0)
  generalize δ * max v 0 = w at *
  generalize Sig (Γ - 3 * v + 2 - dneg δ) = s1 at *
  generalize Sig' (v - 1 - dpos δ) = s2 at *
  omega

lemma rho_bdd (Γ δ : ℤ) (hδ : -2 ≤ δ) : BddBelow (Set.range (rhoF Γ δ)) :=
  ⟨-max Γ 0, by rintro _ ⟨v, rfl⟩; exact rhoF_lower Γ δ v hδ⟩

lemma rho_le (Γ δ v : ℤ) (hδ : -2 ≤ δ) : rho Γ δ ≤ rhoF Γ δ v := ciInf_le (rho_bdd Γ δ hδ) v

/-- The infimum `ρ(Γ, δ)` is a least value. -/
lemma rho_attained (Γ δ : ℤ) (hδ : -2 ≤ δ) : ∃ v, rhoF Γ δ v = rho Γ δ :=
  Int.csInf_mem (Set.range_nonempty _) (rho_bdd Γ δ hδ)

lemma rho_le' (Γ δ v u : ℤ) (hu : Γ - 3 * v = u) (hδ : -2 ≤ δ) :
    rho Γ δ ≤ 10 * (max (-u) 0 + 3 * max (-v) 0) + δ * max v 0 + Sig (u + 2 - dneg δ) +
      Sig' (v - 1 - dpos δ) := by
  subst hu
  exact rho_le Γ δ v hδ

/-! ## The arithmetic of the proof -/

/-- `B(μ, δ) + μu⁺ + νv⁺ = A(μ, δ) + μ(u⁻ + 3v⁻) + δv⁺`, because `A = B + μ(u + 3v)`. -/
lemma B_eq_A (n C μ ν δ : ℤ) (hν : ν = 3 * μ + δ) :
    Bf n μ δ + μ * max (2 * n - 2 - 3 * C) 0 + ν * max (C - (μ + ν)) 0 =
      Af n μ δ + μ * (max (-(2 * n - 2 - 3 * C)) 0 + 3 * max (-(C - (μ + ν))) 0) +
        δ * max (C - (μ + ν)) 0 := by
  have h1 : max (2 * n - 2 - 3 * C) 0 = (2 * n - 2 - 3 * C) + max (-(2 * n - 2 - 3 * C)) 0 := by
    omega
  have h2 : max (C - (μ + ν)) 0 = (C - (μ + ν)) + max (-(C - (μ + ν))) 0 := by omega
  rw [h1, h2]
  unfold Bf Af
  subst hν
  ring

/-- `A` decreases as `μ ≥ 0` grows. -/
lemma Af_anti (n δ μ m : ℤ) (h0 : 0 ≤ μ) (h : μ ≤ m) : Af n m δ ≤ Af n μ δ := by
  have e : Af n μ δ - Af n m δ = (m - μ) * (2 * (μ + m) + 1 + 4 * dneg δ) := by
    unfold Af; ring
  have hd : 0 ≤ dneg δ := le_max_right _ _
  have := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 * (μ + m) + 1 + 4 * dneg δ by omega)
  linarith

/-- The proof of Lemma `lem:bound` in integers, for one reduced strategy with its `δ`: `Φ` is its
best payoff, and `la`–`ld` are Lemma `lem:reduced`(a)–(d). -/
lemma bound_int (n C μ ν δ μ0 Φ : ℤ) (hn : 32 ≤ n) (hμ : 0 ≤ μ) (hν0 : 0 ≤ ν)
    (hτ : μ + ν ≤ n) (hν : ν = 3 * μ + δ) (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 1) (hμ0 : 11 ≤ μ0)
    (hs1 : 12 * (μ0 - 1) < 2 * n - 2 - 3 * δ) (hs2 : 2 * n - 2 - 3 * δ ≤ 12 * μ0)
    (la : Bf n μ δ ≤ Φ)
    (lb : C ≤ n - μ → Bf n μ δ + μ * (2 * n - 2 - 3 * C) ≤ Φ)
    (lc : ν ≤ C → Bf n μ δ + ν * (C - (μ + ν)) ≤ Φ)
    (ld : ν < C → C < n - μ → Φ = Bf n μ δ + μ * max (2 * n - 2 - 3 * C) 0 +
      ν * max (C - (μ + ν)) 0 + Sig (2 * n - 2 - 3 * C + 2 - dneg δ) +
      Sig' (C - (μ + ν) - 1 - dpos δ)) :
    min 0 (min (Bf n μ0 δ) (min (Af n (μ0 - 1) δ + rho (2 * n - 2 - 3 * δ - 12 * (μ0 - 1)) δ)
      (Af n (μ0 - 2) δ - rd δ))) ≤ Φ := by
  have hdn : 0 ≤ dneg δ := le_max_right _ _
  rcases le_or_gt μ0 μ with h | h
  · -- `μ ≥ μ₀`: by (a), `Φ ≥ B(μ, δ) ≥ B(μ₀, δ)`
    have f : 0 ≤ 10 * (μ + μ0) + 1 + 3 * δ - 2 * n - 4 * dneg δ := by unfold dneg; omega
    have e : Bf n μ δ - Bf n μ0 δ =
        (μ - μ0) * (10 * (μ + μ0) + 1 + 3 * δ - 2 * n - 4 * dneg δ) := by
      unfold Bf; ring
    have := mul_nonneg (sub_nonneg.2 h) f
    calc min 0 _ ≤ _ := min_le_right _ _
      _ ≤ Bf n μ0 δ := min_le_left _ _
      _ ≤ Φ := by linarith
  -- `μ < μ₀`, so `12μ ≤ 2n + 3` and `5μ ≤ n - 4`
  have h5 : 5 * μ ≤ n - 4 := by omega
  rcases le_or_gt C ν with hc | hc
  · -- `C ≤ ν`: by (b), `Φ ≥ B + μ(2n - 2 - 3ν) = μ² - μ + δ⁻(n - τ) ≥ 0`
    have hb := lb (by omega)
    have k1 := mul_nonneg hμ (show 0 ≤ ν - C by omega)
    have e : Bf n μ δ + μ * (2 * n - 2 - 3 * ν) = μ * (μ - 1) + dneg δ * (n - (μ + ν)) := by
      unfold Bf; subst hν; ring
    have k2 : 0 ≤ μ * (μ - 1) := by
      rcases (show μ = 0 ∨ 1 ≤ μ by omega) with h0 | h0
      · rw [h0]; norm_num
      · exact mul_nonneg hμ (by omega)
    have k3 := mul_nonneg hdn (show 0 ≤ n - (μ + ν) by omega)
    calc min 0 _ ≤ 0 := min_le_left _ _
      _ ≤ Φ := by nlinarith
  rcases le_or_gt (n - μ) C with hc' | hc'
  · -- `C ≥ n - μ`: by (c), `Φ ≥ B + ν(n - μ - τ) ≥ 0`
    have hcc := lc (by omega)
    have k1 := mul_nonneg hν0 (show 0 ≤ C - (n - μ) by omega)
    have k2 := mul_nonneg hμ (show 0 ≤ n - 4 - 5 * μ by omega)
    have k3 : 0 ≤ Bf n μ δ + ν * (n - μ - (μ + ν)) := by
      subst hν
      rcases (show δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 by omega) with rfl | rfl | rfl | rfl <;>
        norm_num [Bf, dneg] <;> nlinarith
    calc min 0 _ ≤ 0 := min_le_left _ _
      _ ≤ Φ := by nlinarith
  -- `ν < C < n - μ`: by (d), `Φ = A(μ, δ) + μ(u⁻ + 3v⁻) + δv⁺ + Σ(u + 2 - δ⁻) + Σ'(v - 1 - δ⁺)`
  have hd := ld hc hc'
  rw [B_eq_A n C μ ν δ hν] at hd
  set u := 2 * n - 2 - 3 * C with hu
  set v := C - (μ + ν) with hv
  have hU : 0 ≤ max (-u) 0 + 3 * max (-v) 0 := by omega
  have hS := Sig_nonneg (u + 2 - dneg δ)
  rcases (show μ = μ0 - 1 ∨ μ ≤ μ0 - 2 by omega) with e | e
  · -- `μ = μ₀ - 1 ≥ 10`: `Γ = Γ₁`, and `Φ ≥ A(μ₀ - 1, δ) + ρ(Γ₁, δ)`
    have hr := rho_le' (2 * n - 2 - 3 * δ - 12 * (μ0 - 1)) δ v u (by omega) hδ1
    have k := mul_nonneg (show 0 ≤ μ - 10 by omega) hU
    have eA : Af n (μ0 - 1) δ = Af n μ δ := by rw [e]
    refine le_trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) ?_
    rw [eA]
    nlinarith
  · -- `μ ≤ μ₀ - 2`: `Φ ≥ A(μ, δ) - r_δ ≥ A(μ₀ - 2, δ) - r_δ`
    have hr := rd_le δ v hδ1 hδ2
    have k := mul_nonneg hμ hU
    have hA := Af_anti n δ μ (μ0 - 2) hμ e
    refine le_trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) ?_
    nlinarith

/-- Lemma `lem:bound` for one reduced strategy with its own `δ`: if `μ₀ ≥ 11` for this `δ`, the
best payoff `Φ` (`Phi`) is at least
`min(0, B(μ₀, δ), A(μ₀ - 1, δ) + ρ(Γ₁, δ), A(μ₀ - 2, δ) - r_δ)`. -/
theorem bound_delta {n C μ ν : ℕ} {δ : ℤ} (hn : 32 ≤ n) (h : IsReduced n C μ ν δ)
    (hμ0 : 11 ≤ mu0 n δ) : min 0 (candD n δ) ≤ Phi n C μ ν := by
  obtain ⟨hC, hτ, hν, hδ1, hδ2⟩ := h
  obtain ⟨hA, hB, hCc, hD⟩ := lemma_reduced (n := n) (C := C) (μ := μ) (ν := ν) (δ := δ)
    ⟨hC, hτ, hν, hδ1, hδ2⟩
  have hΦ : ∑ c ∈ Icc 1 n, Mx n 1 (yred n C μ ν) c = (Phi n C μ ν : ℚ) := sum_Mx_yred hC hτ
  have la : Bf n μ δ ≤ Phi n C μ ν := by
    have := payoff_le_Mx (β := (1 : ℚ)) (yred n C μ ν) hA.1
    rw [hA.2.2, hΦ] at this
    exact_mod_cast this
  have lb : C ≤ n - μ → Bf n μ δ + μ * uu n C ≤ Phi n C μ ν := by
    intro hc
    obtain ⟨h1, _, h3⟩ := hB hc
    have := payoff_le_Mx (β := (1 : ℚ)) (yred n C μ ν) h1
    rw [h3, hΦ] at this
    exact_mod_cast this
  have lc : ν ≤ C → Bf n μ δ + ν * vv C μ ν ≤ Phi n C μ ν := by
    intro hc
    obtain ⟨h1, _, h3⟩ := hCc hc
    have := payoff_le_Mx (β := (1 : ℚ)) (yred n C μ ν) h1
    rw [h3, hΦ] at this
    exact_mod_cast this
  have ld : ν < C → C < n - μ → Phi n C μ ν = Bf n μ δ + μ * max (uu n C) 0 +
      ν * max (vv C μ ν) 0 + Sig (uu n C + 2 - dneg δ) + Sig' (vv C μ ν - 1 - dpos δ) := by
    intro h1 h2
    have := (hD h1 h2).1
    rw [payoff_bestX, hΦ] at this
    exact_mod_cast this
  have spec := mu0_spec n δ
  unfold candD Gam1
  unfold uu at lb ld
  unfold vv at lc ld
  exact bound_int n C μ ν δ (mu0 n δ) (Phi n C μ ν) (by exact_mod_cast hn) (by positivity)
    (by positivity) (by exact_mod_cast hτ) hν hδ1 hδ2 hμ0 spec.1 spec.2 la
    (fun hc => lb (by omega)) (fun hc => lc (by exact_mod_cast hc))
    (fun h1 h2 => ld (by exact_mod_cast h1) (by omega))

/-- The hypothesis `μ₀ ≥ 11` for every `δ ∈ {-2, -1, 0, 1}` holds exactly for `n ≥ 63`; so it
implies the hypothesis `n ≥ 32`, and the lemma covers the decks with `n ≥ 63`. -/
lemma mu0_hyp_iff (n : ℕ) : (∀ δ : ℤ, -2 ≤ δ → δ ≤ 1 → 11 ≤ mu0 n δ) ↔ 63 ≤ n := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num) le_rfl
    have := (mu0_spec n 1).1
    omega
  · intro hn δ h1 h2
    have := (mu0_spec n δ).2
    omega

/-- **Lemma `lem:bound`** (the bet 1).

Hypotheses, as in the paper: `n ≥ 32`, and `μ₀ = ⌈(2n - 2 - 3δ)/12⌉ ≥ 11` for each
`δ ∈ {-2, -1, 0, 1}`.  The second holds exactly for `n ≥ 63` (`mu0_hyp_iff`), so it implies the
first.  Then:

* for every `δ`, `Γ₁ = 2n - 2 - 3δ - 12(μ₀ - 1)` lies between 1 and 12 (this holds for every `n`);
* against every reduced strategy `(C, μ, ν)` (`IsReduced n C μ ν δ`: it calls with the `C`
  highest cards and bets after a check with the `μ` lowest and the `ν = 3μ + δ` highest cards,
  `δ ∈ {-2, -1, 0, 1}`, `μ + ν ≤ n`), the first player's best payoff
  `∑_c max(W_B, W_K, W_F)(c)` is at least `lowBound n`, the least of the numbers `0`,
  `B(μ₀, δ)`, `A(μ₀ - 1, δ) + ρ(Γ₁, δ)` and `A(μ₀ - 2, δ) - r_δ` over the four values of `δ`. -/
theorem lemma_bound {n : ℕ} (hn : 32 ≤ n) (hμ0 : ∀ δ : ℤ, -2 ≤ δ → δ ≤ 1 → 11 ≤ mu0 n δ) :
    (∀ δ : ℤ, 1 ≤ Gam1 n δ ∧ Gam1 n δ ≤ 12) ∧
      ∀ C μ ν : ℕ, ∀ δ : ℤ, IsReduced n C μ ν δ →
        ((lowBound n : ℤ) : ℚ) ≤ ∑ c ∈ Icc 1 n, Mx n 1 (yred n C μ ν) c := by
  refine ⟨fun δ => Gam1_range n δ, fun C μ ν δ h => ?_⟩
  obtain ⟨hC, hτ, hν, hδ1, hδ2⟩ := h
  rw [sum_Mx_yred hC hτ]
  have key := bound_delta hn ⟨hC, hτ, hν, hδ1, hδ2⟩ (hμ0 δ hδ1 hδ2)
  have hle : lowBound n ≤ min 0 (candD n δ) := by
    unfold lowBound
    rcases (show δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 by omega) with rfl | rfl | rfl | rfl
    · exact min_le_min le_rfl ((min_le_left _ _).trans (min_le_left _ _))
    · exact min_le_min le_rfl ((min_le_left _ _).trans (min_le_right _ _))
    · exact min_le_min le_rfl ((min_le_right _ _).trans (min_le_left _ _))
    · exact min_le_min le_rfl ((min_le_right _ _).trans (min_le_right _ _))
  exact_mod_cast hle.trans key

end KNGaps.KuhnBet2LemBound
