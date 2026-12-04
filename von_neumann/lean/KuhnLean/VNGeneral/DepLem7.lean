import KuhnLean.VNGeneral.FgmPosFlat

/-!
# Lemma `lem:fgm-flat` (Lemma 7) of *Von Neumann poker with dependent hands*, for every interval

Let `0 < θ`, `b > 0`, write `s = 1 - 2t`, `g = t(1-t)` and `R = √(1 + θ s²)` for a hand `t`, and
let `J ⊆ [0,1]` be an interval of hands.

(a) `z_β = 0` on `J` iff there is `λ` with `u = λ s / R` and `w = -λ/(θ R)` on `J`; then
    `β = λ R⁻³/(b+1)` almost everywhere on `J`.
(b) `Δ_γ = 0` on `J` iff there is `μ` with `π = μ s/R - (1+s)` and `χ = 2g - μ/(θ R)` on `J`;
    then `γ = (1 - μ R⁻³)/(b+1)` almost everywhere on `J`.

`VNGeneral.FgmPosFlat` proves this for closed intervals `J = [p, q]`. Here `J` is any interval
in `[0,1]`, that is, any order-connected subset (`Set.OrdConnected`): open, half-open or closed,
of positive length or degenerate (a single hand, or empty). No assumption is needed for the
degenerate intervals: for a single hand `t` the equivalence holds with `λ = -θ w(t) R(t)`
(respectively `μ = θ (2g(t) - χ(t)) R(t)`), and the statements almost everywhere are about a set
of measure zero.

The proof reduces to the closed case. The functions `u + θ s w` and `A + π + θ s χ`, which are
`z_β` and `Δ_γ` on `[0,1]` (`FgmPosBasic.z_eq`, `FgmPosBasic.Δ_eq`), are continuous, so if
they vanish on `J` they vanish on its closure `[inf J, sup J]`, where the closed case applies.
For the converse the closed case is applied to the one-point intervals `[t, t]`, `t ∈ J`.

Main results: `lemma7_a`, `lemma7_b`, and their forms for `Ioo`, `Ico`, `Ioc`, `Icc`.
-/

namespace VNGeneral.DepLem7

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmPosBasic
  VNGeneral.FgmPosFlat

noncomputable section

/-! ### Continuity -/

lemma continuous_u (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) : Continuous (u b β) := by
  have e : u b β = fun t => b * (∫ x in (0:ℝ)..1, β x) - (2 * b + 2) * ∫ x in (0:ℝ)..t, β x :=
    funext (u_eq_prim b hβ)
  rw [e]
  exact continuous_const.sub
    (continuous_const.mul (intervalIntegral.continuous_primitive (strat_ii hβ) 0))

lemma continuous_w (b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) : Continuous (w b β) := by
  have e : w b β = fun t => b * (∫ x in (0:ℝ)..1, β x * (1 - 2 * x)) -
      (2 * b + 2) * ∫ x in (0:ℝ)..t, β x * (1 - 2 * x) :=
    funext (w_eq_prim b hβ)
  rw [e]
  exact continuous_const.sub
    (continuous_const.mul (intervalIntegral.continuous_primitive (strat_ii_s hβ) 0))

lemma continuous_piF (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) : Continuous (piF b γ) := by
  have e : piF b γ = fun t => (2 * b + 2) * (∫ y in (0:ℝ)..t, γ y) -
      (b + 2) * ∫ y in (0:ℝ)..1, γ y :=
    funext (piF_eq_prim b hγ)
  rw [e]
  exact (continuous_const.mul (intervalIntegral.continuous_primitive (strat_ii hγ) 0)).sub
    continuous_const

lemma continuous_chi (b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) : Continuous (chi b γ) := by
  have e : chi b γ = fun t => (2 * b + 2) * (∫ y in (0:ℝ)..t, γ y * (1 - 2 * y)) -
      (b + 2) * ∫ y in (0:ℝ)..1, γ y * (1 - 2 * y) :=
    funext (chi_eq_prim b hγ)
  rw [e]
  exact (continuous_const.mul (intervalIntegral.continuous_primitive (strat_ii_s hγ) 0)).sub
    continuous_const

/-- `u + θ(1-2y)w`, which is `z_β` on `[0,1]`, is continuous. -/
lemma continuous_zForm (θ b : ℝ) {β : ℝ → ℝ} (hβ : IsStrategy β) :
    Continuous (fun y => u b β y + θ * (1 - 2 * y) * w b β y) :=
  (continuous_u b hβ).add ((continuous_const.mul (continuous_const.sub
    (continuous_const.mul continuous_id))).mul (continuous_w b hβ))

/-- `A + π + θ(1-2x)χ`, which is `Δ_γ` on `[0,1]`, is continuous. -/
lemma continuous_ΔForm (θ b : ℝ) {γ : ℝ → ℝ} (hγ : IsStrategy γ) :
    Continuous (fun x => A θ x + piF b γ x + θ * (1 - 2 * x) * chi b γ x) := by
  have hA : Continuous (A θ) := by unfold A; fun_prop
  exact (hA.add (continuous_piF b hγ)).add ((continuous_const.mul (continuous_const.sub
    (continuous_const.mul continuous_id))).mul (continuous_chi b hγ))

/-! ### Intervals -/

/-- A nonempty interval contained in `[0,1]` lies between its infimum and its supremum, which lie
in `[0,1]`. -/
lemma bounds_of_subset {J : Set ℝ} (hne : J.Nonempty) (hJ01 : J ⊆ Icc 0 1) :
    BddBelow J ∧ BddAbove J ∧ 0 ≤ sInf J ∧ sSup J ≤ 1 ∧ J ⊆ Icc (sInf J) (sSup J) := by
  have hbb : BddBelow J := ⟨0, fun y hy => (hJ01 hy).1⟩
  have hba : BddAbove J := ⟨1, fun y hy => (hJ01 hy).2⟩
  exact ⟨hbb, hba, le_csInf hne fun y hy => (hJ01 hy).1, csSup_le hne fun y hy => (hJ01 hy).2,
    subset_Icc_csInf_csSup hbb hba⟩

/-- A continuous function that vanishes on a nonempty bounded interval `J` vanishes on
`[inf J, sup J]`. -/
lemma zero_on_Icc {F : ℝ → ℝ} (hF : Continuous F) {J : Set ℝ} (hJ : J.OrdConnected)
    (hne : J.Nonempty) (hbb : BddBelow J) (hba : BddAbove J) (h0 : ∀ y ∈ J, F y = 0) :
    ∀ y ∈ Icc (sInf J) (sSup J), F y = 0 := by
  have hle : sInf J ≤ sSup J := csInf_le_csSup hne hbb hba
  rcases hle.lt_or_eq with hlt | heq
  · have hsub : Ioo (sInf J) (sSup J) ⊆ J := fun t ht => by
      obtain ⟨a, haJ, hat⟩ := exists_lt_of_csInf_lt hne ht.1
      obtain ⟨c, hcJ, htc⟩ := exists_lt_of_lt_csSup hne ht.2
      exact hJ.out haJ hcJ ⟨hat.le, htc.le⟩
    have hcl : closure (Ioo (sInf J) (sSup J)) ⊆ {y | F y = 0} :=
      closure_minimal (fun t ht => h0 t (hsub ht)) (isClosed_eq hF continuous_const)
    rw [closure_Ioo hlt.ne] at hcl
    exact fun y hy => hcl hy
  · intro y hy
    obtain ⟨c, hc⟩ := hne
    have h1 : sInf J ≤ c := csInf_le hbb hc
    have h2 : c ≤ sSup J := le_csSup hba hc
    have hcy : c = y := by linarith [hy.1, hy.2]
    rw [← hcy]
    exact h0 c hc

/-! ### Part (a) -/

/-- Lemma 7(a), the substantial direction, for every interval `J ⊆ [0,1]`. -/
theorem flat7_a_of_zero {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ01 : J ⊆ Icc 0 1) (hz : ∀ y ∈ J, z θ b β y = 0) :
    ∃ l : ℝ, (∀ y ∈ J, u b β y = l * (1 - 2 * y) / R θ y ∧ w b β y = -l / (θ * R θ y)) ∧
      ∀ᵐ y, y ∈ J → β y = l / R θ y ^ 3 / (b + 1) := by
  rcases J.eq_empty_or_nonempty with hJe | hne
  · subst hJe
    exact ⟨0, fun y hy => absurd hy (notMem_empty y),
      Eventually.of_forall fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨hbb, hba, hp, hq, hsub⟩ := bounds_of_subset hne hJ01
  have hF := zero_on_Icc (continuous_zForm θ b hβ) hJ hne hbb hba (fun y hy => by
    rw [← FgmPosBasic.z_eq θ b hβ (hJ01 hy)]; exact hz y hy)
  have hzI : ∀ y ∈ Icc (sInf J) (sSup J), z θ b β y = 0 := fun y hy => by
    rw [FgmPosBasic.z_eq θ b hβ ⟨hp.trans hy.1, hy.2.trans hq⟩]; exact hF y hy
  obtain ⟨l, hl, hae⟩ := flat_a_of_zero hθ hb hβ hp hq hzI
  refine ⟨l, fun y hy => hl y (hsub hy), ?_⟩
  filter_upwards [hae] with y hy hyJ
  exact hy (hsub hyJ)

/-- The formulas of Lemma 7(a) at a hand `t` give `z_β(t) = 0` (the closed case on `[t, t]`). -/
lemma z_zero_of_formulas {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {t l : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hl : u b β t = l * (1 - 2 * t) / R θ t ∧ w b β t = -l / (θ * R θ t)) : z θ b β t = 0 :=
  (lem_fgm_flat_a hθ hb hβ ht.1 ht.2).2 ⟨l, fun y hy => by
    have hyt : y = t := le_antisymm hy.2 hy.1
    rw [hyt]; exact hl⟩ t ⟨le_rfl, le_rfl⟩

/-- **Lemma 7(a)** for every interval `J ⊆ [0,1]` (`J` order-connected: open, half-open or
closed, of positive length or degenerate): `z_β = 0` on `J` iff there is `λ` with `u = λ s/R`
and `w = -λ/(θR)` on `J`; and then `β = λ R⁻³/(b+1)` almost everywhere on `J`. -/
theorem lemma7_a {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ01 : J ⊆ Icc 0 1) :
    ((∀ y ∈ J, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ J, u b β y = l * (1 - 2 * y) / R θ y ∧ w b β y = -l / (θ * R θ y)) ∧
    ∀ l : ℝ, (∀ y ∈ J, u b β y = l * (1 - 2 * y) / R θ y ∧ w b β y = -l / (θ * R θ y)) →
      ∀ᵐ y, y ∈ J → β y = l / R θ y ^ 3 / (b + 1) := by
  have conv : ∀ l : ℝ,
      (∀ y ∈ J, u b β y = l * (1 - 2 * y) / R θ y ∧ w b β y = -l / (θ * R θ y)) →
        ∀ y ∈ J, z θ b β y = 0 :=
    fun l hl y hy => z_zero_of_formulas hθ hb hβ (hJ01 hy) (hl y hy)
  refine ⟨⟨fun hz => ?_, fun ⟨l, hl⟩ => conv l hl⟩, fun l hl => ?_⟩
  · obtain ⟨l, hl, -⟩ := flat7_a_of_zero hθ hb hβ hJ hJ01 hz
    exact ⟨l, hl⟩
  · obtain ⟨l', hl', hae⟩ := flat7_a_of_zero hθ hb hβ hJ hJ01 (conv l hl)
    rcases J.eq_empty_or_nonempty with hJe | ⟨t, ht⟩
    · subst hJe
      exact Eventually.of_forall fun y hy => absurd hy (notMem_empty y)
    have hR : θ * R θ t ≠ 0 := (mul_pos hθ (R_pos hθ.le t)).ne'
    have hll : l = l' := by
      have e := (hl t ht).2.symm.trans (hl' t ht).2
      rw [div_left_inj₀ hR] at e
      linarith
    rw [hll]
    exact hae

/-! ### Part (b) -/

/-- Lemma 7(b), the substantial direction, for every interval `J ⊆ [0,1]`. -/
theorem flat7_b_of_zero {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ01 : J ⊆ Icc 0 1) (hΔ : ∀ x ∈ J, Δ θ b γ x = 0) :
    ∃ m : ℝ, (∀ x ∈ J, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
      ∀ᵐ x, x ∈ J → γ x = (1 - m / R θ x ^ 3) / (b + 1) := by
  rcases J.eq_empty_or_nonempty with hJe | hne
  · subst hJe
    exact ⟨0, fun y hy => absurd hy (notMem_empty y),
      Eventually.of_forall fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨hbb, hba, hp, hq, hsub⟩ := bounds_of_subset hne hJ01
  have hF := zero_on_Icc (continuous_ΔForm θ b hγ) hJ hne hbb hba (fun x hx => by
    rw [← FgmPosBasic.Δ_eq θ b hγ (hJ01 hx)]; exact hΔ x hx)
  have hΔI : ∀ x ∈ Icc (sInf J) (sSup J), Δ θ b γ x = 0 := fun x hx => by
    rw [FgmPosBasic.Δ_eq θ b hγ ⟨hp.trans hx.1, hx.2.trans hq⟩]; exact hF x hx
  obtain ⟨m, hm, hae⟩ := flat_b_of_zero hθ hb hγ hp hq hΔI
  refine ⟨m, fun x hx => hm x (hsub hx), ?_⟩
  filter_upwards [hae] with x hx hxJ
  exact hx (hsub hxJ)

/-- The formulas of Lemma 7(b) at a hand `t` give `Δ_γ(t) = 0` (the closed case on `[t, t]`). -/
lemma Δ_zero_of_formulas {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {t m : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hm : piF b γ t = m * (1 - 2 * t) / R θ t - (1 + (1 - 2 * t)) ∧
      chi b γ t = 2 * g t - m / (θ * R θ t)) : Δ θ b γ t = 0 :=
  (lem_fgm_flat_b hθ hb hγ ht.1 ht.2).2 ⟨m, fun x hx => by
    have hxt : x = t := le_antisymm hx.2 hx.1
    rw [hxt]; exact hm⟩ t ⟨le_rfl, le_rfl⟩

/-- **Lemma 7(b)** for every interval `J ⊆ [0,1]` (`J` order-connected: open, half-open or
closed, of positive length or degenerate): `Δ_γ = 0` on `J` iff there is `μ` with
`π = μ s/R - (1+s)` and `χ = 2g - μ/(θR)` on `J`; and then `γ = (1 - μ R⁻³)/(b+1)` almost
everywhere on `J`. -/
theorem lemma7_b {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ01 : J ⊆ Icc 0 1) :
    ((∀ x ∈ J, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ J, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
    ∀ m : ℝ, (∀ x ∈ J, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) →
      ∀ᵐ x, x ∈ J → γ x = (1 - m / R θ x ^ 3) / (b + 1) := by
  have conv : ∀ m : ℝ,
      (∀ x ∈ J, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) → ∀ x ∈ J, Δ θ b γ x = 0 :=
    fun m hm x hx => Δ_zero_of_formulas hθ hb hγ (hJ01 hx) (hm x hx)
  refine ⟨⟨fun hΔ => ?_, fun ⟨m, hm⟩ => conv m hm⟩, fun m hm => ?_⟩
  · obtain ⟨m, hm, -⟩ := flat7_b_of_zero hθ hb hγ hJ hJ01 hΔ
    exact ⟨m, hm⟩
  · obtain ⟨m', hm', hae⟩ := flat7_b_of_zero hθ hb hγ hJ hJ01 (conv m hm)
    rcases J.eq_empty_or_nonempty with hJe | ⟨t, ht⟩
    · subst hJe
      exact Eventually.of_forall fun x hx => absurd hx (notMem_empty x)
    have hR : θ * R θ t ≠ 0 := (mul_pos hθ (R_pos hθ.le t)).ne'
    have hmm : m = m' := by
      have e := (hm t ht).2.symm.trans (hm' t ht).2
      have e' : m / (θ * R θ t) = m' / (θ * R θ t) := by linarith
      rwa [div_left_inj₀ hR] at e'
    rw [hmm]
    exact hae

/-! ### The four kinds of intervals -/

lemma Ioo_sub {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) : Ioo p q ⊆ Icc 0 1 :=
  Ioo_subset_Icc_self.trans (Icc_subset_Icc hp hq)

lemma Ico_sub {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) : Ico p q ⊆ Icc 0 1 :=
  Ico_subset_Icc_self.trans (Icc_subset_Icc hp hq)

lemma Ioc_sub {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) : Ioc p q ⊆ Icc 0 1 :=
  Ioc_subset_Icc_self.trans (Icc_subset_Icc hp hq)

/-- Lemma 7(a) for an open interval `J = (p, q)`. -/
theorem lemma7_a_Ioo {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ y ∈ Ioo p q, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ Ioo p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) ∧
    ∀ l : ℝ, (∀ y ∈ Ioo p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) →
      ∀ᵐ y, y ∈ Ioo p q → β y = l / R θ y ^ 3 / (b + 1) :=
  lemma7_a hθ hb hβ ordConnected_Ioo (Ioo_sub hp hq)

/-- Lemma 7(a) for a half-open interval `J = [p, q)`. -/
theorem lemma7_a_Ico {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ y ∈ Ico p q, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ Ico p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) ∧
    ∀ l : ℝ, (∀ y ∈ Ico p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) →
      ∀ᵐ y, y ∈ Ico p q → β y = l / R θ y ^ 3 / (b + 1) :=
  lemma7_a hθ hb hβ ordConnected_Ico (Ico_sub hp hq)

/-- Lemma 7(a) for a half-open interval `J = (p, q]`. -/
theorem lemma7_a_Ioc {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ y ∈ Ioc p q, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ Ioc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) ∧
    ∀ l : ℝ, (∀ y ∈ Ioc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) →
      ∀ᵐ y, y ∈ Ioc p q → β y = l / R θ y ^ 3 / (b + 1) :=
  lemma7_a hθ hb hβ ordConnected_Ioc (Ioc_sub hp hq)

/-- Lemma 7(a) for a closed interval `J = [p, q]`, with the statement almost everywhere. -/
theorem lemma7_a_Icc {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {β : ℝ → ℝ} (hβ : IsStrategy β)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ y ∈ Icc p q, z θ b β y = 0) ↔
      ∃ l : ℝ, ∀ y ∈ Icc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) ∧
    ∀ l : ℝ, (∀ y ∈ Icc p q, u b β y = l * (1 - 2 * y) / R θ y ∧
        w b β y = -l / (θ * R θ y)) →
      ∀ᵐ y, y ∈ Icc p q → β y = l / R θ y ^ 3 / (b + 1) :=
  lemma7_a hθ hb hβ ordConnected_Icc (Icc_subset_Icc hp hq)

/-- Lemma 7(b) for an open interval `J = (p, q)`. -/
theorem lemma7_b_Ioo {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ x ∈ Ioo p q, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ Ioo p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
    ∀ m : ℝ, (∀ x ∈ Ioo p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) →
      ∀ᵐ x, x ∈ Ioo p q → γ x = (1 - m / R θ x ^ 3) / (b + 1) :=
  lemma7_b hθ hb hγ ordConnected_Ioo (Ioo_sub hp hq)

/-- Lemma 7(b) for a half-open interval `J = [p, q)`. -/
theorem lemma7_b_Ico {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ x ∈ Ico p q, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ Ico p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
    ∀ m : ℝ, (∀ x ∈ Ico p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) →
      ∀ᵐ x, x ∈ Ico p q → γ x = (1 - m / R θ x ^ 3) / (b + 1) :=
  lemma7_b hθ hb hγ ordConnected_Ico (Ico_sub hp hq)

/-- Lemma 7(b) for a half-open interval `J = (p, q]`. -/
theorem lemma7_b_Ioc {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ x ∈ Ioc p q, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ Ioc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
    ∀ m : ℝ, (∀ x ∈ Ioc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) →
      ∀ᵐ x, x ∈ Ioc p q → γ x = (1 - m / R θ x ^ 3) / (b + 1) :=
  lemma7_b hθ hb hγ ordConnected_Ioc (Ioc_sub hp hq)

/-- Lemma 7(b) for a closed interval `J = [p, q]`, with the statement almost everywhere. -/
theorem lemma7_b_Icc {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) {γ : ℝ → ℝ} (hγ : IsStrategy γ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) :
    ((∀ x ∈ Icc p q, Δ θ b γ x = 0) ↔
      ∃ m : ℝ, ∀ x ∈ Icc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) ∧
    ∀ m : ℝ, (∀ x ∈ Icc p q, piF b γ x = m * (1 - 2 * x) / R θ x - (1 + (1 - 2 * x)) ∧
        chi b γ x = 2 * g x - m / (θ * R θ x)) →
      ∀ᵐ x, x ∈ Icc p q → γ x = (1 - m / R θ x ^ 3) / (b + 1) :=
  lemma7_b hθ hb hγ ordConnected_Icc (Icc_subset_Icc hp hq)

end

end VNGeneral.DepLem7
