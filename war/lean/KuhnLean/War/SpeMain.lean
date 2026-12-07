import KuhnLean.War.SpeAsym
import KuhnLean.War.SpeSmall
import KuhnLean.War.SpeRemark

/-!
# Lemma `lem:stage` and Theorem `thm:spe`: the statements

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition*. This file collects the
results in the form of the paper; the definitions are in

* `SpeStage.lean`: the stage game `G(w)` (`stagePay`, `IsStageEq`, `mixStay`);
* `SpeModel.lean`: the dynamic game (`u`, `Beh`, `IsBeh`, `E`, `W`, `IsSPE`, `induced`) and the
  one-shot deviation principle `isSPE_iff`;
* `SpeRec.lean`: `k`, `f`, `m`, the recursion `r` of `eq:rec`, and the formula `pSym` of
  Theorem `thm:sym` (b);
* `SpeSym.lean`: the symmetric equilibrium `sigmaStar`;
* `SpeAsym.lean`: the asymmetric profiles `stayer`, `quitter`;
* `SpeSmall.lean`: the `3^x` equilibria for `V < 1`;
* `SpeRemark.lean`: the remark after the theorem (where the count fails);
* `SpeNormal.lean` (a check of the model): the expected payoff of a profile of behaviour
  strategies is the payoff `∑ₜ ∑ₛ pₜ qₛ u(t, s)` of `Γ(V, x, α)` for the induced distributions of
  the quitting times (`E_zero_eq_normalForm`).

Standing assumptions of Sections 2 to 6: `V > 0`, `0 ≤ α ≤ 1/2`; the horizon `x` is any natural
number (the paper has `x ≥ 1`; for `x = 0` the statements also hold).
-/

open Finset

namespace War.SpeMain

open War.SpeStage War.SpeModel War.SpeRec War.SpeSym War.SpeAsym War.SpeSmall War.SpeRemark

variable {V α : ℝ}

/-- **Lemma `lem:stage`.** Let `w₁ ≠ 0` and `w₂ ≠ 0` (implied by each case).
(i) If `w₁ > 0` and `w₂ > 0`, the only equilibrium of `G(w)` is that both stay.
(ii) If `w₁ > 0 > w₂`, the only equilibrium is that player 1 stays and player 2 quits (and, with
the players exchanged, if `w₁ < 0 < w₂` the only equilibrium is that player 1 quits and player 2
stays; the paper leaves this case to symmetry).
(iii) If `w₁ < 0` and `w₂ < 0`, there are exactly three equilibria: player 1 stays and player 2
quits; player 1 quits and player 2 stays; and the one in which player `i` stays with probability
`σᵢ = (1 - α) V / ((1 - α) V - w_j)`, `j ≠ i`, which lies in `(0, 1)`, and receives
`αV (1 - σ_j)`. The lemma does not use `α ≥ 0`. -/
theorem lem_stage (hV : 0 < V) (hα : α ≤ 1 / 2) (w₁ w₂ : ℝ) :
    (0 < w₁ → 0 < w₂ → ∀ σ₁ σ₂, IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 1 ∧ σ₂ = 1) ∧
    (0 < w₁ → w₂ < 0 → ∀ σ₁ σ₂, IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 1 ∧ σ₂ = 0) ∧
    (w₁ < 0 → 0 < w₂ → ∀ σ₁ σ₂, IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 0 ∧ σ₂ = 1) ∧
    (w₁ < 0 → w₂ < 0 →
      stageEqSet V α w₁ w₂ = {(1, 0), (0, 1), (mixStay V α w₂, mixStay V α w₁)} ∧
      (stageEqSet V α w₁ w₂).encard = 3 ∧
      mixStay V α w₂ = (1 - α) * V / ((1 - α) * V - w₂) ∧
      mixStay V α w₁ = (1 - α) * V / ((1 - α) * V - w₁) ∧
      (0 < mixStay V α w₂ ∧ mixStay V α w₂ < 1) ∧ (0 < mixStay V α w₁ ∧ mixStay V α w₁ < 1) ∧
      stagePay V α w₁ (mixStay V α w₂) (mixStay V α w₁) = α * V * (1 - mixStay V α w₁) ∧
      stagePay V α w₂ (mixStay V α w₁) (mixStay V α w₂) = α * V * (1 - mixStay V α w₂)) := by
  refine ⟨fun h₁ h₂ σ₁ σ₂ => stage_i hV hα h₁ h₂, fun h₁ h₂ σ₁ σ₂ => stage_ii hV hα h₁ h₂,
    fun h₁ h₂ σ₁ σ₂ => stage_ii' hV hα h₁ h₂, fun h₁ h₂ => ⟨stageEqSet_iii hV hα h₁ h₂,
      stageEqSet_iii_encard hV hα h₁ h₂, rfl, rfl, stage_iii_mix_mem hV hα h₂,
      stage_iii_mix_mem hV hα h₁, stage_iii_pay hV hα h₁ h₂⟩⟩

/-- **Theorem `thm:spe` (a).** The dynamic game has exactly one symmetric subgame-perfect
equilibrium. A profile `(σ, σ)` is subgame-perfect iff `σ` stays with probability `r_τ` at
`τ ≤ m` (when `αV < x`) and with probability 1 at `m < τ < x`. It induces the equilibrium of
Theorem `thm:sym`: for `αV < x` the distribution of quitting times is the `p` of `thm:sym` (b),
and for `αV ≥ x` it is the point mass at `x` of `thm:sym` (a). The value of the continuation from
`τ ≤ m` is `αV (1 - r_τ)`. -/
theorem thm_spe_a (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x : ℕ) :
    (∃! σ : Beh x, IsSPE V α σ σ) ∧
    (∀ σ : Beh x, IsSPE V α σ σ ↔
      ∀ τ (h : τ < x), σ ⟨τ, h⟩ = if α * V < x ∧ τ ≤ m V α x then r V α x τ else 1) ∧
    (α * V < x → ∀ t ≤ x, induced (sigmaStar V α x) t = pSym V α x t) ∧
    ((x : ℝ) ≤ α * V → ∀ t, induced (sigmaStar V α x) t = if t = x then 1 else 0) ∧
    (α * V < x → ∀ τ ≤ m V α x,
      W V α (sigmaStar V α x) (sigmaStar V α x) τ = α * V * (1 - r V α x τ)) := by
  refine ⟨existsUnique_symSPE hV hα0 hα, fun σ => ?_, induced_sigmaStar hV hα0,
    fun hx => induced_sigmaStar_of_le hx, fun hx τ hτ => W_sigmaStar_le_m hV hα0 hα hx hτ⟩
  have hiff : (∀ τ (h : τ < x), σ ⟨τ, h⟩ = if α * V < x ∧ τ ≤ m V α x then r V α x τ else 1) ↔
      σ = sigmaStar V α x := by
    constructor
    · intro h; funext τ; exact h τ.val τ.isLt
    · rintro rfl τ h; rfl
  rw [hiff]
  constructor
  · exact (spe_a hV hα0 hα).2 σ
  · rintro rfl; exact (spe_a hV hα0 hα).1

/-- **Theorem `thm:spe` (b).** If `V > 1` and `αV` is not an integer: the subgame-perfect
equilibria are the symmetric one and, when `αV < x`, for each `τ₀ ∈ {0, …, m}` and each player,
the profile that agrees with the symmetric one after `τ₀` and in which at every `τ ≤ τ₀` that
player stays and the other player quits (`stayer τ₀`, `quitter τ₀`). There are
`1 + 2 max(0, x - k)` of them, and in each asymmetric one the other player quits at time 0. -/
theorem thm_spe_b (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hnot : ∀ n : ℤ, α * V ≠ n)
    (x : ℕ) :
    (∀ σ₁ σ₂ : Beh x, IsSPE V α σ₁ σ₂ ↔ (σ₁ = sigmaStar V α x ∧ σ₂ = sigmaStar V α x) ∨
      (α * V < x ∧ ∃ τ₀ ≤ m V α x, (σ₁ = stayer V α x τ₀ ∧ σ₂ = quitter V α x τ₀) ∨
        (σ₁ = quitter V α x τ₀ ∧ σ₂ = stayer V α x τ₀))) ∧
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) ∧
    ({p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
      (({p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard : ℕ) : ℤ) =
        1 + 2 * max 0 ((x : ℤ) - ⌊α * V⌋)) ∧
    (∀ τ₀ (h : 0 < x), quitter V α x τ₀ ⟨0, h⟩ = 0 ∧ induced (quitter V α x τ₀) 0 = 1) :=
  ⟨spe_b_classify hV1 hα0 hα hnot, spe_b_count hV1 hα0 hα hnot,
    spe_b_count_int hV1 hα0 hα hnot, fun _ h => quitter_quits_at_zero h⟩

/-- **Theorem `thm:spe` (b) under a weaker hypothesis.** The list and the number of
Theorem `thm:spe` (b) hold for `V > 1` whenever `αV ∉ {1, …, x}`; this includes `α = 0`
(`αV = 0`) and integer values `αV > x`, which the paper's hypothesis `αV ∉ ℤ` excludes. -/
theorem thm_spe_b_gen (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x : ℕ)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) :
    (∀ σ₁ σ₂ : Beh x, IsSPE V α σ₁ σ₂ ↔ (σ₁ = sigmaStar V α x ∧ σ₂ = sigmaStar V α x) ∨
      (α * V < x ∧ ∃ τ₀ ≤ m V α x, (σ₁ = stayer V α x τ₀ ∧ σ₂ = quitter V α x τ₀) ∨
        (σ₁ = quitter V α x τ₀ ∧ σ₂ = stayer V α x τ₀))) ∧
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) ∧
    ({p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
      (({p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard : ℕ) : ℤ) =
        1 + 2 * max 0 ((x : ℤ) - ⌊α * V⌋)) :=
  ⟨spe_b_classify_gen hV1 hα0 hα hint, spe_b_count_gen hV1 hα0 hα hint,
    spe_b_count_int_gen hV1 hα0 hα hint⟩

/-- **Theorem `thm:spe` (c).** If `V < 1`, there are exactly `3^x` subgame-perfect equilibria. -/
theorem thm_spe_c (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x : ℕ) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = 3 ^ x ∧
      ({p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
        {p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard = 3 ^ x) :=
  ⟨spe_c hV hV1 hα0 hα, spe_c_ncard hV hV1 hα0 hα⟩

/-- **The remark after Theorem `thm:spe`, made precise.** For `V > 1` the count
`1 + 2 max(0, x - k)` of (b) holds exactly when `αV ∉ {1, …, x}`. If `αV ∈ {1, …, x}` (for any
`V > 0`), or if `V = 1` and `x ≥ 2`, there are infinitely many subgame-perfect equilibria. -/
theorem rem_spe (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (x : ℕ) :
    (1 < V →
      ({p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) ↔
        ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n)) ∧
    (0 < V → ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V = n →
      {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Infinite) ∧
    (2 ≤ x → {p : Beh x × Beh x | IsSPE 1 α p.1 p.2}.Infinite) :=
  ⟨fun hV1 => spe_b_sharp hV1 hα0 hα,
    fun hV _ hn1 hnx hαV => spe_infinite_of_int hV hα0 hα hn1 hnx hαV,
    fun hx => spe_infinite_V_one hα0 hα hx⟩

end War.SpeMain
