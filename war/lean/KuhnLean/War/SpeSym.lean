import KuhnLean.War.SpeModel
import KuhnLean.War.SpeRec

/-!
# Theorem `thm:spe` (a): the symmetric subgame-perfect equilibrium

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition*.

* `sigmaStar V α x`: the behaviour strategy that stays with probability `r_τ` at `τ ≤ m` (when
  `αV < x`) and with probability 1 at `m < τ < x`.
* `Wstar V α x τ`: its continuation values, `αV (1 - r_τ)` for `τ ≤ m` and `αV - (x - τ)` for
  `m < τ ≤ x` (`W_sigmaStar`).
* `spe_a`: `(sigmaStar, sigmaStar)` is subgame-perfect, and it is the only symmetric
  subgame-perfect equilibrium (`existsUnique_symSPE`).
* `induced_sigmaStar`: for `αV < x` the induced distribution of quitting times is the `p` of
  Theorem `thm:sym` (b) (`pSym`); `induced_sigmaStar_of_le`: for `αV ≥ x` it is the point mass at
  `x` of Theorem `thm:sym` (a).
* `W_sigmaStar_le_m`: the continuation from `τ ≤ m` has the value `αV (1 - r_τ)`.
* `suffix_sym`: in a subgame-perfect equilibrium whose stage profiles are symmetric from `τ₁`
  on, both players follow `sigmaStar` from `τ₁` on (used for part (b)).

Standing assumptions: `0 < V`, `0 ≤ α ≤ 1/2`; no assumption on `x` (for `x = 0` the statements
are trivial).
-/

open Finset

namespace War.SpeSym

open War.SpeStage War.SpeModel War.SpeRec

/-- The strategy of the symmetric subgame-perfect equilibrium: stay with probability `r_τ` at
`τ ≤ m` (when `αV < x`) and with probability 1 at `m < τ < x`. -/
noncomputable def sigmaStar (V α : ℝ) (x : ℕ) : Beh x :=
  fun τ => if α * V < x ∧ τ.val ≤ m V α x then r V α x τ.val else 1

/-- The continuation values of `(sigmaStar, sigmaStar)`. -/
noncomputable def Wstar (V α : ℝ) (x τ : ℕ) : ℝ :=
  if τ + k V α < x then α * V * (1 - r V α x τ) else α * V - ((x : ℝ) - τ)

section

variable {V α : ℝ} {x : ℕ}

/-- `τ ≤ m` with `αV < x` means `τ + k < x`. -/
theorem cond_iff (hV : 0 < V) (hα0 : 0 ≤ α) (τ : ℕ) :
    (α * V < x ∧ τ ≤ m V α x) ↔ τ + k V α < x := by
  rw [lt_iff_k_lt hV hα0]
  unfold m
  omega

theorem sigmaStar_apply (hV : 0 < V) (hα0 : 0 ≤ α) (τ : Fin x) :
    sigmaStar V α x τ = if τ.val + k V α < x then r V α x τ.val else 1 :=
  if_congr (cond_iff hV hα0 τ.val) rfl rfl

theorem isBeh_sigmaStar (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    IsBeh (sigmaStar V α x) := by
  intro τ
  unfold sigmaStar
  split_ifs
  · exact ⟨(r_pos hV hα0 hα x τ).le, (r_mem hV hα0 hα x τ).2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem Wstar_x (V α : ℝ) (x : ℕ) : Wstar V α x x = α * V := by
  unfold Wstar
  rw [ite_eq_right (by omega)]
  ring

/-- The stage game at `τ < x` along the symmetric equilibrium is `G(w, w)` with
`w = Wstar (τ + 1) - 1`, whose symmetric equilibrium is `sigmaStar τ`. -/
theorem sigmaStar_eq_symStay (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ : ℕ} (h : τ < x) :
    sigmaStar V α x ⟨τ, h⟩ = symStay V α (Wstar V α x (τ + 1) - 1) := by
  rw [sigmaStar_apply hV hα0]
  simp only
  have hkle := k_le hV hα0
  unfold Wstar symStay
  by_cases h1 : τ + 1 + k V α < x
  · -- `τ < m`
    rw [ite_eq_left (by omega), ite_eq_left h1]
    have hw : α * V * (1 - r V α x (τ + 1)) - 1 < 0 := by
      linarith [aV_one_sub_lt hV hα0 hα (r_mem hV hα0 hα x (τ + 1)).1]
    rw [ite_eq_right (not_le.2 hw)]
    have hτm : τ < m V α x := by unfold m; omega
    rw [r_succ V α hτm]
    unfold mixStay phi
    congr 1
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : τ + k V α < x
    · -- `τ = m`
      rw [ite_eq_left h2]
      have hxk : ((x : ℝ) - ((τ + 1 : ℕ) : ℝ)) = (k V α : ℝ) := by
        have : x = τ + 1 + k V α := by omega
        rw [this]; push_cast; ring
      rw [hxk]
      have hw : α * V - (k V α : ℝ) - 1 < 0 := by linarith [lt_k_add_one V α]
      rw [ite_eq_right (not_le.2 hw)]
      have hτm : τ = m V α x := by unfold m; omega
      rw [hτm, r_m]
      unfold mixStay rTop f
      congr 1
      ring
    · rw [ite_eq_right h2]
      have hw : 0 ≤ α * V - ((x : ℝ) - ((τ + 1 : ℕ) : ℝ)) - 1 := by
        have : (x : ℝ) ≤ τ + k V α := by exact_mod_cast (not_lt.1 h2)
        push_cast
        linarith
      rw [ite_eq_left hw]

/-- The values satisfy the backward recursion of the stage games. -/
theorem Wstar_succ (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ : ℕ} (h : τ < x) :
    Wstar V α x τ = stagePay V α (Wstar V α x (τ + 1) - 1) (sigmaStar V α x ⟨τ, h⟩)
      (sigmaStar V α x ⟨τ, h⟩) := by
  rw [sigmaStar_eq_symStay hV hα0 hα h, stagePay_symStay hV hα]
  have hkle := k_le hV hα0
  unfold Wstar
  by_cases h1 : τ + 1 + k V α < x
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    have hw : α * V * (1 - r V α x (τ + 1)) - 1 < 0 := by
      linarith [aV_one_sub_lt hV hα0 hα (r_mem hV hα0 hα x (τ + 1)).1]
    rw [ite_eq_right (not_le.2 hw)]
    have hτm : τ < m V α x := by unfold m; omega
    rw [r_succ V α hτm]
    unfold mixStay phi
    congr 3
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : τ + k V α < x
    · rw [ite_eq_left h2]
      have hxk : ((x : ℝ) - ((τ + 1 : ℕ) : ℝ)) = (k V α : ℝ) := by
        have : x = τ + 1 + k V α := by omega
        rw [this]; push_cast; ring
      rw [hxk]
      have hw : α * V - (k V α : ℝ) - 1 < 0 := by linarith [lt_k_add_one V α]
      rw [ite_eq_right (not_le.2 hw)]
      have hτm : τ = m V α x := by unfold m; omega
      rw [hτm, r_m]
      unfold mixStay rTop f
      congr 3
      ring
    · rw [ite_eq_right h2]
      have hw : 0 ≤ α * V - ((x : ℝ) - ((τ + 1 : ℕ) : ℝ)) - 1 := by
        have : (x : ℝ) ≤ τ + k V α := by exact_mod_cast (not_lt.1 h2)
        push_cast
        linarith
      rw [ite_eq_left hw]
      push_cast
      ring

/-- The continuation values of the symmetric equilibrium. -/
theorem W_sigmaStar (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    ∀ τ ≤ x, W V α (sigmaStar V α x) (sigmaStar V α x) τ = Wstar V α x τ := by
  apply down_induction
  · rw [W_x, Wstar_x]
  · intro τ hτ ih
    rw [W_lt _ _ hτ, ih, Wstar_succ hV hα0 hα hτ]

/-- `(sigmaStar, sigmaStar)` is a subgame-perfect equilibrium. -/
theorem isSPE_sigmaStar (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    IsSPE V α (sigmaStar V α x) (sigmaStar V α x) := by
  rw [isSPE_iff]
  refine ⟨isBeh_sigmaStar hV hα0 hα, isBeh_sigmaStar hV hα0 hα, fun τ hτ => ?_⟩
  rw [W_sigmaStar hV hα0 hα (τ + 1) hτ, symStage hV hα]
  exact sigmaStar_eq_symStay hV hα0 hα hτ

/-- In a subgame-perfect equilibrium whose stage profiles are symmetric from `τ₁` on, both
players follow `sigmaStar` from `τ₁` on. -/
theorem suffix_sym (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {σ₁ σ₂ : Beh x}
    (hspe : IsSPE V α σ₁ σ₂) {τ₁ : ℕ}
    (hsym : ∀ t (ht : t < x), τ₁ ≤ t → σ₁ ⟨t, ht⟩ = σ₂ ⟨t, ht⟩) :
    ∀ t (ht : t < x), τ₁ ≤ t →
      σ₁ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ ∧ σ₂ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ := by
  rw [isSPE_iff] at hspe
  obtain ⟨-, -, hst⟩ := hspe
  have key : ∀ τ ≤ x, τ₁ ≤ τ → ∀ t (ht : t < x), τ ≤ t →
      σ₁ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ ∧ σ₂ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ := by
    apply down_induction
    · intro _ t ht hxt; omega
    · intro τ hτ ih hτ₁ t ht hτt
      rcases Nat.lt_or_ge τ t with hlt | hle
      · exact ih (by omega) t ht (by omega)
      have htτ : t = τ := by omega
      subst htτ
      have e1 : W V α σ₁ σ₂ (t + 1) = Wstar V α x (t + 1) := by
        rw [← W_sigmaStar hV hα0 hα (t + 1) ht]
        apply W_congr
        intro s hs hts
        exact ih (by omega) s hs hts
      have e2 : W V α σ₂ σ₁ (t + 1) = Wstar V α x (t + 1) := by
        rw [← W_sigmaStar hV hα0 hα (t + 1) ht]
        apply W_congr
        intro s hs hts
        exact ⟨(ih (by omega) s hs hts).2, (ih (by omega) s hs hts).1⟩
      have hstage := hst t ht
      rw [e1, e2, ← hsym t ht hτ₁, symStage hV hα] at hstage
      rw [← hsym t ht hτ₁, hstage, sigmaStar_eq_symStay hV hα0 hα ht]
      exact ⟨rfl, rfl⟩
  intro t ht hτ₁t
  exact key τ₁ (by omega) le_rfl t ht hτ₁t

/-- **Theorem `thm:spe` (a), existence and uniqueness.** `(sigmaStar, sigmaStar)` is a
subgame-perfect equilibrium, and every symmetric subgame-perfect equilibrium `(σ, σ)` has
`σ = sigmaStar`. -/
theorem spe_a (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    IsSPE V α (sigmaStar V α x) (sigmaStar V α x) ∧
      ∀ σ : Beh x, IsSPE V α σ σ → σ = sigmaStar V α x := by
  refine ⟨isSPE_sigmaStar hV hα0 hα, fun σ hσ => ?_⟩
  funext τ
  exact (suffix_sym hV hα0 hα hσ (τ₁ := 0) (fun _ _ _ => rfl) τ.val τ.isLt (Nat.zero_le _)).1

/-- **Theorem `thm:spe` (a): exactly one symmetric subgame-perfect equilibrium.** -/
theorem existsUnique_symSPE (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    ∃! σ : Beh x, IsSPE V α σ σ :=
  ⟨sigmaStar V α x, (spe_a hV hα0 hα).1, (spe_a hV hα0 hα).2⟩

/-- The continuation from `τ ≤ m` (when `αV < x`) has the value `αV (1 - r_τ)`. -/
theorem W_sigmaStar_le_m (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hx : α * V < x) {τ : ℕ}
    (hτ : τ ≤ m V α x) :
    W V α (sigmaStar V α x) (sigmaStar V α x) τ = α * V * (1 - r V α x τ) := by
  have hc := (cond_iff (x := x) hV hα0 τ).1 ⟨hx, hτ⟩
  rw [W_sigmaStar hV hα0 hα τ (by omega)]
  unfold Wstar
  rw [ite_eq_left hc]

/-- The continuation from `τ` with `m < τ ≤ x` has the value `αV - (x - τ)`. -/
theorem W_sigmaStar_gt_m (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ : ℕ} (hτx : τ ≤ x)
    (hτ : ¬ (α * V < x ∧ τ ≤ m V α x)) :
    W V α (sigmaStar V α x) (sigmaStar V α x) τ = α * V - ((x : ℝ) - τ) := by
  rw [cond_iff hV hα0] at hτ
  rw [W_sigmaStar hV hα0 hα τ hτx]
  unfold Wstar
  rw [ite_eq_right hτ]

/-- **Theorem `thm:spe` (a), the induced distribution.** For `αV < x`, a player that uses
`sigmaStar` quits at `t` with the probability `p_t` of Theorem `thm:sym` (b). -/
theorem induced_sigmaStar (hV : 0 < V) (hα0 : 0 ≤ α) (hx : α * V < x) :
    ∀ t ≤ x, induced (sigmaStar V α x) t = pSym V α x t := by
  have hkx : k V α < x := (lt_iff_k_lt hV hα0 x).1 hx
  have hext : ∀ v (hv : v < x), stayAt (sigmaStar V α x) v =
      if v + k V α < x then r V α x v else 1 := by
    intro v hv
    rw [stayAt_of_lt _ hv, sigmaStar_apply hV hα0]
  have hprod : ∀ t, t ≤ m V α x + 1 →
      ∏ v ∈ range t, stayAt (sigmaStar V α x) v = ∏ v ∈ range t, r V α x v := by
    intro t ht
    apply prod_congr rfl
    intro v hv
    rw [mem_range] at hv
    rw [hext v (by unfold m at ht; omega), ite_eq_left (by unfold m at ht; omega)]
  intro t ht
  unfold induced pSym
  by_cases h1 : t ≤ m V α x
  · rw [ite_eq_left (by unfold m at h1; omega), ite_eq_left h1, hprod t (by omega),
      hext t (by unfold m at h1; omega), ite_eq_left (by unfold m at h1; omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : t < x
    · rw [ite_eq_left h2, ite_eq_left h2, hext t h2, ite_eq_right (by unfold m at h1; omega)]
      ring
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (by omega)]
      have hsplit := prod_range_mul_prod_Ico (fun v => stayAt (sigmaStar V α x) v)
        (show m V α x + 1 ≤ x by unfold m; omega)
      rw [← hsplit, hprod _ le_rfl]
      have : ∏ v ∈ Ico (m V α x + 1) x, stayAt (sigmaStar V α x) v = 1 := by
        apply prod_eq_one
        intro v hv
        rw [mem_Ico] at hv
        rw [hext v hv.2, ite_eq_right (by unfold m at hv; omega)]
      rw [this, mul_one]

/-- For `αV ≥ x` both players stay to the horizon: the induced distribution is the point mass at
`x` of Theorem `thm:sym` (a). -/
theorem induced_sigmaStar_of_le (hx : (x : ℝ) ≤ α * V) (t : ℕ) :
    induced (sigmaStar V α x) t = if t = x then 1 else 0 := by
  have hext : ∀ v, stayAt (sigmaStar V α x) v = 1 := by
    intro v
    unfold stayAt sigmaStar
    split_ifs with h1 h2
    · exact absurd h2.1 (not_lt.2 hx)
    · rfl
    · rfl
  unfold induced
  simp only [hext, prod_const_one, sub_self, zero_mul]
  split_ifs <;> first | rfl | omega

end

end War.SpeSym
