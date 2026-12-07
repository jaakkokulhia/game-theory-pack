import KuhnLean.War.SymThm
import KuhnLean.War.SpeMain
import KuhnLean.War.SpeNormal

/-!
# Theorem `thm:spe`(a) linked to Theorem `thm:sym`

Theorem `thm:spe`(a) of *Equilibria of the Finite War of Attrition* is proved in `SpeSym` and
`SpeMain` with the numbers `r_t` and the formula `p` of Theorem `thm:sym`(b) as defined in
`SpeRec` (`War.SpeRec.r`, `War.SpeRec.pSym`): the induced distribution of quitting times is that
formula. That the formula is the symmetric equilibrium of `Γ(V, x, α)` is Theorem `thm:sym`,
proved in `SymThm` in the model of `SymDefs`. This file links the two.

* `r_eq`: `War.SpeRec.r V α x t = War.SymDefs.r V α x t` for all `x` and `t` (same `k`, `f`,
  `m`, `φ`, `r_m`: `k_eq`, `f_eq`, `m_eq`, `phi_eq`, `rTop_eq`, `rIter_eq`); `u_eq`: the payoff
  `u` of `SpeModel` is that of `SymDefs`.
* `pSym_eq`: for `αV < x` and `t ≤ x`, the formula `pSym` of `SpeRec` is `pSym` of `SymDefs`.
* `induced_sigmaStar`: the distribution of quitting times induced by the symmetric
  subgame-perfect equilibrium `sigmaStar` is `War.SymDefs.pSym`, as a function on `ℕ`, for every
  `x` (both cases `αV < x` and `αV ≥ x` of Theorem `thm:sym`).
* `E_zero_eq_pay₁`, `E_zero_eq_pay₂`: the payoffs of a profile of behaviour strategies in the
  dynamic game are the payoffs `pay₁`, `pay₂` of `Γ(V, x, α)` (`SymDefs`) of the induced
  distributions (from `War.SpeNormal.E_zero_eq_normalForm`).
* `thm_spe_a`: **Theorem `thm:spe`(a), linked**: there is exactly one symmetric subgame-perfect
  equilibrium; it stays with probability `r_τ` (of `SymDefs`) at `τ ≤ m` and with probability 1 at
  `m < τ < x`; the induced distribution of quitting times is `pSym`, the unique symmetric
  equilibrium of `Γ(V, x, α)` in the sense of `SymDefs`; the value of the game is the equilibrium
  payoff of `Γ(V, x, α)`; the value of the continuation from `τ ≤ m` is `αV(1 - r_τ)` with `r` of
  `SymDefs`.
* `W_sigmaStar_eq_pay`: (an addition) the value of the continuation from any `τ ≤ x` is the
  payoff of the symmetric equilibrium of `Γ(V, x - τ, α)`, the game that the continuation is after
  subtraction of the sunk cost (Section `sec:dynamic`).

Standing hypotheses: `V > 0`, `0 ≤ α ≤ 1/2`; every `x ≥ 0` (the paper has `x ≥ 1`).
-/

open Finset

namespace War.LinkSpe

open War.SpeModel (Beh IsSPE induced W E)
open War.SpeSym (sigmaStar)
open War.SymDefs (IsSymEq pay₁ pay₂ pSym m r)

/-! ### The numbers of `SpeRec` are those of `SymDefs` -/

theorem k_eq (V α : ℝ) : War.SpeRec.k V α = War.SymDefs.k V α := rfl

theorem f_eq (V α : ℝ) : War.SpeRec.f V α = War.SymDefs.f V α := rfl

theorem m_eq (V α : ℝ) (x : ℕ) : War.SpeRec.m V α x = War.SymDefs.m V α x := rfl

theorem phi_eq (V α ρ : ℝ) : War.SpeRec.phi V α ρ = War.SymDefs.φ V α ρ := rfl

theorem rTop_eq (V α : ℝ) : War.SpeRec.rTop V α = War.SymDefs.rBack V α 0 := rfl

theorem rIter_eq (V α : ℝ) (n : ℕ) : War.SpeRec.rIter V α n = War.SymDefs.rBack V α n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show War.SpeRec.phi V α (War.SpeRec.rIter V α n) = War.SymDefs.φ V α (War.SymDefs.rBack V α n)
    rw [ih]
    rfl

/-- `r_t` of `SpeRec` is `r_t` of `SymDefs`, for every `x` and every `t`. -/
theorem r_eq (V α : ℝ) (x t : ℕ) : War.SpeRec.r V α x t = War.SymDefs.r V α x t := by
  unfold War.SpeRec.r War.SymDefs.r
  rw [rIter_eq, m_eq]

/-- The payoff `u(t, s)` of `SpeModel` is that of `SymDefs`. -/
theorem u_eq (V α : ℝ) (t s : ℕ) : War.SpeModel.u V α t s = War.SymDefs.u V α t s := rfl

variable {V α : ℝ}

/-- For `αV < x` and `t ≤ x`, the formula `pSym` of `SpeRec` is `pSym` of `SymDefs`. -/
theorem pSym_eq {x : ℕ} (hx : α * V < x) {t : ℕ} (ht : t ≤ x) :
    War.SpeRec.pSym V α x t = War.SymDefs.pSym V α x t := by
  unfold War.SpeRec.pSym War.SymDefs.pSym
  rw [ite_eq_right (not_le.mpr hx)]
  simp only [r_eq, m_eq]
  split_ifs <;> first | rfl | omega

/-! ### The induced distribution and the payoffs -/

/-- **The distribution of quitting times induced by the symmetric subgame-perfect equilibrium
is `pSym` of `SymDefs`**, as a function on `ℕ` (it vanishes beyond `x`), for every `x`. -/
theorem induced_sigmaStar (hV : 0 < V) (hα0 : 0 ≤ α) (x : ℕ) :
    induced (sigmaStar V α x) = pSym V α x := by
  funext t
  by_cases hx : α * V < x
  · rcases le_or_gt t x with ht | ht
    · rw [War.SpeSym.induced_sigmaStar hV hα0 hx t ht, pSym_eq hx ht]
    · have hm : m V α x < t := by
        unfold War.SymDefs.m
        omega
      rw [War.SymThm.pSym_of_gt hx hm (by omega)]
      unfold War.SpeModel.induced
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hx' : (x : ℝ) ≤ α * V := not_lt.mp hx
    rw [War.SpeSym.induced_sigmaStar_of_le hx' t]
    unfold War.SymDefs.pSym
    rw [ite_eq_left hx']

/-- The payoff of player 1 in the dynamic game, `E V α σ₁ σ₂ 0`, is its payoff `pay₁` in
`Γ(V, x, α)` for the induced distributions of the quitting times. -/
theorem E_zero_eq_pay₁ {x : ℕ} (σ₁ σ₂ : Beh x) :
    E V α σ₁ σ₂ 0 = pay₁ V α x (induced σ₁) (induced σ₂) := by
  rw [War.SpeNormal.E_zero_eq_normalForm]
  rfl

/-- The payoff of player 2 in the dynamic game, `E V α σ₂ σ₁ 0`, is its payoff `pay₂` in
`Γ(V, x, α)` for the induced distributions of the quitting times. -/
theorem E_zero_eq_pay₂ {x : ℕ} (σ₁ σ₂ : Beh x) :
    E V α σ₂ σ₁ 0 = pay₂ V α x (induced σ₁) (induced σ₂) := by
  rw [E_zero_eq_pay₁, War.SymDefs.pay₂_eq]

/-! ### Theorem `thm:spe`(a) -/

/-- `r_0` for the horizon `x - τ` is `r_τ` for the horizon `x`. -/
theorem r_sub (V α : ℝ) (x τ : ℕ) : r V α (x - τ) 0 = r V α x τ := by
  unfold War.SymDefs.r War.SymDefs.m
  congr 1
  omega

/-- (An addition.) **The value of the continuation from `τ` is the payoff of the symmetric
equilibrium of `Γ(V, x - τ, α)`**, for every `τ ≤ x`: after subtraction of the sunk cost `τ`, the
continuation from `τ` is the game `Γ(V, x - τ, α)` (Section `sec:dynamic`), and the value of the
symmetric subgame-perfect equilibrium there is the payoff of its symmetric equilibrium. -/
theorem W_sigmaStar_eq_pay (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {x τ : ℕ}
    (hτ : τ ≤ x) :
    W V α (sigmaStar V α x) (sigmaStar V α x) τ =
      pay₁ V α (x - τ) (pSym V α (x - τ)) (pSym V α (x - τ)) := by
  have hk := War.SymDefs.k_le (mul_nonneg hα0 hV.le)
  have hk1 := War.SymDefs.lt_k_add_one V α
  have hsub : (((x - τ : ℕ)) : ℝ) = (x : ℝ) - τ := by
    rw [Nat.cast_sub hτ]
  by_cases hc : α * V < x ∧ τ ≤ m V α x
  · -- `τ ≤ m`: the value `αV(1 - r_τ)`, and `αV < x - τ`
    rw [War.SpeSym.W_sigmaStar_le_m hV hα0 hα1 hc.1 hc.2, r_eq]
    have hmx := War.SymThm.m_add hV hα0 hc.1
    have hb : α * V < ((x - τ : ℕ) : ℝ) := by
      have h1 : War.SymDefs.k V α + 1 ≤ x - τ := by omega
      have h2 : ((War.SymDefs.k V α + 1 : ℕ) : ℝ) ≤ ((x - τ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    rw [War.SymThm.pay_eq hV hα0 hα1 hb, War.SymThm.U0_eq hb, r_sub]
  · -- `m < τ ≤ x`: the value `αV - (x - τ)`, and `x - τ ≤ αV`
    rw [War.SpeSym.W_sigmaStar_gt_m hV hα0 hα1 hτ hc]
    have ha : ((x - τ : ℕ) : ℝ) ≤ α * V := by
      by_cases hx : α * V < x
      · have hτm : m V α x < τ := by
          by_contra h
          exact hc ⟨hx, not_lt.mp h⟩
        have hmx := War.SymThm.m_add hV hα0 hx
        have h1 : x - τ ≤ War.SymDefs.k V α := by omega
        have h2 : ((x - τ : ℕ) : ℝ) ≤ (War.SymDefs.k V α : ℝ) := by exact_mod_cast h1
        linarith
      · have h1 : ((x - τ : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.sub_le x τ
        linarith [not_lt.mp hx]
    rw [War.SymThm.pSym_a ha, War.SymDefs.pay₁_pure V α le_rfl, War.SymThm.U_pure V α le_rfl]
    simp only [War.SymDefs.u, lt_irrefl, ↓reduceIte, hsub]

/-- **Theorem `thm:spe`(a), linked to Theorem `thm:sym`.** Let `V > 0` and `0 ≤ α ≤ 1/2`. The
dynamic game has exactly one symmetric subgame-perfect equilibrium `(σ, σ)`. In it both players
stay with probability `r_τ` at `τ ≤ m` (when `αV < x`) and with probability 1 at `m < τ < x`, with
`m` and `r` of `SymDefs`. It induces the equilibrium of Theorem `thm:sym`: the distribution
`induced σ` of quitting times is `pSym`, and it is the unique symmetric equilibrium of
`Γ(V, x, α)` (in the sense of `SymDefs`, against every mixed strategy). The value of the game is
the equilibrium payoff of `Γ(V, x, α)`, and the value of the continuation from `τ ≤ m` is
`αV(1 - r_τ)`. -/
theorem thm_spe_a (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x : ℕ) :
    (∃! σ : Beh x, IsSPE V α σ σ) ∧
    ∀ σ : Beh x, IsSPE V α σ σ →
      (∀ τ (h : τ < x), σ ⟨τ, h⟩ = if α * V < x ∧ τ ≤ m V α x then r V α x τ else 1) ∧
      induced σ = pSym V α x ∧
      IsSymEq V α x (induced σ) ∧
      (∀ p : ℕ → ℝ, IsSymEq V α x p ↔ p = induced σ) ∧
      W V α σ σ 0 = pay₁ V α x (induced σ) (induced σ) ∧
      (α * V < x → ∀ τ ≤ m V α x, W V α σ σ τ = α * V * (1 - r V α x τ)) := by
  refine ⟨War.SpeSym.existsUnique_symSPE hV hα0 hα1, fun σ hσ => ?_⟩
  obtain rfl := (War.SpeSym.spe_a hV hα0 hα1).2 σ hσ
  have hind := induced_sigmaStar hV hα0 x
  refine ⟨fun τ h => ?_, hind, ?_, fun p => ?_, ?_, fun hx τ hτ => ?_⟩
  · show (if α * V < x ∧ τ ≤ War.SpeRec.m V α x then War.SpeRec.r V α x τ else 1) = _
    rw [r_eq, m_eq]
  · rw [hind]
    exact War.SymThm.isSymEq_pSym hV hα0 hα1
  · rw [hind]
    exact War.SymThm.isSymEq_iff_eq_pSym hV hα0 hα1
  · unfold War.SpeModel.W
    rw [E_zero_eq_pay₁]
    simp
  · rw [War.SpeSym.W_sigmaStar_le_m hV hα0 hα1 hx hτ, r_eq]

end War.LinkSpe
