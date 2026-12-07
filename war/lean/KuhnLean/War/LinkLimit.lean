import KuhnLean.War.SymThm
import KuhnLean.War.Limit

/-!
# Proposition `prop:limit` for the equilibrium: the recursions of `Limit` and `SymDefs` linked

Proposition `prop:limit` of *Equilibria of the Finite War of Attrition* is proved in `Limit` for
the numbers `r_t` of the recursion `eq:rec` as defined there (`War.Limit.r`), and for the number
`αV(1 - r_0)`; that this number is the equilibrium payoff is Theorem `thm:sym`(b), proved in
`SymThm` with its own definition of `r_t` (`War.SymDefs.r`). This file links the two.

* `r_eq`: `War.Limit.r V α x t = War.SymDefs.r V α x t` for all `x` and `t` (both are the
  `(m - t)`-th iterate of `φ` from `r_m`, with the same `k`, `f`, `m`, `φ`, `r_m`: `k_eq`, `f_eq`,
  `m_eq`, `φ_eq`, `rLast_eq`, `rLow_eq`), in particular for `x > αV` and `t ≤ m`, where both are
  the numbers of `eq:rec`.
* `payoff_eq`: for `αV < x`, the payoff of the symmetric equilibrium of `Γ(V, x, α)` is
  `αV(1 - r_0)` (Theorem `thm:sym`(b), `War.SymThm.thm_sym_b`), with `r_0` of `Limit`.
* `hazard_eq`: for `αV < x` and `t ≤ m`, the probability that a player of the symmetric
  equilibrium who is still in at `t` quits at `t`, `p_t / Q_t`, is `1 - r_t`.
* `tendsto_eq_payoff`: **the payoff of the unique symmetric equilibrium of `Γ(V, x, α)` tends to
  `αVh` as `x → ∞`**; `tendsto_pay_pSym`: the same for `pSym` itself.
* `tendsto_hazard`, `tendsto_one_sub_r`: the probability `p_t / Q_t = 1 - r_t` of quitting at a
  fixed time `t` when still in at `t`, in the symmetric equilibrium, tends to `h`.
* `prop_limit`: Proposition `prop:limit` with the equilibrium of Theorem `thm:sym`, all parts.

Standing hypotheses: `V > 0`, `0 ≤ α ≤ 1/2`; the horizons are `x ≥ 1`.
-/

open Filter Topology Finset

namespace War.LinkLimit

open War.SymDefs

/-! ### The numbers of `Limit` are those of `SymDefs` -/

theorem k_eq (V α : ℝ) : War.Limit.k V α = War.SymDefs.k V α := rfl

theorem f_eq (V α : ℝ) : War.Limit.f V α = War.SymDefs.f V α := rfl

theorem m_eq (V α : ℝ) (x : ℕ) : War.Limit.m V α x = War.SymDefs.m V α x := rfl

theorem φ_eq (V α ρ : ℝ) : War.Limit.φ V α ρ = War.SymDefs.φ V α ρ := rfl

theorem rLast_eq (V α : ℝ) : War.Limit.rLast V α = War.SymDefs.rBack V α 0 := rfl

theorem rLow_eq (V α : ℝ) : War.Limit.rLow V α = War.SymDefs.rlow V α := rfl

/-- The iterates of `φ` from `r_m` are the numbers `rBack` of `SymDefs`. -/
theorem iterate_eq (V α : ℝ) (n : ℕ) :
    (War.Limit.φ V α)^[n] (War.Limit.rLast V α) = War.SymDefs.rBack V α n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- **`r_t` of `Limit` is `r_t` of `SymDefs`**, for every `x` and every `t`; in particular for
`x > αV` and `t ≤ m`, where both are the numbers `r_m, …, r_0` of the recursion `eq:rec`. -/
theorem r_eq (V α : ℝ) (x t : ℕ) : War.Limit.r V α x t = War.SymDefs.r V α x t := by
  unfold War.Limit.r War.SymDefs.r
  rw [iterate_eq, m_eq]

variable {V α : ℝ}

/-! ### The equilibrium payoff and the hazards -/

/-- `αV < x` forces `x ≥ 1`. -/
theorem one_le_of_lt (hV : 0 < V) (hα0 : 0 ≤ α) {x : ℕ} (hx : α * V < x) : 1 ≤ x := by
  have h0 : (0 : ℝ) < x := lt_of_le_of_lt (mul_nonneg hα0 hV.le) hx
  exact_mod_cast h0

/-- **The payoff of the symmetric equilibrium is `αV(1 - r_0)`.** For `αV < x`, the payoff of the
symmetric equilibrium `(p, p)` of `Γ(V, x, α)` is `αV(1 - r_0)` (Theorem `thm:sym`(b),
`War.SymThm.thm_sym_b`), with `r_0` of `Limit`. -/
theorem payoff_eq (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {x : ℕ} (hx : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    pay₁ V α x p p = α * V * (1 - War.Limit.r V α x 0) := by
  rw [r_eq]
  exact (War.SymThm.thm_sym_b hV hα0 hα1 (one_le_of_lt hV hα0 hx) hx hp).2.2.2.2.2.2.2.2.2.1

/-- **The hazard of the symmetric equilibrium is `1 - r_t`.** For `αV < x` and `t ≤ m`, a player of
the symmetric equilibrium `(p, p)` of `Γ(V, x, α)` is still in at `t` with positive probability,
`Q_t > 0`, and quits at `t` when still in at `t` with probability `p_t / Q_t = 1 - r_t`. -/
theorem hazard_eq (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {x : ℕ} (hx : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) {t : ℕ} (ht : t ≤ m V α x) :
    0 < Q x p t ∧ p t / Q x p t = 1 - War.Limit.r V α x t := by
  obtain ⟨hQ, hQ1⟩ := War.SymThm.r_eq_stay hV hα0 hα1 hx hp ht
  have hmx := War.SymThm.m_add hV hα0 hx
  have hs := War.SymLemmas.Q_succ x p (t := t) (by omega)
  refine ⟨hQ, ?_⟩
  rw [r_eq, div_eq_iff hQ.ne']
  linear_combination -hs - hQ1

/-- Eventually in `x`, `αV < x` and the fixed time `t` is at most `m = x - 1 - k`. -/
theorem eventually_lt_le (V α : ℝ) (t : ℕ) :
    ∀ᶠ x : ℕ in atTop, α * V < x ∧ t ≤ m V α x := by
  filter_upwards [eventually_ge_atTop (t + 1 + k V α)] with x hx
  refine ⟨?_, ?_⟩
  · have h1 : α * V < (k V α : ℝ) + 1 := lt_k_add_one V α
    have h2 : ((k V α + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : k V α + 1 ≤ x)
    push_cast at h2
    linarith
  · unfold m
    omega

/-- **Proposition `prop:limit`, the payoff of the symmetric equilibrium.** For fixed `V > 0` and
`0 ≤ α ≤ 1/2`, let `p x` be the symmetric equilibrium of `Γ(V, x, α)` for each `x ≥ 1` (it is
unique, Theorem `thm:sym`). Its payoff converges to `αVh` as `x → ∞`. -/
theorem tendsto_eq_payoff (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (p : ℕ → ℕ → ℝ)
    (hp : ∀ x, 1 ≤ x → IsSymEq V α x (p x)) :
    Tendsto (fun x : ℕ => pay₁ V α x (p x) (p x)) atTop (𝓝 (α * V * War.Limit.h V α)) := by
  refine (War.Limit.tendsto_payoff hV hα0 hα1).congr' ?_
  filter_upwards [eventually_lt_le V α 0] with x hx
  rw [payoff_eq hV hα0 hα1 hx.1 (hp x (one_le_of_lt hV hα0 hx.1))]

/-- The payoff of `(pSym, pSym)`, the symmetric equilibrium of `SymThm`, converges to `αVh`. -/
theorem tendsto_pay_pSym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    Tendsto (fun x : ℕ => pay₁ V α x (pSym V α x) (pSym V α x)) atTop
      (𝓝 (α * V * War.Limit.h V α)) :=
  tendsto_eq_payoff hV hα0 hα1 (fun x => pSym V α x)
    (fun _ _ => War.SymThm.isSymEq_pSym hV hα0 hα1)

/-- **Proposition `prop:limit`, the hazards, with `r_t` of `SymDefs`.** For every fixed `t`,
`1 - r_t → h` as `x → ∞`. -/
theorem tendsto_one_sub_r (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (t : ℕ) :
    Tendsto (fun x : ℕ => 1 - r V α x t) atTop (𝓝 (War.Limit.h V α)) := by
  refine (War.Limit.tendsto_one_sub_r hV hα0 hα1 t).congr' (Eventually.of_forall fun x => ?_)
  rw [r_eq]

/-- **Proposition `prop:limit`, the hazards of the symmetric equilibrium.** For fixed `V > 0` and
`0 ≤ α ≤ 1/2`, let `p x` be the symmetric equilibrium of `Γ(V, x, α)` for each `x ≥ 1`. For every
fixed `t`, the probability `p_t / Q_t` of quitting at `t` when still in at `t` converges to `h` as
`x → ∞` (for all large `x`, `Q_t > 0` and `p_t / Q_t = 1 - r_t`). -/
theorem tendsto_hazard (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (p : ℕ → ℕ → ℝ)
    (hp : ∀ x, 1 ≤ x → IsSymEq V α x (p x)) (t : ℕ) :
    (∀ᶠ x : ℕ in atTop, 0 < Q x (p x) t ∧ p x t / Q x (p x) t = 1 - r V α x t) ∧
      Tendsto (fun x : ℕ => p x t / Q x (p x) t) atTop (𝓝 (War.Limit.h V α)) := by
  have hev : ∀ᶠ x : ℕ in atTop, 0 < Q x (p x) t ∧ p x t / Q x (p x) t = 1 - r V α x t := by
    filter_upwards [eventually_lt_le V α t] with x hx
    rw [← r_eq]
    exact hazard_eq hV hα0 hα1 hx.1 (hp x (one_le_of_lt hV hα0 hx.1)) hx.2
  refine ⟨hev, (tendsto_one_sub_r hV hα0 hα1 t).congr' ?_⟩
  filter_upwards [hev] with x hx
  exact hx.2.symm

/-- **Proposition `prop:limit`, with the equilibrium of Theorem `thm:sym`.** Let `0 ≤ α ≤ 1/2` and
`h = 2 / (V + 1 + √((V + 1)² - 4αV))`.
* For every `V > 0` and every choice of the symmetric equilibrium `p x` of `Γ(V, x, α)`, `x ≥ 1`
  (unique by Theorem `thm:sym`), as `x → ∞`: for every fixed `t`, `1 - r_t → h`, and the
  probability `p_t / Q_t` of quitting at `t` when still in at `t` tends to `h`; the equilibrium
  payoff tends to `αVh`.
* For every `v > 0`, with `V = v/δ`, as `δ → 0⁺`: `h/δ → 1/v` and `δαVh → 0`
  (`War.Limit.tendsto_hazard_fine`, `War.Limit.tendsto_payoff_fine`). -/
theorem prop_limit (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (∀ V : ℝ, 0 < V → ∀ p : ℕ → ℕ → ℝ, (∀ x, 1 ≤ x → IsSymEq V α x (p x)) →
      (∀ t : ℕ, Tendsto (fun x : ℕ => 1 - r V α x t) atTop (𝓝 (War.Limit.h V α))) ∧
      (∀ t : ℕ, Tendsto (fun x : ℕ => p x t / Q x (p x) t) atTop (𝓝 (War.Limit.h V α))) ∧
      Tendsto (fun x : ℕ => pay₁ V α x (p x) (p x)) atTop (𝓝 (α * V * War.Limit.h V α))) ∧
    ∀ v : ℝ, 0 < v →
      Tendsto (fun δ : ℝ => War.Limit.h (v / δ) α / δ) (𝓝[>] 0) (𝓝 (1 / v)) ∧
        Tendsto (fun δ : ℝ => δ * α * (v / δ) * War.Limit.h (v / δ) α) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ hV p hp => ⟨tendsto_one_sub_r hV hα0 hα1, fun t => (tendsto_hazard hV hα0 hα1 p hp t).2,
      tendsto_eq_payoff hV hα0 hα1 p hp⟩,
    fun _ hv => ⟨War.Limit.tendsto_hazard_fine hv α, War.Limit.tendsto_payoff_fine hv α⟩⟩

end War.LinkLimit
