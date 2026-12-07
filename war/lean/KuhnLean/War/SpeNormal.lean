import KuhnLean.War.SpeModel

/-!
# The payoffs of the dynamic game are those of `Γ(V, x, α)`

A check of the model of `SpeModel.lean` against Section `sec:model` of *Equilibria of the Finite
War of Attrition* ("The dynamic game has the same payoffs. … Its reduced normal form is
`Γ(V, x, α)`."): the expected payoff `E V α σ₁ σ₂ 0` of a profile of behaviour strategies, which
`SpeModel.lean` defines by backward recursion over the game tree, is the payoff
`∑ₜ ∑ₛ pₜ qₛ u(t, s)` of the induced distributions `p = induced σ₁`, `q = induced σ₂` of the
quitting times (`E_zero_eq_normalForm`). More generally, the payoff from a time `τ` at which both
players are still in is the expectation of `u(t, s)` under the conditional distributions of the
quitting times given that both are still in at `τ` (`E_eq_sum`, with `condQuit`).
-/

open Finset

namespace War.SpeNormal

open War.SpeStage War.SpeModel

/-- The probability that a player that uses `σ` quits at `t`, given that it is still in at `τ`:
`(1 - σ(t)) σ(τ) ⋯ σ(t - 1)` for `τ ≤ t < x`, `σ(τ) ⋯ σ(x - 1)` for `t = x`, else `0`. -/
noncomputable def condQuit {x : ℕ} (σ : Beh x) (τ t : ℕ) : ℝ :=
  if t < τ then 0
  else if t < x then (1 - stayAt σ t) * ∏ v ∈ Ico τ t, stayAt σ v
  else if t = x then ∏ v ∈ Ico τ x, stayAt σ v else 0

section

variable {V α : ℝ} {x : ℕ}

theorem condQuit_zero (σ : Beh x) (t : ℕ) : condQuit σ 0 t = induced σ t := by
  unfold condQuit induced
  rw [ite_eq_right (Nat.not_lt_zero t), ← range_eq_Ico, ← range_eq_Ico]

theorem condQuit_x (σ : Beh x) (t : ℕ) : condQuit σ x t = if t = x then 1 else 0 := by
  unfold condQuit
  by_cases h1 : t < x
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : t = x
    · rw [ite_eq_left h2, ite_eq_left h2, Ico_self, prod_empty]
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- One step of the recursion: at `τ < x` the player quits with probability `1 - σ(τ)`, or
stays and then quits according to the conditional distribution from `τ + 1`. -/
theorem condQuit_step (σ : Beh x) {τ : ℕ} (hτ : τ < x) (t : ℕ) :
    condQuit σ τ t = (if t = τ then 1 - stayAt σ τ else 0) + stayAt σ τ * condQuit σ (τ + 1) t := by
  unfold condQuit
  rcases lt_trichotomy t τ with h | h | h
  · rw [ite_eq_left h, ite_eq_right (show ¬ t = τ by omega),
      ite_eq_left (show t < τ + 1 by omega)]
    ring
  · subst h
    rw [ite_eq_right (lt_irrefl t), ite_eq_left hτ, Ico_self, prod_empty, ite_eq_left rfl,
      ite_eq_left (Nat.lt_succ_self t)]
    ring
  · rw [ite_eq_right (show ¬ t < τ by omega), ite_eq_right (show ¬ t = τ by omega),
      ite_eq_right (show ¬ t < τ + 1 by omega)]
    rcases lt_trichotomy t x with h3 | h3 | h3
    · rw [ite_eq_left h3, ite_eq_left h3, prod_eq_prod_Ico_succ_bot h]
      ring
    · rw [ite_eq_right (show ¬ t < x by omega), ite_eq_right (show ¬ t < x by omega),
        ite_eq_left h3, ite_eq_left h3, prod_eq_prod_Ico_succ_bot hτ]
      ring
    · rw [ite_eq_right (show ¬ t < x by omega), ite_eq_right (show ¬ t < x by omega),
        ite_eq_right (show ¬ t = x by omega), ite_eq_right (show ¬ t = x by omega)]
      ring

theorem condQuit_eq_zero_of_lt (σ : Beh x) {τ t : ℕ} (h : t < τ) : condQuit σ τ t = 0 := by
  unfold condQuit; rw [ite_eq_left h]

/-- The conditional probabilities sum to one. -/
theorem sum_condQuit (σ : Beh x) : ∀ τ ≤ x, ∑ t ∈ range (x + 1), condQuit σ τ t = 1 := by
  apply down_induction
  · simp only [condQuit_x]
    rw [sum_ite_eq' (range (x + 1)) x (fun _ => (1 : ℝ)), ite_eq_left (self_mem_range_succ x)]
  · intro τ hτ ih
    simp only [condQuit_step σ hτ]
    rw [sum_add_distrib, ← mul_sum, ih, sum_ite_eq' (range (x + 1)) τ,
      ite_eq_left (mem_range.2 (by omega))]
    ring

theorem double_delta {n τ : ℕ} (f : ℕ → ℕ → ℝ) (hτ : τ ∈ range n) (c d : ℝ) :
    ∑ t ∈ range n, ∑ s ∈ range n, (if t = τ then c else 0) * (if s = τ then d else 0) * f t s =
      c * d * f τ τ := by
  rw [sum_eq_single_of_mem τ hτ (fun t _ ht => by simp [ht])]
  rw [sum_eq_single_of_mem τ hτ (fun s _ hs => by simp [hs])]
  simp

theorem delta_left {n τ : ℕ} (g : ℕ → ℕ → ℝ) (hτ : τ ∈ range n) (c : ℝ) :
    ∑ t ∈ range n, ∑ s ∈ range n, (if t = τ then c else 0) * g t s =
      c * ∑ s ∈ range n, g τ s := by
  rw [sum_eq_single_of_mem τ hτ (fun t _ ht => by simp [ht])]
  simp [mul_sum]

theorem delta_right {n τ : ℕ} (g : ℕ → ℕ → ℝ) (hτ : τ ∈ range n) (c : ℝ) :
    ∑ t ∈ range n, ∑ s ∈ range n, (if s = τ then c else 0) * g t s =
      c * ∑ t ∈ range n, g t τ := by
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single_of_mem τ hτ (fun s _ hs => by simp [hs])]
  simp

/-- **The payoff from `τ` is the expected payoff `u` under the conditional distributions.** -/
theorem E_eq_sum (σ₁ σ₂ : Beh x) : ∀ τ ≤ x, E V α σ₁ σ₂ τ =
    ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), condQuit σ₁ τ t * condQuit σ₂ τ s * u V α t s := by
  apply down_induction
  · rw [E_ge _ _ le_rfl]
    simp only [condQuit_x]
    rw [double_delta (u V α) (self_mem_range_succ x), u_eq]
    ring
  · intro τ hτ ih
    rw [E_lt _ _ hτ, ih]
    set a := stayAt σ₁ τ with ha
    set b := stayAt σ₂ τ with hb
    have ha' : σ₁ ⟨τ, hτ⟩ = a := (stayAt_of_lt σ₁ hτ).symm
    have hb' : σ₂ ⟨τ, hτ⟩ = b := (stayAt_of_lt σ₂ hτ).symm
    rw [ha', hb']
    have hτmem : τ ∈ range (x + 1) := mem_range.2 (by omega)
    have hsplit : ∀ t s, condQuit σ₁ τ t * condQuit σ₂ τ s * u V α t s =
        (if t = τ then 1 - a else 0) * (if s = τ then 1 - b else 0) * u V α t s +
        (if t = τ then 1 - a else 0) * (b * condQuit σ₂ (τ + 1) s * u V α t s) +
        (if s = τ then 1 - b else 0) * (a * condQuit σ₁ (τ + 1) t * u V α t s) +
        a * b * (condQuit σ₁ (τ + 1) t * condQuit σ₂ (τ + 1) s * u V α t s) := by
      intro t s
      rw [condQuit_step σ₁ hτ, condQuit_step σ₂ hτ]
      ring
    simp only [hsplit, sum_add_distrib]
    -- both quit at `τ`
    rw [double_delta (u V α) hτmem, u_eq]
    -- player 1 quits at `τ`, player 2 stays: player 1 gets `-τ`
    rw [delta_left (fun t s => b * condQuit σ₂ (τ + 1) s * u V α t s) hτmem]
    have h2 : ∀ s ∈ range (x + 1), b * condQuit σ₂ (τ + 1) s * u V α τ s =
        b * condQuit σ₂ (τ + 1) s * (-(τ : ℝ)) := by
      intro s _
      by_cases hs : s < τ + 1
      · rw [condQuit_eq_zero_of_lt σ₂ hs]; ring
      · rw [u_lt (by omega)]
    rw [sum_congr rfl h2, ← sum_mul, ← mul_sum, sum_condQuit σ₂ (τ + 1) hτ]
    -- player 2 quits at `τ`, player 1 stays: player 1 gets `V - τ`
    rw [delta_right (fun t s => a * condQuit σ₁ (τ + 1) t * u V α t s) hτmem]
    have h3 : ∀ t ∈ range (x + 1), a * condQuit σ₁ (τ + 1) t * u V α t τ =
        a * condQuit σ₁ (τ + 1) t * (V - τ) := by
      intro t _
      by_cases ht : t < τ + 1
      · rw [condQuit_eq_zero_of_lt σ₁ ht]; ring
      · rw [u_gt (by omega)]
    rw [sum_congr rfl h3, ← sum_mul, ← mul_sum, sum_condQuit σ₁ (τ + 1) hτ]
    -- both stay
    simp only [← mul_sum]
    ring

/-- **The reduced normal form of the dynamic game is `Γ(V, x, α)`:** the expected payoff of a
profile of behaviour strategies is `∑ₜ ∑ₛ pₜ qₛ u(t, s)` for the induced distributions `p`, `q`
of the quitting times. -/
theorem E_zero_eq_normalForm (σ₁ σ₂ : Beh x) :
    E V α σ₁ σ₂ 0 =
      ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), induced σ₁ t * induced σ₂ s * u V α t s := by
  rw [E_eq_sum σ₁ σ₂ 0 (Nat.zero_le x)]
  simp only [condQuit_zero]

end

end War.SpeNormal
