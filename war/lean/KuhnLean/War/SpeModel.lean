import KuhnLean.War.SpeStage

/-!
# The dynamic war of attrition and subgame perfection (Section `sec:dynamic`)

The dynamic game of Sections `sec:model` and `sec:dynamic` of *Equilibria of the Finite War of
Attrition*: two players, prize `V`, horizon `x`, tie share `α`. At each time `τ = 0, …, x - 1`
at which both players are still in, they decide simultaneously whether to quit or to stay; a
player who quits at `τ` has chosen the time `τ`, and if both are still in at `τ = x` the game
ends with a tie at `x`. The payoffs are those of `u(t, s)` (equation `eq:u`), see `u`.

* `Beh x = Fin x → ℝ`: a behaviour strategy assigns to each `τ < x` the probability `σ τ` with
  which the player stays at `τ` when both are still in (these are the only histories at which a
  player moves: once a player quits, the game is over). `IsBeh σ`: all `σ τ ∈ [0, 1]`.
* `E V α own other τ`: the expected payoff (equation `eq:u`, including the cost already sunk) of a
  player that uses `own` against an opponent that uses `other`, at the history where both are
  still in at time `τ ≤ x`. It is the expectation over the game tree: at `τ < x` both quit
  (payoff `u(τ, τ) = αV - τ`), only this player quits (it has the smaller time, payoff
  `u(τ, s) = -τ` for every `s > τ`), only the opponent quits (payoff `u(t, τ) = V - τ` for every
  `t > τ`), or both stay and the game goes on to `τ + 1`; at `τ = x` the payoff is
  `u(x, x) = αV - x`. The game is symmetric: player 1 gets `E V α σ₁ σ₂ τ` and player 2 gets
  `E V α σ₂ σ₁ τ`.
* `W V α own other τ = E V α own other τ + τ`: the value of the continuation from `τ`, measured
  relative to the sunk cost `τ` (the paper's `Wᵢ(τ)`); `W_x`: `W(x) = αV`; `W_lt`: for `τ < x`,
  `W(τ) = stagePay V α (W(τ + 1) - 1) (own τ) (other τ)`, the payoff of the stage game `G(w)`
  with `w = W(τ + 1) - 1`.
* `IsSPE V α σ₁ σ₂`: subgame perfection: at every history where both are still in, at every
  `τ < x`, no player gains by a deviation to any other behaviour strategy, in the payoff of the
  continuation from `τ`.
* `isSPE_iff` (the one-shot deviation principle of the paper): a profile is subgame-perfect iff at
  each `τ < x` the probabilities `(σ₁(τ), σ₂(τ))` form an equilibrium of the stage game `G(w)` with
  `wᵢ = Wᵢ(τ + 1) - 1`.
* `induced σ t`: the distribution of the quitting time of a player that uses `σ`:
  `(1 - σ(t)) σ(0) ⋯ σ(t - 1)` for `t < x` and `σ(0) ⋯ σ(x - 1)` for `t = x`.
-/

open Finset

namespace War.SpeModel

open War.SpeStage

/-- The payoff `u(t, s)` of equation `eq:u` of a player that chooses the time `t` against `s`. -/
def u (V α : ℝ) (t s : ℕ) : ℝ := if s < t then V - s else if t = s then α * V - t else -t

theorem u_lt {V α : ℝ} {t s : ℕ} (h : t < s) : u V α t s = -t := by
  unfold u
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem u_gt {V α : ℝ} {t s : ℕ} (h : s < t) : u V α t s = V - s := by
  unfold u
  rw [ite_eq_left h]

theorem u_eq {V α : ℝ} (t : ℕ) : u V α t t = α * V - t := by
  unfold u
  simp

/-- A behaviour strategy of the dynamic game with horizon `x`: the probability `σ τ` of staying
at `τ < x` when both players are still in. -/
abbrev Beh (x : ℕ) := Fin x → ℝ

/-- A behaviour strategy takes values in `[0, 1]`. -/
def IsBeh {x : ℕ} (σ : Beh x) : Prop := ∀ τ, IsProb (σ τ)

/-- The expected payoff (including the sunk cost) at the history where both players are still
in at time `τ`, of a player that uses `own` against an opponent that uses `other`. At `τ < x`
the four cases are: both quit (`u(τ, τ) = αV - τ`), only this player quits (`u(τ, s) = -τ`,
`s > τ`), only the opponent quits (`u(t, τ) = V - τ`, `t > τ`), both stay. At `τ = x` the game
ends with a tie at `x`. -/
noncomputable def E (V α : ℝ) {x : ℕ} (own other : Beh x) (τ : ℕ) : ℝ :=
  if h : τ < x then
    (1 - own ⟨τ, h⟩) * (1 - other ⟨τ, h⟩) * (α * V - τ) +
      (1 - own ⟨τ, h⟩) * other ⟨τ, h⟩ * (-(τ : ℝ)) +
      own ⟨τ, h⟩ * (1 - other ⟨τ, h⟩) * (V - τ) +
      own ⟨τ, h⟩ * other ⟨τ, h⟩ * E V α own other (τ + 1)
  else α * V - x
termination_by x - τ

/-- The terminal payoffs used in `E` are those of `u`. -/
theorem E_terminal_eq_u (V α : ℝ) (τ x : ℕ) :
    (α * V - τ = u V α τ τ) ∧ (∀ s, τ < s → -(τ : ℝ) = u V α τ s) ∧
      (∀ t, τ < t → V - τ = u V α t τ) ∧ (α * V - x = u V α x x) :=
  ⟨(u_eq τ).symm, fun _ hs => (u_lt hs).symm, fun _ ht => (u_gt ht).symm, (u_eq x).symm⟩

theorem E_lt {V α : ℝ} {x : ℕ} (own other : Beh x) {τ : ℕ} (h : τ < x) :
    E V α own other τ =
      (1 - own ⟨τ, h⟩) * (1 - other ⟨τ, h⟩) * (α * V - τ) +
        (1 - own ⟨τ, h⟩) * other ⟨τ, h⟩ * (-(τ : ℝ)) +
        own ⟨τ, h⟩ * (1 - other ⟨τ, h⟩) * (V - τ) +
        own ⟨τ, h⟩ * other ⟨τ, h⟩ * E V α own other (τ + 1) := by
  rw [E, dite_eq_left h]

theorem E_ge {V α : ℝ} {x : ℕ} (own other : Beh x) {τ : ℕ} (h : x ≤ τ) :
    E V α own other τ = α * V - x := by
  rw [E, dite_eq_right (by omega)]

/-- The value of the continuation from `τ`, measured relative to the sunk cost `τ`. -/
noncomputable def W (V α : ℝ) {x : ℕ} (own other : Beh x) (τ : ℕ) : ℝ := E V α own other τ + τ

/-- The continuation from `x` has the value `αV`. -/
theorem W_x {V α : ℝ} {x : ℕ} (own other : Beh x) : W V α own other x = α * V := by
  unfold W; rw [E_ge own other le_rfl]; ring

/-- The value from `τ < x` is the payoff of the stage game `G(w)` with `w = W(τ + 1) - 1`. -/
theorem W_lt {V α : ℝ} {x : ℕ} (own other : Beh x) {τ : ℕ} (h : τ < x) :
    W V α own other τ =
      stagePay V α (W V α own other (τ + 1) - 1) (own ⟨τ, h⟩) (other ⟨τ, h⟩) := by
  unfold W stagePay
  rw [E_lt own other h]
  push_cast
  ring

/-- Downward induction from `x`. -/
theorem down_induction {x : ℕ} {P : ℕ → Prop} (hx : P x) (hstep : ∀ τ < x, P (τ + 1) → P τ) :
    ∀ τ ≤ x, P τ := by
  suffices H : ∀ n τ, x - τ ≤ n → τ ≤ x → P τ from fun τ hτ => H _ τ le_rfl hτ
  intro n
  induction n with
  | zero =>
    intro τ h1 h2
    have : τ = x := by omega
    subst this; exact hx
  | succ n ih =>
    intro τ h1 h2
    rcases Nat.lt_or_ge τ x with h | h
    · exact hstep τ h (ih (τ + 1) (by omega) h)
    · have : τ = x := by omega
      subst this; exact hx

/-- The continuation payoff from `τ` depends only on the strategies at times `≥ τ`. -/
theorem E_congr {V α : ℝ} {x : ℕ} {own other own' other' : Beh x} {τ : ℕ}
    (h : ∀ t (ht : t < x), τ ≤ t → own ⟨t, ht⟩ = own' ⟨t, ht⟩ ∧ other ⟨t, ht⟩ = other' ⟨t, ht⟩) :
    E V α own other τ = E V α own' other' τ := by
  rcases Nat.lt_or_ge x τ with hxτ | hxτ
  · rw [E_ge _ _ hxτ.le, E_ge _ _ hxτ.le]
  have key : ∀ t ≤ x, τ ≤ t → E V α own other t = E V α own' other' t := by
    apply down_induction
    · intro _; rw [E_ge _ _ le_rfl, E_ge _ _ le_rfl]
    · intro t ht ih hτt
      rw [E_lt _ _ ht, E_lt _ _ ht, ih (by omega), (h t ht hτt).1, (h t ht hτt).2]
  exact key τ hxτ le_rfl

theorem W_congr {V α : ℝ} {x : ℕ} {own other own' other' : Beh x} {τ : ℕ}
    (h : ∀ t (ht : t < x), τ ≤ t → own ⟨t, ht⟩ = own' ⟨t, ht⟩ ∧ other ⟨t, ht⟩ = other' ⟨t, ht⟩) :
    W V α own other τ = W V α own' other' τ := by
  unfold W; rw [E_congr h]

/-- **Subgame perfection.** At every history where both players are still in, that is, at every
time `τ < x`, neither player can raise its payoff in the continuation from `τ` by switching to
another behaviour strategy. Player 1's payoff is `E V α σ₁ σ₂`, player 2's is `E V α σ₂ σ₁`. -/
def IsSPE (V α : ℝ) {x : ℕ} (σ₁ σ₂ : Beh x) : Prop :=
  IsBeh σ₁ ∧ IsBeh σ₂ ∧
    ∀ τ : ℕ, τ < x →
      (∀ σ' : Beh x, IsBeh σ' → E V α σ' σ₂ τ ≤ E V α σ₁ σ₂ τ) ∧
        (∀ σ' : Beh x, IsBeh σ' → E V α σ' σ₁ τ ≤ E V α σ₂ σ₁ τ)

theorem isSPE_comm {V α : ℝ} {x : ℕ} {σ₁ σ₂ : Beh x} : IsSPE V α σ₁ σ₂ ↔ IsSPE V α σ₂ σ₁ := by
  unfold IsSPE
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun τ hτ => ⟨(h3 τ hτ).2, (h3 τ hτ).1⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun τ hτ => ⟨(h3 τ hτ).2, (h3 τ hτ).1⟩⟩

/-- The value of player `own` at `τ` cannot exceed what the stage-game best replies give: if at
every `t ≥ τ` the action `own t` is a best reply in the stage game built on the values of the
profile `(own, other)`, then no deviation `σ'` raises the value from `τ`. -/
theorem W_dev_le {V α : ℝ} {x : ℕ} {own other σ' : Beh x} (hσ' : IsBeh σ') (hother : IsBeh other)
    {τ : ℕ}
    (hbr : ∀ t (ht : t < x), τ ≤ t → ∀ a, IsProb a →
      stagePay V α (W V α own other (t + 1) - 1) a (other ⟨t, ht⟩) ≤
        stagePay V α (W V α own other (t + 1) - 1) (own ⟨t, ht⟩) (other ⟨t, ht⟩)) :
    W V α σ' other τ ≤ W V α own other τ := by
  rcases Nat.lt_or_ge x τ with hxτ | hxτ
  · unfold W; rw [E_ge _ _ hxτ.le, E_ge _ _ hxτ.le]
  have key : ∀ t ≤ x, τ ≤ t → W V α σ' other t ≤ W V α own other t := by
    apply down_induction
    · intro _; rw [W_x, W_x]
    · intro t ht ih hτt
      rw [W_lt _ _ ht, W_lt _ _ ht]
      calc stagePay V α (W V α σ' other (t + 1) - 1) (σ' ⟨t, ht⟩) (other ⟨t, ht⟩)
          ≤ stagePay V α (W V α own other (t + 1) - 1) (σ' ⟨t, ht⟩) (other ⟨t, ht⟩) :=
            stagePay_mono_w (hσ' _) (hother _) (by linarith [ih (by omega)])
        _ ≤ _ := hbr t ht hτt _ (hσ' _)
  exact key τ hxτ le_rfl

/-- **The one-shot deviation principle.** A profile of behaviour strategies is subgame-perfect iff
at each `τ < x` the probabilities `(σ₁(τ), σ₂(τ))` form an equilibrium of the stage game `G(w)`
with `wᵢ = Wᵢ(τ + 1) - 1`. -/
theorem isSPE_iff {V α : ℝ} {x : ℕ} {σ₁ σ₂ : Beh x} :
    IsSPE V α σ₁ σ₂ ↔ IsBeh σ₁ ∧ IsBeh σ₂ ∧
      ∀ τ (h : τ < x), IsStageEq V α (W V α σ₁ σ₂ (τ + 1) - 1) (W V α σ₂ σ₁ (τ + 1) - 1)
        (σ₁ ⟨τ, h⟩) (σ₂ ⟨τ, h⟩) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun τ hτ => ⟨h1 _, h2 _, fun a ha => ?_, fun b hb => ?_⟩⟩
    · -- deviate at `τ` only
      have hdev := (h3 τ hτ).1 (Function.update σ₁ ⟨τ, hτ⟩ a) (by
        intro t; by_cases ht : t = ⟨τ, hτ⟩
        · subst ht; simp only [Function.update_self]; exact ha
        · rw [Function.update_of_ne ht]; exact h1 t)
      have hW : W V α (Function.update σ₁ ⟨τ, hτ⟩ a) σ₂ (τ + 1) = W V α σ₁ σ₂ (τ + 1) := by
        apply W_congr
        intro t ht hle
        refine ⟨?_, rfl⟩
        rw [Function.update_of_ne]
        intro heq; rw [Fin.ext_iff] at heq; simp at heq; omega
      have e1 := W_lt (V := V) (α := α) (Function.update σ₁ ⟨τ, hτ⟩ a) σ₂ hτ
      have e2 := W_lt (V := V) (α := α) σ₁ σ₂ hτ
      simp only [Function.update_self] at e1
      rw [hW] at e1
      have : W V α (Function.update σ₁ ⟨τ, hτ⟩ a) σ₂ τ ≤ W V α σ₁ σ₂ τ := by
        unfold W; linarith
      linarith
    · have hdev := (h3 τ hτ).2 (Function.update σ₂ ⟨τ, hτ⟩ b) (by
        intro t; by_cases ht : t = ⟨τ, hτ⟩
        · subst ht; simp only [Function.update_self]; exact hb
        · rw [Function.update_of_ne ht]; exact h2 t)
      have hW : W V α (Function.update σ₂ ⟨τ, hτ⟩ b) σ₁ (τ + 1) = W V α σ₂ σ₁ (τ + 1) := by
        apply W_congr
        intro t ht hle
        refine ⟨?_, rfl⟩
        rw [Function.update_of_ne]
        intro heq; rw [Fin.ext_iff] at heq; simp at heq; omega
      have e1 := W_lt (V := V) (α := α) (Function.update σ₂ ⟨τ, hτ⟩ b) σ₁ hτ
      have e2 := W_lt (V := V) (α := α) σ₂ σ₁ hτ
      simp only [Function.update_self] at e1
      rw [hW] at e1
      have : W V α (Function.update σ₂ ⟨τ, hτ⟩ b) σ₁ τ ≤ W V α σ₂ σ₁ τ := by
        unfold W; linarith
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun τ hτ => ⟨fun σ' hσ' => ?_, fun σ' hσ' => ?_⟩⟩
    · have := W_dev_le (V := V) (α := α) (own := σ₁) (τ := τ) hσ' h2
        (fun t ht _ a ha => (h3 t ht).2.2.1 a ha)
      unfold W at this; linarith
    · have := W_dev_le (V := V) (α := α) (own := σ₂) (τ := τ) hσ' h1
        (fun t ht _ a ha => (h3 t ht).2.2.2 a ha)
      unfold W at this; linarith

/-- Every continuation value is at most `V` (for `α ≤ 1` and `V ≥ 0`): the value is an
average of `αV`, `0`, `V` and the next value minus one. -/
theorem W_le_V {V α : ℝ} (hV : 0 ≤ V) (hα1 : α ≤ 1) {x : ℕ} {own other : Beh x}
    (hown : IsBeh own) (hother : IsBeh other) : ∀ τ ≤ x, W V α own other τ ≤ V := by
  apply down_induction
  · rw [W_x]; nlinarith
  · intro τ hτ ih
    rw [W_lt _ _ hτ]
    obtain ⟨a0, a1⟩ := hown ⟨τ, hτ⟩
    obtain ⟨b0, b1⟩ := hother ⟨τ, hτ⟩
    unfold stagePay
    have hαV : α * V ≤ V := by nlinarith
    have e1 : 0 ≤ (1 - own ⟨τ, hτ⟩) * (1 - other ⟨τ, hτ⟩) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (1 - own ⟨τ, hτ⟩) * other ⟨τ, hτ⟩ := mul_nonneg (by linarith) b0
    have e3 : 0 ≤ own ⟨τ, hτ⟩ * (1 - other ⟨τ, hτ⟩) := mul_nonneg a0 (by linarith)
    have e4 : 0 ≤ own ⟨τ, hτ⟩ * other ⟨τ, hτ⟩ := mul_nonneg a0 b0
    have hsum : (1 - own ⟨τ, hτ⟩) * (1 - other ⟨τ, hτ⟩) + (1 - own ⟨τ, hτ⟩) * other ⟨τ, hτ⟩ +
        own ⟨τ, hτ⟩ * (1 - other ⟨τ, hτ⟩) + own ⟨τ, hτ⟩ * other ⟨τ, hτ⟩ = 1 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hαV e1, mul_le_mul_of_nonneg_left hV e2,
      mul_le_mul_of_nonneg_left (show W V α own other (τ + 1) - 1 ≤ V by linarith) e4]

/-! ### The distribution of quitting times induced by a behaviour strategy -/

/-- A behaviour strategy extended to all times (by `1` from `x` on; these values are never used
by the game). -/
def stayAt {x : ℕ} (σ : Beh x) (t : ℕ) : ℝ := if h : t < x then σ ⟨t, h⟩ else 1

theorem stayAt_of_lt {x : ℕ} (σ : Beh x) {t : ℕ} (h : t < x) : stayAt σ t = σ ⟨t, h⟩ := by
  unfold stayAt; rw [dite_eq_left h]

/-- The distribution of the quitting time of a player that uses the behaviour strategy `σ`:
it quits at `t < x` with probability `(1 - σ(t)) σ(0) ⋯ σ(t - 1)` and stays to the horizon `x`
with probability `σ(0) ⋯ σ(x - 1)`. -/
noncomputable def induced {x : ℕ} (σ : Beh x) (t : ℕ) : ℝ :=
  if t < x then (1 - stayAt σ t) * ∏ v ∈ range t, stayAt σ v
  else if t = x then ∏ v ∈ range x, stayAt σ v else 0

theorem induced_nonneg {x : ℕ} {σ : Beh x} (hσ : IsBeh σ) (t : ℕ) : 0 ≤ induced σ t := by
  have hext : ∀ v, 0 ≤ stayAt σ v ∧ stayAt σ v ≤ 1 := by
    intro v; unfold stayAt; split_ifs
    · exact hσ _
    · exact ⟨zero_le_one, le_rfl⟩
  unfold induced
  split_ifs
  · exact mul_nonneg (by linarith [(hext t).2]) (prod_nonneg fun v _ => (hext v).1)
  · exact prod_nonneg fun v _ => (hext v).1
  · exact le_rfl

/-- The induced quitting probabilities sum to one over `X = {0, …, x}`. -/
theorem sum_induced {x : ℕ} (σ : Beh x) : ∑ t ∈ range (x + 1), induced σ t = 1 := by
  have key : ∀ n ≤ x, ∑ t ∈ range n, induced σ t = 1 - ∏ v ∈ range n, stayAt σ v := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega), prod_range_succ]
      unfold induced
      rw [ite_eq_left (by omega)]
      ring
  rw [sum_range_succ, key x le_rfl]
  unfold induced
  rw [ite_eq_right (lt_irrefl x), ite_eq_left rfl]
  ring

end War.SpeModel
