import KuhnLean.War.AllModel

/-!
# Proposition `prop:pure`: the pure equilibria of `Γ(V, x, α)`

The pure equilibria are `(t, 0)` and `(0, t)` for the times `t ≥ 1` with `t ≥ V` if `t < x`, and
with `x ≥ α V` if `t = x`; and `(x, x)` if `α V ≥ x`.

A pure equilibrium is a pair of times `(t, s)` such that `(pureStrat t, pureStrat s)` is a Nash
equilibrium in mixed strategies (`War.AllModel.IsNash`). The boundary cases are included as the
statement words them: `t = V` with `t < x`, and `α V = x` (then `(x, 0)`, `(0, x)` and `(x, x)`
are all equilibria).

Main result: `prop_pure`. The hypothesis `x ≥ 1` of the paper is not needed: for `x = 0` the only
profile `(0, 0)` is the equilibrium `(x, x)`, and `α V ≥ 0 = x`.
-/

open Finset War.AllModel

namespace War.AllPure

variable {x : ℕ}

/-- The pure strategy `t` is a best reply to `q` if and only if `t` maximises `U_q`. -/
theorem bestReply_pure_iff (V α : ℝ) (q : Fin (x + 1) → ℝ) (t : Fin (x + 1)) :
    IsBestReply V α q (pureStrat t) ↔ ∀ t' : Fin (x + 1), U V α q t' ≤ U V α q t := by
  constructor
  · intro h
    exact h t (by simp [pureStrat])
  · intro h r hr t'
    have hrt : r = t := by
      by_contra hne
      simp [pureStrat, hne] at hr
    subst hrt
    exact h t'

/-- A pure profile `(t, s)` is a Nash equilibrium if and only if neither player gains by
moving to another time. -/
theorem isNash_pure_iff (V α : ℝ) (t s : Fin (x + 1)) :
    IsNash V α (pureStrat t) (pureStrat s) ↔
      (∀ t' : ℕ, t' ≤ x → u V α t' s ≤ u V α t s) ∧
        (∀ s' : ℕ, s' ≤ x → u V α s' t ≤ u V α s t) := by
  rw [isNash_iff, bestReply_pure_iff, bestReply_pure_iff]
  simp only [U_pureStrat]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun t' ht' => h1 ⟨t', by omega⟩, fun s' hs' => h2 ⟨s', by omega⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨isMixed_pureStrat t, isMixed_pureStrat s, fun t' => h1 t' (Nat.le_of_lt_succ t'.isLt),
      fun s' => h2 s' (Nat.le_of_lt_succ s'.isLt)⟩

section Lemmas

variable {V α : ℝ}

/-- Against a player who quits at `0`, every time `T ≥ 1` yields `V`, the most possible. -/
theorem noDev_win (hV : 0 < V) (hα1 : α ≤ 1 / 2) {T : ℕ} (hT : 1 ≤ T) (t' : ℕ) :
    u V α t' 0 ≤ u V α T 0 := by
  have hαV : α * V ≤ V / 2 := by nlinarith
  unfold u
  split_ifs <;> first | omega | (push_cast; linarith)

/-- The player who quits at `0` against `T ≥ 1` has no profitable deviation if and only if
`T ≥ V` when `T < x`, and `x ≥ α V` when `T = x`. -/
theorem noDev_concede_iff (hV : 0 < V) (hα1 : α ≤ 1 / 2) {T : ℕ} (hT : 1 ≤ T) (hTx : T ≤ x) :
    (∀ s' : ℕ, s' ≤ x → u V α s' T ≤ u V α 0 T) ↔
      ((T < x → V ≤ (T : ℝ)) ∧ (T = x → α * V ≤ x)) := by
  have hαV : α * V ≤ V / 2 := by nlinarith
  have h0 : u V α 0 T = 0 := by
    unfold u
    split_ifs <;> first | omega | simp
  rw [h0]
  constructor
  · intro h
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have := h (T + 1) (by omega)
      unfold u at this
      rw [ite_eq_left (by omega)] at this
      linarith
    · have := h T hTx
      unfold u at this
      rw [ite_eq_right (by omega), ite_eq_left rfl] at this
      subst heq
      linarith
  · rintro ⟨h1, h2⟩ s' hs'
    unfold u
    rcases lt_trichotomy s' T with h | rfl | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      rcases Nat.lt_or_ge s' x with hlt | hge
      · have := h1 hlt
        linarith
      · have := h2 (by omega)
        have hx : (s' : ℝ) = x := by exact_mod_cast (show s' = x by omega)
        linarith
    · rw [ite_eq_left h]
      have := h1 (by omega)
      linarith

/-- If `1 ≤ S < T`, the player with `S` gains by quitting at `0`. -/
theorem not_noDev_lt {S T : ℕ} (hS : 1 ≤ S) (hST : S < T) :
    ¬ (∀ s' : ℕ, s' ≤ x → u V α s' T ≤ u V α S T) := by
  intro h
  have := h 0 (Nat.zero_le _)
  unfold u at this
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)] at this
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  push_cast at this
  linarith

/-- If `T = S < x`, either player gains by moving to `T + 1`. -/
theorem not_noDev_tie (hV : 0 < V) (hα1 : α ≤ 1 / 2) {T : ℕ} (hTx : T < x) :
    ¬ (∀ t' : ℕ, t' ≤ x → u V α t' T ≤ u V α T T) := by
  have hαV : α * V ≤ V / 2 := by nlinarith
  intro h
  have := h (T + 1) (by omega)
  unfold u at this
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl] at this
  linarith

/-- The pair `(x, x)` is an equilibrium if and only if `α V - x ≥ 0`. -/
theorem noDev_top_iff (hV : 0 < V) (hα0 : 0 ≤ α) :
    (∀ t' : ℕ, t' ≤ x → u V α t' x ≤ u V α x x) ↔ (x : ℝ) ≤ α * V := by
  have hxx : u V α x x = α * V - x := by
    unfold u
    simp
  rw [hxx]
  constructor
  · intro h
    have := h 0 (Nat.zero_le _)
    unfold u at this
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      simp only [Nat.cast_zero]
      positivity
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      push_cast at this
      linarith
  · intro h t' ht'
    unfold u
    rcases Nat.lt_or_ge t' x with hlt | hge
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have : (0 : ℝ) ≤ t' := Nat.cast_nonneg t'
      linarith
    · have hx : t' = x := by omega
      subst hx
      simp

end Lemmas

/-- **Proposition `prop:pure`.** The pure equilibria of `Γ(V, x, α)` are `(t, 0)` and `(0, t)`
for the times `t ≥ 1` with `t ≥ V` if `t < x`, and with `x ≥ α V` if `t = x`; and `(x, x)` if
`α V ≥ x`. Here `(t, s)` is a pure equilibrium if `(pureStrat t, pureStrat s)` is a Nash
equilibrium in mixed strategies. -/
theorem prop_pure {V α : ℝ} (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (t s : Fin (x + 1)) :
    IsNash V α (pureStrat t) (pureStrat s) ↔
      (s = 0 ∧ 1 ≤ (t : ℕ) ∧ ((t : ℕ) < x → V ≤ ((t : ℕ) : ℝ)) ∧
          ((t : ℕ) = x → α * V ≤ x)) ∨
        (t = 0 ∧ 1 ≤ (s : ℕ) ∧ ((s : ℕ) < x → V ≤ ((s : ℕ) : ℝ)) ∧
          ((s : ℕ) = x → α * V ≤ x)) ∨
        ((t : ℕ) = x ∧ (s : ℕ) = x ∧ (x : ℝ) ≤ α * V) := by
  rw [isNash_pure_iff]
  have hT : (t : ℕ) ≤ x := Nat.le_of_lt_succ t.isLt
  have hS : (s : ℕ) ≤ x := Nat.le_of_lt_succ s.isLt
  have hs0 : s = 0 ↔ (s : ℕ) = 0 := by rw [Fin.ext_iff]; rfl
  have ht0 : t = 0 ↔ (t : ℕ) = 0 := by rw [Fin.ext_iff]; rfl
  rw [hs0, ht0]
  generalize (t : ℕ) = T at *
  generalize (s : ℕ) = S at *
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy S T with hST | rfl | hST
    · -- the player with `S` must quit at `0`
      have hS0 : S = 0 := by
        by_contra hne
        exact not_noDev_lt (by omega) hST h2
      subst hS0
      left
      exact ⟨rfl, by omega, (noDev_concede_iff hV hα1 (by omega) hT).1 h2⟩
    · -- a tie must be at the horizon
      have hSx : S = x := by
        by_contra hne
        exact not_noDev_tie hV hα1 (by omega) h1
      subst hSx
      right; right
      exact ⟨rfl, rfl, (noDev_top_iff hV hα0).1 h1⟩
    · have hT0 : T = 0 := by
        by_contra hne
        exact not_noDev_lt (by omega) hST h1
      subst hT0
      right; left
      exact ⟨rfl, by omega, (noDev_concede_iff hV hα1 (by omega) hS).1 h1⟩
  · rintro (⟨rfl, hT1, h⟩ | ⟨rfl, hS1, h⟩ | ⟨rfl, rfl, h⟩)
    · exact ⟨fun t' _ => noDev_win hV hα1 hT1 t', (noDev_concede_iff hV hα1 hT1 hT).2 h⟩
    · exact ⟨(noDev_concede_iff hV hα1 hS1 hS).2 h, fun s' _ => noDev_win hV hα1 hS1 s'⟩
    · exact ⟨(noDev_top_iff hV hα0).2 h, (noDev_top_iff hV hα0).2 h⟩

end War.AllPure
