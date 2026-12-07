import KuhnLean.War.SpeAsym

/-!
# The remark after Theorem `thm:spe`: where the count fails

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition* closes with a remark: for
`V > 1` the count of Theorem `thm:spe`(b) holds also when `αV` is `0` or an integer larger than
`x`, and for `αV ∈ {1, …, x}`, or for `V = 1` and `x ≥ 2`, some stage games have `wᵢ = 0` and a
continuum of equilibria, so that the count does not apply. This file makes the remark precise.

* `spe_infinite_of_int`: if `αV ∈ {1, …, x}` (for every `V > 0`), the dynamic game has infinitely
  many subgame-perfect equilibria. With `spe_b_count_gen` (`SpeAsym.lean`) this shows that for
  `V > 1` the count `1 + 2 max(0, x - k)` holds exactly when `αV ∉ {1, …, x}`; in particular it
  holds for the integer values `αV = 0` (`α = 0`) and `αV > x`, which the remark includes.
* `spe_b_sharp`: for `V > 1`, the set of subgame-perfect equilibria has `1 + 2 max(0, x - k)`
  elements iff `αV ∉ {1, …, x}`.
* `spe_infinite_V_one`: if `V = 1` and `x ≥ 2`, there are infinitely many subgame-perfect
  equilibria. (For `V = 1` and `x = 1` the only stage game has `w = αV - 1 < 0`, and the paper's
  program finds the three equilibria that both counts of the theorem give; this case is not
  formalised here.)

The equilibria are explicit: for `αV = k ∈ {1, …, x}` and `s ∈ [0, 1]`, player 1 uses
`stayer (x - k)`, player 2 quits before `x - k`, stays with probability `s` at `x - k` (where the
stage game is `G(0, 0)`) and follows the symmetric equilibrium afterwards. For `V = 1` and
`a ∈ [0, 1/3]`: at time 0 player 1 stays with probability `a` and player 2 stays (the stage game
is `G(0, -1)`), at time 1 player 1 stays and player 2 quits, and both follow the symmetric
equilibrium from time 2 on.
-/

open Finset

namespace War.SpeRemark

open War.SpeStage War.SpeModel War.SpeRec War.SpeSym War.SpeAsym

/-- Quit before `τ₁`, stay with probability `s` at `τ₁`, then follow the symmetric
equilibrium. -/
noncomputable def contStrat (V α : ℝ) (x τ₁ : ℕ) (s : ℝ) : Beh x :=
  fun τ => if τ.val < τ₁ then 0 else if τ.val = τ₁ then s else sigmaStar V α x τ

section

variable {V α : ℝ} {x : ℕ}

/-- The profiles of the continuum for integer `αV = k₀ ∈ {1, …, x}` are subgame-perfect. -/
theorem isSPE_cont (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {k₀ : ℕ} (hk1 : 1 ≤ k₀)
    (hkx : k₀ ≤ x) (hαV : α * V = k₀) {s : ℝ} (hs : IsProb s) :
    IsSPE V α (stayer V α x (x - k₀)) (contStrat V α x (x - k₀) s) := by
  have hk : k V α = k₀ := by unfold k; rw [hαV, Nat.floor_natCast]
  -- the value of the symmetric continuation from `x - k₀ + 1` is `1`
  have hW1 : Wstar V α x (x - k₀ + 1) = 1 := by
    unfold Wstar
    rw [hk, ite_eq_right (by omega), hαV]
    have : ((x - k₀ + 1 : ℕ) : ℝ) = (x : ℝ) - k₀ + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkx]; push_cast; ring
    rw [this]; ring
  have hcS : ∀ t (ht : t < x), x - k₀ < t →
      stayer V α x (x - k₀) ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ ∧
        contStrat V α x (x - k₀) s ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ := by
    intro t ht hlt
    unfold stayer contStrat
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  have hbeh : IsBeh (contStrat V α x (x - k₀) s) := by
    intro τ; unfold contStrat; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hs
    · exact isBeh_sigmaStar hV hα0 hα τ
  rw [isSPE_iff]
  refine ⟨isBeh_stayer hV hα0 hα _, hbeh, fun τ hτ => ?_⟩
  rcases lt_trichotomy τ (x - k₀) with hlt | heq | hgt
  · -- before `x - k₀`: player 1 stays, player 2 quits; player 2's value from `τ + 1` is `0`
    have h1 : stayer V α x (x - k₀) ⟨τ, hτ⟩ = 1 := by
      unfold stayer; rw [ite_eq_left (by simp; omega)]
    have h2 : contStrat V α x (x - k₀) s ⟨τ, hτ⟩ = 0 := by
      unfold contStrat; rw [ite_eq_left (by simpa using hlt)]
    rw [h1, h2]
    apply isStageEq_one_zero hV hα
    have hτ1 : τ + 1 < x := by omega
    rw [W_lt _ _ hτ1]
    have hs1 : stayer V α x (x - k₀) ⟨τ + 1, hτ1⟩ = 1 := by
      unfold stayer; rw [ite_eq_left (by simp; omega)]
    rw [hs1]
    rcases lt_or_eq_of_le (show τ + 1 ≤ x - k₀ by omega) with h' | h'
    · have hc : contStrat V α x (x - k₀) s ⟨τ + 1, hτ1⟩ = 0 := by
        unfold contStrat; rw [ite_eq_left (by simpa using h')]
      rw [hc, stagePay_quit_stay]; norm_num
    · have hc : contStrat V α x (x - k₀) s ⟨τ + 1, hτ1⟩ = s := by
        unfold contStrat; rw [ite_eq_right (by simp; omega), ite_eq_left (by simpa using h')]
      have hW : W V α (contStrat V α x (x - k₀) s) (stayer V α x (x - k₀)) (τ + 1 + 1) =
          Wstar V α x (τ + 1 + 1) := by
        rw [← W_sigmaStar hV hα0 hα (τ + 1 + 1) (by omega)]
        apply W_congr; intro t ht hle
        exact ⟨(hcS t ht (by omega)).2, (hcS t ht (by omega)).1⟩
      rw [hc, hW, show τ + 1 + 1 = x - k₀ + 1 by omega, hW1]
      unfold stagePay; ring_nf; norm_num
  · -- at `x - k₀`: the stage game `G(0, 0)`, where `(stay, s)` is an equilibrium
    subst heq
    have h1 : stayer V α x (x - k₀) ⟨x - k₀, hτ⟩ = 1 := by
      unfold stayer; rw [ite_eq_left (by simp)]
    have h2 : contStrat V α x (x - k₀) s ⟨x - k₀, hτ⟩ = s := by
      unfold contStrat; rw [ite_eq_right (by simp), ite_eq_left (by simp)]
    have e1 : W V α (stayer V α x (x - k₀)) (contStrat V α x (x - k₀) s) (x - k₀ + 1) =
        Wstar V α x (x - k₀ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (x - k₀ + 1) hτ]
      apply W_congr; intro t ht hle; exact hcS t ht (by omega)
    have e2 : W V α (contStrat V α x (x - k₀) s) (stayer V α x (x - k₀)) (x - k₀ + 1) =
        Wstar V α x (x - k₀ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (x - k₀ + 1) hτ]
      apply W_congr; intro t ht hle
      exact ⟨(hcS t ht (by omega)).2, (hcS t ht (by omega)).1⟩
    rw [h1, h2, e1, e2, hW1, sub_self, isStageEq_iff]
    have hc : 0 < (1 - α) * V := by nlinarith
    refine ⟨⟨zero_le_one, le_rfl⟩, hs, ⟨fun _ => rfl, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · unfold gain at h; nlinarith [hs.1, hs.2]
    · rw [gain_one] at h; exact absurd h (lt_irrefl 0)
    · rw [gain_one] at h; exact absurd h (lt_irrefl 0)
  · -- after `x - k₀`: the symmetric equilibrium
    have hh := hcS τ hτ hgt
    have e1 : W V α (stayer V α x (x - k₀)) (contStrat V α x (x - k₀) s) (τ + 1) =
        Wstar V α x (τ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro t ht hle; exact hcS t ht (by omega)
    have e2 : W V α (contStrat V α x (x - k₀) s) (stayer V α x (x - k₀)) (τ + 1) =
        Wstar V α x (τ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro t ht hle
      exact ⟨(hcS t ht (by omega)).2, (hcS t ht (by omega)).1⟩
    rw [e1, e2, hh.1, hh.2, symStage hV hα]
    exact sigmaStar_eq_symStay hV hα0 hα hτ

/-- **If `αV ∈ {1, …, x}`, there are infinitely many subgame-perfect equilibria.** -/
theorem spe_infinite_of_int (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {k₀ : ℕ}
    (hk1 : 1 ≤ k₀) (hkx : k₀ ≤ x) (hαV : α * V = k₀) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Infinite := by
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
  have hτ : x - k₀ < x := by omega
  refine Set.infinite_of_injective_forall_mem
    (f := fun s : Set.Icc (0 : ℝ) 1 => (stayer V α x (x - k₀), contStrat V α x (x - k₀) s.1))
    ?_ ?_
  · intro s s' h
    have := congrFun (congrArg Prod.snd h) ⟨x - k₀, hτ⟩
    simp only [contStrat] at this
    rw [ite_eq_right (by simp), ite_eq_left (by simp), ite_eq_right (by simp),
      ite_eq_left (by simp)] at this
    exact Subtype.ext this
  · intro s
    exact isSPE_cont hV hα0 hα hk1 hkx hαV ⟨s.2.1, s.2.2⟩

/-- **For `V > 1` the count of Theorem `thm:spe` (b) holds exactly when `αV ∉ {1, …, x}`.** -/
theorem spe_b_sharp (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n := by
  constructor
  · intro h n hn1 hnx hαV
    have hinf := spe_infinite_of_int (x := x) (by linarith) hα0 hα hn1 hnx hαV
    rw [hinf.encard_eq] at h
    exact ENat.top_ne_natCast _ h
  · exact spe_b_count_gen hV1 hα0 hα

/-- Player 1's strategy in the continuum for `V = 1`: stay with probability `a` at `0`, stay at
`1`, then follow the symmetric equilibrium. -/
noncomputable def oneStrat₁ (V α : ℝ) (x : ℕ) (a : ℝ) : Beh x :=
  fun τ => if τ.val = 0 then a else if τ.val = 1 then 1 else sigmaStar V α x τ

/-- Player 2's strategy in the continuum for `V = 1`: stay at `0`, quit at `1`, then follow the
symmetric equilibrium. -/
noncomputable def oneStrat₂ (V α : ℝ) (x : ℕ) : Beh x :=
  fun τ => if τ.val = 0 then 1 else if τ.val = 1 then 0 else sigmaStar V α x τ

/-- For `V = 1` and `x ≥ 2` the profiles of the continuum are subgame-perfect. -/
theorem isSPE_one (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hx : 2 ≤ x) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 3) : IsSPE 1 α (oneStrat₁ 1 α x a) (oneStrat₂ 1 α x) := by
  have hV : (0 : ℝ) < 1 := one_pos
  have hk : k 1 α = 0 := by
    unfold k; apply Nat.floor_eq_zero.2; nlinarith
  have hS : ∀ t (ht : t < x), 2 ≤ t →
      oneStrat₁ 1 α x a ⟨t, ht⟩ = sigmaStar 1 α x ⟨t, ht⟩ ∧
        oneStrat₂ 1 α x ⟨t, ht⟩ = sigmaStar 1 α x ⟨t, ht⟩ := by
    intro t ht h2
    unfold oneStrat₁ oneStrat₂
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  have hb1 : IsBeh (oneStrat₁ 1 α x a) := by
    intro τ; unfold oneStrat₁; split_ifs
    · exact ⟨ha0, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact isBeh_sigmaStar hV hα0 hα τ
  have hb2 : IsBeh (oneStrat₂ 1 α x) := by
    intro τ; unfold oneStrat₂; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact isBeh_sigmaStar hV hα0 hα τ
  have e1 : ∀ τ, 1 ≤ τ → τ < x →
      W 1 α (oneStrat₁ 1 α x a) (oneStrat₂ 1 α x) (τ + 1) = Wstar 1 α x (τ + 1) ∧
        W 1 α (oneStrat₂ 1 α x) (oneStrat₁ 1 α x a) (τ + 1) = Wstar 1 α x (τ + 1) := by
    intro τ h1 hτ
    constructor
    · rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro t ht hle; exact hS t ht (by omega)
    · rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro t ht hle; exact ⟨(hS t ht (by omega)).2, (hS t ht (by omega)).1⟩
  rw [isSPE_iff]
  refine ⟨hb1, hb2, fun τ hτ => ?_⟩
  rcases Nat.lt_or_ge τ 2 with hlt | hge
  · interval_cases τ
    · -- time 0: the stage game `G(0, -1)`, where `(a, stay)` is an equilibrium for `a ≤ 1/3`
      have h1 : oneStrat₁ 1 α x a ⟨0, hτ⟩ = a := by unfold oneStrat₁; rw [ite_eq_left rfl]
      have h2 : oneStrat₂ 1 α x ⟨0, hτ⟩ = 1 := by unfold oneStrat₂; rw [ite_eq_left rfl]
      have hx1 : 0 + 1 < x := by omega
      have v1 : W 1 α (oneStrat₁ 1 α x a) (oneStrat₂ 1 α x) (0 + 1) = 1 := by
        rw [W_lt _ _ hx1]
        have : oneStrat₁ 1 α x a ⟨0 + 1, hx1⟩ = 1 := by
          unfold oneStrat₁; rw [ite_eq_right (by simp), ite_eq_left (by simp)]
        have h' : oneStrat₂ 1 α x ⟨0 + 1, hx1⟩ = 0 := by
          unfold oneStrat₂; rw [ite_eq_right (by simp), ite_eq_left (by simp)]
        rw [this, h', stagePay_stay_quit]
      have v2 : W 1 α (oneStrat₂ 1 α x) (oneStrat₁ 1 α x a) (0 + 1) = 0 := by
        rw [W_lt _ _ hx1]
        have : oneStrat₁ 1 α x a ⟨0 + 1, hx1⟩ = 1 := by
          unfold oneStrat₁; rw [ite_eq_right (by simp), ite_eq_left (by simp)]
        have h' : oneStrat₂ 1 α x ⟨0 + 1, hx1⟩ = 0 := by
          unfold oneStrat₂; rw [ite_eq_right (by simp), ite_eq_left (by simp)]
        rw [this, h', stagePay_quit_stay]
      rw [h1, h2, v1, v2, isStageEq_iff]
      refine ⟨⟨ha0, by linarith⟩, ⟨zero_le_one, le_rfl⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun _ => rfl, fun h => ?_⟩⟩
      · rw [gain_one] at h; norm_num at h
      · rw [gain_one] at h; norm_num at h
      · unfold gain at h; nlinarith
    · -- time 1: the stage game `G(w, w)` with `w < 0`, where `(stay, quit)` is an equilibrium
      have h1 : oneStrat₁ 1 α x a ⟨1, hτ⟩ = 1 := by
        unfold oneStrat₁; rw [ite_eq_right (by simp), ite_eq_left rfl]
      have h2 : oneStrat₂ 1 α x ⟨1, hτ⟩ = 0 := by
        unfold oneStrat₂; rw [ite_eq_right (by simp), ite_eq_left rfl]
      rw [h1, h2]
      apply isStageEq_one_zero hV hα
      rw [(e1 1 le_rfl hτ).2]
      exact Wstar_succ_neg hV hα0 hα (by rw [hk]; omega)
  · -- from time 2 on: the symmetric equilibrium
    have hh := hS τ hτ hge
    rw [(e1 τ (by omega) hτ).1, (e1 τ (by omega) hτ).2, hh.1, hh.2, symStage hV hα]
    exact sigmaStar_eq_symStay hV hα0 hα hτ

/-- **If `V = 1` and `x ≥ 2`, there are infinitely many subgame-perfect equilibria.** -/
theorem spe_infinite_V_one (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hx : 2 ≤ x) :
    {p : Beh x × Beh x | IsSPE 1 α p.1 p.2}.Infinite := by
  have : Infinite (Set.Icc (0 : ℝ) (1 / 3)) := (Set.Icc_infinite (by norm_num)).to_subtype
  have h0 : 0 < x := by omega
  refine Set.infinite_of_injective_forall_mem
    (f := fun a : Set.Icc (0 : ℝ) (1 / 3) => (oneStrat₁ 1 α x a.1, oneStrat₂ 1 α x)) ?_ ?_
  · intro a a' h
    have := congrFun (congrArg Prod.fst h) ⟨0, h0⟩
    simp only [oneStrat₁, ite_true] at this
    exact Subtype.ext this
  · intro a
    exact isSPE_one hα0 hα hx a.2.1 a.2.2

end

end War.SpeRemark
