import KuhnLean.War.SpeSym

/-!
# Theorem `thm:spe` (b): all subgame-perfect equilibria for `V > 1` and `αV` not an integer

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition*.

* `stayer V α x τ₀` (`quitter V α x τ₀`): the behaviour strategy that stays (quits) at every
  `τ ≤ τ₀` and agrees with `sigmaStar` after `τ₀`. The asymmetric profiles of the theorem are
  `(stayer τ₀, quitter τ₀)` (player 1 stays, player 2 quits) and `(quitter τ₀, stayer τ₀)`
  (player 2 stays), for `τ₀ ∈ {0, …, m}`.
* `isSPE_stayer_quitter`: these profiles are subgame-perfect (for every `V > 0`).
* `spe_b_classify`: for `V > 1` and `αV` not an integer, the subgame-perfect equilibria are the
  symmetric one and these profiles.
* `spe_b_count`, `spe_b_count_int`: there are `1 + 2 max(0, x - k)` of them.
* `spe_b_classify_gen`, `spe_b_count_gen`, `spe_b_count_int_gen`: the same under the weaker
  hypothesis `αV ∉ {1, …, x}` (which covers `α = 0`, where `αV = 0` is an integer, and integer
  `αV > x`); the proof uses `αV ∉ ℤ` only to exclude `w = 0` in the stage games of the end zone.
* `quitter_quits_at_zero`: in each asymmetric one the other player quits at time 0.

Standing assumptions: `0 ≤ α ≤ 1/2`; for (b) `V > 1` and `αV ∉ ℤ`.
-/

open Finset

namespace War.SpeAsym

open War.SpeStage War.SpeModel War.SpeRec War.SpeSym

/-- Stay at every `τ ≤ τ₀`, then follow the symmetric equilibrium. -/
noncomputable def stayer (V α : ℝ) (x τ₀ : ℕ) : Beh x :=
  fun τ => if τ.val ≤ τ₀ then 1 else sigmaStar V α x τ

/-- Quit at every `τ ≤ τ₀`, then follow the symmetric equilibrium. -/
noncomputable def quitter (V α : ℝ) (x τ₀ : ℕ) : Beh x :=
  fun τ => if τ.val ≤ τ₀ then 0 else sigmaStar V α x τ

section

variable {V α : ℝ} {x : ℕ}

theorem isBeh_stayer (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (τ₀ : ℕ) :
    IsBeh (stayer V α x τ₀) := by
  intro τ; unfold stayer; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact isBeh_sigmaStar hV hα0 hα τ

theorem isBeh_quitter (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (τ₀ : ℕ) :
    IsBeh (quitter V α x τ₀) := by
  intro τ; unfold quitter; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact isBeh_sigmaStar hV hα0 hα τ

/-- Along the symmetric equilibrium, the stage game at `τ ≤ m` has `w < 0`. -/
theorem Wstar_succ_neg (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ : ℕ}
    (h : τ + k V α < x) : Wstar V α x (τ + 1) - 1 < 0 := by
  unfold Wstar
  by_cases h1 : τ + 1 + k V α < x
  · rw [ite_eq_left h1]
    linarith [aV_one_sub_lt hV hα0 hα (r_mem hV hα0 hα x (τ + 1)).1]
  · rw [ite_eq_right h1]
    have : x = τ + 1 + k V α := by omega
    have hx : (x : ℝ) - ((τ + 1 : ℕ) : ℝ) = k V α := by rw [this]; push_cast; ring
    rw [hx]; linarith [lt_k_add_one V α]

/-- The hypothesis of part (b) that is actually used: `αV ∉ {1, …, x}`. It follows from
`αV ∉ ℤ`, the hypothesis of the paper. -/
theorem notInt_weak (hnot : ∀ n : ℤ, α * V ≠ n) : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n :=
  fun n _ _ h => hnot n (by rw [h]; push_cast; rfl)

/-- Along the symmetric equilibrium, the stage game at `m < τ < x` has `w > 0` when
`αV ∉ {1, …, x}`. -/
theorem Wstar_succ_pos_gen (hV : 0 < V) (hα0 : 0 ≤ α)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) {τ : ℕ} (hτ : τ < x)
    (h : ¬ τ + k V α < x) : 0 < Wstar V α x (τ + 1) - 1 := by
  unfold Wstar
  rw [ite_eq_right (by omega)]
  have hle : (x : ℝ) - τ ≤ α * V := by
    have : (x : ℝ) ≤ τ + k V α := by exact_mod_cast (not_lt.1 h)
    linarith [k_le hV hα0]
  have hne : α * V ≠ (x : ℝ) - τ := by
    have := hint (x - τ) (by omega) (by omega)
    rwa [Nat.cast_sub hτ.le] at this
  have hlt : (x : ℝ) - τ < α * V := lt_of_le_of_ne hle (Ne.symm hne)
  push_cast
  linarith

/-- `(stay, quit)` is an equilibrium of `G(w₁, w₂)` whenever `w₂ < 0`. -/
theorem isStageEq_one_zero (hV : 0 < V) (hα : α ≤ 1 / 2) {w₁ w₂ : ℝ} (h₂ : w₂ < 0) :
    IsStageEq V α w₁ w₂ 1 0 := by
  have hc : 0 < (1 - α) * V := by nlinarith
  rw [isStageEq_iff]
  refine ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨fun _ => rfl, fun h => ?_⟩,
    ⟨fun h => ?_, fun _ => rfl⟩⟩
  · rw [gain_zero] at h; linarith
  · rw [gain_one] at h; linarith

/-- The asymmetric profile `(stayer τ₀, quitter τ₀)`, `τ₀ ≤ m`, is subgame-perfect. -/
theorem isSPE_stayer_quitter (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ₀ : ℕ}
    (hτ₀ : τ₀ + k V α < x) : IsSPE V α (stayer V α x τ₀) (quitter V α x τ₀) := by
  rw [isSPE_iff]
  refine ⟨isBeh_stayer hV hα0 hα τ₀, isBeh_quitter hV hα0 hα τ₀, fun τ hτ => ?_⟩
  rcases lt_or_ge τ₀ τ with hlt | hle
  · -- after `τ₀`: the symmetric equilibrium
    have e1 : W V α (stayer V α x τ₀) (quitter V α x τ₀) (τ + 1) = Wstar V α x (τ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro s hs hts
      unfold stayer quitter
      rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
      exact ⟨rfl, rfl⟩
    have e2 : W V α (quitter V α x τ₀) (stayer V α x τ₀) (τ + 1) = Wstar V α x (τ + 1) := by
      rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
      apply W_congr; intro s hs hts
      unfold stayer quitter
      rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
      exact ⟨rfl, rfl⟩
    rw [e1, e2]
    have h1 : stayer V α x τ₀ ⟨τ, hτ⟩ = sigmaStar V α x ⟨τ, hτ⟩ := by
      unfold stayer; rw [ite_eq_right (by simp; omega)]
    have h2 : quitter V α x τ₀ ⟨τ, hτ⟩ = sigmaStar V α x ⟨τ, hτ⟩ := by
      unfold quitter; rw [ite_eq_right (by simp; omega)]
    rw [h1, h2, symStage hV hα]
    exact sigmaStar_eq_symStay hV hα0 hα hτ
  · have h1 : stayer V α x τ₀ ⟨τ, hτ⟩ = 1 := by
      unfold stayer; rw [ite_eq_left (by simpa using hle)]
    have h2 : quitter V α x τ₀ ⟨τ, hτ⟩ = 0 := by
      unfold quitter; rw [ite_eq_left (by simpa using hle)]
    rw [h1, h2]
    apply isStageEq_one_zero hV hα
    rcases eq_or_lt_of_le hle with heq | hlt
    · -- at `τ₀`: the stage game `G(w, w)` with `w < 0`
      subst heq
      have e2 : W V α (quitter V α x τ) (stayer V α x τ) (τ + 1) = Wstar V α x (τ + 1) := by
        rw [← W_sigmaStar hV hα0 hα (τ + 1) hτ]
        apply W_congr; intro s hs hts
        unfold stayer quitter
        rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
        exact ⟨rfl, rfl⟩
      rw [e2]
      exact Wstar_succ_neg hV hα0 hα hτ₀
    · -- before `τ₀`: player 2 gets `0` from `τ + 1` on
      have hτ1 : τ + 1 < x := by omega
      rw [W_lt _ _ hτ1]
      have h1' : quitter V α x τ₀ ⟨τ + 1, hτ1⟩ = 0 := by
        unfold quitter; rw [ite_eq_left (by simp; omega)]
      have h2' : stayer V α x τ₀ ⟨τ + 1, hτ1⟩ = 1 := by
        unfold stayer; rw [ite_eq_left (by simp; omega)]
      rw [h1', h2', stagePay_quit_stay]
      norm_num

/-- In a subgame-perfect equilibrium (`V > 1`) that follows the symmetric one after `τ₀` and in
which player 1 stays and player 2 quits at `τ₀`, player 1 stays and player 2 quits at every
`τ ≤ τ₀` (Lemma `lem:stage` (ii) for the stage games `G(V - 1, -1)`). -/
theorem asym_tail (hV1 : 1 < V) (hα : α ≤ 1 / 2) {σ₁ σ₂ : Beh x} (hspe : IsSPE V α σ₁ σ₂)
    {τ₀ : ℕ} (hτ₀ : τ₀ < x)
    (hafter : ∀ t (ht : t < x), τ₀ + 1 ≤ t →
      σ₁ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩ ∧ σ₂ ⟨t, ht⟩ = sigmaStar V α x ⟨t, ht⟩)
    (h10 : σ₁ ⟨τ₀, hτ₀⟩ = 1 ∧ σ₂ ⟨τ₀, hτ₀⟩ = 0) :
    σ₁ = stayer V α x τ₀ ∧ σ₂ = quitter V α x τ₀ := by
  have hV : 0 < V := by linarith
  have hst := (isSPE_iff.1 hspe).2.2
  have hbefore : ∀ τ ≤ τ₀, ∀ h : τ < x, σ₁ ⟨τ, h⟩ = 1 ∧ σ₂ ⟨τ, h⟩ = 0 := by
    refine down_induction (x := τ₀) (P := fun τ => ∀ h : τ < x, σ₁ ⟨τ, h⟩ = 1 ∧ σ₂ ⟨τ, h⟩ = 0)
      ?_ ?_
    · intro h; exact h10
    · intro τ hτ ih h
      have hτ1 : τ + 1 < x := by omega
      have ih' := ih hτ1
      have e1 : W V α σ₁ σ₂ (τ + 1) = V := by
        rw [W_lt _ _ hτ1, ih'.1, ih'.2, stagePay_stay_quit]
      have e2 : W V α σ₂ σ₁ (τ + 1) = 0 := by
        rw [W_lt _ _ hτ1, ih'.1, ih'.2, stagePay_quit_stay]
      have hstage := hst τ h
      rw [e1, e2] at hstage
      exact (stage_ii hV hα (by linarith) (by norm_num)).1 hstage
  constructor
  · funext τ
    unfold stayer
    split_ifs with hle
    · exact (hbefore τ.val hle τ.isLt).1
    · exact (hafter τ.val τ.isLt (by omega)).1
  · funext τ
    unfold quitter
    split_ifs with hle
    · exact (hbefore τ.val hle τ.isLt).2
    · exact (hafter τ.val τ.isLt (by omega)).2

/-- **Theorem `thm:spe` (b), the list**, under the weaker hypothesis `αV ∉ {1, …, x}` in place
of `αV ∉ ℤ` (see `spe_b_classify` for the paper's form). If `V > 1`, the
subgame-perfect equilibria are the symmetric one and, when `αV < x`, for each `τ₀ ∈ {0, …, m}` and
each player, the profile that agrees with the symmetric one after `τ₀` and in which at every
`τ ≤ τ₀` that player stays and the other player quits. -/
theorem spe_b_classify_gen (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) (σ₁ σ₂ : Beh x) :
    IsSPE V α σ₁ σ₂ ↔ (σ₁ = sigmaStar V α x ∧ σ₂ = sigmaStar V α x) ∨
      (α * V < x ∧ ∃ τ₀ ≤ m V α x, (σ₁ = stayer V α x τ₀ ∧ σ₂ = quitter V α x τ₀) ∨
        (σ₁ = quitter V α x τ₀ ∧ σ₂ = stayer V α x τ₀)) := by
  have hV : 0 < V := by linarith
  constructor
  · intro hspe
    classical
    by_cases hsym : ∀ t (ht : t < x), σ₁ ⟨t, ht⟩ = σ₂ ⟨t, ht⟩
    · left
      have := suffix_sym hV hα0 hα hspe (τ₁ := 0) (fun t ht _ => hsym t ht)
      exact ⟨funext fun τ => (this τ.val τ.isLt (Nat.zero_le _)).1,
        funext fun τ => (this τ.val τ.isLt (Nat.zero_le _)).2⟩
    · right
      obtain ⟨t₁, ht₁, hne₁⟩ : ∃ t, ∃ ht : t < x, σ₁ ⟨t, ht⟩ ≠ σ₂ ⟨t, ht⟩ := by
        by_contra hc
        apply hsym
        intro t ht
        by_contra hne
        exact hc ⟨t, ht, hne⟩
      let S := (range x).filter (fun t => ∃ h : t < x, σ₁ ⟨t, h⟩ ≠ σ₂ ⟨t, h⟩)
      have hS : S.Nonempty := ⟨t₁, mem_filter.2 ⟨mem_range.2 ht₁, ht₁, hne₁⟩⟩
      set τ₀ := S.max' hS with hτ₀def
      have hτ₀S : τ₀ ∈ S := S.max'_mem hS
      obtain ⟨hτ₀x, hne⟩ := (mem_filter.1 hτ₀S).2
      have hafter_sym : ∀ t (ht : t < x), τ₀ + 1 ≤ t → σ₁ ⟨t, ht⟩ = σ₂ ⟨t, ht⟩ := by
        intro t ht hle
        by_contra hne'
        have hmem : t ∈ S := mem_filter.2 ⟨mem_range.2 ht, ht, hne'⟩
        have := S.le_max' t hmem
        omega
      have hafter := suffix_sym hV hα0 hα hspe hafter_sym
      have e1 : W V α σ₁ σ₂ (τ₀ + 1) = Wstar V α x (τ₀ + 1) := by
        rw [← W_sigmaStar hV hα0 hα (τ₀ + 1) hτ₀x]
        apply W_congr; intro s hs hts; exact hafter s hs hts
      have e2 : W V α σ₂ σ₁ (τ₀ + 1) = Wstar V α x (τ₀ + 1) := by
        rw [← W_sigmaStar hV hα0 hα (τ₀ + 1) hτ₀x]
        apply W_congr; intro s hs hts; exact ⟨(hafter s hs hts).2, (hafter s hs hts).1⟩
      have hstage := (isSPE_iff.1 hspe).2.2 τ₀ hτ₀x
      rw [e1, e2] at hstage
      by_cases hin : τ₀ + k V α < x
      · have hneg := Wstar_succ_neg hV hα0 hα hin
        rw [stage_iii hV hα hneg hneg] at hstage
        have hcond := (cond_iff hV hα0 τ₀).2 hin
        refine ⟨hcond.1, τ₀, hcond.2, ?_⟩
        rcases hstage with h10 | h01 | hmix
        · left
          exact asym_tail hV1 hα hspe hτ₀x hafter h10
        · right
          have := asym_tail hV1 hα (isSPE_comm.1 hspe) hτ₀x
            (fun t ht hlt => ⟨(hafter t ht hlt).2, (hafter t ht hlt).1⟩) ⟨h01.2, h01.1⟩
          exact ⟨this.2, this.1⟩
        · exact absurd (hmix.1.trans hmix.2.symm) hne
      · have hpos := Wstar_succ_pos_gen hV hα0 hint hτ₀x hin
        rw [stage_i hV hα hpos hpos] at hstage
        exact absurd (hstage.1.trans hstage.2.symm) hne
  · rintro (⟨rfl, rfl⟩ | ⟨hx, τ₀, hτ₀, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact isSPE_sigmaStar hV hα0 hα
    · exact isSPE_stayer_quitter hV hα0 hα ((cond_iff hV hα0 τ₀).1 ⟨hx, hτ₀⟩)
    · exact isSPE_comm.1 (isSPE_stayer_quitter hV hα0 hα ((cond_iff hV hα0 τ₀).1 ⟨hx, hτ₀⟩))

/-! ### Counting -/

/-- The list of Theorem `thm:spe` (b): `none` is the symmetric equilibrium, `some (τ₀, true)`
the profile in which player 1 stays and player 2 quits at `τ ≤ τ₀`, `some (τ₀, false)` the one in
which player 2 stays; `τ₀ < x - k` means `τ₀ ≤ m` (and `αV < x`). -/
noncomputable def speOf (V α : ℝ) (x : ℕ) : Option (Fin (x - k V α) × Bool) → Beh x × Beh x
  | none => (sigmaStar V α x, sigmaStar V α x)
  | some (τ₀, true) => (stayer V α x τ₀, quitter V α x τ₀)
  | some (τ₀, false) => (quitter V α x τ₀, stayer V α x τ₀)

theorem stayer_zero {τ₀ : ℕ} (h : 0 < x) : stayer V α x τ₀ ⟨0, h⟩ = 1 := by
  unfold stayer; rw [ite_eq_left (Nat.zero_le _)]

theorem quitter_zero {τ₀ : ℕ} (h : 0 < x) : quitter V α x τ₀ ⟨0, h⟩ = 0 := by
  unfold quitter; rw [ite_eq_left (Nat.zero_le _)]

theorem stayer_ne_quitter {τ₀ τ₁ : ℕ} (h : 0 < x) : stayer V α x τ₀ ≠ quitter V α x τ₁ := by
  intro heq
  have := congrFun heq ⟨0, h⟩
  rw [stayer_zero h, quitter_zero h] at this
  norm_num at this

theorem quitter_inj_aux (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {τ₀ τ₁ : ℕ}
    (h₁ : τ₁ + k V α < x) (hlt : τ₀ < τ₁) : quitter V α x τ₀ ≠ quitter V α x τ₁ := by
  intro heq
  have := congrFun heq ⟨τ₁, by omega⟩
  unfold quitter at this
  rw [ite_eq_right (by simp; omega), ite_eq_left (by simp)] at this
  rw [sigmaStar_apply hV hα0] at this
  simp only at this
  rw [ite_eq_left h₁] at this
  exact (r_pos hV hα0 hα x τ₁).ne' this

theorem speOf_injective (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    Function.Injective (speOf V α x) := by
  have hq : ∀ τ₀ τ₁ : Fin (x - k V α), quitter V α x τ₀ = quitter V α x τ₁ → τ₀ = τ₁ := by
    intro τ₀ τ₁ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact quitter_inj_aux hV hα0 hα (by omega) hlt heq
    · exact quitter_inj_aux hV hα0 hα (by omega) hlt heq.symm
  have hx : ∀ τ : Fin (x - k V α), 0 < x := fun τ => by have := τ.isLt; omega
  intro o₁ o₂ heq
  rcases o₁ with _ | ⟨τ₀, b₀⟩ <;> rcases o₂ with _ | ⟨τ₁, b₁⟩
  · rfl
  · cases b₁ <;> simp only [speOf, Prod.mk.injEq] at heq
    · exact absurd (heq.2.symm.trans heq.1) (stayer_ne_quitter (hx τ₁))
    · exact absurd (heq.1.symm.trans heq.2) (stayer_ne_quitter (hx τ₁))
  · cases b₀ <;> simp only [speOf, Prod.mk.injEq] at heq
    · exact absurd (heq.2.trans heq.1.symm) (stayer_ne_quitter (hx τ₀))
    · exact absurd (heq.1.trans heq.2.symm) (stayer_ne_quitter (hx τ₀))
  · cases b₀ <;> cases b₁ <;> simp only [speOf, Prod.mk.injEq] at heq
    · rw [hq τ₀ τ₁ heq.1]
    · exact absurd heq.2 (stayer_ne_quitter (hx τ₀))
    · exact absurd heq.1 (stayer_ne_quitter (hx τ₀))
    · rw [hq τ₀ τ₁ heq.2]

/-- The set of subgame-perfect equilibria is the list of Theorem `thm:spe` (b). -/
theorem speSet_eq_range (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2} = Set.range (speOf V α x) := by
  have hV : 0 < V := by linarith
  ext ⟨σ₁, σ₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [spe_b_classify_gen hV1 hα0 hα hint]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hx, τ₀, hτ₀, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨none, rfl⟩
    · have := (cond_iff hV hα0 τ₀).1 ⟨hx, hτ₀⟩
      exact ⟨some (⟨τ₀, by omega⟩, true), rfl⟩
    · have := (cond_iff hV hα0 τ₀).1 ⟨hx, hτ₀⟩
      exact ⟨some (⟨τ₀, by omega⟩, false), rfl⟩
  · rintro ⟨o, h⟩
    rcases o with _ | ⟨τ₀, b⟩
    · simp only [speOf, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · have hlt := τ₀.isLt
      have hc := (cond_iff (x := x) hV hα0 τ₀.val).2 (by omega)
      cases b <;> simp only [speOf, Prod.mk.injEq] at h
      · exact Or.inr ⟨hc.1, τ₀.val, hc.2, Or.inr ⟨h.1.symm, h.2.symm⟩⟩
      · exact Or.inr ⟨hc.1, τ₀.val, hc.2, Or.inl ⟨h.1.symm, h.2.symm⟩⟩

/-- **Theorem `thm:spe` (b), the number.** There are `1 + 2 max(0, x - k)` subgame-perfect
equilibria (`x - k` is truncated subtraction of natural numbers). -/
theorem spe_b_count_gen (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) := by
  have hV : 0 < V := by linarith
  rw [speSet_eq_range hV1 hα0 hα hint, ← Set.image_univ,
    (speOf_injective hV hα0 hα).encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  congr 1
  ring

/-- **Theorem `thm:spe` (b), the number, with `max`:** `1 + 2 max(0, x - ⌊αV⌋)`. -/
theorem spe_b_count_int_gen (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hint : ∀ n : ℕ, 1 ≤ n → n ≤ x → α * V ≠ n) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
      ((({p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard : ℕ) : ℤ) =
        1 + 2 * max 0 ((x : ℤ) - ⌊α * V⌋)) := by
  have hV : 0 < V := by linarith
  have hc := spe_b_count_gen (x := x) hV1 hα0 hα hint
  have hfin : {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite := Set.finite_of_encard_eq_coe hc
  refine ⟨hfin, ?_⟩
  have hn : {p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard = 1 + 2 * (x - k V α) := by
    rw [← Set.Finite.cast_ncard_eq hfin] at hc
    exact_mod_cast hc
  rw [hn, ← k_eq_floor hV hα0]
  push_cast
  rcases le_or_gt (k V α) x with h | h
  · rw [Nat.cast_sub h, max_eq_right (by omega)]
  · rw [Nat.sub_eq_zero_of_le h.le, max_eq_left (by omega)]
    simp

/-- **Theorem `thm:spe` (b), the list**, with the paper's hypothesis: `V > 1` and `αV` is not an
integer. -/
theorem spe_b_classify (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hnot : ∀ n : ℤ, α * V ≠ n) (σ₁ σ₂ : Beh x) :
    IsSPE V α σ₁ σ₂ ↔ (σ₁ = sigmaStar V α x ∧ σ₂ = sigmaStar V α x) ∨
      (α * V < x ∧ ∃ τ₀ ≤ m V α x, (σ₁ = stayer V α x τ₀ ∧ σ₂ = quitter V α x τ₀) ∨
        (σ₁ = quitter V α x τ₀ ∧ σ₂ = stayer V α x τ₀)) :=
  spe_b_classify_gen hV1 hα0 hα (notInt_weak hnot) σ₁ σ₂

/-- **Theorem `thm:spe` (b), the number**, with the paper's hypothesis. -/
theorem spe_b_count (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hnot : ∀ n : ℤ, α * V ≠ n) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((1 + 2 * (x - k V α) : ℕ) : ℕ∞) :=
  spe_b_count_gen hV1 hα0 hα (notInt_weak hnot)

/-- **Theorem `thm:spe` (b), the number with `max`**, with the paper's hypothesis. -/
theorem spe_b_count_int (hV1 : 1 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hnot : ∀ n : ℤ, α * V ≠ n) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
      ((({p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard : ℕ) : ℤ) =
        1 + 2 * max 0 ((x : ℤ) - ⌊α * V⌋)) :=
  spe_b_count_int_gen hV1 hα0 hα (notInt_weak hnot)

/-- **Theorem `thm:spe` (b), last claim.** In each asymmetric subgame-perfect equilibrium the
player that does not stay quits at time 0: its strategy quits at `0` with probability 1. -/
theorem quitter_quits_at_zero {τ₀ : ℕ} (h : 0 < x) :
    quitter V α x τ₀ ⟨0, h⟩ = 0 ∧ induced (quitter V α x τ₀) 0 = 1 := by
  refine ⟨quitter_zero h, ?_⟩
  unfold induced
  rw [ite_eq_left h, stayAt_of_lt _ h, quitter_zero h]
  simp

end

end War.SpeAsym
