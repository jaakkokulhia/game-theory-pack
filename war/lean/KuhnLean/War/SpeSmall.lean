import KuhnLean.War.SpeModel

/-!
# Theorem `thm:spe` (c): for `V < 1` there are exactly `3^x` subgame-perfect equilibria

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition*.

Every continuation value is at most `V` (`W_le_V`), so for `V < 1` every stage game `G(w)` along
any profile has `w₁ < 0` and `w₂ < 0`, and exactly three equilibria (Lemma `lem:stage` (iii)),
indexed by `j : Fin 3` in `eqOf`: `0` player 1 stays and player 2 quits, `1` player 1 quits and
player 2 stays, `2` the mixed equilibrium. A choice `c : Fin x → Fin 3` of one of them at each time
determines, by backward induction (`cVal`), a profile `cProf c`; `spe_c_range` and
`cProf_injective` show that `c ↦ cProf c` is a bijection onto the subgame-perfect equilibria, so
there are `3^x` of them (`spe_c`).

Standing assumptions: `0 < V`, `0 ≤ α ≤ 1/2`; for (c) `V < 1`.
-/

open Finset

namespace War.SpeSmall

open War.SpeStage War.SpeModel

/-- The three equilibria of `G(w₁, w₂)` for `w₁, w₂ < 0` (Lemma `lem:stage` (iii)). -/
noncomputable def eqOf (V α w₁ w₂ : ℝ) (j : Fin 3) : ℝ × ℝ :=
  ![(1, 0), (0, 1), (mixStay V α w₂, mixStay V α w₁)] j

/-- The payoffs of the players in the equilibrium `eqOf V α w₁ w₂ j`. -/
noncomputable def stageVal (V α w₁ w₂ : ℝ) (j : Fin 3) : ℝ × ℝ :=
  (stagePay V α w₁ (eqOf V α w₁ w₂ j).1 (eqOf V α w₁ w₂ j).2,
    stagePay V α w₂ (eqOf V α w₁ w₂ j).2 (eqOf V α w₁ w₂ j).1)

/-- The continuation values, by backward induction, when the equilibrium `c τ` is played at
each `τ < x`. -/
noncomputable def cVal (V α : ℝ) {x : ℕ} (c : Fin x → Fin 3) (τ : ℕ) : ℝ × ℝ :=
  if h : τ < x then
    stageVal V α ((cVal V α c (τ + 1)).1 - 1) ((cVal V α c (τ + 1)).2 - 1) (c ⟨τ, h⟩)
  else (α * V, α * V)
termination_by x - τ

/-- The profile in which the equilibrium `c τ` of the stage game at `τ` is played. -/
noncomputable def cProf (V α : ℝ) {x : ℕ} (c : Fin x → Fin 3) : Beh x × Beh x :=
  (fun τ => (eqOf V α ((cVal V α c (τ.val + 1)).1 - 1) ((cVal V α c (τ.val + 1)).2 - 1) (c τ)).1,
    fun τ => (eqOf V α ((cVal V α c (τ.val + 1)).1 - 1) ((cVal V α c (τ.val + 1)).2 - 1) (c τ)).2)

section

variable {V α : ℝ} {x : ℕ}

theorem isStageEq_iff_eqOf (hV : 0 < V) (hα : α ≤ 1 / 2) {w₁ w₂ s₁ s₂ : ℝ} (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) : IsStageEq V α w₁ w₂ s₁ s₂ ↔ ∃ j, (s₁, s₂) = eqOf V α w₁ w₂ j := by
  rw [stage_iii hV hα h₁ h₂]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp [eqOf] at hj
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)

theorem eqOf_zero (V α w₁ w₂ : ℝ) : eqOf V α w₁ w₂ 0 = (1, 0) := rfl

theorem eqOf_one (V α w₁ w₂ : ℝ) : eqOf V α w₁ w₂ 1 = (0, 1) := rfl

theorem eqOf_two (V α w₁ w₂ : ℝ) : eqOf V α w₁ w₂ 2 = (mixStay V α w₂, mixStay V α w₁) := rfl

theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

/-- The three equilibria are distinct (for `w₂ < 0`, `0 < mixStay V α w₂ < 1`). -/
theorem eqOf_injective (hV : 0 < V) (hα : α ≤ 1 / 2) {w₁ w₂ : ℝ} (h₂ : w₂ < 0) :
    Function.Injective (eqOf V α w₁ w₂) := by
  have m2p := mixStay_pos hV hα h₂
  have m2l := mixStay_lt_one hV hα h₂
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp [eqOf] at h ⊢ <;> linarith [h.1]

theorem cVal_lt (c : Fin x → Fin 3) {τ : ℕ} (h : τ < x) :
    cVal V α c τ =
      stageVal V α ((cVal V α c (τ + 1)).1 - 1) ((cVal V α c (τ + 1)).2 - 1) (c ⟨τ, h⟩) := by
  rw [cVal, dite_eq_left h]

theorem cVal_x (c : Fin x → Fin 3) : cVal V α c x = (α * V, α * V) := by
  rw [cVal, dite_eq_right (lt_irrefl x)]

/-- The values of the equilibria of `G(w)`, `w < 0`, are at most `V`. -/
theorem stageVal_le (hV : 0 < V) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {w₁ w₂ : ℝ} (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) (j : Fin 3) :
    (stageVal V α w₁ w₂ j).1 ≤ V ∧ (stageVal V α w₁ w₂ j).2 ≤ V := by
  have hαV : α * V ≤ V := by nlinarith
  have hαV0 : 0 ≤ α * V := mul_nonneg hα0 hV.le
  have m1p := mixStay_pos hV hα h₁
  have m2p := mixStay_pos hV hα h₂
  rcases fin3_cases j with rfl | rfl | rfl <;> simp only [stageVal]
  · rw [eqOf_zero, stagePay_stay_quit, stagePay_quit_stay]
    exact ⟨le_rfl, hV.le⟩
  · rw [eqOf_one, stagePay_stay_quit, stagePay_quit_stay]
    exact ⟨hV.le, le_rfl⟩
  · rw [eqOf_two, stagePay_mix hV hα h₁, stagePay_mix hV hα h₂]
    constructor <;> nlinarith

/-- For `V < 1` all values along `cProf c` are at most `V < 1`. -/
theorem cVal_le (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (c : Fin x → Fin 3) : ∀ τ ≤ x, (cVal V α c τ).1 ≤ V ∧ (cVal V α c τ).2 ≤ V := by
  have hαV : α * V ≤ V := by nlinarith
  apply down_induction
  · rw [cVal_x]; exact ⟨hαV, hαV⟩
  · intro τ hτ ih
    rw [cVal_lt c hτ]
    exact stageVal_le hV hα0 hα (by linarith [ih.1]) (by linarith [ih.2]) _

theorem cVal_sub_one_neg (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (c : Fin x → Fin 3) {τ : ℕ} (hτ : τ < x) :
    (cVal V α c (τ + 1)).1 - 1 < 0 ∧ (cVal V α c (τ + 1)).2 - 1 < 0 := by
  have := cVal_le hV hV1 hα0 hα c (τ + 1) hτ
  constructor <;> linarith [this.1, this.2]

/-- The values of `cProf c` are `cVal c`. -/
theorem W_cProf (c : Fin x → Fin 3) :
    ∀ τ ≤ x, W V α (cProf V α c).1 (cProf V α c).2 τ = (cVal V α c τ).1 ∧
      W V α (cProf V α c).2 (cProf V α c).1 τ = (cVal V α c τ).2 := by
  apply down_induction
  · rw [W_x, W_x, cVal_x]; exact ⟨rfl, rfl⟩
  · intro τ hτ ih
    rw [W_lt _ _ hτ, W_lt _ _ hτ, ih.1, ih.2, cVal_lt c hτ]
    exact ⟨rfl, rfl⟩

theorem eqOf_mem (hV : 0 < V) (hα : α ≤ 1 / 2) {w₁ w₂ : ℝ} (h₁ : w₁ < 0) (h₂ : w₂ < 0)
    (j : Fin 3) : IsProb (eqOf V α w₁ w₂ j).1 ∧ IsProb (eqOf V α w₁ w₂ j).2 := by
  have h := (isStageEq_iff_eqOf hV hα h₁ h₂ (s₁ := (eqOf V α w₁ w₂ j).1)
    (s₂ := (eqOf V α w₁ w₂ j).2)).2 ⟨j, rfl⟩
  exact ⟨h.1, h.2.1⟩

/-- `cProf c` is a subgame-perfect equilibrium (for `V < 1`). -/
theorem isSPE_cProf (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (c : Fin x → Fin 3) : IsSPE V α (cProf V α c).1 (cProf V α c).2 := by
  rw [isSPE_iff]
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ hτ => ?_⟩
  · have hn := cVal_sub_one_neg hV hV1 hα0 hα c τ.isLt
    exact (eqOf_mem hV hα hn.1 hn.2 _).1
  · have hn := cVal_sub_one_neg hV hV1 hα0 hα c τ.isLt
    exact (eqOf_mem hV hα hn.1 hn.2 _).2
  · have hn := cVal_sub_one_neg hV hV1 hα0 hα c hτ
    have hW := W_cProf (V := V) (α := α) c (τ + 1) hτ
    rw [hW.1, hW.2, isStageEq_iff_eqOf hV hα hn.1 hn.2]
    exact ⟨c ⟨τ, hτ⟩, rfl⟩

theorem cProf_injective (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    Function.Injective (cProf V α (x := x)) := by
  intro c c' heq
  funext τ
  have hW := W_cProf (V := V) (α := α) c (τ.val + 1) τ.isLt
  have hW' := W_cProf (V := V) (α := α) c' (τ.val + 1) τ.isLt
  rw [heq] at hW
  have e1 : (cVal V α c (τ.val + 1)).1 = (cVal V α c' (τ.val + 1)).1 := hW.1.symm.trans hW'.1
  have e2 : (cVal V α c (τ.val + 1)).2 = (cVal V α c' (τ.val + 1)).2 := hW.2.symm.trans hW'.2
  have h1 := congrFun (congrArg Prod.fst heq) τ
  have h2 := congrFun (congrArg Prod.snd heq) τ
  simp only [cProf] at h1 h2
  rw [e1, e2] at h1 h2
  have hn := cVal_sub_one_neg hV hV1 hα0 hα c' τ.isLt
  exact eqOf_injective hV hα hn.2 (Prod.ext h1 h2)

/-- Every subgame-perfect equilibrium is `cProf c` for some `c` (for `V < 1`). -/
theorem spe_c_range (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2} = Set.range (cProf V α) := by
  ext ⟨σ₁, σ₂⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hspe
    have hspe' := isSPE_iff.1 hspe
    obtain ⟨hb1, hb2, hst⟩ := hspe'
    have hneg : ∀ τ (hτ : τ < x), W V α σ₁ σ₂ (τ + 1) - 1 < 0 ∧ W V α σ₂ σ₁ (τ + 1) - 1 < 0 := by
      intro τ hτ
      have h1 := W_le_V (α := α) hV.le (by linarith) hb1 hb2 (τ + 1) hτ
      have h2 := W_le_V (α := α) hV.le (by linarith) hb2 hb1 (τ + 1) hτ
      constructor <;> linarith
    have hex : ∀ τ : Fin x, ∃ j, (σ₁ τ, σ₂ τ) =
        eqOf V α (W V α σ₁ σ₂ (τ.val + 1) - 1) (W V α σ₂ σ₁ (τ.val + 1) - 1) j := by
      intro τ
      exact (isStageEq_iff_eqOf hV hα (hneg τ.val τ.isLt).1 (hneg τ.val τ.isLt).2).1
        (hst τ.val τ.isLt)
    choose c hc using hex
    have hval : ∀ τ ≤ x, cVal V α c τ = (W V α σ₁ σ₂ τ, W V α σ₂ σ₁ τ) := by
      apply down_induction
      · rw [cVal_x, W_x, W_x]
      · intro τ hτ ih
        rw [cVal_lt c hτ, ih]
        simp only
        unfold stageVal
        rw [← hc ⟨τ, hτ⟩, W_lt _ _ hτ, W_lt _ _ hτ]
    refine ⟨c, ?_⟩
    simp only [cProf, Prod.mk.injEq]
    constructor
    · funext τ
      rw [hval (τ.val + 1) τ.isLt]
      simp only
      rw [← hc τ]
    · funext τ
      rw [hval (τ.val + 1) τ.isLt]
      simp only
      rw [← hc τ]
  · rintro ⟨c, hc⟩
    have := isSPE_cProf hV hV1 hα0 hα c
    rw [hc] at this
    exact this

/-- **Theorem `thm:spe` (c).** If `V < 1`, there are exactly `3^x` subgame-perfect equilibria. -/
theorem spe_c (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = 3 ^ x := by
  rw [spe_c_range hV hV1 hα0 hα, ← Set.image_univ,
    (cProf_injective hV hV1 hα0 hα).encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

/-- **Theorem `thm:spe` (c), with `ncard`.** -/
theorem spe_c_ncard (hV : 0 < V) (hV1 : V < 1) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    {p : Beh x × Beh x | IsSPE V α p.1 p.2}.Finite ∧
      {p : Beh x × Beh x | IsSPE V α p.1 p.2}.ncard = 3 ^ x := by
  have hc := spe_c (x := x) hV hV1 hα0 hα
  have hc' : {p : Beh x × Beh x | IsSPE V α p.1 p.2}.encard = ((3 ^ x : ℕ) : ℕ∞) := by
    rw [hc]; push_cast; rfl
  have hfin := Set.finite_of_encard_eq_coe hc'
  refine ⟨hfin, ?_⟩
  rw [← Set.Finite.cast_ncard_eq hfin] at hc'
  exact_mod_cast hc'

end

end War.SpeSmall
