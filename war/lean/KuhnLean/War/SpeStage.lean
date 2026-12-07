import Mathlib

/-!
# The stage game `G(w)` of the dynamic war of attrition (Lemma `lem:stage`)

Section `sec:dynamic` of *Equilibria of the Finite War of Attrition*. The stage game `G(w)`,
`w = (w₁, w₂)`, is the bimatrix game (player 1 chooses the row, player 2 the column)

|          | quit       | stay       |
|----------|------------|------------|
| **quit** | `(αV, αV)` | `(0, V)`   |
| **stay** | `(V, 0)`   | `(w₁, w₂)` |

A mixed strategy of a player is the probability with which it stays.

* `stagePay V α w a b`: the expected payoff of a player that stays with probability `a` against
  an opponent that stays with probability `b`, where `w` is the player's own payoff when both
  stay. In `G(w)`, player 1 gets `stagePay V α w₁ σ₁ σ₂` and player 2 gets
  `stagePay V α w₂ σ₂ σ₁` (the table is symmetric apart from `w`).
* `IsStageEq V α w₁ w₂ σ₁ σ₂`: `(σ₁, σ₂)` is a Nash equilibrium of `G(w)` in mixed strategies:
  each `σᵢ` is a best reply to the other against every mixed strategy.
* `mixStay V α w = (1 - α) V / ((1 - α) V - w)`: in the mixed equilibrium of part (iii), player
  `i` stays with probability `mixStay V α w_j`, `j ≠ i`.

Lemma `lem:stage`: `stage_i`, `stage_ii` (and its mirror image `stage_ii'`), `stage_iii`
(with `stageEqSet_iii` and `stageEqSet_iii_encard`: exactly three equilibria). The standing
assumptions are `V > 0` and `α ≤ 1/2`; the lemma uses only `(1 - α) V > 0`, which they imply
(`α ≥ 0` is not needed). The hypothesis `w₁ ≠ 0`, `w₂ ≠ 0` of the lemma is implied by the sign
conditions of each part.

The auxiliary results used later: `symStage` (the symmetric equilibria of `G(w, w)` for every
`w`, including `w = 0`), `stagePay_mix_self` (the payoff in the mixed equilibrium), and the pure
equilibria for `w < 0`.
-/

namespace War.SpeStage

/-- `a` is a probability. -/
def IsProb (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1

/-- The expected payoff in `G(w)` of a player that stays with probability `a` against an
opponent that stays with probability `b`; `w` is the player's own payoff when both stay. The
four terms are (quit, quit), (quit, stay), (stay, quit), (stay, stay). -/
def stagePay (V α w a b : ℝ) : ℝ :=
  (1 - a) * (1 - b) * (α * V) + (1 - a) * b * 0 + a * (1 - b) * V + a * b * w

/-- `(σ₁, σ₂)` is a Nash equilibrium of the stage game `G(w₁, w₂)`; `σᵢ` is the probability that
player `i` stays. -/
def IsStageEq (V α w₁ w₂ σ₁ σ₂ : ℝ) : Prop :=
  IsProb σ₁ ∧ IsProb σ₂ ∧
    (∀ a, IsProb a → stagePay V α w₁ a σ₂ ≤ stagePay V α w₁ σ₁ σ₂) ∧
    (∀ b, IsProb b → stagePay V α w₂ b σ₁ ≤ stagePay V α w₂ σ₂ σ₁)

/-- The probability of staying in the mixed equilibrium of Lemma `lem:stage` (iii): player `i`
stays with probability `mixStay V α w_j`, `j ≠ i`. -/
noncomputable def mixStay (V α w : ℝ) : ℝ := (1 - α) * V / ((1 - α) * V - w)

/-- The gain from staying rather than quitting against an opponent that stays with
probability `b`. -/
def gain (V α w b : ℝ) : ℝ := (1 - b) * ((1 - α) * V) + b * w

theorem stagePay_eq (V α w a b : ℝ) :
    stagePay V α w a b = (1 - b) * (α * V) + a * gain V α w b := by
  unfold stagePay gain; ring

/-- The best replies in `G(w)`: `s` is a best reply to `b` iff it stays when staying gains and
quits when staying loses. -/
theorem bestReply_iff {V α w b s : ℝ} (hs : IsProb s) :
    (∀ a, IsProb a → stagePay V α w a b ≤ stagePay V α w s b) ↔
      ((0 < gain V α w b → s = 1) ∧ (gain V α w b < 0 → s = 0)) := by
  obtain ⟨hs0, hs1⟩ := hs
  constructor
  · intro h
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · have := h 1 ⟨zero_le_one, le_rfl⟩
      rw [stagePay_eq, stagePay_eq] at this
      by_contra hne
      have hlt : s < 1 := lt_of_le_of_ne hs1 hne
      nlinarith
    · have := h 0 ⟨le_rfl, zero_le_one⟩
      rw [stagePay_eq, stagePay_eq] at this
      by_contra hne
      have hlt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
      nlinarith
  · rintro ⟨h1, h2⟩ a ⟨ha0, ha1⟩
    rw [stagePay_eq, stagePay_eq]
    rcases lt_trichotomy (gain V α w b) 0 with hg | hg | hg
    · rw [h2 hg]; nlinarith
    · rw [hg]; simp
    · rw [h1 hg]; nlinarith

theorem gain_pos_of_pos {V α w b : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : 0 < w)
    (hb : IsProb b) : 0 < gain V α w b := by
  obtain ⟨hb0, hb1⟩ := hb
  unfold gain
  have hc : 0 < (1 - α) * V := by nlinarith
  rcases eq_or_lt_of_le hb0 with h | h
  · subst h; simpa using hc
  · nlinarith

theorem gain_zero (V α w : ℝ) : gain V α w 0 = (1 - α) * V := by unfold gain; ring

theorem gain_one (V α w : ℝ) : gain V α w 1 = w := by unfold gain; ring

theorem isStageEq_iff {V α w₁ w₂ σ₁ σ₂ : ℝ} :
    IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ IsProb σ₁ ∧ IsProb σ₂ ∧
      ((0 < gain V α w₁ σ₂ → σ₁ = 1) ∧ (gain V α w₁ σ₂ < 0 → σ₁ = 0)) ∧
      ((0 < gain V α w₂ σ₁ → σ₂ = 1) ∧ (gain V α w₂ σ₁ < 0 → σ₂ = 0)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (bestReply_iff h1).1 h3, (bestReply_iff h2).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (bestReply_iff h1).2 h3, (bestReply_iff h2).2 h4⟩

/-- **Lemma `lem:stage` (i).** If `w₁ > 0` and `w₂ > 0`, the only equilibrium of `G(w)` is that
both stay. -/
theorem stage_i {V α w₁ w₂ σ₁ σ₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : 0 < w₁)
    (h₂ : 0 < w₂) : IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 1 ∧ σ₂ = 1 := by
  rw [isStageEq_iff]
  constructor
  · rintro ⟨hp1, hp2, ⟨h3, -⟩, ⟨h4, -⟩⟩
    exact ⟨h3 (gain_pos_of_pos hV hα h₁ hp2), h4 (gain_pos_of_pos hV hα h₂ hp1)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ⟨fun _ => rfl, fun h => ?_⟩,
      ⟨fun _ => rfl, fun h => ?_⟩⟩
    · rw [gain_one] at h; linarith
    · rw [gain_one] at h; linarith

/-- **Lemma `lem:stage` (ii).** If `w₁ > 0 > w₂`, the only equilibrium of `G(w)` is that
player 1 stays and player 2 quits. -/
theorem stage_ii {V α w₁ w₂ σ₁ σ₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : 0 < w₁)
    (h₂ : w₂ < 0) : IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 1 ∧ σ₂ = 0 := by
  have hc : 0 < (1 - α) * V := by nlinarith
  rw [isStageEq_iff]
  constructor
  · rintro ⟨hp1, hp2, ⟨h3, -⟩, ⟨-, h4⟩⟩
    have e1 := h3 (gain_pos_of_pos hV hα h₁ hp2)
    subst e1
    exact ⟨rfl, h4 (by rw [gain_one]; exact h₂)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨fun _ => rfl, fun h => ?_⟩,
      ⟨fun h => ?_, fun _ => rfl⟩⟩
    · rw [gain_zero] at h; linarith
    · rw [gain_one] at h; linarith

/-- Lemma `lem:stage` (ii) with the players exchanged: if `w₁ < 0 < w₂`, the only equilibrium is
that player 1 quits and player 2 stays. -/
theorem stage_ii' {V α w₁ w₂ σ₁ σ₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : w₁ < 0)
    (h₂ : 0 < w₂) : IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ σ₁ = 0 ∧ σ₂ = 1 := by
  have key : IsStageEq V α w₁ w₂ σ₁ σ₂ ↔ IsStageEq V α w₂ w₁ σ₂ σ₁ := by
    unfold IsStageEq; tauto
  rw [key, stage_ii hV hα h₂ h₁]
  tauto

theorem gain_mixStay {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    gain V α w (mixStay V α w) = 0 := by
  have hc : 0 < (1 - α) * V := by nlinarith
  have hd : (1 - α) * V - w ≠ 0 := by linarith
  unfold gain mixStay
  field_simp
  ring

theorem mixStay_pos {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    0 < mixStay V α w := by
  have hc : 0 < (1 - α) * V := by nlinarith
  unfold mixStay
  apply div_pos hc; linarith

theorem mixStay_lt_one {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    mixStay V α w < 1 := by
  have hc : 0 < (1 - α) * V := by nlinarith
  unfold mixStay
  rw [div_lt_one (by linarith)]; linarith

/-- The gain from staying is strictly decreasing in the opponent's probability of staying
when `w < 0`; it vanishes at `mixStay V α w`. -/
theorem gain_sign {V α w b : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    (0 < gain V α w b ↔ b < mixStay V α w) ∧ (gain V α w b < 0 ↔ mixStay V α w < b) := by
  have hc : 0 < (1 - α) * V := by nlinarith
  have hd : 0 < (1 - α) * V - w := by linarith
  have key : gain V α w b = ((1 - α) * V - w) * (mixStay V α w - b) := by
    unfold gain mixStay
    field_simp
    ring
  rw [key]
  constructor
  · constructor
    · intro h
      by_contra hh
      have hh' := not_lt.1 hh
      nlinarith
    · intro h; nlinarith
  · constructor
    · intro h
      by_contra hh
      have hh' := not_lt.1 hh
      nlinarith
    · intro h; nlinarith

/-- **Lemma `lem:stage` (iii).** If `w₁ < 0` and `w₂ < 0`, the equilibria of `G(w)` are: player 1
stays and player 2 quits; player 1 quits and player 2 stays; and the mixed equilibrium in which
player `i` stays with probability `σᵢ = (1 - α) V / ((1 - α) V - w_j)`, `j ≠ i`. -/
theorem stage_iii {V α w₁ w₂ σ₁ σ₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) :
    IsStageEq V α w₁ w₂ σ₁ σ₂ ↔
      (σ₁ = 1 ∧ σ₂ = 0) ∨ (σ₁ = 0 ∧ σ₂ = 1) ∨ (σ₁ = mixStay V α w₂ ∧ σ₂ = mixStay V α w₁) := by
  have hc : 0 < (1 - α) * V := by nlinarith
  have s1 := gain_sign (b := σ₂) hV hα h₁
  have s2 := gain_sign (b := σ₁) hV hα h₂
  have m1p := mixStay_pos hV hα h₁
  have m1l := mixStay_lt_one hV hα h₁
  have m2p := mixStay_pos hV hα h₂
  have m2l := mixStay_lt_one hV hα h₂
  rw [isStageEq_iff]
  constructor
  · rintro ⟨⟨hp10, hp11⟩, ⟨hp20, hp21⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩
    rcases lt_trichotomy σ₂ (mixStay V α w₁) with h | h | h
    · have e1 := h3 (s1.1.2 h)
      subst e1
      left
      exact ⟨rfl, h4' (s2.2.2 m2l)⟩
    · -- player 2 mixes, so player 1 makes it indifferent
      right; right
      refine ⟨?_, h⟩
      rcases lt_trichotomy σ₁ (mixStay V α w₂) with h' | h' | h'
      · have := h4 (s2.1.2 h'); rw [this] at h; linarith
      · exact h'
      · have := h4' (s2.2.2 h'); rw [this] at h; linarith
    · have e1 := h3' (s1.2.2 h)
      subst e1
      right; left
      exact ⟨rfl, h4 (s2.1.2 m2p)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨fun _ => rfl, fun h => ?_⟩,
        ⟨fun h => ?_, fun _ => rfl⟩⟩
      · rw [gain_zero] at h; linarith
      · rw [gain_one] at h; linarith
    · refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨fun h => ?_, fun _ => rfl⟩,
        ⟨fun _ => rfl, fun h => ?_⟩⟩
      · rw [gain_one] at h; linarith
      · rw [gain_zero] at h; linarith
    · refine ⟨⟨m2p.le, m2l.le⟩, ⟨m1p.le, m1l.le⟩, ⟨fun h => ?_, fun h => ?_⟩,
        ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [gain_mixStay hV hα h₁] at h; exact absurd h (lt_irrefl 0)
      · rw [gain_mixStay hV hα h₁] at h; exact absurd h (lt_irrefl 0)
      · rw [gain_mixStay hV hα h₂] at h; exact absurd h (lt_irrefl 0)
      · rw [gain_mixStay hV hα h₂] at h; exact absurd h (lt_irrefl 0)

/-- In the mixed equilibrium of (iii) the mixing probabilities lie in `(0, 1)`. -/
theorem stage_iii_mix_mem {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    0 < mixStay V α w ∧ mixStay V α w < 1 :=
  ⟨mixStay_pos hV hα hw, mixStay_lt_one hV hα hw⟩

/-- The payoff of a player that stays with any probability `a` against an opponent that stays
with probability `mixStay V α w`, where `w < 0` is the player's own payoff when both stay: it is
the payoff `αV (1 - σ_j)` of quitting. -/
theorem stagePay_mix {V α w a : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (hw : w < 0) :
    stagePay V α w a (mixStay V α w) = α * V * (1 - mixStay V α w) := by
  rw [stagePay_eq, gain_mixStay hV hα hw]; ring

/-- **Lemma `lem:stage` (iii), payoffs.** In the mixed equilibrium player 1 receives
`αV (1 - σ₂)` and player 2 receives `αV (1 - σ₁)`. -/
theorem stage_iii_pay {V α w₁ w₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) :
    stagePay V α w₁ (mixStay V α w₂) (mixStay V α w₁) = α * V * (1 - mixStay V α w₁) ∧
      stagePay V α w₂ (mixStay V α w₁) (mixStay V α w₂) = α * V * (1 - mixStay V α w₂) :=
  ⟨stagePay_mix hV hα h₁, stagePay_mix hV hα h₂⟩

/-- The set of equilibria of `G(w)`, as pairs `(σ₁, σ₂)`. -/
def stageEqSet (V α w₁ w₂ : ℝ) : Set (ℝ × ℝ) := {p | IsStageEq V α w₁ w₂ p.1 p.2}

/-- **Lemma `lem:stage` (iii), as a set.** -/
theorem stageEqSet_iii {V α w₁ w₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) :
    stageEqSet V α w₁ w₂ = {(1, 0), (0, 1), (mixStay V α w₂, mixStay V α w₁)} := by
  ext ⟨a, b⟩
  simp only [stageEqSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  exact stage_iii hV hα h₁ h₂

/-- **Lemma `lem:stage` (iii): exactly three equilibria.** -/
theorem stageEqSet_iii_encard {V α w₁ w₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : w₁ < 0)
    (h₂ : w₂ < 0) : (stageEqSet V α w₁ w₂).encard = 3 := by
  rw [stageEqSet_iii hV hα h₁ h₂]
  have m1p := mixStay_pos hV hα h₁
  have m2l := mixStay_lt_one hV hα h₂
  have m2p := mixStay_pos hV hα h₂
  rw [Set.encard_insert_of_notMem, Set.encard_pair]
  · norm_num
  · intro h
    simp only [Prod.mk.injEq] at h
    linarith [h.1]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with h | h
    · linarith [h.1]
    · linarith [h.1]

/-- **Lemma `lem:stage` (i), as a set:** exactly one equilibrium. -/
theorem stageEqSet_i {V α w₁ w₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : 0 < w₁)
    (h₂ : 0 < w₂) : stageEqSet V α w₁ w₂ = {(1, 1)} := by
  ext ⟨a, b⟩
  simp only [stageEqSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact stage_i hV hα h₁ h₂

/-- **Lemma `lem:stage` (ii), as a set:** exactly one equilibrium. -/
theorem stageEqSet_ii {V α w₁ w₂ : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) (h₁ : 0 < w₁)
    (h₂ : w₂ < 0) : stageEqSet V α w₁ w₂ = {(1, 0)} := by
  ext ⟨a, b⟩
  simp only [stageEqSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact stage_ii hV hα h₁ h₂

/-! ### Symmetric equilibria of `G(w, w)`, for every `w` -/

/-- The probability of staying in the symmetric equilibrium of `G(w, w)`. -/
noncomputable def symStay (V α w : ℝ) : ℝ := if 0 ≤ w then 1 else mixStay V α w

/-- `G(w, w)` has exactly one symmetric equilibrium: both stay if `w ≥ 0`, both stay with
probability `mixStay V α w` if `w < 0`. For `w = 0` staying is weakly dominant and strictly
better against an opponent that quits with positive probability. -/
theorem symStage {V α w s : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) :
    IsStageEq V α w w s s ↔ s = symStay V α w := by
  have hc : 0 < (1 - α) * V := by nlinarith
  rcases lt_trichotomy w 0 with hw | hw | hw
  · rw [stage_iii hV hα hw hw]
    simp only [symStay, show ¬ (0 ≤ w) from not_le.2 hw, ite_false]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩)
      · rw [h1] at h2; norm_num at h2
      · rw [h1] at h2; norm_num at h2
      · exact h1
    · intro h; exact Or.inr (Or.inr ⟨h, h⟩)
  · subst hw
    simp only [symStay, le_refl, ite_true]
    rw [isStageEq_iff]
    constructor
    · rintro ⟨⟨hs0, hs1⟩, -, ⟨h3, -⟩, -⟩
      by_contra hne
      have hlt : s < 1 := lt_of_le_of_ne hs1 hne
      have : 0 < gain V α 0 s := by unfold gain; nlinarith
      exact hne (h3 this)
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ⟨fun _ => rfl, fun h => ?_⟩,
        ⟨fun _ => rfl, fun h => ?_⟩⟩
      · rw [gain_one] at h; exact absurd h (lt_irrefl 0)
      · rw [gain_one] at h; exact absurd h (lt_irrefl 0)
  · rw [stage_i hV hα hw hw]
    simp only [symStay, hw.le, ite_true]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; exact ⟨h, h⟩

/-- The payoff of the symmetric equilibrium of `G(w, w)`: `w` if `w ≥ 0`,
`αV (1 - mixStay V α w)` if `w < 0`. -/
theorem stagePay_symStay {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) :
    stagePay V α w (symStay V α w) (symStay V α w) =
      if 0 ≤ w then w else α * V * (1 - mixStay V α w) := by
  unfold symStay
  split_ifs with h
  · unfold stagePay; ring
  · exact stagePay_mix hV hα (not_le.1 h)

theorem symStay_mem {V α w : ℝ} (hV : 0 < V) (hα : α ≤ 1 / 2) : IsProb (symStay V α w) := by
  unfold symStay
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨(mixStay_pos hV hα (not_le.1 h)).le, (mixStay_lt_one hV hα (not_le.1 h)).le⟩

/-! ### Pure equilibria and their payoffs -/

theorem stagePay_stay_quit (V α w : ℝ) : stagePay V α w 1 0 = V := by unfold stagePay; ring

theorem stagePay_quit_stay (V α w : ℝ) : stagePay V α w 0 1 = 0 := by unfold stagePay; ring

theorem stagePay_stay_stay (V α w : ℝ) : stagePay V α w 1 1 = w := by unfold stagePay; ring

/-- `stagePay` is nondecreasing in `w`. -/
theorem stagePay_mono_w {V α w w' a b : ℝ} (ha : IsProb a) (hb : IsProb b) (h : w ≤ w') :
    stagePay V α w a b ≤ stagePay V α w' a b := by
  unfold stagePay
  have : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  nlinarith

end War.SpeStage
