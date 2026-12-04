import KuhnLean.Newman.Value

/-!
# Newman's poker: Lemmas `lem:threshold` and `lem:gain` for every strategy

`Newman.D_thr` and `Newman.D_thr_le` prove Lemmas `lem:gain` and `lem:threshold` for pure
strategies of the second player (whole numbers of calls).  The paper states them for every
strategy: for a strategy `γ` of the second player and a bet `s`, `C_s = ∑_j γ_s(j)` (`Ccnt`) is
the expected number of cards with which `γ` calls `s`, and `γ_C` (`gamC n C`) calls each bet `s`
with the `⌊C_s⌋` highest cards and with the next card with probability `C_s - ⌊C_s⌋` (`gamC_eq`).

* `D_gamC` (Lemma `lem:gain`): against `γ_C`, with any `0 ≤ C_s ≤ n`, the card with `k` higher
  cards gains `max{2k - (s+2)C_s, -sk, s(C_s - 1 - 2k)}` by betting `s` instead of checking.
* `D_gamC_le`, `isGreatest_payoff`, `gamC_pure` (Lemma `lem:threshold`): `Δ_s(c)` is at most as
  large against `γ_C` as against `γ`; against any strategy `γ` the most that the first player can
  win, summed over the deals, is `∑_c max{0, max_s Δ_s(c)}`; if `γ` is pure, so is `γ_C`.
* `sum_gamC`: `γ_C` calls each bet `s` with `C_s` cards in expectation; `gamC_nat`: for whole
  numbers it is the threshold strategy `Newman.thr`; `gamM_eq_gamC`: `gamM n m` is `γ_C` with
  `C_s = m/(s+2)`.
-/

namespace KNGaps.NewmanValueLemmas

open Finset Newman

variable {n b : ℕ}

/-- `C_s = ∑_j γ_s(j)`: the expected number of cards with which `γ` calls the bet `s`. -/
def Ccnt (n : ℕ) (γ : ℕ → ℕ → ℚ) (s : ℕ) : ℚ := ∑ j ∈ Icc 1 n, γ s j

/-- `γ_C`: call the bet `s` with the card `j` (which has `n - j` higher cards) with probability
`max(0, min(1, C_s - (n - j)))`, that is, with the `⌊C_s⌋` highest cards and with the next card
with probability `C_s - ⌊C_s⌋` (`gamC_eq`). -/
def gamC (n : ℕ) (C : ℕ → ℚ) : ℕ → ℕ → ℚ := fun s j => clampC (C s - (n - j : ℕ))

lemma gamC_strat (C : ℕ → ℚ) : IsStrat2 n b (gamC n C) := fun s _ j _ => by
  unfold gamC clampC
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `gamM n m` is `γ_C` with `C_s = m/(s+2)`. -/
lemma gamM_eq_gamC (m : ℚ) : gamM n m = gamC n (fun s => m / (s + 2)) := rfl

/-- `γ_C` calls `s` surely with the `⌊C_s⌋` highest cards, with probability `C_s - ⌊C_s⌋` with the
next card, and never with the others. -/
lemma gamC_eq {C : ℕ → ℚ} {s : ℕ} (hC : 0 ≤ C s) (j : ℕ) :
    gamC n C s j = if n - j < ⌊C s⌋₊ then 1 else if n - j = ⌊C s⌋₊ then C s - ⌊C s⌋₊ else 0 := by
  unfold gamC clampC
  have h1 := Nat.floor_le hC
  have h2 := Nat.lt_floor_add_one (C s)
  split_ifs with ha hb
  · have : ((n - j : ℕ) : ℚ) + 1 ≤ ⌊C s⌋₊ := by exact_mod_cast ha
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [hb, min_eq_right (by linarith), max_eq_right (by linarith)]
  · have : (⌊C s⌋₊ : ℚ) + 1 ≤ ((n - j : ℕ) : ℚ) := by
      have : ⌊C s⌋₊ + 1 ≤ n - j := by omega
      exact_mod_cast this
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- `γ_C` calls each bet `s` with `C_s` cards in expectation. -/
lemma sum_gamC {C : ℕ → ℚ} {s : ℕ} (hC0 : 0 ≤ C s) (hCn : C s ≤ n) :
    ∑ j ∈ Icc 1 n, gamC n C s j = C s := by
  unfold gamC
  rw [sum_rev (n := n) (fun k => clampC (C s - k)), sum_clamp hC0, min_eq_left hCn]

/-- For whole numbers of calls, `γ_C` is the threshold strategy `Newman.thr`. -/
lemma gamC_nat (N : ℕ → ℕ) : gamC n (fun s => (N s : ℚ)) = thr n N := by
  funext s j
  unfold gamC thr clampC
  split_ifs with h
  · have : ((n - j : ℕ) : ℚ) + 1 ≤ N s := by exact_mod_cast h
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : (N s : ℚ) ≤ ((n - j : ℕ) : ℚ) := by exact_mod_cast not_lt.1 h
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma gHi_gamC {C : ℕ → ℚ} {s c : ℕ} (hc : c ∈ Icc 1 n) (hC : 0 ≤ C s) :
    gHi n (gamC n C) s c = min (C s) ((n - c : ℕ) : ℚ) := by
  unfold gHi gamC
  rw [← sum_clamp hC]
  refine sum_nbij' (fun j => n - j) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp at hj hc ⊢; omega
  · intro r hr; simp at hr hc ⊢; omega
  · intro j hj; simp at hj; omega
  · intro r hr; simp at hr; omega
  · intro j _; rfl

lemma gLo_gamC {C : ℕ → ℚ} {s c : ℕ} (hc : c ∈ Icc 1 n) (hC : 0 ≤ C s) :
    gLo n (gamC n C) s c = min (C s) n - min (C s) ((n - c : ℕ) + 1 : ℚ) := by
  unfold gLo gamC
  have hc' := mem_Icc.1 hc
  have e : ∑ j ∈ (Icc 1 n).filter (· < c), clampC (C s - ((n - j : ℕ) : ℚ)) =
      ∑ r ∈ Ico (n - c + 1) n, clampC (C s - r) := by
    refine sum_nbij' (fun j => n - j) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; omega
    · intro r hr; simp at hr ⊢; omega
    · intro j hj; simp at hj; omega
    · intro r hr; simp at hr; omega
    · intro j _; rfl
  rw [e, sum_Ico_eq_sub _ (by omega), sum_clamp hC, sum_clamp hC]
  push_cast; ring

/-- **Lemma `lem:gain`.**  Against `γ_C`, with `0 ≤ C_s ≤ n`, the card `c`, which has
`k = n - c` higher cards, gains `max{2k - (s+2)C_s, -sk, s(C_s - 1 - 2k)}` by betting `s`
instead of checking, summed over the second player's cards. -/
theorem D_gamC {C : ℕ → ℚ} {s c : ℕ} (hs : 1 ≤ s) (hc : c ∈ Icc 1 n) (hC0 : 0 ≤ C s)
    (hCn : C s ≤ n) :
    D n (gamC n C) s c = max (2 * ((n - c : ℕ) : ℚ) - (s + 2) * C s)
      (max (-(s * ((n - c : ℕ) : ℚ))) (s * (C s - 1 - 2 * ((n - c : ℕ) : ℚ)))) := by
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  rw [D_formula _ hs hc, gHi_gamC hc hC0, gLo_gamC hc hC0, min_eq_left hCn,
    three_cases hs' (Nat.cast_nonneg _)]

lemma Ccnt_nonneg {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) {s : ℕ} (hs : s ∈ Icc 1 b) :
    0 ≤ Ccnt n γ s := sum_nonneg fun j hj => (hγ s hs j hj).1

lemma Ccnt_le {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) {s : ℕ} (hs : s ∈ Icc 1 b) :
    Ccnt n γ s ≤ n := by
  calc Ccnt n γ s ≤ ∑ _j ∈ Icc 1 n, (1 : ℚ) := sum_le_sum fun j hj => (hγ s hs j hj).2
    _ = n := by simp

/-- **Lemma `lem:threshold`**, first statement: for every card `c` and bet `s`, `Δ_s(c)` is at
most as large against `γ_C` as against `γ`, where `C_s` is the expected number of cards with
which `γ` calls `s`. -/
theorem D_gamC_le {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) {s c : ℕ} (hs : s ∈ Icc 1 b)
    (hc : c ∈ Icc 1 n) : D n (gamC n (Ccnt n γ)) s c ≤ D n γ s c := by
  have hs1 := (mem_Icc.1 hs).1
  have hsq : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  rw [D_gamC hs1 hc (Ccnt_nonneg hγ hs) (Ccnt_le hγ hs), D_formula _ hs1 hc]
  have ht := total_split γ s hc
  set K : ℚ := ((n - c : ℕ) : ℚ) with hK
  have hLo : 0 ≤ gLo n γ s c := sum_nonneg fun j hj => (hγ s hs j (mem_filter.1 hj).1).1
  have hHi0 : 0 ≤ gHi n γ s c := sum_nonneg fun j hj => (hγ s hs j (mem_filter.1 hj).1).1
  have hHi : gHi n γ s c ≤ K := by
    unfold gHi
    calc ∑ j ∈ (Icc 1 n).filter (c < ·), γ s j ≤ ∑ j ∈ (Icc 1 n).filter (c < ·), (1 : ℚ) :=
          sum_le_sum fun j hj => (hγ s hs j (mem_filter.1 hj).1).2
      _ = K := by rw [sum_const, card_hi hc]; simp [hK]
  have hc0 := (hγ s hs c hc).1
  have hc1 := (hγ s hs c hc).2
  unfold Ccnt
  rw [ht]
  refine max_le ?_ (max_le ?_ ?_) <;> nlinarith

/-- `max{0, max_s Δ_s(c)}` is the largest gain over checking with the card `c`. -/
lemma Mx_eq_fold (γ : ℕ → ℕ → ℚ) (c : ℕ) :
    Mx n b γ c = (Icc 1 b).fold max 0 (fun s => D n γ s c) := by
  refine le_antisymm (sup'_le _ _ fun o ho => ?_) ((fold_max_le _).2 ⟨Mx_nonneg _ c,
    fun s hs => D_le_Mx γ (by simp at hs ⊢; omega) c⟩)
  rcases Nat.eq_zero_or_pos o with rfl | ho0
  · rw [D_zero]; exact (le_fold_max _).2 (Or.inl le_rfl)
  · exact (le_fold_max _).2 (Or.inr ⟨o, by simp at ho ⊢; omega, le_rfl⟩)

/-- **Lemma `lem:threshold`**, second statement: against any strategy `γ` of the second player,
the most that the first player can win, summed over the deals, is
`∑_c max{0, max_s Δ_s(c)}`: no strategy wins more, and some (pure) strategy wins that much. -/
theorem isGreatest_payoff (γ : ℕ → ℕ → ℚ) :
    IsGreatest {v | ∃ σ, IsStrat1 n b σ ∧ payoff n b σ γ = v}
      (∑ c ∈ Icc 1 n, (Icc 1 b).fold max 0 (fun s => D n γ s c)) := by
  have e : ∑ c ∈ Icc 1 n, (Icc 1 b).fold max 0 (fun s => D n γ s c) = BR n b γ := by
    unfold BR; exact sum_congr rfl fun c _ => (Mx_eq_fold γ c).symm
  rw [e]
  obtain ⟨σ, hσ, -, hp⟩ := exists_pure_BR (n := n) (b := b) γ
  exact ⟨⟨σ, hσ, hp⟩, by rintro _ ⟨σ', hσ', rfl⟩; exact payoff_le_BR γ hσ'⟩

/-- **Lemma `lem:threshold`**, third statement: if `γ` is pure, so is `γ_C`. -/
theorem gamC_pure {γ : ℕ → ℕ → ℚ} (hγ : IsPure2 n b γ) : IsPure2 n b (gamC n (Ccnt n γ)) := by
  intro s hs j hj
  have e : Ccnt n γ s = (cnt n γ s : ℚ) := by
    unfold Ccnt cnt; exact sum_pure hγ hs _ subset_rfl
  have : gamC n (Ccnt n γ) s j = gamC n (fun s => (cnt n γ s : ℚ)) s j := by
    unfold gamC; rw [e]
  rw [this, gamC_nat]
  unfold thr
  split_ifs <;> simp

end KNGaps.NewmanValueLemmas
