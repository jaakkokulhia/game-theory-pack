import KuhnLean.Newman.Payoff

/-!
# Newman's poker: threshold strategies of the second player (Lemmas 1 and 2)

A card of the first player is described by `k = n - c`, the number of higher cards.  The
threshold strategy `thr n C` calls the bet `s` with her `C s` highest cards.

* `D_thr` (Lemma 2): against `thr n C` with whole numbers `C s ≤ n`, betting `s` with the card
  `c` gains `gC (C s) s (n - c)`, where `gC C s k = 2k - (s+2)C` if `C ≤ k` and `s(C - 1 - 2k)`
  otherwise.
* `D_thr_le` (Lemma 1 for pure strategies): against a pure strategy `γ` that calls `s` with `C' s`
  cards, `D` is at least its value against `thr n C'`.
-/

namespace Newman

open Finset

variable {n b : ℕ}

/-- `⌈m/d⌉`. -/
def cdiv (m d : ℕ) : ℕ := (m + d - 1) / d

/-- The gain of the bet `s` with a card with `k` higher cards, against the threshold `C`. -/
def gC (C s k : ℕ) : ℤ := if C ≤ k then 2 * (k : ℤ) - (s + 2) * C else s * ((C : ℤ) - 1 - 2 * k)

/-- The threshold strategy: call the bet `s` with the `C s` highest cards. -/
def thr (n : ℕ) (C : ℕ → ℕ) : ℕ → ℕ → ℚ := fun s j => if n - j < C s then 1 else 0

lemma thr_strat (C : ℕ → ℕ) : IsStrat2 n b (thr n C) := fun s _ j _ => by
  unfold thr; split_ifs <;> norm_num

lemma thr_pure (C : ℕ → ℕ) : IsPure2 n b (thr n C) := fun s _ j _ => by
  unfold thr; split_ifs <;> simp

lemma sum_ite_one (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ j ∈ A, (if P j then (1 : ℚ) else 0) = (A.filter P).card := by
  rw [← sum_filter]; simp

lemma gHi_thr (C : ℕ → ℕ) {s c : ℕ} (hc : c ∈ Icc 1 n) :
    gHi n (thr n C) s c = (min (C s) (n - c) : ℕ) := by
  unfold gHi thr
  rw [sum_ite_one, filter_filter]
  congr 1
  have : (Icc 1 n).filter (fun j => c < j ∧ n - j < C s) = Ioc (max c (n - C s)) n := by
    ext j; simp at hc ⊢; omega
  rw [this, Nat.card_Ioc]; omega

lemma gLo_thr (C : ℕ → ℕ) {s c : ℕ} (hC : C s ≤ n) (hc : c ∈ Icc 1 n) :
    gLo n (thr n C) s c = (C s - min (C s) (n - c) - (if n - c < C s then 1 else 0) : ℕ) := by
  unfold gLo thr
  rw [sum_ite_one, filter_filter]
  congr 1
  have : (Icc 1 n).filter (fun j => j < c ∧ n - j < C s) = Ioo (n - C s) c := by
    ext j; simp at hc ⊢; omega
  rw [this, Nat.card_Ioo]
  have := mem_Icc.1 hc
  split_ifs with h <;> omega

/-- Lemma 2. -/
lemma D_thr (C : ℕ → ℕ) {s c : ℕ} (hs : 1 ≤ s) (hC : C s ≤ n) (hc : c ∈ Icc 1 n) :
    D n (thr n C) s c = gC (C s) s (n - c) := by
  rw [D_formula _ hs hc, gHi_thr C hc, gLo_thr C hC hc]
  unfold gC
  have hc' := mem_Icc.1 hc
  by_cases h : C s ≤ n - c
  · rw [if_pos h, ite_F (by omega), min_eq_left h]
    push_cast [show C s - C s - 0 = 0 by omega]; ring
  · rw [if_neg h, ite_T (by omega), min_eq_right (by omega)]
    push_cast [show C s - (n - c) - 1 + (n - c) + 1 = C s by omega,
      Nat.cast_sub (show 1 ≤ C s - (n - c) by omega), Nat.cast_sub (show n - c ≤ C s by omega),
      Nat.cast_sub (show c ≤ n by omega)]
    ring

/-- The number of cards with which a pure strategy calls `s`. -/
def cnt (n : ℕ) (γ : ℕ → ℕ → ℚ) (s : ℕ) : ℕ := ((Icc 1 n).filter (γ s · = 1)).card

lemma sum_pure {γ : ℕ → ℕ → ℚ} (hγ : IsPure2 n b γ) {s : ℕ} (hs : s ∈ Icc 1 b) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) : ∑ j ∈ A, γ s j = (A.filter (γ s · = 1)).card := by
  rw [← sum_ite_one]
  refine sum_congr rfl fun j hj => ?_
  rcases hγ s hs j (hA hj) with h | h <;> simp [h]

lemma gC_ge_bluff (C s k : ℕ) : 2 * (k : ℤ) - (s + 2) * C ≤ gC C s k := by
  unfold gC; split_ifs with h
  · exact le_rfl
  · push_neg at h; nlinarith

lemma gC_ge_value (C s k : ℕ) : (s : ℤ) * ((C : ℤ) - 1 - 2 * k) ≤ gC C s k := by
  unfold gC; split_ifs with h
  · nlinarith
  · exact le_rfl

/-- Lemma 1 for pure strategies: the threshold strategy with the same numbers of calls concedes
no more with any card and bet. -/
lemma D_thr_le {γ : ℕ → ℕ → ℚ} (hγ : IsPure2 n b γ) (hγs : IsStrat2 n b γ) {s c : ℕ}
    (hs : s ∈ Icc 1 b) (hc : c ∈ Icc 1 n) :
    D n (thr n (cnt n γ)) s c ≤ D n γ s c := by
  have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
  have hcnt : cnt n γ s ≤ n := by
    unfold cnt; exact (card_filter_le _ _).trans (by simp)
  rw [D_thr _ hs1 hcnt hc, D_formula _ (mem_Icc.1 hs).1 hc]
  set k := n - c with hk
  have hc' := mem_Icc.1 hc
  -- the calls above, at `c` and below
  have hsplit : ((cnt n γ s : ℕ) : ℚ) = gLo n γ s c + γ s c + gHi n γ s c := by
    unfold cnt gLo gHi
    rw [← sum_pure hγ hs _ subset_rfl]
    rw [← sum_filter_add_sum_filter_not (Icc 1 n) (· < c)]
    rw [← sum_filter_add_sum_filter_not ((Icc 1 n).filter fun j => ¬ j < c) (c < ·), filter_filter,
      filter_filter]
    have e1 : (Icc 1 n).filter (fun j => ¬ j < c ∧ c < j) = (Icc 1 n).filter (c < ·) := by
      ext j; simp; omega
    have e2 : (Icc 1 n).filter (fun j => ¬ j < c ∧ ¬ c < j) = {c} := by
      ext j; simp; omega
    rw [e1, e2, sum_singleton]; ring
  have hHi : gHi n γ s c ≤ k := by
    unfold gHi
    calc ∑ j ∈ (Icc 1 n).filter (c < ·), γ s j ≤ ∑ j ∈ (Icc 1 n).filter (c < ·), (1 : ℚ) :=
          sum_le_sum fun j hj => (hγs s hs j (mem_filter.1 hj).1).2
      _ = k := by rw [sum_const, card_hi hc]; simp [hk]
  have hHi0 : 0 ≤ gHi n γ s c := sum_nonneg fun j hj => (hγs s hs j (mem_filter.1 hj).1).1
  have hLo0 : 0 ≤ gLo n γ s c := sum_nonneg fun j hj => (hγs s hs j (mem_filter.1 hj).1).1
  have hq := hγs s hs c hc
  have hsq : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  have hkk : ((n - c : ℕ) : ℚ) = k := rfl
  unfold gC
  split_ifs with h
  · have h' : ((cnt n γ s : ℕ) : ℚ) ≤ k := by exact_mod_cast h
    push_cast
    nlinarith
  · push_neg at h
    have h' : (k : ℚ) + 1 ≤ ((cnt n γ s : ℕ) : ℚ) := by exact_mod_cast h
    push_cast
    nlinarith

end Newman
