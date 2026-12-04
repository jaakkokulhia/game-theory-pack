import KuhnLean.KNGaps.NewmanContEq
import KuhnLean.VNGeneral.BetsBPure

/-!
# Theorem `thm:cont` of the Newman paper: summary

* `thm_cont` (in `NewmanContEq`): equilibrium and value `1 - u_b` for every `b ∈ {1, 2, …} ∪ {∞}`.
* `numbers`, `strategies`: the numbers and strategies are those of the paper.
* `isStrat1_of_finite`: for finite `b` the first player's strategies are just the measurable
  betting probabilities of total at most `1` (no summability condition).
* `V_list`: `V_1 = 1/10`, `V_2 = 5/41`, `V_3 = 67/517`, `V_4 = 23/173` (`\VbList`).
* `V_strictMono`, `tendsto_V`: `V_b` increases to `V_∞ = (4π²-39)/(4π²-36)` (`V_top`), and
  `V_top_bounds` gives `\VinfLong = 0.137538…`.
* `Ksum_eq`, `value_eq_K`: for finite `b` the number `K` of Theorem `thm:bets` of the generalised
  von Neumann paper, for the bets `1, …, b`, is `1/u_b - 1`, so its value `K/(1+K)` is `1 - u_b`;
  `vonNeumann_crosscheck` instantiates that (already verified) theorem with uniform hands.
-/

open MeasureTheory Set Filter Topology
open KNGaps.NewmanContNum KNGaps.NewmanContGame KNGaps.NewmanContEq

noncomputable section

namespace KNGaps.NewmanContMain

variable {b : ℕ∞}

/-- The numbers of Theorem `thm:cont`. -/
theorem numbers (hb : 1 ≤ b) :
    aa b = 1 - u b ∧ cc b = 1 - u b / 3 ∧ (∀ s : ℕ, tt b s = 1 - 2 * u b / ((s : ℝ) + 2)) ∧
      v b 0 = cc b ∧
      (∀ s : ℕ, 1 ≤ s → (s : ℕ∞) < b → v b s = 1 - 2 * u b / (((s : ℝ) + 2) * ((s : ℝ) + 3))) ∧
      (∀ s : ℕ, b ≤ (s : ℕ∞) → v b s = 1) ∧ (∀ s : ℕ, 1 ≤ s → w b s = v b s - v b (s - 1)) ∧
      (∀ s : ℕ, bet b s = s * w b s / ((s : ℝ) + 2)) := by
  refine ⟨rfl, rfl, fun s => rfl, v_zero hb, fun s _ hs => ?_, fun s hs => ?_, fun s _ => (v_sub_v b s).symm,
    fun s => rfl⟩
  · rw [v, eps, e_of_lt hs]; ring
  · rw [v, eps, e_of_ge hs]; ring

/-- The strategies of Theorem `thm:cont`: the second player calls `s` iff the hand exceeds `t_s`;
the first player checks on `(a, c]`, bets `s` on `(v_{s-1}, v_s]`, and bluffs with `s` on
`(p_{s-1}, p_s] ⊆ [0, a]`, of length `β_s`, the lengths adding up to `a`; every hand in `(0, 1)`
takes exactly one of these options (`act_cases`, `act_zero_mem`), and only allowed bets are used. -/
theorem strategies (hb : 1 ≤ b) :
    (∀ s y, gStar b s y = 1 ↔ tt b s < y) ∧ (∀ s y, gStar b s y = 0 ↔ y ≤ tt b s) ∧
      (∀ x ∈ Ioc (aa b) (cc b), ∀ s, bStar b s x = 0) ∧
      (∀ s, Allowed b s → ∀ x ∈ Ioc (v b (s - 1)) (v b s), bStar b s x = 1) ∧
      (∀ s, 1 ≤ s → Ioc (p b (s - 1)) (p b s) ⊆ Icc 0 (aa b) ∧
        volume.real (Ioc (p b (s - 1)) (p b s)) = bet b s ∧
        ∀ x ∈ Ioc (p b (s - 1)) (p b s), bStar b s x = 1) ∧
      HasSum (bet b) (aa b) ∧ (∀ s x, bStar b s x ≠ 0 → Allowed b s) := by
  refine ⟨fun s y => ?_, fun s y => ?_, fun x hx s => ?_, fun s hs x hx => ?_, fun s hs => ⟨?_, ?_, ?_⟩,
    hasSum_bet hb, fun s x h => ?_⟩
  · unfold gStar; split_ifs with h <;> simp [h]
  · unfold gStar; split_ifs with h
    · simp [not_le.2 h]
    · simp [not_lt.1 h]
  · simp [bStar, act_eq_zero_of_check hb hx, eq_comm]
  · simp [bStar, act_eq_of_value hb hs.1 hx, show s ≠ 0 by have := hs.1; omega]
  · intro x hx
    exact ⟨(p_nonneg b _).trans hx.1.le, hx.2.trans (p_le_aa hb s)⟩
  · rw [Real.volume_real_Ioc_of_le (p_mono b (Nat.sub_le s 1)), p_sub_p hs]
  · intro x hx
    simp [bStar, act_eq_of_bluff hb hs hx, show s ≠ 0 by omega]
  · by_contra ha
    exact h ((isStrat1_bStar hb).2.2.1 s x ha)

/-- For finite `b`, a family of measurable nonnegative betting probabilities, zero for the bets that
are not allowed and of total at most `1`, is a strategy of the first player. -/
lemma isStrat1_of_finite (n : ℕ) {β : ℕ → ℝ → ℝ} (hm : ∀ s, Measurable (β s))
    (h0 : ∀ s x, 0 ≤ β s x) (hz : ∀ s x, ¬ Allowed n s → β s x = 0)
    (h1 : ∀ x, ∑ s ∈ Finset.Icc 1 n, β s x ≤ 1) : IsStrat1 n β := by
  have hout : ∀ x s, s ∉ Finset.Icc 1 n → β s x = 0 := fun x s hs => hz s x fun ha => hs
    (Finset.mem_Icc.2 ⟨ha.1, by exact_mod_cast ha.2⟩)
  refine ⟨hm, h0, hz, fun x => ?_, fun x => ?_⟩
  · exact summable_of_ne_finset_zero (s := Finset.Icc 1 n) fun s hs => by simp [hout x s hs]
  · rw [tsum_eq_sum (s := Finset.Icc 1 n) (fun s hs => hout x s hs)]; exact h1 x

/-! ### The values `V_b` -/

lemma invU_nat (n : ℕ) : invU n = 10 / 9 + ∑ s ∈ Finset.range (n - 1), e ⊤ (s + 1) ^ 2 := by
  unfold invU
  congr 1
  rw [tsum_eq_sum (s := Finset.range (n - 1))]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hlt : ((s + 1 : ℕ) : ℕ∞) < n := by
      simp at hs; exact_mod_cast (by omega : s + 1 < n)
    rw [e_of_lt hlt, e_of_lt (ENat.natCast_lt_top _)]
  · intro s hs
    simp at hs
    rw [e_of_ge (by exact_mod_cast (by omega : n ≤ s + 1))]; simp

/-- `V_1 = 1/10`, `V_2 = 5/41`, `V_3 = 67/517`, `V_4 = 23/173`. -/
theorem V_list : 1 - u ((1 : ℕ) : ℕ∞) = 1 / 10 ∧ 1 - u ((2 : ℕ) : ℕ∞) = 5 / 41 ∧
    1 - u ((3 : ℕ) : ℕ∞) = 67 / 517 ∧ 1 - u ((4 : ℕ) : ℕ∞) = 23 / 173 := by
  simp only [u, invU_coe]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Finset.sum_Ico_succ_top] <;> norm_num

/-- `V_b` increases strictly with `b`. -/
theorem V_strictMono : StrictMono fun n : ℕ => 1 - u ((n + 1 : ℕ) : ℕ∞) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [u, invU_nat, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  have h1 : 0 < e ⊤ (n + 1) ^ 2 := by
    rw [e_of_lt (ENat.natCast_lt_top _)]; positivity
  have h2 : 0 < 10 / 9 + ∑ s ∈ Finset.range n, e ⊤ (s + 1) ^ 2 := by
    have := Finset.sum_nonneg fun s (_ : s ∈ Finset.range n) => sq_nonneg (e ⊤ (s + 1))
    linarith
  have : (10 / 9 + (∑ s ∈ Finset.range n, e ⊤ (s + 1) ^ 2 + e ⊤ (n + 1) ^ 2))⁻¹ <
      (10 / 9 + ∑ s ∈ Finset.range n, e ⊤ (s + 1) ^ 2)⁻¹ := inv_strictAnti₀ h2 (by linarith)
  linarith

/-- `V_b → V_∞` as `b → ∞`. -/
theorem tendsto_V : Tendsto (fun n : ℕ => 1 - u ((n : ℕ) : ℕ∞)) atTop (𝓝 (1 - u ⊤)) := by
  have hS := (summable_e_sq ⊤).hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun n : ℕ => invU ((n + 1 : ℕ) : ℕ∞)) atTop (𝓝 (invU ⊤)) := by
    simp only [invU_nat, Nat.add_sub_cancel]
    exact tendsto_const_nhds.add hS
  have h2 := (h1.inv₀ (invU_pos ⊤).ne').const_sub 1
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact h2

/-! ### Comparison with Theorem `thm:bets` of the generalised von Neumann paper -/

/-- For the bets `1, …, n`, the number `K` of Theorem `thm:bets` is `1/u_n - 1`. -/
theorem Ksum_eq (n : ℕ) (hn : 1 ≤ n) :
    VNGeneral.BetsCommon.Ksum n (fun i => (i : ℝ)) = invU n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [invU_coe]; simp [VNGeneral.BetsCommon.Ksum]; norm_num
    · have ih := ih h
      unfold VNGeneral.BetsCommon.Ksum at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega), ih, invU_coe, invU_coe, Finset.sum_Ico_succ_top h]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- Hence the value `K/(1+K)` of Theorem `thm:bets` (b) with `F = G` is `1 - u_n`. -/
theorem value_eq_K (n : ℕ) (hn : 1 ≤ n) :
    VNGeneral.BetsCommon.Ksum n (fun i => (i : ℝ)) / (1 + VNGeneral.BetsCommon.Ksum n (fun i => (i : ℝ))) =
      1 - u n := by
  have hI := (invU_pos (n : ℕ∞)).ne'
  rw [Ksum_eq n hn, u, show (1 : ℝ) + (invU n - 1) = invU n by ring, sub_div, div_self hI, one_div]

/-- Cross-check: Theorem `thm:bets` (b) of the generalised von Neumann paper (`F = G`, verified
there as `thm_bets_b_equal_value`), applied to uniform hands and the bets `1, …, n`, gives the
value `1 - u_n` (with pure optimal strategies of its own). -/
theorem vonNeumann_crosscheck (n : ℕ) (hn : 1 ≤ n) {G : Measure ℝ} [IsProbabilityMeasure G]
    [NullSingletonClass G] :
    ∃ β γ, VNGeneral.Bets.IsStrat1 n β ∧ VNGeneral.Bets.IsStrat2 n γ ∧
      VNGeneral.Bets.W G G n (fun i => (i : ℝ)) β γ = 1 - u n ∧
      (∀ β', VNGeneral.Bets.IsStrat1 n β' → VNGeneral.Bets.W G G n (fun i => (i : ℝ)) β' γ ≤ 1 - u n) ∧
      (∀ γ', VNGeneral.Bets.IsStrat2 n γ' → 1 - u n ≤ VNGeneral.Bets.W G G n (fun i => (i : ℝ)) β γ') := by
  have hb : VNGeneral.BetsCommon.IsBets n (fun i => (i : ℝ)) :=
    ⟨by simp, fun i _ => by push_cast; linarith⟩
  obtain ⟨β, γ, hβ, -, -, -, hγ, hW, h1, h2⟩ :=
    VNGeneral.BetsBPure.thm_bets_b_equal_value (G := G) hb hn
  rw [value_eq_K n hn] at hW h1 h2
  exact ⟨β, γ, hβ, hγ, hW, h1, h2⟩

end KNGaps.NewmanContMain
