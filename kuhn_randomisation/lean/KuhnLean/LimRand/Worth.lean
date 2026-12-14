import KuhnLean.LimRand.WorthB
import KuhnLean.LimRand.WorthA

/-!
# Theorem `thm:worth`: what `k` outcomes are worth

* `thm_worth_b`: part (b), `n(n-1)(V₂(n;k) - V(n)) ≤ max(2, β) n/k`, by rounding the
  probabilities of `y_n` to multiples of `1/k` (file `WorthB`).
* `n3_values`: the values of `n₃(β)` stated before the theorem.
* `thm_worth_a`: part (a), `n(n-1)(V(n) - V₁(n;k)) ≤ C₁(β, k)` for `n ≥ n₃(β)`, from the
  certificate `LimRand.WorthA.cert_ak`.
-/

namespace LimRand.Worth

open Kuhn Finset KNGaps.KuhnWorthBets LimRand.WorthB

/-- `V₂(n;k)` is at most the concession of each strategy with `k` outcomes. -/
lemma V2k_le {n k : ℕ} {β : ℝ} {y : Second ℝ} (hy : IsSecond n y) (hg : Behav2 n (grid k) y) :
    V2k n β k ≤ concession n β y := by
  have hb : BddBelow (Set.range fun y : {y : Second ℝ // IsSecond n y ∧ Behav2 n (grid k) y} =>
      concession n β y.1) := by
    refine ⟨guarantee n β (ofAct fun _ => .F), ?_⟩
    rintro _ ⟨y', rfl⟩
    exact guarantee_le_concession (ofAct_isFirst n _) y'.2.1
  exact ciInf_le hb ⟨y, hy, hg⟩

/-- `V(n)` is at least the guarantee of each strategy. -/
lemma le_V {n : ℕ} {β : ℝ} {x : First ℝ} (hx : IsFirst n x) {y0 : Second ℝ}
    (hy0 : IsSecond n y0) : guarantee n β x ≤ V n β :=
  le_ciSup (f := fun x : S1 n => guarantee n β x)
    ⟨concession n β y0, by rintro _ ⟨x', rfl⟩; exact guarantee_le_concession x'.2 hy0⟩ ⟨x, hx⟩

lemma n0_one_le {n : ℕ} (h7 : 7 ≤ n) : n0 (1 : ℝ) ≤ n := by
  have : (7 : ℝ) ≤ n := by exact_mod_cast h7
  unfold n0
  rw [max_le_iff]
  constructor <;> norm_num <;> linarith

/-- The facts behind part (b): `y_n` randomises at three cards only, and the first player wins at
most `n(n-1)V(n)` against it. -/
lemma base_b {n : ℕ} {β : ℝ} (h : (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) :
    0 < β ∧ 0 < (n : ℝ) * (n - 1) ∧ FewFrac n (yn n β) ∧
      ∑ c ∈ Icc 1 n, Mx n β (yn n β) c ≤ (n : ℝ) * (n - 1) * V n β := by
  have gen : ∀ {β : ℝ}, 0 < β → n0 β ≤ (n : ℝ) → 0 < β ∧ 0 < (n : ℝ) * (n - 1) ∧
      FewFrac n (yn n β) ∧ ∑ c ∈ Icc 1 n, Mx n β (yn n β) c ≤ (n : ℝ) * (n - 1) * V n β :=
    fun hβ hn => ⟨hβ, deals_pos hβ hn, fewFrac_yn hβ hn,
      le_of_eq ((sum_Mx_opt hβ hn (yn_optY hβ hn)).trans (V_mul hβ hn).symm)⟩
  rcases h with ⟨hβ, hn⟩ | ⟨rfl, hn⟩
  · exact gen hβ hn
  rcases le_or_gt 7 n with h7 | h7
  · exact gen one_pos (n0_one_le h7)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < (n : ℝ) * (n - 1) := by nlinarith
  refine ⟨one_pos, hD, fewFrac_small hn (by omega), ?_⟩
  rw [small_upper (K := ℝ) hn (by omega)]
  obtain ⟨hyS, -, x, hx, hxg⟩ := theorem4 (K := ℝ) hn
  have g1 : N1 n / ((n : ℝ) * (n - 1)) ≤ guarantee n 1 x := by
    rw [(guarantee_isLeast n 1 x).2, ← guar_attained]
    exact div_le_div_of_nonneg_right (hxg _ (bestY_isSecond x)) hD.le
  have g2 := g1.trans (le_V hx hyS)
  rwa [div_le_iff₀ hD, mul_comm] at g2

/-- **Theorem `thm:worth`(b).** For every bet `β > 0`, every `k ≥ 1` and every `n ≥ n₀(β)`, and
for the bet 1 and every `n ≥ 3`, `n(n-1)(V₂(n;k) - V(n)) ≤ max(2, β) n/k`: the strategy `y_n` with
its probabilities rounded to a nearest multiple of `1/k` concedes at most that much more than
`V(n)`. -/
theorem thm_worth_b : ThmWorthB := by
  intro n β k hk hdeck
  obtain ⟨hβ, hD, hF, hS⟩ := base_b hdeck
  have h1 := V2k_le (β := β) (yk_isSecond hk hF.isSecond) (yk_grid hk hF.isSecond)
  rw [(concession_isGreatest n β _).2, le_div_iff₀ hD] at h1
  have h2 := sum_Mx_yk hβ hk hF
  rw [mul_sub]
  linarith

/-! ## The values of `n₃` -/

lemma AA_four : AA 4 = 5 / 2 := by
  have h := AA_div (p := 4) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- `n₃(4) = 48`. -/
theorem n3_four : n3 4 = 48 := by
  refine n3_eq (by norm_num) ⟨?_, ?_, ?_, ?_, ?_⟩ fun h => ?_
  · norm_num [Kuhn.n1, n0]
  · norm_num [del, AA_four, tE]
  · norm_num [del, AA_four, tH, tA]
  · norm_num [del, AA_four, tG]
  · norm_num [del, AA_four, tG]
  · have := h.i2
    norm_num [del, AA_four, tH, tA] at this

/-- The values of `n₃(β)` stated before Theorem `thm:worth`: 93, 49, 37, 51 and 48 for the bets
`1/2`, 1, 2, 3 and 4. -/
theorem n3_values : N3Values := ⟨n3_half, n3_one, n3_two, n3_three, n3_four⟩

/-! ## Part (a) -/

/-- Theorem `thm:worth`(a) with its hypotheses as arguments: for a rational bet `β > 0`, every
`k ≥ 1` and every `n ≥ n₃(β)`, `n(n-1)(V(n) - V₁(n;k)) ≤ C₁(β, k)`. -/
theorem thm_worth_a_n3 {β : ℚ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n3 β ≤ n) :
    (n : ℝ) * (n - 1) * (V n β - V1k n β k) ≤ C1k β k := by
  obtain ⟨hn0, x, hx, hg, hc⟩ := LimRand.WorthA.cert_ak hβ hn hk
  have hb : (0 : ℝ) < β := Rat.cast_pos.2 hβ
  have hD := deals_pos hb hn0
  have hyS := (yn_optY hb hn0).1
  have h1 : guarantee n β x ≤ V1k n β k :=
    le_ciSup (f := fun x : {x : First ℝ // IsFirst n x ∧ Behav1 n (grid k) x} =>
        guarantee n β x.1)
      ⟨concession n β (yn n β), by
        rintro _ ⟨x', rfl⟩; exact guarantee_le_concession x'.2.1 hyS⟩ ⟨x, hx, hg⟩
  have h2 : (valueSum n (β : ℝ) - C1k β k) / ((n : ℝ) * (n - 1)) ≤ guarantee n β x := by
    rw [(guarantee_isLeast n _ x).2, ← guar_attained]
    exact div_le_div_of_nonneg_right (hc _ (bestY_isSecond x)) hD.le
  have h3 := V_mul hb hn0
  have h4 := h2.trans h1
  rw [div_le_iff₀ hD] at h4
  rw [mul_sub]
  linarith

/-- **Theorem `thm:worth`(a).** For a rational bet `β > 0`, every `k ≥ 1` and every `n ≥ n₃(β)`,
`n(n-1)(V(n) - V₁(n;k)) ≤ C₁(β, k)`: the first player has a strategy with `k` outcomes that loses at
most `C₁(β, k)` chips over the `n(n-1)` deals against `V(n)`. -/
theorem thm_worth_a : ThmWorthA := fun _ hβ _ hk _ hn => thm_worth_a_n3 hβ hk hn

end LimRand.Worth
