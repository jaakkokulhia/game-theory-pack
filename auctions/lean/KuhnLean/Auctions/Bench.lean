import KuhnLean.Auctions.BenchModel
import KuhnLean.Auctions.BenchBounds

/-!
# Theorem `mx:thm:cont` (Theorem 17): comparison with the continuous auction

The all-pay auction with two bidders, values and bids in `X = {0, …, x}`, values uniform,
`S = x + 1`, ties lost by both bidders. `H x k`, `T x` are the numbers of the recursion
(`mx:eq:rec`) of Theorem `mx:thm:eq` (`Auctions.MixedDefs`); `E x`, `Pi x` (the `Π` of the paper) and
`payoff x v` are the expected payment, the expected payoff before the value is known and the
expected payoff of the value `v` in the sorted strategy with these numbers, which is the symmetric
equilibrium of Theorem `mx:thm:eq` (`Auctions.BenchModel`; `Auctions.BenchBridge` identifies it with
the equilibrium of `Auctions.MixedEq` and proves part (d) for every symmetric equilibrium of the
model of `Auctions.MixedModel`).

The `O(1)` terms of part (d) are made explicit: for every `x ≥ 2`,
`x/6 + (1/4) log x - 13/3 < E < x/6 + (1/4) log x + 25/9` and
`x/6 - (1/4) log x - 71/18 < Π < x/6 - (1/4) log x + 14/3`
(`thm_cont`); the asymptotic statements are `thm_cont_E_isBigO` and `thm_cont_Pi_isBigO`.
The comparison of sums with integrals in the paper's proof of (d) is replaced by the telescoping
of `H(k)³` (`Auctions.BenchModel.E_ge`, `Auctions.BenchModel.E_le`):
`T - x/3 - 7/3 ≤ E ≤ T - x/3 + 7/9`.
-/

namespace Auctions.Bench

open Auctions.MixedDefs Auctions.BenchBasic Auctions.BenchModel Auctions.BenchBounds
open Filter Asymptotics

/-- Theorem `mx:thm:cont`(a): `S ≤ H(0)² ≤ S + H(0)`. -/
theorem thm_cont_a {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) + 1 ≤ (H x 0 : ℝ) ^ 2 ∧ (H x 0 : ℝ) ^ 2 ≤ ((x : ℝ) + 1) + H x 0 := by
  obtain ⟨h1, h2⟩ := part_a_q hx
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  exact ⟨h1', h2'⟩

theorem gq_cast (x k : ℕ) : (gq x k : ℝ) = (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) := by
  unfold gq; push_cast; ring

/-- Theorem `mx:thm:cont`(b): `2k - (1/2) log k - 1 ≤ H(k)²/S ≤ 2k - (1/2) log k + 7/2` for
`1 ≤ k < T` (both inequalities are strict). -/
theorem thm_cont_b {x : ℕ} (hx : 2 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < T x) :
    2 * (k : ℝ) - Real.log k / 2 - 1 < (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) ∧
      (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) < 2 * (k : ℝ) - Real.log k / 2 + 7 / 2 := by
  rw [← gq_cast]
  exact ⟨part_b_lower hx hk1 hk, part_b_upper hx hk1 hk⟩

/-- Theorem `mx:thm:cont`(c): `x/2 + (1/4) log x - 2 < T < x/2 + (1/4) log x + 2`. -/
theorem thm_cont_c {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) / 2 + Real.log x / 4 - 2 < T x ∧ (T x : ℝ) < x / 2 + Real.log x / 4 + 2 :=
  ⟨part_c_lower hx, part_c_upper hx⟩

/-- Theorem `mx:thm:cont`(d) for `E`, with explicit constants:
`x/6 + (1/4) log x - 13/3 < E < x/6 + (1/4) log x + 25/9`. -/
theorem thm_cont_E {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) / 6 + Real.log x / 4 - 13 / 3 < E x ∧ (E x : ℝ) < x / 6 + Real.log x / 4 + 25 / 9 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (E_ge x)
  have h2 := (Rat.cast_le (K := ℝ)).mpr (E_le hx)
  push_cast at h1 h2
  obtain ⟨h3, h4⟩ := thm_cont_c hx
  constructor <;> linarith

/-- Theorem `mx:thm:cont`(d) for `Π`, with explicit constants:
`x/6 - (1/4) log x - 71/18 < Π < x/6 - (1/4) log x + 14/3`. -/
theorem thm_cont_Pi {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) / 6 - Real.log x / 4 - 71 / 18 < Pi x ∧
      (Pi x : ℝ) < x / 6 - Real.log x / 4 + 14 / 3 := by
  obtain ⟨h1, h2⟩ := Pi_add_E_bounds x
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  obtain ⟨h3, h4⟩ := thm_cont_E hx
  constructor <;> linarith

/-- Theorem `mx:thm:cont`(d), last part: the payoff of a bidder with the value `x` lies between
`x - T - 1` and `x - T`. -/
theorem thm_cont_top {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) - T x - 1 ≤ payoff x x ∧ (payoff x x : ℝ) < x - T x := by
  obtain ⟨h1, h2⟩ := payoff_top_bounds (show 1 ≤ x by omega)
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  push_cast at h1' h2'
  exact ⟨h1', h2'⟩

/-- **Theorem `mx:thm:cont` (Theorem 17).** Ties lost by both bidders, `x ≥ 2`, `H(k)` and `T`
the numbers of the symmetric equilibrium, `E` the expected payment of a bidder and `Π` (`Pi`) its
expected payoff before it learns its value. Then
(a) `S ≤ H(0)² ≤ S + H(0)`;
(b) `2k - (1/2) log k - 1 ≤ H(k)²/S ≤ 2k - (1/2) log k + 7/2` for `1 ≤ k < T`;
(c) `x/2 + (1/4) log x - 2 < T < x/2 + (1/4) log x + 2`;
(d) `E = x/6 + (1/4) log x + O(1)` and `Π = x/6 - (1/4) log x + O(1)`, with the `O(1)` terms in
`(-13/3, 25/9)` and `(-71/18, 14/3)` for every `x ≥ 2`, and the payoff of a bidder with the value
`x` lies between `x - T - 1` and `x - T`. -/
theorem thm_cont {x : ℕ} (hx : 2 ≤ x) :
    ((x : ℝ) + 1 ≤ (H x 0 : ℝ) ^ 2 ∧ (H x 0 : ℝ) ^ 2 ≤ ((x : ℝ) + 1) + H x 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < T x →
      2 * (k : ℝ) - Real.log k / 2 - 1 ≤ (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) ∧
        (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) ≤ 2 * (k : ℝ) - Real.log k / 2 + 7 / 2) ∧
    ((x : ℝ) / 2 + Real.log x / 4 - 2 < T x ∧ (T x : ℝ) < x / 2 + Real.log x / 4 + 2) ∧
    ((x : ℝ) / 6 + Real.log x / 4 - 13 / 3 < E x ∧ (E x : ℝ) < x / 6 + Real.log x / 4 + 25 / 9) ∧
    ((x : ℝ) / 6 - Real.log x / 4 - 71 / 18 < Pi x ∧
      (Pi x : ℝ) < x / 6 - Real.log x / 4 + 14 / 3) ∧
    ((x : ℝ) - T x - 1 ≤ payoff x x ∧ (payoff x x : ℝ) ≤ x - T x) := by
  refine ⟨thm_cont_a hx, fun k hk1 hk => ?_, thm_cont_c hx, thm_cont_E hx, thm_cont_Pi hx, ?_⟩
  · obtain ⟨h1, h2⟩ := thm_cont_b hx hk1 hk
    exact ⟨h1.le, h2.le⟩
  · obtain ⟨h1, h2⟩ := thm_cont_top hx
    exact ⟨h1, h2.le⟩

/-- The inequality in the text after Theorem `mx:thm:cont`: if a value `v` makes a bid `k` with
`2 ≤ k < T`, then `v²/(2S) + (1/4) log k - 7/4 < k < (v + 1)²/(2S) + (1/4) log (k - 1) + 3/2`.
(The paper assumes `v ≥ 1`; this is not needed.) -/
theorem bid_vs_continuous {x v k : ℕ} (hx : 2 ≤ x) (hk2 : 2 ≤ k) (hk : k < T x)
    (hpos : 0 < sigma x v k) :
    (v : ℝ) ^ 2 / (2 * ((x : ℝ) + 1)) + Real.log k / 4 - 7 / 4 < k ∧
      (k : ℝ) < ((v : ℝ) + 1) ^ 2 / (2 * ((x : ℝ) + 1)) + Real.log ((k : ℝ) - 1) / 4 + 3 / 2 := by
  obtain ⟨h1, h2⟩ := sigma_pos_imp hpos
  have hS : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  constructor
  · have hb := (thm_cont_b hx (by omega) hk).2
    have h2' : (v : ℝ) < (H x k : ℝ) := by exact_mod_cast h2
    have hsq : (v : ℝ) ^ 2 < (H x k : ℝ) ^ 2 := by nlinarith
    have : (v : ℝ) ^ 2 / ((x : ℝ) + 1) < (H x k : ℝ) ^ 2 / ((x : ℝ) + 1) :=
      div_lt_div_of_pos_right hsq hS
    have e : (v : ℝ) ^ 2 / (2 * ((x : ℝ) + 1)) = (v : ℝ) ^ 2 / ((x : ℝ) + 1) / 2 := by
      field_simp
    rw [e]
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hb := (thm_cont_b hx (k := j) (by omega) (by omega)).1
    rw [Hm_succ] at h1
    have h1' : (H x j : ℝ) < (v : ℝ) + 1 := by exact_mod_cast h1
    have h0 : (0 : ℝ) ≤ (H x j : ℝ) := by exact_mod_cast H_nonneg x j
    have hsq : (H x j : ℝ) ^ 2 < ((v : ℝ) + 1) ^ 2 := by nlinarith
    have : (H x j : ℝ) ^ 2 / ((x : ℝ) + 1) < ((v : ℝ) + 1) ^ 2 / ((x : ℝ) + 1) :=
      div_lt_div_of_pos_right hsq hS
    have e : ((v : ℝ) + 1) ^ 2 / (2 * ((x : ℝ) + 1)) = ((v : ℝ) + 1) ^ 2 / ((x : ℝ) + 1) / 2 := by
      field_simp
    rw [e]
    push_cast
    rw [show (j : ℝ) + 1 - 1 = j by ring]
    linarith

/-- `|f x| ≤ C` for `x ≥ 2` gives `f = O(1)`. -/
theorem isBigO_one_of_bound {f : ℕ → ℝ} (C : ℝ) (h : ∀ x, 2 ≤ x → |f x| ≤ C) :
    f =O[atTop] (fun _ => (1 : ℝ)) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simpa using h x hx

/-- Theorem `mx:thm:cont`(c) as an asymptotic statement: `T = x/2 + (1/4) log x + O(1)`. -/
theorem thm_cont_T_isBigO :
    (fun x : ℕ => (T x : ℝ) - (x / 2 + Real.log x / 4)) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine isBigO_one_of_bound 2 (fun x hx => ?_)
  obtain ⟨h1, h2⟩ := thm_cont_c hx
  rw [abs_le]; constructor <;> linarith

/-- Theorem `mx:thm:cont`(d): `E = x/6 + (1/4) log x + O(1)` as `x → ∞`. -/
theorem thm_cont_E_isBigO :
    (fun x : ℕ => (E x : ℝ) - (x / 6 + Real.log x / 4)) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine isBigO_one_of_bound (13 / 3) (fun x hx => ?_)
  obtain ⟨h1, h2⟩ := thm_cont_E hx
  rw [abs_le]; constructor <;> linarith

/-- Theorem `mx:thm:cont`(d): `Π = x/6 - (1/4) log x + O(1)` as `x → ∞`. -/
theorem thm_cont_Pi_isBigO :
    (fun x : ℕ => (Pi x : ℝ) - (x / 6 - Real.log x / 4)) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine isBigO_one_of_bound (14 / 3) (fun x hx => ?_)
  obtain ⟨h1, h2⟩ := thm_cont_Pi hx
  rw [abs_le]; constructor <;> linarith

end Auctions.Bench
