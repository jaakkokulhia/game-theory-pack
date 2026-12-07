import KuhnLean.Kuhn.Second

/-!
# Corollary `cor:value` of the Kuhn paper (rational bet)

For `n ≥ n₀(β)`, `n(n-1)V(n) = κ_β(n) - βn(β(n-1)+2)/((1+β)(2+β)²)` with
`κ_β(n) = 2β/((1+β)(2+β)²) + φ(1-φ) + βψ(1-ψ)`; for a rational bet `κ_β(n)` depends only on
`n mod D₂(β)`; and per deal the finite game is worth `2β/((1+β)(2+β)²n) + O(1/n²)` less to the
first player than the continuous game, whose value is `-β²/((1+β)(2+β)²)`.  The value itself is
`Kuhn.theorem1`.
-/

namespace KNGaps.KuhnWorth2Value

open Kuhn

/-- `κ_β(n)`. -/
def kappaB (n : ℕ) (β : ℚ) : ℚ :=
  2 * β / ((1 + β) * (2 + β) ^ 2) + Int.fract (mu n β) * (1 - Int.fract (mu n β)) +
    β * (Int.fract (nu n β) * (1 - Int.fract (nu n β)))

lemma valueSum_eq (n : ℕ) {β : ℚ} (hβ : 0 < β) :
    valueSum n β = kappaB n β - β * n * (β * (n - 1) + 2) / ((1 + β) * (2 + β) ^ 2) := by
  unfold valueSum kappaB
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

/-- `κ_β(n)` depends only on `n mod D₂(β)`. -/
theorem kappaB_periodic {β : ℚ} {n n' : ℕ} (h : n ≡ n' [MOD D2 β]) : kappaB n β = kappaB n' β := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1 h)
  have hd1 : (β / ((1 + β) * (2 + β))).den ∣ D2 β := Nat.dvd_lcm_left _ _
  have hd2 : (1 / (1 + β)).den ∣ D2 β := Nat.dvd_lcm_right _ _
  obtain ⟨a, ha⟩ := hd1
  obtain ⟨b, hb⟩ := hd2
  have e2 : ((n' : ℤ) : ℚ) - ((n : ℤ) : ℚ) = (D2 β : ℚ) * t := by exact_mod_cast ht
  push_cast at e2
  have eμ : mu n' β = mu n β + ((β / ((1 + β) * (2 + β))).num * a * t : ℤ) := by
    have e1 := Rat.mul_den_eq_num (β / ((1 + β) * (2 + β)))
    rw [show (D2 β : ℚ) = (β / ((1 + β) * (2 + β))).den * a by exact_mod_cast ha] at e2
    have em : ∀ m : ℕ, mu m β = β / ((1 + β) * (2 + β)) * ((m : ℚ) - 1) := fun m => by
      unfold mu; ring
    rw [em, em]; push_cast
    linear_combination β / ((1 + β) * (2 + β)) * e2 + ((a : ℚ) * t) * e1
  have eν : nu n' β = nu n β + ((1 / (1 + β)).num * b * t : ℤ) := by
    have e1 := Rat.mul_den_eq_num (1 / (1 + β))
    rw [show (D2 β : ℚ) = (1 / (1 + β)).den * b by exact_mod_cast hb] at e2
    have em : ∀ m : ℕ, nu m β = 1 / (1 + β) * ((m : ℚ) - 1) := fun m => by
      unfold nu; ring
    rw [em, em]; push_cast
    linear_combination 1 / (1 + β) * e2 + ((b : ℚ) * t) * e1
  unfold kappaB
  rw [eμ, eν, Int.fract_add_intCast, Int.fract_add_intCast]

/-- Corollary `cor:value`, for a rational bet `β > 0` and `n ≥ n₀(β)`: `x_n` and `y_n` are optimal
with `n(n-1)V(n) = κ_β(n) - βn(β(n-1)+2)/((1+β)(2+β)²)`; and the value per deal minus the
continuous value `-β²/((1+β)(2+β)²)` equals `-2β/((1+β)(2+β)²n)` plus a term between `0` and
`(1+β)/(4n(n-1))`. -/
theorem cor_value {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n0 β ≤ n) :
    IsFirst n (xn n β) ∧ IsSecond n (yn n β) ∧
      (∀ x, IsFirst n x → payoff n β x (yn n β) ≤ kappaB n β -
        β * n * (β * (n - 1) + 2) / ((1 + β) * (2 + β) ^ 2)) ∧
      (∀ y, IsSecond n y → kappaB n β - β * n * (β * (n - 1) + 2) / ((1 + β) * (2 + β) ^ 2) ≤
        payoff n β (xn n β) y) ∧
      0 ≤ valueSum n β / (n * (n - 1)) + β ^ 2 / ((1 + β) * (2 + β) ^ 2) +
          2 * β / ((1 + β) * (2 + β) ^ 2 * n) ∧
      valueSum n β / (n * (n - 1)) + β ^ 2 / ((1 + β) * (2 + β) ^ 2) +
          2 * β / ((1 + β) * (2 + β) ^ 2 * n) ≤ (1 + β) / (4 * (n * (n - 1))) := by
  obtain ⟨hx, hy, s1, s2, hv⟩ := theorem1 hβ hn
  have hn4 : (4 : ℚ) ≤ n := by
    have : 0 < 2 / β := by positivity
    have := (le_max_left (4 + β + 2 / β) (3 + 3 * β / 2 + β ^ 2 / 4)).trans hn
    linarith
  refine ⟨hx, hy, fun x hx' => ?_, fun y hy' => ?_, ?_⟩
  · rw [← valueSum_eq n hβ, ← hv]; exact s1 x hx'
  · rw [← valueSum_eq n hβ, ← hv]; exact s2 y hy'
  -- the remainder `R = φ(1-φ) + βψ(1-ψ)` lies in `[0, (1+β)/4]`
  set φ := Int.fract (mu n β)
  set ψ := Int.fract (nu n β)
  have hφ0 : 0 ≤ φ := Int.fract_nonneg _
  have hφ1 : φ < 1 := Int.fract_lt_one _
  have hψ0 : 0 ≤ ψ := Int.fract_nonneg _
  have hψ1 : ψ < 1 := Int.fract_lt_one _
  have hR0 : 0 ≤ φ * (1 - φ) + β * (ψ * (1 - ψ)) := by
    have := mul_nonneg hφ0 (by linarith : 0 ≤ 1 - φ)
    have := mul_nonneg hβ.le (mul_nonneg hψ0 (by linarith : 0 ≤ 1 - ψ))
    linarith
  have hR1 : φ * (1 - φ) + β * (ψ * (1 - ψ)) ≤ (1 + β) / 4 := by
    have h1 : φ * (1 - φ) ≤ 1 / 4 := by nlinarith [sq_nonneg (φ - 1 / 2)]
    have h2 : ψ * (1 - ψ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ψ - 1 / 2)]
    nlinarith
  have key : valueSum n β / (n * (n - 1)) + β ^ 2 / ((1 + β) * (2 + β) ^ 2) +
      2 * β / ((1 + β) * (2 + β) ^ 2 * n) =
      (φ * (1 - φ) + β * (ψ * (1 - ψ))) / (n * (n - 1)) := by
    unfold valueSum
    have : (1 + β) ≠ 0 := by positivity
    have : (2 + β) ≠ 0 := by positivity
    have : (n : ℚ) ≠ 0 := by intro h; rw [h] at hn4; norm_num at hn4
    have : (n : ℚ) - 1 ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hnn : 0 < (n : ℚ) * (n - 1) := by nlinarith
  rw [key]
  refine ⟨div_nonneg hR0 hnn.le, ?_⟩
  rw [div_le_div_iff₀ hnn (by positivity)]
  nlinarith
end KNGaps.KuhnWorth2Value
