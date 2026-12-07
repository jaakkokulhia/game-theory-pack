import KuhnLean.Auctions.BenchBasic

/-!
# Theorem `mx:thm:cont`: the equilibrium strategy, the expected payment `E` and the payoff `Π`

The symmetric equilibrium of Theorem `mx:thm:eq` is the sorted strategy (`mx:eq:sorted`)
`σ(v)(k) = |[v, v + 1) ∩ [H(k - 1), H(k))|` with the numbers `H(k)` of the recursion
(`mx:eq:rec`) (`Auctions.MixedDefs`). With ties lost by both bidders, a bidder that bids `b` wins
when the rival bids below `b`. Everything is in exact rationals:

* `win x b`: the probability that the bid `b` wins against a rival that uses `σ`, the sum over the
  `S` values `u` of the rival of the probability `Σ_{b' < b} σ(u)(b')`, divided by `S`;
* `payoff x v`: the expected payoff of a bidder with value `v` that uses `σ`, against a rival that
  uses `σ`: `Σ_b σ(v)(b) (v · win x b - b)`;
* `E x`: the expected payment of a bidder, `(1/S) Σ_v Σ_b σ(v)(b) b`;
* `Pi x` (the `Π` of the paper): the expected payoff of a bidder before it learns its value,
  `(1/S) Σ_v payoff x v`.

Proved here: `σ(v)` is a probability vector, `Σ_v σ(v)(k) = c(k)`, `win x b = H(b - 1)/S`,
`E = T - (1/S) Σ_{k<T} H(k)` (the formula in the proof of part (d)), the bounds on `E` in terms of
`T` that replace the comparison of sums with integrals in the paper, the bounds on `Π + E`, and the
payoff `x H(T - 1)/S - T` of the value `x`.
-/

namespace Auctions.BenchModel

open Auctions.MixedDefs Auctions.BenchBasic Finset

/-! ## Lengths of intersections of intervals -/

/-- `ilen p q a b = |[p, q) ∩ [a, b)|`, the length of the intersection of two intervals. -/
def ilen (p q a b : ℚ) : ℚ := max 0 (min q b - max p a)

theorem ilen_comm (p q a b : ℚ) : ilen p q a b = ilen a b p q := by
  simp [ilen, min_comm, max_comm]

/-- For `p ≤ q` and `a ≤ b`, `|[p, q) ∩ [a, b)| = clamp(b) - clamp(a)` with
`clamp(t) = max p (min q t)`. -/
theorem ilen_eq_clamp {p q a b : ℚ} (hpq : p ≤ q) (hab : a ≤ b) :
    ilen p q a b = max p (min q b) - max p (min q a) := by
  unfold ilen
  rcases le_total b p with hbp | hpb
  · have h1 : min q b ≤ p := le_trans (min_le_right _ _) hbp
    have h2 : min q a ≤ p := le_trans (min_le_right _ _) (le_trans hab hbp)
    rw [max_eq_left h1, max_eq_left h2, sub_self]
    apply max_eq_left
    linarith [le_max_left p a]
  · rcases le_total q a with hqa | haq
    · have h1 : min q b = q := min_eq_left (le_trans hqa hab)
      have h2 : min q a = q := min_eq_left hqa
      rw [h1, h2, max_eq_right hpq, sub_self]
      apply max_eq_left
      linarith [le_max_right p a]
    · have h2 : min q a = a := min_eq_right haq
      have h1 : p ≤ min q b := le_min hpq hpb
      rw [h2, max_eq_right h1]
      apply max_eq_right
      have : max p a ≤ min q b := max_le h1 (le_min haq hab)
      linarith

/-! ## The equilibrium strategy -/

/-- The symmetric equilibrium strategy of Theorem `mx:thm:eq` (`mx:eq:sorted`): the value `v`
makes the bid `k` with probability `|[v, v + 1) ∩ [H(k - 1), H(k))|`. -/
def sigma (x v k : ℕ) : ℚ := ilen v (v + 1) (Hm x k) (H x k)

theorem sigma_nonneg (x v k : ℕ) : 0 ≤ sigma x v k := le_max_left _ _

theorem sum_sigma_bids (x v n : ℕ) :
    ∑ k ∈ range n, sigma x v k =
      max (v : ℚ) (min ((v : ℚ) + 1) (Hm x n)) - max (v : ℚ) (min ((v : ℚ) + 1) (Hm x 0)) := by
  have h : ∀ k, sigma x v k = max (v : ℚ) (min ((v : ℚ) + 1) (Hm x (k + 1))) -
      max (v : ℚ) (min ((v : ℚ) + 1) (Hm x k)) := by
    intro k
    unfold sigma
    rw [ilen_eq_clamp (by linarith) (Hm_le_H x k)]
    rfl
  simp_rw [h]
  exact Finset.sum_range_sub (fun k => max (v : ℚ) (min ((v : ℚ) + 1) (Hm x k))) n

/-- `σ(v)` is a probability vector on `X`: the bids of every value have total probability 1. -/
theorem sum_sigma_eq_one {x v : ℕ} (hv : v ≤ x) : ∑ k ∈ range (x + 1), sigma x v k = 1 := by
  rw [sum_sigma_bids, Hm_succ, H_self, Hm_zero]
  have hv' : (v : ℚ) + 1 ≤ x + 1 := by exact_mod_cast Nat.succ_le_succ hv
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  rw [min_eq_left hv', max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left hv0]
  ring

/-- `Σ_v σ(v)(k) = c(k)`: the expected number of values that bid `k` is `c(k)`. -/
theorem sum_sigma_values (x k : ℕ) : ∑ v ∈ range (x + 1), sigma x v k = c x k := by
  have h : ∀ v : ℕ, sigma x v k = max (Hm x k) (min (H x k) (((v + 1 : ℕ) : ℚ))) -
      max (Hm x k) (min (H x k) (v : ℚ)) := by
    intro v
    unfold sigma
    rw [ilen_comm, ilen_eq_clamp (Hm_le_H x k) (by linarith)]
    push_cast; rfl
  simp_rw [h]
  rw [Finset.sum_range_sub (fun v : ℕ => max (Hm x k) (min (H x k) (v : ℚ))) (x + 1)]
  simp only [Nat.cast_zero]
  push_cast
  rw [min_eq_left (H_le x k), max_eq_right (Hm_le_H x k), min_eq_right (H_nonneg x k),
    max_eq_left (Hm_nonneg x k), c_eq]

/-- If the value `v` makes the bid `b`, then `H(b - 1) < v + 1` and `v < H(b)`. -/
theorem sigma_pos_imp {x v b : ℕ} (h : 0 < sigma x v b) : Hm x b < v + 1 ∧ (v : ℚ) < H x b := by
  unfold sigma ilen at h
  rw [lt_max_iff] at h
  rcases h with h | h
  · exact absurd h (lt_irrefl 0)
  · have h1 := le_max_left (v : ℚ) (Hm x b)
    have h2 := le_max_right (v : ℚ) (Hm x b)
    have h3 := min_le_left ((v : ℚ) + 1) (H x b)
    have h4 := min_le_right ((v : ℚ) + 1) (H x b)
    constructor <;> linarith

/-! ## Probability of winning, payoffs, `E` and `Π` -/

/-- The probability that the bid `b` wins against a rival that uses `σ`, ties lost: the rival's
value `u` is uniform on `X` and the bid `b` wins when the rival bids below `b`. -/
def win (x b : ℕ) : ℚ := (∑ u ∈ range (x + 1), ∑ b' ∈ range b, sigma x u b') / (x + 1)

/-- The expected payoff of a bidder with value `v` that uses `σ`, against a rival that uses `σ`:
it pays its bid and receives `v` when it wins. -/
def payoff (x v : ℕ) : ℚ := ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) * win x b - b)

/-- `E`: the expected payment of a bidder in the symmetric equilibrium (its value uniform on `X`). -/
def E (x : ℕ) : ℚ := (∑ v ∈ range (x + 1), ∑ b ∈ range (x + 1), sigma x v b * b) / (x + 1)

/-- `Π`: the expected payoff of a bidder in the symmetric equilibrium before it learns its value. -/
def Pi (x : ℕ) : ℚ := (∑ v ∈ range (x + 1), payoff x v) / (x + 1)

/-- A bid `b` wins with probability `L(b)/S = H(b - 1)/S`. -/
theorem win_eq (x b : ℕ) : win x b = Hm x b / (x + 1) := by
  unfold win
  rw [Finset.sum_comm]
  simp_rw [sum_sigma_values]
  congr 1
  have h : ∀ k, c x k = Hm x (k + 1) - Hm x k := fun k => rfl
  simp_rw [h]
  rw [Finset.sum_range_sub, Hm_zero, sub_zero]

theorem payoff_eq (x v : ℕ) :
    payoff x v = ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) * (Hm x b / (x + 1)) - b) := by
  unfold payoff
  simp_rw [win_eq]

/-- Summation by parts: `Σ_{b ≤ n} b c(b) = n H(n) - Σ_{b < n} H(b)`. -/
theorem sum_c_mul (x n : ℕ) :
    ∑ b ∈ range (n + 1), c x b * b = n * H x n - ∑ b ∈ range n, H x b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, c_succ]
    push_cast; ring

/-- The formula of the proof of Theorem `mx:thm:cont`(d): `E = T - (1/S) Σ_{k<T} H(k)`. -/
theorem E_eq (x : ℕ) : E x = T x - (∑ k ∈ range (T x), H x k) / (x + 1) := by
  unfold E
  rw [Finset.sum_comm]
  have h1 : ∀ b ∈ range (x + 1), ∑ v ∈ range (x + 1), sigma x v b * b = c x b * b := by
    intro b _
    rw [← Finset.sum_mul, sum_sigma_values]
  rw [Finset.sum_congr rfl h1, sum_c_mul, H_self]
  have hT := T_le x
  have hsplit : ∑ b ∈ range x, H x b =
      ∑ b ∈ range (T x), H x b + ((x - T x : ℕ) : ℚ) * ((x : ℚ) + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ hT]
    congr 1
    rw [Finset.sum_congr rfl (fun b hb => H_eq_of_le (Finset.mem_Ico.mp hb).1)]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsplit, Nat.cast_sub hT]
  have hS : (x : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ## `E` in terms of `T` -/

theorem cube_upper {x k : ℕ} (hk : k < T x) :
    H x k ^ 3 - Hm x k ^ 3 ≤ 3 * ((x : ℚ) + 1) * H x k + 1 := by
  have h1 := two_upper x hk
  have h3 := one_lt_c x hk
  have hHm := Hm_nonneg x k
  have hc := c_eq x k
  have hHm' : Hm x k = H x k - c x k := by rw [hc]; ring
  rw [hHm']
  have hHc : 0 ≤ H x k - c x k := by linarith
  have hH : 0 ≤ H x k := by linarith
  nlinarith [mul_nonneg hH (show 0 ≤ (x : ℚ) + 1 + c x k - H x k * c x k by nlinarith),
    mul_nonneg (mul_nonneg (show (0 : ℚ) ≤ c x k by linarith) (show (0 : ℚ) ≤ c x k - 1 by linarith))
      hHc,
    mul_nonneg (sq_nonneg (c x k - 1)) (show (0 : ℚ) ≤ 2 * c x k + 1 by linarith)]

theorem cube_lower {x k : ℕ} (hk : k < T x) :
    3 * ((x : ℚ) + 1) * H x k - 3 * ((x : ℚ) + 1) * c x k - 3 * c x k ^ 2 ≤
      H x k ^ 3 - Hm x k ^ 3 := by
  have h1 := two_upper x hk
  have h2 := two_lower x hk
  have hHm := Hm_nonneg x k
  have hc0 := c_nonneg x k
  have hc := c_eq x k
  have hHm' : Hm x k = H x k - c x k := by rw [hc]; ring
  rw [hHm']
  have hH : 0 ≤ H x k := by linarith
  nlinarith [mul_nonneg hH (show 0 ≤ H x k * c x k - ((x : ℚ) + 1) by linarith),
    mul_nonneg hc0 (show 0 ≤ (x : ℚ) + 1 + c x k - H x k * c x k by nlinarith),
    pow_nonneg hc0 3]

theorem sum_cube (x : ℕ) : ∑ k ∈ range (T x), (H x k ^ 3 - Hm x k ^ 3) = Hm x (T x) ^ 3 := by
  have h : ∀ k, H x k ^ 3 - Hm x k ^ 3 = Hm x (k + 1) ^ 3 - Hm x k ^ 3 := fun k => rfl
  simp_rw [h]
  have := Finset.sum_range_sub (fun i => Hm x i ^ 3) (T x)
  simpa [Hm_zero] using this

theorem sum_c_eq (x n : ℕ) : ∑ k ∈ range n, c x k = Hm x n := by
  have h : ∀ k, c x k = Hm x (k + 1) - Hm x k := fun k => rfl
  simp_rw [h]
  rw [Finset.sum_range_sub, Hm_zero, sub_zero]

theorem sum_H_lower (x : ℕ) :
    Hm x (T x) ^ 3 - T x ≤ 3 * ((x : ℚ) + 1) * ∑ k ∈ range (T x), H x k := by
  have h : ∀ k ∈ range (T x), H x k ^ 3 - Hm x k ^ 3 - 1 ≤ 3 * ((x : ℚ) + 1) * H x k := by
    intro k hk
    have := cube_upper (Finset.mem_range.mp hk)
    linarith
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, sum_cube, ← Finset.mul_sum] at hs
  simpa using hs

theorem sum_H_upper (x : ℕ) :
    3 * ((x : ℚ) + 1) * ∑ k ∈ range (T x), H x k ≤ ((x : ℚ) + 1) ^ 3 + 6 * ((x : ℚ) + 1) ^ 2 := by
  set S : ℚ := (x : ℚ) + 1 with hSdef
  have h : ∀ k ∈ range (T x),
      3 * S * H x k ≤ (H x k ^ 3 - Hm x k ^ 3) + 3 * S * c x k + 3 * (S * c x k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h1 := cube_lower hk'
    have h2 : c x k ^ 2 ≤ S * c x k := by
      have := c_le x k
      have := c_nonneg x k
      nlinarith
    linarith
  have hs := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_cube, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_c_eq] at hs
  have hHm := Hm_le x (T x)
  have hHm0 := Hm_nonneg x (T x)
  have hS0 : 0 ≤ S := by positivity
  have hcube : Hm x (T x) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hHm0 hHm 3
  nlinarith

/-- `E ≥ T - x/3 - 7/3`. -/
theorem E_ge (x : ℕ) : (T x : ℚ) - x / 3 - 7 / 3 ≤ E x := by
  rw [E_eq]
  have h := sum_H_upper x
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have : (∑ k ∈ range (T x), H x k) / ((x : ℚ) + 1) ≤ x / 3 + 7 / 3 := by
    rw [div_le_iff₀ hS]
    nlinarith
  linarith

/-- `E ≤ T - x/3 + 7/9` for `x ≥ 2`. -/
theorem E_le {x : ℕ} (hx : 2 ≤ x) : E x ≤ (T x : ℚ) - x / 3 + 7 / 9 := by
  rw [E_eq]
  have h := sum_H_lower x
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hT : (T x : ℚ) ≤ x := by exact_mod_cast T_le x
  have hy := Hm_T_lower x
  set y := Hm x (T x) with hydef
  have hy0 : 0 ≤ y := Hm_nonneg x (T x)
  -- `x³ y³ ≥ (x² - 1)³`
  have hxy3 : ((x : ℚ) ^ 2 - 1) ^ 3 ≤ ((x : ℚ) * y) ^ 3 :=
    pow_le_pow_left₀ (by nlinarith) hy 3
  -- `y³ - x ≥ (x - 7/3) S²`
  have hpoly : ((x : ℚ) - 7 / 3) * ((x : ℚ) + 1) ^ 2 ≤ y ^ 3 - x := by
    have hx3 : (0 : ℚ) < (x : ℚ) ^ 3 := by positivity
    have key : (x : ℚ) ^ 3 * (((x : ℚ) - 7 / 3) * ((x : ℚ) + 1) ^ 2) ≤ (x : ℚ) ^ 3 * (y ^ 3 - x) := by
      have e1 : (x : ℚ) ^ 3 * (y ^ 3 - x) = ((x : ℚ) * y) ^ 3 - (x : ℚ) ^ 4 := by ring
      rw [e1]
      nlinarith [pow_pos (show (0 : ℚ) < x by linarith) 5, pow_pos (show (0 : ℚ) < x by linarith) 3,
        pow_pos (show (0 : ℚ) < x by linarith) 2]
    exact le_of_mul_le_mul_left key hx3
  have : (x : ℚ) / 3 - 7 / 9 ≤ (∑ k ∈ range (T x), H x k) / ((x : ℚ) + 1) := by
    rw [le_div_iff₀ hS]
    nlinarith
  linarith

/-- The sum in the proof of part (d): `x/3 - 7/9 ≤ (1/S) Σ_{k<T} H(k) ≤ x/3 + 7/3` for `x ≥ 2`
(the paper: `Σ_{k<T} H(k) = Sx/3 + O(S)`). -/
theorem sum_H_div_bounds {x : ℕ} (hx : 2 ≤ x) :
    (x : ℚ) / 3 - 7 / 9 ≤ (∑ k ∈ range (T x), H x k) / (x + 1) ∧
      (∑ k ∈ range (T x), H x k) / (x + 1) ≤ (x : ℚ) / 3 + 7 / 3 := by
  have h1 := E_ge x
  have h2 := E_le hx
  rw [E_eq] at h1 h2
  constructor <;> linarith

/-! ## The payoff `Π` -/

/-- If the value `v ≤ x` makes the bid `b` (`v < H(b)`), then `v c(b) ≤ S`. -/
theorem v_mul_c_le {x v b : ℕ} (hv : v ≤ x) (hb : (v : ℚ) < H x b) : (v : ℚ) * c x b ≤ x + 1 := by
  rcases lt_trichotomy b (T x) with hbT | hbT | hbT
  · have h := prop_i_upper x hbT
    have hlt : (v : ℤ) < ⌈H x b⌉ := Int.lt_ceil.mpr (by exact_mod_cast hb)
    have hle : (v : ℚ) ≤ (⌈H x b⌉ : ℚ) - 1 := by
      have : (v : ℤ) ≤ ⌈H x b⌉ - 1 := by omega
      exact_mod_cast this
    nlinarith [c_nonneg x b]
  · subst hbT
    have h := prop_i_T x
    have hv' : (v : ℚ) ≤ x := by exact_mod_cast hv
    nlinarith [c_nonneg x (T x)]
  · rw [c_eq_zero_of_lt x hbT]; simp; positivity

theorem sigma_mul_bounds {x v b : ℕ} (hv : v ≤ x) :
    sigma x v b * ((v : ℚ) ^ 2 - (x + 1)) ≤ sigma x v b * (v * Hm x b) ∧
      sigma x v b * (v * Hm x b) ≤ sigma x v b * (v * (v + 1)) := by
  rcases (sigma_nonneg x v b).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · obtain ⟨h1, h2⟩ := sigma_pos_imp hpos
    have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
    have hvc := v_mul_c_le hv h2
    have hHm : Hm x b = H x b - c x b := by rw [c_eq]; ring
    constructor
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      rw [hHm]
      nlinarith
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      nlinarith

theorem sum_sq_range (x : ℕ) :
    ∑ v ∈ range (x + 1), (v : ℚ) ^ 2 = (x : ℚ) * (x + 1) * (2 * x + 1) / 6 := by
  induction x with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_mul_succ_range (x : ℕ) :
    ∑ v ∈ range (x + 1), (v : ℚ) * (v + 1) = (x : ℚ) * (x + 1) * (x + 2) / 3 := by
  induction x with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The bound on the probability `p(v) = Σ_b σ(v)(b) · win x b` that a bidder with value
`1 ≤ v ≤ x` wins, in the proof of part (d): `v/S - 1/v ≤ p(v) ≤ (v + 1)/S`, so that
`|p(v) - v/S| ≤ 1/S + 1/v`. -/
theorem win_value_bounds {x v : ℕ} (hv1 : 1 ≤ v) (hv : v ≤ x) :
    (v : ℚ) / (x + 1) - 1 / v ≤ ∑ b ∈ range (x + 1), sigma x v b * win x b ∧
      ∑ b ∈ range (x + 1), sigma x v b * win x b ≤ ((v : ℚ) + 1) / (x + 1) := by
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have hv0 : (0 : ℚ) < v := by exact_mod_cast hv1
  have hp : ∑ b ∈ range (x + 1), sigma x v b * win x b =
      (∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b)) / (v * ((x : ℚ) + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [win_eq]
    field_simp
  have hlow : ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) ^ 2 - (x + 1)) ≤
      ∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b) :=
    Finset.sum_le_sum (fun b _ => (sigma_mul_bounds (b := b) hv).1)
  have hup : ∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b) ≤
      ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) * (v + 1)) :=
    Finset.sum_le_sum (fun b _ => (sigma_mul_bounds (b := b) hv).2)
  rw [← Finset.sum_mul, sum_sigma_eq_one hv, one_mul] at hlow hup
  rw [hp]
  have hvS : (0 : ℚ) < v * ((x : ℚ) + 1) := by positivity
  constructor
  · rw [le_div_iff₀ hvS]
    have e : ((v : ℚ) / (x + 1) - 1 / v) * (v * ((x : ℚ) + 1)) = (v : ℚ) ^ 2 - (x + 1) := by
      field_simp
    rw [e]; exact hlow
  · rw [div_le_iff₀ hvS]
    have e : ((v : ℚ) + 1) / (x + 1) * (v * ((x : ℚ) + 1)) = (v : ℚ) * (v + 1) := by
      field_simp
    rw [e]; exact hup

/-- `Π = (1/S²) Σ_v Σ_b σ(v)(b) v H(b - 1) - E`. -/
theorem Pi_eq (x : ℕ) :
    Pi x = (∑ v ∈ range (x + 1), ∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b)) /
      ((x : ℚ) + 1) ^ 2 - E x := by
  have hS : (x : ℚ) + 1 ≠ 0 := by positivity
  unfold Pi E
  simp_rw [payoff_eq]
  have h : ∀ v ∈ range (x + 1), ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) * (Hm x b / (x + 1)) - b) =
      (∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b)) / ((x : ℚ) + 1) -
        ∑ b ∈ range (x + 1), sigma x v b * b := by
    intro v _
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_div]
  field_simp

/-- The bounds on `Π + E` used in part (d): `x/3 - 7/6 ≤ Π + E ≤ x/3 + 1/3`. -/
theorem Pi_add_E_bounds (x : ℕ) :
    (x : ℚ) / 3 - 7 / 6 ≤ Pi x + E x ∧ Pi x + E x ≤ (x : ℚ) / 3 + 1 / 3 := by
  set Q := ∑ v ∈ range (x + 1), ∑ b ∈ range (x + 1), sigma x v b * (v * Hm x b) with hQ
  have hPE : Pi x + E x = Q / ((x : ℚ) + 1) ^ 2 := by rw [Pi_eq]; ring
  have hlow : ∑ v ∈ range (x + 1), ((v : ℚ) ^ 2 - (x + 1)) ≤ Q := by
    apply Finset.sum_le_sum
    intro v hv
    have hv' : v ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have h := fun b => (sigma_mul_bounds (x := x) (b := b) hv').1
    calc ((v : ℚ) ^ 2 - (x + 1)) = ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) ^ 2 - (x + 1)) := by
          rw [← Finset.sum_mul, sum_sigma_eq_one hv', one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun b _ => h b)
  have hup : Q ≤ ∑ v ∈ range (x + 1), (v : ℚ) * (v + 1) := by
    apply Finset.sum_le_sum
    intro v hv
    have hv' : v ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have h := fun b => (sigma_mul_bounds (x := x) (b := b) hv').2
    calc _ ≤ ∑ b ∈ range (x + 1), sigma x v b * ((v : ℚ) * (v + 1)) :=
          Finset.sum_le_sum (fun b _ => h b)
      _ = _ := by rw [← Finset.sum_mul, sum_sigma_eq_one hv', one_mul]
  rw [Finset.sum_sub_distrib, sum_sq_range] at hlow
  rw [sum_mul_succ_range] at hup
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  push_cast at hlow
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have hS2 : (0 : ℚ) < ((x : ℚ) + 1) ^ 2 := by positivity
  rw [hPE]
  constructor
  · rw [le_div_iff₀ hS2]; nlinarith
  · rw [div_le_iff₀ hS2]; nlinarith

/-! ## The payoff of the value `x` -/

/-- Every bid made by the value `x` gives it the payoff `x H(T - 1)/S - T`. -/
theorem payoff_top_term {x b : ℕ} (hx : 1 ≤ x) :
    sigma x x b * ((x : ℚ) * (Hm x b / (x + 1)) - b) =
      sigma x x b * ((x : ℚ) * (Hm x (T x) / (x + 1)) - T x) := by
  rcases (sigma_nonneg x x b).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · obtain ⟨h1, h2⟩ := sigma_pos_imp hpos
    congr 1
    rcases lt_trichotomy b (T x) with hbT | hbT | hbT
    · -- `b = T - 1` and `x c(b) = S`
      have hHb := H_lt_of_lt_T hbT
      have hbT1 : b + 1 = T x := by
        by_contra hne
        have hb1 : b + 1 < T x := by omega
        have hc1 := one_lt_c x hb1
        have hH1 := H_lt_of_lt_T hb1
        rw [c_succ] at hc1
        linarith
      have hfl : ⌊H x b⌋ = (x : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hce : ⌈H x b⌉ = (x : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hlo := prop_i_lower x hbT
      have hup := prop_i_upper x hbT
      rw [hfl] at hlo
      rw [hce] at hup
      push_cast at hlo hup
      have hxc : (x : ℚ) * c x b = x + 1 := by linarith
      rw [← hbT1, Hm_succ]
      have hHm : Hm x b = H x b - c x b := by rw [c_eq]; ring
      rw [hHm]
      have hS : (x : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      push_cast
      nlinarith
    · rw [hbT]
    · exfalso
      rw [Hm_eq_of_lt x hbT] at h1
      have : (x : ℚ) + 1 < x + 1 := h1
      linarith

/-- The payoff of a bidder with the value `x` is `x H(T - 1)/S - T`. -/
theorem payoff_top {x : ℕ} (hx : 1 ≤ x) :
    payoff x x = (x : ℚ) * (Hm x (T x) / (x + 1)) - T x := by
  rw [payoff_eq]
  rw [Finset.sum_congr rfl (fun b _ => payoff_top_term (b := b) hx)]
  rw [← Finset.sum_mul, sum_sigma_eq_one le_rfl, one_mul]

/-- Theorem `mx:thm:cont`(d), last part: the payoff of a bidder with the value `x` lies between
`x - T - 1` and `x - T`. -/
theorem payoff_top_bounds {x : ℕ} (hx : 1 ≤ x) :
    (x : ℚ) - T x - 1 ≤ payoff x x ∧ payoff x x < (x : ℚ) - T x := by
  rw [payoff_top hx]
  have hy := Hm_T_lower x
  have hlt := Hm_lt_S_of_le_T x (le_refl (T x))
  have hS : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  have hx' : (1 : ℚ) ≤ x := by exact_mod_cast hx
  constructor
  · have : (x : ℚ) - 1 ≤ (x : ℚ) * (Hm x (T x) / (x + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; nlinarith
    linarith
  · have : (x : ℚ) * (Hm x (T x) / (x + 1)) < x := by
      rw [mul_div_assoc', div_lt_iff₀ hS]; nlinarith
    linarith

end Auctions.BenchModel
