import KuhnLean.VonNeumann.SecondPure
import KuhnLean.VonNeumann.Closed

/-!
# Finite von Neumann poker, Theorem 8 (`thm:second2`): the second player's best guarantee

The note is `poker_notes/1_von_neumann_poker/main.tex`. With `c = n - 1/2`, `D = (b+1)(b+4)`,
`C_n = (b+2)(2n-1)/D`, `C₀ = ⌊2n/(b+2)⌋ + 1` and, for a whole number `C`,
`g_n(C) = D(C - C_n)²/4 - dist(c - (b+2)C/2, ℤ)² - b dist(C/2, ℤ)²`, Theorem 8 says:

> For every real `b > 0` and every `n ≥ 2`,
> `n(n-1)V₂(n) = min(bc²/D + μ₂(n), b⌊C₀²/4⌋)`, `μ₂(n) = min(g_n(⌊C_n⌋), g_n(⌈C_n⌉))`,
> so that for `n > 2 + b/2` randomisation is worth
> `min(μ₂(n) + M_n/D, b⌊C₀²/4⌋ - (bc² - M_n)/D)` to the second player, summed over the deals.
> If `b` is a whole number, then
> `μ₂(n) = min((D/4) dist(C_n, 2ℤ+1)² - b'/4, (D/4) dist(C_n, 2ℤ)² - 1/4)`,
> with `b' = b` for odd and `b' = b+1` for even `b`; `μ₂(n) + M_n/D` depends only on `n` modulo
> `L`; and for `n > 2 + b/2` the worth equals this periodic value if and only if
> `b⌊C₀²/4⌋ ≥ bc²/D + μ₂(n)`.

`KuhnLean/VonNeumann/SecondPure.lean` proves the first formula (`VonNeumann.theorem8`, with
`theorem5_pure` for `V₂`). This file proves the rest, with Theorem 7 (`Closed.closed_formula`) for
the parts with `M_n`:

* `worth2_closed`: the worth for `n > 2 + b/2`, for every bet `b > 0`;
* `distEven`, `distOdd`: `dist(x, 2ℤ)` and `dist(x, 2ℤ+1)` (`isLeast_distEven`,
  `isLeast_distOdd`); `mu2_whole`: the formula for `μ₂(n)` for a whole-number bet;
* `mu2_add_M_mod`: `μ₂(n) + M_n/D` depends only on `n mod L`;
* `worth2_eq_iff`: the criterion for the worth to equal `μ₂(n) + M_n/D`;
* `theorem8_full`: the theorem as one statement, over `ℝ`, with the value read off any
  equilibrium (Theorem 2).

Here `n(n-1)V₂(n)` is the least of `bestReply n b γ` over the second player's pure strategies `γ`
(`VonNeumann.pureValues`), and `n(n-1)V(n)` the least value of `U_n` on `[0, n]` or, over `ℝ`,
the payoff of any equilibrium; `M_n` is the least element of `Closed.closedSet n b`, the numbers
`h_t` and `v_p` of the note.
-/

namespace KNGaps.VNFiniteSecond2

open VonNeumann Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ### `μ₂(n)` is the least value of `g_n` over the integers -/

/-- `μ₂(n)` is the least value of `g_n` at the whole numbers (the proof of Theorem 8). -/
theorem isLeast_mu2 {b : K} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (Set.range fun z : ℤ => gn n b z) (mu2 n b) := by
  refine ⟨?_, ?_⟩
  · rcases min_choice (gn n b ⌊Cn n b⌋₊) (gn n b ⌈Cn n b⌉₊) with h | h
    · exact ⟨(⌊Cn n b⌋₊ : ℤ), by simp only [Int.cast_natCast]; rw [mu2, h]⟩
    · exact ⟨(⌈Cn n b⌉₊ : ℤ), by simp only [Int.cast_natCast]; rw [mu2, h]⟩
  · rintro _ ⟨z, rfl⟩
    exact mu2_le hb hn z

/-! ### The worth to the second player, with `M_n` -/

/-- **Theorem 8, the worth** (`thm:second2`, first display and the sentence after it): for every
bet `b > 0` and every `n > 2 + b/2`, with `V = n(n-1)V(n)` the least value of `U_n` on `[0, n]`,
`W = n(n-1)V₂(n)` the least of `bestReply` over the second player's pure strategies and `M_n` the
least of the numbers `h_t`, `v_p`, randomisation is worth
`W - V = min(μ₂(n) + M_n/D, b⌊C₀²/4⌋ - (bc² - M_n)/D)` to the second player. -/
theorem worth2_closed {b : K} (hb : 0 < b) {n : ℕ} (hn : 2 + b / 2 < (n : K)) {M V W : K}
    (hM : IsLeast (Closed.closedSet n b) M) (hV : IsLeast (Un n b '' Set.Icc 0 n) V)
    (hW : IsLeast (pureValues n b) W) :
    W - V = min (mu2 n b + M / ((b + 1) * (b + 4)))
      (b * ((C0 n b ^ 2 / 4 : ℕ) : K) - (b * ((n : K) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) := by
  have hn2 : 2 ≤ n := by
    have : (2 : K) < n := by linarith
    exact_mod_cast this.le
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  obtain ⟨M', hM', hV'⟩ := Closed.closed_formula hb hn
  rw [hM.unique hM'] at *
  rw [hV.unique hV']
  have hW' := (isLeast_pureValues_iff hb (by omega)).1 hW
  rw [hW'.unique (theorem8 hb hn2), ← min_sub_sub_right]
  congr 1
  unfold baseTerm
  field_simp
  ring

/-! ### Distances to the even and to the odd numbers -/

/-- `dist(x, 2ℤ) = 2 dist(x/2, ℤ)`. -/
def distEven (x : K) : K := 2 * distZ (x / 2)

/-- `dist(x, 2ℤ+1) = 2 dist((x-1)/2, ℤ)`. -/
def distOdd (x : K) : K := 2 * distZ ((x - 1) / 2)

lemma abs_two_mul (y z : K) : |y - 2 * z| = 2 * |y / 2 - z| := by
  rw [show y - 2 * z = 2 * (y / 2 - z) by ring, abs_mul, abs_two]

/-- `distEven x` is the distance from `x` to the even numbers. -/
theorem isLeast_distEven (x : K) :
    IsLeast {y : K | ∃ k : ℤ, y = |x - 2 * k|} (distEven x) := by
  refine ⟨⟨round (x / 2), by rw [abs_two_mul]; rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [abs_two_mul]
  unfold distEven
  linarith [distZ_le (x / 2) k]

/-- `distOdd x` is the distance from `x` to the odd numbers. -/
theorem isLeast_distOdd (x : K) :
    IsLeast {y : K | ∃ k : ℤ, y = |x - (2 * k + 1)|} (distOdd x) := by
  have e : ∀ k : ℤ, |x - (2 * k + 1)| = 2 * |(x - 1) / 2 - k| := fun k => by
    rw [show x - (2 * k + 1) = (x - 1) - 2 * k by ring, abs_two_mul]
  refine ⟨⟨round ((x - 1) / 2), by rw [e]; rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [e]
  unfold distOdd
  linarith [distZ_le ((x - 1) / 2) k]

lemma distEven_nonneg (x : K) : 0 ≤ distEven x := by
  unfold distEven; linarith [distZ_nonneg (x / 2)]

lemma distOdd_nonneg (x : K) : 0 ≤ distOdd x := by
  unfold distOdd; linarith [distZ_nonneg ((x - 1) / 2)]

/-! ### `g_n` at the even and at the odd numbers, for a whole-number bet -/

/-- `b' = b` for odd and `b' = b + 1` for even `b`. -/
def bPrime (b : ℕ) : ℕ := if b % 2 = 1 then b else b + 1

lemma distZ_int (m : ℤ) : distZ (m : K) = 0 := by
  rw [distZ_eq_of_near (m := m) (by simp)]; simp

lemma distZ_int_sub_half (m : ℤ) : distZ ((m : K) - 1 / 2) = 1 / 2 := by
  rw [distZ_eq_of_near (m := m) (by
    rw [show (m : K) - 1 / 2 - m = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)])]
  rw [show (m : K) - 1 / 2 - m = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]

lemma distZ_int_add_half (m : ℤ) : distZ ((m : K) + 1 / 2) = 1 / 2 := by
  rw [distZ_eq_of_near (m := m) (by
    rw [show (m : K) + 1 / 2 - m = 1 / 2 by ring, abs_of_pos (by norm_num)])]
  rw [show (m : K) + 1 / 2 - m = 1 / 2 by ring, abs_of_pos (by norm_num)]

/-- At an even number `2k`, `g_n(2k) = D(2k - C_n)²/4 - 1/4`. -/
lemma gn_even (b n : ℕ) (k : ℤ) :
    gn n (b : K) ((2 * k : ℤ) : K) =
      ((b : K) + 1) * (b + 4) * (((2 * k : ℤ) : K) - Cn n (b : K)) ^ 2 / 4 - 1 / 4 := by
  have e1 : (n : K) - 1 / 2 - ((b : K) + 2) * ((2 * k : ℤ) : K) / 2 =
      ((n - (b + 2) * k : ℤ) : K) - 1 / 2 := by push_cast; ring
  have e2 : ((2 * k : ℤ) : K) / 2 = (k : K) := by push_cast; ring
  unfold gn
  rw [e1, e2, distZ_int_sub_half, distZ_int]
  ring

/-- At an odd number `2k+1`, `g_n(2k+1) = D(2k+1 - C_n)²/4 - b'/4`. -/
lemma gn_odd (b n : ℕ) (k : ℤ) :
    gn n (b : K) ((2 * k + 1 : ℤ) : K) =
      ((b : K) + 1) * (b + 4) * (((2 * k + 1 : ℤ) : K) - Cn n (b : K)) ^ 2 / 4 -
        (bPrime b : K) / 4 := by
  have e2 : ((2 * k + 1 : ℤ) : K) / 2 = (k : K) + 1 / 2 := by push_cast; ring
  unfold gn
  rw [e2, distZ_int_add_half]
  obtain ⟨a, rfl | rfl⟩ : ∃ a, b = 2 * a ∨ b = 2 * a + 1 := ⟨b / 2, by omega⟩
  · have e1 : (n : K) - 1 / 2 - (((2 * a : ℕ) : K) + 2) * ((2 * k + 1 : ℤ) : K) / 2 =
        ((n - (a + 1) * (2 * k + 1) : ℤ) : K) - 1 / 2 := by push_cast; ring
    have hb' : bPrime (2 * a) = 2 * a + 1 := by unfold bPrime; split_ifs <;> omega
    rw [e1, distZ_int_sub_half, hb']
    push_cast; ring
  · have e1 : (n : K) - 1 / 2 - (((2 * a + 1 : ℕ) : K) + 2) * ((2 * k + 1 : ℤ) : K) / 2 =
        ((n - (2 * a + 3) * k - a - 2 : ℤ) : K) := by push_cast; ring
    have hb' : bPrime (2 * a + 1) = 2 * a + 1 := by unfold bPrime; split_ifs <;> omega
    rw [e1, distZ_int, hb']
    push_cast; ring

/-- **Theorem 8, `μ₂` for a whole-number bet**: for a whole-number bet `b ≥ 1` and every `n ≥ 1`,
`μ₂(n) = min((D/4) dist(C_n, 2ℤ+1)² - b'/4, (D/4) dist(C_n, 2ℤ)² - 1/4)`. -/
theorem mu2_whole {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    mu2 n (b : K) =
      min (((b : K) + 1) * (b + 4) / 4 * distOdd (Cn n (b : K)) ^ 2 - (bPrime b : K) / 4)
        (((b : K) + 1) * (b + 4) / 4 * distEven (Cn n (b : K)) ^ 2 - 1 / 4) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hD : (0 : K) ≤ ((b : K) + 1) * (b + 4) / 4 := by positivity
  set x := Cn n (b : K) with hx
  set O := ((b : K) + 1) * (b + 4) / 4 * distOdd x ^ 2 - (bPrime b : K) / 4 with hO
  set E := ((b : K) + 1) * (b + 4) / 4 * distEven x ^ 2 - 1 / 4 with hE
  suffices key : IsLeast (Set.range fun z : ℤ => gn n (b : K) z) (min O E) from
    (isLeast_mu2 hb' hn).unique key
  refine ⟨?_, ?_⟩
  · -- the least value is attained at an even or an odd number
    rcases le_total O E with h | h
    · rw [min_eq_left h]
      refine ⟨2 * round ((x - 1) / 2) + 1, ?_⟩
      simp only
      rw [gn_odd]
      have : (((2 * round ((x - 1) / 2) + 1 : ℤ) : K) - x) ^ 2 = distOdd x ^ 2 := by
        unfold distOdd distZ
        rw [← sq_abs, show ((2 * round ((x - 1) / 2) + 1 : ℤ) : K) - x =
          -((x - 1) - 2 * (round ((x - 1) / 2) : K)) by push_cast; ring, abs_neg, abs_two_mul]
      rw [this]; ring
    · rw [min_eq_right h]
      refine ⟨2 * round (x / 2), ?_⟩
      simp only
      rw [gn_even]
      have : (((2 * round (x / 2) : ℤ) : K) - x) ^ 2 = distEven x ^ 2 := by
        unfold distEven distZ
        rw [← sq_abs, show ((2 * round (x / 2) : ℤ) : K) - x =
          -(x - 2 * (round (x / 2) : K)) by push_cast; ring, abs_neg, abs_two_mul]
      rw [this]; ring
  · -- every whole number gives at least the least value
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' z
    · simp only
      rw [gn_even, ← hx]
      have h1 := (isLeast_distEven x).2 ⟨k, rfl⟩
      have h2 := distEven_nonneg x
      have h3 : distEven x ^ 2 ≤ (((2 * k : ℤ) : K) - x) ^ 2 := by
        rw [← sq_abs (((2 * k : ℤ) : K) - x), abs_sub_comm]
        push_cast
        exact pow_le_pow_left₀ h2 h1 2
      refine (min_le_right _ _).trans ?_
      rw [hE]
      nlinarith [mul_le_mul_of_nonneg_left h3 hD]
    · simp only
      rw [gn_odd, ← hx]
      have h1 := (isLeast_distOdd x).2 ⟨k, rfl⟩
      have h2 := distOdd_nonneg x
      have h3 : distOdd x ^ 2 ≤ (((2 * k + 1 : ℤ) : K) - x) ^ 2 := by
        rw [← sq_abs (((2 * k + 1 : ℤ) : K) - x), abs_sub_comm]
        push_cast
        exact pow_le_pow_left₀ h2 h1 2
      refine (min_le_left _ _).trans ?_
      rw [hO]
      nlinarith [mul_le_mul_of_nonneg_left h3 hD]

/-! ### `μ₂(n) + M_n/D` depends only on `n mod L` -/

lemma mu2_period {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    mu2 (n + j * kappaPeriod b) (b : K) = mu2 n (b : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have h := isLeast_mu2 hb' (n := n + j * kappaPeriod b) (by omega)
  rw [range_gn_period_int] at h
  exact h.unique (isLeast_mu2 hb' hn)

lemma mu2_add_M_shift {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {M M' : K}
    (hM : IsLeast (Closed.closedSet n (b : K)) M)
    (hM' : IsLeast (Closed.closedSet (n + j * kappaPeriod b) (b : K)) M') :
    mu2 (n + j * kappaPeriod b) (b : K) + M' / ((b + 1) * (b + 4)) =
      mu2 n (b : K) + M / ((b + 1) * (b + 4)) := by
  rw [mul_comm j, Closed.closedSet_shift_mul hb] at hM'
  rw [mul_comm j, ← mu2_period hb hn j, mul_comm j, hM'.unique hM]

/-- **Theorem 8, periodicity**: for a whole-number bet `b ≥ 1`, `μ₂(n) + M_n/D` depends only on
`n mod L`. -/
theorem mu2_add_M_mod {b : ℕ} (hb : 1 ≤ b) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hmod : n ≡ n' [MOD kappaPeriod b]) {M M' : K}
    (hM : IsLeast (Closed.closedSet n (b : K)) M)
    (hM' : IsLeast (Closed.closedSet n' (b : K)) M') :
    mu2 n (b : K) + M / ((b + 1) * (b + 4)) = mu2 n' (b : K) + M' / ((b + 1) * (b + 4)) := by
  rcases le_total n n' with h | h
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' h).1 hmod
    have e : n' = n + j * kappaPeriod b := by rw [mul_comm]; omega
    subst e
    exact (mu2_add_M_shift hb hn j hM hM').symm
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' h).1 hmod.symm
    have e : n = n' + j * kappaPeriod b := by rw [mul_comm]; omega
    subst e
    exact mu2_add_M_shift hb hn' j hM' hM

/-! ### When the worth is the periodic value -/

/-- **Theorem 8, the criterion**: for `n > 2 + b/2`, randomisation is worth `μ₂(n) + M_n/D` to
the second player if and only if `b⌊C₀²/4⌋ ≥ bc²/D + μ₂(n)` (`baseTerm n b = bc²/D`). -/
theorem worth2_eq_iff {b : K} (hb : 0 < b) {n : ℕ} (hn : 2 + b / 2 < (n : K)) {M V W : K}
    (hM : IsLeast (Closed.closedSet n b) M) (hV : IsLeast (Un n b '' Set.Icc 0 n) V)
    (hW : IsLeast (pureValues n b) W) :
    W - V = mu2 n b + M / ((b + 1) * (b + 4)) ↔
      baseTerm n b + mu2 n b ≤ b * ((C0 n b ^ 2 / 4 : ℕ) : K) := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  rw [worth2_closed hb hn hM hV hW, min_eq_left_iff]
  have e : b * ((C0 n b ^ 2 / 4 : ℕ) : K) - (b * ((n : K) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) =
      b * ((C0 n b ^ 2 / 4 : ℕ) : K) - baseTerm n b + M / ((b + 1) * (b + 4)) := by
    unfold baseTerm; field_simp; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-! ### Theorem 8 as one statement -/

/-- Every equilibrium pays the first player the least value of `U_n` on `[0, n]` (Theorem 2). -/
lemma isLeast_payoff {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) {β γ : ℕ → ℝ}
    (h : IsEquilibrium n b β γ) : IsLeast (Un n b '' Set.Icc 0 n) (payoff n b β γ) := by
  obtain ⟨C₀, -, hmin, -, hval, -⟩ := theorem2 hb hn
  rw [hval β γ h]; exact hmin

/-- **Theorem 8** (`thm:second2`), as stated in the note, over `ℝ`. `pureValues n b` are the
amounts to which the second player holds the first with pure strategies, so their least
element is `n(n-1)V₂(n)`; `payoff n b β γ` at an equilibrium is `n(n-1)V(n)` (Theorem 2); `M_n`
is the least of `Closed.closedSet n b`; `baseTerm n b = bc²/D`; `C0 n b = ⌊2n/(b+2)⌋ + 1`.

* every real `b > 0`, `n ≥ 2`: `n(n-1)V₂(n) = min(bc²/D + μ₂(n), b⌊C₀²/4⌋)`, and for
  `n > 2 + b/2`, `M_n` exists and the worth `n(n-1)(V₂(n) - V(n))` is
  `min(μ₂(n) + M_n/D, b⌊C₀²/4⌋ - (bc² - M_n)/D)`;
* whole-number `b ≥ 1`: the formula for `μ₂(n)` by the distances to `2ℤ+1` and `2ℤ`;
  `μ₂(n) + M_n/D` depends only on `n mod L`; and for `n > 2 + b/2` the worth equals
  `μ₂(n) + M_n/D` if and only if `b⌊C₀²/4⌋ ≥ bc²/D + μ₂(n)`. -/
theorem theorem8_full :
    (∀ b : ℝ, 0 < b → ∀ n : ℕ, 2 ≤ n →
      IsLeast (pureValues n b) (min (baseTerm n b + mu2 n b) (b * ((C0 n b ^ 2 / 4 : ℕ) : ℝ))) ∧
      (2 + b / 2 < (n : ℝ) → ∃ M, IsLeast (Closed.closedSet n b) M ∧
        ∀ β γ : ℕ → ℝ, IsEquilibrium n b β γ → ∀ W, IsLeast (pureValues n b) W →
          W - payoff n b β γ = min (mu2 n b + M / ((b + 1) * (b + 4)))
            (b * ((C0 n b ^ 2 / 4 : ℕ) : ℝ) -
              (b * ((n : ℝ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))))) ∧
    (∀ b : ℕ, 1 ≤ b →
      (∀ n : ℕ, 2 ≤ n → mu2 n (b : ℝ) =
        min (((b : ℝ) + 1) * (b + 4) / 4 * distOdd (Cn n (b : ℝ)) ^ 2 - (bPrime b : ℝ) / 4)
          (((b : ℝ) + 1) * (b + 4) / 4 * distEven (Cn n (b : ℝ)) ^ 2 - 1 / 4)) ∧
      (∀ n n' : ℕ, 2 ≤ n → 2 ≤ n' → n ≡ n' [MOD kappaPeriod b] → ∀ M M' : ℝ,
        IsLeast (Closed.closedSet n (b : ℝ)) M → IsLeast (Closed.closedSet n' (b : ℝ)) M' →
        mu2 n (b : ℝ) + M / ((b + 1) * (b + 4)) = mu2 n' (b : ℝ) + M' / ((b + 1) * (b + 4))) ∧
      (∀ n : ℕ, 2 + (b : ℝ) / 2 < n → ∀ M : ℝ, IsLeast (Closed.closedSet n (b : ℝ)) M →
        ∀ β γ : ℕ → ℝ, IsEquilibrium n (b : ℝ) β γ → ∀ W, IsLeast (pureValues n (b : ℝ)) W →
          (W - payoff n (b : ℝ) β γ = mu2 n (b : ℝ) + M / ((b + 1) * (b + 4)) ↔
            baseTerm n (b : ℝ) + mu2 n (b : ℝ) ≤ b * ((C0 n (b : ℝ) ^ 2 / 4 : ℕ) : ℝ)))) := by
  refine ⟨fun b hb n hn => ⟨?_, fun hbig => ?_⟩, fun b hb => ⟨fun n hn => mu2_whole hb (by omega),
    fun n n' hn hn' hmod M M' hM hM' => mu2_add_M_mod hb (by omega) (by omega) hmod hM hM',
    fun n hbig M hM β γ he W hW => ?_⟩⟩
  · exact (isLeast_pureValues_iff hb (by omega)).2 (theorem8 hb hn)
  · obtain ⟨M, hM, -⟩ := Closed.closed_formula hb hbig
    exact ⟨M, hM, fun β γ he W hW => worth2_closed hb hbig hM (isLeast_payoff hb hn he) hW⟩
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) < n := by linarith [(by positivity : (0 : ℝ) ≤ (b : ℝ) / 2)]
      exact_mod_cast this.le
    exact worth2_eq_iff hb' hbig hM (isLeast_payoff hb' hn2 he) hW

end KNGaps.VNFiniteSecond2
