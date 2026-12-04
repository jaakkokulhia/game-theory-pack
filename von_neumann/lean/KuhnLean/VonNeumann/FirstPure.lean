import KuhnLean.VonNeumann.Defs

/-!
# Theorem 9: the first player's best pure guarantee and `n*(b)`

Theorem 9 (`thm:first1`) of the note, stated for the best guarantee of a two-block strategy
`(p, t)` (bet with the cards `1, …, p` and `n-t+1, …, n`). The guarantee `twoBlockGuarantee` is
the formula of Lemma 9 (`lem:guarantee`); the bridge `n(n-1)V₁(n) = max_{p,t} G` (Lemmas 8 and 9)
is provided elsewhere and enters here as a hypothesis.
-/

namespace VonNeumann.FirstPure

set_option linter.unusedSectionVars false

open Finset

section generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `min_{0 ≤ u ≤ T} (A u² - B u)` over whole numbers `u`. -/
def quadMin (A B : K) (T : ℕ) : K :=
  (range (T + 1)).inf' (by simp) fun u => A * (u : K) ^ 2 - B * u

/-- The guarantee of the two-block strategy `(p, t)`, summed over the deals (Lemma 9). -/
def twoBlockGuarantee (n : ℕ) (b : K) (p t : ℕ) : K :=
  let σ : K := b * t - (b + 2) * p
  if 0 ≤ σ then
    p * (2 * n - 1 - p) - (b + 2) * p * t + quadMin (b + 1) (σ + 1) t
  else
    p * (2 * n - 1 - p) - b * t ^ 2 + σ * (n - p) + quadMin (b + 1) (-(σ + 1)) p

/-- The admissible two-block strategies: `p + t ≤ n`. -/
def twoBlocks (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun x => x.1 + x.2 ≤ n

lemma twoBlocks_nonempty (n : ℕ) : (twoBlocks n).Nonempty :=
  ⟨(0, 0), by simp [twoBlocks]⟩

/-- The best guarantee of a two-block strategy, `max_{p+t ≤ n} G(n, b, p, t)`. -/
def bestTwoBlock (n : ℕ) (b : K) : K :=
  (twoBlocks n).sup' (twoBlocks_nonempty n) fun x => twoBlockGuarantee n b x.1 x.2

end generic

section bounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma quadMin_le (A B : K) {T u : ℕ} (hu : u ≤ T) : quadMin A B T ≤ A * (u : K) ^ 2 - B * u :=
  inf'_le _ (by simpa [Nat.lt_succ_iff] using hu)

lemma le_quadMin {A B c : K} {T : ℕ} (h : ∀ u ≤ T, c ≤ A * (u : K) ^ 2 - B * u) :
    c ≤ quadMin A B T :=
  le_inf' _ _ fun u hu => h u (by simpa [Nat.lt_succ_iff] using hu)

lemma quadMin_nonpos (A B : K) (T : ℕ) : quadMin A B T ≤ 0 := by
  simpa using quadMin_le A B (Nat.zero_le T)

/-- With `σ ≥ 0`, the guarantee is at most what the strategy wins against the reply that calls
with the `t` highest cards. -/
lemma guarantee_le_of_sigma_nonneg {n p t : ℕ} {b : K} (hσ : 0 ≤ b * t - (b + 2) * p) :
    twoBlockGuarantee n b p t ≤ p * (2 * n - 1 - p) - (b + 2) * p * t := by
  simp only [twoBlockGuarantee, hσ, ↓reduceIte]
  linarith [quadMin_nonpos (b + 1) (b * t - (b + 2) * p + 1) t]

/-- With `0 ≤ σ ≤ b`, the guarantee is exactly `p(2n-1-p) - (b+2)pt` (Lemma 11). -/
lemma guarantee_eq_of_sigma_le {n p t : ℕ} {b : K} (hb : 0 ≤ b) (hσ : 0 ≤ b * t - (b + 2) * p)
    (hσb : b * t - (b + 2) * p ≤ b) :
    twoBlockGuarantee n b p t = p * (2 * n - 1 - p) - (b + 2) * p * t := by
  simp only [twoBlockGuarantee, hσ, ↓reduceIte]
  have : quadMin (b + 1) (b * t - (b + 2) * p + 1) t = 0 := by
    refine le_antisymm (quadMin_nonpos _ _ _) (le_quadMin fun u _ => ?_)
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · have hu' : (1 : K) ≤ u := by exact_mod_cast hu
      nlinarith [mul_nonneg (by positivity : (0 : K) ≤ u)
        (mul_nonneg (by linarith : (0 : K) ≤ b + 1) (by linarith : (0 : K) ≤ u - 1))]
  rw [this, add_zero]

/-- With `σ < 0`, the guarantee is at most the value of `E` at `K = n - p + v`. -/
lemma guarantee_le_of_sigma_neg {n p t v : ℕ} {b : K} (hσ : b * t - (b + 2) * p < 0)
    (hv : v ≤ p) :
    twoBlockGuarantee n b p t ≤ p * (2 * n - 1 - p) - b * t ^ 2 + (b * t - (b + 2) * p) * (n - p)
      + ((b + 1) * (v : K) ^ 2 + (b * t - (b + 2) * p + 1) * v) := by
  simp only [twoBlockGuarantee, not_le.2 hσ, ↓reduceIte]
  have := quadMin_le (b + 1) (-(b * t - (b + 2) * p + 1)) hv
  linarith

end bounds

section negative

/-- The bound for the strategies with `σ ≤ -1` in the proof of Theorem 8 (`thm:worth1`), for every
bet `b > 0`: `4D` times the guarantee is at most `b((2n-1)² - E²)` whenever
`E² ≤ 4(b+2)n - (b+2)(b+4)`. With `E = 2e₀ ≤ L` this gives `G ≤ Λ_n` for `n ≥ N₋`. -/
theorem guarantee_le_of_sigma_le_neg_one {n p t : ℕ} {b E : ℚ} (hb : 0 < b) (hpt : p + t ≤ n)
    (hσ : b * t - (b + 2) * p ≤ -1) (hE : E ^ 2 ≤ 4 * (b + 2) * n - (b + 2) * (b + 4)) :
    4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b p t ≤ b * ((2 * n - 1) ^ 2 - E ^ 2) := by
  set s : ℚ := (b + 2) * p - b * t with hs
  have hs1 : 1 ≤ s := by linarith
  have ht0 : (0 : ℚ) ≤ t := by positivity
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hptq : (p : ℚ) + t ≤ n := by exact_mod_cast hpt
  have hsp : s ≤ (b + 2) * p := by nlinarith
  set x : ℚ := (s - 1) / (2 * (b + 1)) with hx
  have hb1 : (0 : ℚ) < 2 * (b + 1) := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hb1.le
  set v : ℕ := ⌊x + 1 / 2⌋₊ with hv
  have hv1 : (v : ℚ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hv2 : x + 1 / 2 < v + 1 := Nat.lt_floor_add_one _
  have hxv1 : 2 * (b + 1) * v ≤ s - 1 + (b + 1) := by
    have : 2 * (b + 1) * x = s - 1 := by rw [hx]; field_simp
    nlinarith
  have hxv2 : s - 1 - (b + 1) < 2 * (b + 1) * v := by
    have : 2 * (b + 1) * x = s - 1 := by rw [hx]; field_simp
    nlinarith
  have hvp : v ≤ p := by
    have : (v : ℚ) < p + 1 := by
      have : x + 1 / 2 < p + 1 := by
        rw [hx, div_add' _ _ _ hb1.ne', div_lt_iff₀ hb1]; nlinarith
      linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hG := guarantee_le_of_sigma_neg (n := n) (lt_of_le_of_lt hσ (by norm_num)) hvp
  have h2 : 4 * (b + 1) * ((b + 1) * (v : ℚ) ^ 2 - (s - 1) * v) ≤ (b + 1) ^ 2 - (s - 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ s - 1 + (b + 1) - 2 * (b + 1) * v)
      (by linarith : (0 : ℚ) ≤ 2 * (b + 1) * v - (s - 1 - (b + 1)))]
  have h3 : 0 ≤ (s - 1) * ((b + 2) * n - s) := mul_nonneg (by linarith) (by nlinarith)
  have hD : (0 : ℚ) ≤ 4 * ((b + 1) * (b + 4)) := by positivity
  have hG' : twoBlockGuarantee n b p t ≤ p * (2 * n - 1 - p) - b * t ^ 2 - s * (n - p)
      + ((b + 1) * (v : ℚ) ^ 2 - (s - 1) * v) := by
    have e1 : b * t - (b + 2) * p = -s := by rw [hs]; ring
    rw [e1] at hG; linarith
  nlinarith [mul_le_mul_of_nonneg_left hG' hD, mul_le_mul_of_nonneg_left h2
    (by linarith : (0 : ℚ) ≤ b + 4), mul_nonneg hb.le h3,
    mul_nonneg hb.le (sq_nonneg (2 * n - 1 - 2 * (p + (b + 2) * t) + s)),
    mul_le_mul_of_nonneg_left hE hb.le]

end negative

section core

/-- The quantity of the analysis by classes: with `N = 2n-1 = 2Ls + ε` and `p = Ps + k`,
`b²(N² - ε²) - 4Dp(bN - Dp - (b+2)σ) = 4D · classQ`. -/
def classQ (b D P s ε k σ : ℤ) : ℤ := D * k ^ 2 - b * ε * k + (b + 2) * σ * (k + P * s)

/-- The analysis by classes for odd `b = 2β + 1`, from polynomial inequalities at the extreme
points of each class. -/
lemma classQ_nonneg_odd {b β a1 s ε k σ w : ℤ} (hbβ : b = 2 * β + 1) (hβ : 2 ≤ β)
    (P1 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b a1 ((b + 1) * (b + 4) - 1) (β - i)
      (b - 2 * (β - i)))
    (P2 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b a1 ((b + 1) * (b + 4) - 1)
      (2 * β - i) (2 * b - 2 * (2 * β - i)))
    (P3 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b (a1 + 1)
      (-((b + 1) * (b + 4) - 1)) (-(1 + i)) (2 * (1 + i)))
    (P3' : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b a1
      (-((b + 1) * (b + 4) - 3)) (-(1 + i)) (2 * (1 + i)))
    (P4 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b (a1 + 1)
      (-((b + 1) * (b + 4) - 1)) (-(β + 1 + i)) (2 * (β + 1 + i) - b))
    (P4' : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) b a1
      (-((b + 1) * (b + 4) - 3)) (-(β + 1 + i)) (2 * (β + 1 + i) - b))
    (hε1 : -((b + 1) * (b + 4) - 1) ≤ ε) (hε2 : ε ≤ (b + 1) * (b + 4) - 1)
    (hs : a1 ≤ s) (hs' : s = a1 → -((b + 1) * (b + 4) - 3) ≤ ε)
    (hσ1 : 1 ≤ σ) (hσb : σ ≤ b) (hw : σ + 2 * k = b * w) (hp : 0 ≤ k + b * s) :
    0 ≤ classQ b ((b + 1) * (b + 4)) b s ε k σ := by
  set D := (b + 1) * (b + 4) with hD
  have hb : 5 ≤ b := by omega
  have hD0 : 0 < D := by positivity
  unfold classQ
  by_contra hQ
  rw [not_le] at hQ
  have hσp : 0 ≤ (b + 2) * σ * (k + b * s) := by positivity
  have hk2 : D * k ^ 2 < b * ε * k := by linarith
  rcases lt_trichotomy k 0 with hk | hk | hk
  · -- `k < 0`
    set h := -k with hh
    have hh0 : 0 < h := by omega
    have hhb : h < b := by
      have : D * h < -(b * ε) := by nlinarith
      nlinarith
    have hw0 : w ≤ 0 := by
      by_contra hw0; rw [not_le] at hw0; nlinarith
    have hw1 : -1 ≤ w := by
      by_contra hw1; rw [not_le] at hw1; nlinarith
    have hbw : 0 ≤ b := by omega
    rcases (show w = 0 ∨ w = -1 by omega) with rfl | rfl
    · have hσ' : σ = 2 * h := by omega
      rcases eq_or_lt_of_le hs with hs0 | hs0
      · have := P3' (h - 1) (by omega)
        have hε' := hs' hs0.symm
        subst hs0
        rw [show (1 + (h - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
        unfold classQ at this
        nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + (D - 3)))]
      · have := P3 (h - 1) (by omega)
        rw [show (1 + (h - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
        unfold classQ at this
        nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + (D - 1))),
          mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ))
            (mul_nonneg hbw (by omega : 0 ≤ s - (a1 + 1)))]
    · have hσ' : σ = 2 * h - b := by omega
      rcases eq_or_lt_of_le hs with hs0 | hs0
      · have := P4' (h - β - 1) (by omega)
        have hε' := hs' hs0.symm
        subst hs0
        rw [show (β + 1 + (h - β - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
        unfold classQ at this
        nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + (D - 3)))]
      · have := P4 (h - β - 1) (by omega)
        rw [show (β + 1 + (h - β - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
        unfold classQ at this
        nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + (D - 1))),
          mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ))
            (mul_nonneg hbw (by omega : 0 ≤ s - (a1 + 1)))]
  · subst hk; simp at hk2
  · have hkb : k < b := by
      have : D * k < b * ε := by nlinarith
      nlinarith
    have hw0 : 1 ≤ w := by
      by_contra hw0; rw [not_le] at hw0; nlinarith
    have hw1 : w ≤ 2 := by
      by_contra hw1; rw [not_le] at hw1; nlinarith
    have hbw : 0 ≤ b := by omega
    have hsa : 0 ≤ s - a1 := by omega
    rcases (show w = 1 ∨ w = 2 by omega) with rfl | rfl
    · have hσ' : σ = b - 2 * k := by omega
      have := P1 (β - k) (by omega)
      rw [show β - (β - k) = k by ring, ← hσ'] at this
      unfold classQ at this
      nlinarith [mul_nonneg hbw (mul_nonneg hk.le (by linarith : 0 ≤ D - 1 - ε)),
        mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ)) (mul_nonneg hbw hsa)]
    · have hσ' : σ = 2 * b - 2 * k := by omega
      have := P2 (2 * β - k) (by omega)
      rw [show 2 * β - (2 * β - k) = k by ring, ← hσ'] at this
      unfold classQ at this
      nlinarith [mul_nonneg hbw (mul_nonneg hk.le (by linarith : 0 ≤ D - 1 - ε)),
        mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ)) (mul_nonneg hbw hsa)]

/-- The analysis by classes for even `b = 2β ≥ 6`. -/
lemma classQ_nonneg_even {b β s ε k σ w : ℤ} (hbβ : b = 2 * β) (hβ : 3 ≤ β)
    (E1 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) β β ((2 * β + 1) * (β + 2))
      (β - 1 - i) (b - 2 * (β - 1 - i)))
    (E2 : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) β (β + 1)
      (-((2 * β + 1) * (β + 2))) (-(1 + i)) (2 * (1 + i)))
    (E2' : ∀ i : ℤ, 0 ≤ i → 0 ≤ classQ b ((b + 1) * (b + 4)) β β
      (-(2 * β ^ 2 + 4 * β + 3)) (-(1 + i)) (2 * (1 + i)))
    (hε1 : -((2 * β + 1) * (β + 2)) ≤ ε) (hε2 : ε ≤ (2 * β + 1) * (β + 2))
    (hs : β ≤ s) (hs' : s = β → -(2 * β ^ 2 + 4 * β + 3) ≤ ε)
    (hσ1 : 1 ≤ σ) (hσb : σ ≤ b) (hw : σ + 2 * k = b * w) (hp : 0 ≤ k + β * s) :
    0 ≤ classQ b ((b + 1) * (b + 4)) β s ε k σ := by
  set D := (b + 1) * (b + 4) with hD
  set L := (2 * β + 1) * (β + 2) with hL
  have hDL : D = 2 * L := by rw [hD, hL, hbβ]; ring
  have hb : 6 ≤ b := by omega
  have hD0 : 0 < D := by positivity
  have hbw : 0 ≤ b := by omega
  unfold classQ
  by_contra hQ
  rw [not_le] at hQ
  have hσp : 0 ≤ (b + 2) * σ * (k + β * s) := by positivity
  have hk2 : D * k ^ 2 < b * ε * k := by linarith
  rcases lt_trichotomy k 0 with hk | hk | hk
  · set h := -k with hh
    have hh0 : 0 < h := by omega
    have hhb : h < β := by
      have : D * h < -(b * ε) := by nlinarith
      nlinarith
    have hw0 : w = 0 := by
      have h1 : w ≤ 0 := by by_contra hw0; rw [not_le] at hw0; nlinarith
      have h2 : 0 ≤ w := by by_contra hw1; rw [not_le] at hw1; nlinarith
      omega
    subst hw0
    have hσ' : σ = 2 * h := by omega
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · have := E2' (h - 1) (by omega)
      have hε' := hs' hs0.symm
      subst hs0
      rw [show (1 + (h - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
      unfold classQ at this
      nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + (2 * β ^ 2 + 4 * β + 3)))]
    · have := E2 (h - 1) (by omega)
      rw [show (1 + (h - 1)) = h by ring, show -h = k by omega, ← hσ'] at this
      unfold classQ at this
      nlinarith [mul_nonneg hbw (mul_nonneg hh0.le (by linarith : 0 ≤ ε + L)),
        mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ))
          (mul_nonneg (by omega : 0 ≤ β) (by omega : 0 ≤ s - (β + 1)))]
  · subst hk; simp at hk2
  · have hkb : k < β := by
      have : D * k < b * ε := by nlinarith
      nlinarith
    have hw0 : w = 1 := by
      have h1 : 1 ≤ w := by by_contra hw0; rw [not_le] at hw0; nlinarith
      have h2 : w ≤ 1 := by by_contra hw1; rw [not_le] at hw1; nlinarith
      omega
    subst hw0
    have hσ' : σ = b - 2 * k := by omega
    have := E1 (β - 1 - k) (by omega)
    rw [show β - 1 - (β - 1 - k) = k by ring, ← hσ'] at this
    unfold classQ at this
    nlinarith [mul_nonneg hbw (mul_nonneg hk.le (by linarith : 0 ≤ L - ε)),
      mul_nonneg (mul_nonneg (by omega : 0 ≤ b + 2) (by omega : 0 ≤ σ))
        (mul_nonneg (by omega : 0 ≤ β) (by omega : 0 ≤ s - β))]

/-- The polynomial inequalities for `b = 4q + 1 ≥ 5`. -/
lemma classQ_nonneg_odd1 {q : ℕ} {s ε k σ w : ℤ} (hq : 1 ≤ q)
    (hε1 : -((4 * q + 2) * (4 * q + 5) - 1) ≤ ε) (hε2 : ε ≤ (4 * q + 2) * (4 * q + 5) - 1)
    (hs : 4 * q ^ 2 + 5 * q ≤ s) (hs' : s = 4 * q ^ 2 + 5 * q → -((4 * q + 2) * (4 * q + 5) - 3) ≤
        ε)
    (hσ1 : 1 ≤ σ) (hσb : σ ≤ 4 * q + 1) (hw : σ + 2 * k = (4 * q + 1) * w)
    (hp : 0 ≤ k + (4 * q + 1) * s) :
    0 ≤ classQ (4 * q + 1) ((4 * q + 2) * (4 * q + 5)) (4 * q + 1) s ε k σ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have key := classQ_nonneg_odd (b := 4 * ((r + 1 : ℕ) : ℤ) + 1) (β := 2 * ((r + 1 : ℕ) : ℤ))
    (a1 := 4 * ((r + 1 : ℕ) : ℤ) ^ 2 + 5 * ((r + 1 : ℕ) : ℤ)) (s := s) (ε := ε) (k := k) (σ := σ)
    (w := w) (by ring) (by push_cast; omega)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (by linarith) (by linarith) hs hs' hσ1 hσb hw hp
  convert key using 2 ; ring

/-- The polynomial inequalities for `b = 4q + 3 ≥ 7`. -/
lemma classQ_nonneg_odd3 {q : ℕ} {s ε k σ w : ℤ} (hq : 1 ≤ q)
    (hε1 : -((4 * q + 4) * (4 * q + 7) - 1) ≤ ε) (hε2 : ε ≤ (4 * q + 4) * (4 * q + 7) - 1)
    (hs : 4 * q ^ 2 + 9 * q + 3 ≤ s)
    (hs' : s = 4 * q ^ 2 + 9 * q + 3 → -((4 * q + 4) * (4 * q + 7) - 3) ≤ ε)
    (hσ1 : 1 ≤ σ) (hσb : σ ≤ 4 * q + 3) (hw : σ + 2 * k = (4 * q + 3) * w)
    (hp : 0 ≤ k + (4 * q + 3) * s) :
    0 ≤ classQ (4 * q + 3) ((4 * q + 4) * (4 * q + 7)) (4 * q + 3) s ε k σ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have key := classQ_nonneg_odd (b := 4 * ((r + 1 : ℕ) : ℤ) + 3) (β := 2 * ((r + 1 : ℕ) : ℤ) + 1)
    (a1 := 4 * ((r + 1 : ℕ) : ℤ) ^ 2 + 9 * ((r + 1 : ℕ) : ℤ) + 3) (s := s) (ε := ε) (k := k)
    (σ := σ) (w := w) (by ring) (by push_cast; omega)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (by linarith) (by linarith) hs hs' hσ1 hσb hw hp
  convert key using 2 ; ring

/-- The polynomial inequalities for even `b = 2β ≥ 6`. -/
lemma classQ_nonneg_even' {β : ℕ} {s ε k σ w : ℤ} (hβ : 3 ≤ β)
    (hε1 : -((2 * β + 1) * (β + 2)) ≤ ε) (hε2 : ε ≤ (2 * β + 1) * (β + 2))
    (hs : β ≤ s) (hs' : s = β → -(2 * β ^ 2 + 4 * β + 3) ≤ ε)
    (hσ1 : 1 ≤ σ) (hσb : σ ≤ 2 * β) (hw : σ + 2 * k = 2 * β * w) (hp : 0 ≤ k + β * s) :
    0 ≤ classQ (2 * β) ((2 * β + 1) * (2 * β + 4)) β s ε k σ := by
  obtain ⟨r, rfl⟩ : ∃ r, β = r + 3 := ⟨β - 3, by omega⟩
  exact classQ_nonneg_even (β := ((r + 3 : ℕ) : ℤ)) rfl (by push_cast; omega)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi; unfold classQ; push_cast; ring_nf; positivity)
    hε1 hε2 hs hs' hσ1 hσb hw hp

end core

/-- `2 e₀ = dist(2n-1, 2L ℤ)` for a whole-number bet `b`, `L = (b+1)(b+4)/gcd(b,2)`. -/
def twiceE0 (n b : ℕ) : ℕ :=
  let L := (b + 1) * (b + 4) / Nat.gcd b 2
  let r := (2 * n - 1) % (2 * L)
  min r (2 * L - r)

/-- `Λ_n = (b/D)(c² - e₀²)`, `c = n - 1/2`, `D = (b+1)(b+4)`, for a whole-number bet. -/
def lambdaN (n b : ℕ) : ℚ :=
  (b : ℚ) * (((2 * n - 1 : ℕ) : ℚ) ^ 2 - (twiceE0 n b : ℚ) ^ 2) / (4 * ((b + 1) * (b + 4)))

/-- `n*(b)` of Theorem 9(a). -/
def nStar (b : ℕ) : ℕ :=
  if b ≤ 2 then 2 else if b = 3 then 99 else if b = 4 then 14
  else if b % 2 = 0 then (b ^ 3 + 4 * b ^ 2 - 4) / 4
  else (2 * (b * (b + 3) / 4) - 3) * ((b + 1) * (b + 4)) / 2 + 2


section whole


lemma nStar_odd1 {q : ℕ} (hq : 1 ≤ q) :
    (nStar (4 * q + 1) : ℤ) = (2 * ((4 * q + 1) * (q + 1)) - 3) * ((2 * q + 1) *
      (4 * q + 5)) + 2 := by
  have h1 : (4 * q + 1) * (4 * q + 1 + 3) / 4 = (4 * q + 1) * (q + 1) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have h2 : (2 * ((4 * q + 1) * (q + 1)) - 3) * ((4 * q + 1 + 1) * (4 * q + 1 + 4)) / 2
      = (2 * ((4 * q + 1) * (q + 1)) - 3) * ((2 * q + 1) * (4 * q + 5)) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have h3 : 3 ≤ 2 * ((4 * q + 1) * (q + 1)) := by nlinarith
  unfold nStar
  simp only [show ¬ 4 * q + 1 ≤ 2 by omega, show 4 * q + 1 ≠ 3 by omega,
    show 4 * q + 1 ≠ 4 by omega, show (4 * q + 1) % 2 ≠ 0 by omega, ↓reduceIte, h1, h2]
  push_cast [Nat.cast_sub h3]; ring

lemma nStar_odd3 {q : ℕ} (hq : 1 ≤ q) :
    (nStar (4 * q + 3) : ℤ) = (2 * (4 * q ^ 2 + 9 * q + 4) - 3) * (2 * (q + 1) *
      (4 * q + 7)) + 2 := by
  have h1 : (4 * q + 3) * (4 * q + 3 + 3) / 4 = 4 * q ^ 2 + 9 * q + 4 :=
    Nat.div_eq_of_lt_le (by ring_nf; omega) (by ring_nf; omega)
  have h2 : (2 * (4 * q ^ 2 + 9 * q + 4) - 3) * ((4 * q + 3 + 1) * (4 * q + 3 + 4)) / 2
      = (2 * (4 * q ^ 2 + 9 * q + 4) - 3) * (2 * (q + 1) * (4 * q + 7)) :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have h3 : 3 ≤ 2 * (4 * q ^ 2 + 9 * q + 4) := by nlinarith
  unfold nStar
  simp only [show ¬ 4 * q + 3 ≤ 2 by omega, show 4 * q + 3 ≠ 3 by omega,
    show 4 * q + 3 ≠ 4 by omega, show (4 * q + 3) % 2 ≠ 0 by omega, ↓reduceIte, h1, h2]
  push_cast [Nat.cast_sub h3]; ring

lemma nStar_even {β : ℕ} (hβ : 3 ≤ β) :
    (nStar (2 * β) : ℤ) = 2 * β ^ 3 + 4 * β ^ 2 - 1 := by
  have h1 : ((2 * β) ^ 3 + 4 * (2 * β) ^ 2 - 4) / 4 = 2 * β ^ 3 + 4 * β ^ 2 - 1 :=
    Nat.div_eq_of_lt_le (by ring_nf; omega) (by ring_nf; omega)
  have h3 : 1 ≤ 2 * β ^ 3 + 4 * β ^ 2 := by nlinarith
  unfold nStar
  simp only [show ¬ 2 * β ≤ 2 by omega, show 2 * β ≠ 3 by omega,
    show 2 * β ≠ 4 by omega, show (2 * β) % 2 = 0 by omega, ↓reduceIte, h1]
  push_cast [Nat.cast_sub h3]; ring

/-- From `classQ ≥ 0` to the bound on what the strategy wins against the reply that calls with its
`t` highest cards. -/
lemma bound_of_classQ {b D P L s ε N p t : ℤ} (hPL : b * L = D * P) (hN : N = 2 * L * s + ε)
    (hQ : 0 ≤ classQ b D P s ε (p - P * s) (b * t - (b + 2) * p)) (hD : D = (b + 1) * (b + 4))
    (hb : 0 ≤ b) :
    4 * D * (b * (p * (N - p) - (b + 2) * p * t)) ≤ b ^ 2 * (N ^ 2 - ε ^ 2) := by
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have e : b ^ 2 * (N ^ 2 - ε ^ 2) - 4 * D * (b * (p * (N - p) - (b + 2) * p * t))
      = 4 * D * classQ b D P s ε (p - P * s) (b * t - (b + 2) * p)
        + (4 * D * P * s ^ 2 - 8 * D * p * s + 4 * L * b * s ^ 2 + 4 * b * ε * s)
          * (b * L - D * P) := by
    unfold classQ; subst hN hD; ring
  rw [hPL, sub_self, mul_zero, add_zero] at e
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * D) hQ]

/-- Reduction of `σ ≥ 0` to the classes `1 ≤ σ ≤ b` and the multiples of `z₀` (`σ = 0`). -/
lemma classQ_of_strategy {b D P L s ε c p t : ℤ} (hb : 1 ≤ b) (hD : D = (b + 1) * (b + 4))
    (hp0 : 0 ≤ p) (h2P : 2 * P = b * c) (hDL : D * c = 2 * L) (hc : c = 1 ∨ (c = 2 ∧ Odd b))
    (hε1 : -L ≤ ε) (hε2 : ε ≤ L) (hσ0 : 0 ≤ b * t - (b + 2) * p)
    (fam : ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ b → σ + 2 * k = b * w → 0 ≤ k + P * s →
      0 ≤ classQ b D P s ε k σ) :
    0 ≤ classQ b D P s ε (p - P * s) (b * t - (b + 2) * p) := by
  have hD0 : 0 < D := by rw [hD]; positivity
  have hw : (b * t - (b + 2) * p) + 2 * (p - P * s) = b * (t - p - c * s) := by
    linear_combination (-s) * h2P
  rcases eq_or_lt_of_le hσ0 with h0 | h1
  · rw [← h0]
    set k := p - P * s
    set w := t - p - c * s
    have h2k : 2 * k = b * w := by rw [← h0] at hw; linarith
    obtain ⟨x, hx⟩ : ∃ x, D * w = 2 * L * x := by
      rcases hc with rfl | ⟨rfl, hodd⟩
      · exact ⟨w, by rw [← hDL]; ring⟩
      · have : Even (b * w) := ⟨k, by linarith⟩
        rcases Int.even_mul.mp this with he | ⟨x, hx⟩
        · exact absurd he (Int.not_even_iff_odd.mpr hodd)
        · exact ⟨x, by rw [hx]; linear_combination x * hDL⟩
    have hL0 : 0 ≤ L := by linarith
    have key : 4 * D * classQ b D P s ε k 0 = b ^ 2 * ((ε - 2 * L * x) ^ 2 - ε ^ 2) := by
      unfold classQ
      have : 2 * D * k = b * (2 * L * x) := by rw [← hx]; linear_combination D * h2k
      linear_combination (2 * D * k + b * (2 * L * x) - 2 * b * ε) * this
    have : 0 ≤ (ε - 2 * L * x) ^ 2 - ε ^ 2 := by
      have e : (ε - 2 * L * x) ^ 2 - ε ^ 2 = 4 * L * x * (L * x - ε) := by ring
      rw [e]
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · have : L * x ≤ -L := by nlinarith
        nlinarith
      · simp
      · have : L ≤ L * x := by nlinarith
        nlinarith
    have : 0 ≤ 4 * D * classQ b D P s ε k 0 := by rw [key]; positivity
    nlinarith
  · set σ := b * t - (b + 2) * p
    have hb0 : 0 < b := by omega
    set qq := (σ - 1) / b
    set σ' := (σ - 1) % b + 1
    have hσ : σ = σ' + b * qq := by
      have := Int.emod_add_mul_ediv (σ - 1) b; simp only [σ', qq]; linarith
    have hr0 : 0 ≤ (σ - 1) % b := Int.emod_nonneg _ hb0.ne'
    have hr1 : (σ - 1) % b < b := Int.emod_lt_of_pos _ hb0
    have hqq : 0 ≤ qq := Int.ediv_nonneg (by omega) hb0.le
    have := fam (p - P * s) σ' (t - p - c * s - qq) (by omega) (by omega)
      (by rw [hσ] at hw; linear_combination hw) (by linarith)
    unfold classQ at this ⊢
    rw [hσ]
    nlinarith [mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ b + 2) (mul_nonneg hb0.le hqq)) hp0]

/-- `ε` is odd when `2n - 1 = 2Ls + ε`, so it differs from `±L` for even `L`. -/
lemma eps_ne_of_even {n L M s ε : ℤ} (hLM : L = 2 * M) (hN : 2 * n - 1 = 2 * L * s + ε) :
    ε ≠ L ∧ ε ≠ -L := by
  have : 2 * n - 1 = 4 * (M * s) + ε := by rw [hN, hLM]; ring
  generalize M * s = Y at this
  subst hLM
  constructor <;> intro h <;> subst h <;> omega

lemma fam_odd1 {q : ℕ} (hq : 1 ≤ q) {n s ε : ℤ} (hn : (nStar (4 * q + 1) : ℤ) ≤ n)
    (hN : 2 * n - 1 = 2 * ((4 * q + 2) * (4 * q + 5)) * s + ε)
    (hε1 : -((4 * q + 2) * (4 * q + 5)) ≤ ε) (hε2 : ε ≤ (4 * q + 2) * (4 * q + 5)) :
    ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ 4 * q + 1 → σ + 2 * k = (4 * q + 1) * w →
      0 ≤ k + (4 * q + 1) * s →
      0 ≤ classQ (4 * q + 1) ((4 * q + 2) * (4 * q + 5)) (4 * q + 1) s ε k σ := by
  intro k σ w hσ1 hσb hw hp
  rw [nStar_odd1 hq] at hn
  have hne := eps_ne_of_even (M := (2 * q + 1) * (4 * q + 5)) (by ring) hN
  have hL : (0 : ℤ) ≤ (4 * q + 2) * (4 * q + 5) := by positivity
  have hs : 4 * (q : ℤ) ^ 2 + 5 * q ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s ≤ 4 * (q : ℤ) ^ 2 + 5 * q - 1) hL]
  refine classQ_nonneg_odd1 hq (by omega) (by omega) hs (fun hs0 => ?_) hσ1 hσb hw hp
  subst hs0
  nlinarith

lemma fam_odd3 {q : ℕ} (hq : 1 ≤ q) {n s ε : ℤ} (hn : (nStar (4 * q + 3) : ℤ) ≤ n)
    (hN : 2 * n - 1 = 2 * ((4 * q + 4) * (4 * q + 7)) * s + ε)
    (hε1 : -((4 * q + 4) * (4 * q + 7)) ≤ ε) (hε2 : ε ≤ (4 * q + 4) * (4 * q + 7)) :
    ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ 4 * q + 3 → σ + 2 * k = (4 * q + 3) * w →
      0 ≤ k + (4 * q + 3) * s →
      0 ≤ classQ (4 * q + 3) ((4 * q + 4) * (4 * q + 7)) (4 * q + 3) s ε k σ := by
  intro k σ w hσ1 hσb hw hp
  rw [nStar_odd3 hq] at hn
  have hne := eps_ne_of_even (M := 2 * (q + 1) * (4 * q + 7)) (by ring) hN
  have hL : (0 : ℤ) ≤ (4 * q + 4) * (4 * q + 7) := by positivity
  have hs : 4 * (q : ℤ) ^ 2 + 9 * q + 3 ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s ≤ 4 * (q : ℤ) ^ 2 + 9 * q + 2) hL]
  refine classQ_nonneg_odd3 hq (by omega) (by omega) hs (fun hs0 => ?_) hσ1 hσb hw hp
  subst hs0
  nlinarith

lemma fam_even {β : ℕ} (hβ : 3 ≤ β) {n s ε : ℤ} (hn : (nStar (2 * β) : ℤ) ≤ n)
    (hN : 2 * n - 1 = 2 * ((2 * β + 1) * (β + 2)) * s + ε)
    (hε1 : -((2 * β + 1) * (β + 2)) ≤ ε) (hε2 : ε ≤ (2 * β + 1) * (β + 2)) :
    ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ 2 * β → σ + 2 * k = 2 * β * w → 0 ≤ k + β * s →
      0 ≤ classQ (2 * β) ((2 * β + 1) * (2 * β + 4)) β s ε k σ := by
  intro k σ w hσ1 hσb hw hp
  rw [nStar_even hβ] at hn
  have hL : (0 : ℤ) ≤ (2 * β + 1) * (β + 2) := by positivity
  have hs : (β : ℤ) ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s ≤ (β : ℤ) - 1) hL]
  refine classQ_nonneg_even' hβ hε1 hε2 hs (fun hs0 => ?_) hσ1 hσb hw hp
  subst hs0
  nlinarith

/-- The concrete bets `b = 1, 2, 3, 4` (with `L = 10, 9, 28, 20` and `P = 1, 1, 3, 2`). -/
lemma fam_small {b L P n s ε : ℤ}
    (hb : (b = 1 ∧ L = 10 ∧ P = 1 ∧ 2 ≤ n) ∨ (b = 2 ∧ L = 9 ∧ P = 1 ∧ 2 ≤ n) ∨
      (b = 3 ∧ L = 28 ∧ P = 3 ∧ 99 ≤ n) ∨ (b = 4 ∧ L = 20 ∧ P = 2 ∧ 14 ≤ n))
    (hN : 2 * n - 1 = 2 * L * s + ε) (hε1 : -L ≤ ε) (hε2 : ε ≤ L) :
    ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ b → σ + 2 * k = b * w → 0 ≤ k + P * s →
      0 ≤ classQ b ((b + 1) * (b + 4)) P s ε k σ := by
  intro k σ w hσ1 hσb hw hp
  unfold classQ
  by_contra hQ
  rw [not_le] at hQ
  have hσp : 0 ≤ (b + 2) * σ * (k + P * s) := by
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> positivity
  rcases hb with ⟨rfl, rfl, rfl, hn⟩ | ⟨rfl, rfl, rfl, hn⟩ | ⟨rfl, rfl, rfl, hn⟩ |
      ⟨rfl, rfl, rfl, hn⟩
  · have : -1 < k ∧ k < 1 := by constructor <;> nlinarith
    have : k = 0 := by omega
    subst this; nlinarith
  · have : -1 < k ∧ k < 1 := by constructor <;> nlinarith
    have : k = 0 := by omega
    subst this; nlinarith
  · have hs : 4 ≤ s := by omega
    have : -3 < k ∧ k < 3 := by constructor <;> nlinarith
    obtain ⟨h1, h2⟩ := this
    interval_cases k <;> interval_cases σ <;> omega
  · have hs : 1 ≤ s := by omega
    have hs' : s = 1 → -13 ≤ ε := by omega
    have : -2 < k ∧ k < 2 := by constructor <;> nlinarith
    obtain ⟨h1, h2⟩ := this
    interval_cases k <;> interval_cases σ <;> omega

lemma exists_decomp {L : ℤ} (hL : 0 < L) (N : ℤ) : ∃ s ε, N = 2 * L * s + ε ∧ -L ≤ ε ∧ ε ≤ L := by
  refine ⟨(N + L) / (2 * L), (N + L) % (2 * L) - L, ?_, ?_, ?_⟩
  · have := Int.emod_add_mul_ediv (N + L) (2 * L); linarith
  · have := Int.emod_nonneg (N + L) (by omega : 2 * L ≠ 0); linarith
  · have := Int.emod_lt_of_pos (N + L) (by omega : 0 < 2 * L); linarith

/-- `2e₀ = |ε|` whenever `2n - 1 = 2Ls + ε` with `|ε| ≤ L`. -/
lemma twiceE0_eq {n b : ℕ} (hn : 1 ≤ n) {L s ε : ℤ}
    (hL : (((b + 1) * (b + 4) / Nat.gcd b 2 : ℕ) : ℤ) = L) (hL0 : 0 < L)
    (hN : 2 * (n : ℤ) - 1 = 2 * L * s + ε) (h1 : -L ≤ ε) (h2 : ε ≤ L) :
    (twiceE0 n b : ℤ) = |ε| := by
  unfold twiceE0
  set Ln := (b + 1) * (b + 4) / Nat.gcd b 2
  have hLn : 0 < Ln := by omega
  have hr : (((2 * n - 1) % (2 * Ln) : ℕ) : ℤ) = (2 * (n : ℤ) - 1) % (2 * L) := by
    rw [← hL]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; rfl
  set r := (2 * n - 1) % (2 * Ln)
  have hrl : r < 2 * Ln := Nat.mod_lt _ (by omega)
  have hmin : ((min r (2 * Ln - r) : ℕ) : ℤ) = min (r : ℤ) (2 * L - r) := by
    rw [Nat.cast_min]; push_cast [Nat.cast_sub hrl.le, hL]; rfl
  rw [hmin, hr]
  have e := Int.emod_add_mul_ediv (2 * (n : ℤ) - 1) (2 * L)
  have r0 := Int.emod_nonneg (2 * (n : ℤ) - 1) (by omega : 2 * L ≠ 0)
  have r1 := Int.emod_lt_of_pos (2 * (n : ℤ) - 1) (by omega : 0 < 2 * L)
  set R := (2 * (n : ℤ) - 1) % (2 * L)
  set q := (2 * (n : ℤ) - 1) / (2 * L)
  have hd : R - ε = 2 * L * (s - q) := by linarith
  rcases lt_trichotomy (s - q) 0 with hd0 | hd0 | hd0
  · nlinarith
  · rw [hd0, mul_zero] at hd
    rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; linarith
  · have : s - q = 1 := by
      by_contra hne
      have : 2 ≤ s - q := by omega
      nlinarith
    rw [this] at hd
    rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; linarith

/-- The bound for `σ ≥ 0` in integer form, from the class analysis. -/
lemma int_bound_gen {b D L P c n p t : ℤ} (hb : 1 ≤ b) (hD : D = (b + 1) * (b + 4))
    (hL0 : 0 < L) (hp0 : 0 ≤ p) (h2P : 2 * P = b * c) (hDL : D * c = 2 * L)
    (hc : c = 1 ∨ (c = 2 ∧ Odd b)) (hσ0 : 0 ≤ b * t - (b + 2) * p) {E : ℤ}
    (hE : ∀ s ε, 2 * n - 1 = 2 * L * s + ε → -L ≤ ε → ε ≤ L → E = |ε|)
    (fam : ∀ s ε, 2 * n - 1 = 2 * L * s + ε → -L ≤ ε → ε ≤ L →
      ∀ k σ w : ℤ, 1 ≤ σ → σ ≤ b → σ + 2 * k = b * w → 0 ≤ k + P * s →
        0 ≤ classQ b D P s ε k σ) :
    4 * D * (b * (p * ((2 * n - 1) - p) - (b + 2) * p * t)) ≤
      b ^ 2 * ((2 * n - 1) ^ 2 - E ^ 2) := by
  obtain ⟨s, ε, hN, h1, h2⟩ := exists_decomp hL0 (2 * n - 1)
  have hPL : b * L = D * P := by
    have : 2 * (b * L) = 2 * (D * P) := by linear_combination -b * hDL - D * h2P
    linarith
  rw [hE s ε hN h1 h2, sq_abs]
  exact bound_of_classQ hPL hN (classQ_of_strategy hb hD hp0 h2P hDL hc h1 h2 hσ0
    (fam s ε hN h1 h2)) hD (by omega)

/-- The bound for the strategies with `σ ≥ 0`, for a whole-number bet and `n ≥ n*(b)`, in integer
form: `4D · b · (p(N - p) - (b+2)pt) ≤ b²(N² - (2e₀)²)` with `N = 2n - 1`. -/
theorem int_bound_sigma_nonneg {b n p t : ℕ} (hb : 1 ≤ b) (hn : nStar b ≤ n)
    (hσ : 0 ≤ (b : ℤ) * t - (b + 2) * p) :
    4 * ((b + 1) * (b + 4)) * (b * (p * ((2 * n - 1) - p) - (b + 2) * p * t)) ≤
      (b : ℤ) ^ 2 * ((2 * n - 1) ^ 2 - (twiceE0 n b : ℤ) ^ 2) := by
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hn' : (nStar b : ℤ) ≤ n := by exact_mod_cast hn
  rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | rfl | rfl | hb5
  · have h2 : (2 : ℤ) ≤ n := by simpa [nStar] using hn'
    exact int_bound_gen (L := 10) (P := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num) hp0
      (by norm_num) (by norm_num) (Or.inr ⟨rfl, by decide⟩) (by exact_mod_cast hσ)
      (fun s ε hN h1 h2' => twiceE0_eq (by omega) (by decide) (by norm_num) (by exact_mod_cast hN)
        h1 h2')
      (fun s ε hN h1 h2' => fam_small (Or.inl ⟨rfl, rfl, rfl, h2⟩) hN h1 h2')
  · have h2 : (2 : ℤ) ≤ n := by simpa [nStar] using hn'
    exact int_bound_gen (L := 9) (P := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) hp0
      (by norm_num) (by norm_num) (Or.inl rfl) (by exact_mod_cast hσ)
      (fun s ε hN h1 h2' => twiceE0_eq (by omega) (by decide) (by norm_num) (by exact_mod_cast hN)
        h1 h2')
      (fun s ε hN h1 h2' => fam_small (Or.inr (Or.inl ⟨rfl, rfl, rfl, h2⟩)) hN h1 h2')
  · have h2 : (99 : ℤ) ≤ n := by simpa [nStar] using hn'
    exact int_bound_gen (L := 28) (P := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num) hp0
      (by norm_num) (by norm_num) (Or.inr ⟨rfl, by decide⟩) (by exact_mod_cast hσ)
      (fun s ε hN h1 h2' => twiceE0_eq (by omega) (by decide) (by norm_num) (by exact_mod_cast hN)
        h1 h2')
      (fun s ε hN h1 h2' => fam_small (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, h2⟩))) hN h1 h2')
  · have h2 : (14 : ℤ) ≤ n := by simpa [nStar] using hn'
    exact int_bound_gen (L := 20) (P := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) hp0
      (by norm_num) (by norm_num) (Or.inl rfl) (by exact_mod_cast hσ)
      (fun s ε hN h1 h2' => twiceE0_eq (by omega) (by decide) (by norm_num) (by exact_mod_cast hN)
        h1 h2')
      (fun s ε hN h1 h2' => fam_small (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h2⟩))) hN h1 h2')
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, b = 2 * m ∨ b = 2 * m + 1 := ⟨b / 2, by omega⟩
    · -- even `b = 2β ≥ 6`
      have hm : 3 ≤ m := by omega
      have hn1 : (1 : ℤ) ≤ n := by
        have := nStar_even hm; nlinarith
      have hLn : (((2 * m + 1) * (2 * m + 4) / Nat.gcd (2 * m) 2 : ℕ) : ℤ)
          = (2 * m + 1) * (m + 2) := by
        rw [show Nat.gcd (2 * m) 2 = 2 by simp,
          Nat.div_eq_of_eq_mul_left (by norm_num) (show (2 * m + 1) * (2 * m + 4) =
            (2 * m + 1) * (m + 2) * 2 by ring)]
        push_cast; ring
      have key := int_bound_gen (b := 2 * (m : ℤ)) (D := (2 * m + 1) * (2 * m + 4))
        (L := (2 * m + 1) * (m + 2)) (P := m) (c := 1) (n := n) (p := p) (t := t)
        (by omega) (by ring) (by positivity) hp0 (by ring) (by ring) (Or.inl rfl)
        (by push_cast at hσ; linarith)
        (fun s ε hN h1 h2' => twiceE0_eq (b := 2 * m) (by omega) hLn (by positivity) hN h1 h2')
        (fun s ε hN h1 h2' => fam_even hm (by exact_mod_cast hn) hN h1 h2')
      push_cast
      convert key using 2
    · rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · -- `b = 4q + 1`
        have hq : 1 ≤ q := by omega
        have hn1 : (1 : ℤ) ≤ n := by
          have := nStar_odd1 hq
          rw [show 2 * (q + q) + 1 = 4 * q + 1 by ring] at hn'
          have : (0 : ℤ) ≤ (2 * ((4 * q + 1) * (q + 1)) - 3) * ((2 * q + 1) * (4 * q + 5)) :=
            mul_nonneg (by nlinarith) (by positivity)
          linarith
        have hLn : (((2 * (q + q) + 1 + 1) * (2 * (q + q) + 1 + 4) / Nat.gcd (2 * (q + q) + 1) 2
            : ℕ) : ℤ) = (4 * q + 2) * (4 * q + 5) := by
          rw [show Nat.gcd (2 * (q + q) + 1) 2 = 1 by
            rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod], Nat.div_one]
          push_cast; ring
        have key := int_bound_gen (b := 4 * (q : ℤ) + 1) (D := (4 * q + 2) * (4 * q + 5))
          (L := (4 * q + 2) * (4 * q + 5)) (P := 4 * q + 1) (c := 2) (n := n) (p := p) (t := t)
          (by omega) (by ring) (by positivity) hp0 (by ring) (by ring)
          (Or.inr ⟨rfl, ⟨2 * q, by ring⟩⟩) (by push_cast at hσ; linarith)
          (fun s ε hN h1 h2' => twiceE0_eq (b := 2 * (q + q) + 1) (by omega) hLn (by positivity)
              hN h1 h2')
          (fun s ε hN h1 h2' => fam_odd1 hq (by
            rw [show 2 * (q + q) + 1 = 4 * q + 1 by ring] at hn'; exact hn') hN h1 h2')
        push_cast
        convert key using 2 <;> ring
      · -- `b = 4q + 3`
        have hq : 1 ≤ q := by omega
        have hn1 : (1 : ℤ) ≤ n := by
          have := nStar_odd3 hq
          rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at hn'
          have : (0 : ℤ) ≤ (2 * (4 * q ^ 2 + 9 * q + 4) - 3) * (2 * (q + 1) * (4 * q + 7)) :=
            mul_nonneg (by nlinarith) (by positivity)
          linarith
        have hLn : (((2 * (2 * q + 1) + 1 + 1) * (2 * (2 * q + 1) + 1 + 4) /
            Nat.gcd (2 * (2 * q + 1) + 1) 2 : ℕ) : ℤ) = (4 * q + 4) * (4 * q + 7) := by
          rw [show Nat.gcd (2 * (2 * q + 1) + 1) 2 = 1 by
            rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod], Nat.div_one]
          push_cast; ring
        have key := int_bound_gen (b := 4 * (q : ℤ) + 3) (D := (4 * q + 4) * (4 * q + 7))
          (L := (4 * q + 4) * (4 * q + 7)) (P := 4 * q + 3) (c := 2) (n := n) (p := p) (t := t)
          (by omega) (by ring) (by positivity) hp0 (by ring) (by ring)
          (Or.inr ⟨rfl, ⟨2 * q + 1, by ring⟩⟩) (by push_cast at hσ; linarith)
          (fun s ε hN h1 h2' => twiceE0_eq (b := 2 * (2 * q + 1) + 1) (by omega) hLn
              (by positivity) hN h1 h2')
          (fun s ε hN h1 h2' => fam_odd3 hq (by
            rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at hn'; exact hn') hN h1 h2')
        push_cast
        convert key using 2 <;> ring



lemma two_le_nStar (b : ℕ) : 2 ≤ nStar b := by
  unfold nStar
  split_ifs with h1 h2 h3 h4
  · exact le_refl _
  · norm_num
  · norm_num
  · have : 125 ≤ b ^ 3 := by
      calc 125 = 5 ^ 3 := by norm_num
        _ ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  · omega

lemma lambdaN_eq {n b : ℕ} (hn : 1 ≤ n) : lambdaN n b =
    (b : ℚ) * ((2 * n - 1) ^ 2 - (twiceE0 n b : ℚ) ^ 2) / (4 * ((b + 1) * (b + 4))) := by
  unfold lambdaN; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; ring

/-- Lemma 11 / Theorem 9(a), upper half for `σ ≥ 0`: for a whole-number bet and `n ≥ n*(b)`, no
two-block strategy with `σ ≥ 0` guarantees more than `Λ_n`. -/
theorem guarantee_le_lambdaN_of_sigma_nonneg {b n p t : ℕ} (hb : 1 ≤ b) (hn : nStar b ≤ n)
    (hσ : 0 ≤ (b : ℤ) * t - (b + 2) * p) :
    twoBlockGuarantee n (b : ℚ) p t ≤ lambdaN n b := by
  have hn1 : 1 ≤ n := le_trans (by have := two_le_nStar b; omega) hn
  have h1 := guarantee_le_of_sigma_nonneg (n := n) (b := (b : ℚ)) (p := p) (t := t)
    (by exact_mod_cast hσ)
  have h2 := (Int.cast_le (R := ℚ)).2 (int_bound_sigma_nonneg hb hn hσ)
  push_cast at h2
  rw [lambdaN_eq hn1, le_div_iff₀ (by positivity)]
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  have h3 : 4 * ((b + 1) * (b + 4)) * (p * (2 * n - 1 - p) - (b + 2) * p * t) ≤
      (b : ℚ) * ((2 * n - 1) ^ 2 - (twiceE0 n b : ℚ) ^ 2) := by
    refine le_of_mul_le_mul_left ?_ hb0
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ 4 * ((b + 1) * (b + 4)))]

lemma parity_data {b : ℕ} (hb : 1 ≤ b) : ∃ P T : ℕ, 1 ≤ T ∧ b * T = (b + 2) * P ∧
    (b + 1) * (b + 4) / Nat.gcd b 2 = P + (b + 2) * T := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, b = 2 * m ∨ b = 2 * m + 1 := ⟨b / 2, by omega⟩
  · refine ⟨m, m + 1, by omega, by ring, ?_⟩
    rw [show Nat.gcd (2 * m) 2 = 2 by simp]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  · refine ⟨2 * m + 1, 2 * m + 3, by omega, by ring, ?_⟩
    rw [show Nat.gcd (2 * m + 1) 2 = 1 by rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod],
      Nat.div_one]
    ring

/-- The lower bound of Theorem 8 (`thm:worth1`): for a whole-number bet, a multiple of
`z₀ = (δ_p, δ_t)` is admissible and guarantees exactly `Λ_n`. -/
theorem exists_guarantee_eq_lambdaN {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ∃ x ∈ twoBlocks n, twoBlockGuarantee n (b : ℚ) x.1 x.2 = lambdaN n b := by
  obtain ⟨P, T, hT, hPT, hL⟩ := parity_data hb
  set L := P + (b + 2) * T
  have hL0 : (0 : ℤ) < L := by simp only [L]; push_cast; positivity
  obtain ⟨s, ε, hN, h1, h2⟩ := exists_decomp hL0 (2 * n - 1)
  have hs : 0 ≤ s := by
    by_contra h; rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_left (by omega : s ≤ -1) hL0.le]
  obtain ⟨s0, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  have hE := twiceE0_eq (b := b) hn (by rw [hL]) hL0 hN h1 h2
  have hadm : P * s0 + T * s0 ≤ n := by
    have hP : P ≤ b * T := by rw [hPT]; nlinarith
    have h2PT : 2 * (P + T) ≤ L := by simp only [L]; nlinarith
    have h' : ((P + T : ℕ) : ℤ) * 2 * s0 ≤ 2 * n := by
      rcases Nat.eq_zero_or_pos s0 with h0 | h0
      · subst h0; simp
      · have : (1 : ℤ) ≤ s0 := by exact_mod_cast h0
        have h2PT' : ((P + T : ℕ) : ℤ) * 2 ≤ L := by exact_mod_cast (by linarith : (P+T) * 2 ≤ L)
        nlinarith [mul_le_mul_of_nonneg_right h2PT' (by positivity : (0 : ℤ) ≤ s0)]
    have : ((P * s0 + T * s0 : ℕ) : ℤ) ≤ n := by push_cast at h' ⊢; linarith
    exact_mod_cast this
  refine ⟨(P * s0, T * s0), by simp [twoBlocks]; omega, ?_⟩
  have hσ : (b : ℚ) * (T * s0 : ℕ) - (b + 2) * (P * s0 : ℕ) = 0 := by
    have : ((b * T : ℕ) : ℚ) = ((b + 2) * P : ℕ) := by rw [hPT]
    push_cast at this ⊢; linear_combination (s0 : ℚ) * this
  rw [guarantee_eq_of_sigma_le (by positivity) hσ.ge (by rw [hσ]; positivity), lambdaN_eq hn,
    eq_div_iff (by positivity)]
  have hNq : (2 * n - 1 : ℚ) = 2 * L * s0 + ε := by exact_mod_cast hN
  have hEq : (twiceE0 n b : ℚ) ^ 2 = (ε : ℚ) ^ 2 := by
    have : ((twiceE0 n b : ℤ) : ℚ) = |(ε : ℚ)| := by rw [hE]; push_cast; rfl
    push_cast at this; rw [this, sq_abs]
  have hPTq : (b : ℚ) * T = (b + 2) * P := by exact_mod_cast hPT
  have hLq : (L : ℚ) = P + (b + 2) * T := by simp [L]
  rw [hEq]; push_cast
  rw [hNq, hLq]
  linear_combination (-(4 * P * b * s0 ^ 2 + 8 * P * s0 ^ 2 + 4 * T * b ^ 2 * s0 ^ 2
    + 16 * T * b * s0 ^ 2 + 16 * T * s0 ^ 2 + 4 * b * ε * s0 + 8 * ε * s0) : ℚ) * hPTq

/-- An admissible strategy with `0 ≤ σ ≤ b` whose value beats `Λ_n` makes `n` fail. -/
lemma lambdaN_lt_of_witness {b n p t : ℕ} {L s ε : ℤ} (hn : 1 ≤ n)
    (hL : (((b + 1) * (b + 4) / Nat.gcd b 2 : ℕ) : ℤ) = L) (hL0 : 0 < L)
    (hN : 2 * (n : ℤ) - 1 = 2 * L * s + ε) (h1 : -L ≤ ε) (h2 : ε ≤ L)
    (hσ0 : 0 ≤ (b : ℤ) * t - (b + 2) * p) (hσb : (b : ℤ) * t - (b + 2) * p ≤ b)
    (hadm : p + t ≤ n)
    (hgap : (b : ℤ) * ((2 * n - 1) ^ 2 - ε ^ 2) <
      4 * ((b + 1) * (b + 4)) * (p * (2 * n - 1 - p) - (b + 2) * p * t)) :
    lambdaN n b < bestTwoBlock n (b : ℚ) := by
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee n (b : ℚ) x.1 x.2)
    (show (p, t) ∈ twoBlocks n by simp [twoBlocks]; omega))
  have hE := twiceE0_eq (b := b) hn hL hL0 hN h1 h2
  have hEq : (twiceE0 n b : ℚ) ^ 2 = (ε : ℚ) ^ 2 := by
    have : ((twiceE0 n b : ℤ) : ℚ) = |(ε : ℚ)| := by rw [hE]; push_cast; rfl
    push_cast at this; rw [this, sq_abs]
  simp only
  rw [guarantee_eq_of_sigma_le (by positivity) (by exact_mod_cast hσ0) (by exact_mod_cast hσb),
    lambdaN_eq hn, div_lt_iff₀ (by positivity), hEq]
  have := (Int.cast_lt (R := ℚ)).2 hgap
  push_cast at this
  linarith

lemma gcd_two_odd (m : ℕ) : Nat.gcd (2 * m + 1) 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod]

set_option maxRecDepth 100000 in
/-- Theorem 9(a), sharpness: for `b ≥ 3` the deck size `n*(b) - 1` fails. -/
theorem lambdaN_lt_bestTwoBlock_pred {b : ℕ} (hb : 3 ≤ b) :
    lambdaN (nStar b - 1) b < bestTwoBlock (nStar b - 1) (b : ℚ) := by
  rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | hb5
  · refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee 98 ((3 : ℕ) : ℚ)
      x.1 x.2)
      (show ((10, 17) : ℕ × ℕ) ∈ twoBlocks 98 by decide))
    decide +kernel
  · refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee 13 ((4 : ℕ) : ℚ)
      x.1 x.2)
      (show ((1, 2) : ℕ × ℕ) ∈ twoBlocks 13 by decide))
    decide +kernel
  obtain ⟨m, rfl | rfl⟩ : ∃ m, b = 2 * m ∨ b = 2 * m + 1 := ⟨b / 2, by omega⟩
  · -- even `b = 2β`, `β = r + 3`
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    have hS := nStar_even (β := r + 3) (by omega)
    have h2 := two_le_nStar (2 * (r + 3))
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ ((r + 3 : ℕ) : ℤ) ^ 2 - 1 by push_cast; nlinarith)
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ ((r + 3 : ℕ) : ℤ) ^ 2 + (r + 3 : ℕ) - 1 by push_cast; nlinarith)
    have hn : ((nStar (2 * (r + 3)) - 1 : ℕ) : ℤ) = 2 * (r + 3) ^ 3 + 4 * (r + 3) ^ 2 - 2 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ nStar (2 * (r + 3)))] at hS ⊢; linarith
    have hLn : (((2 * (r + 3) + 1) * (2 * (r + 3) + 4) / Nat.gcd (2 * (r + 3)) 2 : ℕ) : ℤ)
        = (2 * (r + 3) + 1) * ((r + 3) + 2) := by
      rw [show Nat.gcd (2 * (r + 3)) 2 = 2 by simp,
        Nat.div_eq_of_eq_mul_left (by norm_num) (show (2 * (r + 3) + 1) * (2 * (r + 3) + 4) =
          (2 * (r + 3) + 1) * ((r + 3) + 2) * 2 by ring)]
      push_cast; ring
    push_cast at hp ht
    refine lambdaN_lt_of_witness (p := p) (t := t) (s := r + 3)
      (ε := -(2 * (r + 3) ^ 2 + 4 * (r + 3) + 5)) (by omega) hLn (by positivity)
      (by rw [hn]; ring) (by nlinarith) (by nlinarith) (by push_cast; rw [← hp, ← ht]; nlinarith)
      (by push_cast; rw [← hp, ← ht]; nlinarith) ?_ ?_
    · have : ((p + t : ℕ) : ℤ) ≤ ((nStar (2 * (r + 3)) - 1 : ℕ) : ℤ) := by
        rw [hn]; push_cast; rw [← hp, ← ht]; nlinarith
      exact_mod_cast this
    · rw [hn, ← hp, ← ht]; push_cast
      have e : 4 * ((2 * ((r : ℤ) + 3) + 1) * (2 * (r + 3) + 4)) * (((r + 3) ^ 2 - 1) *
          (2 * (2 * (r + 3) ^ 3 + 4 * (r + 3) ^ 2 - 2) - 1 - ((r + 3) ^ 2 - 1)) -
          (2 * (r + 3) + 2) * ((r + 3) ^ 2 - 1) * ((r + 3) ^ 2 + (r + 3) - 1)) -
          2 * (r + 3) * ((2 * (2 * (r + 3) ^ 3 + 4 * (r + 3) ^ 2 - 2) - 1) ^ 2 -
          (-(2 * (r + 3) ^ 2 + 4 * (r + 3) + 5)) ^ 2) = 32 * r ^ 2 + 272 * r + 560 := by
        ring
      nlinarith
  · rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · -- `b = 4q+1`
      rw [show 2 * (q + q) + 1 = 4 * q + 1 by ring]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have hS := nStar_odd1 (q := r + 1) (by omega)
      have h2 := two_le_nStar (4 * (r + 1) + 1)
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (4 * ((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) ^ 2 + 5 * ((r : ℤ) + 1)) - (2
            * ((r : ℤ) + 1) + 1) by
          have : (0 : ℤ) ≤ r := by positivity
          nlinarith)
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (4 * ((r : ℤ) + 1) + 3) * (4 * ((r : ℤ) + 1) ^ 2 + 5 * ((r : ℤ) + 1)) - (2
            * (((r : ℤ) + 1) + 1)) by
          have : (0 : ℤ) ≤ r := by positivity
          nlinarith)
      have hn : ((nStar (4 * (r + 1) + 1) - 1 : ℕ) : ℤ) = (2 * ((4 * ((r : ℤ) + 1) + 1) * (((r :
          ℤ) + 1) + 1)) - 3) * ((2 * ((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 5)) + 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ nStar (4 * (r + 1) + 1))] at hS ⊢; rw [hS]; ring
      have hLn : (((4 * (r + 1) + 1 + 1) * (4 * (r + 1) + 1 + 4) / Nat.gcd (4 * (r + 1) + 1) 2 :
          ℕ) : ℤ)
          = 2 * ((2 * ((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 5)) := by
        rw [show 4 * (r + 1) + 1 = 2 * (2 * (r + 1)) + 1 by ring,
          gcd_two_odd, Nat.div_one]
        push_cast; ring
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hσ : ((4 * (r + 1) + 1 : ℕ) : ℤ) * t - ((4 * (r + 1) + 1 : ℕ) + 2) * p = 1 := by
        push_cast; rw [← hp, ← ht]; ring
      refine lambdaN_lt_of_witness (p := p) (t := t) (s := 4 * ((r : ℤ) + 1) ^ 2 + 5 * ((r : ℤ) +
          1)) (ε := 1 - 2 * ((2 * ((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 5)))
        (by omega) hLn (by positivity) (by rw [hn]; ring) (by nlinarith) (by nlinarith)
        (by rw [hσ]; norm_num) (by rw [hσ]; push_cast; omega) ?_ ?_
      · have : ((p + t : ℕ) : ℤ) ≤ ((nStar (4 * (r + 1) + 1) - 1 : ℕ) : ℤ) := by
          rw [hn]; push_cast; rw [← hp, ← ht]; nlinarith
        exact_mod_cast this
      · rw [hn, ← hp, ← ht]; push_cast
        have hg : (0 : ℤ) < 64 * (r : ℤ) ^ 3 + 432 * r ^ 2 + 936 * r + 648 := by positivity
        nlinarith [hg]
    · -- `b = 4q+3`
      rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have hS := nStar_odd3 (q := r + 1) (by omega)
      have h2 := two_le_nStar (4 * (r + 1) + 3)
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (4 * ((r : ℤ) + 1) + 3) * (4 * ((r : ℤ) + 1) ^ 2 + 9 * ((r : ℤ) + 1) + 3)
            - (2 * ((r : ℤ) + 1) + 2) by
          have : (0 : ℤ) ≤ r := by positivity
          nlinarith)
      obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
        (show (0 : ℤ) ≤ (4 * ((r : ℤ) + 1) + 5) * (4 * ((r : ℤ) + 1) ^ 2 + 9 * ((r : ℤ) + 1) + 3)
            - (2 * ((r : ℤ) + 1) + 3) by
          have : (0 : ℤ) ≤ r := by positivity
          nlinarith)
      have hn : ((nStar (4 * (r + 1) + 3) - 1 : ℕ) : ℤ) = (2 * (4 * ((r : ℤ) + 1) ^ 2 + 9 * ((r :
          ℤ) + 1) + 4) - 3) * (2 * (((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 7)) + 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ nStar (4 * (r + 1) + 3))] at hS ⊢; rw [hS]; ring
      have hLn : (((4 * (r + 1) + 3 + 1) * (4 * (r + 1) + 3 + 4) / Nat.gcd (4 * (r + 1) + 3) 2 :
          ℕ) : ℤ)
          = 2 * (2 * (((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 7)) := by
        rw [show 4 * (r + 1) + 3 = 2 * (2 * (r + 1) + 1) + 1 by ring,
          gcd_two_odd, Nat.div_one]
        push_cast; ring
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hσ : ((4 * (r + 1) + 3 : ℕ) : ℤ) * t - ((4 * (r + 1) + 3 : ℕ) + 2) * p = 1 := by
        push_cast; rw [← hp, ← ht]; ring
      refine lambdaN_lt_of_witness (p := p) (t := t) (s := 4 * ((r : ℤ) + 1) ^ 2 + 9 * ((r : ℤ) +
          1) + 3) (ε := 1 - 2 * (2 * (((r : ℤ) + 1) + 1) * (4 * ((r : ℤ) + 1) + 7)))
        (by omega) hLn (by positivity) (by rw [hn]; ring) (by nlinarith) (by nlinarith)
        (by rw [hσ]; norm_num) (by rw [hσ]; push_cast; omega) ?_ ?_
      · have : ((p + t : ℕ) : ℤ) ≤ ((nStar (4 * (r + 1) + 3) - 1 : ℕ) : ℤ) := by
          rw [hn]; push_cast; rw [← hp, ← ht]; nlinarith
        exact_mod_cast this
      · rw [hn, ← hp, ← ht]; push_cast
        have hg : (0 : ℤ) < 192 * (r : ℤ) ^ 3 + 1424 * r ^ 2 + 3488 * r + 2816 := by positivity
        nlinarith [hg]

lemma twiceE0_le (n b : ℕ) : twiceE0 n b ≤ (b + 1) * (b + 4) / Nat.gcd b 2 := by
  unfold twiceE0; simp only; omega

/-- Theorem 9(a) for `n ≥ max(n*(b), N₋)`: `max_{p,t} G = Λ_n`. -/
theorem bestTwoBlock_eq_of_le {b n : ℕ} (hb : 1 ≤ b) (hn : nStar b ≤ n)
    (hN : ((b + 1) * (b + 4) / Nat.gcd b 2) ^ 2 + (b + 2) * (b + 4) ≤ 4 * (b + 2) * n) :
    bestTwoBlock n (b : ℚ) = lambdaN n b := by
  have hn1 : 1 ≤ n := le_trans (by have := two_le_nStar b; omega) hn
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => ?_
    simp only [twoBlocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    by_cases hσ : (0 : ℤ) ≤ (b : ℤ) * x.2 - (b + 2) * x.1
    · exact guarantee_le_lambdaN_of_sigma_nonneg hb hn hσ
    · rw [not_le] at hσ
      have hσ' : (b : ℚ) * x.2 - (b + 2) * x.1 ≤ -1 := by
        have : (b : ℤ) * x.2 - (b + 2) * x.1 ≤ -1 := by omega
        exact_mod_cast this
      have hE : (twiceE0 n b : ℚ) ^ 2 ≤ 4 * (b + 2) * n - (b + 2) * (b + 4) := by
        have h1 := twiceE0_le n b
        have h2 : (twiceE0 n b) ^ 2 ≤ ((b + 1) * (b + 4) / Nat.gcd b 2) ^ 2 :=
          Nat.pow_le_pow_left h1 2
        have h3 : (twiceE0 n b) ^ 2 + (b + 2) * (b + 4) ≤ 4 * (b + 2) * n := by omega
        have h4 : ((twiceE0 n b : ℕ) : ℚ) ^ 2 + (b + 2) * (b + 4) ≤ 4 * (b + 2) * n := by
          exact_mod_cast h3
        linarith
      have := guarantee_le_of_sigma_le_neg_one (by exact_mod_cast hb) hx.2 hσ' hE
      rw [lambdaN_eq hn1, le_div_iff₀ (by positivity)]
      linarith
  · obtain ⟨x, hx, hG⟩ := exists_guarantee_eq_lambdaN hb hn1
    rw [← hG]
    exact Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee n (b : ℚ) x.1 x.2) hx

/-- `N₋ ≤ n*(b)` for `b = 3` and `b ≥ 5`. -/
lemma nMinus_le {b n : ℕ} (hb : 3 ≤ b) (hb4 : b ≠ 4) (hn : nStar b ≤ n) :
    ((b + 1) * (b + 4) / Nat.gcd b 2) ^ 2 + (b + 2) * (b + 4) ≤ 4 * (b + 2) * n := by
  have hn' : (nStar b : ℤ) ≤ n := by exact_mod_cast hn
  rcases (show b = 3 ∨ 5 ≤ b by omega) with rfl | hb5
  · have : 99 ≤ n := by simpa [nStar] using hn
    norm_num; omega
  obtain ⟨m, rfl | rfl⟩ : ∃ m, b = 2 * m ∨ b = 2 * m + 1 := ⟨b / 2, by omega⟩
  · have hm : 3 ≤ m := by omega
    rw [nStar_even hm] at hn'
    rw [show Nat.gcd (2 * m) 2 = 2 by simp,
      Nat.div_eq_of_eq_mul_left (by norm_num) (show (2 * m + 1) * (2 * m + 4) =
        (2 * m + 1) * (m + 2) * 2 by ring)]
    have : (((2 * m + 1) * (m + 2)) ^ 2 + (2 * m + 2) * (2 * m + 4) : ℤ) ≤
        4 * (2 * m + 2) * n := by
      have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℤ) ≤ 4 * (2 * m + 2))]
    exact_mod_cast this
  · rw [gcd_two_odd, Nat.div_one]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq : 1 ≤ q := by omega
      rw [show 2 * (q + q) + 1 = 4 * q + 1 by ring] at hn' ⊢
      rw [nStar_odd1 hq] at hn'
      have : (((4 * q + 2) * (4 * q + 5)) ^ 2 + (4 * q + 3) * (4 * q + 5) : ℤ) ≤
          4 * (4 * q + 3) * n := by
        have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
        nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℤ) ≤ 4 * (4 * q + 3))]
      exact_mod_cast this
    · have hq : 1 ≤ q := by omega
      rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring] at hn' ⊢
      rw [nStar_odd3 hq] at hn'
      have : (((4 * q + 4) * (4 * q + 7)) ^ 2 + (4 * q + 5) * (4 * q + 7) : ℤ) ≤
          4 * (4 * q + 5) * n := by
        have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
        nlinarith [mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℤ) ≤ 4 * (4 * q + 5))]
      exact_mod_cast this

set_option maxRecDepth 100000 in
/-- The small bets below `N₋`: a check of all two-block strategies (`decide`). -/
lemma bestTwoBlock_eq_small : (∀ n, 2 ≤ n → n ≤ 9 → bestTwoBlock n ((1 : ℕ) : ℚ) = lambdaN n 1) ∧
    (∀ n, 2 ≤ n → n ≤ 6 → bestTwoBlock n ((2 : ℕ) : ℚ) = lambdaN n 2) ∧
    (∀ n, 14 ≤ n → n ≤ 18 → bestTwoBlock n ((4 : ℕ) : ℚ) = lambdaN n 4) := by
  refine ⟨fun n h1 h2 => ?_, fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩ <;>
    interval_cases n <;> decide +kernel

end whole

section theorem9


/-- The values `n*(1) = n*(2) = 2`, `n*(3) = 99`, `n*(4) = 14` of Theorem 9(a). -/
lemma nStar_small : nStar 1 = 2 ∧ nStar 2 = 2 ∧ nStar 3 = 99 ∧ nStar 4 = 14 := by decide

/-- `n*(b) = (b³ + 4b² - 4)/4` for even `b ≥ 6`. -/
lemma nStar_even_formula {b : ℕ} (hb : 6 ≤ b) (he : Even b) :
    4 * (nStar b : ℤ) = b ^ 3 + 4 * b ^ 2 - 4 := by
  obtain ⟨m, rfl⟩ := he
  rw [show m + m = 2 * m by ring, nStar_even (by omega)]; push_cast; ring

/-- `n*(b) = (⌊b(b+3)/4⌋ - 3/2)(b+1)(b+4) + 2` for odd `b ≥ 5`, that is
`(b+1)(b+4)(b²+3b-6)/4 + 2` if `b ≡ 1` and `(b+1)(b+4)(b²+3b-8)/4 + 2` if `b ≡ 3 (mod 4)`. -/
lemma nStar_odd_formula {b : ℕ} (hb : 5 ≤ b) (ho : Odd b) :
    2 * (nStar b : ℤ) = (2 * (b * (b + 3) / 4 : ℕ) - 3) * ((b + 1) * (b + 4)) + 4 ∧
    (b % 4 = 1 → 4 * (nStar b : ℤ) = (b + 1) * (b + 4) * (b ^ 2 + 3 * b - 6) + 8) ∧
    (b % 4 = 3 → 4 * (nStar b : ℤ) = (b + 1) * (b + 4) * (b ^ 2 + 3 * b - 8) + 8) := by
  obtain ⟨m, rfl⟩ := ho
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [show 2 * (q + q) + 1 = 4 * q + 1 by ring]
    have h1 : (4 * q + 1) * (4 * q + 1 + 3) / 4 = (4 * q + 1) * (q + 1) :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [h1, nStar_odd1 (by omega)]
    refine ⟨by push_cast; ring, fun _ => by push_cast; ring, fun h => by omega⟩
  · rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring]
    have h1 : (4 * q + 3) * (4 * q + 3 + 3) / 4 = 4 * q ^ 2 + 9 * q + 4 :=
      Nat.div_eq_of_lt_le (by ring_nf; omega) (by ring_nf; omega)
    rw [h1, nStar_odd3 (by omega)]
    refine ⟨by push_cast; ring, fun h => by omega, fun _ => by push_cast; ring⟩

/-- The lower bound of Theorem 8 (`thm:worth1`) for a whole-number bet: `max_{p,t} G ≥ Λ_n`. -/
theorem lambdaN_le_bestTwoBlock {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    lambdaN n b ≤ bestTwoBlock n (b : ℚ) := by
  obtain ⟨x, hx, hG⟩ := exists_guarantee_eq_lambdaN hb hn
  rw [← hG]
  exact Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee n (b : ℚ) x.1 x.2) hx

/-- **Theorem 9(a)**, arithmetic form: for a whole-number bet `b ≥ 1`, the best guarantee of a
two-block strategy equals `Λ_n` for every `n ≥ n*(b)`, and exceeds it at `n = n*(b) - 1` when
`n*(b) > 2`. -/
theorem theorem9a_arith {b : ℕ} (hb : 1 ≤ b) :
    (∀ n, nStar b ≤ n → bestTwoBlock n (b : ℚ) = lambdaN n b) ∧
    (2 < nStar b → lambdaN (nStar b - 1) b < bestTwoBlock (nStar b - 1) (b : ℚ)) := by
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · obtain ⟨s1, s2, s4⟩ := bestTwoBlock_eq_small
    rcases (show b = 1 ∨ b = 2 ∨ b = 4 ∨ (3 ≤ b ∧ b ≠ 4) by omega) with rfl | rfl | rfl | ⟨h3, h4⟩
    · have hn2 : 2 ≤ n := by simpa [nStar] using hn
      rcases le_or_gt n 9 with h | h
      · exact s1 n hn2 h
      · exact bestTwoBlock_eq_of_le le_rfl hn (by norm_num; omega)
    · have hn2 : 2 ≤ n := by simpa [nStar] using hn
      rcases le_or_gt n 6 with h | h
      · exact s2 n hn2 h
      · exact bestTwoBlock_eq_of_le (by norm_num) hn (by norm_num; omega)
    · have hn2 : 14 ≤ n := by simpa [nStar] using hn
      rcases le_or_gt n 18 with h | h
      · exact s4 n hn2 h
      · exact bestTwoBlock_eq_of_le (by norm_num) hn (by norm_num; omega)
    · exact bestTwoBlock_eq_of_le hb hn (nMinus_le h3 h4 hn)
  · have : 3 ≤ b := by
      by_contra h'
      have : nStar b = 2 := by unfold nStar; simp only [show b ≤ 2 by omega, ↓reduceIte]
      omega
    exact lambdaN_lt_bestTwoBlock_pred this

/-- The bridge `n(n-1)V₁(n) = max_{p+t ≤ n} G(n, b, p, t)` (Lemmas 8 and 9 of the note), to be
provided by the formalisation of `V₁`; here `V₁ n b` is the first player's best guarantee
without randomisation for the deck size `n` and the bet `b`. -/
def FirstPureBridge (V₁ : ℕ → ℚ → ℚ) : Prop :=
  ∀ (n : ℕ) (b : ℚ), 2 ≤ n → 0 < b → (n : ℚ) * (n - 1) * V₁ n b = bestTwoBlock n b

/-- **Theorem 9(a)** (`thm:first1`), given the bridge: for a whole-number bet `b ≥ 1`,
`n(n-1)V₁(n) = Λ_n` for every `n ≥ n*(b)`, and not for `n = n*(b) - 1` when `n*(b) > 2`. -/
theorem theorem9a {V₁ : ℕ → ℚ → ℚ} (hV : FirstPureBridge V₁) {b : ℕ} (hb : 1 ≤ b) :
    (∀ n, nStar b ≤ n → (n : ℚ) * (n - 1) * V₁ n b = lambdaN n b) ∧
    (2 < nStar b → (((nStar b - 1 : ℕ) : ℚ) * ((nStar b - 1 : ℕ) - 1) * V₁ (nStar b - 1) b
      ≠ lambdaN (nStar b - 1) b)) := by
  obtain ⟨h1, h2⟩ := theorem9a_arith hb
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · rw [hV n b (le_trans (two_le_nStar b) hn) hb0, h1 n hn]
  · rw [hV _ b (by omega) hb0]; exact (h2 h).ne'

/-- **Theorem 9(c)**: where `n(n-1)V₁(n) = Λ_n`, randomisation is worth `(b e₀² - M_n)/D` to the
first player, given the closed form `n(n-1)V(n) = (b c² - M_n)/D` of Theorem 7 (`thm:closed`);
here `c = n - 1/2` and `e₀ = dist(c, Lℤ) = twiceE0 / 2`. -/
theorem theorem9c {b n : ℕ} (hn : 1 ≤ n) {V V₁ M : ℚ}
    (hV : (n : ℚ) * (n - 1) * V = ((b : ℚ) * ((2 * n - 1) / 2) ^ 2 - M) / ((b + 1) * (b + 4)))
    (hV₁ : (n : ℚ) * (n - 1) * V₁ = lambdaN n b) :
    (n : ℚ) * (n - 1) * (V - V₁) =
      ((b : ℚ) * ((twiceE0 n b : ℚ) / 2) ^ 2 - M) / ((b + 1) * (b + 4)) := by
  rw [mul_sub, hV, hV₁, lambdaN_eq hn]
  field_simp
  ring

end theorem9

section rationalBet


/-- The bound for `σ < 0` of the proof of Theorem 8 in the form used for rational bets:
with `s = -σ > 0` and `e = c - m`, `4D` times the guarantee is at most
`bN² - b(2e + s)² - 4b s((b+2)n + 1 - s) + b(b+2)(b+4)`. -/
theorem guarantee_le_of_sigma_neg' {n p t : ℕ} {b : ℚ} (hb : 0 < b)
    (hσ : b * t - (b + 2) * p < 0) :
    4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b p t ≤
      b * (2 * n - 1) ^ 2 - b * (2 * n - 1 - 2 * (p + (b + 2) * t) + ((b + 2) * p - b * t)) ^ 2
      - 4 * b * (((b + 2) * p - b * t) * ((b + 2) * n + 1 - ((b + 2) * p - b * t)))
      + b * (b + 2) * (b + 4) := by
  set s : ℚ := (b + 2) * p - b * t with hs
  have hs0 : 0 < s := by linarith
  have ht0 : (0 : ℚ) ≤ t := by positivity
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hsp : s ≤ (b + 2) * p := by nlinarith
  set x : ℚ := (s - 1) / (2 * (b + 1)) with hx
  have hb1 : (0 : ℚ) < 2 * (b + 1) := by linarith
  have hx2 : 2 * (b + 1) * x = s - 1 := by rw [hx]; field_simp
  have hx0 : 0 ≤ x + 1 / 2 := by nlinarith
  set v : ℕ := ⌊x + 1 / 2⌋₊ with hv
  have hv1 : (v : ℚ) ≤ x + 1 / 2 := Nat.floor_le hx0
  have hv2 : x + 1 / 2 < v + 1 := Nat.lt_floor_add_one _
  have hxv1 : 2 * (b + 1) * v ≤ s - 1 + (b + 1) := by nlinarith
  have hxv2 : s - 1 - (b + 1) < 2 * (b + 1) * v := by nlinarith
  have hvp : v ≤ p := by
    have : (v : ℚ) < p + 1 := by
      have : x + 1 / 2 < p + 1 := by
        rw [hx, div_add' _ _ _ hb1.ne', div_lt_iff₀ hb1]; nlinarith
      linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hG := guarantee_le_of_sigma_neg (n := n) hσ hvp
  have h2 : 4 * (b + 1) * ((b + 1) * (v : ℚ) ^ 2 - (s - 1) * v) ≤ (b + 1) ^ 2 - (s - 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ s - 1 + (b + 1) - 2 * (b + 1) * v)
      (by linarith : (0 : ℚ) ≤ 2 * (b + 1) * v - (s - 1 - (b + 1)))]
  have hD : (0 : ℚ) ≤ 4 * ((b + 1) * (b + 4)) := by positivity
  have hG' : twoBlockGuarantee n b p t ≤ p * (2 * n - 1 - p) - b * t ^ 2 - s * (n - p)
      + ((b + 1) * (v : ℚ) ^ 2 - (s - 1) * v) := by
    have e1 : b * t - (b + 2) * p = -s := by rw [hs]; ring
    rw [e1] at hG; linarith
  nlinarith [mul_le_mul_of_nonneg_left hG' hD, mul_le_mul_of_nonneg_left h2
    (by linarith : (0 : ℚ) ≤ b + 4)]

/-- `e₀ = dist(c, Lℤ)` with `c = n - 1/2` and the period `L` of a rational bet. -/
def ratE0 (n : ℕ) (b : ℚ) : ℚ :=
  |(2 * n - 1) / 2 - ratPeriod b * round ((2 * n - 1) / 2 / ratPeriod b)|

/-- `Λ_n = (b/D)(c² - e₀²)` for a rational bet. -/
def lambdaRat (n : ℕ) (b : ℚ) : ℚ :=
  b * (((2 * n - 1) / 2) ^ 2 - ratE0 n b ^ 2) / ((b + 1) * (b + 4))

section rational

variable {b : ℚ}

lemma num_toNat_cast (hb : 0 < b) : ((b.num.toNat : ℕ) : ℚ) = b * b.den := by
  have h0 : 0 ≤ b.num := (Rat.num_pos.2 hb).le
  have h1 : ((b.num.toNat : ℤ) : ℚ) = (b.num : ℚ) := by rw [Int.toNat_of_nonneg h0]
  rw [← Int.cast_natCast, h1, Rat.mul_den_eq_num]

lemma ratGcd_pos : 0 < ratGcd b := Nat.gcd_pos_of_pos_right _ (by positivity)

lemma ratP₁_cast : (ratP₁ b : ℚ) = (b.num.toNat : ℚ) / ratGcd b :=
  Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast ratGcd_pos.ne')

lemma ratT₁_cast : (ratT₁ b : ℚ) = ((b.num.toNat + 2 * b.den : ℕ) : ℚ) / ratGcd b :=
  Nat.cast_div (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    (by exact_mod_cast ratGcd_pos.ne')

lemma one_le_ratT₁ : 1 ≤ ratT₁ b :=
  Nat.div_pos (Nat.le_of_dvd (by positivity) (dvd_add (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _))) ratGcd_pos

/-- `z₀ = (p₁, t₁)` lies on the line `σ = 0`. -/
lemma ratT₁_mul (hb : 0 < b) : b * ratT₁ b = (b + 2) * ratP₁ b := by
  rw [ratP₁_cast, ratT₁_cast]
  push_cast
  rw [num_toNat_cast hb]
  have : (ratGcd b : ℚ) ≠ 0 := by exact_mod_cast ratGcd_pos.ne'
  field_simp

lemma ratPeriod_pos (hb : 0 < b) : 0 < ratPeriod b := by
  unfold ratPeriod
  have : (1 : ℚ) ≤ ratT₁ b := by exact_mod_cast one_le_ratT₁
  positivity

/-- `D p₁ = b L`. -/
lemma D_mul_ratP₁ (hb : 0 < b) : (b + 1) * (b + 4) * ratP₁ b = b * ratPeriod b := by
  unfold ratPeriod; linear_combination (-(b + 2)) * ratT₁_mul hb

/-- The two-block strategies with `σ = 0` are the multiples of `z₀`. -/
lemma exists_mul_of_sigma_zero (hb : 0 < b) {p t : ℕ} (h : b * t = (b + 2) * p) :
    ∃ k : ℕ, t = k * ratT₁ b ∧ p = k * ratP₁ b := by
  set u := b.num.toNat
  set v := b.den
  set g := ratGcd b
  have hu : (u : ℚ) = b * v := num_toNat_cast hb
  have hut : u * t = (u + 2 * v) * p := by
    have : (u : ℚ) * t = (u + 2 * v) * p := by
      rw [hu]; linear_combination (v : ℚ) * h
    exact_mod_cast this
  have hg : Nat.gcd u (u + 2 * v) = g := by
    rw [add_comm u, Nat.gcd_add_self_right]; rfl
  have hg0 : 0 < g := ratGcd_pos
  have hcop : Nat.Coprime (u / g) ((u + 2 * v) / g) := by
    rw [← hg]; exact Nat.coprime_div_gcd_div_gcd (by rw [hg]; exact hg0)
  obtain ⟨u', hu'⟩ : g ∣ u := Nat.gcd_dvd_left _ _
  obtain ⟨w', hw'⟩ : g ∣ u + 2 * v := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hud : u / g = u' := by rw [hu']; exact Nat.mul_div_cancel_left _ hg0
  have hwd : (u + 2 * v) / g = w' := by rw [hw']; exact Nat.mul_div_cancel_left _ hg0
  rw [hud, hwd] at hcop
  have h2 : u' * t = w' * p := by
    have : g * (u' * t) = g * (w' * p) := by rw [← mul_assoc, ← mul_assoc, ← hu', ← hw', hut]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  obtain ⟨k, hk⟩ : w' ∣ t := hcop.symm.dvd_of_dvd_mul_left ⟨p, by rw [h2]⟩
  have hw0 : 0 < w' := by
    rcases Nat.eq_zero_or_pos w' with h0 | h0
    · have hv := b.den_pos
      rw [h0, mul_zero] at hw'; omega
    · exact h0
  refine ⟨k, ?_, ?_⟩
  · show t = k * ratT₁ b
    unfold ratT₁; rw [show b.num.toNat + 2 * b.den = u + 2 * v from rfl, hwd, hk]; ring
  · show p = k * ratP₁ b
    unfold ratP₁; rw [show b.num.toNat = u from rfl, hud]
    have : w' * p = w' * (k * u') := by rw [← h2, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hw0 this

/-- `vσ` is a whole number, so `σ ≠ 0` gives `|σ| ≥ 1/v`. -/
lemma sigma_den (hb : 0 < b) (p t : ℕ) :
    ∃ z : ℤ, (b.den : ℚ) * (b * t - (b + 2) * p) = z := by
  refine ⟨(b.num.toNat : ℤ) * t - (b.num.toNat + 2 * b.den) * p, ?_⟩
  have hu := num_toNat_cast hb
  push_cast
  rw [hu]
  ring

lemma ratE0_le (hb : 0 < b) (n : ℕ) (k : ℤ) :
    ratE0 n b ≤ |(2 * n - 1) / 2 - ratPeriod b * k| := by
  have hL := ratPeriod_pos hb
  unfold ratE0
  set x := (2 * (n : ℚ) - 1) / 2 / ratPeriod b
  have hc : (2 * (n : ℚ) - 1) / 2 = ratPeriod b * x := by simp only [x]; field_simp
  rw [hc, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left (round_le x k) hL.le

lemma ratE0_le_half (hb : 0 < b) (n : ℕ) : ratE0 n b ≤ ratPeriod b / 2 := by
  have hL := ratPeriod_pos hb
  unfold ratE0
  set x := (2 * (n : ℚ) - 1) / 2 / ratPeriod b
  have hc : (2 * (n : ℚ) - 1) / 2 = ratPeriod b * x := by simp only [x]; field_simp
  rw [hc, ← mul_sub, abs_mul, abs_of_pos hL]
  have := abs_sub_round x
  nlinarith


/-- The multiple `k z₀` has `σ = 0` and wins `b(c² - (c - kL)²)/D` against the reply that calls
with its `t` highest cards. -/
lemma mult_value (hb : 0 < b) (n k : ℕ) :
    (b + 1) * (b + 4) * ((k * ratP₁ b : ℕ) * (2 * n - 1 - (k * ratP₁ b : ℕ)) -
      (b + 2) * (k * ratP₁ b : ℕ) * (k * ratT₁ b : ℕ)) =
    b * (((2 * n - 1) / 2) ^ 2 - ((2 * n - 1) / 2 - ratPeriod b * k) ^ 2) := by
  have h := D_mul_ratP₁ hb
  unfold ratPeriod at h ⊢
  push_cast
  linear_combination (k : ℚ) * (2 * n - 1 - k * (ratP₁ b + (b + 2) * ratT₁ b)) * h

lemma sigma_mult_zero (hb : 0 < b) (k : ℕ) :
    b * (k * ratT₁ b : ℕ) - (b + 2) * (k * ratP₁ b : ℕ) = 0 := by
  push_cast; linear_combination (k : ℚ) * ratT₁_mul hb

/-- **Theorem 9(b)**, lower bound: for every rational bet `b > 0` and `n ≥ 1`, some two-block
strategy (a multiple of `z₀`) guarantees exactly `Λ_n`. -/
theorem lambdaRat_eq_guarantee (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ twoBlocks n, twoBlockGuarantee n b x.1 x.2 = lambdaRat n b := by
  have hL := ratPeriod_pos hb
  set L := ratPeriod b
  set c : ℚ := (2 * n - 1) / 2 with hc
  have hc0 : 0 < c := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    rw [hc]; linarith
  set x := c / L with hx
  have hk0 : 0 ≤ round x := by
    rw [round_eq]; exact Int.floor_nonneg.2 (by positivity)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hk0
  have hcx : c = L * x := by rw [hx]; field_simp
  have hhalf : |c - L * k| ≤ L / 2 := by
    have := abs_sub_round x
    rw [hk] at this
    rw [hcx, ← mul_sub, abs_mul, abs_of_pos hL]; push_cast at this; nlinarith
  have hP := ratT₁_mul hb
  have hT : (1 : ℚ) ≤ ratT₁ b := by exact_mod_cast one_le_ratT₁
  have hP0 : (0 : ℚ) ≤ ratP₁ b := by positivity
  have hadm : k * ratP₁ b + k * ratT₁ b ≤ n := by
    have h2 : 2 * ((ratP₁ b : ℚ) + ratT₁ b) ≤ L := by
      simp only [L, ratPeriod]; nlinarith
    have : ((k * ratP₁ b + k * ratT₁ b : ℕ) : ℚ) ≤ n := by
      push_cast
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast h0
        have := (abs_le.1 hhalf).1
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ k)]
    exact_mod_cast this
  refine ⟨(k * ratP₁ b, k * ratT₁ b), by simp [twoBlocks]; omega, ?_⟩
  have hσ := sigma_mult_zero hb k
  simp only
  rw [guarantee_eq_of_sigma_le hb.le hσ.ge (by rw [hσ]; exact hb.le)]
  have hv := mult_value hb n k
  have he : ratE0 n b = |c - L * k| := by
    unfold ratE0; rw [show (2 * (n : ℚ) - 1) / 2 / ratPeriod b = x from rfl, hk]; rfl
  unfold lambdaRat
  rw [he, sq_abs, eq_div_iff (by positivity)]
  rw [← hc] at hv ⊢
  linarith

lemma ratE0_le_c (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) : ratE0 n b ≤ (2 * n - 1) / 2 := by
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have := ratE0_le hb n 0; simp at this
  rwa [abs_of_nonneg (by linarith)] at this

/-- Theorem 9(b), the strategies with `σ = 0`. -/
lemma rat_key_zero (hb : 0 < b) {n p t : ℕ} (hσ : b * t - (b + 2) * p = 0) :
    4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b p t ≤
      b * ((2 * n - 1) ^ 2 - 4 * ratE0 n b ^ 2) := by
  obtain ⟨k, hk1, hk2⟩ := exists_mul_of_sigma_zero hb (by linarith : b * t = (b + 2) * p)
  have hG := guarantee_le_of_sigma_nonneg (n := n) hσ.ge
  have hv := mult_value hb n k
  rw [← hk1, ← hk2] at hv
  have hk := ratE0_le hb n k
  have h0 : 0 ≤ ratE0 n b := abs_nonneg _
  have : ratE0 n b ^ 2 ≤ ((2 * n - 1) / 2 - ratPeriod b * k) ^ 2 := by
    rw [← sq_abs ((2 * (n : ℚ) - 1) / 2 - ratPeriod b * k)]
    exact pow_le_pow_left₀ h0 hk 2
  nlinarith [mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℚ) ≤ 4 * ((b + 1) * (b + 4)))]

/-- Theorem 9(b), the strategies with `σ < 0`. -/
lemma rat_key_neg (hb : 0 < b) {n p t : ℕ} (hpn : p + t ≤ n)
    (h1 : (b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n)
    (hσ : b * t - (b + 2) * p < 0) :
    4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b p t ≤
      b * ((2 * n - 1) ^ 2 - 4 * ratE0 n b ^ 2) := by
  set L := ratPeriod b
  set v : ℚ := (b.den : ℚ) with hvdef
  have hv1 : (1 : ℚ) ≤ v := by simp only [hvdef]; exact_mod_cast b.den_pos
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have ht0 : (0 : ℚ) ≤ t := by positivity
  have hpnq : (p : ℚ) + t ≤ n := by exact_mod_cast hpn
  have he0L : ratE0 n b ≤ L / 2 := ratE0_le_half hb n
  have he00 : 0 ≤ ratE0 n b := abs_nonneg _
  obtain ⟨z, hz⟩ := sigma_den hb p t
  have hz1 : z ≤ -1 := by
    have : (z : ℚ) < 0 := by rw [← hz]; exact mul_neg_of_pos_of_neg (by positivity) hσ
    have : z < 0 := by exact_mod_cast this
    omega
  set s := (b + 2) * p - b * t with hs
  have hs1 : 1 / v ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have : (z : ℚ) ≤ -1 := by exact_mod_cast hz1
    have e : s * v = -(↑b.den * (b * ↑t - (b + 2) * ↑p)) := by rw [hs, hvdef]; ring
    rw [e, hz]; linarith
  have hsn : s ≤ (b + 2) * n := by nlinarith
  have hG := guarantee_le_of_sigma_neg' (n := n) hb hσ
  rw [← hs] at hG
  have hφ : (b + 2) * n / v ≤ s * ((b + 2) * n + 1 - s) := by
    have h3 : 0 ≤ (s - 1 / v) * ((b + 2) * n - s) := mul_nonneg (by linarith) (by linarith)
    have h4 : s / v ≤ s := div_le_self (by linarith) hv1
    have e : s * ((b + 2) * n + 1 - s) - (b + 2) * n / v =
        (s - 1 / v) * ((b + 2) * n - s) + (s - s / v) := by ring
    linarith
  have h1' : L ^ 2 + (b + 2) * (b + 4) ≤ 4 * ((b + 2) * n / v) := by
    rw [div_le_iff₀ (by positivity)] at h1
    have e : 4 * ((b + 2) * n / v) = (4 * (b + 2) * n) / v := by ring
    rw [e, le_div_iff₀ (by linarith)]; linarith
  have hE : 4 * ratE0 n b ^ 2 ≤ L ^ 2 := by nlinarith
  nlinarith [sq_nonneg (2 * n - 1 - 2 * (p + (b + 2) * t) + s), mul_le_mul_of_nonneg_left hφ
    (by linarith : (0 : ℚ) ≤ 4 * b)]

/-- Theorem 9(b), the strategies with `σ > 0` (the argument of Lemma 11 for `σ ≥ 1/v`). -/
lemma rat_key_pos (hb : 0 < b) {n p t : ℕ} (hn : 1 ≤ n)
    (h2 : b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n)
    (hσ : 0 < b * t - (b + 2) * p) :
    4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b p t ≤
      b * ((2 * n - 1) ^ 2 - 4 * ratE0 n b ^ 2) := by
  set L := ratPeriod b
  set v : ℚ := (b.den : ℚ) with hvdef
  have hv1 : (1 : ℚ) ≤ v := by simp only [hvdef]; exact_mod_cast b.den_pos
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have he0L : ratE0 n b ≤ L / 2 := ratE0_le_half hb n
  have he00 : 0 ≤ ratE0 n b := abs_nonneg _
  have he0c := ratE0_le_c hb hn
  set c : ℚ := (2 * n - 1) / 2 with hc
  obtain ⟨z, hz⟩ := sigma_den hb p t
  have hz1 : 1 ≤ z := by
    have : (0 : ℚ) < z := by rw [← hz]; exact mul_pos (by positivity) hσ
    have : 0 < z := by exact_mod_cast this
    omega
  set σ := b * t - (b + 2) * p with hσdef
  have hσv : 1 / v ≤ σ := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℚ) ≤ z := by exact_mod_cast hz1
    rw [hvdef, mul_comm, hz]; exact this
  have hG := guarantee_le_of_sigma_nonneg (n := n) hσ.le
  set m := (p : ℚ) + (b + 2) * t
  set e := c - m
  have hX : (b + 1) * (b + 4) * (p * (2 * n - 1 - p) - (b + 2) * p * t) =
      b * (c ^ 2 - e ^ 2) - (b + 2) * σ * (c + e) := by
    simp only [e, m, c, σ]; ring
  have hN : (2 * (n : ℚ) - 1) ^ 2 = 4 * c ^ 2 := by rw [hc]; ring
  have hD4 : (0 : ℚ) ≤ 4 * ((b + 1) * (b + 4)) := by positivity
  rcases le_or_gt (c + e) 0 with hce | hce
  · have hX0 : p * (2 * n - 1 - p) - (b + 2) * p * t ≤ 0 := by
      have : (2 * (n : ℚ) - 1 - p) - (b + 2) * t = c + e := by simp only [e, m, c]; ring
      nlinarith
    have : 0 ≤ b * ((2 * n - 1) ^ 2 - 4 * ratE0 n b ^ 2) := by
      have := pow_le_pow_left₀ he00 he0c 2
      rw [hN]; exact mul_nonneg hb.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hG hD4]
  · have hη : (b + 2) * (1 / v) * (c + e) ≤ (b + 2) * σ * (c + e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσv (by linarith)) hce.le
    have h2' : b ^ 2 * v ^ 2 * L ^ 2 + (b + 2) ^ 2 ≤ 4 * b * (b + 2) * v * c := by
      have h2'' : b * v * L ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * v) ≤ c := by
        rw [hc]; linarith
      have e1 : b * v * L ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * v) =
          (b ^ 2 * v ^ 2 * L ^ 2 + (b + 2) ^ 2) / (4 * b * (b + 2) * v) := by
        field_simp
      rw [e1, div_le_iff₀ (by positivity)] at h2''
      linarith
    have hsq : 0 ≤ (2 * b * v * e + (b + 2)) ^ 2 := sq_nonneg _
    have hE : 4 * ratE0 n b ^ 2 ≤ L ^ 2 := by nlinarith
    have hv0 : (0 : ℚ) < 4 * b * v ^ 2 := by positivity
    have hη' : (b + 2) * (1 / v) * (c + e) * (4 * b * v ^ 2) = 4 * b * v * (b + 2) * (c + e) := by
      field_simp
    have hmain : (b + 1) * (b + 4) * (p * (2 * n - 1 - p) - (b + 2) * p * t) ≤
        b * (c ^ 2 - ratE0 n b ^ 2) := by
      rw [hX]
      refine le_of_mul_le_mul_right ?_ hv0
      nlinarith [mul_le_mul_of_nonneg_right hη hv0.le,
        mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℚ) ≤ b ^ 2 * v ^ 2)]
    rw [hN]
    nlinarith [mul_le_mul_of_nonneg_left hG hD4]

/-- **Theorem 9(b)**: for a rational bet `b = u/v > 0` (lowest terms) and `L` as in Theorem 1,
the best guarantee of a two-block strategy is at least `Λ_n` for every `n ≥ 1`, with equality for
`n ≥ max(v(L² + (b+2)(b+4))/(4(b+2)), bvL²/(4(b+2)) + (b+2)/(4bv) + 1/2)`. -/
theorem theorem9b (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    lambdaRat n b ≤ bestTwoBlock n b ∧
    (((b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n ∧
      b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n) →
      bestTwoBlock n b = lambdaRat n b) := by
  have hlow : lambdaRat n b ≤ bestTwoBlock n b := by
    obtain ⟨x, hx, hG⟩ := lambdaRat_eq_guarantee hb hn
    rw [← hG]; exact Finset.le_sup' (fun x : ℕ × ℕ => twoBlockGuarantee n b x.1 x.2) hx
  refine ⟨hlow, fun ⟨h1, h2⟩ => le_antisymm ?_ hlow⟩
  refine Finset.sup'_le _ _ fun x hx => ?_
  simp only [twoBlocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
  have key : 4 * ((b + 1) * (b + 4)) * twoBlockGuarantee n b x.1 x.2 ≤
      b * ((2 * n - 1) ^ 2 - 4 * ratE0 n b ^ 2) := by
    rcases lt_trichotomy (b * x.2 - (b + 2) * x.1) 0 with hσ | hσ | hσ
    · exact rat_key_neg hb hx.2 h1 hσ
    · exact rat_key_zero hb hσ
    · exact rat_key_pos hb hn h2 hσ
  have hD : (0 : ℚ) < (b + 1) * (b + 4) := by positivity
  unfold lambdaRat
  rw [le_div_iff₀ hD]
  nlinarith

end rational

end rationalBet

end VonNeumann.FirstPure
