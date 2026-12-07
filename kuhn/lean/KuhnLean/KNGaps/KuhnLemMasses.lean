import KuhnLean.Kuhn.Value

/-!
# Kuhn poker with `n` cards and any bet: Lemma `lem:masses`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Lemma `lem:masses` (Lemma 15 of the amsart
version).  With `m = n - 1`, `D = (1+β)(2+β)`, `λ = 2m/(2+β)`, `μ = βm/D`, `ν = m/(1+β)`, their
fractional parts `φ`, `ψ`, `χ`, the cards `d₀ = n - ⌊λ⌋`, `d₁ = ⌊μ⌋ + 1`, `d₂ = n - ⌊ν⌋`, and
`σ = (2βd₂ + 2d₁ - β)/(2+2β)`, `θ = 2d₂ - 1 - σ`, `π = β(n - θ)/(2+β)`:

* `σ - d₁ = β(2βn - 2 - 3β)/(2D) + β(φ+ψ)/(1+β)`,
* `d₂ - 1 - σ = (2βn - 4 - 6β - β²)/(2D) + (φ+ψ)/(1+β)`,
* `d₁ - π = β²(2n - β - 4)/(2D(2+β)) + (1-φ)(D-β)/D + βψ/(1+β)`,
* `n - θ = (4n + β² + 4β)/(2D) - ((2+β)ψ + φ)/(1+β)`,
* `θ - d₀ = (4βn - 4 - 8β - β²)/(2D) + ((2+β)ψ + φ)/(1+β) - χ`;

consequently, for `n ≥ n₀(β)`: `μ ≥ 1`, `π > 0`, `π < d₁ ≤ σ ≤ d₂ - 1` and `d₀ ≤ θ`.

The numbers are those of `KuhnLean/Kuhn/Defs.lean` (`mu`, `nu`, `lam`, `d1`, `d2`, `sig`, `tht`,
`piK`); `d₀` is defined here.  The identities need only `β > 0` (so that `1 + β` and `2 + β` are
not zero); they hold for every `n`.  `Kuhn.masses` has the first three, and the fourth in another
arrangement, for `n ≥ n₀(β)` only; `Kuhn.hyp_of_le` has the consequences with `π ≥ 0` and `π ≤ d₁`.
-/

namespace KNGaps.KuhnLemMasses

open Kuhn

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- `d₀ = n - ⌊λ⌋`, as an element of `K` (like `Kuhn.d1` and `Kuhn.d2`). -/
def d0 (n : ℕ) (β : K) : K := (n : K) - ⌊lam n β⌋

section identities

variable {n : ℕ} {β : K}

lemma ident_sig_d1 (hβ : 0 < β) :
    sig n β - d1 n β = β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) +
      β * (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) := by
  unfold sig d1 d2 Int.fract
  generalize ((⌊mu n β⌋ : ℤ) : K) = X
  generalize ((⌊nu n β⌋ : ℤ) : K) = Y
  unfold mu nu
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

lemma ident_d2_sig (hβ : 0 < β) :
    d2 n β - 1 - sig n β = (2 * β * n - 4 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
      (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) := by
  unfold sig d1 d2 Int.fract
  generalize ((⌊mu n β⌋ : ℤ) : K) = X
  generalize ((⌊nu n β⌋ : ℤ) : K) = Y
  unfold mu nu
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

lemma ident_d1_pi (hβ : 0 < β) :
    d1 n β - piK n β = β ^ 2 * (2 * n - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) +
      (1 - Int.fract (mu n β)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) +
      β * Int.fract (nu n β) / (1 + β) := by
  unfold piK tht sig d1 d2 Int.fract
  generalize ((⌊mu n β⌋ : ℤ) : K) = X
  generalize ((⌊nu n β⌋ : ℤ) : K) = Y
  unfold mu nu
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

lemma ident_n_tht (hβ : 0 < β) :
    (n : K) - tht n β = (4 * n + β ^ 2 + 4 * β) / (2 * ((1 + β) * (2 + β))) -
      ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) := by
  unfold tht sig d1 d2 Int.fract
  generalize ((⌊mu n β⌋ : ℤ) : K) = X
  generalize ((⌊nu n β⌋ : ℤ) : K) = Y
  unfold mu nu
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

lemma ident_tht_d0 (hβ : 0 < β) :
    tht n β - d0 n β = (4 * β * n - 4 - 8 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
      ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) - Int.fract (lam n β) := by
  unfold tht sig d0 d1 d2 Int.fract
  generalize ((⌊mu n β⌋ : ℤ) : K) = X
  generalize ((⌊nu n β⌋ : ℤ) : K) = Y
  generalize ((⌊lam n β⌋ : ℤ) : K) = L
  unfold mu nu lam
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

end identities

section consequences

variable {n : ℕ} {β : K}

/-- The consequences of the identities for `n ≥ n₀(β)`, proved as in the paper: `μ ≥ 1`, `π > 0`,
`π < d₁ ≤ σ ≤ d₂ - 1` and `d₀ ≤ θ`. -/
lemma conseq (hβ : 0 < β) (hn : n0 β ≤ n) :
    1 ≤ mu n β ∧ 0 < piK n β ∧ piK n β < d1 n β ∧ d1 n β ≤ sig n β ∧
      sig n β ≤ d2 n β - 1 ∧ d0 n β ≤ tht n β := by
  have hA : 4 + β + 2 / β ≤ (n : K) := (le_max_left _ _).trans hn
  have hB : 3 + 3 * β / 2 + β ^ 2 / 4 ≤ (n : K) := (le_max_right _ _).trans hn
  have hA' : 4 * β + β ^ 2 + 2 ≤ β * n := by
    have := mul_le_mul_of_nonneg_left hA hβ.le
    have e : β * (4 + β + 2 / β) = 4 * β + β ^ 2 + 2 := by field_simp
    linarith
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hD : 0 < (1 + β) * (2 + β) := by positivity
  have eD : (1 + β) * (2 + β) = 2 + 3 * β + β ^ 2 := by ring
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hφ0 := Int.fract_nonneg (mu n β)
  have hφ1 := Int.fract_lt_one (mu n β)
  have hψ0 := Int.fract_nonneg (nu n β)
  have hψ1 := Int.fract_lt_one (nu n β)
  have hχ1 := Int.fract_lt_one (lam n β)
  -- `n ≥ 4 + β + 2/β = 1 + D/β` is `μ ≥ 1`
  have hμ1 : 1 ≤ mu n β := by
    unfold mu; rw [le_div_iff₀ hD, eD]; linarith
  -- `n - θ > (4n - 12 - 6β - β²)/(2D) ≥ 0`, so `θ < n` and `π > 0`
  have hθn : tht n β < n := by
    have i := ident_n_tht (n := n) hβ
    have k1 : ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) < (3 + β) / (1 + β) :=
      div_lt_div_of_pos_right (by nlinarith) h1β
    have k2 : (4 * (n : K) + β ^ 2 + 4 * β) / (2 * ((1 + β) * (2 + β))) - (3 + β) / (1 + β) =
        (4 * (n : K) - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) := by
      field_simp; ring
    have k3 : 0 ≤ (4 * (n : K) - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hπ0 : 0 < piK n β := by
    unfold piK; exact div_pos (mul_pos hβ (by linarith)) h2β
  -- the terms of `d₁ - π` are not negative, and the second is positive
  have hπd1 : piK n β < d1 n β := by
    have i := ident_d1_pi (n := n) hβ
    have t1 : 0 ≤ β ^ 2 * (2 * (n : K) - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) := by
      have : 0 ≤ 2 * (n : K) - β - 4 := by
        have : 0 < 2 / β := by positivity
        linarith
      exact div_nonneg (mul_nonneg hβ2 this) (by positivity)
    have t2 : 0 < (1 - Int.fract (mu n β)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) :=
      div_pos (mul_pos (by linarith) (by nlinarith)) hD
    have t3 : 0 ≤ β * Int.fract (nu n β) / (1 + β) := div_nonneg (mul_nonneg hβ.le hψ0) h1β.le
    linarith
  -- the first terms of `σ - d₁` and `d₂ - 1 - σ` are not negative
  have hd1σ : d1 n β ≤ sig n β := by
    have i := ident_sig_d1 (n := n) hβ
    have t1 : 0 ≤ β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) (by positivity)
    have t2 : 0 ≤ β * (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) h1β.le
    linarith
  have hσd2 : sig n β ≤ d2 n β - 1 := by
    have i := ident_d2_sig (n := n) hβ
    have t1 : 0 ≤ (2 * β * n - 4 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) :=
      div_nonneg (by linarith) h1β.le
    linarith
  -- the first term of `θ - d₀` is at least 1, and so greater than `χ`
  have hd0θ : d0 n β ≤ tht n β := by
    have i := ident_tht_d0 (n := n) hβ
    have t1 : 1 ≤ (4 * β * n - 4 - 8 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) := by
      rw [le_div_iff₀ (by positivity), eD]; linarith
    have t2 : 0 ≤ ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) :=
      div_nonneg (by nlinarith) h1β.le
    linarith
  exact ⟨hμ1, hπ0, hπd1, hd1σ, hσd2, hd0θ⟩

end consequences

/-- **Lemma `lem:masses`** (Lemma 15).  With `φ`, `ψ`, `χ` the fractional parts of `μ`, `ν`, `λ`
and `D = (1+β)(2+β)`, the five identities hold for every bet `β > 0` and every `n`; and for
`n ≥ n₀(β)`: `μ ≥ 1`, `π > 0`, `π < d₁ ≤ σ ≤ d₂ - 1` and `d₀ ≤ θ`.

Hypotheses: `β > 0` for the identities (the paper's standing assumption; only `1 + β ≠ 0` and
`2 + β ≠ 0` are used), and `n ≥ n₀(β)` for the consequences, as in the paper. -/
theorem lemma_masses {n : ℕ} {β : K} (hβ : 0 < β) :
    sig n β - d1 n β = β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) +
        β * (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) ∧
    d2 n β - 1 - sig n β = (2 * β * n - 4 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
        (Int.fract (mu n β) + Int.fract (nu n β)) / (1 + β) ∧
    d1 n β - piK n β = β ^ 2 * (2 * n - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) +
        (1 - Int.fract (mu n β)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) +
        β * Int.fract (nu n β) / (1 + β) ∧
    (n : K) - tht n β = (4 * n + β ^ 2 + 4 * β) / (2 * ((1 + β) * (2 + β))) -
        ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) ∧
    tht n β - d0 n β = (4 * β * n - 4 - 8 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
        ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) - Int.fract (lam n β) ∧
    (n0 β ≤ n → 1 ≤ mu n β ∧ 0 < piK n β ∧ piK n β < d1 n β ∧ d1 n β ≤ sig n β ∧
        sig n β ≤ d2 n β - 1 ∧ d0 n β ≤ tht n β) :=
  ⟨ident_sig_d1 hβ, ident_d2_sig hβ, ident_d1_pi hβ, ident_n_tht hβ, ident_tht_d0 hβ,
    fun hn => conseq hβ hn⟩

/-- In fact `d₀ < θ` for `n ≥ n₀(β)`: the first term of `θ - d₀` is at least 1 and `χ < 1`. -/
lemma d0_lt_tht {n : ℕ} {β : K} (hβ : 0 < β) (hn : n0 β ≤ n) : d0 n β < tht n β := by
  have hA : 4 + β + 2 / β ≤ (n : K) := (le_max_left _ _).trans hn
  have hA' : 4 * β + β ^ 2 + 2 ≤ β * n := by
    have := mul_le_mul_of_nonneg_left hA hβ.le
    have e : β * (4 + β + 2 / β) = 4 * β + β ^ 2 + 2 := by field_simp
    linarith
  have eD : (1 + β) * (2 + β) = 2 + 3 * β + β ^ 2 := by ring
  have h1β : (0 : K) < 1 + β := by linarith
  have i := ident_tht_d0 (n := n) hβ
  have t1 : 1 ≤ (4 * β * n - 4 - 8 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) := by
    rw [le_div_iff₀ (by positivity), eD]; nlinarith
  have t2 : 0 ≤ ((2 + β) * Int.fract (nu n β) + Int.fract (mu n β)) / (1 + β) :=
    div_nonneg (by nlinarith [Int.fract_nonneg (nu n β), Int.fract_nonneg (mu n β)]) h1β.le
  linarith [Int.fract_lt_one (lam n β)]

end KNGaps.KuhnLemMasses
