import KuhnLean.VonNeumann.FirstGuarantee
import KuhnLean.VonNeumann.FirstPure

/-!
# Theorem 9(a) without the bridge hypothesis

`FirstPure.lean` proves Theorem 9(a) for any `V₁` with `n(n-1)V₁(n) = max_{p+t ≤ n} G(n,b,p,t)`
(`FirstPure.FirstPureBridge`). `FirstGuarantee.lean` defines `V1 n b = n(n-1)V₁(n)` as the
greatest guarantee of a pure strategy (`isGreatest_V1`) and proves Lemmas 8 and 9. This file
shows that the two agree, so Theorem 9(a) holds for the first player's best pure guarantee.
-/

namespace VonNeumann.FirstBridge

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem blockGuarantee_eq (n : ℕ) (b : K) (p t : ℕ) :
    blockGuarantee n b p t = FirstPure.twoBlockGuarantee n b p t := rfl

/-- `n(n-1)V₁(n)` is the best guarantee of a two-block strategy. -/
theorem V1_eq_bestTwoBlock {n : ℕ} {b : K} (hb : 0 < b) :
    V1 n b = FirstPure.bestTwoBlock n b := by
  apply le_antisymm
  · obtain ⟨p, t, hpt, h⟩ := exists_block_eq_V1 (n := n) hb
    rw [← h, guarantee_block_eq hb hpt, blockGuarantee_eq]
    exact le_sup' (fun x : ℕ × ℕ => FirstPure.twoBlockGuarantee n b x.1 x.2)
      (show (p, t) ∈ FirstPure.twoBlocks n from
        mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, hpt⟩)
  · refine sup'_le _ _ fun x hx => ?_
    have hpt : x.1 + x.2 ≤ n := (mem_filter.1 hx).2
    rw [← blockGuarantee_eq, ← guarantee_block_eq hb hpt]
    exact guarantee_le_V1 block_isPure

/-- `V₁(n)` itself, for a rational bet. -/
noncomputable def V1q (n : ℕ) (b : ℚ) : ℚ := V1 n b / ((n : ℚ) * (n - 1))

theorem firstPureBridge : FirstPure.FirstPureBridge V1q := by
  intro n b hn hb
  have h : (n : ℚ) * (n - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    exact mul_ne_zero (by linarith) (by linarith)
  rw [V1q, mul_div_cancel₀ _ h, V1_eq_bestTwoBlock hb]

/-- **Theorem 9(a)** for the first player's best pure guarantee: for a whole-number bet `b ≥ 1`,
`n(n-1)V₁(n) = Λ_n` for every `n ≥ n*(b)`, and `n(n-1)V₁(n) > Λ_n` at `n*(b) - 1` when
`n*(b) > 2`. -/
theorem theorem9a {b : ℕ} (hb : 1 ≤ b) :
    (∀ n, FirstPure.nStar b ≤ n → V1 n (b : ℚ) = FirstPure.lambdaN n b) ∧
    (2 < FirstPure.nStar b →
      FirstPure.lambdaN (FirstPure.nStar b - 1) b < V1 (FirstPure.nStar b - 1) (b : ℚ)) := by
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  obtain ⟨h1, h2⟩ := FirstPure.theorem9a_arith hb
  exact ⟨fun n hn => (V1_eq_bestTwoBlock hb0).trans (h1 n hn),
    fun h => (V1_eq_bestTwoBlock hb0).symm ▸ h2 h⟩

end VonNeumann.FirstBridge
