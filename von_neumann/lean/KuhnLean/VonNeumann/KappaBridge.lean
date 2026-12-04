import KuhnLean.VonNeumann.Kappa
import KuhnLean.VonNeumann.Closed

/-!
# The two forms of `κ_b` and `M_n` agree

`Kappa.lean` (Theorem 4, Proposition 2) and `Closed.lean` (Proposition 1, Theorem 7,
Corollary 2) define `κ_b`, `h_t`, `v_p` independently. This file shows that the definitions agree,
so the results of both files speak about the same numbers.
-/

namespace VonNeumann.KappaBridge

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

omit [IsStrictOrderedRing K] in
theorem hT_eq (b : K) (n : ℕ) (t : ℤ) : Kappa.hT b n t = Closed.hT n b t := by
  unfold Kappa.hT Closed.hT Kappa.Dq; ring

omit [IsStrictOrderedRing K] in
theorem vP_eq (b : K) (n : ℕ) (p : ℤ) : Kappa.vP b n p = Closed.vP n b p := by
  unfold Kappa.vP Closed.vP Kappa.Dq; ring

omit [IsStrictOrderedRing K] in
/-- The sets whose least element is `M_n` are the same. -/
theorem closedSet_eq (b : K) (n : ℕ) :
    Set.range (Kappa.hT b n) ∪ Set.range (Kappa.vP b n) = Closed.closedSet n b := by
  unfold Closed.closedSet
  rw [show Kappa.hT b n = Closed.hT n b from funext (hT_eq b n),
    show Kappa.vP b n = Closed.vP n b from funext (vP_eq b n)]

/-- `κ_b(r)` of `Kappa.lean` (over `ℝ`) equals `κ_b(r)` of `Closed.lean`. -/
theorem kappa_eq_kappaB {b : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    (Kappa.kappa b r : ℝ) = Closed.kappaB b r := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set L := kappaPeriod b
  have hL : 0 < L := Kappa.kappaPeriod_pos b
  set n := r % L + L
  have hn : 1 ≤ n := by omega
  have h1 := Kappa.minU_eq_kappa (K := ℝ) hb hn
  have h2 := Closed.valueSum_eq_kappa hb n
  have hmin : Kappa.minU n (b : ℝ) = Closed.valueSum n b :=
    (Kappa.isLeast_minU hb' hn).unique (Closed.isLeast_valueSum hb' n)
  have hmod : n % L = r % L := by simp [n]
  have hB : Closed.kappaB b (r % L) = Closed.kappaB b r := by
    unfold Closed.kappaB; rw [Nat.mod_mod]
  rw [hmod, hB] at h2
  have hk : Kappa.kappa (K := ℝ) b n = Kappa.kappa b r := by unfold Kappa.kappa; rw [hmod]
  linarith

end VonNeumann.KappaBridge
