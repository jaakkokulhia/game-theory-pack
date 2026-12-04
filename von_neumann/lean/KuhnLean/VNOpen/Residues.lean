import KuhnLean.VNOpen.Without

/-!
# Finitely many hands with raises: the numbers of hands with an equilibrium

Corollary `oq:cor:residues` of the paper *Solutions to twenty-eight problems on von Neumann poker*,
with the remark before it.

**The remark.** For cut points `A`, `Y`, `C`, `T` that satisfy the equations of the theorem on
finitely many hands (`CutEqs`) let `v_ℓ = n - T_ℓ`, `v_0 = n - T_0` (`vF0`), and let `δ_0 = T_0 - A`
and `δ_ℓ = T_ℓ - ζ_ℓ` (`offset`).

* `fin_rec`: the recursion `(fin-rec)`.
* `remark_solve`: solving the recursion from `ℓ = K` downwards gives `v_ℓ` in terms of `v_{ℓ-1}`
  with positive divisors, and for `ℓ = 1` it gives `v_1`; the other cut points follow from the
  definitions.
* `remark_affine`: the cut points are `n` times the cut points of the theorem on alternating bids
  plus linear functions of the numbers `δ_0, …, δ_K`.
* `remark_determined`: the cut points are determined by `n` and these `K + 1` numbers.

**The corollary.** `CondR` and `CondD` are the conditions of the theorem on finitely many hands,
with and without replacement; `GoodR K s n` and `GoodD K s n` say that strategies of the form of
that theorem form an equilibrium with `n` hands.

* `exists_multiples`, `exists_least_denominator`, `multiples_iff_dvd`: for rational stakes the cut
  points of the theorem on alternating bids have a common denominator, hence a least one, which
  divides all the others.
* `cor_residues_shift`: the cut points increased by `N` times those of the theorem on alternating
  bids satisfy the conditions for `n + N` hands, with the same numbers `T_0 - A` and `T_ℓ - ζ_ℓ`.
* `cor_residues_bijection`: for `n ≥ n₀` every solution for `n + N` hands arises in this way.
* `cor_residues_classes`: the numbers `n ≥ n₀` with an equilibrium are the members of a union of
  residue classes modulo `N`, which contains the class of `0` and, without replacement, that of `1`.
* `cor_residues`: all this for rational stakes, in one statement.

The theorem on finitely many hands is the hypothesis `hF`.

**The bound.** The differences `w_ℓ = v_ℓ - n V_ℓ` satisfy the recursion of the theorem on
alternating bids with the right sides `-δ_ℓ`. Multiplying by `d_ℓ w_ℓ` and summing, the products
telescope, and with `|δ_ℓ| ≤ 1/2` and `|δ_0| ≤ 1` this gives `∑ d_ℓ w_ℓ² ≤ s_K - 1`
(`ResAux.energy_le`). So the cut points are within a constant, which depends only on the stakes, of
`n` times those of the theorem on alternating bids (`ResAux.cuts_close`), and for large `n` the
latter, times `N`, can be subtracted (`ResAux.shift_back`).
-/

open Finset

noncomputable section

namespace VNOpen.Raise

open ResAux

variable {K : ℕ} {s : ℕ → ℝ}

/-! ## The equations and the recursion `(fin-rec)` -/

/-- The equations of the theorem on finitely many hands, `σ_ℓ b_ℓ = d_ℓ v_ℓ` (`1 ≤ ℓ ≤ K`) and
`σ_ℓ f_ℓ = (s_ℓ - s_{ℓ-2}) (b_{ℓ-1} + v_{ℓ-1})` (`2 ≤ ℓ ≤ K`), with the conventions `Y_{K+1} = C_K`
and `T_{K+1} = n`. -/
structure CutEqs (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  Y_last : Y (K + 1) = C K
  T_last : T (K + 1) = n
  eq1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ
  eq2 : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K →
    sig s ℓ * fF A Y C T ℓ = (s ℓ - s (ℓ - 2)) * (bF A Y C (ℓ - 1) + vF n T (ℓ - 1))

/-- The `K + 1` numbers `T_0 - A` (for `ℓ = 0`) and `T_ℓ - ζ_ℓ` (for `1 ≤ ℓ ≤ K`). -/
def offset (n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then T0 n s Y - A else (T ℓ : ℝ) - zeta n s Y C T ℓ

/-- `v_ℓ = n - T_ℓ` for `ℓ ≥ 1`, and `v_0 = n - T_0`. -/
def vF0 (n : ℕ) (s : ℕ → ℝ) (Y T : ℕ → ℕ) (ℓ : ℕ) : ℝ := (n : ℝ) - TR n s Y T ℓ

lemma CutEqs.of {n A : ℕ} {Y C T : ℕ → ℕ} (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) :
    CutEqs K n s A Y C T := ⟨ho.Y_last, ho.T_last, hc.eq1, hc.eq2⟩

section solution

variable {n A : ℕ} {Y C T : ℕ → ℕ}

namespace ResAux

lemma offset_zero : offset n s A Y C T 0 = T0 n s Y - A := by simp [offset]

lemma offset_pos {ℓ : ℕ} (h : 1 ≤ ℓ) : offset n s A Y C T ℓ = (T ℓ : ℝ) - zeta n s Y C T ℓ := by
  unfold offset; rw [ite_eq_right (by omega)]

lemma vF0_zero : vF0 n s Y T 0 = n - T0 n s Y := by simp [vF0, TR]

lemma vF0_pos {ℓ : ℕ} (h : 1 ≤ ℓ) : vF0 n s Y T ℓ = (n : ℝ) - T ℓ := by
  unfold vF0 TR; rw [ite_eq_right (by omega)]

lemma vF0_eq_vF {ℓ : ℕ} (h : 1 ≤ ℓ) : vF0 n s Y T ℓ = vF n T ℓ := vF0_pos h

end ResAux

namespace CutEqs

lemma vF0_last (h : CutEqs K n s A Y C T) : vF0 n s Y T (K + 1) = 0 := by
  rw [vF0_pos (by omega), h.T_last, sub_self]

/-- `b_ℓ = d_ℓ v_ℓ / σ_ℓ`. -/
lemma b_eq (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    bF A Y C ℓ = d s ℓ / sig s ℓ * vF0 n s Y T ℓ := by
  have h3 := (hs.sig_pos h1 h2).ne'
  have h4 := h.eq1 ℓ h1 h2
  rw [vF0_eq_vF h1]
  field_simp
  linear_combination h4

/-- `A = d_1 v_1 / σ_1`. -/
lemma A_eq (hs : Stakes K s) (h : CutEqs K n s A Y C T) :
    (A : ℝ) = d s 1 / sig s 1 * vF0 n s Y T 1 := by
  rw [← h.b_eq hs le_rfl hs.one_le]; simp [bF]

/-- `T_ℓ = n - v_ℓ`. -/
lemma T_eq {ℓ : ℕ} (h1 : 1 ≤ ℓ) : (T ℓ : ℝ) = n - vF0 n s Y T ℓ := by
  rw [vF0_pos h1]; ring

/-- `Y_{ℓ+1} = n - 2 s_{ℓ-1} v_{ℓ-1} / σ_ℓ` for `1 ≤ ℓ ≤ K`. -/
lemma Y_eq (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    (Y (ℓ + 1) : ℝ) = n - 2 * s (ℓ - 1) / sig s ℓ * vF0 n s Y T (ℓ - 1) := by
  have h3 := (hs.sig_pos h1 h2).ne'
  have h4 := hs.sig_sub_d ℓ
  rcases h1.lt_or_eq with h5 | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 from rfl] at h4 ⊢
    have h6 := h.eq2 (m + 2) (by omega) h2
    simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl] at h6
    unfold fF at h6
    simp only [show m + 2 - 1 = m + 1 from rfl] at h6
    have h7 := h.eq1 (m + 1) (by omega) (by omega)
    rw [vF0_eq_vF (by omega)]
    have h8 : (T (m + 1) : ℝ) = n - vF n T (m + 1) := by unfold vF; ring
    rw [h8] at h6
    have e1 : sig s (m + 2) = s (m + 1) + s (m + 2) := rfl
    have e2 : sig s (m + 1) = s m + s (m + 1) := rfl
    have e3 : d s (m + 1) = s (m + 1) - s m := rfl
    field_simp
    rw [e1] at h6 ⊢
    rw [e2, e3] at h7
    linear_combination h6 - h7
  · simp only [Nat.sub_self, hs.zero] at h4 ⊢
    rw [vF0_zero]
    unfold T0
    field_simp
    linear_combination (-(n : ℝ)) * h4

/-- `C_ℓ = Y_{ℓ+1} + d_{ℓ+1} v_{ℓ+1} / σ_{ℓ+1}` for `1 ≤ ℓ ≤ K` (with `v_{K+1} = 0`). -/
lemma C_eq (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    (C ℓ : ℝ) = Y (ℓ + 1) + d s (ℓ + 1) / sig s (ℓ + 1) * vF0 n s Y T (ℓ + 1) := by
  rcases h2.lt_or_eq with h3 | rfl
  · rw [← h.b_eq hs (by omega) h3]
    unfold bF
    rw [ite_eq_right (by omega)]
    simp
  · rw [h.vF0_last, h.Y_last]; ring

end CutEqs

/-- **The recursion `(fin-rec)`**:
`v_ℓ + s_ℓ d_{ℓ+1} v_{ℓ+1} / (d_ℓ σ_{ℓ+1}) - s_{ℓ-1} v_{ℓ-1} / σ_ℓ = ζ_ℓ - T_ℓ` for `1 ≤ ℓ ≤ K`,
with `v_0 = n - T_0` and `v_{K+1} = 0`. -/
theorem fin_rec (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    vF0 n s Y T ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * vF0 n s Y T (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * vF0 n s Y T (ℓ - 1) = zeta n s Y C T ℓ - T ℓ := by
  have h3 := (hs.sig_pos h1 h2).ne'
  have h4 := (hs.d_pos h1 h2).ne'
  have h5 := h.Y_eq hs h1 h2
  have h6 := h.C_eq hs h1 h2
  have h7 : TR n s Y T (ℓ - 1) = n - vF0 n s Y T (ℓ - 1) := by unfold vF0; ring
  have h8 := CutEqs.T_eq (n := n) (s := s) (Y := Y) (T := T) h1
  unfold zeta
  rw [h6, h5, h7, h8]
  have e1 : sig s ℓ = s (ℓ - 1) + s ℓ := rfl
  have e2 : d s ℓ = s ℓ - s (ℓ - 1) := rfl
  have e3 : s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * vF0 n s Y T (ℓ + 1) =
      s ℓ * (d s (ℓ + 1) / sig s (ℓ + 1) * vF0 n s Y T (ℓ + 1)) / d s ℓ := by
    field_simp
  rw [e3]
  generalize d s (ℓ + 1) / sig s (ℓ + 1) * vF0 n s Y T (ℓ + 1) = u
  field_simp
  rw [e1] at *
  rw [e2] at *
  ring

end solution

/-! ## Solving the recursion from `ℓ = K` downwards -/

/-- The error terms that are collected when the recursion is solved from `ℓ = K` downwards, in `m`
steps, as the continued fraction `gf` is evaluated. -/
def elimErrF (s δ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, ℓ => δ ℓ
  | m + 1, ℓ => δ ℓ - s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * elimErrF s δ m (ℓ + 1) /
      (1 + gf s m (ℓ + 1))

/-- `ε_K = δ_K` and `ε_ℓ = δ_ℓ - s_ℓ d_{ℓ+1} ε_{ℓ+1} / (d_ℓ σ_{ℓ+1} (1 + g_{ℓ+1}))` for `ℓ < K`. -/
def elimErr (s : ℕ → ℝ) (K : ℕ) (δ : ℕ → ℝ) (ℓ : ℕ) : ℝ := elimErrF s δ (K - ℓ) ℓ

/-- The solution of the recursion with the right sides `-δ_ℓ`, with `w_0 = -d_1 w_1 / σ_1 - δ_0`:
`w_1 = -(δ_0 / σ_1 + ε_1) / (1 + g_1 + d_1 / σ_1²)` and
`w_ℓ = (s_{ℓ-1} w_{ℓ-1} / σ_ℓ - ε_ℓ) / (1 + g_ℓ)`. -/
def elimSol (s : ℕ → ℝ) (K : ℕ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => d s 1 / sig s 1 *
      ((δ 0 / sig s 1 + elimErr s K δ 1) / (1 + g s K 1 + d s 1 / sig s 1 ^ 2)) - δ 0
  | 1 => -((δ 0 / sig s 1 + elimErr s K δ 1) / (1 + g s K 1 + d s 1 / sig s 1 ^ 2))
  | ℓ + 2 => if ℓ + 2 ≤ K then
      (s (ℓ + 1) / sig s (ℓ + 2) * elimSol s K δ (ℓ + 1) - elimErr s K δ (ℓ + 2)) /
        (1 + g s K (ℓ + 2))
      else 0

namespace ResAux

lemma elimErr_last (δ : ℕ → ℝ) : elimErr s K δ K = δ K := by simp [elimErr, elimErrF]

lemma elimErr_rec (δ : ℕ → ℝ) {ℓ : ℕ} (h : ℓ < K) : elimErr s K δ ℓ =
    δ ℓ - s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * elimErr s K δ (ℓ + 1) /
      (1 + g s K (ℓ + 1)) := by
  unfold elimErr g
  obtain ⟨m, hm⟩ : ∃ m, K - ℓ = m + 1 := ⟨K - ℓ - 1, by omega⟩
  rw [hm, show K - (ℓ + 1) = m by omega]
  rfl

/-- A solution of the recursion with the right sides `-δ_ℓ` satisfies
`(1 + g_ℓ) w_ℓ = s_{ℓ-1} w_{ℓ-1} / σ_ℓ - ε_ℓ` for `1 ≤ ℓ ≤ K`. -/
theorem solve_down (hs : Stakes K s) {w δ : ℕ → ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      (1 + g s K ℓ) * w ℓ = s (ℓ - 1) / sig s ℓ * w (ℓ - 1) - elimErr s K δ ℓ := by
  have key : ∀ m ℓ, 1 ≤ ℓ → K = ℓ + m →
      (1 + g s K ℓ) * w ℓ = s (ℓ - 1) / sig s ℓ * w (ℓ - 1) - elimErr s K δ ℓ := by
    intro m
    induction m with
    | zero =>
      intro ℓ h1 h2
      have h3 : K = ℓ := by omega
      subst h3
      have h4 := hrec K h1 le_rfl
      rw [hlast] at h4
      rw [Stakes.g_last, elimErr_last]
      linear_combination h4
    | succ m ih =>
      intro ℓ h1 h2
      have h3 := ih (ℓ + 1) (by omega) (by omega)
      have h4 := hrec ℓ h1 (by omega)
      have h5 : (1 + g s K (ℓ + 1)) ≠ 0 := by
        have := hs.g_nonneg (ℓ := ℓ + 1) (by omega); positivity
      simp only [Nat.add_sub_cancel] at h3
      have h6 : w (ℓ + 1) = (s ℓ / sig s (ℓ + 1) * w ℓ - elimErr s K δ (ℓ + 1)) /
          (1 + g s K (ℓ + 1)) := by
        rw [eq_div_iff h5]; linear_combination h3
      rw [elimErr_rec δ (by omega), Stakes.g_rec (by omega)]
      rw [h6] at h4
      have e : s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) *
          ((s ℓ / sig s (ℓ + 1) * w ℓ - elimErr s K δ (ℓ + 1)) / (1 + g s K (ℓ + 1))) =
          a s ℓ / (1 + g s K (ℓ + 1)) * w ℓ -
          s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * elimErr s K δ (ℓ + 1) /
            (1 + g s K (ℓ + 1)) := by
        unfold a; ring
      rw [e] at h4
      linear_combination h4
  intro ℓ h1 h2
  exact key (K - ℓ) ℓ h1 (by omega)

/-- `w_0 = -d_1 w_1 / σ_1 - δ_0` closes the recursion:
`(1 + g_1 + d_1 / σ_1²) w_1 = -δ_0 / σ_1 - ε_1`. -/
theorem solve_first (hs : Stakes K s) {w δ : ℕ → ℝ} {x : ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ)
    (h0 : w 0 = x - d s 1 / sig s 1 * w 1 - δ 0) :
    (1 + g s K 1 + d s 1 / sig s 1 ^ 2) * w 1 = (x - δ 0) / sig s 1 - elimErr s K δ 1 := by
  have h1 := solve_down hs hlast hrec 1 le_rfl hs.one_le
  have h2 := (hs.sig_pos le_rfl hs.one_le).ne'
  simp only [Nat.sub_self, hs.zero, h0] at h1
  have e : d s 1 / sig s 1 ^ 2 = 1 / sig s 1 * (d s 1 / sig s 1) := by field_simp
  rw [e]
  linear_combination h1

lemma first_divisor_pos (hs : Stakes K s) : 0 < 1 + g s K 1 + d s 1 / sig s 1 ^ 2 := by
  have h1 := hs.sig_pos le_rfl hs.one_le
  have h2 := hs.d_pos le_rfl hs.one_le
  have h3 := hs.g_nonneg (ℓ := 1) le_rfl
  positivity

lemma divisor_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) : 0 < 1 + g s K ℓ := by
  have := hs.g_nonneg h1; linarith

/-- The solution is unique. -/
theorem eq_elimSol (hs : Stakes K s) {w δ : ℕ → ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ)
    (h0 : w 0 = -(d s 1 / sig s 1 * w 1) - δ 0) :
    ∀ ℓ, ℓ ≤ K + 1 → w ℓ = elimSol s K δ ℓ := by
  have hK := hs.one_le
  have h1 : w 1 = elimSol s K δ 1 := by
    have h2 := solve_first (x := 0) hs hlast hrec (by rw [h0]; ring)
    have h3 := (first_divisor_pos hs).ne'
    show w 1 = -((δ 0 / sig s 1 + elimErr s K δ 1) / (1 + g s K 1 + d s 1 / sig s 1 ^ 2))
    rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero, ← neg_div, eq_div_iff h3]
    linear_combination h2
  intro ℓ
  induction ℓ with
  | zero =>
    intro _
    show w 0 = d s 1 / sig s 1 *
      ((δ 0 / sig s 1 + elimErr s K δ 1) / (1 + g s K 1 + d s 1 / sig s 1 ^ 2)) - δ 0
    rw [h0, h1]
    show -(d s 1 / sig s 1 *
      -((δ 0 / sig s 1 + elimErr s K δ 1) / (1 + g s K 1 + d s 1 / sig s 1 ^ 2))) - δ 0 = _
    ring
  | succ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | h2
    · exact h1
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    show w (p + 2) = if p + 2 ≤ K then
      (s (p + 1) / sig s (p + 2) * elimSol s K δ (p + 1) - elimErr s K δ (p + 2)) /
        (1 + g s K (p + 2)) else 0
    split_ifs with h3
    · have h4 := solve_down hs hlast hrec (p + 2) (by omega) h3
      have h5 := (divisor_pos hs (ℓ := p + 2) (by omega)).ne'
      simp only [show p + 2 - 1 = p + 1 from rfl] at h4
      rw [← ih (by omega), eq_div_iff h5]
      linear_combination h4
    · have h4 : p + 2 = K + 1 := by omega
      rw [h4]; exact hlast

lemma elimErrF_congr {δ δ' : ℕ → ℝ} : ∀ m ℓ, (∀ i, ℓ ≤ i → i ≤ ℓ + m → δ i = δ' i) →
    elimErrF s δ m ℓ = elimErrF s δ' m ℓ := by
  intro m
  induction m with
  | zero => intro ℓ h; exact h ℓ le_rfl (by omega)
  | succ m ih =>
    intro ℓ h
    show δ ℓ - _ = δ' ℓ - _
    rw [ih (ℓ + 1) fun i h1 h2 => h i (by omega) (by omega), h ℓ le_rfl (by omega)]

lemma elimErr_congr {δ δ' : ℕ → ℝ} (h : ∀ i, i ≤ K → δ i = δ' i) {ℓ : ℕ} (hℓ : ℓ ≤ K) :
    elimErr s K δ ℓ = elimErr s K δ' ℓ :=
  elimErrF_congr (K - ℓ) ℓ fun i _ h2 => h i (by omega)

lemma elimErrF_linear (x x' : ℝ) (δ δ' : ℕ → ℝ) : ∀ m ℓ,
    elimErrF s (fun i => x * δ i + x' * δ' i) m ℓ =
      x * elimErrF s δ m ℓ + x' * elimErrF s δ' m ℓ := by
  intro m
  induction m with
  | zero => intro ℓ; rfl
  | succ m ih =>
    intro ℓ
    show x * δ ℓ + x' * δ' ℓ - _ = x * (δ ℓ - _) + x' * (δ' ℓ - _)
    rw [ih (ℓ + 1)]; ring

/-- `ε_ℓ` is a linear function of the right sides. -/
lemma elimErr_linear (x x' : ℝ) (δ δ' : ℕ → ℝ) (ℓ : ℕ) :
    elimErr s K (fun i => x * δ i + x' * δ' i) ℓ = x * elimErr s K δ ℓ + x' * elimErr s K δ' ℓ :=
  elimErrF_linear x x' δ δ' _ _

/-- The solution depends only on `δ_0, …, δ_K`. -/
lemma elimSol_congr (hK : 1 ≤ K) {δ δ' : ℕ → ℝ} (h : ∀ i, i ≤ K → δ i = δ' i) (ℓ : ℕ) :
    elimSol s K δ ℓ = elimSol s K δ' ℓ := by
  have e1 := elimErr_congr (s := s) h hK
  have e0 := h 0 (by omega)
  induction ℓ with
  | zero =>
    show d s 1 / sig s 1 * ((δ 0 / sig s 1 + elimErr s K δ 1) / _) - δ 0 =
      d s 1 / sig s 1 * ((δ' 0 / sig s 1 + elimErr s K δ' 1) / _) - δ' 0
    rw [e1, e0]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · show -((δ 0 / sig s 1 + elimErr s K δ 1) / _) = -((δ' 0 / sig s 1 + elimErr s K δ' 1) / _)
      rw [e1, e0]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      show (if p + 2 ≤ K then
          (s (p + 1) / sig s (p + 2) * elimSol s K δ (p + 1) - elimErr s K δ (p + 2)) / _ else 0) =
        if p + 2 ≤ K then
          (s (p + 1) / sig s (p + 2) * elimSol s K δ' (p + 1) - elimErr s K δ' (p + 2)) / _ else 0
      split_ifs with h3
      · rw [ih, elimErr_congr h h3]
      · rfl

/-- The solution is a linear function of the right sides. -/
lemma elimSol_linear (x x' : ℝ) (δ δ' : ℕ → ℝ) (ℓ : ℕ) :
    elimSol s K (fun i => x * δ i + x' * δ' i) ℓ = x * elimSol s K δ ℓ + x' * elimSol s K δ' ℓ := by
  induction ℓ with
  | zero =>
    show d s 1 / sig s 1 * (((x * δ 0 + x' * δ' 0) / sig s 1 + elimErr s K _ 1) / _) -
      (x * δ 0 + x' * δ' 0) =
      x * (d s 1 / sig s 1 * ((δ 0 / sig s 1 + elimErr s K δ 1) / _) - δ 0) +
      x' * (d s 1 / sig s 1 * ((δ' 0 / sig s 1 + elimErr s K δ' 1) / _) - δ' 0)
    rw [elimErr_linear]; ring
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · show -(((x * δ 0 + x' * δ' 0) / sig s 1 + elimErr s K _ 1) / _) =
        x * -((δ 0 / sig s 1 + elimErr s K δ 1) / _) +
          x' * -((δ' 0 / sig s 1 + elimErr s K δ' 1) / _)
      rw [elimErr_linear]; ring
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      show (if p + 2 ≤ K then
          (s (p + 1) / sig s (p + 2) * elimSol s K _ (p + 1) - elimErr s K _ (p + 2)) / _ else 0) =
        x * (if p + 2 ≤ K then
          (s (p + 1) / sig s (p + 2) * elimSol s K δ (p + 1) - elimErr s K δ (p + 2)) / _ else 0) +
        x' * (if p + 2 ≤ K then
          (s (p + 1) / sig s (p + 2) * elimSol s K δ' (p + 1) - elimErr s K δ' (p + 2)) / _ else 0)
      split_ifs with h3
      · rw [ih, elimErr_linear]; ring
      · ring

end ResAux

/-! ## The cut points as functions of `n` and the `K + 1` numbers -/

namespace ResAux

/-- `c_ℓ - β_{ℓ+1} = 1 - 2 s_{ℓ-1} V_{ℓ-1} / σ_ℓ` for `1 ≤ ℓ ≤ K`. -/
lemma y_formula (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    c s K ℓ - β s K (ℓ + 1) = 1 - 2 * s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1) := by
  have h3 := (hs.sig_pos h1 h2).ne'
  have h4 := hs.sig_sub_d ℓ
  rcases h1.lt_or_eq with h5 | rfl
  · have h6 := F_sub_β hs (ℓ := ℓ) (by omega) h2
    have h7 : F s K ℓ = β s K (ℓ - 1) + c s K ℓ - t s K (ℓ - 1) - β s K (ℓ + 1) := by
      unfold F; rw [ite_eq_right (by omega)]
    rw [h7] at h6
    unfold t at h6
    have e : d s ℓ * V s K (ℓ - 1) / sig s ℓ =
        V s K (ℓ - 1) - 2 * s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1) := by
      field_simp
      linear_combination (-(V s K (ℓ - 1))) * h4
    rw [e] at h6
    linear_combination h6
  · have h6 := sig_mul_F1 hs
    unfold F at h6
    rw [ite_eq_left rfl] at h6
    simp only [Nat.sub_self, hs.zero] at h4 ⊢
    rw [V_zero]
    field_simp
    linear_combination h6 - h4

section affine

variable {n A : ℕ} {Y C T : ℕ → ℕ}

/-- The differences `v_ℓ - n V_ℓ`. -/
def devV (K n : ℕ) (s : ℕ → ℝ) (Y T : ℕ → ℕ) (ℓ : ℕ) : ℝ := vF0 n s Y T ℓ - n * V s K ℓ

lemma devV_last (hs : Stakes K s) (h : CutEqs K n s A Y C T) : devV K n s Y T (K + 1) = 0 := by
  unfold devV; rw [h.vF0_last, V_last hs]; ring

lemma devV_rec (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    devV K n s Y T ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * devV K n s Y T (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1) = -offset n s A Y C T ℓ := by
  have h3 := fin_rec hs h h1 h2
  have h4 := V_rec hs h1 h2
  rw [offset_pos h1]
  unfold devV
  linear_combination h3 - (n : ℝ) * h4

lemma devV_zero (hs : Stakes K s) (h : CutEqs K n s A Y C T) :
    devV K n s Y T 0 = -(d s 1 / sig s 1 * devV K n s Y T 1) - offset n s A Y C T 0 := by
  have h1 := h.A_eq hs
  rw [offset_zero]
  unfold devV
  rw [vF0_zero, V_zero]
  unfold β
  linear_combination -h1

/-- `A = n β_1 + d_1 w_1 / σ_1`. -/
lemma A_affine (hs : Stakes K s) (h : CutEqs K n s A Y C T) :
    (A : ℝ) = n * β s K 1 + d s 1 / sig s 1 * devV K n s Y T 1 := by
  rw [h.A_eq hs]; unfold devV β; ring

/-- `T_ℓ = n t_ℓ - w_ℓ`. -/
lemma T_affine {ℓ : ℕ} (h1 : 1 ≤ ℓ) : (T ℓ : ℝ) = n * t s K ℓ - devV K n s Y T ℓ := by
  rw [CutEqs.T_eq (n := n) (s := s) (Y := Y) h1]; unfold devV t; ring

/-- `Y_{ℓ+1} = n (c_ℓ - β_{ℓ+1}) - 2 s_{ℓ-1} w_{ℓ-1} / σ_ℓ`. -/
lemma Y_affine (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    (Y (ℓ + 1) : ℝ) = n * (c s K ℓ - β s K (ℓ + 1)) -
      2 * s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1) := by
  rw [h.Y_eq hs h1 h2, y_formula hs h1 h2]; unfold devV; ring

/-- `C_ℓ = n c_ℓ - 2 s_{ℓ-1} w_{ℓ-1} / σ_ℓ + d_{ℓ+1} w_{ℓ+1} / σ_{ℓ+1}`. -/
lemma C_affine (hs : Stakes K s) (h : CutEqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    (C ℓ : ℝ) = n * c s K ℓ - 2 * s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1) +
      d s (ℓ + 1) / sig s (ℓ + 1) * devV K n s Y T (ℓ + 1) := by
  rw [h.C_eq hs h1 h2, Y_affine hs h h1 h2]; unfold devV β; ring

end affine

end ResAux

/-! ## The remark: the cut points are determined by `n` and the `K + 1` numbers -/

section remark

variable {n A : ℕ} {Y C T : ℕ → ℕ}

/-- **The remark before the corollary: the recursion solved from `ℓ = K` downwards.** Let cut points
satisfy the equations of the theorem on finitely many hands, and let `δ_0 = T_0 - A` and
`δ_ℓ = T_ℓ - ζ_ℓ` (`offset`). Then `v_ℓ` is given by `v_{ℓ-1}`, with the positive divisor `1 + g_ℓ`,
where `g_ℓ` is the continued fraction of the theorem on alternating bids and the error term `ε_ℓ`
(`elimErr`) is given by `δ_ℓ, …, δ_K`; for `ℓ = 1`, where `v_0 = n - A - δ_0` and
`A = d_1 v_1 / σ_1`, this gives `v_1`, with a positive divisor; and the other cut points follow. -/
theorem remark_solve (hs : Stakes K s) (h : CutEqs K n s A Y C T) :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → 0 < 1 + g s K ℓ ∧
      (1 + g s K ℓ) * vF0 n s Y T ℓ =
        s (ℓ - 1) / sig s ℓ * vF0 n s Y T (ℓ - 1) - elimErr s K (offset n s A Y C T) ℓ) ∧
    vF0 n s Y T 0 = n - A - offset n s A Y C T 0 ∧ (A : ℝ) = d s 1 * vF0 n s Y T 1 / sig s 1 ∧
    0 < 1 + g s K 1 + d s 1 / sig s 1 ^ 2 ∧
    (1 + g s K 1 + d s 1 / sig s 1 ^ 2) * vF0 n s Y T 1 =
      (n - offset n s A Y C T 0) / sig s 1 - elimErr s K (offset n s A Y C T) 1 ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (T ℓ : ℝ) = n - vF0 n s Y T ℓ ∧
      (Y (ℓ + 1) : ℝ) = n - 2 * s (ℓ - 1) * vF0 n s Y T (ℓ - 1) / sig s ℓ ∧
      (C ℓ : ℝ) = Y (ℓ + 1) + d s (ℓ + 1) * vF0 n s Y T (ℓ + 1) / sig s (ℓ + 1) := by
  have hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → vF0 n s Y T ℓ +
      s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * vF0 n s Y T (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * vF0 n s Y T (ℓ - 1) = -offset n s A Y C T ℓ := by
    intro ℓ h1 h2
    rw [fin_rec hs h h1 h2, offset_pos h1]; ring
  have hv0 : vF0 n s Y T 0 = n - A - offset n s A Y C T 0 := by rw [vF0_zero, offset_zero]; ring
  have hA := h.A_eq hs
  refine ⟨fun ℓ h1 h2 => ⟨divisor_pos hs h1, solve_down hs h.vF0_last hrec ℓ h1 h2⟩, hv0,
    by rw [hA]; ring, first_divisor_pos hs,
    solve_first hs h.vF0_last hrec (by rw [hv0, hA]), fun ℓ h1 h2 => ⟨CutEqs.T_eq h1, ?_, ?_⟩⟩
  · rw [h.Y_eq hs h1 h2]; ring
  · rw [h.C_eq hs h1 h2]; ring

/-- **The cut points are affine functions of `n` and the `K + 1` numbers** `δ_0 = T_0 - A` and
`δ_ℓ = T_ℓ - ζ_ℓ`: they are `n` times the cut points of the theorem on alternating bids plus linear
functions of these numbers (`elimSol` is linear by `ResAux.elimSol_linear`). -/
theorem remark_affine (hs : Stakes K s) (h : CutEqs K n s A Y C T) :
    (A : ℝ) = n * β s K 1 + d s 1 / sig s 1 * elimSol s K (offset n s A Y C T) 1 ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      (Y (ℓ + 1) : ℝ) = n * (c s K ℓ - β s K (ℓ + 1)) -
        2 * s (ℓ - 1) / sig s ℓ * elimSol s K (offset n s A Y C T) (ℓ - 1) ∧
      (C ℓ : ℝ) = n * c s K ℓ - 2 * s (ℓ - 1) / sig s ℓ * elimSol s K (offset n s A Y C T) (ℓ - 1) +
        d s (ℓ + 1) / sig s (ℓ + 1) * elimSol s K (offset n s A Y C T) (ℓ + 1) ∧
      (T ℓ : ℝ) = n * t s K ℓ - elimSol s K (offset n s A Y C T) ℓ := by
  have hw := eq_elimSol hs (devV_last hs h) (fun ℓ h1 h2 => devV_rec hs h h1 h2) (devV_zero hs h)
  refine ⟨?_, fun ℓ h1 h2 => ⟨?_, ?_, ?_⟩⟩
  · rw [← hw 1 (by omega)]; exact A_affine hs h
  · rw [← hw (ℓ - 1) (by omega)]; exact Y_affine hs h h1 h2
  · rw [← hw (ℓ - 1) (by omega), ← hw (ℓ + 1) (by omega)]; exact C_affine hs h h1 h2
  · rw [← hw ℓ (by omega)]; exact T_affine h1

/-- **The cut points are determined by `n` and the `K + 1` numbers** `T_0 - A` and `T_ℓ - ζ_ℓ`. -/
theorem remark_determined (hs : Stakes K s) {A' : ℕ} {Y' C' T' : ℕ → ℕ} (h : CutEqs K n s A Y C T)
    (h' : CutEqs K n s A' Y' C' T') (h0 : T0 n s Y - A = T0 n s Y' - A')
    (hd : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      (T ℓ : ℝ) - zeta n s Y C T ℓ = T' ℓ - zeta n s Y' C' T' ℓ) :
    A = A' ∧ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Y (ℓ + 1) = Y' (ℓ + 1) ∧ C ℓ = C' ℓ ∧ T ℓ = T' ℓ := by
  have hδ : ∀ ℓ, ℓ ≤ K → offset n s A Y C T ℓ = offset n s A' Y' C' T' ℓ := by
    intro ℓ hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | h1
    · rw [offset_zero, offset_zero, h0]
    · rw [offset_pos h1, offset_pos h1, hd ℓ h1 hℓ]
  have hsol : elimSol s K (offset n s A Y C T) = elimSol s K (offset n s A' Y' C' T') :=
    funext fun ℓ => elimSol_congr hs.one_le hδ ℓ
  obtain ⟨a1, a2⟩ := remark_affine hs h
  obtain ⟨b1, b2⟩ := remark_affine hs h'
  rw [hsol, ← b1] at a1
  refine ⟨by exact_mod_cast a1, fun ℓ h1 h2 => ?_⟩
  obtain ⟨p1, p2, p3⟩ := a2 ℓ h1 h2
  obtain ⟨q1, q2, q3⟩ := b2 ℓ h1 h2
  rw [hsol, ← q1] at p1
  rw [hsol, ← q2] at p2
  rw [hsol, ← q3] at p3
  exact ⟨by exact_mod_cast p1, by exact_mod_cast p2, by exact_mod_cast p3⟩

end remark

/-! ## The energy bound -/

namespace ResAux

/-- Multiplying the recursion by `d_ℓ w_ℓ` and summing, the products telescope. -/
lemma energy (hs : Stakes K s) {w δ : ℕ → ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ) :
    ∑ ℓ ∈ Icc 1 K, (d s ℓ * w ℓ ^ 2 + d s ℓ * (δ ℓ * w ℓ)) = d s 1 / sig s 1 * w 0 * w 1 := by
  let P : ℕ → ℝ := fun ℓ => s ℓ * d s (ℓ + 1) * w ℓ * w (ℓ + 1) / sig s (ℓ + 1)
  have key : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      d s ℓ * w ℓ ^ 2 + d s ℓ * (δ ℓ * w ℓ) = P (ℓ - 1) - P ℓ := by
    intro ℓ h1 h2
    have h3 := hrec ℓ h1 h2
    have h5 := (hs.d_pos h1 h2).ne'
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3 ⊢
    simp only [P]
    have e : s (m + 1) * d s (m + 1 + 1) * w (m + 1) * w (m + 1 + 1) / sig s (m + 1 + 1) =
        d s (m + 1) * w (m + 1) * (s (m + 1) * d s (m + 1 + 1) /
          (d s (m + 1) * sig s (m + 1 + 1)) * w (m + 1 + 1)) := by
      field_simp
    rw [e]
    linear_combination (d s (m + 1) * w (m + 1)) * h3
  have hsum : ∀ n, n ≤ K →
      ∑ ℓ ∈ Icc 1 n, (d s ℓ * w ℓ ^ 2 + d s ℓ * (δ ℓ * w ℓ)) = P 0 - P n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_Icc_succ_top (by omega), ih (by omega), key (n + 1) (by omega) hn]
      simp
  rw [hsum K le_rfl]
  have h1 : P K = 0 := by simp only [P]; rw [hlast]; simp
  have h2 : P 0 = d s 1 / sig s 1 * w 0 * w 1 := by
    simp only [P, hs.zero, zero_add]; ring
  rw [h1, h2]; ring

lemma two_le_sig (hs : Stakes K s) : 2 ≤ sig s 1 := by
  have h1 := hs.one_le_s hs.one_le
  have h2 : sig s 1 = s 0 + s 1 := rfl
  rw [h2, hs.zero]; linarith

/-- If the right sides are bounded by `1/2`, and `δ_0` by `1`, then `∑ d_ℓ w_ℓ² ≤ ∑ d_ℓ`
(`= s_K - 1`). -/
lemma energy_le (hs : Stakes K s) {w δ : ℕ → ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ)
    (h0 : w 0 = -(d s 1 / sig s 1 * w 1) - δ 0) (hδ0 : |δ 0| ≤ 1)
    (hδ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |δ ℓ| ≤ 1 / 2) :
    ∑ ℓ ∈ Icc 1 K, d s ℓ * w ℓ ^ 2 ≤ ∑ ℓ ∈ Icc 1 K, d s ℓ := by
  have hE := energy hs hlast hrec
  have hK := hs.one_le
  have hσ := two_le_sig hs
  have hd1 := hs.d_pos le_rfl hK
  rw [sum_add_distrib] at hE
  -- the boundary term
  have hB : d s 1 / sig s 1 * w 0 * w 1 ≤ d s 1 / 2 * |w 1| := by
    have e : d s 1 / sig s 1 * w 0 * w 1 =
        -((d s 1 / sig s 1) ^ 2 * w 1 ^ 2) - d s 1 / sig s 1 * (δ 0 * w 1) := by rw [h0]; ring
    have e1 : 0 ≤ (d s 1 / sig s 1) ^ 2 * w 1 ^ 2 := by positivity
    have e2 : -(δ 0 * w 1) ≤ |w 1| := by
      calc -(δ 0 * w 1) ≤ |δ 0 * w 1| := neg_le_abs _
        _ = |δ 0| * |w 1| := abs_mul _ _
        _ ≤ 1 * |w 1| := mul_le_mul_of_nonneg_right hδ0 (abs_nonneg _)
        _ = |w 1| := one_mul _
    have e3 : 0 ≤ d s 1 / sig s 1 := by positivity
    have e4 : d s 1 / sig s 1 ≤ d s 1 / 2 := div_le_div_of_nonneg_left hd1.le (by norm_num) hσ
    have e5 : d s 1 / sig s 1 * -(δ 0 * w 1) ≤ d s 1 / 2 * |w 1| :=
      (mul_le_mul_of_nonneg_left e2 e3).trans (mul_le_mul_of_nonneg_right e4 (abs_nonneg _))
    rw [e]; linarith
  have hB' : d s 1 / 2 * |w 1| ≤ ∑ ℓ ∈ Icc 1 K, d s ℓ / 2 * |w ℓ| := by
    refine single_le_sum (f := fun ℓ => d s ℓ / 2 * |w ℓ|) (fun ℓ hℓ => ?_)
      (mem_Icc.2 ⟨le_rfl, hK⟩)
    rw [mem_Icc] at hℓ
    have := hs.d_pos hℓ.1 hℓ.2
    positivity
  -- the sum of the right sides
  have hS : -∑ ℓ ∈ Icc 1 K, d s ℓ * (δ ℓ * w ℓ) ≤ ∑ ℓ ∈ Icc 1 K, d s ℓ / 2 * |w ℓ| := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun ℓ hℓ => ?_
    rw [mem_Icc] at hℓ
    have h1 := hs.d_pos hℓ.1 hℓ.2
    have h2 : -(δ ℓ * w ℓ) ≤ 1 / 2 * |w ℓ| := by
      calc -(δ ℓ * w ℓ) ≤ |δ ℓ * w ℓ| := neg_le_abs _
        _ = |δ ℓ| * |w ℓ| := abs_mul _ _
        _ ≤ 1 / 2 * |w ℓ| := mul_le_mul_of_nonneg_right (hδ ℓ hℓ.1 hℓ.2) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 h1.le
    linarith
  -- `d |w| ≤ d (w² + 1) / 2`
  have hA : ∑ ℓ ∈ Icc 1 K, d s ℓ / 2 * |w ℓ| + ∑ ℓ ∈ Icc 1 K, d s ℓ / 2 * |w ℓ| ≤
      (∑ ℓ ∈ Icc 1 K, d s ℓ * w ℓ ^ 2) / 2 + (∑ ℓ ∈ Icc 1 K, d s ℓ) / 2 := by
    rw [← sum_add_distrib, sum_div, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun ℓ hℓ => ?_
    rw [mem_Icc] at hℓ
    have h1 := hs.d_pos hℓ.1 hℓ.2
    have h2 : 2 * |w ℓ| ≤ w ℓ ^ 2 + 1 := by
      have := sq_nonneg (|w ℓ| - 1)
      have h3 : |w ℓ| ^ 2 = w ℓ ^ 2 := sq_abs _
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 h1.le
    linarith
  linarith

/-- A bound for the solutions, which depends only on the stakes. -/
def bd (s : ℕ → ℝ) (K : ℕ) : ℝ := 2 + ∑ ℓ ∈ Icc 1 K, (∑ m ∈ Icc 1 K, d s m) / d s ℓ

lemma sum_d_nonneg (hs : Stakes K s) : 0 ≤ ∑ m ∈ Icc 1 K, d s m :=
  sum_nonneg fun _ hm => (hs.d_pos (mem_Icc.1 hm).1 (mem_Icc.1 hm).2).le

lemma bd_pos (hs : Stakes K s) : 0 < bd s K := by
  have : 0 ≤ ∑ ℓ ∈ Icc 1 K, (∑ m ∈ Icc 1 K, d s m) / d s ℓ :=
    sum_nonneg fun ℓ hℓ => div_nonneg (sum_d_nonneg hs)
      (hs.d_pos (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2).le
  unfold bd; linarith

lemma w_le (hs : Stakes K s) {w δ : ℕ → ℝ} (hlast : w (K + 1) = 0)
    (hrec : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → w ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * w (ℓ + 1) -
      s (ℓ - 1) / sig s ℓ * w (ℓ - 1) = -δ ℓ)
    (h0 : w 0 = -(d s 1 / sig s 1 * w 1) - δ 0) (hδ0 : |δ 0| ≤ 1)
    (hδ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |δ ℓ| ≤ 1 / 2) :
    ∀ ℓ, ℓ ≤ K + 1 → |w ℓ| ≤ bd s K := by
  have hE := energy_le hs hlast hrec h0 hδ0 hδ
  have key : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |w ℓ| ≤ bd s K - 1 := by
    intro ℓ h1 h2
    have hd := hs.d_pos h1 h2
    have hmem : ℓ ∈ Icc 1 K := mem_Icc.2 ⟨h1, h2⟩
    have e1 : d s ℓ * w ℓ ^ 2 ≤ ∑ m ∈ Icc 1 K, d s m := by
      refine le_trans ?_ hE
      refine single_le_sum (f := fun m => d s m * w m ^ 2) (fun m hm => ?_) hmem
      have := hs.d_pos (mem_Icc.1 hm).1 (mem_Icc.1 hm).2
      positivity
    have e2 : w ℓ ^ 2 ≤ (∑ m ∈ Icc 1 K, d s m) / d s ℓ := by
      rw [le_div_iff₀ hd]; linarith
    have e3 : (∑ m ∈ Icc 1 K, d s m) / d s ℓ ≤ ∑ ℓ ∈ Icc 1 K, (∑ m ∈ Icc 1 K, d s m) / d s ℓ :=
      single_le_sum (f := fun ℓ => (∑ m ∈ Icc 1 K, d s m) / d s ℓ)
        (fun m hm => div_nonneg (sum_d_nonneg hs)
          (hs.d_pos (mem_Icc.1 hm).1 (mem_Icc.1 hm).2).le) hmem
    have e4 : |w ℓ| ≤ 1 + w ℓ ^ 2 := by
      have := sq_nonneg (|w ℓ| - 1)
      have h3 : |w ℓ| ^ 2 = w ℓ ^ 2 := sq_abs _
      nlinarith [abs_nonneg (w ℓ)]
    unfold bd; linarith
  intro ℓ hℓ
  rcases Nat.eq_zero_or_pos ℓ with rfl | h1
  · have hK := hs.one_le
    have e1 := key 1 le_rfl hK
    have hσ := two_le_sig hs
    have hd1 := hs.d_pos le_rfl hK
    have e2 : d s 1 / sig s 1 ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : sig s 1 - d s 1 = 2 * s 0 := hs.sig_sub_d 1
      rw [hs.zero] at this; linarith
    have e3 : 0 ≤ d s 1 / sig s 1 := by positivity
    rw [h0]
    calc |-(d s 1 / sig s 1 * w 1) - δ 0| ≤ |-(d s 1 / sig s 1 * w 1)| + |δ 0| := abs_sub _ _
      _ = d s 1 / sig s 1 * |w 1| + |δ 0| := by rw [abs_neg, abs_mul, abs_of_nonneg e3]
      _ ≤ 1 * |w 1| + 1 := add_le_add (mul_le_mul_of_nonneg_right e2 (abs_nonneg _)) hδ0
      _ ≤ bd s K := by linarith
  · rcases hℓ.lt_or_eq with h2 | rfl
    · linarith [key ℓ h1 (by omega)]
    · rw [hlast, abs_zero]; exact (bd_pos hs).le

end ResAux

/-! ## The distance of the cut points from those of the theorem on alternating bids -/

namespace ResAux

section bounds

variable {n A : ℕ} {Y C T : ℕ → ℕ}

lemma ratio_le (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    0 ≤ 2 * s (ℓ - 1) / sig s ℓ ∧ 2 * s (ℓ - 1) / sig s ℓ ≤ 1 := by
  have h3 := hs.sig_pos h1 h2
  have h4 := hs.s_pos (ℓ := ℓ - 1) (by omega)
  have h5 := hs.sig_sub_d ℓ
  have h6 := hs.d_pos h1 h2
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h3]; linarith

lemma ratio_d_le (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    0 ≤ d s ℓ / sig s ℓ ∧ d s ℓ / sig s ℓ ≤ 1 := by
  have h3 := hs.sig_pos h1 h2
  have h4 := hs.s_pos (ℓ := ℓ - 1) (by omega)
  have h5 := hs.sig_sub_d ℓ
  have h6 := hs.d_pos h1 h2
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h3]; linarith

lemma abs_mul_le {r x B : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hx : |x| ≤ B) : |r * x| ≤ B := by
  rw [abs_mul, abs_of_nonneg h0]
  calc r * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |x| := one_mul _
    _ ≤ B := hx

/-- The cut points are within a constant, which depends only on the stakes, of `n` times the cut
points of the theorem on alternating bids. -/
lemma cuts_close (hs : Stakes K s) (h : CutEqs K n s A Y C T) (h0 : |offset n s A Y C T 0| ≤ 1)
    (hδ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |offset n s A Y C T ℓ| ≤ 1 / 2) :
    |(A : ℝ) - n * β s K 1| ≤ 2 * bd s K ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |(Y (ℓ + 1) : ℝ) - n * (c s K ℓ - β s K (ℓ + 1))| ≤ 2 * bd s K) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |(C ℓ : ℝ) - n * c s K ℓ| ≤ 2 * bd s K) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |(T ℓ : ℝ) - n * t s K ℓ| ≤ 2 * bd s K) := by
  have hw := w_le hs (devV_last hs h) (fun ℓ h1 h2 => devV_rec hs h h1 h2) (devV_zero hs h) h0 hδ
  have hK := hs.one_le
  have hb := bd_pos hs
  refine ⟨?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
  · rw [A_affine hs h, add_sub_cancel_left]
    have := abs_mul_le (ratio_d_le hs le_rfl hK).1 (ratio_d_le hs le_rfl hK).2 (hw 1 (by omega))
    linarith
  · rw [Y_affine hs h h1 h2, sub_sub_cancel_left, abs_neg]
    have := abs_mul_le (ratio_le hs h1 h2).1 (ratio_le hs h1 h2).2 (hw (ℓ - 1) (by omega))
    linarith
  · rw [C_affine hs h h1 h2]
    have e1 := abs_mul_le (ratio_le hs h1 h2).1 (ratio_le hs h1 h2).2 (hw (ℓ - 1) (by omega))
    have e2 : |d s (ℓ + 1) / sig s (ℓ + 1) * devV K n s Y T (ℓ + 1)| ≤ bd s K := by
      rcases h2.lt_or_eq with h3 | rfl
      · exact abs_mul_le (ratio_d_le hs (by omega) h3).1 (ratio_d_le hs (by omega) h3).2
          (hw (ℓ + 1) (by omega))
      · rw [devV_last hs h, mul_zero, abs_zero]; exact hb.le
    have e3 : (n : ℝ) * c s K ℓ - 2 * s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1) +
        d s (ℓ + 1) / sig s (ℓ + 1) * devV K n s Y T (ℓ + 1) - n * c s K ℓ =
        d s (ℓ + 1) / sig s (ℓ + 1) * devV K n s Y T (ℓ + 1) -
          2 * s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1) := by ring
    rw [e3]
    have e4 := abs_sub (d s (ℓ + 1) / sig s (ℓ + 1) * devV K n s Y T (ℓ + 1))
      (2 * s (ℓ - 1) / sig s ℓ * devV K n s Y T (ℓ - 1))
    linarith
  · rw [T_affine (K := K) (s := s) (n := n) (Y := Y) h1, sub_sub_cancel_left, abs_neg]
    have := hw ℓ (by omega)
    linarith

end bounds

end ResAux

/-! ## Subtracting the cut points of the theorem, for large `n` -/

namespace ResAux

lemma t_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < t s K ℓ := by
  induction ℓ, h1 using Nat.le_induction with
  | base => exact (β_one_pos hs).trans (β_one_lt_t_one hs)
  | succ m hm ih => exact (ih (by omega)).trans (t_lt_succ hs hm (by omega))

lemma y_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < c s K ℓ - β s K (ℓ + 1) := by
  rcases h1.lt_or_eq with h | rfl
  · exact (t_pos hs (ℓ := ℓ - 1) (by omega) (by omega)).trans (t_lt_y hs (by omega) h2)
  · exact (β_one_pos hs).trans (β_one_lt_y hs)

lemma c_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < c s K ℓ := by
  have h3 := y_pos hs h1 h2
  have h4 := β_nonneg hs (ℓ := ℓ + 1) (by omega) (by omega)
  linarith

lemma eventually_lt_mul {γ : ℝ} (hγ : 0 < γ) (R : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, R < n * γ :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hγ).eventually_gt_atTop R

/-- Conditions on `n` under which the cut points at `n + N` remain in order when the cut points of
the theorem, times `N`, are subtracted. -/
structure Large (K : ℕ) (s : ℕ → ℝ) (R : ℝ) (n : ℕ) : Prop where
  A_pos : R < n * β s K 1
  Y_pos : ∀ ℓ ∈ Icc 1 K, R < n * (c s K ℓ - β s K (ℓ + 1))
  C_pos : ∀ ℓ ∈ Icc 1 K, R < n * c s K ℓ
  T_pos : ∀ ℓ ∈ Icc 1 K, R < n * t s K ℓ
  A_Y : 2 * R < n * (c s K 1 - β s K 2 - β s K 1)
  T_Y : ∀ ℓ ∈ Ico 1 K, 2 * R < n * (c s K (ℓ + 1) - β s K (ℓ + 2) - t s K ℓ)
  Y_C : ∀ ℓ ∈ Ico 1 K, 2 * R < n * β s K (ℓ + 1)
  C_T : ∀ ℓ ∈ Icc 1 K, 2 * R < n * (t s K ℓ - c s K ℓ)
  T_n : 2 * R < n * (1 - t s K K)

lemma eventually_large (hs : Stakes K s) (R : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, Large K s R n := by
  have e1 := eventually_lt_mul (β_one_pos hs) R
  have e2 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Icc 1 K, R < n * (c s K ℓ - β s K (ℓ + 1)) :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ =>
      eventually_lt_mul (y_pos hs (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2) R
  have e3 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Icc 1 K, R < n * c s K ℓ :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ =>
      eventually_lt_mul (c_pos hs (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2) R
  have e4 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Icc 1 K, R < n * t s K ℓ :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ =>
      eventually_lt_mul (t_pos hs (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2) R
  have e5 := eventually_lt_mul (sub_pos.2 (β_one_lt_y hs)) (2 * R)
  have e6 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Ico 1 K,
      2 * R < n * (c s K (ℓ + 1) - β s K (ℓ + 2) - t s K ℓ) :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ => by
      refine eventually_lt_mul (sub_pos.2 ?_) _
      have := t_lt_y hs (ℓ := ℓ + 1) (by have := (mem_Ico.1 hℓ).1; omega)
        (by have := (mem_Ico.1 hℓ).2; omega)
      simpa using this
  have e7 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Ico 1 K, 2 * R < n * β s K (ℓ + 1) :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ =>
      eventually_lt_mul (β_pos hs (by omega) (by have := (mem_Ico.1 hℓ).2; omega)) _
  have e8 : ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ ∈ Icc 1 K, 2 * R < n * (t s K ℓ - c s K ℓ) :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ =>
      eventually_lt_mul (sub_pos.2 (c_lt_t hs (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2)) _
  have e9 := eventually_lt_mul (sub_pos.2 (t_K_lt_one hs)) (2 * R)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with n h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- For large `n` the cut points of a solution at `n + N` remain in order when the cut points of the
theorem, times `N`, are subtracted. -/
lemma shift_back (hs : Stakes K s) {N A₀ : ℕ} {Y₀ C₀ T₀ : ℕ → ℕ} (h₀ : CutsTimes K s N A₀ Y₀ C₀ T₀)
    {n A : ℕ} {Y C T : ℕ → ℕ} (hn : Large K s (2 * bd s K) n) (ho : Order K (n + N) A Y C T)
    (h : CutEqs K (n + N) s A Y C T) (h0 : |offset (n + N) s A Y C T 0| ≤ 1)
    (hδ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |offset (n + N) s A Y C T ℓ| ≤ 1 / 2) :
    Shift K s N (A - A₀) (fun m => Y m - Y₀ m) (fun ℓ => C ℓ - C₀ ℓ) (fun ℓ => T ℓ - T₀ ℓ) A Y C T ∧
      Order K n (A - A₀) (fun m => Y m - Y₀ m) (fun ℓ => C ℓ - C₀ ℓ) (fun ℓ => T ℓ - T₀ ℓ) := by
  obtain ⟨kA, kY, kC, kT⟩ := cuts_close hs h h0 hδ
  have hK := hs.one_le
  set R : ℝ := 2 * bd s K with hR
  push_cast at kA kY kC kT
  -- the differences are close to `n` times the cut points
  have lA : |((A : ℝ) - A₀) - n * β s K 1| ≤ R := by
    rw [h₀.A_eq]; convert kA using 2; ring
  have lY : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      |((Y (ℓ + 1) : ℝ) - Y₀ (ℓ + 1)) - n * (c s K ℓ - β s K (ℓ + 1))| ≤ R := by
    intro ℓ h1 h2
    rw [h₀.Y_eq ℓ h1 h2]; convert kY ℓ h1 h2 using 2; ring
  have lC : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |((C ℓ : ℝ) - C₀ ℓ) - n * c s K ℓ| ≤ R := by
    intro ℓ h1 h2
    rw [h₀.C_eq ℓ h1 h2]; convert kC ℓ h1 h2 using 2; ring
  have lT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → |((T ℓ : ℝ) - T₀ ℓ) - n * t s K ℓ| ≤ R := by
    intro ℓ h1 h2
    rw [h₀.T_eq ℓ h1 (by omega)]; convert kT ℓ h1 h2 using 2; ring
  have hTl : T₀ (K + 1) = N := by
    have := h₀.T_eq (K + 1) (by omega) le_rfl
    rw [t_last hs, mul_one] at this
    exact_mod_cast this
  -- the subtractions are honest
  have mA : A₀ ≤ A := by
    have h1 := (abs_le.1 lA).1
    have h2 := hn.A_pos
    have : (A₀ : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have mY : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → Y₀ (ℓ + 1) ≤ Y (ℓ + 1) := by
    intro ℓ h1 h2
    have h3 := (abs_le.1 (lY ℓ h1 h2)).1
    have h4 := hn.Y_pos ℓ (mem_Icc.2 ⟨h1, h2⟩)
    have : (Y₀ (ℓ + 1) : ℝ) ≤ Y (ℓ + 1) := by linarith
    exact_mod_cast this
  have mC : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → C₀ ℓ ≤ C ℓ := by
    intro ℓ h1 h2
    have h3 := (abs_le.1 (lC ℓ h1 h2)).1
    have h4 := hn.C_pos ℓ (mem_Icc.2 ⟨h1, h2⟩)
    have : (C₀ ℓ : ℝ) ≤ C ℓ := by linarith
    exact_mod_cast this
  have mT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 → T₀ ℓ ≤ T ℓ := by
    intro ℓ h1 h2
    rcases h2.lt_or_eq with h3 | rfl
    · have h3 := (abs_le.1 (lT ℓ h1 (by omega))).1
      have h4 := hn.T_pos ℓ (mem_Icc.2 ⟨h1, by omega⟩)
      have : (T₀ ℓ : ℝ) ≤ T ℓ := by linarith
      exact_mod_cast this
    · rw [hTl, ho.T_last]; omega
  have cA : ((A - A₀ : ℕ) : ℝ) = A - A₀ := Nat.cast_sub mA
  have cY : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ((Y (ℓ + 1) - Y₀ (ℓ + 1) : ℕ) : ℝ) = Y (ℓ + 1) - Y₀ (ℓ + 1) :=
    fun ℓ h1 h2 => Nat.cast_sub (mY ℓ h1 h2)
  have cC : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ((C ℓ - C₀ ℓ : ℕ) : ℝ) = C ℓ - C₀ ℓ :=
    fun ℓ h1 h2 => Nat.cast_sub (mC ℓ h1 h2)
  have cT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 → ((T ℓ - T₀ ℓ : ℕ) : ℝ) = T ℓ - T₀ ℓ :=
    fun ℓ h1 h2 => Nat.cast_sub (mT ℓ h1 h2)
  refine ⟨⟨?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩,
    ⟨?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, ?_, fun ℓ h1 h2 => ?_, ?_, ?_⟩⟩
  · rw [cA, h₀.A_eq]; ring
  · rw [cY ℓ h1 h2, h₀.Y_eq ℓ h1 h2]; ring
  · rw [cC ℓ h1 h2, h₀.C_eq ℓ h1 h2]; ring
  · rw [cT ℓ h1 h2, h₀.T_eq ℓ h1 h2]; ring
  · have h3 := (abs_le.1 lA).2
    have h4 := (abs_le.1 (lY 1 le_rfl hK)).1
    have h5 := hn.A_Y
    have h6 := cY 1 le_rfl hK
    simp only [show 1 + 1 = 2 from rfl] at h4 h6
    have : ((A - A₀ : ℕ) : ℝ) < ((Y 2 - Y₀ 2 : ℕ) : ℝ) := by
      rw [cA, h6]; linarith
    exact_mod_cast this
  · have h3 := (abs_le.1 (lT ℓ h1 (by omega))).2
    have h4 := (abs_le.1 (lY (ℓ + 1) (by omega) (by omega))).1
    have h5 := hn.T_Y ℓ (mem_Ico.2 ⟨h1, h2⟩)
    have h6 := cY (ℓ + 1) (by omega) (by omega)
    simp only [show ℓ + 1 + 1 = ℓ + 2 from rfl] at h4 h6
    have : ((T ℓ - T₀ ℓ : ℕ) : ℝ) < ((Y (ℓ + 2) - Y₀ (ℓ + 2) : ℕ) : ℝ) := by
      rw [cT ℓ h1 (by omega), h6]; linarith
    exact_mod_cast this
  · have h3 := (abs_le.1 (lY ℓ h1 (by omega))).2
    have h4 := (abs_le.1 (lC ℓ h1 (by omega))).1
    have h5 := hn.Y_C ℓ (mem_Ico.2 ⟨h1, h2⟩)
    have : ((Y (ℓ + 1) - Y₀ (ℓ + 1) : ℕ) : ℝ) < ((C ℓ - C₀ ℓ : ℕ) : ℝ) := by
      rw [cC ℓ h1 (by omega), cY ℓ h1 (by omega)]; linarith
    exact_mod_cast this
  · have h3 := h₀.Y_eq K hK le_rfl
    have h4 := h₀.C_eq K hK le_rfl
    rw [β_last hs, sub_zero, ← h4] at h3
    have h5 : Y₀ (K + 1) = C₀ K := by exact_mod_cast h3
    simp only [h5, ho.Y_last]
  · have h3 := (abs_le.1 (lC ℓ h1 h2)).2
    have h4 := (abs_le.1 (lT ℓ h1 h2)).1
    have h5 := hn.C_T ℓ (mem_Icc.2 ⟨h1, h2⟩)
    have : ((C ℓ - C₀ ℓ : ℕ) : ℝ) < ((T ℓ - T₀ ℓ : ℕ) : ℝ) := by
      rw [cC ℓ h1 h2, cT ℓ h1 (by omega)]; linarith
    exact_mod_cast this
  · have h3 := (abs_le.1 (lT K hK le_rfl)).2
    have h5 := hn.T_n
    have h6 : (0 : ℝ) ≤ R := by have := bd_pos hs; rw [hR]; linarith
    have : ((T K - T₀ K : ℕ) : ℝ) < (n : ℝ) := by
      rw [cT K hK (by omega)]; linarith
    exact_mod_cast this
  · simp only [hTl, ho.T_last]; omega

end ResAux

/-! ## The corollary: conditions and equilibria -/

/-- The conditions of the theorem on finitely many hands for `n` hands dealt with replacement: the
order of the cut points, the equations and inequalities `Cond`, and `|T_0 - A| ≤ 1/2`. -/
structure CondR (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  order : Order K n A Y C T
  cond : Cond K n s A Y C T
  T0_le : |T0 n s Y - A| ≤ 1 / 2

/-- The conditions of the theorem on finitely many hands for a deck of `n` cards dealt without
replacement: the order of the cut points, the equations and inequalities `Cond`, and
`A ≤ T_0 ≤ A + 1`. -/
structure CondD (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  order : Order K n A Y C T
  cond : Cond K n s A Y C T
  le_T0 : (A : ℝ) ≤ T0 n s Y
  T0_le : T0 n s Y ≤ A + 1

/-- With `n` hands dealt with replacement, strategies of the form of the theorem on finitely many
hands (that is, with cut points in the order `Order`) form an equilibrium. -/
def GoodR (K : ℕ) (s : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (A : ℕ) (Y C T : ℕ → ℕ), Order K n A Y C T ∧
    (game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T))

/-- On a deck of `n` cards dealt without replacement, strategies of the form of the theorem on
finitely many hands (that is, with cut points in the order `Order`) form an equilibrium. -/
def GoodD (K : ℕ) (s : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ (A : ℕ) (Y C T : ℕ → ℕ), Order K n A Y C T ∧
    (game K s).IsEqW wD n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T))

namespace ResAux

lemma shift_add {N A A' : ℕ} {Y C T Y' C' T' : ℕ → ℕ} (h : CutsTimes K s N A' Y' C' T') :
    Shift K s N A Y C T (A + A') (Y + Y') (C + C') (T + T') :=
  ⟨by push_cast; rw [h.A_eq],
    fun ℓ h1 h2 => by rw [Pi.add_apply]; push_cast; rw [h.Y_eq ℓ h1 h2],
    fun ℓ h1 h2 => by rw [Pi.add_apply]; push_cast; rw [h.C_eq ℓ h1 h2],
    fun ℓ h1 h2 => by rw [Pi.add_apply]; push_cast; rw [h.T_eq ℓ h1 h2]⟩

end ResAux

/-- **Corollary `oq:cor:residues`, the shift.** Let `A' = N β_1`, `Y'_{ℓ+1} = N (c_ℓ - β_{ℓ+1})`,
`C'_ℓ = N c_ℓ` and `T'_ℓ = N t_ℓ` be natural numbers. If the cut points `A`, `Y`, `C`, `T` satisfy
the conditions of the theorem on finitely many hands for `n` hands, then the cut points `A + A'`,
`Y + Y'`, `C + C'`, `T + T'` satisfy them for `n + N` hands, with the same numbers `T_0 - A` and
`T_ℓ - ζ_ℓ`. -/
theorem cor_residues_shift (hs : Stakes K s) {N A' : ℕ} {Y' C' T' : ℕ → ℕ} (hN : 0 < N)
    (h : CutsTimes K s N A' Y' C' T') (n A : ℕ) (Y C T : ℕ → ℕ) :
    (CondR K n s A Y C T → CondR K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
    (CondD K n s A Y C T → CondD K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
    T0 (n + N) s (Y + Y') - (A + A' : ℕ) = T0 n s Y - A ∧
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
      ((T + T') ℓ : ℝ) - zeta (n + N) s (Y + Y') (C + C') (T + T') ℓ = T ℓ - zeta n s Y C T ℓ := by
  have hsh : Shift K s N A Y C T (A + A') (Y + Y') (C + C') (T + T') := shift_add h
  have e := hsh.T0_sub hs (n := n)
  refine ⟨fun hR => ?_, fun hD => ?_, e, fun ℓ h1 h2 => hsh.T_sub_zeta hs h1 h2⟩
  · exact ⟨hsh.order hs hN (WeakOrder.of_order hR.order), (hsh.cond_iff hs).2 hR.cond, by
      rw [e]; exact hR.T0_le⟩
  · refine ⟨hsh.order hs hN (WeakOrder.of_order hD.order), (hsh.cond_iff hs).2 hD.cond, ?_, ?_⟩
    · have := hD.le_T0; linarith
    · have := hD.T0_le; linarith

namespace ResAux

lemma back_aux (hs : Stakes K s) {N A' : ℕ} {Y' C' T' : ℕ → ℕ} (h : CutsTimes K s N A' Y' C' T')
    {n A : ℕ} {Y C T : ℕ → ℕ} (hn : Large K s (2 * bd s K) n) (ho : Order K (n + N) A Y C T)
    (hc : Cond K (n + N) s A Y C T) (h0 : |T0 (n + N) s Y - A| ≤ 1) :
    ∃ (A₁ : ℕ) (Y₁ C₁ T₁ : ℕ → ℕ), Order K n A₁ Y₁ C₁ T₁ ∧ Cond K n s A₁ Y₁ C₁ T₁ ∧
      T0 (n + N) s Y - A = T0 n s Y₁ - A₁ ∧ A = A₁ + A' ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
        Y (ℓ + 1) = Y₁ (ℓ + 1) + Y' (ℓ + 1) ∧ C ℓ = C₁ ℓ + C' ℓ ∧ T ℓ = T₁ ℓ + T' ℓ := by
  obtain ⟨h1, h2⟩ := shift_back hs h hn ho (CutEqs.of ho hc) (by rw [offset_zero]; exact h0)
    (fun ℓ h1 h2 => by rw [offset_pos h1]; exact hc.le ℓ h1 h2)
  refine ⟨_, _, _, _, h2, (h1.cond_iff hs).1 hc, h1.T0_sub hs, ?_, fun ℓ l1 l2 => ⟨?_, ?_, ?_⟩⟩
  · have e := h1.A_eq
    rw [← h.A_eq] at e
    exact_mod_cast e
  · have e := h1.Y_eq ℓ l1 l2
    rw [← h.Y_eq ℓ l1 l2] at e
    exact_mod_cast e
  · have e := h1.C_eq ℓ l1 l2
    rw [← h.C_eq ℓ l1 l2] at e
    exact_mod_cast e
  · have e := h1.T_eq ℓ l1 (by omega)
    rw [← h.T_eq ℓ l1 (by omega)] at e
    exact_mod_cast e

lemma condR_back (hs : Stakes K s) {N A' : ℕ} {Y' C' T' : ℕ → ℕ} (h : CutsTimes K s N A' Y' C' T')
    {n A : ℕ} {Y C T : ℕ → ℕ} (hn : Large K s (2 * bd s K) n) (hR : CondR K (n + N) s A Y C T) :
    ∃ (A₁ : ℕ) (Y₁ C₁ T₁ : ℕ → ℕ), CondR K n s A₁ Y₁ C₁ T₁ ∧ A = A₁ + A' ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
        Y (ℓ + 1) = Y₁ (ℓ + 1) + Y' (ℓ + 1) ∧ C ℓ = C₁ ℓ + C' ℓ ∧ T ℓ = T₁ ℓ + T' ℓ := by
  obtain ⟨A₁, Y₁, C₁, T₁, h1, h2, h3, h4⟩ := back_aux hs h hn hR.order hR.cond
    (hR.T0_le.trans (by norm_num))
  exact ⟨A₁, Y₁, C₁, T₁, ⟨h1, h2, by rw [← h3]; exact hR.T0_le⟩, h4⟩

lemma condD_back (hs : Stakes K s) {N A' : ℕ} {Y' C' T' : ℕ → ℕ} (h : CutsTimes K s N A' Y' C' T')
    {n A : ℕ} {Y C T : ℕ → ℕ} (hn : Large K s (2 * bd s K) n) (hD : CondD K (n + N) s A Y C T) :
    ∃ (A₁ : ℕ) (Y₁ C₁ T₁ : ℕ → ℕ), CondD K n s A₁ Y₁ C₁ T₁ ∧ A = A₁ + A' ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
        Y (ℓ + 1) = Y₁ (ℓ + 1) + Y' (ℓ + 1) ∧ C ℓ = C₁ ℓ + C' ℓ ∧ T ℓ = T₁ ℓ + T' ℓ := by
  have k1 := hD.le_T0
  have k2 := hD.T0_le
  obtain ⟨A₁, Y₁, C₁, T₁, h1, h2, h3, h4⟩ := back_aux hs h hn hD.order hD.cond
    (abs_le.2 ⟨by linarith, by linarith⟩)
  exact ⟨A₁, Y₁, C₁, T₁, ⟨h1, h2, by linarith, by linarith⟩, h4⟩

end ResAux

/-- **The shift is onto for large `n`.** There is `n₀` such that for `n ≥ n₀` all cut points that
satisfy the conditions of the theorem on finitely many hands for `n + N` hands are cut points that
satisfy them for `n` hands, increased by `N β_1`, `N (c_ℓ - β_{ℓ+1})`, `N c_ℓ` and `N t_ℓ`. With
`cor_residues_shift` this is the bijection of the proof of Corollary `oq:cor:residues`. -/
theorem cor_residues_bijection (hs : Stakes K s) {N A' : ℕ} {Y' C' T' : ℕ → ℕ}
    (h : CutsTimes K s N A' Y' C' T') : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (A : ℕ) (Y C T : ℕ → ℕ),
    (CondR K (n + N) s A Y C T → ∃ (A₁ : ℕ) (Y₁ C₁ T₁ : ℕ → ℕ),
      CondR K n s A₁ Y₁ C₁ T₁ ∧ A = A₁ + A' ∧ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
        Y (ℓ + 1) = Y₁ (ℓ + 1) + Y' (ℓ + 1) ∧ C ℓ = C₁ ℓ + C' ℓ ∧ T ℓ = T₁ ℓ + T' ℓ) ∧
    (CondD K (n + N) s A Y C T → ∃ (A₁ : ℕ) (Y₁ C₁ T₁ : ℕ → ℕ),
      CondD K n s A₁ Y₁ C₁ T₁ ∧ A = A₁ + A' ∧ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K →
        Y (ℓ + 1) = Y₁ (ℓ + 1) + Y' (ℓ + 1) ∧ C ℓ = C₁ ℓ + C' ℓ ∧ T ℓ = T₁ ℓ + T' ℓ) := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (eventually_large hs (2 * bd s K))
  exact ⟨n₀, fun n hn A Y C T => ⟨condR_back hs h (hn₀ n hn), condD_back hs h (hn₀ n hn)⟩⟩

/-! ## The corollary: residue classes -/

namespace ResAux

/-- A property of the numbers `n ≥ n₀` with the period `N` holds exactly on a union of residue
classes. -/
lemma residue_classes {P : ℕ → Prop} {N n₀ : ℕ} (hN : 0 < N)
    (h : ∀ n, n₀ ≤ n → (P n ↔ P (n + N))) :
    ∃ R ⊆ range N, ∀ n, n₀ ≤ n → (P n ↔ n % N ∈ R) := by
  classical
  have key : ∀ k n, n₀ ≤ n → (P n ↔ P (n + k * N)) := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [ih n hn, h (n + k * N) (by omega), show n + k * N + N = n + (k + 1) * N by ring]
  refine ⟨(range N).filter fun r => P (n₀ * N + r), filter_subset _ _, fun n hn => ?_⟩
  have hr : n % N < N := Nat.mod_lt n hN
  have hdiv : N * (n / N) + n % N = n := Nat.div_add_mod n N
  have hn0 : n₀ ≤ n₀ * N := Nat.le_mul_of_pos_right n₀ hN
  rw [mem_filter, mem_range]
  simp only [hr, true_and]
  rcases le_total (n / N) n₀ with hle | hle
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [key j n hn]
    have : n + j * N = n₀ * N + n % N := by
      calc n + j * N = N * (n / N) + n % N + j * N := by rw [hdiv]
        _ = (n / N + j) * N + n % N := by ring
        _ = n₀ * N + n % N := by rw [← hj]
    rw [this]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    rw [key j (n₀ * N + n % N) (by omega)]
    have : n₀ * N + n % N + j * N = n := by
      calc n₀ * N + n % N + j * N = N * (n₀ + j) + n % N := by ring
        _ = N * (n / N) + n % N := by rw [← hj]
        _ = n := hdiv
    rw [this]

end ResAux

section classes

variable (hF : ∀ (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ), Stakes K s → Order K n A Y C T →
      FiniteStatement K n s A Y C T)

include hF

/-- By the theorem on finitely many hands, strategies of its form form an equilibrium with
replacement if and only if some cut points satisfy its conditions. -/
lemma goodR_iff (hs : Stakes K s) (n : ℕ) :
    GoodR K s n ↔ ∃ (A : ℕ) (Y C T : ℕ → ℕ), CondR K n s A Y C T := by
  constructor
  · rintro ⟨A, Y, C, T, ho, he⟩
    obtain ⟨h1, h2⟩ := (hF K n s A Y C T hs ho).1.1 he
    exact ⟨A, Y, C, T, ho, h1, h2⟩
  · rintro ⟨A, Y, C, T, ho, h1, h2⟩
    exact ⟨A, Y, C, T, ho, (hF K n s A Y C T hs ho).1.2 ⟨h1, h2⟩⟩

/-- The same for decks. -/
lemma goodD_iff (hs : Stakes K s) (n : ℕ) :
    GoodD K s n ↔ ∃ (A : ℕ) (Y C T : ℕ → ℕ), CondD K n s A Y C T := by
  constructor
  · rintro ⟨A, Y, C, T, ho, he⟩
    obtain ⟨h1, h2, h3⟩ := (hF K n s A Y C T hs ho).2.1.1 he
    exact ⟨A, Y, C, T, ho, h1, h2, h3⟩
  · rintro ⟨A, Y, C, T, ho, h1, h2, h3⟩
    exact ⟨A, Y, C, T, ho, (hF K n s A Y C T hs ho).2.1.2 ⟨h1, h2, h3⟩⟩

/-- For every positive multiple `n` of `N` strategies of the form of the theorem on finitely many
hands form an equilibrium, with and without replacement. -/
lemma good_of_dvd (hs : Stakes K s) {N : ℕ} (hm : Multiples K s N) {n : ℕ} (hn : 0 < n)
    (hd : N ∣ n) : GoodR K s n ∧ GoodD K s n := by
  obtain ⟨ν, rfl⟩ := hd
  rw [mul_comm] at hn ⊢
  obtain ⟨A, Y, C, T, h⟩ := (hm.mul ν).cuts hs
  refine ⟨(goodR_iff hF hs _).2 ⟨A, Y, C, T, cuts_order hs hn h, cuts_cond hs h, ?_⟩,
    (goodD_iff hF hs _).2 ⟨A, Y, C, T, cuts_order hs hn h, cuts_cond hs h, ?_, ?_⟩⟩
  · rw [cuts_T0 hs h]; norm_num
  · rw [cuts_T0 hs h]
  · rw [cuts_T0 hs h]; linarith

/-- For every `n ≥ 2` for which `N` divides `n - 1` strategies of the form of the theorem on
finitely many hands form an equilibrium on the deck of `n` cards. -/
lemma goodD_of_dvd (hs : Stakes K s) {N : ℕ} (hm : Multiples K s N) {n : ℕ} (hn : 2 ≤ n)
    (hd : N ∣ n - 1) : GoodD K s n := by
  obtain ⟨ν, hν⟩ := hd
  obtain rfl : n = ν * N + 1 := by rw [mul_comm] at hν; omega
  have hM : 0 < ν * N := by omega
  obtain ⟨A, Y, C, T, h⟩ := (hm.mul ν).cuts hs
  refine (goodD_iff hF hs _).2 ⟨A, _, _, _, succ_order hs hM h, succ_cond hs h, ?_, ?_⟩
  · rw [succ_T0 hs h]; linarith
  · rw [succ_T0 hs h]

/-- **Corollary `oq:cor:residues`, the residue classes.** Let `N ≥ 1` be a common denominator of the
cut points of the theorem on alternating bids. There is `n₀` such that for `n ≥ n₀` strategies of
the form of the theorem on finitely many hands form an equilibrium with `n` hands if and only if
they do with `n + N` hands, both for hands dealt with replacement and for decks. So the numbers
`n ≥ n₀` with such an equilibrium are the members of a union of residue classes modulo `N`: with
replacement the classes of the numbers of a set `R` of numbers below `N`, which contains `0`, and
for decks those of a set `D`, which contains `0` and `1`. -/
theorem cor_residues_classes (hs : Stakes K s) {N : ℕ} (hN : 0 < N) (hm : Multiples K s N) :
    ∃ n₀ : ℕ,
      (∀ n, n₀ ≤ n → (GoodR K s n ↔ GoodR K s (n + N))) ∧
      (∀ n, n₀ ≤ n → (GoodD K s n ↔ GoodD K s (n + N))) ∧
      (∀ n, n₀ ≤ n → N ∣ n → GoodR K s n ∧ GoodD K s n) ∧
      (∀ n, n₀ ≤ n → N ∣ n - 1 → GoodD K s n) ∧
      ∃ R ⊆ range N, ∃ D ⊆ range N, 0 ∈ R ∧ 0 ∈ D ∧ 1 ∈ D ∧
        (∀ n, n₀ ≤ n → (GoodR K s n ↔ n % N ∈ R)) ∧ (∀ n, n₀ ≤ n → (GoodD K s n ↔ n % N ∈ D)) := by
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (eventually_large hs (2 * bd s K))
  have hN1 : 1 < N := hm.one_lt hs hN
  obtain ⟨A', Y', C', T', h⟩ := hm.cuts hs
  have pR : ∀ n, max n₁ 2 ≤ n → (GoodR K s n ↔ GoodR K s (n + N)) := by
    intro n hn
    rw [goodR_iff hF hs, goodR_iff hF hs]
    constructor
    · rintro ⟨A, Y, C, T, hR⟩
      exact ⟨_, _, _, _, (cor_residues_shift hs hN h n A Y C T).1 hR⟩
    · rintro ⟨A, Y, C, T, hR⟩
      obtain ⟨A₁, Y₁, C₁, T₁, h1, -⟩ := condR_back hs h (hn₁ n (by omega)) hR
      exact ⟨A₁, Y₁, C₁, T₁, h1⟩
  have pD : ∀ n, max n₁ 2 ≤ n → (GoodD K s n ↔ GoodD K s (n + N)) := by
    intro n hn
    rw [goodD_iff hF hs, goodD_iff hF hs]
    constructor
    · rintro ⟨A, Y, C, T, hD⟩
      exact ⟨_, _, _, _, (cor_residues_shift hs hN h n A Y C T).2.1 hD⟩
    · rintro ⟨A, Y, C, T, hD⟩
      obtain ⟨A₁, Y₁, C₁, T₁, h1, -⟩ := condD_back hs h (hn₁ n (by omega)) hD
      exact ⟨A₁, Y₁, C₁, T₁, h1⟩
  have c0 : ∀ n, max n₁ 2 ≤ n → N ∣ n → GoodR K s n ∧ GoodD K s n :=
    fun n hn hd => good_of_dvd hF hs hm (by omega) hd
  have c1 : ∀ n, max n₁ 2 ≤ n → N ∣ n - 1 → GoodD K s n :=
    fun n hn hd => goodD_of_dvd hF hs hm (by omega) hd
  obtain ⟨R, hR, hR'⟩ := residue_classes hN pR
  obtain ⟨D, hD, hD'⟩ := residue_classes hN pD
  have big : max n₁ 2 ≤ (max n₁ 2) * N := Nat.le_mul_of_pos_right _ hN
  have big' : max n₁ 2 ≤ (max n₁ 2) * N + 1 := big.trans (Nat.le_succ _)
  refine ⟨max n₁ 2, pR, pD, c0, c1, R, hR, D, hD, ?_, ?_, ?_, hR', hD'⟩
  · have := (hR' _ big).1 (c0 _ big (Dvd.intro_left _ rfl)).1
    simpa using this
  · have := (hD' _ big).1 (c0 _ big (Dvd.intro_left _ rfl)).2
    simpa using this
  · have := (hD' _ big').1 (c1 _ big' (by simp))
    rwa [add_comm _ 1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hN1] at this

end classes

/-! ## Rational stakes: the least common denominator of the cut points -/

namespace ResAux

/-- The rational numbers in `ℝ`. -/
abbrev QQ : Subfield ℝ := (Rat.castHom ℝ).fieldRange

lemma mem_QQ {x : ℝ} : x ∈ QQ ↔ ∃ q : ℚ, (q : ℝ) = x := RingHom.mem_fieldRange

section rational

variable (hq : ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, s ℓ = q)

include hq

lemma s_mem {ℓ : ℕ} (h : ℓ ≤ K) : s ℓ ∈ QQ := by
  obtain ⟨q, hq⟩ := hq ℓ h
  exact mem_QQ.2 ⟨q, hq.symm⟩

lemma d_mem {ℓ : ℕ} (h : ℓ ≤ K) : d s ℓ ∈ QQ :=
  QQ.sub_mem (s_mem hq h) (s_mem hq (by omega))

lemma sig_mem {ℓ : ℕ} (h : ℓ ≤ K) : sig s ℓ ∈ QQ :=
  QQ.add_mem (s_mem hq (by omega)) (s_mem hq h)

lemma a_mem {ℓ : ℕ} (h : ℓ < K) : a s ℓ ∈ QQ :=
  QQ.div_mem (QQ.mul_mem (QQ.pow_mem (s_mem hq h.le) 2) (d_mem hq h))
    (QQ.mul_mem (d_mem hq h.le) (QQ.pow_mem (sig_mem hq h) 2))

lemma gf_mem : ∀ m ℓ, ℓ + m ≤ K → gf s m ℓ ∈ QQ := by
  intro m
  induction m with
  | zero => intro ℓ _; exact QQ.zero_mem
  | succ m ih =>
    intro ℓ h
    exact QQ.div_mem (a_mem hq (by omega)) (QQ.add_mem QQ.one_mem (ih (ℓ + 1) (by omega)))

lemma g_mem {ℓ : ℕ} (h : ℓ ≤ K) : g s K ℓ ∈ QQ := gf_mem hq (K - ℓ) ℓ (by omega)

lemma V1_mem (hK : 1 ≤ K) : V1 s K ∈ QQ :=
  QQ.div_mem (sig_mem hq hK) (QQ.add_mem (QQ.mul_mem (QQ.pow_mem (sig_mem hq hK) 2)
    (QQ.add_mem QQ.one_mem (g_mem hq hK))) (d_mem hq hK))

lemma V_mem {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : V s K ℓ ∈ QQ := by
  induction ℓ, h1 using Nat.le_induction with
  | base => exact V1_mem hq h2
  | succ m hm ih =>
    rw [V_succ hm]
    have := ih (by omega)
    exact QQ.mul_mem (QQ.div_mem (QQ.mul_mem (QQ.mul_mem (g_mem hq (by omega))
      (d_mem hq (by omega))) (sig_mem hq h2)) (QQ.mul_mem (s_mem hq (by omega)) (d_mem hq h2))) this

lemma β_mem (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : β s K ℓ ∈ QQ := by
  rcases h2.lt_or_eq with h | rfl
  · exact QQ.div_mem (QQ.mul_mem (d_mem hq (by omega)) (V_mem hq h1 (by omega)))
      (sig_mem hq (by omega))
  · rw [β_last hs]; exact QQ.zero_mem

lemma t_mem {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : t s K ℓ ∈ QQ :=
  QQ.sub_mem QQ.one_mem (V_mem hq h1 h2)

lemma c_mem (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : c s K ℓ ∈ QQ := by
  have two : (2 : ℝ) ∈ QQ := by
    have := QQ.add_mem QQ.one_mem QQ.one_mem
    rwa [one_add_one_eq_two] at this
  rcases h1.lt_or_eq with h | rfl
  · rw [c_of_two_le h]
    refine QQ.add_mem (QQ.add_mem (QQ.sub_mem (t_mem hq (by omega) (by omega))
      (β_mem hq hs (by omega) (by omega))) (QQ.mul_mem (QQ.div_mem (QQ.mul_mem (QQ.mul_mem two
      (s_mem hq (by omega))) (QQ.add_mem (d_mem hq (by omega)) (d_mem hq h2))) (QQ.mul_mem
      (sig_mem hq (by omega)) (sig_mem hq h2))) (V_mem hq (by omega) (by omega))))
      (β_mem hq hs (by omega) (by omega))
  · rw [c_one]
    exact QQ.add_mem (QQ.div_mem (QQ.add_mem (d_mem hq h2) (QQ.mul_mem two
      (β_mem hq hs le_rfl (by omega)))) (sig_mem hq h2)) (β_mem hq hs (by omega) (by omega))

end rational

/-- Finitely many nonnegative rational numbers have a common denominator. -/
lemma common_denominator (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ QQ ∧ 0 ≤ x) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ F, ∃ m : ℕ, (N : ℝ) * x = m := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x F hx ih =>
    obtain ⟨N, hN, h⟩ := ih fun y hy => hF y (mem_insert_of_mem hy)
    obtain ⟨hxq, hx0⟩ := hF x (mem_insert_self x F)
    obtain ⟨q, rfl⟩ := mem_QQ.1 hxq
    have hq0 : 0 ≤ q := by exact_mod_cast hx0
    have hnum : ((q.num.toNat : ℕ) : ℚ) = q.num := by
      have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)
      exact_mod_cast this
    have hden : (q.den : ℚ) * q = q.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num q
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, fun y hy => ?_⟩
    rcases mem_insert.1 hy with rfl | hy
    · refine ⟨N * q.num.toNat, ?_⟩
      have : ((N * q.den : ℕ) : ℚ) * q = ((N * q.num.toNat : ℕ) : ℚ) := by
        push_cast
        rw [hnum, ← hden]; ring
      exact_mod_cast this
    · obtain ⟨m, hm⟩ := h y hy
      refine ⟨q.den * m, ?_⟩
      push_cast
      rw [← hm]; ring

end ResAux

/-- For rational stakes the cut points have a common denominator. -/
theorem exists_multiples (hs : Stakes K s) (hq : ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, s ℓ = q) :
    ∃ N, 0 < N ∧ Multiples K s N := by
  classical
  let F : Finset ℝ := insert (β s K 1) ((Icc 1 K).image (fun ℓ => c s K ℓ - β s K (ℓ + 1)) ∪
    ((Icc 1 K).image (fun ℓ => c s K ℓ) ∪ (Icc 1 K).image fun ℓ => t s K ℓ))
  have hF : ∀ x ∈ F, x ∈ ResAux.QQ ∧ 0 ≤ x := by
    intro x hx
    simp only [F, mem_insert, mem_union, mem_image, mem_Icc] at hx
    rcases hx with rfl | ⟨ℓ, ⟨h1, h2⟩, rfl⟩ | ⟨ℓ, ⟨h1, h2⟩, rfl⟩ | ⟨ℓ, ⟨h1, h2⟩, rfl⟩
    · exact ⟨ResAux.β_mem hq hs le_rfl (by omega), (β_one_pos hs).le⟩
    · exact ⟨ResAux.QQ.sub_mem (ResAux.c_mem hq hs h1 h2)
        (ResAux.β_mem hq hs (by omega) (by omega)), (ResAux.y_pos hs h1 h2).le⟩
    · exact ⟨ResAux.c_mem hq hs h1 h2, (ResAux.c_pos hs h1 h2).le⟩
    · exact ⟨ResAux.t_mem hq h1 h2, (ResAux.t_pos hs h1 h2).le⟩
  obtain ⟨N, hN, h⟩ := ResAux.common_denominator F hF
  refine ⟨N, hN, h _ (by simp [F]), fun ℓ h1 h2 => h _ ?_, fun ℓ h1 h2 => h _ ?_,
    fun ℓ h1 h2 => h _ ?_⟩
  · simp only [F, mem_insert, mem_union, mem_image, mem_Icc]
    exact Or.inr (Or.inl ⟨ℓ, ⟨h1, h2⟩, rfl⟩)
  · simp only [F, mem_insert, mem_union, mem_image, mem_Icc]
    exact Or.inr (Or.inr (Or.inl ⟨ℓ, ⟨h1, h2⟩, rfl⟩))
  · simp only [F, mem_insert, mem_union, mem_image, mem_Icc]
    exact Or.inr (Or.inr (Or.inr ⟨ℓ, ⟨h1, h2⟩, rfl⟩))

/-- The differences of common denominators are common denominators. -/
lemma Multiples.sub {M N : ℕ} (hs : Stakes K s) (hM : Multiples K s M) (hN : Multiples K s N)
    (h : N ≤ M) : Multiples K s (M - N) := by
  have key : ∀ x : ℝ, 0 ≤ x → (∃ m : ℕ, (M : ℝ) * x = m) → (∃ m : ℕ, (N : ℝ) * x = m) →
      ∃ m : ℕ, ((M - N : ℕ) : ℝ) * x = m := by
    rintro x hx ⟨m, hm⟩ ⟨m', hm'⟩
    have h1 : (N : ℝ) * x ≤ M * x := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx
    rw [hm, hm'] at h1
    have h2 : m' ≤ m := by exact_mod_cast h1
    refine ⟨m - m', ?_⟩
    rw [Nat.cast_sub h, Nat.cast_sub h2, ← hm, ← hm']; ring
  exact ⟨key _ (β_one_pos hs).le hM.mul_β hN.mul_β,
    fun ℓ h1 h2 => key _ (ResAux.y_pos hs h1 h2).le (hM.mul_y ℓ h1 h2) (hN.mul_y ℓ h1 h2),
    fun ℓ h1 h2 => key _ (ResAux.c_pos hs h1 h2).le (hM.mul_c ℓ h1 h2) (hN.mul_c ℓ h1 h2),
    fun ℓ h1 h2 => key _ (ResAux.t_pos hs h1 h2).le (hM.mul_t ℓ h1 h2) (hN.mul_t ℓ h1 h2)⟩

/-- The least common denominator of the cut points divides all the others. -/
theorem multiples_iff_dvd (hs : Stakes K s) {N : ℕ} (hN : IsLeast {M | 0 < M ∧ Multiples K s M} N)
    (M : ℕ) : Multiples K s M ↔ N ∣ M := by
  obtain ⟨⟨hN0, hNm⟩, hmin⟩ := hN
  constructor
  · intro hM
    have hle : M / N * N ≤ M := Nat.div_mul_le_self M N
    have h1 : Multiples K s (M - M / N * N) := hM.sub hs (hNm.mul (M / N)) hle
    have h2 : M - M / N * N = M % N := by
      have := Nat.div_add_mod' M N; omega
    rw [h2] at h1
    by_contra h3
    have h4 : 0 < M % N := Nat.pos_of_ne_zero fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have h5 : N ≤ M % N := hmin ⟨h4, h1⟩
    have h6 := Nat.mod_lt M hN0
    omega
  · rintro ⟨ν, rfl⟩
    rw [mul_comm]; exact hNm.mul ν

/-- For rational stakes the cut points have a least common denominator. -/
theorem exists_least_denominator (hs : Stakes K s) (hq : ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, s ℓ = q) :
    ∃ N, IsLeast {M | 0 < M ∧ Multiples K s M} N := by
  classical
  have h := exists_multiples hs hq
  exact ⟨Nat.find h, Nat.find_spec h, fun M hM => Nat.find_min' h hM⟩

/-- **Corollary `oq:cor:residues`.** Let the stakes be rational. Then the cut points of the theorem
on alternating bids have a least common denominator. Let `N` be any common denominator of them, in
particular the least.

If cut points satisfy the conditions of the theorem on finitely many hands for `n` hands (with or
without replacement), then the cut points increased by the natural numbers `A' = N β_1`,
`Y'_{ℓ+1} = N (c_ℓ - β_{ℓ+1})`, `C'_ℓ = N c_ℓ` and `T'_ℓ = N t_ℓ` (`CutsTimes`) satisfy them for
`n + N` hands, with the same numbers `T_0 - A` and `T_ℓ - ζ_ℓ`.

There is `n₀` such that the numbers `n ≥ n₀` of hands at which strategies of the form of the theorem
on finitely many hands form an equilibrium are the members of a union of residue classes modulo `N`,
which contains the class of `0` (with replacement and on decks) and, on decks dealt without
replacement, that of `1`. -/
theorem cor_residues
    (hF : ∀ (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ), Stakes K s → Order K n A Y C T →
      FiniteStatement K n s A Y C T)
    (hs : Stakes K s) (hq : ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, s ℓ = q) :
    (∃ N, IsLeast {M | 0 < M ∧ Multiples K s M} N) ∧
    ∀ N, 0 < N → Multiples K s N →
      (∃ A' Y' C' T', CutsTimes K s N A' Y' C' T') ∧
      (∀ A' Y' C' T', CutsTimes K s N A' Y' C' T' → ∀ (n A : ℕ) (Y C T : ℕ → ℕ),
        (CondR K n s A Y C T → CondR K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
        (CondD K n s A Y C T → CondD K (n + N) s (A + A') (Y + Y') (C + C') (T + T')) ∧
        T0 (n + N) s (Y + Y') - (A + A' : ℕ) = T0 n s Y - A ∧
        ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ((T + T') ℓ : ℝ) - zeta (n + N) s (Y + Y') (C + C') (T + T') ℓ =
          T ℓ - zeta n s Y C T ℓ) ∧
      ∃ n₀ : ℕ, ∃ R ⊆ range N, ∃ D ⊆ range N, 0 ∈ R ∧ 0 ∈ D ∧ 1 ∈ D ∧
        (∀ n, n₀ ≤ n → (GoodR K s n ↔ n % N ∈ R)) ∧ (∀ n, n₀ ≤ n → (GoodD K s n ↔ n % N ∈ D)) := by
  refine ⟨exists_least_denominator hs hq, fun N hN hm => ⟨hm.cuts hs, fun A' Y' C' T' h =>
    cor_residues_shift hs hN h, ?_⟩⟩
  obtain ⟨n₀, -, -, -, -, h⟩ := cor_residues_classes hF hs hN hm
  exact ⟨n₀, h⟩

/-- The hypotheses on the stakes can be satisfied, for every number `K ≥ 1` of bets. -/
example (hK : 1 ≤ K) : Stakes K (fun ℓ => (ℓ : ℝ) + 1) ∧
    ∀ ℓ, ℓ ≤ K → ∃ q : ℚ, (fun ℓ : ℕ => (ℓ : ℝ) + 1) ℓ = q :=
  ⟨⟨hK, by simp, fun ℓ _ => by push_cast; linarith⟩, fun ℓ _ => ⟨ℓ + 1, by push_cast; rfl⟩⟩

end VNOpen.Raise
