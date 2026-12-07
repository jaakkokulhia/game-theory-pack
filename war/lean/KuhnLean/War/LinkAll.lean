import KuhnLean.War.SymThm
import KuhnLean.War.AllNash

/-!
# Theorem `thm:all` without hypotheses: the models of `SymDefs` and `AllModel` linked

Theorem `thm:all` of *Equilibria of the Finite War of Attrition* is proved in `AllNash` in the model
of `AllModel`, where a mixed strategy is a vector `Fin (x + 1) → ℝ`, and the form in the words of
the paper (`War.AllNash.thm_all_sym`) takes Theorem `thm:sym` as the hypothesis `hsym`. Theorem
`thm:sym` is proved in `SymThm` in the model of `SymDefs`, where a mixed strategy is a function
`ℕ → ℝ` that vanishes beyond `x`. This file links the two models and discharges `hsym`.

* `toNat`, `toFin`: the strategies of one model as strategies of the other (`toFin_toNat`,
  `toNat_toFin`: inverse bijections between the vectors on `X` and the functions on `ℕ` that
  vanish beyond `x`).
* The two models agree: the payoff `u` is the same function (`u_eq`), and `isMixed_iff`,
  `payoff_eq` (the expected payoffs), `tail_eq` (the tails `Q_j`), `isNash_iff` (Nash equilibria),
  `isNash_self_iff` (`IsNash p p ↔ IsSymEq`), `concession_iff` (the second alternative of the
  theorem, with condition `eq:deter`).
* `pstar V α x`: the symmetric equilibrium `pSym` of `SymThm`, as a strategy of `AllModel`;
  `hsym`: the hypothesis of `War.AllNash.thm_all_sym`, proved from `thm:sym` (existence and
  uniqueness of the symmetric equilibrium, `War.SymThm.isSymEq_iff_eq_pSym`).
* `thm_all_fin`: Theorem `thm:all` in the model of `AllModel`, with no hypothesis beyond the
  paper's: for `V > 1`, `0 ≤ α ≤ 1/2` and `αV` not an integer, the Nash equilibria are
  `(pstar, pstar)` and the concession pairs, and the equilibrium payoffs are those of
  `(pstar, pstar)`, `(V, 0)` and `(0, V)`.
* `thm_all`: the same in the model of `SymDefs`, with `pSym` itself, `IsEquilibrium`, `pay₁`,
  `pay₂`, and the concession pairs written with the tails `Q` of `SymDefs` (`IsConcession`,
  `Deter`); `pay_pSym`: the payoff of the symmetric equilibrium is `αV - x` if `αV > x` and
  `αV(1 - r_0)` if `αV < x`.

Standing hypotheses of `thm:all`: `V > 1`, `0 ≤ α ≤ 1/2`, `αV ∉ ℤ`. Every `x ≥ 0` is allowed (the
paper has `x ≥ 1`); neither `War.SymThm.isSymEq_iff_eq_pSym` nor `War.AllNash.thm_all_sym` needs
`x ≥ 1`.
-/

open Finset

namespace War.LinkAll

/-! ### Strategies -/

section Bridge

variable {x : ℕ}

/-- A strategy of `AllModel`, a vector on `X = Fin (x + 1)`, as a function on `ℕ` that vanishes
beyond `x` (a strategy of `SymDefs`). -/
def toNat (q : Fin (x + 1) → ℝ) : ℕ → ℝ := fun t => if h : t < x + 1 then q ⟨t, h⟩ else 0

/-- A function on `ℕ` (a strategy of `SymDefs`) as a vector on `X = Fin (x + 1)`: its
restriction to `X`. -/
def toFin (x : ℕ) (q : ℕ → ℝ) : Fin (x + 1) → ℝ := fun t => q t

theorem toNat_lt (q : Fin (x + 1) → ℝ) {t : ℕ} (ht : t < x + 1) : toNat q t = q ⟨t, ht⟩ := by
  unfold toNat
  rw [dite_eq_left ht]

theorem toNat_fin (q : Fin (x + 1) → ℝ) (t : Fin (x + 1)) : toNat q t = q t :=
  toNat_lt q t.isLt

theorem toNat_zero (q : Fin (x + 1) → ℝ) : toNat q 0 = q 0 := toNat_fin q 0

theorem toNat_of_gt (q : Fin (x + 1) → ℝ) {t : ℕ} (ht : x < t) : toNat q t = 0 := by
  unfold toNat
  rw [dite_eq_right (by omega)]

theorem toFin_toNat (q : Fin (x + 1) → ℝ) : toFin x (toNat q) = q := by
  funext t
  exact toNat_fin q t

theorem toNat_toFin {q : ℕ → ℝ} (hq : ∀ t, x < t → q t = 0) : toNat (toFin x q) = q := by
  funext t
  unfold toNat toFin
  split_ifs with h
  · rfl
  · exact (hq t (by omega)).symm

/-- The payoff `u(t, s)` of `AllModel` is that of `SymDefs`. -/
theorem u_eq (V α : ℝ) (t s : ℕ) : War.AllModel.u V α t s = War.SymDefs.u V α t s := rfl

theorem isMixed_iff (q : Fin (x + 1) → ℝ) :
    War.AllModel.IsMixed q ↔ War.SymDefs.IsMixed x (toNat q) := by
  have hs : ∑ t ∈ range (x + 1), toNat q t = ∑ t, q t := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [toNat_fin]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun t => ?_, fun t ht => toNat_of_gt q ht, by rw [hs, h1]⟩
    unfold toNat
    split_ifs
    · exact h0 _
    · exact le_rfl
  · rintro ⟨h0, -, h1⟩
    refine ⟨fun t => ?_, by rw [← hs, h1]⟩
    rw [← toNat_fin q t]
    exact h0 _

/-- The expected payoff `pᵀ A q` of `AllModel` is that of `SymDefs`. -/
theorem payoff_eq (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    War.AllModel.payoff V α p q = War.SymDefs.pay₁ V α x (toNat p) (toNat q) := by
  unfold War.AllModel.payoff War.SymDefs.pay₁
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toNat_fin, toNat_fin, u_eq]

/-- The tail `Q_j` of `AllModel` is that of `SymDefs`. -/
theorem tail_toFin (q : ℕ → ℝ) (j : ℕ) :
    War.AllModel.tail (toFin x q) j = War.SymDefs.Q x q j := by
  unfold War.AllModel.tail War.SymDefs.Q toFin
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun s => if j ≤ s then q s else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem tail_eq (q : Fin (x + 1) → ℝ) (j : ℕ) :
    War.AllModel.tail q j = War.SymDefs.Q x (toNat q) j := by
  rw [← tail_toFin, toFin_toNat]

/-- Nash equilibria of `AllModel` are the equilibria of `SymDefs`. -/
theorem isNash_iff (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    War.AllModel.IsNash V α p q ↔ War.SymDefs.IsEquilibrium V α x (toNat p) (toNat q) := by
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    refine ⟨(isMixed_iff p).1 hp, (isMixed_iff q).1 hq, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · have hp'' : War.AllModel.IsMixed (toFin x p') := by
        rw [isMixed_iff, toNat_toFin hp'.2.1]
        exact hp'
      have := h1 _ hp''
      rwa [payoff_eq, payoff_eq, toNat_toFin hp'.2.1] at this
    · have hq'' : War.AllModel.IsMixed (toFin x q') := by
        rw [isMixed_iff, toNat_toFin hq'.2.1]
        exact hq'
      have := h2 _ hq''
      rw [payoff_eq, payoff_eq, toNat_toFin hq'.2.1] at this
      rw [War.SymDefs.pay₂_eq, War.SymDefs.pay₂_eq]
      exact this
  · rintro ⟨hp, hq, h1, h2⟩
    refine ⟨(isMixed_iff p).2 hp, (isMixed_iff q).2 hq, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [payoff_eq, payoff_eq]
      exact h1 _ ((isMixed_iff p').1 hp')
    · rw [payoff_eq, payoff_eq]
      have := h2 _ ((isMixed_iff q').1 hq')
      rwa [War.SymDefs.pay₂_eq, War.SymDefs.pay₂_eq] at this

/-- `(p, p)` is a Nash equilibrium of `AllModel` iff it is a symmetric equilibrium of
`SymDefs`. -/
theorem isNash_self_iff (V α : ℝ) (p : Fin (x + 1) → ℝ) :
    War.AllModel.IsNash V α p p ↔ War.SymDefs.IsSymEq V α x (toNat p) :=
  isNash_iff V α p p

end Bridge

/-! ### The concession pairs in the model of `SymDefs` -/

/-- Condition (`eq:deter`) on `q`, in the model of `SymDefs`:
`V(1 - Q_t) + αVq_t ≤ ∑_{j=1}^t Q_j` for `t = 1, …, x`. -/
def Deter (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ x →
    V * (1 - War.SymDefs.Q x q t) + α * V * q t ≤ ∑ j ∈ Icc 1 t, War.SymDefs.Q x q j

/-- The second alternative of Theorem `thm:all`, in the model of `SymDefs`: `p` puts
probability 1 on `0`, and `q` is a distribution on `{1, …, x}` with (`eq:deter`). -/
def IsConcession (V α : ℝ) (x : ℕ) (p q : ℕ → ℝ) : Prop :=
  War.SymDefs.IsMixed x p ∧ p 0 = 1 ∧ War.SymDefs.IsMixed x q ∧ q 0 = 0 ∧ Deter V α x q

section Concession

variable {x : ℕ}

theorem deter_iff (V α : ℝ) (q : Fin (x + 1) → ℝ) :
    War.AllNash.Deter V α q ↔ Deter V α x (toNat q) := by
  constructor
  · intro h t ht1 htx
    have := h ⟨t, by omega⟩ ht1
    simp only [tail_eq] at this
    rwa [toNat_lt q (by omega)]
  · intro h t ht1
    have := h t ht1 (Nat.le_of_lt_succ t.isLt)
    simp only [tail_eq]
    rwa [toNat_fin] at this

/-- The concession pairs of `AllNash` are those of `SymDefs`. -/
theorem concession_iff (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    War.AllNash.IsConcession V α p q ↔ IsConcession V α x (toNat p) (toNat q) := by
  unfold War.AllNash.IsConcession IsConcession
  rw [isMixed_iff, isMixed_iff, deter_iff, toNat_zero, toNat_zero]

end Concession

/-! ### The symmetric equilibrium of `SymThm` in the model of `AllModel` -/

section Sym

variable {V α : ℝ} {x : ℕ}

/-- The symmetric equilibrium `pSym` of Theorem `thm:sym` (`SymThm`), as a strategy of
`AllModel`. -/
noncomputable def pstar (V α : ℝ) (x : ℕ) : Fin (x + 1) → ℝ := toFin x (War.SymDefs.pSym V α x)

theorem pSym_zero_of_gt (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    ∀ t, x < t → War.SymDefs.pSym V α x t = 0 :=
  (War.SymThm.isSymEq_pSym hV hα0 hα1).1.2.1

theorem toNat_pstar (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    toNat (pstar V α x) = War.SymDefs.pSym V α x :=
  toNat_toFin (pSym_zero_of_gt hV hα0 hα1)

/-- **Theorem `thm:sym` in the model of `AllModel`**, the hypothesis `hsym` of
`War.AllNash.thm_all_sym`: `(r, r)` is a Nash equilibrium exactly for `r = pstar`. -/
theorem hsym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (r : Fin (x + 1) → ℝ) :
    War.AllModel.IsNash V α r r ↔ r = pstar V α x := by
  rw [isNash_self_iff, War.SymThm.isSymEq_iff_eq_pSym hV hα0 hα1]
  constructor
  · intro h
    rw [← toFin_toNat r, h]
    rfl
  · rintro rfl
    exact toNat_pstar hV hα0 hα1

theorem payoff_pstar (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    War.AllModel.payoff V α (pstar V α x) (pstar V α x) =
      War.SymDefs.pay₁ V α x (War.SymDefs.pSym V α x) (War.SymDefs.pSym V α x) := by
  rw [payoff_eq, toNat_pstar hV hα0 hα1]

end Sym

/-! ### Theorem `thm:all` -/

section Main

variable {V α : ℝ} {x : ℕ}

open War.AllModel in
/-- **Theorem `thm:all`, in the model of `AllModel`, with Theorem `thm:sym` proved.** Let `V > 1`,
`0 ≤ α ≤ 1/2`, and let `αV` not be an integer. A pair `(p, q)` of mixed strategies is a Nash
equilibrium of `Γ(V, x, α)` if and only if it is the symmetric equilibrium `(pstar, pstar)` of
Theorem `thm:sym`, or `p` puts probability 1 on `0` and `q` is a distribution on `{1, …, x}` with
(`eq:deter`), or the same holds with the players exchanged. The equilibrium payoffs
`(payoff p q, payoff q p)` are those of the symmetric equilibrium, `(V, 0)` or `(0, V)`. -/
theorem thm_all_fin (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hαV : ∀ z : ℤ, α * V ≠ z)
    (p q : Fin (x + 1) → ℝ) :
    (IsNash V α p q ↔ (p = pstar V α x ∧ q = pstar V α x) ∨
      War.AllNash.IsConcession V α p q ∨ War.AllNash.IsConcession V α q p) ∧
    (IsNash V α p q →
      (payoff V α p q = payoff V α (pstar V α x) (pstar V α x) ∧
          payoff V α q p = payoff V α (pstar V α x) (pstar V α x)) ∨
        (payoff V α p q = V ∧ payoff V α q p = 0) ∨
        (payoff V α p q = 0 ∧ payoff V α q p = V)) :=
  War.AllNash.thm_all_sym hV hα0 hα1 hαV (pstar V α x) (hsym (by linarith) hα0 hα1) p q

open War.SymDefs

/-- The payoff of the symmetric equilibrium (Theorem `thm:sym`): `αV - x` if `αV ≥ x`, and
`αV(1 - r_0)` if `αV < x`. -/
theorem pay_pSym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    pay₁ V α x (pSym V α x) (pSym V α x) =
      if (x : ℝ) ≤ α * V then α * V - x else α * V * (1 - r V α x 0) := by
  split_ifs with ha
  · rw [War.SymThm.pSym_a ha, pay₁_pure V α le_rfl, War.SymThm.U_pure V α le_rfl]
    unfold u
    simp
  · have hb : α * V < x := not_le.mp ha
    rw [War.SymThm.pay_eq hV hα0 hα1 hb, War.SymThm.U0_eq hb]

/-- **Theorem `thm:all`, in the model of `SymDefs`, with no hypothesis beyond the paper's.**
Let `V > 1`, `0 ≤ α ≤ 1/2`, and let `αV` not be an integer.
* A pair `(p, q)` of mixed strategies is a Nash equilibrium of `Γ(V, x, α)` if and only if it is
  the symmetric equilibrium `(pSym, pSym)` of Theorem `thm:sym`, or `p` puts probability 1 on `0`
  and `q` is a distribution on `{1, …, x}` with (`eq:deter`), or the same holds with the players
  exchanged.
* The equilibrium payoffs `(pay₁, pay₂)` are those of the symmetric equilibrium, `(V, 0)` or
  `(0, V)`; the payoff of the symmetric equilibrium is `αV - x` if `αV > x` and `αV(1 - r_0)` if
  `αV < x` (`αV = x` is excluded since `αV ∉ ℤ`). -/
theorem thm_all (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hαV : ∀ z : ℤ, α * V ≠ z)
    (p q : ℕ → ℝ) :
    (IsEquilibrium V α x p q ↔ (p = pSym V α x ∧ q = pSym V α x) ∨
      IsConcession V α x p q ∨ IsConcession V α x q p) ∧
    (IsEquilibrium V α x p q →
      (pay₁ V α x p q = pay₁ V α x (pSym V α x) (pSym V α x) ∧
          pay₂ V α x p q = pay₁ V α x (pSym V α x) (pSym V α x)) ∨
        (pay₁ V α x p q = V ∧ pay₂ V α x p q = 0) ∨
        (pay₁ V α x p q = 0 ∧ pay₂ V α x p q = V)) ∧
    ((x : ℝ) < α * V → pay₁ V α x (pSym V α x) (pSym V α x) = α * V - x) ∧
    (α * V < x → pay₁ V α x (pSym V α x) (pSym V α x) = α * V * (1 - r V α x 0)) := by
  have hV0 : 0 < V := by linarith
  -- reduce to the model of `AllModel`
  have key : ∀ p q : ℕ → ℝ, (∀ t, x < t → p t = 0) → (∀ t, x < t → q t = 0) →
      (IsEquilibrium V α x p q ↔ War.AllModel.IsNash V α (toFin x p) (toFin x q)) := by
    intro p q hp hq
    rw [isNash_iff, toNat_toFin hp, toNat_toFin hq]
  have hcon : ∀ p q : ℕ → ℝ, (∀ t, x < t → p t = 0) → (∀ t, x < t → q t = 0) →
      (IsConcession V α x p q ↔ War.AllNash.IsConcession V α (toFin x p) (toFin x q)) := by
    intro p q hp hq
    rw [concession_iff, toNat_toFin hp, toNat_toFin hq]
  have hpay : ∀ p q : ℕ → ℝ, (∀ t, x < t → p t = 0) → (∀ t, x < t → q t = 0) →
      pay₁ V α x p q = War.AllModel.payoff V α (toFin x p) (toFin x q) := by
    intro p q hp hq
    rw [payoff_eq, toNat_toFin hp, toNat_toFin hq]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun ha => ?_, fun hb => ?_⟩
  · -- an equilibrium is one of the pairs of the theorem
    have hp := h.1.2.1
    have hq := h.2.1.2.1
    rcases (thm_all_fin hV hα0 hα1 hαV (toFin x p) (toFin x q)).1.1 ((key p q hp hq).1 h) with
      ⟨h1, h2⟩ | h1 | h1
    · left
      constructor
      · rw [← toNat_toFin hp, h1, toNat_pstar hV0 hα0 hα1]
      · rw [← toNat_toFin hq, h2, toNat_pstar hV0 hα0 hα1]
    · exact Or.inr (Or.inl ((hcon p q hp hq).2 h1))
    · exact Or.inr (Or.inr ((hcon q p hq hp).2 h1))
  · -- the pairs of the theorem are equilibria
    rcases h with ⟨rfl, rfl⟩ | h1 | h1
    · exact War.SymThm.isSymEq_pSym hV0 hα0 hα1
    · have hp := h1.1.2.1
      have hq := h1.2.2.1.2.1
      refine (key p q hp hq).2 ((thm_all_fin hV hα0 hα1 hαV (toFin x p) (toFin x q)).1.2 ?_)
      exact Or.inr (Or.inl ((hcon p q hp hq).1 h1))
    · have hq := h1.1.2.1
      have hp := h1.2.2.1.2.1
      refine (key p q hp hq).2 ((thm_all_fin hV hα0 hα1 hαV (toFin x p) (toFin x q)).1.2 ?_)
      exact Or.inr (Or.inr ((hcon q p hq hp).1 h1))
  · -- the payoffs
    have hp := h.1.2.1
    have hq := h.2.1.2.1
    have hpS' : pay₁ V α x (pSym V α x) (pSym V α x) =
        War.AllModel.payoff V α (pstar V α x) (pstar V α x) :=
      (payoff_pstar hV0 hα0 hα1).symm
    rw [pay₂_eq, hpay p q hp hq, hpay q p hq hp, hpS']
    exact (thm_all_fin hV hα0 hα1 hαV (toFin x p) (toFin x q)).2 ((key p q hp hq).1 h)
  · rw [pay_pSym hV0 hα0 hα1, ite_eq_left ha.le]
  · rw [pay_pSym hV0 hα0 hα1, ite_eq_right (not_le.mpr hb)]

end Main

end War.LinkAll
