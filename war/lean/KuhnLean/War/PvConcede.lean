import KuhnLean.War.PvModel

/-!
# Private values on a grid: Proposition `prop:concede`

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

Proposition `prop:concede`: for every `x ≥ 1`, `y ≥ x` and either rule, the pair in which bidder 1
bids `y` at every positive value and `0` at the value 0 (`concede1`), and bidder 2 bids 0 at every
value (`concede2`), is a pure equilibrium (`prop_concede`).
-/

namespace War.PvConcede

open Finset War.PvModel

variable {x y : ℕ}

/-- Bidder 1: the bid `0` at the value 0 and `y` at every positive value. -/
def concede1 (x y : ℕ) : Fin (x + 1) → Fin (y + 1) :=
  fun v => if (v : ℕ) = 0 then 0 else Fin.last y

/-- Bidder 2: the bid 0 at every value. -/
def concede2 (x y : ℕ) : Fin (x + 1) → Fin (y + 1) := fun _ => 0

lemma U_concede2 (rule : Rule) (v d : ℕ) : U rule (concede2 x y) v d = pay rule v d 0 := by
  unfold U concede2
  simp only [Fin.val_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma U_concede1 (rule : Rule) (v d : ℕ) :
    U rule (concede1 x y) v d = (pay rule v d 0 + x * pay rule v d y) / (x + 1) := by
  unfold U
  rw [Fin.sum_univ_succ]
  congr 1
  have h0 : (concede1 x y 0 : ℕ) = 0 := by simp [concede1]
  have hs : ∀ i : Fin x, (concede1 x y i.succ : ℕ) = y := by
    intro i
    simp [concede1]
  rw [h0]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Proposition `prop:concede`: for `x ≥ 1`, `y ≥ x` and either rule, `(concede1, concede2)` is a
pure equilibrium. -/
theorem prop_concede (rule : Rule) (hx : 1 ≤ x) (hxy : x ≤ y) :
    IsPureEq rule (concede1 x y) (concede2 x y) := by
  have hθ0 := θ_nonneg rule
  have hθ1 := θ_le_half rule
  have hy : 1 ≤ y := le_trans hx hxy
  constructor
  · -- against bidder 2, every positive bid wins at the price 0
    intro v d
    rw [U_concede2, U_concede2]
    have hd := Nat.lt_succ_iff.1 d.2
    by_cases hv : (v : ℕ) = 0
    · have e : (concede1 x y v : ℕ) = 0 := by simp [concede1, hv]
      rw [e, hv]
      simp only [pay]
      split_ifs <;> simp
    · have e : (concede1 x y v : ℕ) = y := by simp [concede1, hv]
      rw [e]
      have hvq : (0 : ℚ) ≤ (v : ℕ) := by positivity
      have hθv := mul_le_mul_of_nonneg_right hθ1 hvq
      simp only [pay]
      split_ifs <;> first
        | (exfalso; omega)
        | (push_cast; nlinarith)
  · -- bidder 2: the bid 0 yields `θ v`, every other bid at most that
    intro v d
    rw [U_concede1, U_concede1]
    have hS : (0 : ℚ) < x + 1 := by positivity
    apply div_le_div_of_nonneg_right _ hS.le
    have hd := Nat.lt_succ_iff.1 d.2
    have hvx := Nat.lt_succ_iff.1 v.2
    have e : (concede2 x y v : ℕ) = 0 := by simp [concede2]
    rw [e]
    have hvq : (0 : ℚ) ≤ (v : ℕ) := by positivity
    have hvxq : ((v : ℕ) : ℚ) ≤ x := by exact_mod_cast hvx
    have hxq : (1 : ℚ) ≤ x := by exact_mod_cast hx
    have hxyq : (x : ℚ) ≤ y := by exact_mod_cast hxy
    simp only [pay]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> try (exfalso; omega)
    all_goals push_cast
    all_goals first
      | nlinarith
      | (have hdq : (1 : ℚ) ≤ (d : ℕ) := by exact_mod_cast (show 1 ≤ (d : ℕ) by omega)
         nlinarith)
      | (have hdy : ((d : ℕ) : ℚ) = y := by exact_mod_cast (show (d : ℕ) = y by omega)
         rw [hdy]
         nlinarith [mul_le_mul_of_nonneg_left hθ1 hvq])

end War.PvConcede
