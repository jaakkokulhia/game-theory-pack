import KuhnLean.War.PvModel

/-!
# Private values on a grid: integer payoffs on lists, for kernel evaluation

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

As in the paper's program, payoffs are multiplied by `2S` so that all arithmetic is in integers:
`pay2 = 2 pay` (`pay_eq`), and `WL rule L v b = 2 S U(v,b)` for the rival's bidding function given
as the list `L` of its bids (`U_eq_WL`).  `bestL rule Li Lj y` decides whether the list `Li` is a
best reply to `Lj` with bids in `{0, …, y}`; `isBestReply_iff` and `isPureEq_iff` connect it with
`IsBestReply` and `IsPureEq`.
-/

namespace War.PvCompute

open Finset War.PvModel

/-- Twice the payoff `pay`, an integer. -/
def pay2 : Rule → ℕ → ℕ → ℕ → ℤ
  | .R, v, b, r => if r < b then 2 * ((v : ℤ) - r) else if r = b then (v : ℤ) - 2 * b else -2 * b
  | .N, v, b, r => if r < b then 2 * ((v : ℤ) - r) else -2 * b

lemma pay_eq (rule : Rule) (v b r : ℕ) : pay rule v b r = (pay2 rule v b r : ℚ) / 2 := by
  cases rule <;> simp only [pay, pay2, θ] <;> split_ifs <;> push_cast <;> ring

variable {x y : ℕ}

/-- A bidding function as the list of its bids `[β 0, …, β x]`. -/
def toList (β : Fin (x + 1) → Fin (y + 1)) : List ℕ := List.ofFn fun u => (β u : ℕ)

lemma length_toList (β : Fin (x + 1) → Fin (y + 1)) : (toList β).length = x + 1 := by
  simp [toList]

lemma getD_toList (β : Fin (x + 1) → Fin (y + 1)) {v : ℕ} (hv : v < x + 1) :
    (toList β).getD v 0 = (β ⟨v, hv⟩ : ℕ) := by
  rw [toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hv]

/-- `2 S U(v,b)` against the rival's bids `L`. -/
def WL (rule : Rule) (L : List ℕ) (v b : ℕ) : ℤ := (L.map (pay2 rule v b)).sum

lemma U_eq_WL (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v b : ℕ) :
    U rule β v b = (WL rule (toList β) v b : ℚ) / (2 * (x + 1)) := by
  unfold U WL toList
  rw [List.map_ofFn, List.sum_ofFn]
  push_cast
  simp only [Function.comp_apply, pay_eq]
  rw [← Finset.sum_div]
  field_simp

/-- The list `Li` is a best reply to the list `Lj`, with bids in `{0, …, y}`. -/
def bestL (rule : Rule) (Li Lj : List ℕ) (y : ℕ) : Bool :=
  (List.range Li.length).all fun v => (List.range (y + 1)).all fun b =>
    decide (WL rule Lj v b ≤ WL rule Lj v (Li.getD v 0))

theorem isBestReply_iff (rule : Rule) (βi βj : Fin (x + 1) → Fin (y + 1)) :
    IsBestReply rule βi βj ↔ bestL rule (toList βi) (toList βj) y = true := by
  have hS : (0 : ℚ) < 2 * (x + 1) := by positivity
  simp only [IsBestReply, IsBestBid, bestL, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    length_toList]
  constructor
  · intro H v hv b hb
    have := H ⟨v, hv⟩ ⟨b, hb⟩
    rw [U_eq_WL, U_eq_WL, div_le_div_iff_of_pos_right hS] at this
    rw [getD_toList βi hv]
    exact_mod_cast this
  · intro H v b
    have := H v v.2 b b.2
    rw [U_eq_WL, U_eq_WL, div_le_div_iff_of_pos_right hS]
    rw [getD_toList βi v.2] at this
    exact_mod_cast this

theorem isPureEq_iff (rule : Rule) (β₁ β₂ : Fin (x + 1) → Fin (y + 1)) :
    IsPureEq rule β₁ β₂ ↔
      bestL rule (toList β₁) (toList β₂) y = true ∧
        bestL rule (toList β₂) (toList β₁) y = true := by
  rw [IsPureEq, isBestReply_iff, isBestReply_iff]

theorem isSymEq_iff (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) :
    IsSymEq rule β ↔ bestL rule (toList β) (toList β) y = true := by
  rw [IsSymEq, isPureEq_iff, and_self]

end War.PvCompute
