import KuhnLean.Auctions.AllPaySmall
import KuhnLean.Auctions.AllPayLarge

/-!
# Pure equilibria of the all-pay auction with two bidders: Theorems 9 and 10

Part II of *Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous
Benchmarks* (`auctions_src/15_discrete_auctions/main.tex`), Theorems `ap:thm:random` (Theorem 9)
and `ap:thm:lost` (Theorem 10).

The model is in `AllPayModel`: values and bids in `X = Fin (x + 1)`, two bidders with bidding
functions `β₁ β₂ : X → X`, expected payoffs as exact rationals (the average of the realised payoff
over the `S = x + 1` equally likely values of the rival), and `IsPureEq rule β₁ β₂` (every value
of every bidder makes a best bid).  The rule `R` breaks ties at random, the rule `N` gives the
object to neither bidder.

* `x ≥ 9`: `AllPayLarge.noEq_R`, `AllPayLarge.noEq_N` (the proofs of Section `ap:sec:proofs`);
* `x ≤ 8`: `AllPaySmall` (kernel evaluation, reduced by Lemmas 11 and 12);
* the properties of all pure equilibria: Lemmas 11 and 12 (`AllPayModel.lem_basic`,
  `AllPayModel.lem_lost`);
* remarks of Part II: `isBestReply_iff_exAnte` (Section `ap:sec:model`), `lost_exists_iff_bidBelow`
  (after Theorem 10), `bids_consecutive` (after Lemma 12), `bounds_sharp`, `lowBids_R_iff`,
  `lowBids_N_iff` (after Lemma 13).
-/

namespace Auctions.AllPay

open Auctions.AllPayModel Auctions.AllPaySearch Auctions.AllPaySmall Auctions.AllPayLarge

/-! ### The equilibrium condition before the values are known -/

/-- The expected payoff of a bidder who uses `βi` against `βj`, before its value is known. -/
def exAnte {x : ℕ} (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) : ℚ :=
  (∑ v : Fin (x + 1), exPay rule βj v (βi v)) / (x + 1)

/-- Section `ap:sec:model`: since every value has positive probability, `βi` is a best reply
(every value makes a best bid) if and only if `βi` maximises the expected payoff of the bidder
before its value is known. -/
theorem isBestReply_iff_exAnte {x : ℕ} (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) :
    IsBestReply rule βi βj ↔
      ∀ β' : Fin (x + 1) → Fin (x + 1), exAnte rule β' βj ≤ exAnte rule βi βj := by
  have hS : (0 : ℚ) < x + 1 := by positivity
  constructor
  · intro h β'
    unfold exAnte
    rw [div_le_div_iff_of_pos_right hS]
    exact Finset.sum_le_sum fun v _ => h v (β' v)
  · intro h v b
    by_contra hlt
    rw [not_le] at hlt
    have := h (Function.update βi v b)
    unfold exAnte at this
    rw [div_le_div_iff_of_pos_right hS] at this
    have hsplit : ∀ β : Fin (x + 1) → Fin (x + 1),
        ∑ u : Fin (x + 1), exPay rule βj u (β u) =
          exPay rule βj v (β v) + ∑ u ∈ Finset.univ.erase v, exPay rule βj u (β u) := by
      intro β
      exact (Finset.add_sum_erase _ (fun u : Fin (x + 1) => exPay rule βj u (β u))
        (Finset.mem_univ v)).symm
    rw [hsplit, hsplit βi, Function.update_self] at this
    have hrest : ∑ u ∈ Finset.univ.erase v, exPay rule βj u (Function.update βi v b u) =
        ∑ u ∈ Finset.univ.erase v, exPay rule βj u (βi u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [hrest] at this
    linarith

/-! ### The values that make a given bid -/

lemma bid_eq_iff {x : ℕ} {β : Fin (x + 1) → Fin (x + 1)} (hβ : Monotone β) (b : ℕ)
    (u : Fin (x + 1)) : (β u : ℕ) = b ↔ low β b ≤ u ∧ (u : ℕ) < low β (b + 1) := by
  have e1 := lt_low_iff hβ u b
  have e2 := lt_low_iff hβ u (b + 1)
  omega

/-- Section `ap:sec:lemmas` (after Lemma 12): in every pure equilibrium the values of a bidder
that make a given bid `b` form a set of consecutive values, those `u` with `L(b) ≤ u < L(b+1)`,
and the value `x` makes the highest bid of its bidder. -/
theorem bids_consecutive {rule : Rule} {x : ℕ} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq rule β₁ β₂) (b : ℕ) (u : Fin (x + 1)) :
    ((β₁ u : ℕ) = b ↔ low β₁ b ≤ u ∧ (u : ℕ) < low β₁ (b + 1)) ∧
    ((β₂ u : ℕ) = b ↔ low β₂ b ≤ u ∧ (u : ℕ) < low β₂ (b + 1)) ∧
    β₁ u ≤ β₁ (Fin.last x) ∧ β₂ u ≤ β₂ (Fin.last x) := by
  obtain ⟨-, -, ⟨m1, m2⟩, -⟩ := lem_basic h
  exact ⟨bid_eq_iff m1 b u, bid_eq_iff m2 b u, m1 (Fin.le_last u), m2 (Fin.le_last u)⟩

/-! ### Theorem 9: ties broken at random -/

/-- Theorem 9: a pure equilibrium exists if and only if `x ≤ 5` or `x = 8`. -/
theorem random_exists_iff (x : ℕ) :
    (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .R β₁ β₂) ↔ x ≤ 5 ∨ x = 8 := by
  constructor
  · rintro ⟨β₁, β₂, h⟩
    by_contra hx
    rcases (by omega : x = 6 ∨ x = 7 ∨ 9 ≤ x) with rfl | rfl | hx9
    · exact noEq_R6 β₁ β₂ h
    · exact noEq_R7 β₁ β₂ h
    · exact noEq_R hx9 β₁ β₂ h
  · rintro (hx | rfl)
    · exact ⟨_, _, exists_R_small x hx⟩
    · exact ⟨b8, b8, (eq_R8 b8 b8).2 ⟨rfl, rfl⟩⟩

/-- Theorem 9: in every pure equilibrium both bidding functions are nondecreasing,
`β_i(0) = 0`, and `β_i(v) ≤ v - 1` for every `v ≥ 1`. -/
theorem random_props {x : ℕ} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .R β₁ β₂) :
    Monotone β₁ ∧ Monotone β₂ ∧ β₁ 0 = 0 ∧ β₂ 0 = 0 ∧
      ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1 := by
  obtain ⟨⟨z1, z2⟩, -, ⟨m1, m2⟩, hd⟩ := lem_basic h
  exact ⟨m1, m2, z1, z2, hd rfl⟩

lemma b8_eq : b8 = ![0, 0, 0, 0, 1, 1, 2, 3, 3] := by
  funext v
  fin_cases v <;> rfl

lemma bA_eq : bA = ![0, 0, 0, 0, 2, 2, 2, 4, 4] := by
  funext v
  fin_cases v <;> rfl

lemma bB_eq : bB = ![0, 0, 0, 1, 1, 1, 3, 3, 3] := by
  funext v
  fin_cases v <;> rfl

/-- Theorem 9: for `x = 8` the pure equilibria are exactly the pair in which both bidders bid
`(β(0), …, β(8)) = (0,0,0,0,1,1,2,3,3)`. -/
theorem random_eight (β₁ β₂ : Fin 9 → Fin 9) :
    IsPureEq .R β₁ β₂ ↔ β₁ = ![0, 0, 0, 0, 1, 1, 2, 3, 3] ∧ β₂ = ![0, 0, 0, 0, 1, 1, 2, 3, 3] := by
  rw [← b8_eq]
  exact eq_R8 β₁ β₂

/-- Theorem 9: for `x = 8` there is exactly one pure equilibrium, and it is symmetric. -/
theorem random_eight_unique :
    {p : (Fin 9 → Fin 9) × (Fin 9 → Fin 9) | IsPureEq .R p.1 p.2}.ncard = 1 ∧
      ∀ β₁ β₂ : Fin 9 → Fin 9, IsPureEq .R β₁ β₂ → β₁ = β₂ := by
  constructor
  · rw [Set.ncard_eq_one]
    refine ⟨(b8, b8), ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [eq_R8]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 h2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · intro β₁ β₂ h
    obtain ⟨h1, h2⟩ := (eq_R8 β₁ β₂).1 h
    rw [h1, h2]

/-- **Theorem 9** (`ap:thm:random`), ties broken at random.  The auction has a pure equilibrium
if and only if `x ≤ 5` or `x = 8`.  In every pure equilibrium both bidding functions are
nondecreasing, `β_i(0) = 0`, and `β_i(v) ≤ v - 1` for every `v ≥ 1`.  For `x = 8` there is
exactly one pure equilibrium; it is symmetric, and `(β_i(0), …, β_i(8)) = (0,0,0,0,1,1,2,3,3)`
for both bidders. -/
theorem theorem9 :
    (∀ x : ℕ, (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .R β₁ β₂) ↔ x ≤ 5 ∨ x = 8) ∧
    (∀ (x : ℕ) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)), IsPureEq .R β₁ β₂ →
      Monotone β₁ ∧ Monotone β₂ ∧ β₁ 0 = 0 ∧ β₂ 0 = 0 ∧
        ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1) ∧
    {p : (Fin 9 → Fin 9) × (Fin 9 → Fin 9) | IsPureEq .R p.1 p.2}.ncard = 1 ∧
    (∀ β₁ β₂ : Fin 9 → Fin 9, IsPureEq .R β₁ β₂ ↔
      β₁ = ![0, 0, 0, 0, 1, 1, 2, 3, 3] ∧ β₂ = ![0, 0, 0, 0, 1, 1, 2, 3, 3]) :=
  ⟨random_exists_iff, fun _ _ _ h => random_props h, random_eight_unique.1, random_eight⟩

/-! ### Theorem 10: ties lost by both bidders -/

/-- Theorem 10: a pure equilibrium exists if and only if `x ≤ 5` or `x = 8`. -/
theorem lost_exists_iff (x : ℕ) :
    (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂) ↔ x ≤ 5 ∨ x = 8 := by
  constructor
  · rintro ⟨β₁, β₂, h⟩
    by_contra hx
    rcases (by omega : x = 6 ∨ x = 7 ∨ 9 ≤ x) with rfl | rfl | hx9
    · exact noEq_N6 β₁ β₂ h
    · exact noEq_N7 β₁ β₂ h
    · exact noEq_N hx9 β₁ β₂ h
  · rintro (hx | rfl)
    · exact ⟨_, _, exists_N_small x hx⟩
    · exact ⟨bA, bB, (eq_N8 bA bB).2 (Or.inl ⟨rfl, rfl⟩)⟩

lemma bA_ne_bB : bA ≠ bB := by
  intro h
  have := congrArg (fun β => (β 3 : ℕ)) h
  exact absurd this (by decide)

/-- Theorem 10: a symmetric pure equilibrium exists if and only if `x ≤ 2`. -/
theorem lost_symm_exists_iff (x : ℕ) :
    (∃ β : Fin (x + 1) → Fin (x + 1), IsPureEq .N β β) ↔ x ≤ 2 := by
  constructor
  · rintro ⟨β, h⟩
    by_contra hx
    rcases (by omega : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ 9 ≤ x) with
      rfl | rfl | rfl | rfl | rfl | rfl | hx9
    · exact noSymEq_N3 β h
    · exact noSymEq_N4 β h
    · exact noSymEq_N5 β h
    · exact noEq_N6 β β h
    · exact noEq_N7 β β h
    · rcases (eq_N8 β β).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact bA_ne_bB (h1.symm.trans h2)
      · exact bA_ne_bB (h2.symm.trans h1)
    · exact noEq_N hx9 β β h
  · intro hx
    exact ⟨_, existsSym_N_small x hx⟩

/-- Theorem 10: in every pure equilibrium both bidding functions are nondecreasing and
`β_i(0) = 0`. -/
theorem lost_props {x : ℕ} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .N β₁ β₂) :
    Monotone β₁ ∧ Monotone β₂ ∧ β₁ 0 = 0 ∧ β₂ 0 = 0 := by
  obtain ⟨⟨z1, z2⟩, -, ⟨m1, m2⟩, -⟩ := lem_basic h
  exact ⟨m1, m2, z1, z2⟩

/-- Theorem 10: for `x ≥ 4`, moreover, `β_i(v) ≤ v - 1` for every `v ≥ 1` (Lemma 12). -/
theorem lost_props_four {x : ℕ} (hx : 4 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq .N β₁ β₂) :
    ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1 :=
  lem_lost hx h

/-- Theorem 10: for `x = 1, 2, 3` some pure equilibria contain a bid equal to the value. -/
theorem lost_valueBid (x : ℕ) (hx1 : 1 ≤ x) (hx3 : x ≤ 3) :
    ∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂ ∧
      ∃ v : Fin (x + 1), 1 ≤ (v : ℕ) ∧ ((β₁ v : ℕ) = v ∨ (β₂ v : ℕ) = v) := by
  obtain ⟨h, v, hv, hb⟩ := exists_N_valueBid x hx1 hx3
  exact ⟨_, _, h, v, hv, Or.inr hb⟩

/-- Theorem 10: for `x = 8` the pure equilibria are exactly the two pairs in which one bidder
bids according to `(0,0,0,0,2,2,2,4,4)` and the other according to `(0,0,0,1,1,1,3,3,3)`. -/
theorem lost_eight (β₁ β₂ : Fin 9 → Fin 9) :
    IsPureEq .N β₁ β₂ ↔
      (β₁ = ![0, 0, 0, 0, 2, 2, 2, 4, 4] ∧ β₂ = ![0, 0, 0, 1, 1, 1, 3, 3, 3]) ∨
      (β₁ = ![0, 0, 0, 1, 1, 1, 3, 3, 3] ∧ β₂ = ![0, 0, 0, 0, 2, 2, 2, 4, 4]) := by
  rw [← bA_eq, ← bB_eq]
  exact eq_N8 β₁ β₂

/-- Theorem 10: for `x = 8` there are exactly two pure equilibria. -/
theorem lost_eight_two :
    {p : (Fin 9 → Fin 9) × (Fin 9 → Fin 9) | IsPureEq .N p.1 p.2}.ncard = 2 := by
  rw [Set.ncard_eq_two]
  refine ⟨(bA, bB), (bB, bA), fun h => bA_ne_bB (congrArg Prod.fst h), ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [eq_N8]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- **Theorem 10** (`ap:thm:lost`), ties lost by both bidders.  The auction has a pure
equilibrium if and only if `x ≤ 5` or `x = 8`, and a symmetric pure equilibrium if and only if
`x ≤ 2`.  In every pure equilibrium both bidding functions are nondecreasing and `β_i(0) = 0`;
for `x ≥ 4`, moreover, `β_i(v) ≤ v - 1` for every `v ≥ 1`, whereas for `x = 1, 2, 3` some pure
equilibria contain a bid equal to the value.  For `x = 8` there are exactly two pure equilibria;
in each, one bidder bids according to `(0,0,0,0,2,2,2,4,4)` and the other according to
`(0,0,0,1,1,1,3,3,3)`. -/
theorem theorem10 :
    (∀ x : ℕ, (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂) ↔ x ≤ 5 ∨ x = 8) ∧
    (∀ x : ℕ, (∃ β : Fin (x + 1) → Fin (x + 1), IsPureEq .N β β) ↔ x ≤ 2) ∧
    (∀ (x : ℕ) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)), IsPureEq .N β₁ β₂ →
      Monotone β₁ ∧ Monotone β₂ ∧ β₁ 0 = 0 ∧ β₂ 0 = 0) ∧
    (∀ (x : ℕ) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)), 4 ≤ x → IsPureEq .N β₁ β₂ →
      ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1) ∧
    (∀ x : ℕ, 1 ≤ x → x ≤ 3 → ∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂ ∧
      ∃ v : Fin (x + 1), 1 ≤ (v : ℕ) ∧ ((β₁ v : ℕ) = v ∨ (β₂ v : ℕ) = v)) ∧
    {p : (Fin 9 → Fin 9) × (Fin 9 → Fin 9) | IsPureEq .N p.1 p.2}.ncard = 2 ∧
    (∀ β₁ β₂ : Fin 9 → Fin 9, IsPureEq .N β₁ β₂ ↔
      (β₁ = ![0, 0, 0, 0, 2, 2, 2, 4, 4] ∧ β₂ = ![0, 0, 0, 1, 1, 1, 3, 3, 3]) ∨
      (β₁ = ![0, 0, 0, 1, 1, 1, 3, 3, 3] ∧ β₂ = ![0, 0, 0, 0, 2, 2, 2, 4, 4])) :=
  ⟨lost_exists_iff, lost_symm_exists_iff, fun _ _ _ h => lost_props h,
    fun _ _ _ hx h => lost_props_four hx h, lost_valueBid, lost_eight_two, lost_eight⟩

/-! ### The remark after Theorem 10 -/

/-- Section `ap:sec:model`, after Theorem 10: when ties are lost, the conditions `β_i(0) = 0` and
`β_i(v) ≤ v - 1` for `v ≥ 1` fail only in some pure equilibria for `x ≤ 3`, which does not change
the values of `x` for which pure equilibria exist: a pure equilibrium satisfying them exists if
and only if `x ≤ 5` or `x = 8`.  (Under `R` they hold in every pure equilibrium, `random_props`.) -/
theorem lost_exists_iff_bidBelow (x : ℕ) :
    (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂ ∧ β₁ 0 = 0 ∧ β₂ 0 = 0 ∧
      ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1) ↔
      x ≤ 5 ∨ x = 8 := by
  constructor
  · rintro ⟨β₁, β₂, h, -⟩
    exact (lost_exists_iff x).1 ⟨β₁, β₂, h⟩
  · rintro (hx | rfl)
    · refine ⟨_, _, exists_N_small x hx, ?_⟩
      interval_cases x <;> decide +kernel
    · refine ⟨bA, bB, (eq_N8 bA bB).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
      decide +kernel

/-! ### The remarks after Lemma 13: the bounds of Lemmas 12 and 13 cannot be lowered -/

/-- For `x = 3` with ties lost there is a pure equilibrium with a bid equal to the value
(Lemma 12 needs `x ≥ 4`); for `x = 4` with ties broken at random and for `x = 2` with ties lost
there are pure equilibria in which no bid exceeds 1 (Lemma 13 needs `x ≥ 5`, resp. `x ≥ 3`). -/
theorem bounds_sharp :
    (∃ β₁ β₂ : Fin 4 → Fin 4, IsPureEq .N β₁ β₂ ∧
      ∃ v : Fin 4, 1 ≤ (v : ℕ) ∧ ((β₁ v : ℕ) = v ∨ (β₂ v : ℕ) = v)) ∧
    (∃ β₁ β₂ : Fin 5 → Fin 5, IsPureEq .R β₁ β₂ ∧ ∀ v, (β₁ v : ℕ) ≤ 1 ∧ (β₂ v : ℕ) ≤ 1) ∧
    (∃ β₁ β₂ : Fin 3 → Fin 3, IsPureEq .N β₁ β₂ ∧ ∀ v, (β₁ v : ℕ) ≤ 1 ∧ (β₂ v : ℕ) ≤ 1) := by
  refine ⟨lost_valueBid 3 (by norm_num) le_rfl, ⟨_, _, exists_R_small 4 (by norm_num), ?_⟩,
    ⟨_, _, exists_N_small 2 (by norm_num), ?_⟩⟩
  · intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide

/-- The second half of `bounds_sharp` as an equivalence for every `x` (compare Section
`sec:comp:ap`): with ties broken at random, a pure equilibrium in which no bid exceeds 1 exists
if and only if `x ≤ 4`. -/
theorem lowBids_R_iff (x : ℕ) :
    (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .R β₁ β₂ ∧
      ∀ v, (β₁ v : ℕ) ≤ 1 ∧ (β₂ v : ℕ) ≤ 1) ↔ x ≤ 4 := by
  constructor
  · rintro ⟨β₁, β₂, h, hl⟩
    by_contra hx
    obtain ⟨v, hv⟩ := lem_top h (Or.inl ⟨rfl, by omega⟩)
    have := hl v
    omega
  · intro hx
    refine ⟨_, _, exists_R_small x (by omega), ?_⟩
    interval_cases x <;> decide +kernel

/-- With ties lost, a pure equilibrium in which no bid exceeds 1 exists if and only if
`x ≤ 2`. -/
theorem lowBids_N_iff (x : ℕ) :
    (∃ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq .N β₁ β₂ ∧
      ∀ v, (β₁ v : ℕ) ≤ 1 ∧ (β₂ v : ℕ) ≤ 1) ↔ x ≤ 2 := by
  constructor
  · rintro ⟨β₁, β₂, h, hl⟩
    by_contra hx
    obtain ⟨v, hv⟩ := lem_top h (Or.inr ⟨rfl, by omega⟩)
    have := hl v
    omega
  · intro hx
    refine ⟨_, _, exists_N_small x (by omega), ?_⟩
    interval_cases x <;> decide +kernel

end Auctions.AllPay
