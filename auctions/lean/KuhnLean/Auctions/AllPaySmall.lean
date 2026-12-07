import KuhnLean.Auctions.AllPaySearch

/-!
# The all-pay auction with two bidders: the cases `x ≤ 8`

Section `ap:sec:small` of *Equilibria of Discrete First-Price and All-Pay Auctions and Their
Continuous Benchmarks* (`auctions_src/15_discrete_auctions/main.tex`).  The searches of
`AllPaySearch` are run by the kernel (`decide +kernel`):

* `check_R6`, `check_R7`, `check_N6`, `check_N7`: no pure equilibrium for `x = 6, 7`;
* `check_R8`: for `x = 8` with ties broken at random the only pure equilibrium is the symmetric
  one with the bids `(0,0,0,0,1,1,2,3,3)`;
* `check_N8`: for `x = 8` with ties lost the only pure equilibria are the two pairs of
  `(0,0,0,0,2,2,2,4,4)` and `(0,0,0,1,1,1,3,3,3)`;
* `checkSym_N3`, `checkSym_N4`, `checkSym_N5`: no symmetric pure equilibrium for `x = 3, 4, 5`
  with ties lost;
* the pure equilibria of Table `ap:tab:list` used as witnesses are checked by `eqCheck`.

The candidates for the bidding function of bidder 2 are the nondecreasing functions with
`β(0) = 0` and `β(v) ≤ v - 1` for `v ≥ 1` (`gen 0 x`; Lemma 11, and Lemma 12 under `N` for
`x ≥ 4`), and for `x = 3` under `N` those with `β(v) ≤ v` (`gen 1 x`, Lemma 11(b)).
-/

namespace Auctions.AllPaySmall

open Auctions.AllPayModel Auctions.AllPaySearch

/-! ### The kernel computations

The searches for `x = 7` and `x = 8` run over blocks of 180 candidates (`chunk`), one kernel
evaluation per block; `checkAll_of_chunks` puts the blocks together. -/

/-- The pure equilibria for `x = 8` with ties broken at random. -/
def E8R : List (List ℕ × List ℕ) := [([0, 0, 0, 0, 1, 1, 2, 3, 3], [0, 0, 0, 0, 1, 1, 2, 3, 3])]

/-- The pure equilibria for `x = 8` with ties lost. -/
def E8N : List (List ℕ × List ℕ) :=
  [([0, 0, 0, 0, 2, 2, 2, 4, 4], [0, 0, 0, 1, 1, 1, 3, 3, 3]),
   ([0, 0, 0, 1, 1, 1, 3, 3, 3], [0, 0, 0, 0, 2, 2, 2, 4, 4])]

theorem check_R6 : checkAll .R 6 (gen 0 6) [] = true := by decide +kernel

theorem check_N6 : checkAll .N 6 (gen 0 6) [] = true := by decide +kernel

theorem check_R7_0 : checkAll .R 7 (chunk (gen 0 7) 180 0) [] = true := by
  decide +kernel

theorem check_R7_1 : checkAll .R 7 (chunk (gen 0 7) 180 1) [] = true := by
  decide +kernel

theorem check_R7_2 : checkAll .R 7 (chunk (gen 0 7) 180 2) [] = true := by
  decide +kernel

theorem check_R7 : checkAll .R 7 (gen 0 7) [] = true :=
  checkAll_of_chunks 180 3 (gen 0 7) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [check_R7_0, check_R7_1, check_R7_2])

theorem check_N7_0 : checkAll .N 7 (chunk (gen 0 7) 180 0) [] = true := by
  decide +kernel

theorem check_N7_1 : checkAll .N 7 (chunk (gen 0 7) 180 1) [] = true := by
  decide +kernel

theorem check_N7_2 : checkAll .N 7 (chunk (gen 0 7) 180 2) [] = true := by
  decide +kernel

theorem check_N7 : checkAll .N 7 (gen 0 7) [] = true :=
  checkAll_of_chunks 180 3 (gen 0 7) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [check_N7_0, check_N7_1, check_N7_2])

theorem check_R8_0 : checkAll .R 8 (chunk (gen 0 8) 180 0) E8R = true := by
  decide +kernel

theorem check_R8_1 : checkAll .R 8 (chunk (gen 0 8) 180 1) E8R = true := by
  decide +kernel

theorem check_R8_2 : checkAll .R 8 (chunk (gen 0 8) 180 2) E8R = true := by
  decide +kernel

theorem check_R8_3 : checkAll .R 8 (chunk (gen 0 8) 180 3) E8R = true := by
  decide +kernel

theorem check_R8_4 : checkAll .R 8 (chunk (gen 0 8) 180 4) E8R = true := by
  decide +kernel

theorem check_R8_5 : checkAll .R 8 (chunk (gen 0 8) 180 5) E8R = true := by
  decide +kernel

theorem check_R8_6 : checkAll .R 8 (chunk (gen 0 8) 180 6) E8R = true := by
  decide +kernel

theorem check_R8_7 : checkAll .R 8 (chunk (gen 0 8) 180 7) E8R = true := by
  decide +kernel

theorem check_R8 : checkAll .R 8 (gen 0 8) E8R = true :=
  checkAll_of_chunks 180 8 (gen 0 8) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [check_R8_0, check_R8_1, check_R8_2, check_R8_3, check_R8_4, check_R8_5, check_R8_6, check_R8_7])

theorem check_N8_0 : checkAll .N 8 (chunk (gen 0 8) 180 0) E8N = true := by
  decide +kernel

theorem check_N8_1 : checkAll .N 8 (chunk (gen 0 8) 180 1) E8N = true := by
  decide +kernel

theorem check_N8_2 : checkAll .N 8 (chunk (gen 0 8) 180 2) E8N = true := by
  decide +kernel

theorem check_N8_3 : checkAll .N 8 (chunk (gen 0 8) 180 3) E8N = true := by
  decide +kernel

theorem check_N8_4 : checkAll .N 8 (chunk (gen 0 8) 180 4) E8N = true := by
  decide +kernel

theorem check_N8_5 : checkAll .N 8 (chunk (gen 0 8) 180 5) E8N = true := by
  decide +kernel

theorem check_N8_6 : checkAll .N 8 (chunk (gen 0 8) 180 6) E8N = true := by
  decide +kernel

theorem check_N8_7 : checkAll .N 8 (chunk (gen 0 8) 180 7) E8N = true := by
  decide +kernel

theorem check_N8 : checkAll .N 8 (gen 0 8) E8N = true :=
  checkAll_of_chunks 180 8 (gen 0 8) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [check_N8_0, check_N8_1, check_N8_2, check_N8_3, check_N8_4, check_N8_5, check_N8_6, check_N8_7])

theorem checkSym_N3 : checkSym .N 3 (gen 1 3) = true := by decide +kernel

theorem checkSym_N4 : checkSym .N 4 (gen 0 4) = true := by decide +kernel

theorem checkSym_N5 : checkSym .N 5 (gen 0 5) = true := by decide +kernel

/-! ### The candidates -/

/-- Under `R`, the bidding functions of a pure equilibrium are candidates (Lemma 11). -/
lemma cand_R {x : ℕ} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .R β₁ β₂) :
    toL β₂ ∈ gen 0 x := by
  obtain ⟨⟨-, z2⟩, -, ⟨-, m2⟩, hd⟩ := lem_basic h
  apply toL_mem_gen 0 β₂ m2 z2
  intro v hv
  have := (hd rfl v hv).2
  omega

/-- Under `N` with `x ≥ 4`, the bidding functions of a pure equilibrium are candidates
(Lemmas 11 and 12). -/
lemma cand_N {x : ℕ} (hx : 4 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .N β₁ β₂) :
    toL β₂ ∈ gen 0 x := by
  obtain ⟨⟨-, z2⟩, -, ⟨-, m2⟩, -⟩ := lem_basic h
  apply toL_mem_gen 0 β₂ m2 z2
  intro v hv
  have := (lem_lost hx h v hv).2
  omega

/-- Under either rule, the bidding functions of a pure equilibrium are nondecreasing with
`β(0) = 0` and `β(v) ≤ v` (Lemma 11). -/
lemma cand_le {rule : Rule} {x : ℕ} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq rule β₁ β₂) : toL β₂ ∈ gen 1 x := by
  obtain ⟨⟨-, z2⟩, hb, ⟨-, m2⟩, -⟩ := lem_basic h
  apply toL_mem_gen 1 β₂ m2 z2
  intro v _
  have := (hb v).2
  omega

/-! ### Bidding functions given by their lists of bids -/

/-- The bidding function with the list of bids `l` (a bid above `x` is cut to `x`). -/
def ofL (x : ℕ) (l : List ℕ) : Fin (x + 1) → Fin (x + 1) :=
  fun v => ⟨min (l.getD v 0) x, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The bids of Theorem 9 for `x = 8`: `(0,0,0,0,1,1,2,3,3)`. -/
def b8 : Fin 9 → Fin 9 := ofL 8 [0, 0, 0, 0, 1, 1, 2, 3, 3]

/-- The first bidding function of Theorem 10 for `x = 8`: `(0,0,0,0,2,2,2,4,4)`. -/
def bA : Fin 9 → Fin 9 := ofL 8 [0, 0, 0, 0, 2, 2, 2, 4, 4]

/-- The second bidding function of Theorem 10 for `x = 8`: `(0,0,0,1,1,1,3,3,3)`. -/
def bB : Fin 9 → Fin 9 := ofL 8 [0, 0, 0, 1, 1, 1, 3, 3, 3]

lemma toL_b8 : toL b8 = [0, 0, 0, 0, 1, 1, 2, 3, 3] := by decide +kernel

lemma toL_bA : toL bA = [0, 0, 0, 0, 2, 2, 2, 4, 4] := by decide +kernel

lemma toL_bB : toL bB = [0, 0, 0, 1, 1, 1, 3, 3, 3] := by decide +kernel

lemma b8_apply : (fun v => (b8 v : ℕ)) = ![0, 0, 0, 0, 1, 1, 2, 3, 3] := by
  funext v
  fin_cases v <;> rfl

lemma bA_apply : (fun v => (bA v : ℕ)) = ![0, 0, 0, 0, 2, 2, 2, 4, 4] := by
  funext v
  fin_cases v <;> rfl

lemma bB_apply : (fun v => (bB v : ℕ)) = ![0, 0, 0, 1, 1, 1, 3, 3, 3] := by
  funext v
  fin_cases v <;> rfl

/-! ### The results for `x ≤ 8` -/

/-- No pure equilibrium for `x = 6` and `x = 7` when ties are broken at random. -/
theorem noEq_R6 (β₁ β₂ : Fin 7 → Fin 7) : ¬ IsPureEq .R β₁ β₂ := fun h => by
  simpa using search_sound check_R6 h (cand_R h)

theorem noEq_R7 (β₁ β₂ : Fin 8 → Fin 8) : ¬ IsPureEq .R β₁ β₂ := fun h => by
  simpa using search_sound check_R7 h (cand_R h)

/-- No pure equilibrium for `x = 6` and `x = 7` when ties are lost. -/
theorem noEq_N6 (β₁ β₂ : Fin 7 → Fin 7) : ¬ IsPureEq .N β₁ β₂ := fun h => by
  simpa using search_sound check_N6 h (cand_N (by norm_num) h)

theorem noEq_N7 (β₁ β₂ : Fin 8 → Fin 8) : ¬ IsPureEq .N β₁ β₂ := fun h => by
  simpa using search_sound check_N7 h (cand_N (by norm_num) h)

/-- `x = 8`, ties broken at random: the only pure equilibrium is `(b8, b8)`. -/
theorem eq_R8 (β₁ β₂ : Fin 9 → Fin 9) : IsPureEq .R β₁ β₂ ↔ β₁ = b8 ∧ β₂ = b8 := by
  constructor
  · intro h
    have := search_sound check_R8 h (cand_R h)
    simp only [E8R, List.mem_singleton, Prod.mk.injEq] at this
    exact ⟨toL_injective (this.1.trans toL_b8.symm), toL_injective (this.2.trans toL_b8.symm)⟩
  · rintro ⟨rfl, rfl⟩
    rw [isPureEq_iff_eqCheck, toL_b8]
    decide +kernel

/-- `x = 8`, ties lost: the only pure equilibria are `(bA, bB)` and `(bB, bA)`. -/
theorem eq_N8 (β₁ β₂ : Fin 9 → Fin 9) :
    IsPureEq .N β₁ β₂ ↔ (β₁ = bA ∧ β₂ = bB) ∨ (β₁ = bB ∧ β₂ = bA) := by
  constructor
  · intro h
    have := search_sound check_N8 h (cand_N (by norm_num) h)
    simp only [E8N, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨toL_injective (h1.trans toL_bA.symm), toL_injective (h2.trans toL_bB.symm)⟩
    · exact Or.inr ⟨toL_injective (h1.trans toL_bB.symm), toL_injective (h2.trans toL_bA.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [isPureEq_iff_eqCheck, toL_bA, toL_bB]
      decide +kernel
    · rw [isPureEq_iff_eqCheck, toL_bA, toL_bB]
      decide +kernel

/-- No symmetric pure equilibrium for `x = 3, 4, 5` when ties are lost. -/
theorem noSymEq_N3 (β : Fin 4 → Fin 4) : ¬ IsPureEq .N β β := fun h =>
  searchSym_sound checkSym_N3 h (cand_le h)

theorem noSymEq_N4 (β : Fin 5 → Fin 5) : ¬ IsPureEq .N β β := fun h =>
  searchSym_sound checkSym_N4 h (cand_N (by norm_num) h)

theorem noSymEq_N5 (β : Fin 6 → Fin 6) : ¬ IsPureEq .N β β := fun h =>
  searchSym_sound checkSym_N5 h (cand_N (by norm_num) h)

/-! ### Witnesses from Table `ap:tab:list` -/

/-- A pure equilibrium for each `x ≤ 5`, ties broken at random: the symmetric equilibria
`0`, `00`, `000`, `0001`, `00011`, `000112` of Table `ap:tab:list`. -/
def witR : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | 2 => [0, 0, 0]
  | 3 => [0, 0, 0, 1]
  | 4 => [0, 0, 0, 1, 1]
  | _ => [0, 0, 0, 1, 1, 2]

theorem exists_R_small (x : ℕ) (hx : x ≤ 5) :
    IsPureEq .R (ofL x (witR x)) (ofL x (witR x)) := by
  rw [isPureEq_iff_eqCheck]
  interval_cases x <;> decide +kernel

/-- A pure equilibrium for each `x ≤ 5`, ties lost: `0/0`, `00/00`, `001/001`, `0002/0011`,
`00022/00111`, `000113/000122` of Table `ap:tab:list`. -/
def witN : ℕ → List ℕ × List ℕ
  | 0 => ([0], [0])
  | 1 => ([0, 0], [0, 0])
  | 2 => ([0, 0, 1], [0, 0, 1])
  | 3 => ([0, 0, 0, 2], [0, 0, 1, 1])
  | 4 => ([0, 0, 0, 2, 2], [0, 0, 1, 1, 1])
  | _ => ([0, 0, 0, 1, 1, 3], [0, 0, 0, 1, 2, 2])

theorem exists_N_small (x : ℕ) (hx : x ≤ 5) :
    IsPureEq .N (ofL x (witN x).1) (ofL x (witN x).2) := by
  rw [isPureEq_iff_eqCheck]
  interval_cases x <;> decide +kernel

/-- A symmetric pure equilibrium for `x ≤ 2`, ties lost. -/
theorem existsSym_N_small (x : ℕ) (hx : x ≤ 2) :
    IsPureEq .N (ofL x (witN x).1) (ofL x (witN x).1) := by
  rw [isPureEq_iff_eqCheck]
  interval_cases x <;> decide +kernel

/-- Pure equilibria with a bid equal to the value for `x = 1, 2, 3`, ties lost: `00/01`,
`000/011`, `0011/0022` of Table `ap:tab:list`; the second bidding function bids its value at the
value `x` for `x = 1`, at the value 1 for `x = 2`, and at the value 2 for `x = 3`. -/
def witV : ℕ → List ℕ × List ℕ
  | 1 => ([0, 0], [0, 1])
  | 2 => ([0, 0, 0], [0, 1, 1])
  | _ => ([0, 0, 1, 1], [0, 0, 2, 2])

theorem exists_N_valueBid (x : ℕ) (hx1 : 1 ≤ x) (hx3 : x ≤ 3) :
    IsPureEq .N (ofL x (witV x).1) (ofL x (witV x).2) ∧
      ∃ v : Fin (x + 1), 1 ≤ (v : ℕ) ∧ (ofL x (witV x).2 v : ℕ) = v := by
  constructor
  · rw [isPureEq_iff_eqCheck]
    interval_cases x <;> decide +kernel
  · interval_cases x
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩

end Auctions.AllPaySmall
