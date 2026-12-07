import KuhnLean.Auctions.AllPaySmall

/-!
# The all-pay auction with two bidders: Tables `ap:tab:counts` and `ap:tab:list`

*Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous Benchmarks*
(`auctions_src/15_discrete_auctions/main.tex`), Part II: the pure equilibria for `x ≤ 8`, as
listed in Table `ap:tab:list` (here as ordered pairs, the exchange of the bidders included) and
counted in Table `ap:tab:counts`.

`table_R` and `table_N` show that, for `x ≤ 8`, a pair of bidding functions is a pure equilibrium
if and only if its pair of lists of bids is in `tableR x`, resp. `tableN x`; `counts_R` and
`counts_N` give the numbers of Table `ap:tab:counts`.  `card_cand8` is the count of Section
`ap:sec:small`: for `x = 8` there are 4862 nondecreasing bidding functions with `β(0) = 0` and
`β(v) ≤ v`.
-/

namespace Auctions.AllPayTable

open Auctions.AllPayModel Auctions.AllPaySearch Auctions.AllPaySmall

/-- The pure equilibria with ties broken at random, as ordered pairs of lists of bids. -/
def tableR : ℕ → List (List ℕ × List ℕ)
  | 0 => [([0], [0])]
  | 1 => [([0, 0], [0, 0])]
  | 2 => [([0, 0, 0], [0, 0, 0]), ([0, 0, 0], [0, 0, 1]), ([0, 0, 1], [0, 0, 0]),
          ([0, 0, 1], [0, 0, 1])]
  | 3 => [([0, 0, 0, 1], [0, 0, 0, 1]), ([0, 0, 0, 1], [0, 0, 1, 1]),
          ([0, 0, 1, 1], [0, 0, 0, 1]), ([0, 0, 1, 1], [0, 0, 1, 1])]
  | 4 => [([0, 0, 0, 1, 1], [0, 0, 0, 1, 1])]
  | 5 => [([0, 0, 0, 1, 1, 2], [0, 0, 0, 1, 1, 2]), ([0, 0, 0, 1, 1, 2], [0, 0, 0, 1, 2, 2]),
          ([0, 0, 0, 1, 2, 2], [0, 0, 0, 1, 1, 2]), ([0, 0, 0, 1, 2, 2], [0, 0, 0, 1, 2, 2])]
  | 8 => E8R
  | _ => []

/-- The pure equilibria with ties lost, as ordered pairs of lists of bids. -/
def tableN : ℕ → List (List ℕ × List ℕ)
  | 0 => [([0], [0])]
  | 1 => [([0, 0], [0, 0]), ([0, 0], [0, 1]), ([0, 1], [0, 0])]
  | 2 => [([0, 0, 0], [0, 1, 1]), ([0, 0, 1], [0, 0, 1]), ([0, 1, 1], [0, 0, 0])]
  | 3 => [([0, 0, 0, 2], [0, 0, 1, 1]), ([0, 0, 1, 1], [0, 0, 0, 2]),
          ([0, 0, 1, 1], [0, 0, 1, 2]), ([0, 0, 1, 1], [0, 0, 2, 2]),
          ([0, 0, 1, 2], [0, 0, 1, 1]), ([0, 0, 2, 2], [0, 0, 1, 1])]
  | 4 => [([0, 0, 0, 2, 2], [0, 0, 1, 1, 1]), ([0, 0, 1, 1, 1], [0, 0, 0, 2, 2])]
  | 5 => [([0, 0, 0, 1, 1, 3], [0, 0, 0, 1, 2, 2]), ([0, 0, 0, 1, 1, 3], [0, 0, 0, 2, 2, 2]),
          ([0, 0, 0, 1, 2, 2], [0, 0, 0, 1, 1, 3]), ([0, 0, 0, 1, 2, 2], [0, 0, 1, 1, 3, 3]),
          ([0, 0, 0, 2, 2, 2], [0, 0, 0, 1, 1, 3]), ([0, 0, 0, 2, 2, 2], [0, 0, 1, 1, 1, 3]),
          ([0, 0, 0, 2, 2, 2], [0, 0, 1, 1, 3, 3]), ([0, 0, 1, 1, 1, 3], [0, 0, 0, 2, 2, 2]),
          ([0, 0, 1, 1, 3, 3], [0, 0, 0, 1, 2, 2]), ([0, 0, 1, 1, 3, 3], [0, 0, 0, 2, 2, 2])]
  | 8 => E8N
  | _ => []

/-- Every listed pair is a pure equilibrium (checked by `eqCheck`). -/
def tableOK (rule : Rule) (x : ℕ) (E : List (List ℕ × List ℕ)) : Bool :=
  E.all (fun p => eqCheck rule x p.1 p.2)

theorem tableR_ok : ∀ x ≤ 8, tableOK .R x (tableR x) = true := by decide +kernel

theorem tableN_ok : ∀ x ≤ 8, tableOK .N x (tableN x) = true := by decide +kernel

/-- The searches for `x ≤ 5`. -/
theorem searchR_small : ∀ x ≤ 5, checkAll .R x (gen 0 x) (tableR x) = true := by decide +kernel

theorem searchN_small : (∀ x ≤ 3, checkAll .N x (gen 1 x) (tableN x) = true) ∧
    checkAll .N 4 (gen 0 4) (tableN 4) = true ∧ checkAll .N 5 (gen 0 5) (tableN 5) = true := by
  decide +kernel

/-- The list of bids of a list given as a bidding function. -/
lemma toL_ofL (x : ℕ) (l : List ℕ) (hl : l.length = x + 1) (hb : ∀ b ∈ l, b ≤ x) :
    toL (ofL x l) = l := by
  apply List.ext_getElem
  · simp [length_toL, hl]
  · intro i h₁ h₂
    have hi : i < x + 1 := by simpa [length_toL] using h₁
    have e := getD_toL (ofL x l) i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁] at e
    simp only [Option.getD_some] at e
    rw [e]
    simp only [ext, hi, dite_true, ofL]
    have hmem : l[i] ∈ l := List.getElem_mem h₂
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
    simp [hb _ hmem]

/-- If the equilibria are exactly the pairs of a list `E` without repetitions, of lists of
length `x + 1` with entries at most `x`, then their number is the length of `E`. -/
lemma ncard_eq_length {rule : Rule} {x : ℕ} {E : List (List ℕ × List ℕ)} (hE : E.Nodup)
    (hval : ∀ p ∈ E, p.1.length = x + 1 ∧ p.2.length = x + 1 ∧ (∀ b ∈ p.1, b ≤ x) ∧
      (∀ b ∈ p.2, b ≤ x))
    (h : ∀ β₁ β₂ : Fin (x + 1) → Fin (x + 1), IsPureEq rule β₁ β₂ ↔ (toL β₁, toL β₂) ∈ E) :
    {p : (Fin (x + 1) → Fin (x + 1)) × (Fin (x + 1) → Fin (x + 1)) |
      IsPureEq rule p.1 p.2}.ncard = E.length := by
  set φ : (Fin (x + 1) → Fin (x + 1)) × (Fin (x + 1) → Fin (x + 1)) → List ℕ × List ℕ :=
    fun p => (toL p.1, toL p.2) with hφ
  have hinj : Function.Injective φ := by
    intro p q hpq
    simp only [hφ, Prod.mk.injEq] at hpq
    exact Prod.ext (toL_injective hpq.1) (toL_injective hpq.2)
  have himage : φ '' {p | IsPureEq rule p.1 p.2} = {e | e ∈ E} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h p.1 p.2).1 hp
    · intro he
      obtain ⟨h1, h2, h3, h4⟩ := hval e he
      refine ⟨(ofL x e.1, ofL x e.2), ?_, ?_⟩
      · show IsPureEq rule (ofL x e.1) (ofL x e.2)
        rw [h, toL_ofL x e.1 h1 h3, toL_ofL x e.2 h2 h4]
        exact he
      · simp only [hφ, toL_ofL x e.1 h1 h3, toL_ofL x e.2 h2 h4]
  rw [← Set.ncard_image_of_injective _ hinj, himage]
  rw [show {e | e ∈ E} = (E.toFinset : Set (List ℕ × List ℕ)) by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hE]

/-- **Table `ap:tab:list`, ties broken at random**: for `x ≤ 8`, a pair of bidding functions is
a pure equilibrium if and only if its pair of lists of bids is listed in `tableR x`. -/
theorem table_R (x : ℕ) (hx : x ≤ 8) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) :
    IsPureEq .R β₁ β₂ ↔ (toL β₁, toL β₂) ∈ tableR x := by
  constructor
  · intro h
    by_cases h5 : x ≤ 5
    · exact search_sound (searchR_small x h5) h (cand_R h)
    · interval_cases x
      · exact absurd h (noEq_R6 β₁ β₂)
      · exact absurd h (noEq_R7 β₁ β₂)
      · exact search_sound check_R8 h (cand_R h)
  · intro hm
    rw [isPureEq_iff_eqCheck]
    exact List.all_eq_true.1 (tableR_ok x hx) _ hm

/-- **Table `ap:tab:list`, ties lost**: for `x ≤ 8`, a pair of bidding functions is a pure
equilibrium if and only if its pair of lists of bids is listed in `tableN x`. -/
theorem table_N (x : ℕ) (hx : x ≤ 8) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) :
    IsPureEq .N β₁ β₂ ↔ (toL β₁, toL β₂) ∈ tableN x := by
  constructor
  · intro h
    by_cases h3 : x ≤ 3
    · exact search_sound (searchN_small.1 x h3) h (cand_le h)
    · interval_cases x
      · exact search_sound searchN_small.2.1 h (cand_N le_rfl h)
      · exact search_sound searchN_small.2.2 h (cand_N (by norm_num) h)
      · exact absurd h (noEq_N6 β₁ β₂)
      · exact absurd h (noEq_N7 β₁ β₂)
      · exact search_sound check_N8 h (cand_N (by norm_num) h)
  · intro hm
    rw [isPureEq_iff_eqCheck]
    exact List.all_eq_true.1 (tableN_ok x hx) _ hm

/-- The pairs of a table: no repetitions, lists of length `x + 1` with entries at most `x`. -/
def wellFormed (x : ℕ) (E : List (List ℕ × List ℕ)) : Bool :=
  decide E.Nodup && E.all (fun p => p.1.length == x + 1 && p.2.length == x + 1 &&
    p.1.all (fun b => decide (b ≤ x)) && p.2.all (fun b => decide (b ≤ x)))

theorem wellFormed_spec {x : ℕ} {E : List (List ℕ × List ℕ)} (h : wellFormed x E = true) :
    E.Nodup ∧ ∀ p ∈ E, p.1.length = x + 1 ∧ p.2.length = x + 1 ∧ (∀ b ∈ p.1, b ≤ x) ∧
      (∀ b ∈ p.2, b ≤ x) := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    at h
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.2 p hp
  exact ⟨h1, h2, h3, h4⟩

theorem tables_wellFormed : ∀ x ≤ 8, wellFormed x (tableR x) = true ∧
    wellFormed x (tableN x) = true := by
  decide +kernel

/-- The number of pure equilibria for `x = 0, …, 8`, ties broken at random:
`1, 1, 4, 4, 1, 4, 0, 0, 1` (Table `ap:tab:counts`). -/
theorem counts_R (x : ℕ) (hx : x ≤ 8) :
    {p : (Fin (x + 1) → Fin (x + 1)) × (Fin (x + 1) → Fin (x + 1)) |
      IsPureEq .R p.1 p.2}.ncard = [1, 1, 4, 4, 1, 4, 0, 0, 1].getD x 0 := by
  obtain ⟨hnd, hval⟩ := wellFormed_spec (tables_wellFormed x hx).1
  rw [ncard_eq_length hnd hval (table_R x hx)]
  interval_cases x <;> rfl

/-- The number of pure equilibria for `x = 0, …, 8`, ties lost:
`1, 3, 3, 6, 2, 10, 0, 0, 2` (Table `ap:tab:counts`). -/
theorem counts_N (x : ℕ) (hx : x ≤ 8) :
    {p : (Fin (x + 1) → Fin (x + 1)) × (Fin (x + 1) → Fin (x + 1)) |
      IsPureEq .N p.1 p.2}.ncard = [1, 3, 3, 6, 2, 10, 0, 0, 2].getD x 0 := by
  obtain ⟨hnd, hval⟩ := wellFormed_spec (tables_wellFormed x hx).2
  rw [ncard_eq_length hnd hval (table_N x hx)]
  interval_cases x <;> rfl

/-- The symmetric pure equilibria and those with a bid equal to the value, in the lists:
`1, 1, 2, 2, 1, 2, 0, 0, 1` symmetric ones under `R`; under `N`, `1, 1, 1, 0, …, 0` symmetric
ones and `0, 2, 2, 2, 0, …, 0` with a bid equal to the value (Table `ap:tab:counts`); under `R`
none has a bid equal to the value. -/
theorem table_counts_detail :
    ((List.range 9).map fun x => ((tableR x).filter fun p => p.1 == p.2).length) =
      [1, 1, 2, 2, 1, 2, 0, 0, 1] ∧
    ((List.range 9).map fun x => ((tableN x).filter fun p => p.1 == p.2).length) =
      [1, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    ((List.range 9).map fun x => ((tableN x).filter fun p =>
      ((List.range' 1 x).any fun v => p.1.getD v 0 == v || p.2.getD v 0 == v)).length) =
      [0, 2, 2, 2, 0, 0, 0, 0, 0] ∧
    ((List.range 9).map fun x => ((tableR x).filter fun p =>
      ((List.range' 1 x).any fun v => p.1.getD v 0 == v || p.2.getD v 0 == v)).length) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-! ### The candidate functions of Section `ap:sec:small` -/

/-- The lists of `gen d v` are pairwise different. -/
lemma gen_nodup (d : ℕ) : ∀ v, (gen d v).Nodup
  | 0 => by simp [gen]
  | v + 1 => by
    rw [gen, List.nodup_flatMap]
    refine ⟨fun l _ => (List.nodup_range' 1 (by norm_num)).map fun a b h => ?_,
      (gen_nodup d v).imp ?_⟩
    · simpa using h
    · intro l l' hne e he he'
      simp only [List.mem_map] at he he'
      obtain ⟨b, -, rfl⟩ := he
      obtain ⟨b', -, h⟩ := he'
      exact hne (List.append_inj' h.symm rfl).1

/-- The conditions of Lemma 11 (a)-(c) on a list of bids `[β(0), …, β(x)]`: length `x + 1`,
`β(j) ≤ j` for every `j` (so `β(0) = 0`), and `β(i) ≤ β(i + 1)` for `i < x`. -/
def candOK (x : ℕ) (l : List ℕ) : Bool :=
  l.length == x + 1 && (List.range (x + 1)).all (fun j => decide (l.getD j 0 ≤ j)) &&
    (List.range x).all fun i => decide (l.getD i 0 ≤ l.getD (i + 1) 0)

theorem gen_candOK : (gen 1 8).all (candOK 8) = true := by decide +kernel

theorem gen_length : (gen 1 8).length = 4862 := by decide +kernel

/-- Section `ap:sec:small`: for `x = 8` there are 4862 nondecreasing bidding functions with
`β(0) = 0` and `β(v) ≤ v` (the functions to which Lemma 11 reduces the pure equilibria). -/
theorem card_cand8 :
    {β : Fin 9 → Fin 9 | Monotone β ∧ β 0 = 0 ∧ ∀ v, β v ≤ v}.ncard = 4862 := by
  have hinj : Function.Injective (toL : (Fin 9 → Fin 9) → List ℕ) := fun _ _ h => toL_injective h
  have himage : toL '' {β : Fin 9 → Fin 9 | Monotone β ∧ β 0 = 0 ∧ ∀ v, β v ≤ v} =
      ↑(gen 1 8).toFinset := by
    ext l
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨β, ⟨hm, h0, hle⟩, rfl⟩
      refine toL_mem_gen 1 β hm h0 fun v _ => ?_
      have := hle v
      rw [Fin.le_def] at this
      omega
    · intro hl
      have hok := List.all_eq_true.1 gen_candOK l hl
      simp only [candOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hok
      obtain ⟨⟨hlen, hj⟩, hi⟩ := hok
      have hb : ∀ b ∈ l, b ≤ 8 := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have := hj i (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
        simp only [Option.getD_some] at this
        omega
      refine ⟨ofL 8 l, ⟨?_, ?_, ?_⟩, toL_ofL 8 l hlen hb⟩
      · rw [Fin.monotone_iff_le_succ]
        intro i
        rw [Fin.le_def]
        have := hi i i.isLt
        simp only [ofL, Fin.val_castSucc, Fin.val_succ]
        omega
      · apply Fin.ext
        have := hj 0 (by norm_num)
        simp only [ofL, Fin.val_zero]
        omega
      · intro v
        rw [Fin.le_def]
        have := hj v v.isLt
        simp only [ofL]
        omega
  rw [← Set.ncard_image_of_injective _ hinj, himage, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (gen_nodup 1 8), gen_length]

end Auctions.AllPayTable
