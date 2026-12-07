import KuhnLean.War.PvCompute

/-!
# Private values on a grid: all pure equilibria with nondecreasing bidding functions

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*,
Remark `rem:pvcomp`.

This file builds a verified enumeration of the pure equilibria `(β₁, β₂)` in which both bidding
functions are nondecreasing, in the integer form of `War.PvCompute` (payoffs times `2S`).

* For a rival list `L` (the bids `β 0, …, β x`), `brSets rule L y` is the list, over the values
  `v = 0, …, x`, of the sets of best bids; `mem_brSets` identifies it with the payoffs `WL`.
* `ndWithin sets lo` lists the nondecreasing lists whose `v`-th entry lies in `sets[v]`
  (`mem_ndWithin`).
* `outer x y` lists the nondecreasing lists of length `x + 1` with entries in `{0, …, y}`.
* `eqPairs rule x y` lists the pairs `(toList β₁, toList β₂)`: for every nondecreasing `L2`, the
  nondecreasing best replies `L1` to it, kept if `L2` is a best reply to `L1`. `mem_eqPairs` and
  `nodup_eqPairs` show that it lists every monotone pure equilibrium exactly once.
* `cntP rule y P (outer x y)` counts the pairs of `eqPairs` that satisfy the test `P`
  (`length_filter_eqPairsOf`); it is the function that the kernel evaluates. `card_eq_cntP` gives
  the number of monotone pure equilibria, and `concede_of_cntP` the conceding bidder.
* `cntP_take_drop` and `cntP_drop_split` split a count into blocks of consecutive lists.

The functions evaluated by the kernel are written with the recursors `List.rec` and `Nat.rec`
(hence `noncomputable`), which the kernel reduces faster than structural recursion; the lemmas
`mapR_eq`, `filterR_eq`, … identify the list functions among them with the library functions.
-/

namespace War.PvAll

open War.PvModel War.PvCompute

/-! ### List functions written with the recursors -/

section Rec

variable {α β : Type}

/-- `List.map`, with the recursor. -/
noncomputable def mapR (f : α → β) (l : List α) : List β :=
  List.rec [] (fun a _ ih => f a :: ih) l

/-- `List.filter`, with the recursor. -/
noncomputable def filterR (p : α → Bool) (l : List α) : List α :=
  List.rec [] (fun a _ ih => bif p a then a :: ih else ih) l

/-- `List.append`, with the recursor. -/
noncomputable def appendR (l₁ l₂ : List α) : List α :=
  List.rec l₂ (fun a _ ih => a :: ih) l₁

/-- `List.flatMap`, with the recursor. -/
noncomputable def flatMapR (f : α → List β) (l : List α) : List β :=
  List.rec [] (fun a _ ih => appendR (f a) ih) l

/-- `List.length`, with the recursor. -/
noncomputable def lenR (l : List α) : ℕ :=
  List.rec 0 (fun _ _ n => n + 1) l

/-- `List.sum`, with the recursor. -/
noncomputable def sumR (l : List ℕ) : ℕ :=
  List.rec 0 (fun a _ s => a + s) l

/-- `List.range' i n`, with the recursor. -/
noncomputable def rangeFrom (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih i => i :: ih (i + 1)) n

/-- `List.range n`, with the recursor. -/
noncomputable def rangeR (n : ℕ) : List ℕ := rangeFrom n 0

lemma mapR_eq (f : α → β) (l : List α) : mapR f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

lemma filterR_eq (p : α → Bool) (l : List α) : filterR p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (bif p a then a :: filterR p l else filterR p l) = _
    rw [List.filter_cons, ih]
    cases p a <;> rfl

lemma appendR_eq (l₁ l₂ : List α) : appendR l₁ l₂ = l₁ ++ l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

lemma flatMapR_eq (f : α → List β) (l : List α) : flatMapR f l = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appendR (f a) (flatMapR f l) = _
    rw [appendR_eq, ih, List.flatMap_cons]

lemma lenR_eq (l : List α) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· + 1) ih

lemma sumR_eq (l : List ℕ) : sumR l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show a + sumR l = _
    rw [ih, List.sum_cons]

lemma rangeFrom_eq (n i : ℕ) : rangeFrom n i = List.range' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show i :: rangeFrom n (i + 1) = _
    rw [ih, List.range'_succ]

lemma rangeR_eq (n : ℕ) : rangeR n = List.range n := by
  rw [rangeR, rangeFrom_eq, List.range_eq_range']

end Rec

/-! ### Best bids against a list of rival bids -/

/-- The coefficient of the value in `pay2`: `pay2 rule v b r = v * ca rule r b - ce r b`. -/
def ca : Rule → ℕ → ℕ → ℕ
  | .R, r, b => bif Nat.blt r b then 2 else bif Nat.beq r b then 1 else 0
  | .N, r, b => bif Nat.blt r b then 2 else 0

/-- The cost part of `pay2`. -/
def ce (r b : ℕ) : ℕ := bif Nat.blt r b then 2 * r else 2 * b

lemma blt_dec (r b : ℕ) : Nat.blt r b = decide (r < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]

lemma ble_dec (r b : ℕ) : Nat.ble r b = decide (r ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

lemma beq_dec (r b : ℕ) : Nat.beq r b = decide (r = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

lemma pay2_eq (rule : Rule) (v b r : ℕ) : pay2 rule v b r = (v : ℤ) * ca rule r b - ce r b := by
  cases rule <;> simp only [pay2, ca, ce, blt_dec, beq_dec, Bool.cond_decide] <;> split_ifs <;>
    push_cast <;> ring

/-- `∑_r ca rule r b` over the rival bids `L`. -/
noncomputable def sumA (rule : Rule) (L : List ℕ) (b : ℕ) : ℕ :=
  List.rec 0 (fun r _ s => ca rule r b + s) L

/-- `∑_r ce r b` over the rival bids `L`. -/
noncomputable def sumE (L : List ℕ) (b : ℕ) : ℕ :=
  List.rec 0 (fun r _ s => ce r b + s) L

lemma WL_eq (rule : Rule) (L : List ℕ) (v b : ℕ) :
    WL rule L v b = (v : ℤ) * sumA rule L b - sumE L b := by
  induction L with
  | nil => simp [WL, sumA, sumE]
  | cons r L ih =>
    have hA : sumA rule (r :: L) b = ca rule r b + sumA rule L b := rfl
    have hE : sumE (r :: L) b = ce r b + sumE L b := rfl
    simp only [WL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hA, hE, pay2_eq]
    push_cast
    ring

/-- The largest entry of a list (0 for the empty list). -/
noncomputable def lmax (l : List ℕ) : ℕ :=
  List.rec 0 (fun a _ m => bif Nat.ble a m then m else a) l

lemma lmax_cons (a : ℕ) (l : List ℕ) : lmax (a :: l) = max a (lmax l) := by
  show (bif Nat.ble a (lmax l) then lmax l else a) = _
  rw [ble_dec, Bool.cond_decide]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (by omega)).symm

lemma le_lmax {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [lmax_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma lmax_mem {l : List ℕ} (h : l ≠ []) : lmax l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons b l ih =>
    rw [lmax_cons]
    rcases max_choice b (lmax l) with e | e <;> rw [e]
    · exact List.mem_cons_self
    · by_cases hl : l = []
      · subst hl
        have : lmax [] = 0 := rfl
        rw [this] at e ⊢
        have : b = 0 := by have := le_max_left b 0; omega
        subst this
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hl)

/-- The indices `i, i+1, …` at which the list takes the value `M`. -/
noncomputable def idxEq (M : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun s _ ih i => bif Nat.beq s M then i :: ih (i + 1) else ih (i + 1)) l

lemma idxEq_cons (M s : ℕ) (l : List ℕ) (i : ℕ) :
    idxEq M (s :: l) i = if s = M then i :: idxEq M l (i + 1) else idxEq M l (i + 1) := by
  show (bif Nat.beq s M then i :: idxEq M l (i + 1) else idxEq M l (i + 1)) = _
  rw [beq_dec, Bool.cond_decide]

lemma mem_idxEq (M : ℕ) (l : List ℕ) (i b : ℕ) :
    b ∈ idxEq M l i ↔ i ≤ b ∧ b < i + l.length ∧ l.getD (b - i) 0 = M := by
  induction l generalizing i with
  | nil => simp [idxEq]; omega
  | cons s l ih =>
    rw [idxEq_cons]
    have key : b ∈ idxEq M l (i + 1) ↔ i < b ∧ b < i + (l.length + 1) ∧
        (s :: l).getD (b - i) 0 = M := by
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [show b - i = (b - (i + 1)) + 1 by omega, List.getD_cons_succ]
        exact h3
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [show b - i = (b - (i + 1)) + 1 by omega, List.getD_cons_succ] at h3
        exact h3
    simp only [List.length_cons]
    split_ifs with hs
    · rw [List.mem_cons, key]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · refine ⟨le_refl _, by omega, ?_⟩
          simpa using hs
        · exact ⟨h1.le, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, h2, h3⟩
    · rw [key]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1.le, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h
          simp at h3
          exact absurd h3 hs
        · exact h

lemma nodup_idxEq (M : ℕ) (l : List ℕ) (i : ℕ) : (idxEq M l i).Nodup := by
  induction l generalizing i with
  | nil => exact List.nodup_nil
  | cons s l ih =>
    rw [idxEq_cons]
    split_ifs
    · refine List.nodup_cons.2 ⟨fun h => ?_, ih _⟩
      have := (mem_idxEq M l (i + 1) i).1 h
      omega
    · exact ih _

/-- The list of the entries `v * a + K - e` for the pairs of entries `a` of `A` and `e` of `E`. -/
noncomputable def scores (K v : ℕ) (A : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih E =>
      List.casesOn (motive := fun _ => List ℕ) E [] (fun e es => (v * a + K - e) :: ih es)) A

lemma scores_eq (K v : ℕ) (A E : List ℕ) :
    scores K v A E = List.zipWith (fun a e => v * a + K - e) A E := by
  induction A generalizing E with
  | nil => rfl
  | cons a A ih =>
    cases E with
    | nil => rfl
    | cons e E =>
      show (v * a + K - e) :: scores K v A E = _
      rw [ih, List.zipWith_cons_cons]

/-- For every value `v = 0, …, |L| - 1`, the set of best bids in `{0, …, y}` against the rival
bids `L`: the indices of the largest entries of `v * A + K - E`. -/
noncomputable def brSets (rule : Rule) (L : List ℕ) (y : ℕ) : List (List ℕ) :=
  let A := mapR (sumA rule L) (rangeR (y + 1))
  let E := mapR (sumE L) (rangeR (y + 1))
  mapR (fun v => let sc := scores (lmax E) v A E; idxEq (lmax sc) sc 0) (rangeR (lenR L))

/-- The list of scores `v * sumA + K - sumE` over the bids `0, …, y`. -/
noncomputable def scoreList (rule : Rule) (L : List ℕ) (y v : ℕ) : List ℕ :=
  scores (lmax ((List.range (y + 1)).map (sumE L))) v ((List.range (y + 1)).map (sumA rule L))
    ((List.range (y + 1)).map (sumE L))

lemma getD_brSets (rule : Rule) (L : List ℕ) (y v : ℕ) :
    (brSets rule L y).getD v [] =
      if v < L.length then idxEq (lmax (scoreList rule L y v)) (scoreList rule L y v) 0
      else [] := by
  simp only [brSets, scoreList, mapR_eq, rangeR_eq, lenR_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

lemma length_scoreList (rule : Rule) (L : List ℕ) (y v : ℕ) :
    (scoreList rule L y v).length = y + 1 := by
  simp [scoreList, scores_eq]

lemma sumE_le (L : List ℕ) {y d : ℕ} (hd : d ≤ y) :
    sumE L d ≤ lmax ((List.range (y + 1)).map (sumE L)) :=
  le_lmax (List.mem_map.2 ⟨d, List.mem_range.2 (by omega), rfl⟩)

lemma getD_scoreList (rule : Rule) (L : List ℕ) {y d : ℕ} (v : ℕ) (hd : d ≤ y) :
    ((scoreList rule L y v).getD d 0 : ℤ) =
      WL rule L v d + lmax ((List.range (y + 1)).map (sumE L)) := by
  have hE := sumE_le L hd
  have hlt : d < y + 1 := by omega
  rw [scoreList, scores_eq, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
  rw [WL_eq]
  rw [Nat.cast_sub (by nlinarith)]
  push_cast
  ring

/-- An entry of a nonempty list equals its maximum iff no entry is larger. -/
lemma getD_eq_lmax_iff (l : List ℕ) {b : ℕ} (hb : b < l.length) :
    l.getD b 0 = lmax l ↔ ∀ d < l.length, l.getD d 0 ≤ l.getD b 0 := by
  have hmem : ∀ d < l.length, l.getD d 0 ∈ l := fun d hd => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
    exact List.getElem_mem hd
  constructor
  · intro h d hd
    rw [h]
    exact le_lmax (hmem d hd)
  · intro h
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨d, hd, e⟩ := List.getElem_of_mem (lmax_mem hne)
    have h1 := h d hd
    have h2 := le_lmax (hmem b hb)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some, e] at h1
    omega

/-- The best bids: `b` lies in the `v`-th set of `brSets rule L y` iff `v < |L|`, `b ≤ y` and no bid
`d ≤ y` gives a larger payoff against `L`. -/
theorem mem_brSets (rule : Rule) (L : List ℕ) (y v b : ℕ) :
    b ∈ (brSets rule L y).getD v [] ↔
      v < L.length ∧ b ≤ y ∧ ∀ d ≤ y, WL rule L v d ≤ WL rule L v b := by
  rw [getD_brSets]
  split_ifs with hv
  · rw [mem_idxEq, length_scoreList]
    simp only [Nat.sub_zero, zero_le, true_and, zero_add]
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨hv, by omega, fun d hd => ?_⟩
      have := (getD_eq_lmax_iff _ (by rw [length_scoreList]; exact hb)).1 he d
        (by rw [length_scoreList]; omega)
      have h1 := getD_scoreList rule L v hd
      have h2 := getD_scoreList rule L v (show b ≤ y by omega)
      have h3 : ((scoreList rule L y v).getD d 0 : ℤ) ≤ (scoreList rule L y v).getD b 0 := by
        exact_mod_cast this
      linarith
    · rintro ⟨-, hb, hd⟩
      refine ⟨by omega, (getD_eq_lmax_iff _ (by rw [length_scoreList]; omega)).2 fun d hd' => ?_⟩
      rw [length_scoreList] at hd'
      have h1 := getD_scoreList rule L v (show d ≤ y by omega)
      have h2 := getD_scoreList rule L v hb
      have := hd d (by omega)
      have h3 : ((scoreList rule L y v).getD d 0 : ℤ) ≤ (scoreList rule L y v).getD b 0 := by
        linarith
      exact_mod_cast h3
  · simp only [List.not_mem_nil, false_iff, not_and]
    intro h
    exact absurd h hv

lemma length_brSets (rule : Rule) (L : List ℕ) (y : ℕ) : (brSets rule L y).length = L.length := by
  simp [brSets, mapR_eq, rangeR_eq, lenR_eq]

lemma nodup_of_mem_brSets (rule : Rule) (L : List ℕ) (y : ℕ) :
    ∀ s ∈ brSets rule L y, s.Nodup := by
  intro s hs
  simp only [brSets, mapR_eq, List.mem_map] at hs
  obtain ⟨v, -, rfl⟩ := hs
  exact nodup_idxEq _ _ _

/-! ### Lists of sets and nondecreasing selections -/

/-- Membership of a bid in a list. -/
noncomputable def memN (b : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun a _ ih => Nat.beq a b || ih) l

lemma memN_iff (b : ℕ) (l : List ℕ) : memN b l = true ↔ b ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons a l ih =>
    show (Nat.beq a b || memN b l) = true ↔ _
    rw [Bool.or_eq_true, ih, Nat.beq_eq, List.mem_cons, eq_comm]

/-- `memAll L S`: the lists have the same length and the `v`-th entry of `L` lies in `S[v]`. -/
noncomputable def memAll (L : List ℕ) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool)
    (fun S => List.casesOn (motive := fun _ => Bool) S true (fun _ _ => false))
    (fun b _ ih S =>
      List.casesOn (motive := fun _ => Bool) S false (fun s ss => memN b s && ih ss)) L

lemma memAll_nil_nil : memAll [] [] = true := rfl
lemma memAll_nil_cons (s : List ℕ) (ss : List (List ℕ)) : memAll [] (s :: ss) = false := rfl
lemma memAll_cons_nil (b : ℕ) (L : List ℕ) : memAll (b :: L) [] = false := rfl
lemma memAll_cons_cons (b : ℕ) (L : List ℕ) (s : List ℕ) (ss : List (List ℕ)) :
    memAll (b :: L) (s :: ss) = (memN b s && memAll L ss) := rfl

theorem memAll_iff (L : List ℕ) (S : List (List ℕ)) :
    memAll L S = true ↔ L.length = S.length ∧ ∀ v < L.length, L.getD v 0 ∈ S.getD v [] := by
  induction L generalizing S with
  | nil =>
    cases S with
    | nil => simp [memAll_nil_nil]
    | cons s ss => simp [memAll_nil_cons]
  | cons b L ih =>
    cases S with
    | nil => simp [memAll_cons_nil]
    | cons s ss =>
      rw [memAll_cons_cons, Bool.and_eq_true, memN_iff, ih]
      simp only [List.length_cons, add_left_inj]
      constructor
      · rintro ⟨hb, hl, h⟩
        refine ⟨hl, fun v hv => ?_⟩
        cases v with
        | zero => simpa using hb
        | succ w => simpa using h w (by omega)
      · rintro ⟨hl, h⟩
        refine ⟨by simpa using h 0 (by omega), hl, fun w hw => ?_⟩
        simpa using h (w + 1) (by omega)

/-- The nondecreasing lists `L` with `L[v] ∈ sets[v]` and first entry at least `lo`. -/
noncomputable def ndWithin (sets : List (List ℕ)) : ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [[]])
    (fun s _ ih lo => flatMapR (fun b => mapR (b :: ·) (ih b)) (filterR (fun b => Nat.ble lo b) s))
    sets

lemma ndWithin_nil (lo : ℕ) : ndWithin [] lo = [[]] := rfl

lemma ndWithin_cons (s : List ℕ) (ss : List (List ℕ)) (lo : ℕ) :
    ndWithin (s :: ss) lo = (s.filter fun b => Nat.ble lo b).flatMap fun b =>
      (ndWithin ss b).map (b :: ·) := by
  show flatMapR (fun b => mapR (b :: ·) (ndWithin ss b)) (filterR (fun b => Nat.ble lo b) s) = _
  rw [flatMapR_eq, filterR_eq]
  simp only [mapR_eq]

theorem mem_ndWithin (sets : List (List ℕ)) (lo : ℕ) (L : List ℕ) :
    L ∈ ndWithin sets lo ↔ memAll L sets = true ∧ List.Pairwise (· ≤ ·) (lo :: L) := by
  induction sets generalizing lo L with
  | nil =>
    rw [ndWithin_nil]
    cases L with
    | nil => simp [memAll_nil_nil]
    | cons b L => simp [memAll_cons_nil]
  | cons s ss ih =>
    rw [ndWithin_cons]
    cases L with
    | nil => simp [memAll_nil_cons]
    | cons b L =>
      rw [memAll_cons_cons, Bool.and_eq_true, memN_iff]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.cons.injEq, Nat.ble_eq]
      constructor
      · rintro ⟨a, ⟨ha, hla⟩, L', hL', rfl, rfl⟩
        rw [ih] at hL'
        refine ⟨⟨ha, hL'.1⟩, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨fun c hc => ?_, hL'.2⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hla
        · exact le_trans hla (List.rel_of_pairwise_cons hL'.2 hc)
      · rintro ⟨⟨hb, hL⟩, hp⟩
        refine ⟨b, ⟨hb, List.rel_of_pairwise_cons hp List.mem_cons_self⟩, L, ?_, rfl, rfl⟩
        rw [ih]
        exact ⟨hL, (List.pairwise_cons.1 hp).2⟩

theorem nodup_ndWithin (sets : List (List ℕ)) (hs : ∀ s ∈ sets, s.Nodup) (lo : ℕ) :
    (ndWithin sets lo).Nodup := by
  induction sets generalizing lo with
  | nil => simp [ndWithin_nil]
  | cons s ss ih =>
    rw [ndWithin_cons]
    have hss : ∀ t ∈ ss, t.Nodup := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    have hf : (s.filter fun b => Nat.ble lo b).Nodup := (hs s List.mem_cons_self).filter _
    refine List.nodup_flatMap.2 ⟨fun b _ => (ih hss b).map (List.cons_injective), ?_⟩
    refine List.Pairwise.imp (fun {a b} hab => ?_) hf
    intro L hL hL'
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hL
    obtain ⟨_, _, e⟩ := List.mem_map.1 hL'
    exact hab (List.cons.inj e).1.symm

/-! ### The enumeration -/

/-- The nondecreasing lists of length `x + 1` with entries in `{0, …, y}`. -/
noncomputable def outer (x y : ℕ) : List (List ℕ) :=
  ndWithin (List.replicate (x + 1) (rangeR (y + 1))) 0

/-- For every list `L2` of `out`, the nondecreasing best replies `L1` to it to which `L2` is a best
reply, as pairs `(L1, L2)`. -/
noncomputable def eqPairsOf (rule : Rule) (y : ℕ) (out : List (List ℕ)) : List (List ℕ × List ℕ) :=
  out.flatMap fun L2 =>
    ((ndWithin (brSets rule L2 y) 0).filter fun L1 => memAll L2 (brSets rule L1 y)).map (·, L2)

/-- The pairs `(toList β₁, toList β₂)` of the monotone pure equilibria (`mem_eqPairs`). -/
noncomputable def eqPairs (rule : Rule) (x y : ℕ) : List (List ℕ × List ℕ) :=
  eqPairsOf rule y (outer x y)

/-- The number of pairs `(L1, L2)` of `eqPairsOf rule y out` that pass the test `P`; this is the
function evaluated by the kernel. -/
noncomputable def cntP (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool)
    (out : List (List ℕ)) : ℕ :=
  sumR (mapR (fun L2 => lenR (filterR (fun L1 => memAll L2 (brSets rule L1 y) && P L1 L2)
    (ndWithin (brSets rule L2 y) 0))) out)

lemma cntP_nil (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool) : cntP rule y P [] = 0 := rfl

lemma cntP_append (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool) (l₁ l₂ : List (List ℕ)) :
    cntP rule y P (l₁ ++ l₂) = cntP rule y P l₁ + cntP rule y P l₂ := by
  simp only [cntP, sumR_eq, mapR_eq, List.map_append, List.sum_append]

theorem length_filter_eqPairsOf (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool)
    (out : List (List ℕ)) :
    ((eqPairsOf rule y out).filter fun q => P q.1 q.2).length = cntP rule y P out := by
  induction out with
  | nil => rfl
  | cons L2 out ih =>
    rw [show L2 :: out = [L2] ++ out from rfl, cntP_append, ← ih]
    simp only [eqPairsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      List.length_append, List.flatMap_append]
    congr 1
    simp only [cntP, sumR_eq, mapR_eq, lenR_eq, filterR_eq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.filter_map, List.length_map, List.filter_filter]
    congr 2
    funext L1
    simp [Function.comp, Bool.and_comm]

theorem nodup_eqPairsOf (rule : Rule) (y : ℕ) (out : List (List ℕ)) (hout : out.Nodup) :
    (eqPairsOf rule y out).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun L2 _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => (Prod.mk.inj h).1) ?_
    exact (nodup_ndWithin _ (nodup_of_mem_brSets rule L2 y) 0).filter _
  · refine List.Pairwise.imp (fun {a b} hab => ?_) hout
    intro q hq hq'
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨_, _, e⟩ := List.mem_map.1 hq'
    exact hab (Prod.mk.inj e).2.symm

theorem mem_eqPairsOf (rule : Rule) (y : ℕ) (out : List (List ℕ)) (L1 L2 : List ℕ) :
    (L1, L2) ∈ eqPairsOf rule y out ↔
      L2 ∈ out ∧ L1 ∈ ndWithin (brSets rule L2 y) 0 ∧ memAll L2 (brSets rule L1 y) = true := by
  simp only [eqPairsOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, L, ⟨hL, hm⟩, rfl, rfl⟩
    exact ⟨ha, hL, hm⟩
  · rintro ⟨h2, h1, hm⟩
    exact ⟨L2, h2, L1, ⟨h1, hm⟩, rfl, rfl⟩

lemma mem_outer (x y : ℕ) (L : List ℕ) :
    L ∈ outer x y ↔ L.length = x + 1 ∧ (∀ v < L.length, L.getD v 0 ≤ y) ∧
      List.Pairwise (· ≤ ·) (0 :: L) := by
  rw [outer, mem_ndWithin, memAll_iff]
  simp only [List.length_replicate, rangeR_eq]
  constructor
  · rintro ⟨⟨hl, h⟩, hp⟩
    refine ⟨hl, fun v hv => ?_, hp⟩
    have := h v hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega), Option.getD_some,
      List.mem_range] at this
    omega
  · rintro ⟨hl, h, hp⟩
    refine ⟨⟨hl, fun v hv => ?_⟩, hp⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega), Option.getD_some,
      List.mem_range]
    have := h v hv
    omega

lemma nodup_outer (x y : ℕ) : (outer x y).Nodup := by
  refine nodup_ndWithin _ (fun s hs => ?_) 0
  rw [List.eq_of_mem_replicate hs, rangeR_eq]
  exact List.nodup_range

/-! ### From bidding functions to lists and back -/

variable {x y : ℕ}

lemma toList_injective : Function.Injective (toList : (Fin (x + 1) → Fin (y + 1)) → List ℕ) := by
  intro β β' h
  have := List.ofFn_injective h
  funext u
  exact Fin.ext (congrFun this u)

lemma exists_toList_eq (L : List ℕ) (hl : L.length = x + 1) (h : ∀ v < L.length, L.getD v 0 ≤ y) :
    ∃ β : Fin (x + 1) → Fin (y + 1), toList β = L := by
  refine ⟨fun u => ⟨L.getD u 0, Nat.lt_succ_of_le (h u (by omega))⟩, ?_⟩
  apply List.ext_getElem
  · rw [length_toList, hl]
  · intro n h1 h2
    simp only [toList, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

lemma monotone_iff_pairwise (β : Fin (x + 1) → Fin (y + 1)) :
    Monotone β ↔ List.Pairwise (· ≤ ·) (0 :: toList β) := by
  rw [List.pairwise_cons, toList, List.pairwise_ofFn, monotone_iff_forall_lt]
  simp only [zero_le, implies_true, true_and]
  exact Iff.rfl

/-- The `v`-th set of `brSets` against `toList β` is the set of best bids of the value `v`. -/
lemma mem_brSets_toList (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) {v : ℕ} (hv : v < x + 1)
    (b : ℕ) : b ∈ (brSets rule (toList β) y).getD v [] ↔ b ≤ y ∧ IsBestBid rule β v b := by
  have hS : (0 : ℚ) < 2 * (x + 1) := by positivity
  rw [mem_brSets, length_toList]
  simp only [hv, true_and, IsBestBid]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun d => ?_⟩
    rw [U_eq_WL, U_eq_WL, div_le_div_iff_of_pos_right hS]
    exact_mod_cast h d (Nat.lt_succ_iff.1 d.2)
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun d hd => ?_⟩
    have := h ⟨d, Nat.lt_succ_of_le hd⟩
    rw [U_eq_WL, U_eq_WL, div_le_div_iff_of_pos_right hS] at this
    exact_mod_cast this

theorem isBestReply_iff_memAll (rule : Rule) (βi βj : Fin (x + 1) → Fin (y + 1)) :
    IsBestReply rule βi βj ↔ memAll (toList βi) (brSets rule (toList βj) y) = true := by
  rw [memAll_iff, length_brSets, length_toList, length_toList]
  simp only [true_and, IsBestReply]
  constructor
  · intro h v hv
    rw [mem_brSets_toList rule βj hv, getD_toList βi hv]
    exact ⟨Nat.lt_succ_iff.1 (βi ⟨v, hv⟩).2, h ⟨v, hv⟩⟩
  · intro h v
    have := h v v.2
    rw [mem_brSets_toList rule βj v.2, getD_toList βi v.2] at this
    exact this.2

/-- `eqPairs rule x y` lists exactly the pairs `(toList β₁, toList β₂)` of the pure equilibria
`(β₁, β₂)` with nondecreasing `β₁` and `β₂`. -/
theorem mem_eqPairs (rule : Rule) (L1 L2 : List ℕ) :
    (L1, L2) ∈ eqPairs rule x y ↔
      ∃ β₁ β₂ : Fin (x + 1) → Fin (y + 1), Monotone β₁ ∧ Monotone β₂ ∧ IsPureEq rule β₁ β₂ ∧
        toList β₁ = L1 ∧ toList β₂ = L2 := by
  rw [eqPairs, mem_eqPairsOf, mem_outer, mem_ndWithin]
  constructor
  · rintro ⟨⟨hl2, hb2, hp2⟩, ⟨hm1, hp1⟩, hm2⟩
    obtain ⟨β₂, rfl⟩ := exists_toList_eq L2 hl2 hb2
    have hm1' := (memAll_iff _ _).1 hm1
    rw [length_brSets] at hm1'
    have hl1 : L1.length = x + 1 := by rw [hm1'.1, length_toList]
    obtain ⟨β₁, rfl⟩ := exists_toList_eq L1 hl1 fun v hv => by
      have := hm1'.2 v hv
      rw [mem_brSets] at this
      exact this.2.1
    refine ⟨β₁, β₂, (monotone_iff_pairwise _).2 hp1, (monotone_iff_pairwise _).2 hp2,
      ⟨(isBestReply_iff_memAll rule β₁ β₂).2 hm1, (isBestReply_iff_memAll rule β₂ β₁).2 hm2⟩,
      rfl, rfl⟩
  · rintro ⟨β₁, β₂, h1, h2, ⟨e1, e2⟩, rfl, rfl⟩
    refine ⟨⟨length_toList β₂, fun v hv => ?_, (monotone_iff_pairwise _).1 h2⟩,
      ⟨(isBestReply_iff_memAll rule β₁ β₂).1 e1, (monotone_iff_pairwise _).1 h1⟩,
      (isBestReply_iff_memAll rule β₂ β₁).1 e2⟩
    rw [length_toList] at hv
    rw [getD_toList β₂ hv]
    exact Nat.lt_succ_iff.1 (β₂ ⟨v, hv⟩).2

theorem nodup_eqPairs (rule : Rule) (x y : ℕ) : (eqPairs rule x y).Nodup :=
  nodup_eqPairsOf rule y _ (nodup_outer x y)

/-- The pure equilibria with nondecreasing bidding functions. -/
abbrev MonoEq (rule : Rule) (x y : ℕ) : Type :=
  {p : (Fin (x + 1) → Fin (y + 1)) × (Fin (x + 1) → Fin (y + 1)) //
    Monotone p.1 ∧ Monotone p.2 ∧ IsPureEq rule p.1 p.2}

/-- The test that accepts every pair. -/
def allP (_ _ : List ℕ) : Bool := true

/-- The number of pure equilibria with nondecreasing bidding functions is `cntP` with the test
`allP`. -/
theorem card_eq_cntP (rule : Rule) (x y : ℕ) :
    Nat.card (MonoEq rule x y) = cntP rule y allP (outer x y) := by
  classical
  have hlen : (eqPairs rule x y).length = cntP rule y allP (outer x y) := by
    rw [← length_filter_eqPairsOf]
    simp [allP, eqPairs]
  rw [← hlen, ← List.toFinset_card_of_nodup (nodup_eqPairs rule x y), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨(toList p.1.1, toList p.1.2), List.mem_toFinset.2 ((mem_eqPairs rule _ _).2
      ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2, rfl, rfl⟩)⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    exact ⟨toList_injective h.1, toList_injective h.2⟩
  · rintro ⟨⟨L1, L2⟩, hq⟩
    obtain ⟨β₁, β₂, h1, h2, he, rfl, rfl⟩ := (mem_eqPairs rule L1 L2).1 (List.mem_toFinset.1 hq)
    exact ⟨⟨(β₁, β₂), h1, h2, he⟩, rfl⟩

/-! ### The conceding bidder -/

/-- The list bids 0 at every value below the last one and at most `c` at the last value. -/
def concB (c : ℕ) (L : List ℕ) : Bool :=
  (List.range (L.length - 1)).all (fun i => L.getD i 0 == 0) && decide (L.getD (L.length - 1) 0 ≤ c)

/-- Neither list concedes in the sense of `concB c`. -/
def badP (c : ℕ) (L1 L2 : List ℕ) : Bool := !(concB c L1 || concB c L2)

lemma concB_toList (c : ℕ) (β : Fin (x + 1) → Fin (y + 1)) :
    concB c (toList β) = true ↔
      (∀ v : Fin (x + 1), (v : ℕ) < x → (β v : ℕ) = 0) ∧ (β (Fin.last x) : ℕ) ≤ c := by
  simp only [concB, length_toList, Nat.add_sub_cancel, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq]
  rw [getD_toList β (Nat.lt_succ_self x)]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨fun v hv => ?_, hc⟩
    have := h v hv
    rwa [getD_toList β v.2] at this
  · rintro ⟨h, hc⟩
    refine ⟨fun i hi => ?_, hc⟩
    rw [getD_toList β (by omega)]
    exact h ⟨i, by omega⟩ hi

/-- If no pair of `eqPairs` passes the test `badP c`, then in every pure equilibrium with
nondecreasing bidding functions one bidder bids 0 at every value below `x` and at most `c` at the
value `x`. -/
theorem concede_of_cntP (rule : Rule) (c : ℕ) (h : cntP rule y (badP c) (outer x y) = 0)
    (β₁ β₂ : Fin (x + 1) → Fin (y + 1)) (h₁ : Monotone β₁) (h₂ : Monotone β₂)
    (he : IsPureEq rule β₁ β₂) :
    ((∀ v : Fin (x + 1), (v : ℕ) < x → (β₁ v : ℕ) = 0) ∧ (β₁ (Fin.last x) : ℕ) ≤ c) ∨
      ((∀ v : Fin (x + 1), (v : ℕ) < x → (β₂ v : ℕ) = 0) ∧ (β₂ (Fin.last x) : ℕ) ≤ c) := by
  have hmem := (mem_eqPairs rule (toList β₁) (toList β₂)).2 ⟨β₁, β₂, h₁, h₂, he, rfl, rfl⟩
  rw [← length_filter_eqPairsOf, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  have h' : (concB c (toList β₁) || concB c (toList β₂)) = true := by
    have := h _ hmem
    simp only [badP] at this
    cases h1 : concB c (toList β₁) <;> cases h2 : concB c (toList β₂) <;> simp_all
  rw [Bool.or_eq_true, concB_toList, concB_toList] at h'
  exact h'

/-! ### Splitting the count into blocks of consecutive lists -/

theorem cntP_take_drop (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool) (out : List (List ℕ))
    (b : ℕ) : cntP rule y P out = cntP rule y P (out.take b) + cntP rule y P (out.drop b) := by
  rw [← cntP_append, List.take_append_drop]

theorem cntP_drop_split (rule : Rule) (y : ℕ) (P : List ℕ → List ℕ → Bool) (out : List (List ℕ))
    {a b : ℕ} (h : a ≤ b) :
    cntP rule y P (out.drop a) =
      cntP rule y P ((out.drop a).take (b - a)) + cntP rule y P (out.drop b) := by
  rw [cntP_take_drop rule y P (out.drop a) (b - a), List.drop_drop, Nat.add_sub_of_le h]

end War.PvAll
