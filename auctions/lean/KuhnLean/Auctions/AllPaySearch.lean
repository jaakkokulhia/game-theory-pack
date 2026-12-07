import KuhnLean.Auctions.AllPayModel

/-!
# The all-pay auction with two bidders: the search for small `x`

Section `ap:sec:small` of *Equilibria of Discrete First-Price and All-Pay Auctions and Their
Continuous Benchmarks* (`auctions_src/15_discrete_auctions/main.tex`).  For `x ≤ 8` the theorems
of Part II are statements about finitely many pairs of bidding functions; here they are settled
by kernel evaluation (`decide +kernel`), with the reductions of Lemmas 11 and 12:

* by Lemma 11 (and Lemma 12 under `N` for `x ≥ 4`), the bidding function of bidder 2 is one of
  the nondecreasing functions with `β(0) = 0` and `β(v) ≤ v - 1` for `v ≥ 1` (`gen 0 x`, 1430
  functions for `x = 8`; `gen 1 x` allows `β(v) ≤ v`);
* for each such function `g`, the bids of bidder 1 are best replies to `g`, value by value: the
  search runs over the product of the sets of best bids of the values (`bestSet`), as the first
  two steps of `allpay2.py` do, and keeps the pairs in which `g` is a best reply as well.

`search_sound` shows that a successful check (`checkAll`) covers every pure equilibrium; the
check itself is a computation with lists of natural numbers.  `isPureEq_iff_eqCheck` turns the
equilibrium condition for given bidding functions into the same computation.
-/

namespace Auctions.AllPaySearch

open Auctions.AllPayModel Finset

variable {x : ℕ}

/-! ### Bidding functions as lists -/

/-- The bid of the value `u`, as a function on `ℕ` (`0` above `x`). -/
def ext (β : Fin (x + 1) → Fin (x + 1)) (u : ℕ) : ℕ :=
  if h : u < x + 1 then (β ⟨u, h⟩ : ℕ) else 0

/-- The list `[β(0), …, β(x)]`. -/
def toL (β : Fin (x + 1) → Fin (x + 1)) : List ℕ := (List.range (x + 1)).map (ext β)

lemma ext_val (β : Fin (x + 1) → Fin (x + 1)) (u : Fin (x + 1)) : ext β u = β u := by
  simp [ext, u.2]

lemma length_toL (β : Fin (x + 1) → Fin (x + 1)) : (toL β).length = x + 1 := by
  simp [toL]

lemma getD_map_range (f : ℕ → ℕ) (n i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    rfl

lemma getD_toL (β : Fin (x + 1) → Fin (x + 1)) (i : ℕ) : (toL β).getD i 0 = ext β i := by
  rw [toL, getD_map_range]
  split_ifs with h
  · rfl
  · simp [ext, h]

/-- Two bidding functions with the same list are equal. -/
lemma toL_injective {β β' : Fin (x + 1) → Fin (x + 1)} (h : toL β = toL β') : β = β' := by
  funext u
  apply Fin.ext
  have := congrArg (fun l => l.getD (u : ℕ) 0) h
  simpa only [getD_toL, ext_val] using this

lemma countP_map_range (f : ℕ → ℕ) (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).map f).countP p = ∑ i ∈ Finset.range n, if p (f i) = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih, Finset.sum_range_succ]
    simp

lemma countP_toL (β : Fin (x + 1) → Fin (x + 1)) (p : ℕ → Bool) :
    (toL β).countP p = #{u | p (β u) = true} := by
  rw [toL, countP_map_range, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if p (ext β i) = true then 1 else 0)]
  simp only [ext_val]

lemma count_toL (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : (toL β).count b = cnt β b := by
  rw [List.count, countP_toL]
  simp [cnt]

lemma low_toL (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    (toL β).countP (fun a => decide (a < b)) = low β b := by
  rw [countP_toL]
  simp [low]

/-! ### The payoffs against a rival given as a list -/

/-- `W(b)` against a rival whose bids are the list `g`. -/
def WL (rule : Rule) (g : List ℕ) (b : ℕ) : ℕ :=
  match rule with
  | .R => 2 * g.countP (fun a => decide (a < b)) + g.count b
  | .N => 2 * g.countP (fun a => decide (a < b))

lemma WL_toL (rule : Rule) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    WL rule (toL β) b = W rule β b := by
  cases rule <;> simp only [WL, W, low_toL, count_toL]

/-- The list `[W(0), …, W(x)]`. -/
def wVec (rule : Rule) (x : ℕ) (g : List ℕ) : List ℕ := (List.range (x + 1)).map (WL rule g)

/-- The list of the numbers `v W(b) + 2S(S - b) = U(v,b) + 2S²` for `b = b₀, b₀ + 1, …`, where
`w = [W(b₀), W(b₀ + 1), …]`. -/
def row (S v : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, w :: ws => (v * w + 2 * S * (S - b)) :: row S v (b + 1) ws

lemma row_getElem? (S v : ℕ) (w : List ℕ) (b₀ i : ℕ) :
    (row S v b₀ w)[i]? = w[i]?.map (fun a => v * a + 2 * S * (S - (b₀ + i))) := by
  induction w generalizing b₀ i with
  | nil => simp [row]
  | cons a ws ih =>
    cases i with
    | zero => simp [row]
    | succ i =>
      simp only [row, List.getElem?_cons_succ, ih]
      rw [show b₀ + 1 + i = b₀ + (i + 1) by omega]

/-- The bid `gv` is a best bid of the value `v` against `W = w`. -/
def rowOK (S v : ℕ) (w : List ℕ) (gv : ℕ) : Bool :=
  decide (gv < w.length) && (row S v 0 w).all (fun y => decide (y ≤ (row S v 0 w).getD gv 0))

lemma row_getD (S v : ℕ) (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (row S v 0 w).getD i 0 = v * w.getD i 0 + 2 * S * (S - i) := by
  rw [List.getD_eq_getElem?_getD, row_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  simp

lemma rowOK_iff (S v : ℕ) (w : List ℕ) (gv : ℕ) :
    rowOK S v w gv = true ↔ gv < w.length ∧
      ∀ b < w.length, v * w.getD b 0 + 2 * S * (S - b) ≤ v * w.getD gv 0 + 2 * S * (S - gv) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hg, hall⟩
    refine ⟨hg, fun b hb => ?_⟩
    rw [← row_getD S v w b hb, ← row_getD S v w gv hg]
    apply hall
    rw [List.mem_iff_getElem?]
    refine ⟨b, ?_⟩
    rw [row_getElem?, List.getElem?_eq_getElem hb, List.getD_eq_getElem?_getD, row_getElem?,
      List.getElem?_eq_getElem hb]
    simp
  · rintro ⟨hg, hall⟩
    refine ⟨hg, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    rw [row_getElem?] at hi
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hil : i < w.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at ha
      exact absurd ha (by simp)
    rw [row_getD S v w gv hg]
    have := hall i hil
    rw [List.getD_eq_getElem?_getD, ha] at this
    simpa using this

/-- Every value `v ≤ x` of the list `g` makes a best bid against `W = w`. -/
def brCheck (x : ℕ) (w g : List ℕ) : Bool :=
  (List.range (x + 1)).all (fun v => rowOK (x + 1) v w (g.getD v 0))

lemma shift_le_iff (S v a b c d : ℕ) (hb : b ≤ S) (hd : d ≤ S) :
    v * a + 2 * S * (S - b) ≤ v * c + 2 * S * (S - d) ↔
      (v : ℤ) * a - 2 * S * b ≤ (v : ℤ) * c - 2 * S * d := by
  have h1 : ((S - b : ℕ) : ℤ) = S - b := by omega
  have h2 : ((S - d : ℕ) : ℤ) = S - d := by omega
  constructor
  · intro h
    have h' : ((v * a + 2 * S * (S - b) : ℕ) : ℤ) ≤ ((v * c + 2 * S * (S - d) : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast [h1, h2] at h'
    linarith
  · intro h
    have h' : ((v * a + 2 * S * (S - b) : ℕ) : ℤ) ≤ ((v * c + 2 * S * (S - d) : ℕ) : ℤ) := by
      push_cast [h1, h2]
      linarith
    exact_mod_cast h'

lemma wVec_length (rule : Rule) (x : ℕ) (g : List ℕ) : (wVec rule x g).length = x + 1 := by
  simp [wVec]

lemma wVec_getD (rule : Rule) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) (hb : b < x + 1) :
    (wVec rule x (toL β)).getD b 0 = W rule β b := by
  rw [wVec, getD_map_range, ite_eq_left hb, WL_toL]

/-- The value `v` of bidder `i` makes a best bid against `βj` exactly when `rowOK` holds. -/
lemma rowOK_iff_best (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) (v : Fin (x + 1)) :
    rowOK (x + 1) v (wVec rule x (toL βj)) (βi v) = true ↔
      ∀ b : Fin (x + 1), U rule βj v b ≤ U rule βj v (βi v) := by
  rw [rowOK_iff, wVec_length]
  constructor
  · rintro ⟨-, hall⟩ b
    have := hall b b.2
    rw [wVec_getD rule βj b b.2, wVec_getD rule βj _ (βi v).2,
      shift_le_iff _ _ _ _ _ _ (by omega) (by omega)] at this
    simp only [U]
    push_cast at this ⊢
    linarith
  · intro H
    refine ⟨(βi v).2, fun b hb => ?_⟩
    rw [wVec_getD rule βj b hb, wVec_getD rule βj _ (βi v).2,
      shift_le_iff _ _ _ _ _ _ (by omega) (by omega)]
    have := H ⟨b, hb⟩
    simp only [U] at this
    push_cast at this ⊢
    linarith

/-- `brCheck` decides the best-reply condition. -/
theorem brCheck_iff (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) :
    brCheck x (wVec rule x (toL βj)) (toL βi) = true ↔ IsBestReply rule βi βj := by
  rw [isBestReply_iff]
  simp only [brCheck, List.all_eq_true, List.mem_range, getD_toL]
  constructor
  · intro H v
    have := H v v.2
    rw [ext_val] at this
    exact (rowOK_iff_best rule βi βj v).1 this
  · intro H v hv
    have := (rowOK_iff_best rule βi βj ⟨v, hv⟩).2 (H ⟨v, hv⟩)
    rwa [← ext_val] at this

/-- The equilibrium condition as a computation. -/
def eqCheck (rule : Rule) (x : ℕ) (f g : List ℕ) : Bool :=
  brCheck x (wVec rule x g) f && brCheck x (wVec rule x f) g

theorem isPureEq_iff_eqCheck (rule : Rule) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) :
    IsPureEq rule β₁ β₂ ↔ eqCheck rule x (toL β₁) (toL β₂) = true := by
  rw [eqCheck, Bool.and_eq_true, brCheck_iff, brCheck_iff, IsPureEq]

/-! ### The best bids of all values -/

/-- The positions, counted from `b₀`, at which the list takes the value `m`. -/
def argmaxAux (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, y :: ys => if y = m then b :: argmaxAux m (b + 1) ys else argmaxAux m (b + 1) ys

lemma mem_argmaxAux (m : ℕ) (l : List ℕ) (b₀ i : ℕ) (h : l[i]? = some m) :
    b₀ + i ∈ argmaxAux m b₀ l := by
  induction l generalizing b₀ i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp [argmaxAux, h]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := ih (b₀ + 1) i h
      rw [show b₀ + (i + 1) = b₀ + 1 + i by omega]
      simp only [argmaxAux]
      split_ifs
      · exact List.mem_cons_of_mem _ this
      · exact this

lemma foldr_max_le (l : List ℕ) (y : ℕ) (h : ∀ z ∈ l, z ≤ y) : l.foldr max 0 ≤ y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))

lemma le_foldr_max (l : List ℕ) (y : ℕ) (h : y ∈ l) : y ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

/-- The best bids of the value `v` against `W = w` (all of them, by `mem_bestSet`). -/
def bestSet (S v : ℕ) (w : List ℕ) : List ℕ :=
  argmaxAux ((row S v 0 w).foldr max 0) 0 (row S v 0 w)

lemma mem_bestSet (S v : ℕ) (w : List ℕ) (gv : ℕ) (h : rowOK S v w gv = true) :
    gv ∈ bestSet S v w := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hg, hall⟩ := h
  have hlen : gv < (row S v 0 w).length := by
    have := row_getElem? S v w 0 gv
    rw [List.getElem?_eq_getElem hg] at this
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at this
    exact absurd this (by simp)
  have hmem : (row S v 0 w).getD gv 0 ∈ row S v 0 w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact List.getElem_mem hlen
  have hmax : (row S v 0 w).foldr max 0 = (row S v 0 w).getD gv 0 :=
    le_antisymm (foldr_max_le _ _ hall) (le_foldr_max _ _ hmem)
  have := mem_argmaxAux ((row S v 0 w).foldr max 0) (row S v 0 w) 0 gv (by
    rw [hmax, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rfl)
  simpa [bestSet] using this

/-! ### The candidates -/

/-- The nondecreasing lists `[β(0), …, β(v)]` with `β(0) = 0` and `β(u) ≤ u - 1 + d` for
`1 ≤ u ≤ v`: `d = 0` gives the bidding functions of Lemma 11(d) and Lemma 12, `d = 1` those of
Lemma 11(b). -/
def gen (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | v + 1 => (gen d v).flatMap
      (fun l => (List.range' (l.getLastD 0) (v + 1 + d - l.getLastD 0)).map (fun b => l ++ [b]))

lemma mem_gen (d : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) :
    ∀ v, (∀ u < v, f u ≤ f (u + 1)) → (∀ u, 1 ≤ u → u ≤ v → f u + 1 ≤ u + d) →
      (List.range (v + 1)).map f ∈ gen d v := by
  intro v
  induction v with
  | zero =>
    intro _ _
    simp [gen, h0]
  | succ v ih =>
    intro hmono hle
    have hprev := ih (fun u hu => hmono u (by omega)) (fun u hu1 hu2 => hle u hu1 (by omega))
    rw [List.range_succ, List.map_append, List.map_singleton]
    simp only [gen, List.mem_flatMap, List.mem_map]
    refine ⟨_, hprev, f (v + 1), ?_, rfl⟩
    have hlast : ((List.range (v + 1)).map f).getLastD 0 = f v := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
    rw [hlast, List.mem_range']
    have h1 := hmono v (by omega)
    have h2 := hle (v + 1) (by omega) le_rfl
    exact ⟨f (v + 1) - f v, by omega, by omega⟩

lemma toL_mem_gen (d : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (hm : Monotone β) (h0 : β 0 = 0)
    (hle : ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β v : ℕ) + 1 ≤ v + d) : toL β ∈ gen d x := by
  apply mem_gen d (ext β)
  · have := ext_val β 0
    simp only [Fin.val_zero] at this
    rw [this, h0]
    rfl
  · intro u hu
    have e1 := ext_val β ⟨u, by omega⟩
    have e2 := ext_val β ⟨u + 1, by omega⟩
    simp only at e1 e2
    rw [e1, e2]
    exact hm (show (⟨u, by omega⟩ : Fin (x + 1)) ≤ ⟨u + 1, by omega⟩ from Fin.mk_le_mk.2 (by omega))
  · intro u hu1 hu2
    have e1 := ext_val β ⟨u, by omega⟩
    simp only at e1
    rw [e1]
    exact hle ⟨u, by omega⟩ hu1

/-! ### The search -/

/-- For the bidding function `g` of bidder 2: every combination `f` of best bids of the values of
bidder 1 against `g` to which `g` is a best reply gives a pair `(f, g)` in the list `E`. -/
def checkG (rule : Rule) (x : ℕ) (E : List (List ℕ × List ℕ)) (g : List ℕ) : Bool :=
  ((List.range (x + 1)).map (fun v => bestSet (x + 1) v (wVec rule x g))).sections.all
    (fun f => !(brCheck x (wVec rule x f) g) || decide ((f, g) ∈ E))

/-- `checkG` for every candidate `g` in the list `C`. -/
def checkAll (rule : Rule) (x : ℕ) (C : List (List ℕ)) (E : List (List ℕ × List ℕ)) : Bool :=
  C.all (checkG rule x E)

/-- A successful search covers every pure equilibrium whose second bidding function is a
candidate. -/
theorem search_sound {rule : Rule} {C : List (List ℕ)} {E : List (List ℕ × List ℕ)}
    (hC : checkAll rule x C E = true) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq rule β₁ β₂) (hg : toL β₂ ∈ C) : (toL β₁, toL β₂) ∈ E := by
  have hG := List.all_eq_true.1 hC _ hg
  have hsec : toL β₁ ∈ ((List.range (x + 1)).map
      (fun v => bestSet (x + 1) v (wVec rule x (toL β₂)))).sections := by
    rw [List.mem_sections, List.forall₂_iff_get]
    refine ⟨by simp [length_toL], fun i h₁ h₂ => ?_⟩
    have hi : i < x + 1 := by simpa [length_toL] using h₁
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hv : (toL β₁)[i] = β₁ ⟨i, hi⟩ := by
      rw [← ext_val β₁ ⟨i, hi⟩]
      simp [toL]
    rw [hv]
    apply mem_bestSet
    exact (rowOK_iff_best rule β₁ β₂ ⟨i, hi⟩).2 ((isBestReply_iff rule β₁ β₂).1 h.1 ⟨i, hi⟩)
  have := List.all_eq_true.1 hG _ hsec
  have hbr : brCheck x (wVec rule x (toL β₁)) (toL β₂) = true := (brCheck_iff rule β₂ β₁).2 h.2
  simpa [hbr] using this

/-- The same for symmetric equilibria: if no candidate `g` is a best reply to itself, there is no
symmetric pure equilibrium with a candidate bidding function. -/
def checkSym (rule : Rule) (x : ℕ) (C : List (List ℕ)) : Bool :=
  C.all (fun g => !(brCheck x (wVec rule x g) g))

theorem searchSym_sound {rule : Rule} {C : List (List ℕ)} (hC : checkSym rule x C = true)
    {β : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq rule β β) (hg : toL β ∈ C) : False := by
  have := List.all_eq_true.1 hC _ hg
  have hbr : brCheck x (wVec rule x (toL β)) (toL β) = true := (brCheck_iff rule β β).2 h.1
  simp [hbr] at this

/-! ### Splitting a search into blocks of candidates

A kernel evaluation keeps every intermediate result until it ends; the searches for `x = 7, 8`
are therefore split into blocks of candidates, one evaluation per block. -/

/-- The `i`-th block of `k` consecutive entries of `C`. -/
def chunk {α : Type*} (C : List α) (k i : ℕ) : List α := (C.drop (k * i)).take k

theorem checkAll_of_chunks {rule : Rule} {E : List (List ℕ × List ℕ)} (k : ℕ) :
    ∀ (n : ℕ) (C : List (List ℕ)), C.length ≤ k * n →
      (∀ i < n, checkAll rule x (chunk C k i) E = true) → checkAll rule x C E = true := by
  intro n
  induction n with
  | zero =>
    intro C hlen _
    rw [Nat.mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hlen
    subst hlen
    rfl
  | succ n ih =>
    intro C hlen h
    have h0 := h 0 (Nat.succ_pos n)
    have hrest : checkAll rule x (C.drop k) E = true := by
      apply ih (C.drop k) (by rw [List.length_drop]; rw [Nat.mul_succ] at hlen; omega)
      intro i hi
      have := h (i + 1) (by omega)
      simpa [chunk, List.drop_drop, Nat.mul_succ, Nat.add_comm] using this
    rw [← List.take_append_drop k C]
    unfold checkAll at h0 hrest ⊢
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨by simpa [chunk] using h0, hrest⟩

end Auctions.AllPaySearch
