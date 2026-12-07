import Mathlib

/-!
# The all-pay auction with two bidders: the model and first properties of pure equilibria

Part II of *Equilibria of Discrete First-Price and All-Pay Auctions and Their Continuous
Benchmarks* (`auctions_src/15_discrete_auctions/main.tex`), Sections `ap:sec:model` and
`ap:sec:lemmas`.

Values and bids lie in `X = {0, …, x}`, written `Fin (x + 1)`, and `S = x + 1`.  Two bidders, 1
and 2, each with a value drawn uniformly from `X`, independently, submit bids in `X`.  Both pay
their bids and the higher bid wins the object.  If the bids are equal, the object goes to each
bidder with probability `1/2` under the rule `R` (ties broken at random) and to neither bidder
under the rule `N` (ties lost by both).  A bidder with value `v` who pays `b` receives `v - b` if
it wins the object and `-b` if it does not.

A bidding function is a map `β : X → X`.  The expected payoff `exPay rule βj v b` of a value `v`
bidding `b` against the rival's bidding function `βj` is the average, over the `S` equally likely
values `u` of the rival, of the realised payoff `pay rule v b (βj u)`: an exact rational of the
form (sum over the `S` values of the rival) / `S`.

Main statements:
* `exPay_eq`: equation `(ap:eq:payoff)`, the expected payoff is `U(v,b) / (2S)` with
  `U(v,b) = v W(b) - 2 S b`, `W(b) = 2 L(b) + c(b)` under `R` and `2 L(b)` under `N`;
* `diffR`, `diffN`: equations `(ap:eq:diffR)` and `(ap:eq:diffN)`;
* `lem_basic`: Lemma 11 (`ap:lem:basic`);
* `lem_lost`: Lemma 12 (`ap:lem:lost`), and `lost_example_one`, the example before it;
* `lem_top`: Lemma 13 (`ap:lem:top`).
-/

namespace Auctions.AllPayModel

open Finset

/-- The two tie rules: `R`, ties broken at random; `N`, ties lost by both bidders. -/
inductive Rule
  | R
  | N
  deriving DecidableEq

/-- The realised payoff of a bidder with value `v` who bids `b` when the rival bids `r`. -/
def pay : Rule → ℕ → ℕ → ℕ → ℚ
  | .R, v, b, r => (if r < b then (v : ℚ) else if r = b then (v : ℚ) / 2 else 0) - b
  | .N, v, b, r => (if r < b then (v : ℚ) else 0) - b

variable {x : ℕ}

/-- The expected payoff of a bidder with value `v` who bids `b` against a rival who bids
according to `βj`: the average of the realised payoff over the `S = x + 1` values of the rival. -/
def exPay (rule : Rule) (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℚ :=
  (∑ u : Fin (x + 1), pay rule v b (βj u)) / (x + 1)

/-- `βi` is a best reply to `βj`: every value `v` makes a bid that maximises its expected payoff
over all bids in `X`. -/
def IsBestReply (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) : Prop :=
  ∀ v b : Fin (x + 1), exPay rule βj v b ≤ exPay rule βj v (βi v)

/-- A pure equilibrium (pure-strategy Bayes–Nash equilibrium): each bidding function is a best
reply to the other.  It is symmetric if `β₁ = β₂`. -/
def IsPureEq (rule : Rule) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) : Prop :=
  IsBestReply rule β₁ β₂ ∧ IsBestReply rule β₂ β₁

theorem IsPureEq.symm {rule : Rule} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq rule β₁ β₂) : IsPureEq rule β₂ β₁ := ⟨h.2, h.1⟩

/-- `c(b)`: the number of values that bid `b`. -/
def cnt (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ := #{u | (β u : ℕ) = b}

/-- `L(b)`: the number of values that bid below `b`. -/
def low (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ := #{u | (β u : ℕ) < b}

/-- `W(b) = 2 L(b) + c(b)` under `R` and `2 L(b)` under `N`, for the rival's bidding function. -/
def W (rule : Rule) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℕ :=
  match rule with
  | .R => 2 * low β b + cnt β b
  | .N => 2 * low β b

/-- `U(v,b) = v W(b) - 2 S b`; the expected payoff is `U(v,b) / (2S)` (`exPay_eq`). -/
def U (rule : Rule) (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℤ :=
  (v : ℤ) * W rule βj b - 2 * (x + 1) * b

lemma sum_ite_const (p : Fin (x + 1) → Prop) [DecidablePred p] (c : ℚ) :
    ∑ u, (if p u then c else 0) = c * #{u | p u} := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]

/-- Equation `(ap:eq:payoff)`: the expected payoff is `U(v,b) / (2S)`. -/
theorem exPay_eq (rule : Rule) (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    exPay rule βj v b = (U rule βj v b : ℚ) / (2 * (x + 1)) := by
  have hS : (x : ℚ) + 1 ≠ 0 := by positivity
  cases rule with
  | R =>
    have hp : ∀ u, pay .R v b (βj u) = (if (βj u : ℕ) < b then (v : ℚ) else 0) +
        (if (βj u : ℕ) = b then (v : ℚ) / 2 else 0) - b := by
      intro u
      simp only [pay]
      split_ifs <;> first | (exfalso; omega) | ring
    simp only [exPay, U, W, hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, low, cnt, nsmul_eq_mul]
    push_cast
    field_simp
  | N =>
    have hp : ∀ u, pay .N v b (βj u) = (if (βj u : ℕ) < b then (v : ℚ) else 0) - b := by
      intro u
      simp only [pay]
    simp only [exPay, U, W, hp, Finset.sum_sub_distrib, sum_ite_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, low, nsmul_eq_mul]
    push_cast
    field_simp

/-- The best-reply condition in terms of `U`. -/
theorem isBestReply_iff (rule : Rule) (βi βj : Fin (x + 1) → Fin (x + 1)) :
    IsBestReply rule βi βj ↔ ∀ v b : Fin (x + 1), U rule βj v b ≤ U rule βj v (βi v) := by
  have h : (0 : ℚ) < 2 * (x + 1) := by positivity
  simp only [IsBestReply, exPay_eq, div_le_div_iff_of_pos_right h]
  exact forall₂_congr fun _ _ => Int.cast_le

/-- A deviation by the value `v`, which bids `b`, to a bid `b' ∈ X` does not raise its payoff. -/
lemma dev {rule : Rule} {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply rule βi βj)
    (v : ℕ) (hv : v ≤ x) {b : ℕ} (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b) (b' : ℕ)
    (hb' : b' ≤ x) : U rule βj v b' ≤ U rule βj v b := by
  have := (isBestReply_iff rule βi βj).1 h ⟨v, Nat.lt_succ_of_le hv⟩ ⟨b', Nat.lt_succ_of_le hb'⟩
  simpa [hb] using this

/-! ### The counts -/

lemma low_zero (β : Fin (x + 1) → Fin (x + 1)) : low β 0 = 0 := by
  simp [low]

/-- `L(b+1) = L(b) + c(b)`. -/
lemma low_succ (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : low β (b + 1) = low β b + cnt β b := by
  simp only [low, cnt, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> omega

lemma low_le (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : low β b ≤ x + 1 := by
  unfold low
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma low_add_cnt_le (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : low β b + cnt β b ≤ x + 1 := by
  rw [← low_succ]
  exact low_le β (b + 1)

/-- If every value bids below `b`, then `L(b) = S`. -/
lemma low_of_lt (β : Fin (x + 1) → Fin (x + 1)) {b : ℕ} (h : ∀ u, (β u : ℕ) < b) :
    low β b = x + 1 := by
  unfold low
  rw [Finset.filter_true_of_mem (fun u _ => h u)]
  simp

lemma low_mono (β : Fin (x + 1) → Fin (x + 1)) {b b' : ℕ} (h : b ≤ b') : low β b ≤ low β b' := by
  unfold low
  apply Finset.card_le_card
  intro u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma W_le (rule : Rule) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : W rule β b ≤ 2 * (x + 1) := by
  have h1 := low_add_cnt_le β b
  cases rule <;> simp only [W] <;> omega

/-- Equation `(ap:eq:diffR)`: `U(v,b+1) - U(v,b) = v (c(b) + c(b+1)) - 2S` under `R`. -/
theorem diffR (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    U .R βj v (b + 1) - U .R βj v b = v * ((cnt βj b : ℤ) + cnt βj (b + 1)) - 2 * (x + 1) := by
  simp only [U, W, low_succ]
  push_cast
  ring

/-- Equation `(ap:eq:diffN)`: `U(v,b+k) - U(v,b) = 2v (c(b) + ⋯ + c(b+k-1)) - 2kS` under `N`. -/
theorem diffN (βj : Fin (x + 1) → Fin (x + 1)) (v b k : ℕ) :
    U .N βj v (b + k) - U .N βj v b =
      2 * v * (∑ i ∈ range k, (cnt βj (b + i) : ℤ)) - 2 * k * (x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : U .N βj v (b + (k + 1)) - U .N βj v (b + k) =
        2 * v * (cnt βj (b + k) : ℤ) - 2 * (x + 1) := by
      simp only [U, W, ← add_assoc, low_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ]
    push_cast
    linarith

lemma diffN1 (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    U .N βj v (b + 1) - U .N βj v b = 2 * v * (cnt βj b : ℤ) - 2 * (x + 1) := by
  have := diffN βj v b 1
  simpa using this

lemma diffN2 (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    U .N βj v (b + 2) - U .N βj v b =
      2 * v * ((cnt βj b : ℤ) + cnt βj (b + 1)) - 4 * (x + 1) := by
  have := diffN βj v b 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at this
  push_cast at this
  linarith

/-- For a nondecreasing bidding function, the values that bid below `b` are the `L(b)` lowest
values. -/
lemma lt_low_iff {β : Fin (x + 1) → Fin (x + 1)} (hβ : Monotone β) (u : Fin (x + 1)) (b : ℕ) :
    (β u : ℕ) < b ↔ (u : ℕ) < low β b := by
  constructor
  · intro h
    have hsub : Finset.Iic u ⊆ ({w | (β w : ℕ) < b} : Finset (Fin (x + 1))) := by
      intro w hw
      simp only [Finset.mem_Iic] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hβ hw) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    unfold low
    omega
  · intro h
    by_contra hc
    push Not at hc
    have hsub : ({w | (β w : ℕ) < b} : Finset (Fin (x + 1))) ⊆ Finset.Iio u := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_Iio]
      by_contra hwu
      push Not at hwu
      have h2 : (β u : ℕ) ≤ β w := hβ hwu
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    unfold low at h
    omega

/-- For a nondecreasing bidding function, the value `u` bids `b` if `L(b) ≤ u < L(b+1)`. -/
lemma bid_eq_of_low {β : Fin (x + 1) → Fin (x + 1)} (hβ : Monotone β) (u : ℕ) (hu : u ≤ x)
    (b : ℕ) (h1 : low β b ≤ u) (h2 : u < low β (b + 1)) :
    (β ⟨u, Nat.lt_succ_of_le hu⟩ : ℕ) = b := by
  have e1 := (lt_low_iff hβ ⟨u, Nat.lt_succ_of_le hu⟩ (b + 1)).2 h2
  have e2 := mt (lt_low_iff hβ ⟨u, Nat.lt_succ_of_le hu⟩ b).1 (by simp only; omega)
  omega

/-- `lt_low_iff` for a value given as a natural number. -/
lemma lt_low_iff' {β : Fin (x + 1) → Fin (x + 1)} (hβ : Monotone β) (u : ℕ) (hu : u ≤ x)
    (b : ℕ) : (β ⟨u, Nat.lt_succ_of_le hu⟩ : ℕ) < b ↔ u < low β b :=
  lt_low_iff hβ ⟨u, Nat.lt_succ_of_le hu⟩ b

/-! ### Lemma 11 (`ap:lem:basic`) -/

lemma U_zero_bid (rule : Rule) (βj : Fin (x + 1) → Fin (x + 1)) (v : ℕ) :
    U rule βj v 0 = v * W rule βj 0 := by
  simp [U]

lemma U_le_of_lt (rule : Rule) (βj : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    U rule βj v b ≤ 2 * (x + 1) * ((v : ℤ) - b) := by
  have h := W_le rule βj b
  simp only [U]
  have h' : ((W rule βj b : ℕ) : ℤ) ≤ 2 * (x + 1) := by exact_mod_cast h
  have hv : (0 : ℤ) ≤ v := by positivity
  nlinarith

/-- Lemma 11(a) for one bidder. -/
theorem basic_a {rule : Rule} {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply rule βi βj) :
    βi 0 = 0 := by
  have h0 := (isBestReply_iff rule βi βj).1 h 0 0
  simp only [U, Fin.val_zero, Nat.cast_zero, zero_mul, zero_sub, mul_zero, neg_zero] at h0
  have hpos : (0 : ℤ) < 2 * (x + 1) := by positivity
  have : ((βi 0 : ℕ) : ℤ) ≤ 0 := by nlinarith
  exact Fin.ext (by simpa using this)

/-- Lemma 11(b) for one bidder. -/
theorem basic_b {rule : Rule} {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply rule βi βj)
    (v : Fin (x + 1)) : (βi v : ℕ) ≤ v := by
  by_contra hc
  push Not at hc
  have h0 := dev h v (Nat.lt_succ_iff.mp v.2) rfl 0 (Nat.zero_le _)
  have h1 := U_le_of_lt rule βj v (βi v)
  have h2 : (0 : ℤ) ≤ U rule βj v 0 := by rw [U_zero_bid]; positivity
  have h3 : ((v : ℕ) : ℤ) - (βi v : ℕ) < 0 := by
    have : ((v : ℕ) : ℤ) < (βi v : ℕ) := by exact_mod_cast hc
    linarith
  have hpos : (0 : ℤ) < 2 * (x + 1) := by positivity
  nlinarith

/-- Lemma 11(c) for one bidder. -/
theorem basic_c {rule : Rule} {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply rule βi βj) :
    Monotone βi := by
  intro v v' hvv'
  by_contra hc
  rw [not_le] at hc
  have hlt : (v : ℕ) < v' := by
    rcases lt_or_eq_of_le hvv' with h' | h'
    · exact h'
    · subst h'; exact absurd hc (lt_irrefl _)
  have hb : ((βi v' : ℕ) : ℤ) < (βi v : ℕ) := by exact_mod_cast hc
  -- the value `v` prefers its bid to the bid of `v'`, and `v'` the other way round
  have e1 := dev h v (Nat.lt_succ_iff.mp v.2) rfl (βi v') (Nat.lt_succ_iff.mp (βi v').2)
  have e2 := dev h v' (Nat.lt_succ_iff.mp v'.2) rfl (βi v) (Nat.lt_succ_iff.mp (βi v).2)
  simp only [U] at e1 e2
  set D : ℤ := (W rule βj (βi v) : ℤ) - W rule βj (βi v')
  have hv0 : (0 : ℤ) ≤ (v : ℕ) := by positivity
  have hvv : ((v : ℕ) : ℤ) < (v' : ℕ) := by exact_mod_cast hlt
  have hpos : (0 : ℤ) < 2 * (x + 1) := by positivity
  have k1 : 2 * ((x : ℤ) + 1) * (((βi v : ℕ) : ℤ) - (βi v' : ℕ)) ≤ (v : ℕ) * D := by
    simp only [D]; linarith
  have k2 : ((v' : ℕ) : ℤ) * D ≤ 2 * ((x : ℤ) + 1) * (((βi v : ℕ) : ℤ) - (βi v' : ℕ)) := by
    simp only [D]; linarith
  have kpos : 0 < 2 * ((x : ℤ) + 1) * (((βi v : ℕ) : ℤ) - (βi v' : ℕ)) := by
    apply mul_pos hpos; linarith
  have hD : 0 < D := by
    by_contra hD
    push Not at hD
    have : ((v : ℕ) : ℤ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 hD
    linarith
  have : 0 < (((v' : ℕ) : ℤ) - (v : ℕ)) * D := mul_pos (by linarith) hD
  nlinarith

/-- Lemma 11(d) for one bidder: under `R`, if the rival's value 0 bids 0, then every value
`v ≥ 1` bids at most `v - 1`. -/
theorem basic_d {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .R βi βj) (h0 : βj 0 = 0)
    (v : Fin (x + 1)) (hv : 1 ≤ (v : ℕ)) : (βi v : ℕ) ≤ v - 1 := by
  have hb := basic_b h v
  by_contra hc
  have heq : (βi v : ℕ) = v := by omega
  have hc0 : 1 ≤ cnt βj 0 := by
    unfold cnt
    apply Finset.card_pos.mpr
    exact ⟨0, by simp [h0]⟩
  have e := dev h v (Nat.lt_succ_iff.mp v.2) heq 0 (Nat.zero_le _)
  have h1 := U_le_of_lt .R βj v v
  rw [U_zero_bid] at e
  simp only [W, low_zero, mul_zero, zero_add, sub_self, mul_zero] at e h1
  have : (1 : ℤ) ≤ cnt βj 0 := by exact_mod_cast hc0
  have hv' : (1 : ℤ) ≤ (v : ℕ) := by exact_mod_cast hv
  nlinarith

/-- **Lemma 11** (`ap:lem:basic`).  In every pure equilibrium, under either tie rule and for
both bidders: (a) `β_i(0) = 0`; (b) `β_i(v) ≤ v` for every `v`; (c) `β_i` is nondecreasing;
(d) if ties are broken at random, `β_i(v) ≤ v - 1` for every `v ≥ 1`. -/
theorem lem_basic {rule : Rule} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq rule β₁ β₂) :
    (β₁ 0 = 0 ∧ β₂ 0 = 0) ∧
    (∀ v : Fin (x + 1), (β₁ v : ℕ) ≤ v ∧ (β₂ v : ℕ) ≤ v) ∧
    (Monotone β₁ ∧ Monotone β₂) ∧
    (rule = .R → ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1) := by
  refine ⟨⟨basic_a h.1, basic_a h.2⟩, fun v => ⟨basic_b h.1 v, basic_b h.2 v⟩,
    ⟨basic_c h.1, basic_c h.2⟩, ?_⟩
  rintro rfl v hv
  exact ⟨basic_d h.1 (basic_a h.2) v hv, basic_d h.2 (basic_a h.1) v hv⟩

/-! ### Lemma 12 (`ap:lem:lost`) -/

/-- Under `N`, if the value `v ≥ 1` of a bidder bids `v`, then every value of the rival bids
below `v` (`L_j(v) = S`), so that the value `v` obtains the payoff 0. -/
lemma lost_step1 {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .N βi βj) (v : ℕ)
    (hv : v ≤ x) (hv1 : 1 ≤ v) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = v) :
    low βj v = x + 1 := by
  have e := dev h v hv hb 0 (Nat.zero_le _)
  simp only [U, W, low_zero] at e
  push_cast at e
  have hl := low_le βj v
  have hv' : (1 : ℤ) ≤ v := by exact_mod_cast hv1
  have hl' : ((low βj v : ℕ) : ℤ) ≤ x + 1 := by exact_mod_cast hl
  have : ((x : ℤ) + 1) ≤ low βj v := by nlinarith
  omega

/-- The example before Lemma 12: for `x = 1` under `N`, bidder 1 bidding `0` at the value `0`
and `1` at the value `1`, and bidder 2 always bidding `0`, is a pure equilibrium. -/
theorem lost_example_one : IsPureEq (x := 1) .N (fun v => v) (fun _ => 0) := by
  constructor <;> rw [isBestReply_iff] <;> intro v b <;> fin_cases v <;> fin_cases b <;>
    decide

/-- The core of Lemma 12: under `N` with `x ≥ 4`, no value `v ≥ 1` bids `v`. -/
theorem lost_core (hx : 4 ≤ x) {βi βj : Fin (x + 1) → Fin (x + 1)} (hi : IsBestReply .N βi βj)
    (hj : IsBestReply .N βj βi) (v : ℕ) (hv : v ≤ x) (hv1 : 1 ≤ v)
    (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = v) : False := by
  have mi := basic_c hi
  have mj := basic_c hj
  have hLj := lost_step1 hi v hv hv1 hb
  -- the highest bid `T_j` of the rival is made by its value `x` and is below `v`
  have hjle : ∀ u, (βj u : ℕ) ≤ βj (Fin.last x) := fun u => mj (Fin.le_last u)
  have hTjv : (βj (Fin.last x) : ℕ) < v :=
    (lt_low_iff mj (Fin.last x) v).2 (by rw [hLj]; simp)
  -- `T_j = v - 1`
  have hTj1 : (βj (Fin.last x) : ℕ) + 1 = v := by
    by_contra hne
    have hlt : (βj (Fin.last x) : ℕ) + 1 < v := by omega
    have e := dev hi v hv hb ((βj (Fin.last x) : ℕ) + 1) (by omega)
    have hL : low βj ((βj (Fin.last x) : ℕ) + 1) = x + 1 :=
      low_of_lt βj (fun u => Nat.lt_succ_of_le (hjle u))
    simp only [U, W, hL, hLj] at e
    push_cast at e
    have : ((βj (Fin.last x) : ℕ) : ℤ) + 1 < v := by exact_mod_cast hlt
    nlinarith
  -- the values `u ≥ v` of bidder `i` bid `v`
  have hiv : ∀ u : Fin (x + 1), v ≤ (u : ℕ) → (βi u : ℕ) = v := by
    intro u hu
    have h1 : v ≤ (βi u : ℕ) := by
      have := mi (show (⟨v, Nat.lt_succ_of_le hv⟩ : Fin (x + 1)) ≤ u from hu)
      have h2 : ((βi ⟨v, Nat.lt_succ_of_le hv⟩ : Fin (x + 1)) : ℕ) ≤ βi u := this
      omega
    by_contra hne
    have hgt : v < (βi u : ℕ) := by omega
    have e := dev hi u (Nat.lt_succ_iff.mp u.2) rfl v hv
    have hL2 : low βj (βi u) = x + 1 := low_of_lt βj (fun w => by have := hjle w; omega)
    simp only [U, W, hLj, hL2] at e
    push_cast at e
    have : (v : ℤ) < ((βi u : ℕ) : ℤ) := by exact_mod_cast hgt
    nlinarith
  -- no bid of bidder `i` exceeds `v`
  have hile : ∀ u : Fin (x + 1), (βi u : ℕ) ≤ v := by
    intro u
    by_cases hu : v ≤ (u : ℕ)
    · exact (hiv u hu).le
    · exact (basic_b hi u).trans (by omega)
  -- the value 1 of the rival bids 0
  have hj1 : (βj ⟨1, by omega⟩ : ℕ) = 0 := by
    have h1 := basic_b hj ⟨1, by omega⟩
    by_contra hne
    have h1' : (βj ⟨1, Nat.lt_succ_of_le (by omega : 1 ≤ x)⟩ : ℕ) = 1 := by
      simp only at h1
      omega
    have hLi := lost_step1 hj 1 (by omega) le_rfl h1'
    have := (lt_low_iff' mi v hv 1).2 (by rw [hLi]; omega)
    omega
  -- hence `c_j(0) ≥ 2`
  have hc0 : 2 ≤ cnt βj 0 := by
    unfold cnt
    have hsub : ({0, ⟨1, by omega⟩} : Finset (Fin (x + 1))) ⊆
        Finset.univ.filter (fun u => (βj u : ℕ) = 0) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl
      · simp [basic_a hj]
      · exact hj1
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (by simp [Fin.ext_iff])] at this
  -- `2v ≤ S`, from the bid 1 at the value `v`
  have h2v : 2 * v ≤ x + 1 := by
    have e := dev hi v hv hb 1 (by omega)
    have d := diffN1 βj v 0
    have e0 : U .N βj v 0 = 0 := by simp [U, W, low_zero]
    have ev : U .N βj v v = 0 := by simp only [U, W, hLj]; push_cast; ring
    rw [zero_add] at d
    rw [ev] at e
    have hc : (2 : ℤ) ≤ cnt βj 0 := by exact_mod_cast hc0
    have hv' : (0 : ℤ) ≤ v := by positivity
    have : 2 * (v : ℤ) ≤ x + 1 := by nlinarith
    exact_mod_cast this
  -- `v ≥ x - 1`, from the bid `v + 1` at the value `x` of the rival
  have hvx : x ≤ v + 1 := by
    by_contra hlt
    have hv2 : v + 2 ≤ x := by omega
    have hbx : (βj ⟨x, Nat.lt_succ_self x⟩ : ℕ) = v - 1 := by
      have : (βj (Fin.last x) : ℕ) = v - 1 := by omega
      exact this
    have e := dev hj x le_rfl hbx (v + 1) (by omega)
    have hLi1 : low βi (v + 1) = x + 1 := low_of_lt βi (fun u => Nat.lt_succ_of_le (hile u))
    have hLi2 : low βi (v - 1) ≤ v := by
      have := mt (lt_low_iff' mi v hv (v - 1)).2 (by omega)
      omega
    simp only [U, W, hLi1] at e
    have hv1' : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
    rw [hv1'] at e
    push_cast at e
    have hL : ((low βi (v - 1) : ℕ) : ℤ) ≤ v := by exact_mod_cast hLi2
    have hx' : (v : ℤ) + 2 ≤ x := by exact_mod_cast hv2
    nlinarith
  omega

/-- **Lemma 12** (`ap:lem:lost`).  If ties are lost by both bidders and `x ≥ 4`, then in every
pure equilibrium `β_i(v) ≤ v - 1` for `i = 1, 2` and every `v ≥ 1`. -/
theorem lem_lost (hx : 4 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .N β₁ β₂)
    (v : Fin (x + 1)) (hv : 1 ≤ (v : ℕ)) : (β₁ v : ℕ) ≤ v - 1 ∧ (β₂ v : ℕ) ≤ v - 1 := by
  have hb1 := basic_b h.1 v
  have hb2 := basic_b h.2 v
  constructor
  · by_contra hc
    exact lost_core hx h.1 h.2 v (Nat.lt_succ_iff.mp v.2) hv (by simp only [Fin.eta]; omega)
  · by_contra hc
    exact lost_core hx h.2 h.1 v (Nat.lt_succ_iff.mp v.2) hv (by simp only [Fin.eta]; omega)

/-! ### Lemma 13 (`ap:lem:top`) -/

/-- If every value of a bidder bids at most 1, then `c(0) + c(1) = S`. -/
lemma cnt01 {β : Fin (x + 1) → Fin (x + 1)} (h : ∀ u, (β u : ℕ) ≤ 1) :
    cnt β 0 + cnt β 1 = x + 1 := by
  have h2 := low_of_lt β (b := 2) (fun u => by have := h u; omega)
  have e1 : low β 2 = low β 1 + cnt β 1 := low_succ β 1
  have e0 : low β 1 = low β 0 + cnt β 0 := low_succ β 0
  rw [low_zero] at e0
  omega

/-- **Lemma 13** (`ap:lem:top`).  In every pure equilibrium some value bids at least 2, if ties
are broken at random and `x ≥ 5`, or if ties are lost and `x ≥ 3`. -/
theorem lem_top {rule : Rule} {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq rule β₁ β₂)
    (hx : (rule = .R ∧ 5 ≤ x) ∨ (rule = .N ∧ 3 ≤ x)) :
    ∃ v : Fin (x + 1), 2 ≤ (β₁ v : ℕ) ∨ 2 ≤ (β₂ v : ℕ) := by
  by_contra hcon
  push Not at hcon
  have hl1 : ∀ v, (β₁ v : ℕ) ≤ 1 := fun v => by have := (hcon v).1; omega
  have hl2 : ∀ v, (β₂ v : ℕ) ≤ 1 := fun v => by have := (hcon v).2; omega
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · -- ties broken at random: the values `3, …, x` of both bidders bid 1
    have key : ∀ {βi βj : Fin (x + 1) → Fin (x + 1)}, IsBestReply .R βi βj →
        (∀ u, (βi u : ℕ) ≤ 1) → (∀ u, (βj u : ℕ) ≤ 1) →
        ∀ v : ℕ, (hv : v ≤ x) → 3 ≤ v → (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = 1 := by
      intro βi βj hi hli hlj v hv hv3
      have hb := hli ⟨v, Nat.lt_succ_of_le hv⟩
      by_contra hne
      have h0 : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = 0 := by omega
      have e := dev hi v hv h0 1 (by omega)
      have d := diffR βj v 0
      have hs := cnt01 hlj
      rw [zero_add] at d
      have hs' : ((cnt βj 0 : ℕ) : ℤ) + cnt βj 1 = x + 1 := by exact_mod_cast hs
      rw [hs'] at d
      have hv' : (3 : ℤ) ≤ v := by exact_mod_cast hv3
      nlinarith
    -- the value `3` of bidder 2 bids 1, so `c_2(1) ≥ x - 2`
    have m2 := basic_c h.2
    have hc1 : x - 2 ≤ cnt β₂ 1 := by
      have h3 := key h.2 hl2 hl1 3 (by omega) le_rfl
      have := mt (lt_low_iff' m2 3 (by omega) 1).2 (by omega)
      have hs : low β₂ 2 = low β₂ 1 + cnt β₂ 1 := low_succ β₂ 1
      have h2 := low_of_lt β₂ (b := 2) (fun u => by have := hl2 u; omega)
      omega
    -- the value `x` of bidder 1 bids 1 and gains by bidding 2
    have hx1 := key h.1 hl1 hl2 x le_rfl (by omega)
    have e := dev h.1 x le_rfl hx1 2 (by omega)
    have d := diffR β₂ x 1
    have hc1' : (x : ℤ) - 2 ≤ cnt β₂ 1 := by
      have : ((x - 2 : ℕ) : ℤ) ≤ cnt β₂ 1 := by exact_mod_cast hc1
      omega
    have hc2 : (0 : ℤ) ≤ cnt β₂ 2 := by positivity
    have hx' : (5 : ℤ) ≤ x := by exact_mod_cast hx
    nlinarith
  · -- ties lost: the value `x` of each bidder bids 1, and it is the only value that bids 1
    have key : ∀ {βi βj : Fin (x + 1) → Fin (x + 1)}, IsBestReply .N βi βj →
        (∀ u, (βi u : ℕ) ≤ 1) → (∀ u, (βj u : ℕ) ≤ 1) →
        (βi (Fin.last x) : ℕ) = 1 := by
      intro βi βj hi hli hlj
      have hb := hli (Fin.last x)
      by_contra hne
      have h0 : (βi ⟨x, Nat.lt_succ_self x⟩ : ℕ) = 0 := by
        have : (βi (Fin.last x) : ℕ) = 0 := by omega
        exact this
      have e := dev hi x le_rfl h0 2 (by omega)
      have h2 := low_of_lt βj (b := 2) (fun u => by have := hlj u; omega)
      simp only [U, W, h2, low_zero] at e
      push_cast at e
      have hx' : (3 : ℤ) ≤ x := by exact_mod_cast hx
      nlinarith
    have hc : ∀ {βi βj : Fin (x + 1) → Fin (x + 1)}, IsBestReply .N βi βj →
        IsBestReply .N βj βi → (∀ u, (βi u : ℕ) ≤ 1) → (∀ u, (βj u : ℕ) ≤ 1) →
        cnt βj 1 = 1 := by
      intro βi βj hi hj hli hlj
      have hxi := key hi hli hlj
      have hxj := key hj hlj hli
      have hpos : 1 ≤ cnt βj 1 := by
        unfold cnt
        exact Finset.card_pos.mpr ⟨Fin.last x, by simp [hxj]⟩
      have e := dev hi x le_rfl (show (βi ⟨x, Nat.lt_succ_self x⟩ : ℕ) = 1 from hxi) 2 (by omega)
      have d := diffN1 βj x 1
      have hx' : (3 : ℤ) ≤ x := by exact_mod_cast hx
      have : (x : ℤ) * cnt βj 1 ≤ x + 1 := by linarith
      have hle : cnt βj 1 ≤ 1 := by
        by_contra hgt
        have : (2 : ℤ) ≤ cnt βj 1 := by exact_mod_cast (by omega : 2 ≤ cnt βj 1)
        nlinarith
      omega
    have hc2 := hc h.1 h.2 hl1 hl2
    -- the value `x - 1` of bidder 2 bids 0 (`c_2(0) = x`), and so does the value `x - 1` of
    -- bidder 1, which gains by bidding 1
    have m1 := basic_c h.1
    have hs := cnt01 hl2
    have hc20 : cnt β₂ 0 = x := by omega
    have hc1' := hc h.2 h.1 hl2 hl1
    have hs1 := cnt01 hl1
    have hL1 : low β₁ 1 = x := by
      have : low β₁ 1 = low β₁ 0 + cnt β₁ 0 := low_succ β₁ 0
      rw [low_zero] at this
      omega
    have hb : (β₁ ⟨x - 1, Nat.lt_succ_of_le (by omega : x - 1 ≤ x)⟩ : ℕ) = 0 := by
      have := (lt_low_iff' m1 (x - 1) (by omega) 1).2 (by rw [hL1]; omega)
      omega
    have e := dev h.1 (x - 1) (by omega) hb 1 (by omega)
    have d := diffN1 β₂ (x - 1) 0
    rw [zero_add, hc20] at d
    have hx' : (3 : ℤ) ≤ x := by exact_mod_cast hx
    have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [hcast] at d
    nlinarith

end Auctions.AllPayModel
