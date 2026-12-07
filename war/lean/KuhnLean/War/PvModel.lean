import Mathlib

/-!
# Private values on a grid: the model and Lemma `lem:pv`

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

Two bidders have values drawn independently and uniformly from `X = {0, …, x}`, written
`Fin (x + 1)`, each knowing only its own; `S = x + 1`.  Each submits a bid in `Y = {0, …, y}`,
written `Fin (y + 1)`.  The higher bid wins the object, the winner pays the losing bid and the loser
its own bid.  At a tie both pay the bid, and under rule `R` each wins the object with probability
`1/2`, under rule `N` neither does: `θ = 1/2` under `R` and `θ = 0` under `N`.  A bidder with value
`v` who bids `b` against the bid `r` receives `v - r` if `b > r`, `θ v - b` if `b = r` and `-b` if
`b < r` (`pay`).

A pure strategy is a bidding function `β : X → Y`.  The expected payoff `U rule β v b` of the bid
`b` at the value `v` against the rival's function `β` is the average of `pay` over the `S` equally
likely values of the rival.  A pair of bidding functions is a pure equilibrium (`IsPureEq`) if every
value's bid is a best reply, given its own value, to the rival's function; it is symmetric
(`IsSymEq`) if the two functions coincide.

Main statements:
* `U_eq`: the paper's expression
  `U(v,b) = (∑_{j<b} c(j)(v-j) + c(b)(θv-b) - b G(b+1)) / S`;
* `lem_pv_a`, `lem_pv_b`, `lem_pv_c`: Lemma `lem:pv` (a), (b), (c);
* `jump`: the sum of (a) over a stretch of bids that the rival does not use.
-/

namespace War.PvModel

open Finset

/-- The two tie rules: under `R` each bidder wins the object at a tie with probability `1/2`, under
`N` neither does. -/
inductive Rule
  | R
  | N
  deriving DecidableEq

/-- `θ = 1/2` under rule `R` and `θ = 0` under rule `N`. -/
def θ : Rule → ℚ
  | .R => 1 / 2
  | .N => 0

lemma θ_nonneg (rule : Rule) : 0 ≤ θ rule := by
  cases rule <;> norm_num [θ]

lemma θ_le_half (rule : Rule) : θ rule ≤ 1 / 2 := by
  cases rule <;> norm_num [θ]

lemma one_sub_θ_pos (rule : Rule) : 0 < 1 - θ rule := by
  have := θ_le_half rule
  linarith

/-- The payoff of a bidder with value `v` who bids `b` against the bid `r`: `v - r` if `b > r`,
`θ v - b` if `b = r` and `-b` if `b < r`. -/
def pay (rule : Rule) (v b r : ℕ) : ℚ :=
  if r < b then (v : ℚ) - r else if r = b then θ rule * v - b else -(b : ℚ)

variable {x y : ℕ}

/-- The expected payoff `U(v,b)` of the bid `b` at the value `v` against the rival's bidding
function `β`: the average over the `S = x + 1` equally likely values `u` of the rival. -/
def U (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v b : ℕ) : ℚ :=
  (∑ u : Fin (x + 1), pay rule v b (β u)) / (x + 1)

/-- `c(j)`: the number of values `u` of the rival with `β(u) = j`. -/
def c (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) : ℕ := #{u | (β u : ℕ) = j}

/-- `G(j)`: the number of values `u` of the rival with `β(u) ≥ j`. -/
def G (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) : ℕ := #{u | j ≤ (β u : ℕ)}

/-- The bid `b ∈ Y` is a best reply at the value `v` against the rival's function `β`. -/
def IsBestBid (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v : ℕ) (b : ℕ) : Prop :=
  ∀ d : Fin (y + 1), U rule β v d ≤ U rule β v b

/-- `βi` is a best reply to `βj`: every value's bid is a best reply, given its own value. -/
def IsBestReply (rule : Rule) (βi βj : Fin (x + 1) → Fin (y + 1)) : Prop :=
  ∀ v : Fin (x + 1), IsBestBid rule βj v (βi v)

/-- A pure equilibrium: each bidding function is a best reply to the other. -/
def IsPureEq (rule : Rule) (β₁ β₂ : Fin (x + 1) → Fin (y + 1)) : Prop :=
  IsBestReply rule β₁ β₂ ∧ IsBestReply rule β₂ β₁

/-- A symmetric pure equilibrium: the pair `(β, β)` is a pure equilibrium. -/
def IsSymEq (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) : Prop := IsPureEq rule β β

lemma IsSymEq.best {rule : Rule} {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq rule β)
    (v : Fin (x + 1)) (d : Fin (y + 1)) : U rule β v d ≤ U rule β v (β v) :=
  h.1 v d

/-! ### Counting lemmas -/

lemma sum_ite_const (p : Fin (x + 1) → Prop) [DecidablePred p] (a : ℚ) :
    ∑ u, (if p u then a else 0) = (#{u | p u} : ℕ) * a := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]

lemma card_lt_add_card_ge (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) :
    #{u | (β u : ℕ) < j} + G β j = x + 1 := by
  unfold G
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (x + 1)))) (fun u => (β u : ℕ) < j)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at this
  exact this

/-- `G(j) = c(j) + G(j+1)`. -/
lemma G_eq_c_add (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) : G β j = c β j + G β (j + 1) := by
  unfold G c
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro u _ h1 h2
    omega

lemma c_le (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) : c β j ≤ x + 1 := by
  unfold c
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma G_le (β : Fin (x + 1) → Fin (y + 1)) (j : ℕ) : G β j ≤ x + 1 := by
  unfold G
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma c_pos (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) : 1 ≤ c β (β u) := by
  unfold c
  apply Finset.card_pos.2
  exact ⟨u, by simp⟩

lemma G_pos (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) {j : ℕ} (h : j ≤ β u) :
    1 ≤ G β j := by
  unfold G
  apply Finset.card_pos.2
  exact ⟨u, by simp [h]⟩

lemma c_eq_zero {β : Fin (x + 1) → Fin (y + 1)} {j : ℕ} (h : ∀ u, (β u : ℕ) ≠ j) : c β j = 0 := by
  unfold c
  simp [h]

lemma G_eq_zero {β : Fin (x + 1) → Fin (y + 1)} {j : ℕ} (h : ∀ u, (β u : ℕ) < j) : G β j = 0 := by
  unfold G
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
    not_le]
  exact h

/-! ### The paper's expression for `U(v,b)` -/

lemma pay_expand (rule : Rule) (v b r : ℕ) :
    pay rule v b r = (∑ j ∈ range b, (if r = j then (v : ℚ) - j else 0)) +
      (if r = b then θ rule * v - b else 0) - (if b + 1 ≤ r then (b : ℚ) else 0) := by
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, pay]
  split_ifs <;> first | (exfalso; omega) | ring

/-- The expected payoff in the paper's form:
`U(v,b) = (∑_{j<b} c(j)(v-j) + c(b)(θv-b) - b G(b+1)) / S`. -/
theorem U_eq (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v b : ℕ) :
    U rule β v b = ((∑ j ∈ range b, (c β j : ℚ) * (v - j)) + c β b * (θ rule * v - b) -
      b * G β (b + 1)) / (x + 1) := by
  unfold U
  congr 1
  simp only [pay_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [sum_ite_const, c, G]
  ring

/-! ### Lemma `lem:pv` (a) -/

lemma pay_succ_sub (rule : Rule) (v b r : ℕ) :
    pay rule v (b + 1) r - pay rule v b r =
      (if r = b then (1 - θ rule) * v else 0) + (if r = b + 1 then θ rule * v else 0) -
        (if b + 1 ≤ r then 1 else 0) := by
  simp only [pay]
  split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring)

/-- Lemma `lem:pv`(a): `S (U(v,b+1) - U(v,b)) = (1-θ) v c(b) + θ v c(b+1) - G(b+1)`. -/
theorem lem_pv_a (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v b : ℕ) :
    (x + 1 : ℚ) * (U rule β v (b + 1) - U rule β v b) =
      (1 - θ rule) * v * c β b + θ rule * v * c β (b + 1) - G β (b + 1) := by
  have hS : (x + 1 : ℚ) ≠ 0 := by positivity
  have : (x + 1 : ℚ) * (U rule β v (b + 1) - U rule β v b) =
      ∑ u, (pay rule v (b + 1) (β u) - pay rule v b (β u)) := by
    unfold U
    rw [Finset.sum_sub_distrib]
    field_simp
  rw [this]
  simp only [pay_succ_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_const, c, G]
  ring

/-! ### The jump over unused bids -/

lemma pay_jump (rule : Rule) (v : ℕ) {b b' r : ℕ} (hbb : b < b') (hr : ¬ (b < r ∧ r < b')) :
    pay rule v b' r - pay rule v b r =
      (if r = b then (1 - θ rule) * v else 0) + (if r = b' then θ rule * v else 0) -
        (if b' ≤ r then ((b' - b : ℕ) : ℚ) else 0) := by
  simp only [pay]
  split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast [Nat.cast_sub hbb.le]; ring)

/-- Summing Lemma `lem:pv`(a) over a stretch of bids `b, …, b' - 1` whose interior the rival does
not use: `S (U(v,b') - U(v,b)) = (1-θ) v c(b) + θ v c(b') - (b' - b) G(b')`. -/
theorem jump (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) (v : ℕ) {b b' : ℕ} (hbb : b < b')
    (hgap : ∀ u, ¬ (b < (β u : ℕ) ∧ (β u : ℕ) < b')) :
    (x + 1 : ℚ) * (U rule β v b' - U rule β v b) =
      (1 - θ rule) * v * c β b + θ rule * v * c β b' - ((b' - b : ℕ) : ℚ) * G β b' := by
  have hS : (x + 1 : ℚ) ≠ 0 := by positivity
  have : (x + 1 : ℚ) * (U rule β v b' - U rule β v b) =
      ∑ u, (pay rule v b' (β u) - pay rule v b (β u)) := by
    unfold U
    rw [Finset.sum_sub_distrib]
    field_simp
  rw [this, Finset.sum_congr rfl (fun u _ => pay_jump rule v hbb (hgap u))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_const, c, G]
  ring

/-! ### Lemma `lem:pv` (b) -/

/-- The coefficient of `v` in `pay(v,b',r) - pay(v,b,r)`, for `b < b'`. -/
def coefA (rule : Rule) (b b' r : ℕ) : ℚ :=
  if r = b then 1 - θ rule else if b < r ∧ r < b' then 1 else if r = b' then θ rule else 0

/-- Minus the constant term of `pay(v,b',r) - pay(v,b,r)`, for `b < b'`. -/
def coefE (b b' r : ℕ) : ℚ :=
  if b < r ∧ r < b' then (r : ℚ) - b else if b' ≤ r then (b' : ℚ) - b else 0

lemma pay_sub_eq (rule : Rule) (v : ℕ) {b b' : ℕ} (hbb : b < b') (r : ℕ) :
    pay rule v b' r - pay rule v b r = v * coefA rule b b' r - coefE b b' r := by
  simp only [pay, coefA, coefE]
  split_ifs <;> first | (exfalso; omega) | (subst_vars; ring)

lemma coefA_nonneg (rule : Rule) (b b' r : ℕ) : 0 ≤ coefA rule b b' r := by
  have h1 := θ_nonneg rule
  have h2 := one_sub_θ_pos rule
  unfold coefA
  split_ifs <;> linarith

lemma coefE_nonneg {b b' : ℕ} (hbb : b < b') (r : ℕ) : 0 ≤ coefE b b' r := by
  unfold coefE
  split_ifs with h1 h2
  · have : (b : ℚ) < r := by exact_mod_cast h1.1
    linarith
  · have : (b : ℚ) < b' := by exact_mod_cast hbb
    linarith
  · exact le_refl _

/-- The core of Lemma `lem:pv`(b): if `v < v'`, `b < b'`, the value `v` weakly prefers `b'` to `b`
and the value `v'` weakly prefers `b` to `b'`, then every bid of the rival is below `b`. -/
theorem lt_of_crossing (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) {v v' b b' : ℕ}
    (hv : v < v') (hbb : b < b') (h1 : U rule β v b ≤ U rule β v b')
    (h2 : U rule β v' b' ≤ U rule β v' b) : ∀ u, (β u : ℕ) < b := by
  have hS : (0 : ℚ) < x + 1 := by positivity
  set A := ∑ u, coefA rule b b' (β u) with hA
  set E := ∑ u, coefE b b' (β u) with hE
  have key : ∀ w : ℕ, (x + 1 : ℚ) * (U rule β w b' - U rule β w b) = w * A - E := by
    intro w
    have : (x + 1 : ℚ) * (U rule β w b' - U rule β w b) =
        ∑ u, (pay rule w b' (β u) - pay rule w b (β u)) := by
      unfold U
      rw [Finset.sum_sub_distrib]
      field_simp
    rw [this, Finset.sum_congr rfl (fun u _ => pay_sub_eq rule w hbb (β u)),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have k1 := key v
  have k2 := key v'
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun u _ => coefA_nonneg rule b b' (β u))
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun u _ => coefE_nonneg hbb (β u))
  have hvv : (v : ℚ) < v' := by exact_mod_cast hv
  have e1 : 0 ≤ (v : ℚ) * A - E := by rw [← k1]; nlinarith
  have e2 : (v' : ℚ) * A - E ≤ 0 := by rw [← k2]; nlinarith
  have hAz : A = 0 := by nlinarith
  have hEz : E = 0 := by
    have : (v : ℚ) * A = 0 := by rw [hAz, mul_zero]
    linarith
  have hAu := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => coefA_nonneg rule b b' (β u))).1 hAz
  have hEu := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => coefE_nonneg hbb (β u))).1 hEz
  intro u
  have ha := hAu u (Finset.mem_univ u)
  have he := hEu u (Finset.mem_univ u)
  have hθ := one_sub_θ_pos rule
  by_contra hcon
  push Not at hcon
  simp only [coefA, coefE] at ha he
  have hbq : (b : ℚ) < b' := by exact_mod_cast hbb
  split_ifs at ha he with p1 p2 p3 p4 p5 <;> first | (exfalso; omega) | linarith

/-- Lemma `lem:pv`(b): let `v < v'`, let `b'` be a best reply at `v` and `b < b'` a best reply at
`v'`.  Then no bid of the rival is at least `b`. -/
theorem lem_pv_b (rule : Rule) (β : Fin (x + 1) → Fin (y + 1)) {v v' : ℕ} {b b' : Fin (y + 1)}
    (hv : v < v') (hbb : b < b') (h1 : IsBestBid rule β v b') (h2 : IsBestBid rule β v' b) :
    ∀ u, (β u : ℕ) < b :=
  lt_of_crossing rule β hv hbb (h1 b) (h2 b')

/-! ### Lemma `lem:pv` (c) -/

theorem monotone_of_symEq {rule : Rule} {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq rule β) :
    Monotone β := by
  intro v v' hvv
  by_contra hcon
  push Not at hcon
  have hlt : v < v' := lt_of_le_of_ne hvv (by rintro rfl; exact lt_irrefl _ hcon)
  have := lem_pv_b rule β (v := v) (v' := v') (b := β v') (b' := β v) hlt hcon (h.1 v) (h.1 v') v'
  exact lt_irrefl _ this

theorem bid_zero_of_symEq {rule : Rule} {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq rule β) :
    (β 0 : ℕ) = 0 := by
  by_contra hcon
  have hb : 1 ≤ (β 0 : ℕ) := Nat.one_le_iff_ne_zero.2 hcon
  have h0 := h.1 0 0
  -- the bid 0 yields 0 at the value 0
  have e0 : U rule β 0 0 = 0 := by
    simp [U, pay]
  -- the bid `β 0 ≥ 1` yields a negative payoff at the value 0
  have e1 : U rule β ((0 : Fin (x + 1)) : ℕ) (β 0) < 0 := by
    unfold U
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hle : ∀ u ∈ (Finset.univ : Finset (Fin (x + 1))),
        pay rule ((0 : Fin (x + 1)) : ℕ) (β 0) (β u) ≤ 0 := by
      intro u _
      simp only [pay, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub]
      split_ifs <;> simp
    have hlt : pay rule ((0 : Fin (x + 1)) : ℕ) (β 0) (β 0) < 0 := by
      simp only [pay, lt_irrefl, ite_false, ite_true, Fin.val_zero, Nat.cast_zero, mul_zero,
        zero_sub, Left.neg_neg_iff]
      exact_mod_cast hb
    exact Finset.sum_neg' hle ⟨0, Finset.mem_univ _, hlt⟩
  simp only [Fin.val_zero] at h0 e1
  rw [e0] at h0
  linarith

theorem top_bid_of_symEq {rule : Rule} (hx : 1 ≤ x) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq rule β) : (β (Fin.last x) : ℕ) = y := by
  have hmono := monotone_of_symEq h
  set bbar := (β (Fin.last x) : ℕ) with hbbar
  have hall : ∀ u, (β u : ℕ) ≤ bbar := fun u => hmono (Fin.le_last u)
  have hle : bbar ≤ y := Nat.lt_succ_iff.1 (β (Fin.last x)).2
  by_contra hne
  have hlt : bbar < y := lt_of_le_of_ne hle hne
  have hdev := h.1 (Fin.last x) ⟨bbar + 1, by omega⟩
  have ha := lem_pv_a rule β x bbar
  have hc1 : c β (bbar + 1) = 0 := c_eq_zero (fun u => by have := hall u; omega)
  have hG1 : G β (bbar + 1) = 0 := G_eq_zero (fun u => by have := hall u; omega)
  have hc0 : 1 ≤ c β bbar := c_pos β (Fin.last x)
  rw [hc1, hG1] at ha
  simp only [Fin.val_last] at hdev
  have hθ := one_sub_θ_pos rule
  have hxq : (1 : ℚ) ≤ x := by exact_mod_cast hx
  have hcq : (1 : ℚ) ≤ c β bbar := by exact_mod_cast hc0
  have hpos : 0 < (1 - θ rule) * x * c β bbar := by positivity
  have hS : (0 : ℚ) < x + 1 := by positivity
  push_cast at ha
  nlinarith

/-- Lemma `lem:pv`(c): in a symmetric pure equilibrium, `β` is nondecreasing, `β(0) = 0`, and the
value `x` bids `y`. -/
theorem lem_pv_c (rule : Rule) (hx : 1 ≤ x) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq rule β) :
    Monotone β ∧ (β 0 : ℕ) = 0 ∧ (β (Fin.last x) : ℕ) = y :=
  ⟨monotone_of_symEq h, bid_zero_of_symEq h, top_bid_of_symEq hx h⟩

end War.PvModel
