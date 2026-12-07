import KuhnLean.War.PvModel

/-!
# Private values on a grid: the blocks of a symmetric equilibrium and Lemma `lem:blocks`

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

In a symmetric pure equilibrium `β` is nondecreasing (Lemma `lem:pv`(c)), so the values with a
common bid form blocks of consecutive values `B_0, …, B_r` from below, with the bids
`0 = b_0 < b_1 < ⋯ < b_r = y`.  We write `bid β i = b_i` (the `i`-th used bid in increasing order),
`n β i = n_i = |B_i|`, `NN β i = N_i = n_0 + ⋯ + n_{i-1}`, `GG β i = G_i = S - N_i` and
`g β i = g_i = b_i - b_{i-1}`.

Main statements:
* `blocks_structure`: the description of the blocks (`B_i` consists of the values
  `N_i, …, N_i + n_i - 1`, `b_0 = 0`, `b_r = y`, `r ≥ 1`, `y = g_1 + ⋯ + g_r`);
* `valid_at_boundary`: the conditions (T1)–(T3) at a block boundary given as a value (the form used
  in the proofs), and `eqG_value`, equation `eq:G` in terms of `a = #{u | β u < y}`;
* `lem_blocks`: Lemma `lem:blocks`, (T1), (T2), (T3) for `i = 1, …, r`, and `eq:G`.
-/

namespace War.PvBlocks

open Finset War.PvModel

variable {x y : ℕ}

/-! ### Values given as natural numbers -/

/-- The bid of the value `v`, for a value given as a natural number (`y` beyond `x`). -/
def bv (β : Fin (x + 1) → Fin (y + 1)) (v : ℕ) : ℕ :=
  if h : v < x + 1 then (β ⟨v, h⟩ : ℕ) else y

lemma bv_of_lt (β : Fin (x + 1) → Fin (y + 1)) {v : ℕ} (h : v < x + 1) :
    bv β v = (β ⟨v, h⟩ : ℕ) := by
  simp [bv, h]

lemma bv_fin (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) : bv β u = (β u : ℕ) := by
  simp [bv, u.2]

lemma bv_le (β : Fin (x + 1) → Fin (y + 1)) (v : ℕ) : bv β v ≤ y := by
  unfold bv
  split_ifs
  · exact Nat.lt_succ_iff.1 (β _).2
  · exact le_rfl

lemma bv_mono {β : Fin (x + 1) → Fin (y + 1)} (hβ : Monotone β) : Monotone (bv β) := by
  intro v w hvw
  unfold bv
  split_ifs with h1 h2 h2
  · exact hβ (Fin.mk_le_mk.2 hvw)
  · exact Nat.lt_succ_iff.1 (β _).2
  · omega
  · exact le_rfl

/-! ### Nondecreasing functions: the values below a bid are an initial segment -/

lemma lt_iff_lt_card {β : Fin (x + 1) → Fin (y + 1)} (hβ : Monotone β) (u : Fin (x + 1))
    (b : ℕ) : (β u : ℕ) < b ↔ (u : ℕ) < #{w | (β w : ℕ) < b} := by
  constructor
  · intro h
    have hsub : Finset.Iic u ⊆ ({w | (β w : ℕ) < b} : Finset (Fin (x + 1))) := by
      intro w hw
      simp only [Finset.mem_Iic] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hβ hw) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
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
    omega

lemma card_lt_le (β : Fin (x + 1) → Fin (y + 1)) (b : ℕ) : #{w | (β w : ℕ) < b} ≤ x + 1 := by
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `#{u | β u < b + 1} = #{u | β u < b} + c(b)`. -/
lemma card_lt_succ (β : Fin (x + 1) → Fin (y + 1)) (b : ℕ) :
    #{w | (β w : ℕ) < b + 1} = #{w | (β w : ℕ) < b} + c β b := by
  unfold c
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro u _ h1 h2
    omega

/-- The number of values `u` with `u < v`. -/
lemma card_val_lt {v : ℕ} (hv : v ≤ x + 1) : #{u : Fin (x + 1) | (u : ℕ) < v} = v := by
  rcases Nat.lt_or_ge v (x + 1) with h | h
  · have : ({u : Fin (x + 1) | (u : ℕ) < v} : Finset (Fin (x + 1))) = Finset.Iio ⟨v, h⟩ := by
      ext u
      simp [Fin.lt_def]
    rw [this, Fin.card_Iio]
  · have hv' : v = x + 1 := le_antisymm hv h
    subst hv'
    rw [Finset.filter_true_of_mem (fun u _ => u.2)]
    simp

/-! ### A block boundary given as a value -/

section boundary

variable {β : Fin (x + 1) → Fin (y + 1)} (hβ : Monotone β) {v : ℕ} (hv1 : 1 ≤ v)
  (hb : bv β (v - 1) < bv β v)
include hβ hv1 hb

omit hβ in
lemma boundary_le_succ : v ≤ x + 1 := by
  by_contra hc
  push Not at hc
  unfold bv at hb
  simp [show ¬ (v - 1 < x + 1) by omega, show ¬ (v < x + 1) by omega] at hb

lemma boundary_low (u : Fin (x + 1)) : (β u : ℕ) ≤ bv β (v - 1) ↔ (u : ℕ) < v := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := bv_mono hβ hc
    rw [bv_fin] at this
    omega
  · intro h
    have := bv_mono hβ (show (u : ℕ) ≤ v - 1 by omega)
    rwa [bv_fin] at this

lemma boundary_high (u : Fin (x + 1)) : bv β v ≤ (β u : ℕ) ↔ v ≤ (u : ℕ) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := (boundary_low hβ hv1 hb u).2 hc
    omega
  · intro h
    have := bv_mono hβ h
    rwa [bv_fin] at this

lemma boundary_gap (u : Fin (x + 1)) : ¬ (bv β (v - 1) < (β u : ℕ) ∧ (β u : ℕ) < bv β v) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge (u : ℕ) v with h | h
  · have := (boundary_low hβ hv1 hb u).2 h
    omega
  · have := (boundary_high hβ hv1 hb u).2 h
    omega

lemma boundary_G {j : ℕ} (hj1 : bv β (v - 1) < j) (hj2 : j ≤ bv β v) : G β j = x + 1 - v := by
  have h1 := card_lt_add_card_ge β j
  have h2 : #{w | (β w : ℕ) < j} = v := by
    rw [← card_val_lt (x := x) (v := v) (boundary_le_succ hv1 hb)]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have := (boundary_high hβ hv1 hb u).2.mt (by omega)
      omega
    · intro h
      have := (boundary_low hβ hv1 hb u).2 h
      omega
  omega

lemma boundary_c {j : ℕ} (hj1 : bv β (v - 1) < j) (hj2 : j < bv β v) : c β j = 0 := by
  apply c_eq_zero
  intro u hu
  exact boundary_gap hβ hv1 hb u ⟨by omega, by omega⟩

end boundary

/-! ### The conditions (T1)–(T3) at a block boundary -/

/-- A transition between consecutive blocks satisfies (T1)–(T3): with `S` values, the upper block
beginning at the value `N`, the lower block of size `last`, the upper block of size `n` and the gap
`g ≥ 1` between their bids,
(T1) `(N-1)(last+n) ≤ 2gG`, (T3) `N(last+n) ≥ 2gG`, (T2) if `g ≥ 2`: `(N-1) last ≤ 2G` and
`N n ≥ 2G`, where `G = S - N`. -/
def Valid (S N last n g : ℕ) : Prop :=
  1 ≤ g ∧ (N - 1) * (last + n) ≤ 2 * g * (S - N) ∧ 2 * g * (S - N) ≤ N * (last + n) ∧
    (2 ≤ g → (N - 1) * last ≤ 2 * (S - N) ∧ 2 * (S - N) ≤ N * n)

instance (S N last n g : ℕ) : Decidable (Valid S N last n g) :=
  inferInstanceAs (Decidable (1 ≤ g ∧ (N - 1) * (last + n) ≤ 2 * g * (S - N) ∧
    2 * g * (S - N) ≤ N * (last + n) ∧
    (2 ≤ g → (N - 1) * last ≤ 2 * (S - N) ∧ 2 * (S - N) ≤ N * n)))

/-- (T1)–(T3) under rule `R` at a block boundary given as the value `v`, the lowest value of its
block: the highest value `v - 1` of the block below does not prefer the bid of `v` or the bid
above its own, and the value `v` does not prefer the bid of `v - 1` or the bid below its own. -/
theorem valid_at_boundary {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq .R β) {v : ℕ}
    (hv1 : 1 ≤ v) (hvx : v ≤ x) (hb : bv β (v - 1) < bv β v) :
    Valid (x + 1) v (c β (bv β (v - 1))) (c β (bv β v)) (bv β v - bv β (v - 1)) := by
  have hβ := monotone_of_symEq h
  set b := bv β (v - 1) with hbdef
  set b' := bv β v with hb'def
  have hp : v - 1 < x + 1 := by omega
  have hq : v < x + 1 := by omega
  have hbp : (β ⟨v - 1, hp⟩ : ℕ) = b := (bv_of_lt β hp).symm
  have hbq : (β ⟨v, hq⟩ : ℕ) = b' := (bv_of_lt β hq).symm
  have hb'y : b' ≤ y := bv_le β v
  have hGb' : G β b' = x + 1 - v := boundary_G hβ hv1 hb hb le_rfl
  have hGb1 : G β (b + 1) = x + 1 - v := boundary_G hβ hv1 hb (by omega) (by omega)
  have hS : (0 : ℚ) < x + 1 := by positivity
  -- best-reply inequalities of the values `v - 1` and `v`
  have dev1 : ∀ d : ℕ, d ≤ y → U .R β (v - 1 : ℕ) d ≤ U .R β (v - 1 : ℕ) b := by
    intro d hd
    have := h.1 ⟨v - 1, hp⟩ ⟨d, by omega⟩
    simpa [hbp] using this
  have dev2 : ∀ d : ℕ, d ≤ y → U .R β v d ≤ U .R β v b' := by
    intro d hd
    have := h.1 ⟨v, hq⟩ ⟨d, by omega⟩
    simpa [hbq] using this
  -- the jump formula across the gap
  have hgap := boundary_gap hβ hv1 hb
  have J : ∀ w : ℕ, (x + 1 : ℚ) * (U .R β w b' - U .R β w b) =
      (1 - θ .R) * w * c β b + θ .R * w * c β b' - ((b' - b : ℕ) : ℚ) * G β b' :=
    fun w => jump .R β w hb hgap
  have J1 := J (v - 1)
  have J2 := J v
  have d1 := dev1 b' hb'y
  have d2 := dev2 b (le_trans hb.le hb'y)
  simp only [θ] at J1 J2
  rw [hGb'] at J1 J2
  have hv1q : ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 := by push_cast [Nat.cast_sub hv1]; ring
  have hSv : ((x + 1 - v : ℕ) : ℚ) = (x : ℚ) + 1 - v := by
    push_cast [Nat.cast_sub (show v ≤ x + 1 by omega)]; ring
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- (T1)
    have key : ((v - 1 : ℕ) : ℚ) * (c β b + c β b') ≤ 2 * ((b' - b : ℕ) : ℚ) * (x + 1 - v : ℕ) := by
      nlinarith
    exact_mod_cast key
  · -- (T3)
    have key : 2 * ((b' - b : ℕ) : ℚ) * (x + 1 - v : ℕ) ≤ (v : ℚ) * (c β b + c β b') := by
      nlinarith
    exact_mod_cast key
  · -- (T2)
    intro hg
    have hb1 : b + 1 < b' := by omega
    -- the bid `b + 1` is not used
    have hc1 : c β (b + 1) = 0 := boundary_c hβ hv1 hb (by omega) hb1
    have hcm : c β (b' - 1) = 0 := boundary_c hβ hv1 hb (by omega) (by omega)
    have K1 := jump .R β (v - 1) (b := b) (b' := b + 1) (by omega)
      (fun u hu => by omega)
    have K2 := jump .R β v (b := b' - 1) (b' := b') (by omega) (fun u hu => by omega)
    simp only [θ] at K1 K2
    rw [hc1, hGb1] at K1
    rw [hcm, hGb'] at K2
    have e1 := dev1 (b + 1) (by omega)
    have e2 := dev2 (b' - 1) (by omega)
    have h11 : ((b + 1 - b : ℕ) : ℚ) = 1 := by rw [show b + 1 - b = 1 by omega]; simp
    have h12 : ((b' - (b' - 1) : ℕ) : ℚ) = 1 := by rw [show b' - (b' - 1) = 1 by omega]; simp
    rw [h11] at K1
    rw [h12] at K2
    constructor
    · have key : ((v - 1 : ℕ) : ℚ) * c β b ≤ 2 * (x + 1 - v : ℕ) := by nlinarith
      exact_mod_cast key
    · have key : 2 * ((x + 1 - v : ℕ) : ℚ) ≤ v * c β b' := by nlinarith
      exact_mod_cast key

/-! ### Equation `eq:G` -/

/-- Equation `eq:G` under rule `R`, with `a = #{u | β u < y}` the number of values below the top
block: `a (S + a - 1) ≥ 2 (S - 1)(S - a)`, `S = x + 1`. -/
theorem eqG_value (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .R β) :
    2 * ((x + 1) - 1) * ((x + 1) - #{u | (β u : ℕ) < y}) ≤
      #{u | (β u : ℕ) < y} * ((x + 1) + #{u | (β u : ℕ) < y} - 1) := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .R hx h
  set a := #{u | (β u : ℕ) < y} with ha
  have hlt : ∀ u : Fin (x + 1), (β u : ℕ) < y ↔ (u : ℕ) < a := fun u => lt_iff_lt_card hβ u y
  have ha1 : 1 ≤ a := by
    have := (hlt 0).1 (by rw [h0]; omega)
    simp at this
    omega
  have hax : a ≤ x := by
    by_contra hc
    have := (hlt (Fin.last x)).2 (by simp; omega)
    omega
  have hq : a < x + 1 := by omega
  have hbq : (β ⟨a, hq⟩ : ℕ) = y := by
    have h1 := (hlt ⟨a, hq⟩).not.2 (by simp)
    have h2 := Nat.lt_succ_iff.1 (β ⟨a, hq⟩).2
    omega
  -- the value `a` does not prefer the bid 0 to its bid `y`
  have hdev := h.1 ⟨a, hq⟩ 0
  simp only [Fin.val_zero, hbq] at hdev
  have hS : (0 : ℚ) < x + 1 := by positivity
  -- the payoff of the bid `y`
  have hy : (∑ u, pay .R a y (β u)) ≤
      ∑ u, (((a : ℚ) / 2 - y) + (if (β u : ℕ) < y then (a : ℚ) / 2 + y else 0)) := by
    apply Finset.sum_le_sum
    intro u _
    have hu := Nat.lt_succ_iff.1 (β u).2
    simp only [pay, θ]
    split_ifs with h1 h2 <;> try (exfalso; omega)
    · have : (0 : ℚ) ≤ (β u : ℕ) := by positivity
      linarith
    · linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, sum_ite_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hy
  -- the payoff of the bid 0
  have h0pay : (∑ u, pay .R a 0 (β u)) = (c β 0 : ℚ) * ((a : ℚ) / 2) := by
    have : ∀ u : Fin (x + 1), pay .R a 0 (β u) = if (β u : ℕ) = 0 then (a : ℚ) / 2 else 0 := by
      intro u
      simp only [pay, θ]
      split_ifs <;> first | (exfalso; omega) | ring
    rw [Finset.sum_congr rfl (fun u _ => this u), sum_ite_const]
    rfl
  have hc0 : 1 ≤ c β 0 := by
    have := c_pos β 0
    rwa [h0] at this
  have hc0q : (1 : ℚ) ≤ c β 0 := by exact_mod_cast hc0
  unfold U at hdev
  rw [div_le_div_iff_of_pos_right hS, h0pay] at hdev
  rw [← ha] at hy
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha1
  have haxq : (a : ℚ) ≤ x := by exact_mod_cast hax
  have hxyq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  push_cast at hy
  have h1 : 0 ≤ ((x : ℚ) + 1 - a) * ((y : ℚ) - x) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : (a : ℚ) / 2 ≤ (c β 0 : ℚ) * ((a : ℚ) / 2) := by nlinarith
  have key : 2 * (x : ℚ) * ((x : ℚ) + 1 - a) ≤ a * ((x : ℚ) + a) := by
    nlinarith
  have e1 : ((2 * ((x + 1) - 1) * ((x + 1) - a) : ℕ) : ℚ) = 2 * (x : ℚ) * ((x : ℚ) + 1 - a) := by
    push_cast [Nat.cast_sub (show a ≤ x + 1 by omega)]; ring
  have e2 : ((a * ((x + 1) + a - 1) : ℕ) : ℚ) = a * ((x : ℚ) + a) := by
    push_cast [Nat.cast_sub (show 1 ≤ x + 1 + a by omega)]; ring
  have : ((2 * ((x + 1) - 1) * ((x + 1) - a) : ℕ) : ℚ) ≤ ((a * ((x + 1) + a - 1) : ℕ) : ℚ) := by
    rw [e1, e2]; exact key
  exact_mod_cast this

/-! ### The blocks `B_0, …, B_r` -/

/-- The set of bids that `β` uses. -/
def used (β : Fin (x + 1) → Fin (y + 1)) : Finset ℕ := Finset.univ.image fun u => (β u : ℕ)

lemma mem_used (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) : (β u : ℕ) ∈ used β :=
  Finset.mem_image_of_mem _ (Finset.mem_univ u)

lemma used_nonempty (β : Fin (x + 1) → Fin (y + 1)) : (used β).Nonempty := ⟨_, mem_used β 0⟩

/-- `r`: the blocks are `B_0, …, B_r`, one for each used bid. -/
def r (β : Fin (x + 1) → Fin (y + 1)) : ℕ := (used β).card - 1

lemma card_used (β : Fin (x + 1) → Fin (y + 1)) : (used β).card = r β + 1 := by
  have := (used_nonempty β).card_pos
  unfold r
  omega

/-- `b_i`: the `i`-th used bid in increasing order, `i = 0, …, r` (and `0` for `i > r`). -/
def bid (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : ℕ :=
  if h : i < r β + 1 then (used β).orderEmbOfFin (card_used β) ⟨i, h⟩ else 0

/-- `n_i = |B_i|`, the number of values that bid `b_i`. -/
def n (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : ℕ := c β (bid β i)

/-- `N_i = n_0 + ⋯ + n_{i-1}`. -/
def NN (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : ℕ := ∑ k ∈ range i, n β k

/-- `G_i = S - N_i`, the number of values in `B_i` and above. -/
def GG (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : ℕ := (x + 1) - NN β i

/-- `g_i = b_i - b_{i-1}`, the gaps. -/
def g (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : ℕ := bid β i - bid β (i - 1)

lemma bid_eq (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) :
    bid β i = (used β).orderEmbOfFin (card_used β) ⟨i, by omega⟩ := by
  unfold bid
  split_ifs with h
  · rfl
  · omega

lemma bid_lt_bid (β : Fin (x + 1) → Fin (y + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ r β) :
    bid β i < bid β j := by
  rw [bid_eq β (show i ≤ r β by omega), bid_eq β hj]
  exact ((used β).orderEmbOfFin (card_used β)).strictMono (Fin.mk_lt_mk.2 hij)

lemma bid_le_bid (β : Fin (x + 1) → Fin (y + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r β) :
    bid β i ≤ bid β j := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (bid_lt_bid β h hj).le
  · rw [le_antisymm hij h]

lemma bid_mem (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) : bid β i ∈ used β := by
  rw [bid_eq β hi]
  exact Finset.orderEmbOfFin_mem _ _ _

lemma exists_bid (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) :
    ∃ i ≤ r β, (β u : ℕ) = bid β i := by
  have hm : (β u : ℕ) ∈ ((used β : Finset ℕ) : Set ℕ) := mem_used β u
  rw [← Finset.range_orderEmbOfFin (used β) (card_used β)] at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨i, by omega, ?_⟩
  rw [bid_eq β (show (i : ℕ) ≤ r β by omega)]
  exact hi.symm

lemma exists_of_bid (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) :
    ∃ u, (β u : ℕ) = bid β i := by
  have := bid_mem β hi
  simp only [used, Finset.mem_image, Finset.mem_univ, true_and] at this
  exact this

lemma n_pos (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) : 1 ≤ n β i := by
  obtain ⟨u, hu⟩ := exists_of_bid β hi
  unfold n
  rw [← hu]
  exact c_pos β u

/-- The values that bid below `b_{i+1}` are those that bid at most `b_i`. -/
lemma lt_bid_succ_iff (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i + 1 ≤ r β)
    (u : Fin (x + 1)) : (β u : ℕ) < bid β (i + 1) ↔ (β u : ℕ) < bid β i + 1 := by
  constructor
  · intro h
    obtain ⟨k, hk, hku⟩ := exists_bid β u
    rw [hku] at h ⊢
    have : k ≤ i := by
      by_contra hc
      have := bid_le_bid β (show i + 1 ≤ k by omega) hk
      omega
    have := bid_le_bid β this (by omega)
    omega
  · intro h
    have := bid_lt_bid β (show i < i + 1 by omega) hi
    omega

lemma bid_zero_le (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) : bid β 0 ≤ β u := by
  obtain ⟨k, hk, hku⟩ := exists_bid β u
  rw [hku]
  exact bid_le_bid β (Nat.zero_le k) hk

lemma le_bid_r (β : Fin (x + 1) → Fin (y + 1)) (u : Fin (x + 1)) : (β u : ℕ) ≤ bid β (r β) := by
  obtain ⟨k, hk, hku⟩ := exists_bid β u
  rw [hku]
  exact bid_le_bid β hk le_rfl

lemma NN_succ (β : Fin (x + 1) → Fin (y + 1)) (i : ℕ) : NN β (i + 1) = NN β i + n β i := by
  unfold NN
  rw [Finset.sum_range_succ]

/-- `N_i = #{u | β u < b_i}`: the values below the block `B_i`. -/
lemma NN_eq_card (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) :
    NN β i = #{u | (β u : ℕ) < bid β i} := by
  induction i with
  | zero =>
    have e : NN β 0 = 0 := by simp [NN]
    rw [e]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    have := bid_zero_le β u
    omega
  | succ i ih =>
    rw [NN_succ, ih (by omega)]
    have : (Finset.univ.filter fun u : Fin (x + 1) => (β u : ℕ) < bid β (i + 1)) =
        Finset.univ.filter fun u : Fin (x + 1) => (β u : ℕ) < bid β i + 1 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_bid_succ_iff β hi u
    rw [this, card_lt_succ]
    rfl

lemma NN_add_n_le (β : Fin (x + 1) → Fin (y + 1)) {i : ℕ} (hi : i ≤ r β) :
    NN β i + n β i ≤ x + 1 := by
  rw [NN_eq_card β hi]
  unfold n
  rw [← card_lt_succ]
  exact card_lt_le β _

/-- For a nondecreasing `β`, the block `B_i` consists of the values `N_i, …, N_i + n_i - 1`. -/
lemma bid_eq_iff {β : Fin (x + 1) → Fin (y + 1)} (hβ : Monotone β) {i : ℕ} (hi : i ≤ r β)
    (u : Fin (x + 1)) : (β u : ℕ) = bid β i ↔ NN β i ≤ u ∧ (u : ℕ) < NN β i + n β i := by
  have h1 := lt_iff_lt_card hβ u (bid β i)
  have h2 := lt_iff_lt_card hβ u (bid β i + 1)
  rw [card_lt_succ, ← NN_eq_card β hi] at h2
  rw [← NN_eq_card β hi] at h1
  unfold n
  constructor
  · intro h
    exact ⟨by by_contra hc; push Not at hc; have := h1.2 hc; omega, h2.1 (by omega)⟩
  · rintro ⟨ha, hb⟩
    have := h2.2 hb
    have := mt h1.1 (by omega)
    omega

/-- The description of the blocks in a symmetric pure equilibrium (either rule, `y ≥ x ≥ 1`): the
values with a common bid form the blocks `B_0, …, B_r` of consecutive values from below, `B_i`
consists of the values `N_i, …, N_i + n_i - 1` and bids `b_i`, the bids satisfy
`0 = b_0 < b_1 < ⋯ < b_r = y`, every value bids some `b_i`, `r ≥ 1`, and `y = g_1 + ⋯ + g_r`. -/
theorem blocks_structure (rule : Rule) (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq rule β) :
    1 ≤ r β ∧ bid β 0 = 0 ∧ bid β (r β) = y ∧
    (∀ i j, i < j → j ≤ r β → bid β i < bid β j) ∧
    (∀ u : Fin (x + 1), ∃ i ≤ r β, (β u : ℕ) = bid β i) ∧
    (∀ i ≤ r β, ∀ u : Fin (x + 1),
      (β u : ℕ) = bid β i ↔ NN β i ≤ u ∧ (u : ℕ) < NN β i + n β i) ∧
    y = ∑ i ∈ Finset.Icc 1 (r β), g β i := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c rule hx h
  have hb0 : bid β 0 = 0 := by
    have := bid_zero_le β 0
    omega
  have hbr : bid β (r β) = y := by
    have h1 := le_bid_r β (Fin.last x)
    obtain ⟨u, hu⟩ := exists_of_bid β (le_refl (r β))
    have h2 := Nat.lt_succ_iff.1 (β u).2
    omega
  have hr : 1 ≤ r β := by
    by_contra hc
    have : r β = 0 := by omega
    rw [this] at hbr
    omega
  refine ⟨hr, hb0, hbr, fun i j hij hj => bid_lt_bid β hij hj, exists_bid β,
    fun i hi u => bid_eq_iff hβ hi u, ?_⟩
  -- telescoping
  have tele : ∀ k ≤ r β, ∑ i ∈ Finset.Icc 1 k, g β i = bid β k - bid β 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      have e1 := bid_le_bid β (Nat.zero_le k) (by omega)
      have e2 := bid_lt_bid β (show k < k + 1 by omega) hk
      unfold g
      simp only [Nat.add_sub_cancel]
      omega
  rw [tele _ le_rfl, hb0, hbr]
  rfl

/-- Lemma `lem:blocks`: under rule `R`, a symmetric pure equilibrium satisfies, for
`i = 1, …, r`,
(T1) `(N_i - 1)(n_{i-1} + n_i) ≤ 2 g_i G_i`, (T3) `N_i (n_{i-1} + n_i) ≥ 2 g_i G_i`,
(T2) if `g_i ≥ 2`: `(N_i - 1) n_{i-1} ≤ 2 G_i` and `N_i n_i ≥ 2 G_i`,
and, with `a = N_r` the number of values below the top block, equation `eq:G`:
`a (S + a - 1) ≥ 2 (S - 1)(S - a)`, where `S = x + 1`. -/
theorem lem_blocks (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .R β) :
    (∀ i, 1 ≤ i → i ≤ r β →
      (NN β i - 1) * (n β (i - 1) + n β i) ≤ 2 * g β i * GG β i ∧
      (2 ≤ g β i → (NN β i - 1) * n β (i - 1) ≤ 2 * GG β i ∧ NN β i * n β i ≥ 2 * GG β i) ∧
      NN β i * (n β (i - 1) + n β i) ≥ 2 * g β i * GG β i) ∧
    NN β (r β) * ((x + 1) + NN β (r β) - 1) ≥ 2 * ((x + 1) - 1) * ((x + 1) - NN β (r β)) := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .R hx h
  obtain ⟨hr, hb0, hbr, -, -, hblk, -⟩ := blocks_structure .R hx hxy h
  constructor
  · intro i hi1 hir
    set v := NN β i with hv
    have hrec : NN β i = NN β (i - 1) + n β (i - 1) := by
      have := NN_succ β (i - 1)
      rwa [Nat.sub_add_cancel hi1] at this
    have hn1 := n_pos β (show i - 1 ≤ r β by omega)
    have hn := n_pos β hir
    have hle := NN_add_n_le β hir
    have hv1 : 1 ≤ v := by omega
    have hvx : v ≤ x := by omega
    have hbv : bv β v = bid β i := by
      rw [bv_of_lt β (by omega)]
      exact (hblk i hir ⟨v, by omega⟩).2 ⟨le_rfl, by simp; omega⟩
    have hbv1 : bv β (v - 1) = bid β (i - 1) := by
      rw [bv_of_lt β (by omega)]
      exact (hblk (i - 1) (by omega) ⟨v - 1, by omega⟩).2 ⟨by simp; omega, by simp; omega⟩
    have hlt : bv β (v - 1) < bv β v := by
      rw [hbv, hbv1]
      exact bid_lt_bid β (by omega) hir
    have hV := valid_at_boundary h hv1 hvx hlt
    rw [hbv, hbv1] at hV
    obtain ⟨-, T1, T3, T2⟩ := hV
    refine ⟨T1, fun hg => ?_, T3⟩
    obtain ⟨A, B⟩ := T2 hg
    exact ⟨A, B⟩
  · have hNr : NN β (r β) = #{u | (β u : ℕ) < y} := by
      rw [NN_eq_card β le_rfl, hbr]
    rw [hNr]
    exact eqG_value hx hxy h

end War.PvBlocks
