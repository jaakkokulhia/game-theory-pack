import KuhnLean.Auctions.FirstPrice

/-!
# Part I: Lemmas 4 to 7 (`fp:lem:basic`, `fp:lem:four`, `fp:lem:jump`, `fp:lem:pattern`)

`IsBlock β b L H` says that the block of the bid `b` (the set of values that bid `b`) is
`{L, …, H - 1}`, a nonempty interval of `X`.

* `basic` (Lemma 4): a symmetric pure equilibrium has `β(0) = 0`, `β(v) ≤ v - 1` for `v ≥ 1`,
  `β(v) ≥ 1` for `v ≥ 2`, and is nondecreasing.
* `four` (Lemma 5): the four inequalities (i)–(iv) between consecutive blocks.
* `jump` (Lemma 6): if the next bid used is `b + d` with `d ≥ 2`, then `c ≤ 2` and
  `e (6H + 4) ≥ 3H²`.
* `pattern_a`, `pattern_b`, `pattern_c` (Lemma 7): the pattern of blocks.
* `classify`: the "only if" part of Theorem 2 (from Lemmas 4 and 7, by induction on the blocks).

Also: `Q_mono` and `Q_of_cnt_zero` (the two consequences of Lemma 1 noted after it),
`isBlock_of_used` (the values with a common bid form an interval), `block_zero` (the block of the
bid `0` is `{0, 1}`), and `next_block` (the next bid used and its block).
-/

namespace Auctions.FirstPriceBlocks

open Finset Auctions.FirstPrice

variable {x : ℕ}

/-! ### Counting -/

lemma card_val_lt (n m : ℕ) : (univ.filter fun u : Fin n => (u : ℕ) < m).card = min m n := by
  rw [← card_map Fin.valEmbedding, ← card_range (min m n)]
  congr 1
  ext a
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact lt_min hu u.isLt
  · intro h
    exact ⟨⟨a, lt_of_lt_of_le h (min_le_right _ _)⟩, lt_of_lt_of_le h (min_le_left _ _), rfl⟩

lemma below_le_atMost (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : below β b ≤ atMost β b := by
  unfold below atMost
  exact card_le_card (monotone_filter_right _ fun u _ h => le_of_lt h)

lemma atMost_le (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : atMost β b ≤ x + 1 := by
  unfold atMost
  calc _ ≤ (univ : Finset (Fin (x + 1))).card := card_le_card (filter_subset _ _)
    _ = x + 1 := by simp

lemma atMost_le_below (β : Fin (x + 1) → Fin (x + 1)) {b b' : ℕ} (h : b < b') :
    atMost β b ≤ below β b' := by
  unfold atMost below
  exact card_le_card (monotone_filter_right _ fun u _ hu => lt_of_le_of_lt hu h)

lemma atMost_mono (β : Fin (x + 1) → Fin (x + 1)) {b b' : ℕ} (h : b ≤ b') :
    atMost β b ≤ atMost β b' := by
  unfold atMost
  exact card_le_card (monotone_filter_right _ fun u _ hu => le_trans hu h)

lemma atMost_eq_below_succ (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    atMost β b = below β (b + 1) := by
  unfold atMost below
  congr 1

lemma below_zero (β : Fin (x + 1) → Fin (x + 1)) : below β 0 = 0 := by
  unfold below
  simp

lemma Q_ge (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : 3 * below β b ^ 2 ≤ Q β b := by
  have := below_le_atMost β b
  unfold Q
  nlinarith

lemma Q_le (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : Q β b ≤ 3 * atMost β b ^ 2 := by
  have := below_le_atMost β b
  unfold Q
  nlinarith

/-- A higher bid never wins less often. -/
lemma Q_mono (β : Fin (x + 1) → Fin (x + 1)) {b b' : ℕ} (h : b ≤ b') : Q β b ≤ Q β b' := by
  rcases h.lt_or_eq with h | rfl
  · have h1 := atMost_le_below β h
    calc Q β b ≤ 3 * atMost β b ^ 2 := Q_le β b
      _ ≤ 3 * below β b' ^ 2 := by gcongr
      _ ≤ Q β b' := Q_ge β b'
  · exact le_rfl

lemma atMost_pos (β : Fin (x + 1) → Fin (x + 1)) (h0 : (β 0 : ℕ) = 0) (b : ℕ) :
    1 ≤ atMost β b := by
  unfold atMost
  apply card_pos.mpr
  exact ⟨0, by simp [h0]⟩

lemma Q_pos (β : Fin (x + 1) → Fin (x + 1)) (h0 : (β 0 : ℕ) = 0) (b : ℕ) : 1 ≤ Q β b := by
  have := atMost_pos β h0 b
  unfold Q
  nlinarith

/-- If no value bids `b`, then `L(b) = H(b)` and `Q(b) = 3 L(b)²`. -/
lemma Q_of_cnt_zero (β : Fin (x + 1) → Fin (x + 1)) {b : ℕ} (h : cnt β b = 0) :
    below β b = atMost β b ∧ Q β b = 3 * below β b ^ 2 := by
  have hb : below β b = atMost β b := by rw [atMost_eq_below_add_cnt, h, add_zero]
  refine ⟨hb, ?_⟩
  unfold Q
  rw [← hb]
  ring

/-! ### Lemma 4 -/

section basic

variable {β : Fin (x + 1) → Fin (x + 1)}

/-- **Lemma 4 (a)** (`fp:lem:basic`): `β(0) = 0`. -/
theorem basic_a (hβ : IsSymEq β) : (β 0 : ℕ) = 0 := by
  have hU := (isSymEq_iff β).mp hβ
  by_contra h
  have hb : 1 ≤ (β 0 : ℕ) := Nat.one_le_iff_ne_zero.mpr h
  have h1 : 1 ≤ atMost β (β 0) := by
    unfold atMost
    apply card_pos.mpr
    exact ⟨0, by simp⟩
  have hQ : 1 ≤ Q β (β 0) := by
    unfold Q
    nlinarith
  have := hU 0 0
  simp only [U, Fin.val_zero, Nat.cast_zero, sub_zero, zero_mul] at this
  have hQ' : (1 : ℤ) ≤ (Q β (β 0) : ℤ) := by exact_mod_cast hQ
  have hb' : (1 : ℤ) ≤ ((β 0 : ℕ) : ℤ) := by exact_mod_cast hb
  nlinarith

/-- **Lemma 4 (b)** (`fp:lem:basic`): `β(v) ≤ v - 1` for every `v ≥ 1`. -/
theorem basic_b (hβ : IsSymEq β) (v : Fin (x + 1)) (hv : 1 ≤ (v : ℕ)) :
    (β v : ℕ) ≤ v - 1 := by
  have hU := (isSymEq_iff β).mp hβ
  have h0 := basic_a hβ
  by_contra h
  push Not at h
  have hQ0 : (1 : ℤ) ≤ (Q β 0 : ℤ) := by exact_mod_cast Q_pos β h0 0
  have hQb : (0 : ℤ) ≤ (Q β (β v) : ℤ) := by positivity
  have := hU v 0
  simp only [U, Fin.val_zero, Nat.cast_zero, sub_zero] at this
  have hvb : ((v : ℕ) : ℤ) ≤ ((β v : ℕ) : ℤ) := by omega
  have hv' : (1 : ℤ) ≤ ((v : ℕ) : ℤ) := by exact_mod_cast hv
  nlinarith

/-- **Lemma 4 (c)** (`fp:lem:basic`): `β(v) ≥ 1` for every `v ≥ 2`. -/
theorem basic_c (hβ : IsSymEq β) (v : Fin (x + 1)) (hv : 2 ≤ (v : ℕ)) : 1 ≤ (β v : ℕ) := by
  have hU := (isSymEq_iff β).mp hβ
  have h0 := basic_a hβ
  by_contra h
  push Not at h
  have hβv : (β v : ℕ) = 0 := by omega
  have hx : 1 < x + 1 := by have := v.isLt; omega
  have := hU v ⟨1, hx⟩
  rw [hβv] at this
  simp only [U] at this
  have hb1 : below β 1 = atMost β 0 := (atMost_eq_below_succ β 0).symm
  have hQ0 : Q β 0 = atMost β 0 ^ 2 := by
    unfold Q
    rw [below_zero]
    ring
  have hQ1 : 3 * atMost β 0 ^ 2 ≤ Q β 1 := by
    rw [← hb1]
    exact Q_ge β 1
  have ha : 1 ≤ atMost β 0 := atMost_pos β h0 0
  rw [hQ0] at this
  have hQ1' : (3 : ℤ) * (atMost β 0 : ℤ) ^ 2 ≤ (Q β 1 : ℤ) := by exact_mod_cast hQ1
  have ha' : (1 : ℤ) ≤ (atMost β 0 : ℤ) := by exact_mod_cast ha
  have hv' : (2 : ℤ) ≤ ((v : ℕ) : ℤ) := by exact_mod_cast hv
  push_cast at this
  nlinarith

/-- **Lemma 4 (d)** (`fp:lem:basic`): `β` is nondecreasing. -/
theorem basic_d (hβ : IsSymEq β) : Monotone β := by
  have hU := (isSymEq_iff β).mp hβ
  have h0 := basic_a hβ
  intro v v' hvv'
  by_contra h
  push Not at h
  have hlt' : (β v' : ℕ) < (β v : ℕ) := h
  have hne : v ≠ v' := by
    rintro rfl
    exact lt_irrefl _ h
  have hlt : (v : ℕ) < v' := lt_of_le_of_ne (Fin.le_def.mp hvv') (fun h' => hne (Fin.ext h'))
  have h1 := hU v (β v')
  have h2 := hU v' (β v)
  simp only [U] at h1 h2
  have hQ : (Q β (β v') : ℤ) ≤ (Q β (β v) : ℤ) := by exact_mod_cast Q_mono β (le_of_lt hlt')
  have hQpos : (1 : ℤ) ≤ (Q β (β v') : ℤ) := by exact_mod_cast Q_pos β h0 _
  have hlt1 : ((v : ℕ) : ℤ) < ((v' : ℕ) : ℤ) := by exact_mod_cast hlt
  have hlt2 : ((β v' : ℕ) : ℤ) < ((β v : ℕ) : ℤ) := by exact_mod_cast hlt'
  have step1 : (((v' : ℕ) : ℤ) - (v : ℕ)) * (Q β (β v) : ℤ) ≤
      (((v' : ℕ) : ℤ) - (v : ℕ)) * (Q β (β v') : ℤ) := by linarith
  have step2 : (Q β (β v) : ℤ) ≤ (Q β (β v') : ℤ) :=
    le_of_mul_le_mul_left step1 (by linarith)
  have hEq : (Q β (β v) : ℤ) = (Q β (β v') : ℤ) := le_antisymm step2 hQ
  rw [hEq] at h1
  nlinarith

/-- **Lemma 4** (`fp:lem:basic`): a symmetric pure equilibrium has (a) `β(0) = 0`;
(b) `β(v) ≤ v - 1` for every `v ≥ 1`; (c) `β(v) ≥ 1` for every `v ≥ 2`; (d) `β` nondecreasing. -/
theorem basic (hβ : IsSymEq β) :
    (β 0 : ℕ) = 0 ∧ (∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β v : ℕ) ≤ v - 1) ∧
      (∀ v : Fin (x + 1), 2 ≤ (v : ℕ) → 1 ≤ (β v : ℕ)) ∧ Monotone β :=
  ⟨basic_a hβ, basic_b hβ, basic_c hβ, basic_d hβ⟩

end basic

/-! ### Blocks -/

/-- The block of the bid `b` is `{L, …, H - 1}`: a nonempty interval of `X`, and exactly its
values bid `b`. -/
def IsBlock (β : Fin (x + 1) → Fin (x + 1)) (b L H : ℕ) : Prop :=
  L < H ∧ H ≤ x + 1 ∧ ∀ u : Fin (x + 1), (β u : ℕ) = b ↔ L ≤ (u : ℕ) ∧ (u : ℕ) < H

section blocks

variable {β : Fin (x + 1) → Fin (x + 1)}

lemma lt_iff_lt_below (hmono : Monotone β) (u : Fin (x + 1)) (t : ℕ) :
    (β u : ℕ) < t ↔ (u : ℕ) < below β t := by
  constructor
  · intro h
    have hsub : (univ.filter fun w : Fin (x + 1) => (w : ℕ) < (u : ℕ) + 1) ⊆
        univ.filter fun w => (β w : ℕ) < t := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      have hwu : w ≤ u := Fin.le_def.mpr (by omega)
      have := Fin.le_def.mp (hmono hwu)
      omega
    have h1 := card_le_card hsub
    rw [card_val_lt] at h1
    have h2 : min ((u : ℕ) + 1) (x + 1) = (u : ℕ) + 1 := min_eq_left (by have := u.isLt; omega)
    unfold below
    omega
  · intro h
    by_contra h'
    push Not at h'
    have hsub : (univ.filter fun w : Fin (x + 1) => (β w : ℕ) < t) ⊆
        univ.filter fun w => (w : ℕ) < (u : ℕ) := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      by_contra hw'
      push Not at hw'
      have huw : u ≤ w := Fin.le_def.mpr hw'
      have := Fin.le_def.mp (hmono huw)
      omega
    have h1 := card_le_card hsub
    rw [card_val_lt] at h1
    have h2 : min (u : ℕ) (x + 1) = u := min_eq_left (by have := u.isLt; omega)
    unfold below at h
    omega

lemma le_iff_lt_atMost (hmono : Monotone β) (u : Fin (x + 1)) (t : ℕ) :
    (β u : ℕ) ≤ t ↔ (u : ℕ) < atMost β t := by
  rw [atMost_eq_below_succ, ← lt_iff_lt_below hmono]
  omega

/-- For a nondecreasing `β`, the block `{L, …, H - 1}` of `b` has `L(b) = L` and `H(b) = H`. -/
lemma block_counts (hmono : Monotone β) {b L H : ℕ} (h : IsBlock β b L H) :
    below β b = L ∧ atMost β b = H := by
  obtain ⟨hLH, hH, hiff⟩ := h
  have hL : (β ⟨L, by omega⟩ : ℕ) = b := (hiff _).mpr ⟨le_rfl, hLH⟩
  have hH1 : (β ⟨H - 1, by omega⟩ : ℕ) = b := (hiff _).mpr ⟨by simp; omega, by simp; omega⟩
  constructor
  · apply le_antisymm
    · by_contra hc
      push Not at hc
      have := (lt_iff_lt_below hmono ⟨L, by omega⟩ b).mpr hc
      omega
    · rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · omega
      · have hle : (⟨L - 1, by omega⟩ : Fin (x + 1)) ≤ ⟨L, by omega⟩ := Fin.le_def.mpr (by simp)
        have h1 := Fin.le_def.mp (hmono hle)
        have h2 : (β ⟨L - 1, by omega⟩ : ℕ) ≠ b := by
          intro h'
          have := ((hiff _).mp h').1
          simp at this
          omega
        have h3 : (β ⟨L - 1, by omega⟩ : ℕ) < b := by omega
        have := (lt_iff_lt_below hmono _ b).mp h3
        simp at this
        omega
  · apply le_antisymm
    · rcases Nat.lt_or_ge H (x + 1) with hHx | hHx
      · have hle : (⟨H - 1, by omega⟩ : Fin (x + 1)) ≤ ⟨H, hHx⟩ := Fin.le_def.mpr (by simp)
        have h1 := Fin.le_def.mp (hmono hle)
        have h2 : (β ⟨H, hHx⟩ : ℕ) ≠ b := by
          intro h'
          have := ((hiff _).mp h').2
          simp at this
        have h3 : ¬ (β ⟨H, hHx⟩ : ℕ) ≤ b := by omega
        rw [le_iff_lt_atMost hmono] at h3
        simp at h3
        omega
      · have := atMost_le β b
        omega
    · have := (le_iff_lt_atMost hmono ⟨H - 1, by omega⟩ b).mp (le_of_eq hH1)
      simp at this
      omega

/-- If `x ≥ 1`, the block of the bid `0` is `{0, 1}`. -/
lemma block_zero (hβ : IsSymEq β) (hx : 1 ≤ x) : IsBlock β 0 0 2 := by
  refine ⟨by omega, by omega, fun u => ?_⟩
  constructor
  · intro hu
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra h
    push Not at h
    have := basic_c hβ u h
    omega
  · rintro ⟨-, hu⟩
    rcases Nat.lt_or_ge (u : ℕ) 1 with h | h
    · have : u = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this]
      exact basic_a hβ
    · have := basic_b hβ u h
      omega

/-- The next block: if the block of `b` is `{L, …, H - 1}` with `H ≤ x`, then the next bid used is
`b + d` for some `d ≥ 1`, and its block is `{H, …, H + c - 1}` for some `c`. -/
lemma next_block (hβ : IsSymEq β) {b L H : ℕ} (hblock : IsBlock β b L H) (hHx : H ≤ x) :
    ∃ d c : ℕ, 1 ≤ d ∧ IsBlock β (b + d) H (H + c) := by
  have hmono := basic_d hβ
  obtain ⟨hLH, hH, hiff⟩ := hblock
  set w : Fin (x + 1) := ⟨H, by omega⟩ with hw_def
  set w' : Fin (x + 1) := ⟨H - 1, by omega⟩ with hw'_def
  have hw' : (β w' : ℕ) = b := (hiff w').mpr ⟨by simp [w']; omega, by simp [w']; omega⟩
  have hw : (β w : ℕ) ≠ b := by
    intro h
    have := ((hiff w).mp h).2
    simp [w] at this
  have hle : β w' ≤ β w := hmono (Fin.le_def.mpr (by simp [w, w']))
  have hgt : b < (β w : ℕ) := by
    have := Fin.le_def.mp hle
    omega
  have hHlt : H < atMost β (β w) := by
    have := (le_iff_lt_atMost hmono w (β w)).mp le_rfl
    simpa [w] using this
  refine ⟨(β w : ℕ) - b, atMost β (β w) - H, by omega, by omega, ?_, ?_⟩
  · have := atMost_le β (β w : ℕ)
    omega
  · intro u
    have hbw : b + ((β w : ℕ) - b) = β w := by omega
    have hHc : H + (atMost β (β w) - H) = atMost β (β w) := by omega
    rw [hbw, hHc]
    have h1 := le_iff_lt_atMost hmono u (β w)
    constructor
    · intro hu
      refine ⟨?_, h1.mp (le_of_eq hu)⟩
      by_contra hlt
      push Not at hlt
      have : u ≤ w' := Fin.le_def.mpr (by simp [w']; omega)
      have := Fin.le_def.mp (hmono this)
      omega
    · rintro ⟨hHu, hu⟩
      have hle1 : (β u : ℕ) ≤ β w := h1.mpr hu
      have : w ≤ u := Fin.le_def.mpr (by simp [w]; omega)
      have := Fin.le_def.mp (hmono this)
      omega

/-- For a nondecreasing `β`, the values that bid a bid `b` used by some value form the interval
`{L(b), …, H(b) - 1}`, the block of `b`. -/
lemma isBlock_of_used (hmono : Monotone β) {b : ℕ} (hb : 0 < cnt β b) :
    IsBlock β b (below β b) (atMost β b) := by
  have hHL := atMost_eq_below_add_cnt β b
  refine ⟨by omega, atMost_le β b, fun u => ?_⟩
  have h1 := lt_iff_lt_below hmono u b
  have h2 := le_iff_lt_atMost hmono u b
  omega

end blocks

/-! ### Lemma 5 -/

section four

variable {β : Fin (x + 1) → Fin (x + 1)}

/-- **Lemma 5** (`fp:lem:four`). Let `β` be a symmetric pure equilibrium, let `b` be a bid with
block `{L, …, H - 1}` and `H ≤ x`, and let `b' = b + d`, with `d ≥ 1`, be the next bid used, with
block `{H, …, H + c - 1}`, `c ≥ 1`. With `Q = Q(b)`, `Q' = Q(b')`, `M = H - 1 - b` and
`e = H - b'`: `Q' = 3H² + 3Hc + c²`, `M ≥ 1`, `e ≥ 1`, and
(i) if `d = 1`, then `M Q ≥ (M - 1) Q'`; (ii) `e Q' ≥ (e + d) Q`;
(iii) if `d ≥ 2`, then `e c (3H + c) ≥ 3 (d - 1) H²`; (iv) `(e + c - 1) c (3H + 2c) ≤ 3 (H + c)²`.

(That `b + d` is the next bid used, and `c ≥ 1`, follow from the two blocks being adjacent
nonempty intervals.) -/
theorem four (hβ : IsSymEq β) {b d L H c : ℕ} (hblock : IsBlock β b L H) (hHx : H ≤ x)
    (hd : 1 ≤ d) (hblock' : IsBlock β (b + d) H (H + c)) (M e : ℤ) (hM : M = H - 1 - b)
    (he : e = H - (b + d)) :
    Q β (b + d) = 3 * H ^ 2 + 3 * H * c + c ^ 2 ∧ 1 ≤ M ∧ 1 ≤ e ∧
      (d = 1 → M * Q β b ≥ (M - 1) * Q β (b + d)) ∧
      e * Q β (b + d) ≥ (e + d) * Q β b ∧
      (2 ≤ d → e * c * (3 * H + c) ≥ 3 * (d - 1) * H ^ 2) ∧
      (e + c - 1) * c * (3 * H + 2 * c) ≤ 3 * (H + c) ^ 2 := by
  have hU := (isSymEq_iff β).mp hβ
  have hmono := basic_d hβ
  have h0 := basic_a hβ
  obtain ⟨hbL, hbH⟩ := block_counts hmono hblock
  obtain ⟨hb'L, hb'H⟩ := block_counts hmono hblock'
  obtain ⟨hLH, hH1, hiff⟩ := hblock
  obtain ⟨hc, hHc, hiff'⟩ := hblock'
  have hQ' : Q β (b + d) = 3 * H ^ 2 + 3 * H * c + c ^ 2 := by
    unfold Q
    rw [hb'L, hb'H]
    ring
  have hQ'z : (Q β (b + d) : ℤ) = 3 * H ^ 2 + 3 * H * c + c ^ 2 := by exact_mod_cast hQ'
  set vH : Fin (x + 1) := ⟨H, by omega⟩ with hvH
  set vH1 : Fin (x + 1) := ⟨H - 1, by omega⟩ with hvH1
  have hβH : (β vH : ℕ) = b + d := (hiff' vH).mpr ⟨by simp [vH], by simp [vH]; omega⟩
  have hβH1 : (β vH1 : ℕ) = b := (hiff vH1).mpr ⟨by simp [vH1]; omega, by simp [vH1]; omega⟩
  -- `H ≥ 2`: the block of the bid `0` is `{0, 1}`
  have hH2 : 2 ≤ H := by
    by_contra hlt
    push Not at hlt
    have h1 : vH1 = 0 := Fin.ext (by rw [Fin.val_zero]; simp [vH1]; omega)
    rw [h1, h0] at hβH1
    have := basic_b hβ vH (by simp [vH]; omega)
    rw [hβH] at this
    simp [vH] at this
    omega
  have hbH1 : b ≤ H - 2 := by
    have := basic_b hβ vH1 (by simp [vH1]; omega)
    rw [hβH1] at this
    simp [vH1] at this
    omega
  have hbdH : b + d ≤ H - 1 := by
    have := basic_b hβ vH (by simp [vH]; omega)
    rw [hβH] at this
    simpa [vH] using this
  have hM1 : 1 ≤ M := by
    rw [hM]
    omega
  have he1 : 1 ≤ e := by
    rw [he]
    omega
  refine ⟨hQ', hM1, he1, ?_, ?_, ?_, ?_⟩
  · -- (i): the value `H - 1` does not gain by bidding `b + 1 = b'`
    intro hd1
    have := hU vH1 (β vH)
    simp only [U] at this
    rw [hβH, hβH1] at this
    have hv : ((vH1 : ℕ) : ℤ) = (H : ℤ) - 1 := by simp [vH1]; omega
    rw [hv] at this
    subst hd1
    rw [hM]
    push_cast at this ⊢
    linarith
  · -- (ii): the value `H` does not gain by bidding `b`
    have := hU vH (β vH1)
    simp only [U] at this
    rw [hβH, hβH1] at this
    have hv : ((vH : ℕ) : ℤ) = (H : ℤ) := by simp [vH]
    rw [hv] at this
    rw [he]
    push_cast at this ⊢
    linarith
  · -- (iii): no value bids `b + 1`, and the value `H` does not gain by bidding it
    intro hd2
    have hb1x : b + 1 < x + 1 := by omega
    have hL1 : below β (b + 1) = H := by rw [← atMost_eq_below_succ, hbH]
    have hH1' : atMost β (b + 1) = H := by
      apply le_antisymm
      · have h3 : ¬ (β vH : ℕ) ≤ b + 1 := by omega
        rw [le_iff_lt_atMost hmono] at h3
        simp [vH] at h3
        omega
      · rw [← hbH]
        exact atMost_mono β (by omega)
    have hQ1 : (Q β (b + 1) : ℤ) = 3 * (H : ℤ) ^ 2 := by
      unfold Q
      rw [hL1, hH1']
      push_cast
      ring
    have := hU vH ⟨b + 1, hb1x⟩
    simp only [U] at this
    rw [hβH] at this
    have hv : ((vH : ℕ) : ℤ) = (H : ℤ) := by simp [vH]
    rw [hv, hQ'z] at this
    rw [hQ1] at this
    rw [he]
    push_cast at this ⊢
    nlinarith
  · -- (iv): the value `H + c - 1` does not gain by bidding `b' + 1`
    set w : Fin (x + 1) := ⟨H + c - 1, by omega⟩ with hw
    have hβw : (β w : ℕ) = b + d := (hiff' w).mpr ⟨by simp [w]; omega, by simp [w]; omega⟩
    have hbx : b + d + 1 < x + 1 := by omega
    have hL2 : below β (b + d + 1) = H + c := by rw [← atMost_eq_below_succ, hb'H]
    have hQ2 : 3 * ((H : ℤ) + c) ^ 2 ≤ (Q β (b + d + 1) : ℤ) := by
      have := Q_ge β (b + d + 1)
      rw [hL2] at this
      exact_mod_cast this
    have := hU w ⟨b + d + 1, hbx⟩
    simp only [U] at this
    rw [hβw] at this
    have hv : ((w : ℕ) : ℤ) = (H : ℤ) + c - 1 := by simp [w]; omega
    rw [hv, hQ'z] at this
    rw [he]
    push_cast at this ⊢
    have hm : (0 : ℤ) ≤ (H : ℤ) + c - 1 - (b + d + 1) := by omega
    nlinarith [mul_le_mul_of_nonneg_left hQ2 hm]

/-- **Lemma 6** (`fp:lem:jump`): in the situation of Lemma 5, if `d ≥ 2` then `c ≤ 2` and
`e (6H + 4) ≥ 3H²`. -/
theorem jump (hβ : IsSymEq β) {b d L H c : ℕ} (hblock : IsBlock β b L H) (hHx : H ≤ x)
    (hd : 2 ≤ d) (hblock' : IsBlock β (b + d) H (H + c)) (e : ℤ) (he : e = H - (b + d)) :
    c ≤ 2 ∧ e * (6 * H + 4) ≥ 3 * H ^ 2 := by
  obtain ⟨-, -, he1, -, -, hiii, hiv⟩ :=
    four hβ hblock hHx (by omega) hblock' (H - 1 - b) e rfl he
  have hc1 : 1 ≤ c := by have := hblock'.1; omega
  have hiii' := hiii hd
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hH0 : (0 : ℤ) ≤ H := by positivity
  have h1 : e * c * (3 * H + c) ≥ 3 * H ^ 2 := by nlinarith
  have hc2 : c ≤ 2 := by
    by_contra hc3
    push Not at hc3
    have hc3' : (3 : ℤ) ≤ c := by exact_mod_cast hc3
    have h2 : e * c * (3 * H + 2 * c) ≥ 3 * H ^ 2 := by nlinarith
    have h3 : ((c : ℤ) - 1) * c * (3 * H + 2 * c) ≤ 6 * H * c + 3 * c ^ 2 := by nlinarith
    have hcpos : (0 : ℤ) < c := by omega
    have h4 : ((c : ℤ) - 1) * (3 * H + 2 * c) ≤ 6 * H + 3 * c := by
      have : (c : ℤ) * (((c : ℤ) - 1) * (3 * H + 2 * c)) ≤ c * (6 * H + 3 * c) := by nlinarith
      exact le_of_mul_le_mul_left this hcpos
    nlinarith
  refine ⟨hc2, ?_⟩
  have h5 : (c : ℤ) * (3 * H + c) ≤ 6 * H + 4 := by
    interval_cases c <;> push_cast <;> nlinarith
  nlinarith

end four

/-! ### Lemma 7 -/

section pattern

variable {β : Fin (x + 1) → Fin (x + 1)}

/-- **Lemma 7 (a)** (`fp:lem:pattern`): if the block of the bid `2k + 1` is `{3k + 2}` and
`x ≥ 3k + 3`, then `x ≥ 3k + 4`, the next bid used is `2k + 2`, and its block is
`{3k + 3, 3k + 4}`. -/
theorem pattern_a (hβ : IsSymEq β) (k : ℕ)
    (hblock : IsBlock β (2 * k + 1) (3 * k + 2) (3 * k + 3)) (hx : 3 * k + 3 ≤ x) :
    3 * k + 4 ≤ x ∧ IsBlock β (2 * k + 2) (3 * k + 3) (3 * k + 5) := by
  have hmono := basic_d hβ
  obtain ⟨d, c, hd, hblock'⟩ := next_block hβ hblock hx
  obtain ⟨hbL, hbH⟩ := block_counts hmono hblock
  have hQ : (Q β (2 * k + 1) : ℤ) = 27 * k ^ 2 + 45 * k + 19 := by
    unfold Q
    rw [hbL, hbH]
    push_cast
    ring
  have hd1 : d = 1 := by
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    obtain ⟨-, hj⟩ := jump hβ hblock hx hd2 hblock' _ rfl
    obtain ⟨-, -, he1, -⟩ := four hβ hblock hx hd hblock' _ _ rfl rfl
    have hk : (((3 * k + 3 : ℕ) : ℤ) - ((2 * k + 1 + d : ℕ) : ℤ)) ≤ k := by push_cast; omega
    have h6 : (0 : ℤ) ≤ 6 * ((3 * k + 3 : ℕ) : ℤ) + 4 := by positivity
    have := mul_le_mul_of_nonneg_right hk h6
    push_cast at this hj
    nlinarith
  subst hd1
  obtain ⟨hQ', -, -, -, hii, -, hiv⟩ := four hβ hblock hx hd hblock' _ _ rfl rfl
  have hc1 : 1 ≤ c := by have := hblock'.1; omega
  have hc2 : 2 ≤ c := by
    by_contra hc
    have hc1' : c = 1 := by omega
    subst hc1'
    rw [hQ, hQ'] at hii
    push_cast at hii
    nlinarith
  have hc3 : c ≤ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 3 := ⟨c - 3, by omega⟩
    push_cast at hiv
    have key : ((3 * k + 3 : ℤ) - (2 * k + 1 + 1) + (t + 3) - 1) * (t + 3) *
        (3 * (3 * k + 3) + 2 * (t + 3)) - 3 * ((3 * k + 3) + (t + 3)) ^ 2 =
        27 + 18 * k + 72 * t + 57 * k * t + 9 * k ^ 2 * t + 24 * t ^ 2 + 11 * k * t ^ 2 +
          2 * t ^ 3 := by ring
    have hpos : (0 : ℤ) < 27 + 18 * k + 72 * t + 57 * k * t + 9 * k ^ 2 * t + 24 * t ^ 2 +
        11 * k * t ^ 2 + 2 * t ^ 3 := by positivity
    nlinarith
  have hc : c = 2 := by omega
  subst hc
  have hle := hblock'.2.1
  refine ⟨by omega, ?_⟩
  have e1 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have e2 : 3 * k + 3 + 2 = 3 * k + 5 := by ring
  rw [e1, e2] at hblock'
  exact hblock'

/-- **Lemma 7 (b)** (`fp:lem:pattern`): if `k ≥ 1`, the block of the bid `2k` is `{3k, 3k + 1}` and
`x ≥ 3k + 2`, then the next bid used is `2k + 1`, and its block is `{3k + 2}`. -/
theorem pattern_b (hβ : IsSymEq β) (k : ℕ) (hk : 1 ≤ k)
    (hblock : IsBlock β (2 * k) (3 * k) (3 * k + 2)) (hx : 3 * k + 2 ≤ x) :
    IsBlock β (2 * k + 1) (3 * k + 2) (3 * k + 3) := by
  have hmono := basic_d hβ
  obtain ⟨d, c, hd, hblock'⟩ := next_block hβ hblock hx
  obtain ⟨hbL, hbH⟩ := block_counts hmono hblock
  have hQ : (Q β (2 * k) : ℤ) = 27 * k ^ 2 + 18 * k + 4 := by
    unfold Q
    rw [hbL, hbH]
    push_cast
    ring
  have hd1 : d = 1 := by
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    obtain ⟨-, hj⟩ := jump hβ hblock hx hd2 hblock' _ rfl
    have hk' : (((3 * k + 2 : ℕ) : ℤ) - ((2 * k + d : ℕ) : ℤ)) ≤ k := by push_cast; omega
    have h6 : (0 : ℤ) ≤ 6 * ((3 * k + 2 : ℕ) : ℤ) + 4 := by positivity
    have := mul_le_mul_of_nonneg_right hk' h6
    push_cast at this hj
    nlinarith
  subst hd1
  obtain ⟨hQ', -, -, hi, -, -, -⟩ := four hβ hblock hx hd hblock' _ _ rfl rfl
  have hi' := hi rfl
  have hc1 : 1 ≤ c := by have := hblock'.1; omega
  have hc : c = 1 := by
    by_contra hc
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 2 := ⟨c - 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    rw [hQ, hQ'] at hi'
    push_cast at hi'
    have key : ((s : ℤ) + 1) * (3 * (3 * (s + 1) + 2) ^ 2 + 3 * (3 * (s + 1) + 2) * (t + 2) +
        (t + 2) ^ 2) - ((s : ℤ) + 1 + 1) * (27 * (s + 1) ^ 2 + 18 * (s + 1) + 4) =
        11 + 24 * s + 9 * s ^ 2 + (19 + 28 * s + 9 * s ^ 2) * t + (1 + s) * t ^ 2 := by ring
    have hpos : (0 : ℤ) < 11 + 24 * s + 9 * s ^ 2 + (19 + 28 * s + 9 * s ^ 2) * t +
        (1 + s) * t ^ 2 := by positivity
    nlinarith
  subst hc
  have e1 : 3 * k + 2 + 1 = 3 * k + 3 := by ring
  rw [e1] at hblock'
  exact hblock'

/-- **Lemma 7 (c)** (`fp:lem:pattern`): if `x ≥ 2`, the next bid used after `0` is `1`, and its
block is `{2}` or `{2, 3}`; it is `{2, 3}` only if `x = 3`. -/
theorem pattern_c (hβ : IsSymEq β) (hx : 2 ≤ x) :
    (IsBlock β 1 2 3 ∨ IsBlock β 1 2 4) ∧ (IsBlock β 1 2 4 → x = 3) := by
  have hmono := basic_d hβ
  have hb0 := block_zero hβ (by omega)
  obtain ⟨d, c, hd, hblock'⟩ := next_block hβ hb0 hx
  obtain ⟨-, -, he1, -, -, -, hiv⟩ := four hβ hb0 hx hd hblock' _ _ rfl rfl
  have hd1 : d = 1 := by push_cast at he1; omega
  subst hd1
  have hc1 : 1 ≤ c := by have := hblock'.1; omega
  have hc2 : c ≤ 2 := by
    by_contra hc
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 3 := ⟨c - 3, by omega⟩
    push_cast at hiv
    have key : ((2 : ℤ) - (0 + 1) + (t + 3) - 1) * (t + 3) * (3 * 2 + 2 * (t + 3)) -
        3 * (2 + (t + 3)) ^ 2 = 33 + 60 * t + 21 * t ^ 2 + 2 * t ^ 3 := by ring
    have hpos : (0 : ℤ) < 33 + 60 * t + 21 * t ^ 2 + 2 * t ^ 3 := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · interval_cases c
    · left
      simpa using hblock'
    · right
      simpa using hblock'
  · intro h
    have hx3 : 3 ≤ x := by have := h.2.1; omega
    by_contra hx4
    have hx4' : 4 ≤ x := by omega
    obtain ⟨hbL, hbH⟩ := block_counts hmono h
    have hQ : (Q β 1 : ℤ) = 28 := by
      unfold Q
      rw [hbL, hbH]
      norm_num
    obtain ⟨d', c', hd', hblock''⟩ := next_block hβ h hx4'
    obtain ⟨hQ', -, he1', hi, -, -, -⟩ := four hβ h hx4' hd' hblock'' _ _ rfl rfl
    have hc1' : 1 ≤ c' := by have := hblock''.1; omega
    have hd2 : d' ≤ 2 := by push_cast at he1'; omega
    rcases (show d' = 1 ∨ d' = 2 by omega) with hd1 | hd2
    · subst hd1
      have := hi rfl
      rw [hQ, hQ'] at this
      push_cast at this
      have hc1'' : (1 : ℤ) ≤ c' := by exact_mod_cast hc1'
      nlinarith
    · subst hd2
      obtain ⟨-, hj⟩ := jump hβ h hx4' le_rfl hblock'' _ rfl
      norm_num at hj

end pattern

/-! ### The symmetric pure equilibria (the "only if" part of Theorem 2) -/

/-- Every symmetric pure equilibrium is one of those of Theorem 2: either `x = 0`; or `x = 3` and
`β = (0, 0, 1, 1)`; or `x` is not a multiple of `3` and `β(v) = ⌊2v/3⌋`. -/
theorem classify {β : Fin (x + 1) → Fin (x + 1)} (hβ : IsSymEq β) :
    x = 0 ∨ (x = 3 ∧ ∀ u : Fin (x + 1), (β u : ℕ) = if (u : ℕ) ≤ 1 then 0 else 1) ∨
      (¬ 3 ∣ x ∧ ∀ u : Fin (x + 1), (β u : ℕ) = 2 * (u : ℕ) / 3) := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · rcases Nat.lt_or_ge x 1 with hx1 | hx1
    · left
      omega
    · right; right
      refine ⟨by omega, fun u => ?_⟩
      have hb := block_zero hβ hx1
      have : (β u : ℕ) = 0 := (hb.2.2 u).mpr ⟨Nat.zero_le _, by have := u.isLt; omega⟩
      rw [this]
      have := u.isLt
      omega
  · obtain ⟨h1, h2⟩ := pattern_c hβ hx
    have hb0 := block_zero hβ (by omega)
    rcases h1 with h1 | h1
    · right; right
      have claim : ∀ k : ℕ, 3 * k + 2 ≤ x →
          IsBlock β (2 * k + 1) (3 * k + 2) (3 * k + 3) ∧
            ∀ u : Fin (x + 1), (u : ℕ) ≤ 3 * k + 2 → (β u : ℕ) = 2 * (u : ℕ) / 3 := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨by simpa using h1, fun u hu => ?_⟩
          rcases Nat.lt_or_ge (u : ℕ) 2 with hu2 | hu2
          · rw [(hb0.2.2 u).mpr ⟨Nat.zero_le _, hu2⟩]
            omega
          · rw [(h1.2.2 u).mpr ⟨by omega, by omega⟩]
            omega
        | succ k ih =>
          intro hk
          obtain ⟨hbk, hvals⟩ := ih (by omega)
          obtain ⟨-, hb2⟩ := pattern_a hβ k hbk (by omega)
          have hb2' : IsBlock β (2 * (k + 1)) (3 * (k + 1)) (3 * (k + 1) + 2) := by
            have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
            have e2 : 3 * (k + 1) = 3 * k + 3 := by ring
            have e3 : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
            rw [e3, e1, e2]
            exact hb2
          have hb3 := pattern_b hβ (k + 1) (by omega) hb2' hk
          refine ⟨hb3, fun u hu => ?_⟩
          rcases Nat.lt_or_ge (u : ℕ) (3 * k + 3) with hu1 | hu1
          · exact hvals u (by omega)
          · rcases Nat.lt_or_ge (u : ℕ) (3 * k + 5) with hu2 | hu2
            · rw [(hb2.2.2 u).mpr ⟨hu1, hu2⟩]
              omega
            · rw [(hb3.2.2 u).mpr ⟨by omega, by omega⟩]
              omega
      set k := (x - 2) / 3 with hk_def
      have hk : 3 * k + 2 ≤ x := by omega
      obtain ⟨hbk, hvals⟩ := claim k hk
      have hcases : x = 3 * k + 2 ∨ x = 3 * k + 3 ∨ x = 3 * k + 4 := by omega
      rcases hcases with hxk | hxk | hxk
      · exact ⟨by omega, fun u => hvals u (by have := u.isLt; omega)⟩
      · exfalso
        have := (pattern_a hβ k hbk (by omega)).1
        omega
      · obtain ⟨-, hb2⟩ := pattern_a hβ k hbk (by omega)
        refine ⟨by omega, fun u => ?_⟩
        rcases Nat.lt_or_ge (u : ℕ) (3 * k + 3) with hu1 | hu1
        · exact hvals u (by omega)
        · rw [(hb2.2.2 u).mpr ⟨hu1, by have := u.isLt; omega⟩]
          omega
    · have hx3 := h2 h1
      right; left
      refine ⟨hx3, fun u => ?_⟩
      rcases Nat.lt_or_ge (u : ℕ) 2 with hu2 | hu2
      · rw [(hb0.2.2 u).mpr ⟨Nat.zero_le _, hu2⟩]
        split_ifs <;> omega
      · rw [(h1.2.2 u).mpr ⟨hu2, by have := u.isLt; omega⟩]
        split_ifs <;> omega

end Auctions.FirstPriceBlocks
