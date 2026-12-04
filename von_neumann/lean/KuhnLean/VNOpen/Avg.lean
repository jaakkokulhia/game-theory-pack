import KuhnLean.VNOpen.AvgA

/-!
# The averaged strategy: the least of its largest losses

The corollary to the theorem of `AvgA.lean`, in the chapter "The averaged strategy" of the paper
*Solutions to twenty-eight problems on von Neumann poker*. Throughout `a > b > 0`, the number of
hands is `S ≥ 1`, and `avgLoss a b S k` is the largest loss `ℓ(k)` of the averaged strategy with cut
`k`, `0 ≤ k ≤ S`.

* `avgKappa a b S` is `κ = (a - b) S / a`, `avgFrac a b S` is its fractional part `f`,
  `avgMinLoss a b S` is the least of the `ℓ(k)`, `0 ≤ k ≤ S`, and `avgPhi a b f` is `Φ(f)`.
* `cor_avg_a`: **Corollary oq:cor:avg (a).** The cuts with `ℓ(k) = 0`, the good averaged strategies
  and, for rational `a / b`, the numbers of hands for which there are some.
* `cor_avg_b`: **Corollary oq:cor:avg (b).** The least of the `ℓ(k)` is attained at `⌊κ⌋` or `⌈κ⌉`,
  and the formulas for `ℓ` there. `avgMinLoss_eq`: the least of the `ℓ(k)` is the smaller one.
* `cor_avg_c`: **Corollary oq:cor:avg (c), the bound** `|S min_k ℓ(k) - Φ(f)| ≤ a² / ((a + b) S)`.
* `cor_avg_c_rat`: **Corollary oq:cor:avg (c), rational `a / b`.**
* `cor_avg_c_irr`: **Corollary oq:cor:avg (c), irrational `a / b`.** The lower and the upper limit
  of `S min_k ℓ(k)`. `cor_avg_c_irr_eps` says the same without `liminf` and `limsup`, and
  `avgMinLoss_bounds` that the sequence is bounded.
* `frequently_avgFrac`: for irrational `a / b` the fractional part `f` lies in every given interval
  for infinitely many `S`. `avgPhi_max`: the greatest value of `Φ`.
-/

open Finset Filter Topology

noncomputable section

namespace VNOpen.Sim

/-- `κ = (a - b) S / a`. -/
def avgKappa (a b : ℝ) (S : ℕ) : ℝ := (a - b) * S / a

/-- `f = κ - ⌊κ⌋`, the fractional part of `κ`. -/
def avgFrac (a b : ℝ) (S : ℕ) : ℝ := Int.fract (avgKappa a b S)

/-- `min_k ℓ(k)`, the least of the `ℓ(k)`, `0 ≤ k ≤ S`. -/
def avgMinLoss (a b : ℝ) (S : ℕ) : ℝ := (range (S + 1)).inf' ⟨0, by simp⟩ (avgLoss a b S)

/-- `Φ(f) = (a - b) / (a + b) · min (b f, a (1 - f))`. -/
def avgPhi (a b f : ℝ) : ℝ := (a - b) / (a + b) * min (b * f) (a * (1 - f))

namespace AvgAux

variable {a b : ℝ} {S k : ℕ}

/-! ## The loss in terms of `κ` -/

lemma kappa_pos (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) : 0 < avgKappa a b S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  exact div_pos (mul_pos (by linarith) hS') (by linarith)

lemma kappa_lt (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) : avgKappa a b S < S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold avgKappa
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

lemma mul_kappa (ha : a ≠ 0) : a * avgKappa a b S = (a - b) * S := by
  unfold avgKappa
  field_simp

lemma avgD_eq (ha : a ≠ 0) : avgD a b S k = a * (k - avgKappa a b S) := by
  unfold avgD
  linear_combination (mul_kappa (b := b) (S := S) ha)

lemma loss_of_ge (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) (h : avgKappa a b S ≤ k) :
    (a + b) * (S : ℝ) ^ 2 * avgLoss a b S k = a ^ 2 * k * (k - avgKappa a b S) := by
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hD := avgD_eq (a := a) (b := b) (S := S) (k := k) (by linarith)
  have h0 : 0 ≤ avgD a b S k := by
    rw [hD]; exact mul_nonneg (by linarith) (by linarith)
  rw [(thm_avg hb hab hS hk).2.1 h0, mul_div_cancel₀ _ (by positivity), hD]
  ring

lemma loss_of_lt (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) (h : k < avgKappa a b S) :
    (a + b) * (S : ℝ) ^ 2 * avgLoss a b S k = a * b * (k * (avgKappa a b S - k)) +
      a * (a + b) * (avgJ a b S k * (avgKappa a b S - k - avgJ a b S k)) := by
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hD := avgD_eq (a := a) (b := b) (S := S) (k := k) (by linarith)
  have h0 : avgD a b S k < 0 := by
    rw [hD]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [(thm_avg hb hab hS hk).2.2 h0, mul_div_cancel₀ _ (by positivity), hD]
  ring

/-- If `J ≥ 1`, then `2 J - 1 < κ - k`. -/
lemma J_pos (ha : 0 < a) (h : 1 ≤ avgJ a b S k) :
    2 * (avgJ a b S k : ℝ) - 1 < avgKappa a b S - k := by
  have hm : avgJ a b S k ∈ (Icc 1 (S - k)).filter fun j : ℕ => a * (2 * j - 1) < -avgD a b S k := by
    rw [filter_eq ha]
    exact mem_Icc.2 ⟨h, le_rfl⟩
  have h1 := (mem_filter.1 hm).2
  rw [avgD_eq ha.ne'] at h1
  refine lt_of_mul_lt_mul_left ?_ ha.le
  linarith

/-- If `J = 0` and `k < S`, then `κ - k ≤ 1`. -/
lemma J_zero (ha : 0 < a) (hk : k < S) (h : avgJ a b S k = 0) : avgKappa a b S - k ≤ 1 := by
  unfold avgJ at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  have h1 := h (mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 (S - k))
  rw [not_lt, avgD_eq ha.ne'] at h1
  refine le_of_mul_le_mul_left ?_ ha
  push_cast at h1
  linarith

/-- `J (κ - k - J)` is not negative, as a sum of `J` numbers that are not negative. -/
lemma J_mul_nonneg (ha : 0 < a) :
    0 ≤ (avgJ a b S k : ℝ) * (avgKappa a b S - k - avgJ a b S k) := by
  rcases Nat.eq_zero_or_pos (avgJ a b S k) with h | h
  · rw [h]; simp
  · have h1 := J_pos (b := b) (S := S) (k := k) ha h
    have h2 : (1 : ℝ) ≤ avgJ a b S k := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- The first statement of the corollary. -/
lemma avgLoss_eq_zero_iff (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) :
    avgLoss a b S k = 0 ↔ (k : ℝ) = avgKappa a b S ∨ (k = 0 ∧ avgKappa a b S ≤ 1) := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hκ := kappa_pos hb hab hS
  have hN : (a + b) * (S : ℝ) ^ 2 ≠ 0 := by positivity
  have key : avgLoss a b S k = 0 ↔ (a + b) * (S : ℝ) ^ 2 * avgLoss a b S k = 0 := by
    simp [hN]
  rw [key]
  rcases le_or_gt (avgKappa a b S) k with h | h
  · rw [loss_of_ge hb hab hS hk h]
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : k ≠ 0 := by rintro rfl; simp at hk0
    constructor
    · intro h0
      left
      have := (mul_eq_zero.1 h0).resolve_left (by positivity)
      linarith
    · rintro (h0 | ⟨h0, -⟩)
      · rw [h0]; ring
      · exact absurd h0 hk1
  · rw [loss_of_lt hb hab hS hk h]
    have h1 : 0 ≤ a * b * (k * (avgKappa a b S - k)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    constructor
    · intro h0
      right
      rcases Nat.eq_zero_or_pos (avgJ a b S k) with hJ | hJ
      · rw [hJ] at h0
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h0
        have h2 : (k : ℝ) = 0 := by
          rcases mul_eq_zero.1 h0 with h3 | h3
          · exact absurd h3 (by positivity)
          · rcases mul_eq_zero.1 h3 with h4 | h4
            · exact h4
            · linarith
        have h3 : k = 0 := by exact_mod_cast h2
        refine ⟨h3, ?_⟩
        have := J_zero ha (by omega : k < S) hJ
        rw [h2] at this
        linarith
      · exfalso
        have h2 := J_pos (b := b) (S := S) (k := k) ha hJ
        have h3 : (1 : ℝ) ≤ avgJ a b S k := by exact_mod_cast hJ
        have : 0 < a * (a + b) * (avgJ a b S k * (avgKappa a b S - k - avgJ a b S k)) :=
          mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
        linarith
    · rintro (h0 | ⟨h0, h2⟩)
      · exact absurd h0 h.ne
      · have hJ : avgJ a b S k = 0 := by
          by_contra hne
          have h3 := J_pos (b := b) (S := S) (k := k) ha (Nat.one_le_iff_ne_zero.2 hne)
          have h4 : (1 : ℝ) ≤ avgJ a b S k := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
          have h5 : (0 : ℝ) ≤ k := by positivity
          linarith
        rw [hJ, h0]
        simp

/-! ## Rational `a / b` -/

/-- If `a / b = p / q`, then `p κ = (p - q) S`. -/
lemma mul_kappa_rat (hb : 0 < b) (hab : b < a) {p q : ℕ} (h : a / b = p / q) :
    (p : ℝ) * avgKappa a b S = ((p : ℝ) - q) * S ∧ 0 < p ∧ q < p := by
  have ha : 0 < a := by linarith
  have hpos : (0 : ℝ) < p / q := h ▸ div_pos ha hb
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact h0
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact h0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_eq_div_iff hb.ne' hq'.ne'] at h
  refine ⟨?_, hp, ?_⟩
  · refine mul_left_cancel₀ ha.ne' ?_
    linear_combination (p : ℝ) * mul_kappa (b := b) (S := S) ha.ne' + (S : ℝ) * h
  · have : (q : ℝ) < p := by
      refine lt_of_mul_lt_mul_left (a := b) ?_ hb.le
      nlinarith
    exact_mod_cast this

/-- If `a / b = p / q` in lowest terms, `κ` is a whole number if and only if `p` divides `S`. -/
lemma whole_iff (hb : 0 < b) (hab : b < a) {p q : ℕ} (hpq : p.Coprime q) (h : a / b = p / q) :
    (∃ m : ℕ, (m : ℝ) = avgKappa a b S) ↔ p ∣ S := by
  obtain ⟨e, hp, hqp⟩ := mul_kappa_rat (S := S) hb hab h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rintro ⟨m, hm⟩
    rw [← hm] at e
    have e2 : p * m + q * S = p * S := by
      have : ((p * m + q * S : ℕ) : ℝ) = ((p * S : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have h1 : p ∣ q * S := (Nat.dvd_add_right (Dvd.intro m rfl)).1 (e2 ▸ Dvd.intro S rfl)
    exact hpq.dvd_of_dvd_mul_left h1
  · rintro ⟨t, rfl⟩
    refine ⟨(p - q) * t, ?_⟩
    refine mul_left_cancel₀ hp'.ne' ?_
    rw [e]
    push_cast [Nat.cast_sub hqp.le]
    ring

lemma frac_eq_zero_iff (hb : 0 < b) (hab : b < a) :
    avgFrac a b S = 0 ↔ ∃ m : ℕ, (m : ℝ) = avgKappa a b S := by
  have h0 : 0 ≤ avgKappa a b S :=
    div_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  unfold avgFrac
  constructor
  · intro h
    refine ⟨⌊avgKappa a b S⌋₊, ?_⟩
    rw [natCast_floor_eq_intCast_floor h0]
    have := Int.self_sub_floor (avgKappa a b S)
    linarith
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact Int.fract_natCast m

/-! ## The cuts next to `κ` -/

lemma frac_nonneg : 0 ≤ avgFrac a b S := Int.fract_nonneg _

lemma frac_lt_one : avgFrac a b S < 1 := Int.fract_lt_one _

lemma floor_eq (hκ : 0 ≤ avgKappa a b S) :
    (⌊avgKappa a b S⌋₊ : ℝ) = avgKappa a b S - avgFrac a b S := by
  rw [natCast_floor_eq_intCast_floor hκ]
  have := Int.self_sub_floor (avgKappa a b S)
  unfold avgFrac
  linarith

lemma ceil_eq (hκ : 0 ≤ avgKappa a b S) (hf : 0 < avgFrac a b S) :
    (⌈avgKappa a b S⌉₊ : ℝ) = avgKappa a b S + (1 - avgFrac a b S) := by
  have h1 := floor_eq hκ
  have h2 := frac_lt_one (a := a) (b := b) (S := S)
  have h3 : ⌈avgKappa a b S⌉₊ = ⌊avgKappa a b S⌋₊ + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [Nat.add_sub_cancel]; linarith
    · push_cast; linarith
  rw [h3]
  push_cast
  linarith

lemma floor_le (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) : ⌊avgKappa a b S⌋₊ ≤ S :=
  Nat.floor_le_of_le (kappa_lt hb hab hS).le

lemma ceil_le (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) : ⌈avgKappa a b S⌉₊ ≤ S :=
  Nat.ceil_le.2 (kappa_lt hb hab hS).le

/-- `(a + b) S² ℓ(⌊κ⌋) = a b ⌊κ⌋ f`. -/
lemma loss_floor (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    (a + b) * (S : ℝ) ^ 2 * avgLoss a b S ⌊avgKappa a b S⌋₊ =
      a * b * (⌊avgKappa a b S⌋₊ * avgFrac a b S) := by
  have ha : 0 < a := by linarith
  have hκ := kappa_pos hb hab hS
  have hm := floor_eq hκ.le
  have h1 := frac_lt_one (a := a) (b := b) (S := S)
  have hmS := floor_le hb hab hS
  rcases (frac_nonneg (a := a) (b := b) (S := S)).eq_or_lt with hf | hf
  · rw [(avgLoss_eq_zero_iff hb hab hS hmS).2 (Or.inl (by linarith)), ← hf]
    ring
  · rw [loss_of_lt hb hab hS hmS (by linarith)]
    have hJ : avgJ a b S ⌊avgKappa a b S⌋₊ = 0 := by
      by_contra hne
      have h3 := J_pos (b := b) (S := S) ha (Nat.one_le_iff_ne_zero.2 hne)
      have h4 : (1 : ℝ) ≤ avgJ a b S ⌊avgKappa a b S⌋₊ := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      linarith
    rw [hJ, hm]
    push_cast
    ring

/-- `(a + b) S² ℓ(⌈κ⌉) = a² ⌈κ⌉ (⌈κ⌉ - κ)`. -/
lemma loss_ceil (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    (a + b) * (S : ℝ) ^ 2 * avgLoss a b S ⌈avgKappa a b S⌉₊ =
      a ^ 2 * ⌈avgKappa a b S⌉₊ * (⌈avgKappa a b S⌉₊ - avgKappa a b S) :=
  loss_of_ge hb hab hS (ceil_le hb hab hS) (Nat.le_ceil _)

lemma le_of_mul_loss (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) {x y : ℝ}
    (h : (a + b) * (S : ℝ) ^ 2 * x ≤ (a + b) * (S : ℝ) ^ 2 * y) : x ≤ y := by
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  exact le_of_mul_le_mul_left h (by positivity)

/-- Above `κ` the least loss is at `⌈κ⌉`. -/
lemma ceil_best (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) (h : avgKappa a b S ≤ k) :
    avgLoss a b S ⌈avgKappa a b S⌉₊ ≤ avgLoss a b S k := by
  refine le_of_mul_loss hb hab hS ?_
  rw [loss_ceil hb hab hS, loss_of_ge hb hab hS hk h]
  have h1 : (⌈avgKappa a b S⌉₊ : ℝ) ≤ k := by exact_mod_cast Nat.ceil_le.2 h
  have h2 := Nat.le_ceil (avgKappa a b S)
  have h3 : (0 : ℝ) ≤ ⌈avgKappa a b S⌉₊ := Nat.cast_nonneg _
  have h4 : 0 ≤ a ^ 2 := sq_nonneg a
  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 h4) (by linarith) (by linarith)
    (mul_nonneg h4 (by linarith))

/-- Below `κ` the least loss is at `⌊κ⌋`. -/
lemma floor_best (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hk : k ≤ S) (h : k < avgKappa a b S) :
    avgLoss a b S ⌊avgKappa a b S⌋₊ ≤ avgLoss a b S k := by
  have ha : 0 < a := by linarith
  have hκ := kappa_pos hb hab hS
  have hm := floor_eq hκ.le
  have hf1 := frac_lt_one (a := a) (b := b) (S := S)
  have hf0 := frac_nonneg (a := a) (b := b) (S := S)
  have hkm : k ≤ ⌊avgKappa a b S⌋₊ := Nat.le_floor h.le
  rcases hkm.eq_or_lt with hkm | hkm
  · rw [← hkm]
  refine le_of_mul_loss hb hab hS ?_
  rw [loss_floor hb hab hS, loss_of_lt hb hab hS hk h]
  have hJ0 := J_mul_nonneg (a := a) (b := b) (S := S) (k := k) ha
  set m : ℝ := (⌊avgKappa a b S⌋₊ : ℝ) with hmdef
  set f := avgFrac a b S
  set κ := avgKappa a b S with hκdef
  set J : ℝ := (avgJ a b S k : ℝ) with hJdef
  have hkm' : (k : ℝ) + 1 ≤ m := by rw [hmdef]; exact_mod_cast hkm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hκm : κ = m + f := by linarith
  rcases Nat.eq_zero_or_pos k with hk' | hk'
  · -- the cut `0`
    have hk0' : (k : ℝ) = 0 := by rw [hk']; simp
    rw [hk0'] at hkm' hJ0 ⊢
    have h1 : κ - 1 ≤ J * (κ - 0 - J) := by
      rcases Nat.eq_zero_or_pos (avgJ a b S k) with hJ | hJ
      · have := J_zero ha (by omega : k < S) hJ
        rw [hk0'] at this
        rw [hJdef, hJ]
        push_cast
        linarith
      · have h2 := J_pos (b := b) (S := S) (k := k) ha hJ
        rw [hk0'] at h2
        have h3 : (1 : ℝ) ≤ J := by rw [hJdef]; exact_mod_cast hJ
        have h4 : J * (κ - 0 - J) - (κ - 1) = (J - 1) * (κ - J - 1) := by ring
        have h5 : 0 ≤ (J - 1) * (κ - J - 1) := by
          rcases h3.eq_or_lt with h6 | h6
          · rw [← h6]; simp
          · have h7 : (2 : ℝ) ≤ J := by
              rw [hJdef] at h6 ⊢
              exact_mod_cast (by exact_mod_cast h6 : 1 < avgJ a b S k)
            exact mul_nonneg (by linarith) (by linarith)
        linarith
    have h2 : a * (a + b) * (κ - 1) ≤ a * (a + b) * (J * (κ - 0 - J)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * (a + b) * (κ - 1) - a * b * (m * f) =
        a * (a * (m - 1 + f) + b * ((m - 1) * (1 - f))) := by rw [hκm]; ring
    have h4 : 0 ≤ a * (a * (m - 1 + f) + b * ((m - 1) * (1 - f))) := by
      refine mul_nonneg ha.le (add_nonneg (mul_nonneg ha.le (by linarith)) (mul_nonneg hb.le
        (mul_nonneg (by linarith) (by linarith))))
    linarith
  · -- the cuts `k ≥ 1`
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have h1 : (k : ℝ) * (κ - k) - m * f = (m - k) * (k - f) := by rw [hκm]; ring
    have h2 : 0 ≤ (m - k) * (k - f) := mul_nonneg (by linarith) (by linarith)
    have h3 : a * b * (m * f) ≤ a * b * (k * (κ - k)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 0 ≤ a * (a + b) * (J * (κ - k - J)) := mul_nonneg (by positivity) hJ0
    linarith

/-- The formula for `S ℓ(⌊κ⌋)`. -/
lemma S_loss_floor (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    S * avgLoss a b S ⌊avgKappa a b S⌋₊ = b * (a - b) / (a + b) * avgFrac a b S -
      a * b / ((a + b) * S) * avgFrac a b S ^ 2 := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := loss_floor hb hab hS
  rw [floor_eq (kappa_pos hb hab hS).le] at h1
  have h2 := mul_kappa (b := b) (S := S) ha.ne'
  set f := avgFrac a b S
  have h3 : (a + b) * (S : ℝ) ^ 2 * avgLoss a b S ⌊avgKappa a b S⌋₊ =
      b * (a - b) * S * f - a * b * f ^ 2 := by
    rw [h1]
    linear_combination (b * f) * h2
  field_simp
  linear_combination h3

/-- The formula for `S ℓ(⌈κ⌉)`. -/
lemma S_loss_ceil (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) (hf : 0 < avgFrac a b S) :
    S * avgLoss a b S ⌈avgKappa a b S⌉₊ = a * (a - b) / (a + b) * (1 - avgFrac a b S) +
      a ^ 2 / ((a + b) * S) * (1 - avgFrac a b S) ^ 2 := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := loss_ceil hb hab hS
  rw [ceil_eq (kappa_pos hb hab hS).le hf] at h1
  have h2 := mul_kappa (b := b) (S := S) ha.ne'
  set f := avgFrac a b S
  have h3 : (a + b) * (S : ℝ) ^ 2 * avgLoss a b S ⌈avgKappa a b S⌉₊ =
      a * (a - b) * S * (1 - f) + a ^ 2 * (1 - f) ^ 2 := by
    rw [h1]
    linear_combination (a * (1 - f)) * h2
  field_simp
  linear_combination h3

/-! ## The function `Φ` -/

lemma phi_zero (ha : 0 < a) : avgPhi a b 0 = 0 := by
  unfold avgPhi
  rw [mul_zero, sub_zero, mul_one, min_eq_left ha.le, mul_zero]

/-- `Φ(f) ≤ a b (a - b) / (a + b)²`. -/
lemma phi_le (hb : 0 < b) (hab : b < a) (f : ℝ) :
    avgPhi a b f ≤ a * b * (a - b) / (a + b) ^ 2 := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  have h1 : min (b * f) (a * (1 - f)) ≤ a * b / (a + b) := by
    rw [le_div_iff₀ hc]
    have h2 : a * min (b * f) (a * (1 - f)) ≤ a * (b * f) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    have h3 : b * min (b * f) (a * (1 - f)) ≤ b * (a * (1 - f)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
    linarith
  have h4 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) hc.le
  calc avgPhi a b f ≤ (a - b) / (a + b) * (a * b / (a + b)) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ = a * b * (a - b) / (a + b) ^ 2 := by field_simp

/-- Up to `a / (a + b)`, `Φ(f)` is `(a - b) / (a + b) · b f`. -/
lemma phi_of_le (hb : 0 < b) (hab : b < a) {f : ℝ} (hf : f ≤ a / (a + b)) :
    avgPhi a b f = b * (a - b) / (a + b) * f := by
  have hc : 0 < a + b := by linarith
  rw [le_div_iff₀ hc] at hf
  unfold avgPhi
  rw [min_eq_left (by linarith)]
  ring

/-- `Φ` vanishes in `[0, 1)` only at `0`. -/
lemma phi_eq_zero_iff (hb : 0 < b) (hab : b < a) {f : ℝ} (h0 : 0 ≤ f) (h1 : f < 1) :
    avgPhi a b f = 0 ↔ f = 0 := by
  have ha : 0 < a := by linarith
  constructor
  · intro h
    unfold avgPhi at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact absurd h2 (div_pos (by linarith) (by linarith)).ne'
    · by_contra hne
      have hf : 0 < f := lt_of_le_of_ne h0 (Ne.symm hne)
      have : 0 < min (b * f) (a * (1 - f)) :=
        lt_min (mul_pos hb hf) (mul_pos ha (by linarith))
      linarith
  · rintro rfl
    exact phi_zero ha

/-! ## Irrational `a / b` -/

/-- The fractional parts of the multiples `n α`, `n = 0, 1, 2, …`, of an irrational number `α` lie
infinitely often in every given interval. -/
lemma frequently_fract {α : ℝ} (hα : Irrational α) {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v)
    (h1 : v ≤ 1) : ∃ᶠ n : ℕ in atTop, Int.fract ((n : ℝ) * α) ∈ Set.Ioo u v := by
  have hd : DenseRange fun n : ℤ => n • (α : AddCircle (1 : ℝ)) := by
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hα
  have hm : MapClusterPt (((u + v) / 2 : ℝ) : AddCircle (1 : ℝ)) atTop
      fun n : ℕ => n • (α : AddCircle (1 : ℝ)) :=
    ((mapClusterPt_atTop_nsmul_tfae _ _).out 1 4).2 (hd _)
  have hU : ((↑) '' Set.Ioo u v : Set (AddCircle (1 : ℝ))) ∈
      𝓝 (((u + v) / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds
      ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  refine (hm.frequently hU).mono fun n hn => ?_
  obtain ⟨y, hy, hyn⟩ := hn
  rw [← AddCircle.coe_nsmul] at hyn
  have h2 := QuotientAddGroup.eq_iff_sub_mem.1 hyn
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  have h3 : Int.fract ((n : ℝ) * α) = y := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hy.1], by linarith [hy.2], -m, ?_⟩
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
    push_cast
    linarith
  rw [h3]; exact hy

/-- The lower and the upper limit of a sequence of real numbers from inequalities. -/
lemma liminf_limsup_of {u : ℕ → ℝ} {M : ℝ} (h0 : ∀ᶠ S in atTop, 0 ≤ u S)
    (h1 : ∀ ε > 0, ∃ᶠ S in atTop, u S < ε) (h2 : ∀ ε > 0, ∀ᶠ S in atTop, u S < M + ε)
    (h3 : ∀ ε > 0, ∃ᶠ S in atTop, M - ε < u S) :
    liminf u atTop = 0 ∧ limsup u atTop = M := by
  have hle : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨M + 1, by simpa using (h2 1 one_pos).mono fun _ h => h.le⟩
  have hge : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, by simpa using h0⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((h1 ε hε).mono fun _ h => h.le) hge
  · exact le_liminf_of_le hle.isCoboundedUnder_ge h0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact limsup_le_of_le hge.isCoboundedUnder_le ((h2 ε hε).mono fun _ h => h.le)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := le_limsup_of_frequently_le ((h3 ε hε).mono fun _ h => h.le) hle
    linarith

/-- The error term of the corollary tends to `0`. -/
lemma err_small (a b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ S : ℕ in atTop, a ^ 2 / ((a + b) * S) < ε := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (a ^ 2 / (a + b))).eventually_lt_const hε
  refine h.mono fun S hS => ?_
  rwa [div_div] at hS

end AvgAux

open AvgAux

variable {a b : ℝ} {S : ℕ}

/-- **Corollary oq:cor:avg (a).** Let `a > b > 0` and `S ≥ 1`. For `0 ≤ k ≤ S`, `ℓ(k) = 0` if and
only if `k = κ`, or `k = 0` and `κ ≤ 1`. If `S > a / (a - b)`, the averaged strategy with cut `k` is
good if and only if `κ` is a whole number and `k = κ`. If `a / b = p / q` in lowest terms, `κ` is a
whole number if and only if `p` divides `S`, and if moreover `S > a / (a - b)`, some averaged
strategy is good if and only if `p` divides `S`. -/
theorem cor_avg_a (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    (∀ k ≤ S, (avgLoss a b S k = 0 ↔
      (k : ℝ) = avgKappa a b S ∨ (k = 0 ∧ avgKappa a b S ≤ 1))) ∧
    (a / (a - b) < S → ∀ k ≤ S,
      (IsGood a b S (averaged a b k) ↔ (k : ℝ) = avgKappa a b S)) ∧
    (∀ p q : ℕ, p.Coprime q → a / b = p / q →
      ((∃ m : ℕ, (m : ℝ) = avgKappa a b S) ↔ p ∣ S) ∧
      (a / (a - b) < S → ((∃ k ≤ S, IsGood a b S (averaged a b k)) ↔ p ∣ S))) := by
  have ha : 0 < a := by linarith
  have h1 : ∀ k ≤ S, (avgLoss a b S k = 0 ↔
      (k : ℝ) = avgKappa a b S ∨ (k = 0 ∧ avgKappa a b S ≤ 1)) :=
    fun k hk => avgLoss_eq_zero_iff hb hab hS hk
  have hκ : a / (a - b) < S → 1 < avgKappa a b S := by
    intro h
    rw [div_lt_iff₀ (by linarith)] at h
    unfold avgKappa
    rw [lt_div_iff₀ ha]
    linarith
  have h2 : a / (a - b) < S → ∀ k ≤ S,
      (IsGood a b S (averaged a b k) ↔ (k : ℝ) = avgKappa a b S) := by
    intro h k hk
    rw [isGood_averaged_iff hb hab hS hk, h1 k hk]
    have := hκ h
    constructor
    · rintro (h3 | ⟨-, h3⟩)
      · exact h3
      · linarith
    · exact Or.inl
  refine ⟨h1, h2, fun p q hpq h => ⟨whole_iff hb hab hpq h, fun hlt => ?_⟩⟩
  rw [← whole_iff hb hab hpq h]
  constructor
  · rintro ⟨k, hk, hg⟩
    exact ⟨k, (h2 hlt k hk).1 hg⟩
  · rintro ⟨m, hm⟩
    have hmS : m ≤ S := by
      have := kappa_lt hb hab hS
      rw [← hm] at this
      exact_mod_cast this.le
    exact ⟨m, hmS, (h2 hlt m hmS).2 hm⟩

/-- **Corollary oq:cor:avg (b).** Let `a > b > 0` and `S ≥ 1`. Then `⌊κ⌋` and `⌈κ⌉` are cuts, and
the least of the `ℓ(k)`, `0 ≤ k ≤ S`, is attained at one of them. Moreover
`S ℓ(⌊κ⌋) = b (a - b) f / (a + b) - a b f² / ((a + b) S)`, and, if `f > 0`,
`S ℓ(⌈κ⌉) = a (a - b) (1 - f) / (a + b) + a² (1 - f)² / ((a + b) S)`. -/
theorem cor_avg_b (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    (⌊avgKappa a b S⌋₊ ≤ S ∧ ⌈avgKappa a b S⌉₊ ≤ S) ∧
    ((∀ k ≤ S, avgLoss a b S ⌊avgKappa a b S⌋₊ ≤ avgLoss a b S k) ∨
      (∀ k ≤ S, avgLoss a b S ⌈avgKappa a b S⌉₊ ≤ avgLoss a b S k)) ∧
    S * avgLoss a b S ⌊avgKappa a b S⌋₊ = b * (a - b) / (a + b) * avgFrac a b S -
      a * b / ((a + b) * S) * avgFrac a b S ^ 2 ∧
    (0 < avgFrac a b S →
      S * avgLoss a b S ⌈avgKappa a b S⌉₊ = a * (a - b) / (a + b) * (1 - avgFrac a b S) +
        a ^ 2 / ((a + b) * S) * (1 - avgFrac a b S) ^ 2) := by
  refine ⟨⟨floor_le hb hab hS, ceil_le hb hab hS⟩, ?_, S_loss_floor hb hab hS,
    S_loss_ceil hb hab hS⟩
  rcases le_total (avgLoss a b S ⌊avgKappa a b S⌋₊) (avgLoss a b S ⌈avgKappa a b S⌉₊) with h | h
  · left
    intro k hk
    rcases le_or_gt (avgKappa a b S) k with h1 | h1
    · exact h.trans (ceil_best hb hab hS hk h1)
    · exact floor_best hb hab hS hk h1
  · right
    intro k hk
    rcases le_or_gt (avgKappa a b S) k with h1 | h1
    · exact ceil_best hb hab hS hk h1
    · exact h.trans (floor_best hb hab hS hk h1)

/-- The least of the `ℓ(k)` is the smaller one of `ℓ(⌊κ⌋)` and `ℓ(⌈κ⌉)`. -/
theorem avgMinLoss_eq (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    avgMinLoss a b S = min (avgLoss a b S ⌊avgKappa a b S⌋₊) (avgLoss a b S ⌈avgKappa a b S⌉₊) := by
  unfold avgMinLoss
  refine le_antisymm (le_min ?_ ?_) (le_inf' _ _ fun k hk => ?_)
  · exact inf'_le _ (mem_range.2 (Nat.lt_succ_of_le (floor_le hb hab hS)))
  · exact inf'_le _ (mem_range.2 (Nat.lt_succ_of_le (ceil_le hb hab hS)))
  · have hk : k ≤ S := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rcases le_or_gt (avgKappa a b S) k with h | h
    · exact (min_le_right _ _).trans (ceil_best hb hab hS hk h)
    · exact (min_le_left _ _).trans (floor_best hb hab hS hk h)

/-- **Corollary oq:cor:avg (c), the bound.** `|S min_k ℓ(k) - Φ(f)| ≤ a² / ((a + b) S)` for all
`a > b > 0` and all `S ≥ 1`. -/
theorem cor_avg_c (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    |S * avgMinLoss a b S - avgPhi a b (avgFrac a b S)| ≤ a ^ 2 / ((a + b) * S) := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hB : 0 ≤ a ^ 2 / ((a + b) * S) := by positivity
  have hf0 := frac_nonneg (a := a) (b := b) (S := S)
  have hf1 := frac_lt_one (a := a) (b := b) (S := S)
  rw [avgMinLoss_eq hb hab hS, mul_min_of_nonneg _ _ hS'.le, S_loss_floor hb hab hS]
  rcases hf0.eq_or_lt with hf | hf
  · rw [← hf, phi_zero ha, min_eq_left]
    · simpa using hB
    · have := avgLoss_nonneg hb hab hS (ceil_le hb hab hS)
      have := mul_nonneg hS'.le this
      simpa using this
  · rw [S_loss_ceil hb hab hS hf]
    unfold avgPhi
    rw [mul_min_of_nonneg _ _ (div_nonneg (by linarith) hc.le : 0 ≤ (a - b) / (a + b))]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · have e : b * (a - b) / (a + b) * avgFrac a b S - a * b / ((a + b) * S) * avgFrac a b S ^ 2 -
          (a - b) / (a + b) * (b * avgFrac a b S) =
            -(a * b / ((a + b) * S) * avgFrac a b S ^ 2) := by ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      have h1 : avgFrac a b S ^ 2 ≤ 1 := by nlinarith
      calc a * b / ((a + b) * S) * avgFrac a b S ^ 2 ≤ a * b / ((a + b) * S) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ a ^ 2 / ((a + b) * S) := by
            rw [mul_one]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith
    · have e : a * (a - b) / (a + b) * (1 - avgFrac a b S) +
          a ^ 2 / ((a + b) * S) * (1 - avgFrac a b S) ^ 2 -
          (a - b) / (a + b) * (a * (1 - avgFrac a b S)) =
            a ^ 2 / ((a + b) * S) * (1 - avgFrac a b S) ^ 2 := by ring
      rw [e, abs_of_nonneg (by positivity)]
      have h1 : (1 - avgFrac a b S) ^ 2 ≤ 1 := by nlinarith
      calc a ^ 2 / ((a + b) * S) * (1 - avgFrac a b S) ^ 2 ≤ a ^ 2 / ((a + b) * S) * 1 :=
            mul_le_mul_of_nonneg_left h1 hB
        _ = _ := mul_one _

/-- **Corollary oq:cor:avg (c), rational `a / b`.** If `a / b = p / q` in lowest terms, `Φ(f)`
depends only on `S` modulo `p` and vanishes exactly when `p` divides `S`. -/
theorem cor_avg_c_rat (hb : 0 < b) (hab : b < a) {p q : ℕ} (hpq : p.Coprime q)
    (h : a / b = p / q) :
    (∀ S S' : ℕ, S ≡ S' [MOD p] →
      avgPhi a b (avgFrac a b S) = avgPhi a b (avgFrac a b S')) ∧
    ∀ S : ℕ, avgPhi a b (avgFrac a b S) = 0 ↔ p ∣ S := by
  refine ⟨fun S S' hSS => ?_, fun S => ?_⟩
  · have e : avgFrac a b S = avgFrac a b S' := by
      obtain ⟨e1, hp, hqp⟩ := mul_kappa_rat (S := S) hb hab h
      obtain ⟨e2, -, -⟩ := mul_kappa_rat (S := S') hb hab h
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1 hSS)
      have ht' : (S' : ℝ) - S = p * t := by exact_mod_cast ht
      unfold avgFrac
      rw [Int.fract_eq_fract]
      refine ⟨-((p : ℤ) - q) * t, ?_⟩
      refine mul_left_cancel₀ hp'.ne' ?_
      push_cast
      linear_combination e1 - e2 - ((p : ℝ) - q) * ht'
    rw [e]
  · rw [phi_eq_zero_iff hb hab frac_nonneg frac_lt_one, frac_eq_zero_iff hb hab,
      whole_iff hb hab hpq h]

/-- `Φ` has the greatest value `a b (a - b) / (a + b)²`, at `a / (a + b)`. -/
theorem avgPhi_max (hb : 0 < b) (hab : b < a) :
    avgPhi a b (a / (a + b)) = a * b * (a - b) / (a + b) ^ 2 ∧
      ∀ f, avgPhi a b f ≤ a * b * (a - b) / (a + b) ^ 2 := by
  have hc : a + b ≠ 0 := by linarith
  refine ⟨?_, phi_le hb hab⟩
  rw [phi_of_le hb hab le_rfl]
  field_simp

/-- `S min_k ℓ(k)` is bounded. -/
theorem avgMinLoss_bounds (hb : 0 < b) (hab : b < a) (hS : 1 ≤ S) :
    0 ≤ S * avgMinLoss a b S ∧
      S * avgMinLoss a b S ≤ a * b * (a - b) / (a + b) ^ 2 + a ^ 2 / ((a + b) * S) := by
  constructor
  · rw [avgMinLoss_eq hb hab hS]
    exact mul_nonneg (Nat.cast_nonneg _) (le_min (avgLoss_nonneg hb hab hS (floor_le hb hab hS))
      (avgLoss_nonneg hb hab hS (ceil_le hb hab hS)))
  · have h1 := (abs_le.1 (cor_avg_c hb hab hS)).2
    have h2 := phi_le hb hab (avgFrac a b S)
    linarith

/-- For irrational `a / b` the fractional part `f` of `κ = (a - b) S / a` lies in every given
interval for infinitely many `S`. -/
theorem frequently_avgFrac (hb : 0 < b) (hab : b < a) (h : Irrational (a / b)) {u v : ℝ}
    (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ 1) : ∃ᶠ S in atTop, avgFrac a b S ∈ Set.Ioo u v := by
  have ha : a ≠ 0 := by linarith
  have hα : Irrational ((a - b) / a) := by
    have e : (a - b) / a = ((1 : ℕ) : ℝ) - (a / b)⁻¹ := by
      rw [inv_div, Nat.cast_one]
      field_simp
    rw [e]
    exact h.inv.natCast_sub 1
  refine (frequently_fract hα h0 huv h1).mono fun S hS => ?_
  have e : avgFrac a b S = Int.fract ((S : ℝ) * ((a - b) / a)) := by
    unfold avgFrac avgKappa
    congr 1
    ring
  rw [e]
  exact hS

/-- **Corollary oq:cor:avg (c), irrational `a / b`, in inequalities.** Let `ε > 0` and
`M = a b (a - b) / (a + b)²`. The numbers `S min_k ℓ(k)` lie in `[0, M + ε)` for all large `S`,
below `ε` for infinitely many `S`, and above `M - ε` for infinitely many `S`. -/
theorem cor_avg_c_irr_eps (hb : 0 < b) (hab : b < a) (h : Irrational (a / b)) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ S : ℕ in atTop, 0 ≤ S * avgMinLoss a b S ∧
      S * avgMinLoss a b S < a * b * (a - b) / (a + b) ^ 2 + ε) ∧
    (∃ᶠ S : ℕ in atTop, S * avgMinLoss a b S < ε) ∧
    (∃ᶠ S : ℕ in atTop, a * b * (a - b) / (a + b) ^ 2 - ε < S * avgMinLoss a b S) := by
  have ha : 0 < a := by linarith
  have hc : 0 < a + b := by linarith
  set c := b * (a - b) / (a + b) with hcdef
  have hc0 : 0 < c := div_pos (mul_pos hb (by linarith)) hc
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, err_small a b hε] with S hS hS2
    obtain ⟨h1, h2⟩ := avgMinLoss_bounds hb hab hS
    exact ⟨h1, by linarith⟩
  · have hδ : 0 < min 1 (ε / c) := lt_min one_pos (div_pos hε hc0)
    have hf := frequently_avgFrac hb hab h le_rfl hδ (min_le_left _ _)
    refine (hf.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro S ⟨⟨-, h2⟩, hS⟩
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS
    have h3 : S * avgMinLoss a b S ≤ S * avgLoss a b S ⌊avgKappa a b S⌋₊ := by
      rw [avgMinLoss_eq hb hab hS]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hS'.le
    rw [S_loss_floor hb hab hS] at h3
    have h4 : 0 ≤ a * b / ((a + b) * S) * avgFrac a b S ^ 2 := by positivity
    have h5 : c * avgFrac a b S < ε := by
      have h6 := h2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hc0] at h6
      linarith
    linarith
  · have hM : a * b * (a - b) / (a + b) ^ 2 = c * (a / (a + b)) := by
      rw [hcdef]; field_simp
    have hf0 : 0 < a / (a + b) := div_pos ha hc
    have hf1 : a / (a + b) ≤ 1 := by rw [div_le_one hc]; linarith
    have hlt : max 0 (a / (a + b) - ε / 2 / c) < a / (a + b) :=
      max_lt hf0 (by linarith [div_pos (half_pos hε) hc0])
    have hf := frequently_avgFrac hb hab h (le_max_left _ _) hlt hf1
    refine (hf.and_eventually ((eventually_ge_atTop 1).and (err_small a b (half_pos hε)))).mono ?_
    rintro S ⟨⟨h1, h2⟩, hS, h3⟩
    have h4 := (abs_le.1 (cor_avg_c hb hab hS)).1
    rw [phi_of_le hb hab h2.le] at h4
    have h5 : c * (a / (a + b) - ε / 2 / c) < c * avgFrac a b S :=
      mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt h1) hc0
    have h6 : c * (a / (a + b) - ε / 2 / c) = c * (a / (a + b)) - ε / 2 := by field_simp
    rw [hM]
    linarith

/-- **Corollary oq:cor:avg (c), irrational `a / b`.** If `a / b` is irrational, `S min_k ℓ(k)` has
the lower limit `0` and the upper limit `a b (a - b) / (a + b)²` as `S → ∞`, and so does not
converge. (The sequence is bounded by `avgMinLoss_bounds`, so that `liminf` and `limsup` in the real
numbers are the lower and the upper limit.) -/
theorem cor_avg_c_irr (hb : 0 < b) (hab : b < a) (h : Irrational (a / b)) :
    liminf (fun S : ℕ => S * avgMinLoss a b S) atTop = 0 ∧
    limsup (fun S : ℕ => S * avgMinLoss a b S) atTop = a * b * (a - b) / (a + b) ^ 2 ∧
    ¬ ∃ L, Tendsto (fun S : ℕ => S * avgMinLoss a b S) atTop (𝓝 L) := by
  have ha : 0 < a := by linarith
  obtain ⟨h1, h2⟩ := liminf_limsup_of (u := fun S : ℕ => S * avgMinLoss a b S)
    (M := a * b * (a - b) / (a + b) ^ 2)
    ((cor_avg_c_irr_eps hb hab h one_pos).1.mono fun _ hS => hS.1)
    (fun ε hε => (cor_avg_c_irr_eps hb hab h hε).2.1)
    (fun ε hε => (cor_avg_c_irr_eps hb hab h hε).1.mono fun _ hS => hS.2)
    (fun ε hε => (cor_avg_c_irr_eps hb hab h hε).2.2)
  refine ⟨h1, h2, ?_⟩
  rintro ⟨L, hL⟩
  have e1 := hL.liminf_eq
  have e2 := hL.limsup_eq
  have hpos : 0 < a * b * (a - b) / (a + b) ^ 2 :=
    div_pos (mul_pos (mul_pos ha hb) (by linarith)) (by positivity)
  linarith

/-- The hypotheses of `cor_avg_c_irr` can be satisfied, for example by `a = √2` and `b = 1`. -/
example : ∃ a b : ℝ, 0 < b ∧ b < a ∧ Irrational (a / b) :=
  ⟨√2, 1, one_pos, Real.one_lt_sqrt_two, by simpa using irrational_sqrt_two⟩

/-- The hypotheses of `cor_avg_c_rat` can be satisfied, for example by `a = 3`, `b = 2`, `p = 3` and
`q = 2`. -/
example : ∃ (a b : ℝ) (p q : ℕ), 0 < b ∧ b < a ∧ p.Coprime q ∧ a / b = p / q :=
  ⟨3, 2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end VNOpen.Sim
