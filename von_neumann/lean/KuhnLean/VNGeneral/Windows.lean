import KuhnLean.VNGeneral.SuitsSuff

/-!
# Decks with suits: the windows (Corollary `cor:windows`) and the period

For a rational bet `b = u/v ≥ 1`, `p₁ = VonNeumann.ratP₁ b`, `t₁ = VonNeumann.ratT₁ b` and
`L = VonNeumann.ratPeriod b = p₁ + (b+2) t₁`, as in the companion note.
-/

namespace VNGeneral.Windows

open Finset VNGeneral.Decks VNGeneral.Suits VNGeneral.SuitsSuff VonNeumann

/-! ### Positions and ranks -/

lemma rankOf_add_mul {m j a : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    rankOf m (j + m * a) = rankOf m j + a := by
  unfold rankOf
  rw [show j + m * a - 1 = (j - 1) + m * a by omega, Nat.add_mul_div_left _ _ (by omega)]
  ring

lemma rankOf_le {n m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj : j ≤ n * m) : rankOf m j ≤ n := by
  unfold rankOf
  have : (j - 1) / m < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  omega

/-- `ψ(c_j) = 2m(n - i) + m` for the rank `i` of `c_j`. -/
lemma psiC_eq {n m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj : j ≤ n * m) :
    (psiC n m j : ℚ) = 2 * m * ((n : ℚ) - rankOf m j) + m :=
  psi_suits (rankOf_le hm hj1 hj)

/-- Moving the position by `a` whole ranks in a deck larger by `ℓ ≥ a` ranks. -/
lemma psiC_shift {n m j a ℓ : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj : j ≤ n * m) (ha : a ≤ ℓ) :
    (psiC (n + ℓ) m (j + m * a) : ℚ) = psiC n m j + 2 * m * ((ℓ : ℚ) - a) := by
  have h1 : j + m * a ≤ (n + ℓ) * m := by
    have : m * a ≤ m * ℓ := Nat.mul_le_mul_left _ ha
    rw [add_mul, mul_comm ℓ m]; omega
  rw [psiC_eq hm (by omega) h1, psiC_eq hm hj1 hj, rankOf_add_mul hm hj1]
  push_cast
  ring

/-! ### Corollary `cor:windows` -/

/-- The cards of the `p'` lowest and the `t'` highest ranks. -/
def rankBlocks (n m p' t' : ℕ) : Finset Card :=
  (deck n (fun _ => m)).filter fun c => c.1 ≤ p' ∨ n - t' < c.1

lemma betSet_ranks {n m p' t' : ℕ} (hm : 1 ≤ m) (ht : t' ≤ n) :
    betSet n m (m * p') (m * t') = rankBlocks n m p' t' := by
  ext ⟨i, k⟩
  rw [betSet, mem_union, pre, suf, rankBlocks, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter]
  simp only [mem_deck, idx]
  constructor
  · rintro (⟨⟨hi, hk⟩, h⟩ | ⟨⟨hi, hk⟩, h⟩)
    · refine ⟨⟨hi, hk⟩, Or.inl ?_⟩
      by_contra hc
      have : m * p' ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · refine ⟨⟨hi, hk⟩, Or.inr ?_⟩
      by_contra hc
      have h1 := mul_pred_add (m := m) (mem_Icc.1 hi).1
      have h2 : m * i ≤ m * (n - t') := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_sub, mul_comm n m] at h
      rw [Nat.mul_sub] at h2
      omega
  · rintro ⟨⟨hi, hk⟩, h | h⟩
    · left
      refine ⟨⟨hi, hk⟩, ?_⟩
      have h1 := mul_pred_add (m := m) (mem_Icc.1 hi).1
      have h2 : m * i ≤ m * p' := Nat.mul_le_mul_left _ h
      omega
    · right
      refine ⟨⟨hi, hk⟩, ?_⟩
      have h2 : m * (n - t') ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_sub] at h2
      rw [mul_comm n m]
      omega

lemma two_le_ratT₁ {b : ℚ} (hb : 0 < b) : 2 ≤ ratT₁ b := by
  have h := ratP₁_ratT₁ hb
  have hp : (1 : ℚ) ≤ ratP₁ b := by exact_mod_cast one_le_ratP₁ hb
  have : (ratP₁ b : ℚ) < ratT₁ b := by
    by_contra hc
    push Not at hc
    nlinarith
  have : ratP₁ b < ratT₁ b := by exact_mod_cast this
  have := one_le_ratP₁ hb
  omega

/-- **Corollary `cor:windows`**, first statement: for a rational `b ≥ 1` and a whole number
`s' ≥ 1`, if `L s' - 1/2 + ((b+2)j + ρ)/(2m) ≤ n ≤ L s' + 1/2 + ((b+2)j + ρ)/(2m)` for a whole
number `j` with `|j| ≤ m`, then betting with all cards of the `p_{s'}` lowest and `t_{s'}` highest
ranks and calling with the `2m t_{s'} + j` highest cards is an equilibrium in pure strategies. -/
theorem cor_windows {n m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) {s' : ℕ}
    (hs : 1 ≤ s') {j : ℤ} (hj : |j| ≤ m)
    (h1 : ratPeriod b * s' - 1 / 2 + ((b + 2) * j + ρ) / (2 * m) ≤ n)
    (h2 : (n : ℚ) ≤ ratPeriod b * s' + 1 / 2 + ((b + 2) * j + ρ) / (2 * m)) :
    IsEquilibrium n m ρ b (ind (rankBlocks n m (s' * ratP₁ b) (s' * ratT₁ b)))
      (ind (callSet n m (2 * m * (s' * ratT₁ b) + j).toNat)) ∧ HasPureEquilibrium n m ρ b := by
  have hb0 : (0 : ℚ) < b := by linarith
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hρ0 : (0 : ℚ) ≤ ρ := Nat.cast_nonneg _
  obtain ⟨hj1, hj2⟩ := abs_le.1 hj
  set p' := s' * ratP₁ b with hp'
  set t' := s' * ratT₁ b with ht'
  have hp'1 : 1 ≤ p' := Nat.mul_le_mul hs (one_le_ratP₁ hb0)
  have ht'2 : 2 ≤ t' := by
    have := two_le_ratT₁ hb0
    calc 2 ≤ ratT₁ b := this
      _ ≤ s' * ratT₁ b := Nat.le_mul_of_pos_left _ hs
  have hpt' : (b + 2) * p' = b * t' := by
    rw [hp', ht']; push_cast; linear_combination (s' : ℚ) * ratP₁_ratT₁ hb0
  have hL : ratPeriod b * s' = p' + (b + 2) * t' := by
    rw [ratPeriod, hp', ht']; push_cast; ring
  rw [hL] at h1 h2
  have hjK : (-(m : ℚ)) ≤ j := by exact_mod_cast hj1
  have hjK' : (j : ℚ) ≤ m := by exact_mod_cast hj2
  -- multiply the window by `2m`
  have h1' : 2 * m * ((p' : ℚ) + (b + 2) * t') - m + ((b + 2) * j + ρ) ≤ 2 * m * n := by
    have e : 2 * m * (n : ℚ) - (2 * m * ((p' : ℚ) + (b + 2) * t') - m + ((b + 2) * j + ρ)) =
        (2 * m) * (n - ((p' : ℚ) + (b + 2) * t' - 1 / 2 + ((b + 2) * j + ρ) / (2 * m))) := by
      field_simp
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * m) (sub_nonneg.2 h1)]
  have h2' : 2 * m * (n : ℚ) ≤ 2 * m * ((p' : ℚ) + (b + 2) * t') + m + ((b + 2) * j + ρ) := by
    have e : 2 * m * ((p' : ℚ) + (b + 2) * t') + m + ((b + 2) * j + ρ) - 2 * m * (n : ℚ) =
        (2 * m) * ((p' : ℚ) + (b + 2) * t' + 1 / 2 + ((b + 2) * j + ρ) / (2 * m) - n) := by
      field_simp
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * m) (sub_nonneg.2 h2)]
  -- `p' + t' < n`
  have hn : p' + t' < n := by
    have ht2K : (2 : ℚ) ≤ t' := by exact_mod_cast ht'2
    have : (p' : ℚ) + t' < n := by
      have h3 : (b + 2) * (j : ℚ) ≥ -(b + 2) * m := by nlinarith
      by_contra hc
      push Not at hc
      have h4 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℚ) ≤ 2 * m)
      have h5 : 2 * m * (b + 1) * 2 ≤ 2 * m * (b + 1) * (t' : ℚ) :=
        mul_le_mul_of_nonneg_left ht2K (by positivity)
      nlinarith
    exact_mod_cast this
  -- the number of calling cards
  have hC0 : 0 ≤ 2 * (m : ℤ) * t' + j := by
    have : (m : ℤ) ≤ 2 * m * t' := by nlinarith
    omega
  set C := (2 * m * (s' * ratT₁ b) + j).toNat with hC
  have hCK : (C : ℚ) = 2 * m * t' + j := by
    have : ((C : ℤ) : ℚ) = ((2 * (m : ℤ) * t' + j : ℤ) : ℚ) := by
      rw [hC, Int.toNat_of_nonneg (by push_cast; exact hC0), ht']; push_cast; ring
    push_cast at this; exact this
  -- the positions
  have hNt : n * m - m * t' = m * (n - t') := by rw [Nat.mul_sub, mul_comm n m]
  have hrp : rankOf m (m * p') = p' := by
    rw [show m * p' = m * (p' - 1) + m by rw [mul_pred_add hp'1], rankOf_eq hm le_rfl]
    omega
  have hrp1 : rankOf m (m * p' + 1) = p' + 1 := rankOf_eq le_rfl hm
  have hrt : rankOf m (m * (n - t')) = n - t' := by
    rw [show m * (n - t') = m * (n - t' - 1) + m by rw [mul_pred_add (by omega)],
      rankOf_eq hm le_rfl]
    omega
  have hrt1 : rankOf m (m * (n - t') + 1) = n - t' + 1 := rankOf_eq le_rfl hm
  have ps1 : (psiC n m (m * p' + 1) : ℚ) = 2 * m * ((n : ℚ) - (p' + 1)) + m := by
    rw [psiC, hrp1, psi_suits (by omega)]; push_cast; ring
  have ps2 : (psiC n m (m * p') : ℚ) = 2 * m * ((n : ℚ) - p') + m := by
    rw [psiC, hrp, psi_suits (by omega)]
  have ps3 : (psiC n m (n * m - m * t' + 1) : ℚ) = 2 * m * ((t' : ℚ) - 1) + m := by
    rw [hNt, psiC, hrt1, psi_suits (by omega)]; push_cast [Nat.cast_sub (by omega : t' ≤ n)]; ring
  have ps4 : (psiC n m (n * m - m * t') : ℚ) = 2 * m * t' + m := by
    rw [hNt, psiC, hrt, psi_suits (by omega)]; push_cast [Nat.cast_sub (by omega : t' ≤ n)]; ring
  have key := suff_ii (K := ℚ) (n := n) hb hm hρ (p := m * p') (t := m * t') (C := C)
    (Nat.mul_le_mul hm hp'1) (by push_cast; linear_combination (m : ℚ) * hpt')
    (by have : m * (p' + t') < m * n := Nat.mul_lt_mul_of_pos_left hn (by omega)
        rw [mul_comm n m]; linarith [mul_add m p' t'])
    (by rw [ps1, hCK]; nlinarith) (by rw [ps2, hCK]; nlinarith)
    (by rw [ps3, hCK]; linarith) (by rw [ps4, hCK]; linarith)
  rw [betSet_ranks hm (by omega)] at key
  exact ⟨key.1, _, _, key.1⟩

/-- **Corollary `cor:windows`**, second statement: if `m ≥ (b+2)/2`, the deck sizes of the
first statement are exactly the whole numbers `n` with
`L s' - (b+3)/2 + ρ/(2m) ≤ n ≤ L s' + (b+3)/2 + ρ/(2m)`. -/
theorem cor_windows_range {n m ρ : ℕ} {b : ℚ} (hb : 0 ≤ b) (hm : 1 ≤ m) (hmb : (b + 2) / 2 ≤ m)
    (s' : ℕ) :
    (∃ j : ℤ, |j| ≤ m ∧ ratPeriod b * s' - 1 / 2 + ((b + 2) * j + ρ) / (2 * m) ≤ n ∧
        (n : ℚ) ≤ ratPeriod b * s' + 1 / 2 + ((b + 2) * j + ρ) / (2 * m)) ↔
      ratPeriod b * s' - (b + 3) / 2 + ρ / (2 * m) ≤ n ∧
        (n : ℚ) ≤ ratPeriod b * s' + (b + 3) / 2 + ρ / (2 * m) := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  set c : ℚ := ratPeriod b * s' + ρ / (2 * m) with hc
  set δ : ℚ := (b + 2) / (2 * m) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  have hmδ : m * δ = (b + 2) / 2 := by rw [hδ]; field_simp
  have ew : ∀ j : ℤ, ((b + 2) * j + ρ) / (2 * m) = δ * j + ρ / (2 * m) := fun j => by
    rw [hδ]; field_simp
  have e3 : (b + 3) / 2 = m * δ + 1 / 2 := by rw [hmδ]; ring
  simp only [ew, e3]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    obtain ⟨hj1, hj2⟩ := abs_le.1 hj
    have hjK : (-(m : ℚ)) ≤ j := by exact_mod_cast hj1
    have hjK' : (j : ℚ) ≤ m := by exact_mod_cast hj2
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    set x : ℚ := (n : ℚ) with hx
    set j0 : ℤ := ⌊(x - c) / δ + 1 / 2⌋ with hj0
    have hf1 := Int.floor_le ((x - c) / δ + 1 / 2)
    have hf2 := Int.lt_floor_add_one ((x - c) / δ + 1 / 2)
    rw [← hj0] at hf1 hf2
    have hy : (x - c) / δ * δ = x - c := div_mul_cancel₀ _ hδ0.ne'
    by_cases hlo : j0 < -(m : ℤ)
    · refine ⟨-(m : ℤ), by rw [abs_neg, abs_of_nonneg (by positivity)], ?_, ?_⟩
      · push_cast; linarith
      · have : (j0 : ℚ) + 1 ≤ -(m : ℚ) := by exact_mod_cast hlo
        push_cast
        have : (x - c) / δ < -(m : ℚ) - 1 / 2 := by linarith
        have := mul_lt_mul_of_pos_right this hδ0
        nlinarith
    by_cases hhi : (m : ℤ) < j0
    · refine ⟨(m : ℤ), by rw [abs_of_nonneg (by positivity)], ?_, ?_⟩
      · have : (m : ℚ) + 1 ≤ j0 := by exact_mod_cast hhi
        push_cast
        have : (m : ℚ) + 1 / 2 ≤ (x - c) / δ := by linarith
        have := mul_le_mul_of_nonneg_right this hδ0.le
        nlinarith
      · push_cast; linarith
    · push Not at hlo hhi
      refine ⟨j0, abs_le.2 ⟨hlo, hhi⟩, ?_, ?_⟩
      · have : (x - c) / δ - 1 / 2 < j0 := by linarith
        have := mul_lt_mul_of_pos_right this hδ0
        nlinarith
      · have : (j0 : ℚ) ≤ (x - c) / δ + 1 / 2 := hf1
        have := mul_le_mul_of_nonneg_right this hδ0.le
        nlinarith

/-! ### The period

`vL` is `v L` for `b = u/v` as a whole number.  Adding `Lw = w L` ranks (`Lw` whole) to a deck
moves a solution of (ii) along with it; the converse holds for decks that do not satisfy (i). -/

/-- `v L` as a whole number, for `b = u/v`. -/
def vL (b : ℚ) : ℕ := b.den * ratP₁ b + 2 * b.den * ratT₁ b + b.num.toNat * ratT₁ b

lemma vL_cast {b : ℚ} (hb : 0 < b) : (vL b : ℚ) = b.den * ratPeriod b := by
  unfold vL ratPeriod
  push_cast
  rw [num_toNat_cast hb]
  ring

set_option maxHeartbeats 1000000 in
/-- (ii) for `n` gives (ii) for `n + wL`, with `s + wm` and `C + 2wm t₁`. -/
theorem period_up {n m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) {w Lw : ℕ}
    (hLw : (Lw : ℚ) = w * ratPeriod b) (h : CondII n m ρ b) : CondII (n + Lw) m ρ b := by
  have hb0 : (0 : ℚ) < b := by linarith
  have hLw' : (Lw : ℚ) = w * ratP₁ b + w * ratT₁ b + w * (b + 1) * ratT₁ b := by
    rw [hLw, ratPeriod]; ring
  have hp1 := one_le_ratP₁ hb0
  have ht2 := two_le_ratT₁ hb0
  rw [condII_iff_rat hb0] at h ⊢
  obtain ⟨s, C, hs, hN, I1, I2, I3, I4⟩ := h
  generalize ratP₁ b = p₁ at *
  generalize ratT₁ b = t₁ at *
  have hst : 1 ≤ s * t₁ := Nat.mul_le_mul hs (show 1 ≤ t₁ by omega)
  have hle : w * p₁ + w * t₁ ≤ Lw := by
    have : ((w * p₁ + w * t₁ : ℕ) : ℚ) ≤ Lw := by
      push_cast; rw [hLw']
      have : (0 : ℚ) ≤ w * (b + 1) * t₁ := by positivity
      linarith
    exact_mod_cast this
  have e1 : (s + w * m) * p₁ = s * p₁ + m * (w * p₁) := by ring
  have e2 : (s + w * m) * t₁ = s * t₁ + m * (w * t₁) := by ring
  have f1 : (n + Lw) * m = n * m + m * Lw := by ring
  have f2 : m * (Lw - w * t₁) + m * (w * t₁) = m * Lw := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have f3 : m * (w * p₁) + m * (w * t₁) ≤ m * Lw := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ hle
  have hsp : 1 ≤ s * p₁ := Nat.mul_le_mul hs hp1
  have eN : (n + Lw) * m - (s * t₁ + m * (w * t₁)) = (n * m - s * t₁) + m * (Lw - w * t₁) := by
    omega
  have sh1 := psiC_shift (n := n) (ℓ := Lw) hm (by omega : 1 ≤ s * p₁ + 1) (by omega)
    (by omega : w * p₁ ≤ Lw)
  have sh2 := psiC_shift (n := n) (ℓ := Lw) hm hsp (by omega) (by omega : w * p₁ ≤ Lw)
  have sh3 := psiC_shift (n := n) (ℓ := Lw) hm (by omega : 1 ≤ n * m - s * t₁ + 1) (by omega)
    (by omega : Lw - w * t₁ ≤ Lw)
  have sh4 := psiC_shift (n := n) (ℓ := Lw) hm (by omega : 1 ≤ n * m - s * t₁) (by omega)
    (by omega : Lw - w * t₁ ≤ Lw)
  have hc : ((Lw - w * t₁ : ℕ) : ℚ) = Lw - w * t₁ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at sh3 sh4
  have hL2 : 2 * (m : ℚ) * Lw = 2 * m * (w * p₁ + w * t₁ + w * (b + 1) * t₁) := by rw [hLw']
  refine ⟨s + w * m, C + 2 * w * m * t₁, by omega, by rw [e1, e2]; omega, ?_, ?_, ?_, ?_⟩
  · rw [e1, show s * p₁ + m * (w * p₁) + 1 = s * p₁ + 1 + m * (w * p₁) by ring, sh1]
    push_cast
    linarith
  · rw [e1, sh2]
    push_cast
    linarith
  · rw [e2, eN, show n * m - s * t₁ + m * (Lw - w * t₁) + 1 =
      n * m - s * t₁ + 1 + m * (Lw - w * t₁) by ring, sh3]
    push_cast
    linarith
  · rw [e2, eN, sh4]
    push_cast
    linarith

set_option maxHeartbeats 4000000 in
/-- (ii) for `n + wL` gives (ii) for `n` when `n` does not satisfy (i): the solution `s` for the
larger deck has `s > wm`, and `s - wm`, `C - 2wm t₁` work for `n`. -/
theorem period_down {n m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) {w Lw : ℕ}
    (hLw : (Lw : ℚ) = w * ratPeriod b) (hn : ¬CondI n m ρ b) (h : CondII (n + Lw) m ρ b) :
    CondII n m ρ b := by
  have hb0 : (0 : ℚ) < b := by linarith
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hρ0 : (0 : ℚ) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : ℚ) ≤ 1 := by exact_mod_cast hρ
  have hnI : (b + 3) * m + ρ < 2 * m * (n : ℚ) := by
    unfold CondI at hn
    push Not at hn
    rw [show (b + 3) / 2 + (ρ : ℚ) / (2 * m) = ((b + 3) * m + ρ) / (2 * m) by field_simp,
      div_lt_iff₀ (by positivity)] at hn
    linarith
  have hpt1 := ratP₁_ratT₁ hb0
  have hp1 := one_le_ratP₁ hb0
  have ht2 := two_le_ratT₁ hb0
  have hL : ratPeriod b = ratP₁ b + (b + 2) * ratT₁ b := rfl
  rw [condII_iff_rat hb0] at h ⊢
  obtain ⟨s, C, hs, hN, I1, I2, I3, I4⟩ := h
  generalize ratPeriod b = L at *
  generalize ratP₁ b = p₁ at *
  generalize ratT₁ b = t₁ at *
  have hp1K : (1 : ℚ) ≤ p₁ := by exact_mod_cast hp1
  have ht1K : (2 : ℚ) ≤ t₁ := by exact_mod_cast ht2
  have hLpos : 0 < L := by rw [hL]; positivity
  have hLw' : (Lw : ℚ) = w * p₁ + w * t₁ + w * (b + 1) * t₁ := by rw [hLw, hL]; ring
  have hle : w * p₁ + w * t₁ ≤ Lw := by
    have : ((w * p₁ + w * t₁ : ℕ) : ℚ) ≤ Lw := by
      push_cast; rw [hLw']
      have : (0 : ℚ) ≤ w * (b + 1) * t₁ := by positivity
      linarith
    exact_mod_cast this
  set Q := Lw - w * p₁ - w * t₁ with hQ
  have hQK : (Q : ℚ) = w * (b + 1) * t₁ := by
    rw [hQ, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
  have hsp : 1 ≤ s * p₁ := Nat.mul_le_mul hs hp1
  have hst : 1 ≤ s * t₁ := Nat.mul_le_mul hs (show 1 ≤ t₁ by omega)
  have hNK : (((n + Lw) * m : ℕ) : ℚ) = (n + Lw) * m := by push_cast; ring
  -- Step A: `s > w m`
  have hsw : w * m + 1 ≤ s := by
    have hr1 : m * (rankOf m (s * p₁ + 1) - 1) ≤ s * p₁ := by
      unfold rankOf; rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; exact Nat.mul_div_le _ _
    have hr1' : 1 ≤ rankOf m (s * p₁ + 1) := by unfold rankOf; exact Nat.le_add_left _ _
    have hr2 : (n + Lw) * m - s * t₁ ≤ m * rankOf m ((n + Lw) * m - s * t₁) := by
      unfold rankOf
      have := Nat.lt_mul_div_succ ((n + Lw) * m - s * t₁ - 1) (show 0 < m by omega)
      omega
    have ps1 := psiC_eq (n := n + Lw) hm (by omega : 1 ≤ s * p₁ + 1) (by omega)
    have ps4 := psiC_eq (n := n + Lw) hm (by omega : 1 ≤ (n + Lw) * m - s * t₁) (by omega)
    have hr1K : (m : ℚ) * rankOf m (s * p₁ + 1) ≤ s * p₁ + m := by
      have : ((m * (rankOf m (s * p₁ + 1) - 1) : ℕ) : ℚ) ≤ ((s * p₁ : ℕ) : ℚ) := by
        exact_mod_cast hr1
      push_cast [Nat.cast_sub hr1'] at this
      linarith
    have hr2K : (((n + Lw) * m - s * t₁ : ℕ) : ℚ) ≤ m * rankOf m ((n + Lw) * m - s * t₁) := by
      exact_mod_cast hr2
    rw [Nat.cast_sub (by omega)] at hr2K
    push_cast at hr2K ps1 ps4 I1 I4 hr1K
    -- `2m(n + Lw) ≤ 2 s p₁ + 2 (b+2) s t₁ + (b+3) m + ρ`
    have key : 2 * m * ((n : ℚ) + Lw) ≤ 2 * s * p₁ + 2 * (b + 2) * (s * t₁) + (b + 3) * m + ρ := by
      have hC4 : (C : ℚ) ≤ 2 * s * t₁ + m := by nlinarith
      have hC1 : 2 * m * ((n : ℚ) + Lw) - 2 * s * p₁ - m - ρ ≤ (b + 2) * C := by nlinarith
      nlinarith
    have hlt : (w : ℚ) * m * L < s * L := by
      rw [hLw] at key
      rw [hL]
      nlinarith
    have : (w : ℚ) * m < s := lt_of_mul_lt_mul_right hlt hLpos.le
    have : w * m < s := by exact_mod_cast this
    omega
  -- Step B: the blocks are separated by more than `Q` ranks
  have hdm := Nat.div_add_mod (s * p₁ - 1) m
  have hmlt := Nat.mod_lt (s * p₁ - 1) (show 0 < m by omega)
  set Lp := (s * p₁ - 1) / m with hLp
  set r := (s * p₁ - 1) % m + 1 with hr
  have hpL : s * p₁ = m * Lp + r := by omega
  have hdm' := Nat.div_add_mod ((n + Lw) * m - s * t₁) m
  have hmlt' := Nat.mod_lt ((n + Lw) * m - s * t₁) (show 0 < m by omega)
  set G := ((n + Lw) * m - s * t₁) / m with hG
  set r' := ((n + Lw) * m - s * t₁) % m with hr'
  have hGeq : (n + Lw) * m - s * t₁ = m * G + r' := hdm'.symm
  have hrp : rankOf m (s * p₁) = Lp + 1 := by rw [hpL, rankOf_eq (by omega) (by omega)]
  have hrv : rankOf m ((n + Lw) * m - s * t₁ + 1) = G + 1 := by
    rw [hGeq, add_assoc, rankOf_eq (by omega) (by omega)]
  have ps2 := psiC_eq (n := n + Lw) hm hsp (by omega)
  have ps3 := psiC_eq (n := n + Lw) hm (by omega : 1 ≤ (n + Lw) * m - s * t₁ + 1) (by omega)
  rw [hrp] at ps2
  rw [hrv] at ps3
  have hGn : G + 1 ≤ n + Lw := by
    rw [← hrv]; exact rankOf_le hm (by omega) (by omega)
  have hNm : (n + Lw) * m = m * (n + Lw) := mul_comm _ _
  have htle : s * t₁ ≤ m * (n + Lw - G) := by
    rw [Nat.mul_sub]; omega
  have htge : m * (w * t₁) + 1 ≤ s * t₁ := by
    have : (w * m + 1) * t₁ ≤ s * t₁ := Nat.mul_le_mul_right _ hsw
    have e : (w * m + 1) * t₁ = m * (w * t₁) + t₁ := by ring
    omega
  have hwt : w * t₁ < n + Lw - G := Nat.lt_of_mul_lt_mul_left (by omega : m * (w * t₁) < m * (n + Lw - G))
  set E := n + Lw - G - 1 - w * t₁ with hE
  have hEK : ((n : ℚ) + Lw - (G + 1)) = w * t₁ + E := by
    have : n + Lw - (G + 1) = w * t₁ + E := by omega
    have h' : ((n + Lw - (G + 1) : ℕ) : ℚ) = ((w * t₁ + E : ℕ) : ℚ) := by rw [this]
    push_cast [Nat.cast_sub hGn] at h'
    linarith
  -- `2m(G - Lp) ≥ 2mQ + 2m(b+1)E + (b+1)m + ρ`
  have hgap : 2 * m * ((G : ℚ) - Lp) ≥ 2 * m * Q + 2 * m * (b + 1) * E + (b + 1) * m + ρ := by
    push_cast at ps2 ps3 I2 I3
    rw [ps3] at I3
    rw [ps2] at I2
    have h23 := mul_le_mul_of_nonneg_left I3 (by linarith : (0 : ℚ) ≤ b + 2)
    rw [hQK]
    have k1 : (b + 2) * (2 * (m : ℚ) * ((n : ℚ) + Lw - (G + 1)) + m) =
        (b + 2) * (2 * m * (w * t₁ + E) + m) := by rw [hEK]
    have k2 : 2 * (m : ℚ) * ((n : ℚ) + Lw - (Lp + 1)) = 2 * m * (w * t₁ + E + (G - Lp)) := by
      rw [show (n : ℚ) + Lw - (Lp + 1) = ((n : ℚ) + Lw - (G + 1)) + (G - Lp) by ring, hEK]
    linarith
  have hEge : (0 : ℚ) ≤ E := Nat.cast_nonneg _
  have hGLp : Lp + Q + 1 ≤ G := by
    have : (Lp : ℚ) + Q + 1 ≤ G := by
      have h1 : 2 * m * (b + 1) * (E : ℚ) ≥ 0 := by positivity
      have h2 : (b + 1) * (m : ℚ) ≥ 2 * m := by nlinarith
      have : 2 * (m : ℚ) * 0 ≤ 2 * (m : ℚ) * ((G : ℚ) - Lp - Q - 1) := by linarith
      have := le_of_mul_le_mul_left this (by positivity)
      linarith
    exact_mod_cast this
  -- strictly more than `mQ` cards between the blocks
  have hcount : m * Q + 1 ≤ (n + Lw) * m - s * t₁ - s * p₁ := by
    have hmG : m * (Lp + Q + 1) ≤ m * G := Nat.mul_le_mul_left _ hGLp
    rw [mul_add, mul_add, mul_one] at hmG
    by_contra hc
    -- equality case: `G = Lp + Q + 1`, `r = m`, `r' = 0`
    have hGe : m * G = m * Lp + m * Q + m := by omega
    have hGe' : G = Lp + Q + 1 := by
      have : m * G = m * (Lp + Q + 1) := by rw [hGe]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hrm : r = m := by omega
    have hr0 : r' = 0 := by omega
    have hGK : (G : ℚ) = Lp + Q + 1 := by exact_mod_cast hGe'
    rw [hGK] at hgap
    have h2 : (b + 1) * (m : ℚ) ≥ 2 * m := by nlinarith
    have hE0 : E = 0 := by
      by_contra hE0
      have : (1 : ℚ) ≤ E := by exact_mod_cast Nat.pos_of_ne_zero hE0
      nlinarith
    have hb1 : b = 1 := by
      have : (b - 1) * m ≤ 0 := by nlinarith
      have : b - 1 ≤ 0 := by
        by_contra h'
        push Not at h'
        nlinarith
      linarith
    subst hb1
    have ht13 : t₁ = 3 * p₁ := by
      have : (t₁ : ℚ) = 3 * p₁ := by linarith
      exact_mod_cast this
    have hst3 : s * t₁ = 3 * (s * p₁) := by rw [ht13]; ring
    -- `t = m (w t₁ + 1)` and `p = m (Lp + 1)`
    have ht' : s * t₁ = m * (w * t₁ + 1) := by
      have : n + Lw - G = w * t₁ + 1 := by omega
      have h3 : m * (n + Lw - G) = m * (n + Lw) - m * G := Nat.mul_sub _ _ _
      rw [mul_add, mul_one]
      rw [this, mul_add, mul_one] at h3
      omega
    have hp' : s * p₁ = m * (Lp + 1) := by rw [hpL, hrm]; ring
    have : m * (3 * (Lp + 1)) = m * (w * t₁ + 1) := by
      rw [← ht', hst3, hp']; ring
    have := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) this
    have : w * t₁ = 3 * (w * p₁) := by rw [ht13]; ring
    omega
  -- Step C: the smaller deck
  have hp0 : (s - w * m) * p₁ + m * (w * p₁) = s * p₁ := by
    rw [show m * (w * p₁) = (w * m) * p₁ by ring, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have ht0 : (s - w * m) * t₁ + m * (w * t₁) = s * t₁ := by
    rw [show m * (w * t₁) = (w * m) * t₁ by ring, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hmL : m * Lw = m * (w * p₁) + m * (w * t₁) + m * Q := by
    rw [← mul_add, ← mul_add, hQ]; congr 1; omega
  have hNsplit : (n + Lw) * m = n * m + m * Lw := by ring
  have hsmall : (s - w * m) * p₁ + (s - w * m) * t₁ < n * m := by omega
  have hp01 : 1 ≤ (s - w * m) * p₁ := Nat.pos_of_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
  have ht01 : 1 ≤ (s - w * m) * t₁ := Nat.pos_of_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
  have hCge : 2 * w * m * t₁ ≤ C := by
    have : ((2 * w * m * t₁ : ℕ) : ℚ) ≤ C := by
      push_cast
      rw [ps3] at I3
      push_cast at I3
      have : (0 : ℚ) ≤ E := hEge
      nlinarith
    exact_mod_cast this
  have hCK : ((C - 2 * w * m * t₁ : ℕ) : ℚ) = C - 2 * w * m * t₁ := by
    rw [Nat.cast_sub hCge]; push_cast; ring
  have eT : (n + Lw) * m - s * t₁ = (n * m - (s - w * m) * t₁) + m * (Lw - w * t₁) := by
    have : m * (Lw - w * t₁) + m * (w * t₁) = m * Lw := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have sh1 := psiC_shift (n := n) (ℓ := Lw) hm (by omega : 1 ≤ (s - w * m) * p₁ + 1) (by omega)
    (by omega : w * p₁ ≤ Lw)
  have sh2 := psiC_shift (n := n) (ℓ := Lw) hm hp01 (by omega) (by omega : w * p₁ ≤ Lw)
  have sh3 := psiC_shift (n := n) (ℓ := Lw) hm
    (by omega : 1 ≤ n * m - (s - w * m) * t₁ + 1) (by omega) (by omega : Lw - w * t₁ ≤ Lw)
  have sh4 := psiC_shift (n := n) (ℓ := Lw) hm
    (by omega : 1 ≤ n * m - (s - w * m) * t₁) (by omega) (by omega : Lw - w * t₁ ≤ Lw)
  rw [show (s - w * m) * p₁ + 1 + m * (w * p₁) = s * p₁ + 1 by omega] at sh1
  rw [hp0] at sh2
  rw [show n * m - (s - w * m) * t₁ + 1 + m * (Lw - w * t₁) =
    (n + Lw) * m - s * t₁ + 1 by omega] at sh3
  rw [← eT] at sh4
  have hc : ((Lw - w * t₁ : ℕ) : ℚ) = Lw - w * t₁ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at sh3 sh4
  have hL2 : 2 * (m : ℚ) * Lw = 2 * m * (w * p₁ + w * t₁ + w * (b + 1) * t₁) := by rw [hLw']
  refine ⟨s - w * m, C - 2 * w * m * t₁, by omega, hsmall, ?_, ?_, ?_, ?_⟩
  · rw [hCK]; push_cast at sh1 ⊢; linarith
  · rw [hCK]; push_cast at sh2 ⊢; linarith
  · rw [hCK]; push_cast at sh3 ⊢; linarith
  · rw [hCK]; push_cast at sh4 ⊢; linarith

lemma condI_mono {n n' m ρ : ℕ} {b : ℚ} (hle : n ≤ n') (h : CondI n' m ρ b) : CondI n m ρ b := by
  unfold CondI at h ⊢
  have : (n : ℚ) ≤ n' := by exact_mod_cast hle
  linarith

lemma two_le_of_not_condI {n m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hn : ¬CondI n m ρ b) :
    2 ≤ n * m := by
  unfold CondI at hn
  push Not at hn
  have : (0 : ℚ) ≤ ρ / (2 * m) := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have h2 : (2 : ℚ) < n := by linarith
  have : 2 < n := by exact_mod_cast h2
  have : n ≤ n * m := Nat.le_mul_of_pos_right _ hm
  omega

/-- Adding `k vL` ranks to a deck that does not satisfy (i) does not change whether (ii) holds. -/
theorem condII_add_period {m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (k : ℕ) :
    ∀ n : ℕ, ¬CondI n m ρ b → (CondII n m ρ b ↔ CondII (n + k * vL b) m ρ b) := by
  have hb0 : (0 : ℚ) < b := by linarith
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    have hn' : ¬CondI (n + k * vL b) m ρ b := fun h => hn (condI_mono (by omega) h)
    rw [ih n hn, show n + (k + 1) * vL b = (n + k * vL b) + vL b by ring]
    exact ⟨period_up hb hm (vL_cast hb0), period_down hb hm hρ (vL_cast hb0) hn'⟩

/-- **The period**: for a rational `b ≥ 1`, among the deck sizes `n` that do not satisfy (i),
whether the game with `n` ranks and `m` suits has an equilibrium in pure strategies depends only
on the remainder of `n` on division by `vL`. -/
theorem periodicity {n n' m ρ : ℕ} {b : ℚ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1)
    (hn : ¬CondI n m ρ b) (hn' : ¬CondI n' m ρ b) (hmod : n ≡ n' [MOD vL b]) :
    HasPureEquilibrium n m ρ b ↔ HasPureEquilibrium n' m ρ b := by
  rw [thm_suits hb hm hρ (two_le_of_not_condI hb hm hn),
    thm_suits hb hm hρ (two_le_of_not_condI hb hm hn')]
  simp only [hn, hn', false_or]
  rcases le_total n n' with h | h
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hmod
    rw [show n' = n + k * vL b by rw [mul_comm]; omega]
    exact condII_add_period hb hm hρ k n hn
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hmod.symm
    rw [show n = n' + k * vL b by rw [mul_comm]; omega]
    exact (condII_add_period hb hm hρ k n' hn').symm

end VNGeneral.Windows
