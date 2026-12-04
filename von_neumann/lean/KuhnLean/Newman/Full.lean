import KuhnLean.Newman.Levels

/-!
# Newman's poker: the levels at which every `s + 2` divides `m`

* `Full b m`: `s + 2` divides `m` for every bet `s ≤ b`.  Then the thresholds are `C_s = m/(s+2)`,
  and the endpoints `eL m s = m/((s+1)(s+2))` of the blocks of value bets are whole numbers.
* `gainL_lt_of_inR`, `gainL_neg`, `gainL_half`, `gainL_bluff`: the gains of the cards below,
  at and above `m/2`.
* `one_add_Kb`: `1 + K_b = 1/u_b`.
* `Nb_dvd_iff`, `Nb_isLeast`: `N_b` is the least positive whole number `N` such that `N x` is a
  whole number for each of the numbers `a`, `c`, `t_s`, `v_s`, `β_s`.
-/

namespace Newman

open Finset

/-- Every `s + 2`, `1 ≤ s ≤ b`, divides `m`. -/
def Full (b m : ℕ) : Prop := ∀ s ∈ Icc 1 b, (s + 2) ∣ m

/-- `m/((s+1)(s+2))`: the cards with `k < eL m s` gain by betting `s` rather than `s - 1`. -/
def eL (m s : ℕ) : ℕ := m / ((s + 1) * (s + 2))

/-- The lower end of the block of the bet `s`. -/
def loL (b m s : ℕ) : ℕ := if s < b then eL m (s + 1) else 0

lemma coprime_succ'' (a : ℕ) : Nat.Coprime (a + 1) (a + 2) := coprime_succ' (a + 1)

variable {b m : ℕ}

lemma Full.dvd2 (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (s + 1) * (s + 2) ∣ m := by
  have hs' := mem_Icc.1 hs
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    have d3 := hF 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
    have d4 := hF 2 (mem_Icc.2 ⟨by omega, hb⟩)
    have : 12 ∣ m := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 d4 : 3 * 4 ∣ m)
    exact dvd_trans (by norm_num) this
  · have d1 := hF (s - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [show s - 1 + 2 = s + 1 by omega] at d1
    exact (coprime_succ' (s + 1)).mul_dvd_of_dvd_of_dvd d1 (hF s hs)

lemma eL_mul (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (s + 1) * (s + 2) * eL m s = m :=
  Nat.mul_div_cancel' (hF.dvd2 hb hs)

lemma cdiv_full (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b) : (s + 2) * cdiv m (s + 2) = m :=
  mul_cdiv_of_dvd (by omega) (hF s hs)

lemma cdiv_eq_eL (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    cdiv m (s + 2) = (s + 1) * eL m s := by
  have h1 := cdiv_full hF hs
  have h2 := eL_mul hF hb hs
  have : (s + 2) * cdiv m (s + 2) = (s + 2) * ((s + 1) * eL m s) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma eL_Q (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (eL m s : ℚ) = m / ((s + 1) * (s + 2)) := by
  rw [eq_div_iff (by positivity)]
  have := eL_mul hF hb hs
  have : (((s + 1) * (s + 2) * eL m s : ℕ) : ℚ) = m := by rw [this]
  push_cast at this; linarith

lemma cdiv_Q (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (cdiv m (s + 2) : ℚ) = m / (s + 2) := by
  rw [eq_div_iff (by positivity)]
  have := cdiv_full hF hs
  have : (((s + 2) * cdiv m (s + 2) : ℕ) : ℚ) = m := by rw [this]
  push_cast at this; linarith

/-- With `Full b m`, `R_s` is the block `[loL s, eL s)`. -/
lemma inR_iff (hF : Full b m) (hb : 2 ≤ b) {s k : ℕ} (hs : s ∈ Icc 1 b) :
    inR b m s k ↔ loL b m s ≤ k ∧ k < eL m s := by
  have e1 := eL_mul hF hb hs
  unfold inR loL
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · split_ifs with hsb
      · have hs1 : s + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hsb⟩
        have e2 := eL_mul hF hb hs1
        have h2' := h2 hsb
        rw [← e2] at h2'
        have : (s + 2) * (s + 3) * (2 * eL m (s + 1)) < (s + 2) * (s + 3) * (2 * k + 1) := by
          calc (s + 2) * (s + 3) * (2 * eL m (s + 1)) = 2 * ((s + 1 + 1) * (s + 1 + 2) *
              eL m (s + 1)) := by ring
            _ < _ := h2'
        have := Nat.lt_of_mul_lt_mul_left this
        omega
      · exact Nat.zero_le _
    · rw [← e1] at h1
      have : (s + 1) * (s + 2) * (2 * k + 1) < (s + 1) * (s + 2) * (2 * eL m s) := by
        calc (s + 1) * (s + 2) * (2 * k + 1) < 2 * ((s + 1) * (s + 2) * eL m s) := h1
          _ = _ := by ring
      have := Nat.lt_of_mul_lt_mul_left this
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun hsb => ?_⟩
    · rw [← e1]
      calc (s + 1) * (s + 2) * (2 * k + 1) < (s + 1) * (s + 2) * (2 * eL m s) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 2 * ((s + 1) * (s + 2) * eL m s) := by ring
    · rw [ite_T hsb] at h1
      have hs1 : s + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hsb⟩
      have e2 := eL_mul hF hb hs1
      rw [← e2]
      calc 2 * ((s + 1 + 1) * (s + 1 + 2) * eL m (s + 1)) =
          (s + 2) * (s + 3) * (2 * eL m (s + 1)) := by ring
        _ < (s + 2) * (s + 3) * (2 * k + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

lemma eL_le_six (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) : eL m s ≤ eL m 1 := by
  have e1 := eL_mul hF hb hs
  have e2 := eL_mul hF hb (mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 b)
  have : (1 + 1) * (1 + 2) ≤ (s + 1) * (s + 2) := by
    have := (mem_Icc.1 hs).1; nlinarith
  by_contra hc
  push_neg at hc
  have : (1 + 1) * (1 + 2) * eL m 1 < (s + 1) * (s + 2) * eL m s :=
    calc (1 + 1) * (1 + 2) * eL m 1 < (1 + 1) * (1 + 2) * eL m s :=
          Nat.mul_lt_mul_of_pos_left hc (by norm_num)
      _ ≤ (s + 1) * (s + 2) * eL m s := Nat.mul_le_mul_right _ this
  omega

lemma six_eL (hF : Full b m) (hb : 2 ≤ b) : 6 * eL m 1 = m :=
  eL_mul hF hb (mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 b)

lemma eL_add_one_le (hF : Full b m) (hb : 2 ≤ b) (hm : 0 < m) {s : ℕ} (hs : s ∈ Icc 1 b) :
    eL m s + 1 ≤ cdiv m (s + 2) := by
  rw [cdiv_eq_eL hF hb hs]
  have e1 := eL_mul hF hb hs
  have : 1 ≤ eL m s := by
    rcases Nat.eq_zero_or_pos (eL m s) with h0 | h0
    · rw [h0] at e1; omega
    · exact h0
  have := (mem_Icc.1 hs).1
  nlinarith

lemma three_cdiv_le (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b) : 3 * cdiv m (s + 2) ≤ m := by
  have h := cdiv_full hF hs
  calc 3 * cdiv m (s + 2) ≤ (s + 2) * cdiv m (s + 2) :=
        Nat.mul_le_mul_right _ (by have := (mem_Icc.1 hs).1; omega)
    _ = m := h

/-! ### The gains -/

lemma f_lt_of_inR {s o k : ℕ} (hR : inR b m s k) (hs1 : 1 ≤ s) (hob : o ≤ b) (hos : o ≠ s) :
    (o : ℚ) * (m / (o + 2) - 1 - 2 * k) < s * (m / (s + 2) - 1 - 2 * k) := by
  have key : (o : ℚ) * (m / (o + 2) - 1 - 2 * k) - s * (m / (s + 2) - 1 - 2 * k) =
      ((o : ℚ) - s) * (2 * m / ((o + 2) * (s + 2)) - (2 * k + 1)) := by
    field_simp; ring
  have hneg : ((o : ℚ) - s) * (2 * m / ((o + 2) * (s + 2)) - (2 * k + 1)) < 0 := by
    rcases Nat.lt_or_gt_of_ne hos with hlt | hgt
    · apply mul_neg_of_neg_of_pos
      · have : (o : ℚ) < s := by exact_mod_cast hlt
        linarith
      · rw [sub_pos, lt_div_iff₀ (by positivity)]
        have h1 : (o + 2) * (s + 2) * (2 * k + 1) ≤ (s + 1) * (s + 2) * (2 * k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have h2 : (o + 2) * (s + 2) * (2 * k + 1) < 2 * m := lt_of_le_of_lt h1 hR.1
        have : (((o + 2) * (s + 2) * (2 * k + 1) : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := by
          exact_mod_cast h2
        push_cast at this; linarith
    · apply mul_neg_of_pos_of_neg
      · have : (s : ℚ) < o := by exact_mod_cast hgt
        linarith
      · rw [sub_neg, div_lt_iff₀ (by positivity)]
        have h1 : (s + 2) * (s + 3) * (2 * k + 1) ≤ (o + 2) * (s + 2) * (2 * k + 1) :=
          Nat.mul_le_mul_right _ (by nlinarith)
        have h2 : 2 * m < (o + 2) * (s + 2) * (2 * k + 1) :=
          lt_of_lt_of_le (hR.2 (by omega)) h1
        have : ((2 * m : ℕ) : ℚ) < (((o + 2) * (s + 2) * (2 * k + 1) : ℕ) : ℚ) := by
          exact_mod_cast h2
        push_cast at this; linarith
  linarith

lemma gainL_pos_of_inR (hF : Full b m) {s k : ℕ} (hs : s ∈ Icc 1 b) (hR : inR b m s k) :
    0 < gainL m s k ∧ 2 * k + 1 < cdiv m (s + 2) := by
  have hs' := mem_Icc.1 hs
  have hc := cdiv_full hF hs
  have hkC : 2 * k + 1 < cdiv m (s + 2) := by
    have h1 : (s + 1) * ((s + 2) * (2 * k + 1)) < (s + 1) * m := by
      calc (s + 1) * ((s + 2) * (2 * k + 1)) = (s + 1) * (s + 2) * (2 * k + 1) := by ring
        _ < 2 * m := hR.1
        _ ≤ (s + 1) * m := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    rw [← hc] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  refine ⟨?_, hkC⟩
  unfold gainL
  rw [ite_F (by omega), gC_of_lt (by omega)]
  have : (2 * k + 1 : ℤ) < cdiv m (s + 2) := by exact_mod_cast hkC
  have : (1 : ℤ) ≤ s := by exact_mod_cast hs'.1
  nlinarith

/-- A card of `R_s` gains strictly most by betting `s`. -/
lemma gainL_lt_of_inR (hF : Full b m) {s o k : ℕ} (hs : s ∈ Icc 1 b) (hR : inR b m s k)
    (hob : o ≤ b) (hos : o ≠ s) : gainL m o k < gainL m s k := by
  have hs' := mem_Icc.1 hs
  obtain ⟨hpos, hkC⟩ := gainL_pos_of_inR hF hs hR
  by_cases ho0 : o = 0
  · subst ho0; simpa [gainL] using hpos
  have ho : o ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hob⟩
  have h6 : 6 * (2 * k + 1) ≤ (s + 1) * (s + 2) * (2 * k + 1) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have h2k : 2 * k < m := by have := hR.1; omega
  have hco := cdiv_full hF ho
  unfold gainL at hpos ⊢
  rw [ite_F ho0]
  rw [ite_F (by omega)] at hpos ⊢
  by_cases hko : cdiv m (o + 2) ≤ k
  · rw [gC_of_le hko]
    have : ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) = m := by exact_mod_cast hco
    have : (2 * k : ℤ) < m := by exact_mod_cast h2k
    linarith
  · push_neg at hko
    rw [gC_of_lt hko, gC_of_lt (by omega)]
    have h := f_lt_of_inR hR hs'.1 hob hos
    rw [← cdiv_Q hF ho, ← cdiv_Q hF hs] at h
    exact_mod_cast h

/-- Between `m/6` and `m/2` every bet loses. -/
lemma gainL_neg (hF : Full b m) (hb : 2 ≤ b) {o k : ℕ} (ho : o ∈ Icc 1 b) (hk : eL m 1 ≤ k)
    (h2k : 2 * k < m) : gainL m o k < 0 := by
  have h6 := six_eL hF hb
  have h3 := three_cdiv_le hF ho
  have hco := cdiv_full hF ho
  unfold gainL
  rw [ite_F (by have := (mem_Icc.1 ho).1; omega)]
  by_cases hko : cdiv m (o + 2) ≤ k
  · rw [gC_of_le hko]
    have : ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) = m := by exact_mod_cast hco
    have : (2 * k : ℤ) < m := by exact_mod_cast h2k
    linarith
  · push_neg at hko
    rw [gC_of_lt hko]
    have : (cdiv m (o + 2) : ℤ) ≤ 2 * k := by
      have : cdiv m (o + 2) ≤ 2 * k := by omega
      exact_mod_cast this
    have : (1 : ℤ) ≤ o := by exact_mod_cast (mem_Icc.1 ho).1
    nlinarith

/-- At `k = m/2` every bet gains nothing. -/
lemma gainL_half (hF : Full b m) {o k : ℕ} (ho : o ∈ Icc 1 b) (h2k : 2 * k = m) :
    gainL m o k = 0 := by
  have h3 := three_cdiv_le hF ho
  have hco := cdiv_full hF ho
  unfold gainL
  rw [ite_F (by have := (mem_Icc.1 ho).1; omega), gC_of_le (by omega)]
  have : ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) = m := by exact_mod_cast hco
  have : (2 * k : ℤ) = m := by exact_mod_cast h2k
  linarith

/-- Above `m/2` every bet of `U` gains `2k - m`. -/
lemma gainL_bluff {o k : ℕ} (ho : 1 ≤ o) (hd : (o + 2) ∣ m) (hm : 2 ≤ m) (h2k : m < 2 * k) :
    gainL m o k = 2 * k - m := by
  have hco := mul_cdiv_of_dvd (show 0 < o + 2 by omega) hd
  unfold gainL
  rw [ite_F (by omega), gC_of_le (cdiv_lt_of_bluff hm h2k ho).le]
  have : ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) = m := by exact_mod_cast hco
  linarith

/-- Above `m/2` no option gains more than `2k - m`. -/
lemma gainL_le_bluff {o k : ℕ} (hm : 2 ≤ m) (h2k : m < 2 * k) : gainL m o k ≤ 2 * k - m := by
  unfold gainL
  split_ifs with ho
  · have : (m : ℤ) < 2 * k := by exact_mod_cast h2k
    linarith
  · rw [gC_of_le (cdiv_lt_of_bluff hm h2k (by omega)).le]
    have := le_mul_cdiv m (show 0 < o + 2 by omega)
    have : (m : ℤ) ≤ ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) := by exact_mod_cast this
    linarith

/-! ### `K_b` and `u_b` -/

/-- `K_b = ∑_{s<b} 4s/((s+1)(s+2)²(s+3)) + 2b/((b+1)(b+2)²)`. -/
def Kb (b : ℕ) : ℚ :=
  ∑ s ∈ Ico 1 b, 4 * (s : ℚ) / ((s + 1) * (s + 2) ^ 2 * (s + 3)) +
    2 * (b : ℚ) / ((b + 1) * (b + 2) ^ 2)

lemma one_add_Kb {b : ℕ} (hb : 1 ≤ b) : 1 + Kb b = uInv b := by
  induction b, hb using Nat.le_induction with
  | base => simp [Kb, uInv]; norm_num
  | succ b hb ih =>
    unfold Kb uInv at *
    rw [sum_Ico_succ_top hb, sum_Ico_succ_top hb]
    push_cast at *
    have e : 4 * (b : ℚ) / ((b + 1) * (b + 2) ^ 2 * (b + 3)) + 2 * ((b : ℚ) + 1) /
        ((b + 1 + 1) * (b + 1 + 2) ^ 2) - 2 * b / ((b + 1) * (b + 2) ^ 2) =
        4 * (1 / (((b : ℚ) + 2) ^ 2 * ((b : ℚ) + 3) ^ 2)) := by
      field_simp; ring
    linarith

lemma uInv_pos (b : ℕ) : 0 < uInv b := by
  unfold uInv
  have : 0 ≤ ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) :=
    sum_nonneg fun s _ => by positivity
  linarith

lemma u_mul_uInv (b : ℕ) : u b * uInv b = 1 := by
  unfold u; field_simp [(uInv_pos b).ne']

lemma one_le_uInv (b : ℕ) : 1 ≤ uInv b := by
  unfold uInv
  have : 0 ≤ ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) :=
    sum_nonneg fun s _ => by positivity
  linarith

/-! ### `N_b` -/

lemma den_dvd_of_mul {x : ℚ} {N : ℕ} {z : ℤ} (h : x * N = z) : x.den ∣ N := by
  have hx := Rat.num_div_den x
  rw [← hx] at h
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  field_simp at h
  have h' : (x.num * N : ℤ) = x.den * z := by exact_mod_cast h
  have hdvd : (x.den : ℤ) ∣ x.num * N := ⟨z, h'⟩
  have hcop : IsCoprime (x.den : ℤ) x.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact_mod_cast x.reduced
  exact Int.natCast_dvd_natCast.1 (hcop.dvd_of_dvd_mul_left hdvd)

lemma mul_int_of_den_dvd {x : ℚ} {N : ℕ} (h : x.den ∣ N) : ∃ z : ℤ, x * N = z := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨x.num * q, ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma foldr_lcm_dvd_iff (l : List ℚ) (N : ℕ) :
    l.foldr (fun x a => Nat.lcm x.den a) 1 ∣ N ↔ ∀ x ∈ l, x.den ∣ N := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.lcm_dvd_iff, ih]

lemma foldr_lcm_pos (l : List ℚ) : 0 < l.foldr (fun x a => Nat.lcm x.den a) 1 := by
  induction l with
  | nil => simp
  | cons x l ih => exact Nat.lcm_pos x.den_pos ih

/-- `N_b` divides `N` if and only if `N` times each of the numbers `a`, `c`, `t_s`, `v_s`, `β_s`
is a whole number. -/
theorem Nb_dvd_iff (b N : ℕ) : Nb b ∣ N ↔ ∀ x ∈ blockNums b, ∃ z : ℤ, x * N = z := by
  unfold Nb
  rw [foldr_lcm_dvd_iff]
  exact ⟨fun h x hx => mul_int_of_den_dvd (h x hx), fun h x hx => by
    obtain ⟨z, hz⟩ := h x hx; exact den_dvd_of_mul hz⟩

lemma Nb_pos (b : ℕ) : 0 < Nb b := foldr_lcm_pos _

/-- `N_b` is the least positive whole number `N` such that `N` times each of the numbers `a`,
`c`, `t_s`, `v_s`, `β_s` (`1 ≤ s ≤ b`) is a whole number. -/
theorem Nb_isLeast (b : ℕ) :
    IsLeast {N : ℕ | 0 < N ∧ ∀ x ∈ blockNums b, ∃ z : ℤ, x * N = z} (Nb b) :=
  ⟨⟨Nb_pos b, (Nb_dvd_iff b _).1 dvd_rfl⟩, fun _ hN => Nat.le_of_dvd hN.1 ((Nb_dvd_iff b _).2 hN.2)⟩

/-! ### The numbers of Theorem 2 in terms of the level -/

/-- `ν (1 - v_s)` at the level `m = 2u_bν`. -/
lemma nu_one_sub_vC (hF : Full b m) (hb : 2 ≤ b) {ν : ℚ} (hν : ν * u b = m / 2) {s : ℕ}
    (hs : s ≤ b) :
    ν * (1 - vC b s) = if s = 0 then (eL m 1 : ℚ) else (loL b m s : ℚ) := by
  unfold vC loL
  by_cases h0 : s = 0
  · subst h0
    rw [ite_T rfl, ite_T rfl, eL_Q hF hb (mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 b)]
    unfold cC; push_cast
    have : ν * (1 - (1 - u b / 3)) = ν * u b / 3 := by ring
    rw [this, hν]; ring
  rw [ite_F h0, ite_F h0]
  by_cases hsb : s < b
  · rw [ite_T hsb, ite_T hsb, eL_Q hF hb (mem_Icc.2 ⟨by omega, hsb⟩ : s + 1 ∈ Icc 1 b)]
    have : ν * (1 - (1 - 2 * u b / ((s + 2) * (s + 3)))) =
        2 * (ν * u b) / (((s : ℚ) + 2) * ((s : ℚ) + 3)) := by ring
    rw [this, hν]; push_cast; field_simp; ring
  · rw [ite_F hsb, ite_F hsb]; simp

/-- `ν w_s` is the length of the block of the bet `s`. -/
lemma nu_wC (hF : Full b m) (hb : 2 ≤ b) {ν : ℚ} (hν : ν * u b = m / 2) {s : ℕ}
    (hs : s ∈ Icc 1 b) : ν * wC b s = (eL m s : ℚ) - loL b m s := by
  have hs' := mem_Icc.1 hs
  have h1 := nu_one_sub_vC hF hb hν (show s - 1 ≤ b by omega)
  have h2 := nu_one_sub_vC hF hb hν hs'.2
  rw [ite_F (by omega)] at h2
  unfold wC
  have : ν * (vC b s - vC b (s - 1)) = ν * (1 - vC b (s - 1)) - ν * (1 - vC b s) := by ring
  rw [this, h1, h2]
  by_cases h : s = 1
  · subst h; simp
  · rw [ite_F (by omega)]
    unfold loL
    rw [ite_T (by omega), show s - 1 + 1 = s by omega]

/-- If `ν u_b = m/2` with `Full b m`, and each `s(eL s - loL s)/(s+2)` is a whole number, then
`ν` times each of the numbers of `blockNums b` is a whole number. -/
lemma blockNums_int (hF : Full b m) (hb : 2 ≤ b) {ν : ℕ} (hν : (ν : ℚ) * u b = m / 2)
    (hβ : ∀ s ∈ Icc 1 b, ∃ z : ℤ, (s : ℚ) * ((eL m s : ℚ) - loL b m s) / (s + 2) = z) :
    ∀ x ∈ blockNums b, ∃ z : ℤ, x * ν = z := by
  have h1 : 1 ∈ Icc 1 b := mem_Icc.2 ⟨le_rfl, by omega⟩
  have h6 := six_eL hF hb
  intro x hx
  unfold blockNums at hx
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((⟨rfl | rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · -- `a`
    refine ⟨(ν : ℤ) - 3 * eL m 1, ?_⟩
    unfold aC
    have : (1 - u b) * ν = ν - ν * u b := by ring
    rw [this, hν]
    have : (m : ℚ) = 6 * eL m 1 := by exact_mod_cast h6.symm
    rw [this]; push_cast; ring
  · -- `c`
    refine ⟨(ν : ℤ) - eL m 1, ?_⟩
    unfold cC
    have : (1 - u b / 3) * ν = ν - ν * u b / 3 := by ring
    rw [this, hν]
    have : (m : ℚ) = 6 * eL m 1 := by exact_mod_cast h6.symm
    rw [this]; push_cast; ring
  · -- `t_s`
    have hs : i + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, by omega⟩
    refine ⟨(ν : ℤ) - cdiv m (i + 1 + 2), ?_⟩
    unfold tC
    have : (1 - 2 * u b / ((((i + 1 : ℕ) : ℚ)) + 2)) * ν =
        ν - 2 * (ν * u b) / (((i + 1 : ℕ) : ℚ) + 2) := by ring
    rw [this, hν]; push_cast; rw [cdiv_Q hF hs]; push_cast; field_simp
  · -- `v_s`
    have hs : i + 1 ≤ b := by omega
    have h := nu_one_sub_vC hF hb (ν := (ν : ℚ)) hν hs
    rw [ite_F (by omega)] at h
    refine ⟨(ν : ℤ) - loL b m (i + 1), ?_⟩
    have : vC b (i + 1) * ν = ν - ν * (1 - vC b (i + 1)) := by ring
    rw [this, h]; push_cast; ring
  · -- `β_s`
    have hs : i + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨z, hz⟩ := hβ _ hs
    refine ⟨z, ?_⟩
    unfold βC
    have : ((i + 1 : ℕ) : ℚ) * wC b (i + 1) / (((i + 1 : ℕ) : ℚ) + 2) * ν =
        ((i + 1 : ℕ) : ℚ) * (ν * wC b (i + 1)) / (((i + 1 : ℕ) : ℚ) + 2) := by ring
    rw [this, nu_wC hF hb hν hs, ← hz]

end Newman
