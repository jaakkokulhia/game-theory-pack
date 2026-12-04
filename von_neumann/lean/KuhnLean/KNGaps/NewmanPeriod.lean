import KuhnLean.Newman.Limits

/-!
# Newman's poker: the period of the correction (Theorem `thm:period`, general part)

`L_b` (`Lb`) is the least positive whole number `L` such that `L t_s` is a whole number for
`s = 1, …, b` (`Lb_isLeast`).  The total value `n(n-1)V(n,b)` is taken in the upper-value form of
Theorem 1 (`Newman.thm1`): `Tval n b` is the least value of `W_{n,b}` on `[0, 3n]`, which for
`n ≥ 2` and `b ≥ 1` is the least amount to which the second player can hold the first player,
summed over the deals (`Tval_isLeast_brValues`).  `κ_b(n) = Tval n b - n(n-1)V_b` (`kappa`),
with `V_b = aC b = 1 - u_b`.

* `Wn_shift`: with `μ = 2u_bL` (a whole number divisible by every `s + 2`, `exists_M`),
  `W_{n+L,b}(m + μ) = W_{n,b}(m) + V_b((n+L)(n+L-1) - n(n-1))` for `-1 ≤ m ≤ 2n`.  The proof
  writes `W` in hinge form and shifts each hinge sum, without derivatives.
* `Tval_shift`, `thm_period_general`: `κ_b(n + L_b) = κ_b(n)` for every `n`, and `κ_b(n) = 0` for
  `n ≡ 0, 1 (mod L_b)`.  The shift holds for every positive `L` with each `L t_s` whole, and
  for every `n ≥ 0`; the zeros follow from `κ_b(0) = κ_b(1) = 0` without Theorem 5(b).
-/

namespace KNGaps.NewmanPeriod

open Finset Newman

variable {b : ℕ}

/-! ### `L_b` -/

/-- The numbers `t_1, …, t_b`. -/
def tList (b : ℕ) : List ℚ := (List.range b).map fun i => tC b (i + 1)

/-- `L_b`: the least common multiple of the denominators of `t_1, …, t_b`. -/
def Lb (b : ℕ) : ℕ := (tList b).foldr (fun x l => Nat.lcm x.den l) 1

theorem Lb_dvd_iff (b N : ℕ) : Lb b ∣ N ↔ ∀ s ∈ Icc 1 b, ∃ z : ℤ, tC b s * N = z := by
  unfold Lb
  rw [foldr_lcm_dvd_iff]
  constructor
  · intro h s hs
    have hs' := mem_Icc.1 hs
    refine mul_int_of_den_dvd (h _ ?_)
    simp only [tList, List.mem_map, List.mem_range]
    exact ⟨s - 1, by omega, by rw [show s - 1 + 1 = s by omega]⟩
  · intro h x hx
    simp only [tList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨z, hz⟩ := h (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    exact den_dvd_of_mul hz

lemma Lb_pos (b : ℕ) : 0 < Lb b := foldr_lcm_pos _

/-- `L_b` is the least positive whole number `L` such that `L t_s` is a whole number for
`s = 1, …, b`. -/
theorem Lb_isLeast (b : ℕ) :
    IsLeast {L : ℕ | 0 < L ∧ ∀ s ∈ Icc 1 b, ∃ z : ℤ, tC b s * L = z} (Lb b) :=
  ⟨⟨Lb_pos b, (Lb_dvd_iff b _).1 dvd_rfl⟩,
    fun _ hN => Nat.le_of_dvd hN.1 ((Lb_dvd_iff b _).2 hN.2)⟩

/-- If every `L t_s` is a whole number, then `μ = 2u_bL` is a whole number divisible by every
`s + 2`. -/
lemma exists_M (hb : 1 ≤ b) {L : ℕ} (hL : ∀ s ∈ Icc 1 b, ∃ z : ℤ, tC b s * L = z) :
    ∃ M : ℕ, (M : ℚ) = 2 * u b * L ∧ Full b M := by
  have key : ∀ s ∈ Icc 1 b, ∃ y : ℕ, (2 * u b * L : ℚ) = ((s : ℚ) + 2) * y := by
    intro s hs
    obtain ⟨z, hz⟩ := hL s hs
    have hs2 : (0 : ℚ) < (s : ℚ) + 2 := by positivity
    have e : (2 * u b * L : ℚ) = ((s : ℚ) + 2) * (((L : ℤ) - z : ℤ) : ℚ) := by
      unfold tC at hz
      push_cast
      rw [← hz]
      field_simp
      ring
    have hnn : (0 : ℤ) ≤ (L : ℤ) - z := by
      have h0 : (0 : ℚ) ≤ 2 * u b * L := by have := u_pos b; positivity
      rw [e] at h0
      have : (0 : ℚ) ≤ (((L : ℤ) - z : ℤ) : ℚ) := nonneg_of_mul_nonneg_right
        (by linarith) hs2
      exact_mod_cast this
    refine ⟨((L : ℤ) - z).toNat, ?_⟩
    rw [e]
    congr 1
    have : (((L : ℤ) - z).toNat : ℤ) = (L : ℤ) - z := Int.toNat_of_nonneg hnn
    exact_mod_cast this.symm
  obtain ⟨y1, hy1⟩ := key 1 (mem_Icc.2 ⟨le_rfl, hb⟩)
  refine ⟨3 * y1, by rw [hy1]; push_cast; ring, fun s hs => ?_⟩
  obtain ⟨y, hy⟩ := key s hs
  refine ⟨y, ?_⟩
  have : ((3 * y1 : ℕ) : ℚ) = ((s + 2) * y : ℕ) := by
    push_cast; rw [← hy, hy1]; ring
  exact_mod_cast this

/-! ### Hinge sums and their shifts -/

/-- The bluff part `B_n(m) = ∑_{k<n} (2k - m)⁺`. -/
def Bsum (n : ℕ) (m : ℚ) : ℚ := ∑ k ∈ range n, max (2 * (k : ℚ) - m) 0

/-- The hinge sum `∑_{k<n} (m - (2k+1)q)⁺`. -/
def Hsum (q : ℚ) (n : ℕ) (m : ℚ) : ℚ := ∑ k ∈ range n, max (m - (2 * k + 1) * q) 0

lemma Wn_split (n b : ℕ) (m : ℚ) :
    Wn n b m = Bsum n m + ∑ s ∈ Icc 1 b, cH s * Hsum (qH s) n m := by
  rw [Wn_eq_sum_hinge, sum_add_distrib, Bsum]
  congr 1
  unfold Hsum
  simp_rw [mul_sum]
  exact sum_comm

lemma sum_odd (r : ℕ) : ∑ k ∈ range r, (2 * (k : ℚ) + 1) = (r : ℚ) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_even (r : ℕ) : ∑ k ∈ range r, (2 * (k : ℚ)) = (r : ℚ) * (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Shifting a hinge sum by `2qr` adds `r` hinges, all on their linear part. -/
lemma Hsum_shift {q m : ℚ} (hq : 0 ≤ q) (hm : -q ≤ m) (r K : ℕ) :
    Hsum q (r + K) (m + 2 * q * r) = Hsum q K m + r * m + (r : ℚ) ^ 2 * q := by
  unfold Hsum
  rw [sum_range_add]
  have h1 : ∑ k ∈ range r, max (m + 2 * q * r - (2 * k + 1) * q) 0 = r * m + (r : ℚ) ^ 2 * q := by
    have e : ∀ k ∈ range r, max (m + 2 * q * r - (2 * (k : ℚ) + 1) * q) 0 =
        (m + 2 * q * r) - q * (2 * (k : ℚ) + 1) := by
      intro k hk
      have hk' : (k : ℚ) + 1 ≤ r := by exact_mod_cast mem_range.1 hk
      rw [max_eq_left (by nlinarith)]; ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_odd, sum_const, card_range]
    simp only [nsmul_eq_mul]; ring
  rw [h1]
  have h2 : ∀ k ∈ range K, max (m + 2 * q * r - (2 * ((r + k : ℕ) : ℚ) + 1) * q) 0 =
      max (m - (2 * (k : ℚ) + 1) * q) 0 := by
    intro k _; push_cast; ring_nf
  rw [sum_congr rfl h2]; ring

/-- Hinges beyond `m` contribute nothing. -/
lemma Hsum_trunc {q m : ℚ} (hq : 0 ≤ q) {K K' : ℕ} (hKK : K ≤ K') (hm : m ≤ (2 * K + 1) * q) :
    Hsum q K' m = Hsum q K m := by
  unfold Hsum
  rw [← sum_range_add_sum_Ico _ hKK]
  have : ∑ k ∈ Ico K K', max (m - (2 * (k : ℚ) + 1) * q) 0 = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have : (K : ℚ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    rw [max_eq_right (by nlinarith)]
  rw [this, add_zero]

/-- Shifting the bluff part. -/
lemma Bsum_shift {m : ℚ} (hm1 : -2 ≤ m) {n h A : ℕ} (hm2 : m ≤ 2 * n) :
    Bsum (h + (n + A)) (m + 2 * h) = Bsum n m + A * (2 * n - m) + (A : ℚ) * (A - 1) := by
  unfold Bsum
  rw [sum_range_add]
  have h1 : ∑ k ∈ range h, max (2 * (k : ℚ) - (m + 2 * h)) 0 = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have : (k : ℚ) + 1 ≤ h := by exact_mod_cast mem_range.1 hk
    rw [max_eq_right (by linarith)]
  rw [h1, zero_add, sum_range_add]
  have h2 : ∀ k ∈ range n, max (2 * ((h + k : ℕ) : ℚ) - (m + 2 * h)) 0 =
      max (2 * (k : ℚ) - m) 0 := by
    intro k _; push_cast; ring_nf
  have h3 : ∀ k ∈ range A, max (2 * ((h + (n + k) : ℕ) : ℚ) - (m + 2 * h)) 0 =
      (2 * n - m) + 2 * (k : ℚ) := by
    intro k _
    push_cast
    have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    rw [max_eq_left (by linarith)]; ring
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_add_distrib, sum_even, sum_const, card_range]
  simp only [nsmul_eq_mul]; ring


/-! ### The shift identity -/

lemma two_qH {s : ℕ} (hs : 1 ≤ s) : 2 * qH s = ((s : ℚ) + 1) * ((s : ℚ) + 2) := by
  unfold qH
  split_ifs with h
  · subst h; norm_num
  · ring

lemma M_eq_qH {M : ℕ} (hF : Full b M) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (M : ℚ) = 2 * qH s * (eL M s : ℚ) := by
  rw [two_qH (mem_Icc.1 hs).1]
  have := eL_mul hF hb hs
  have : ((s + 1) * (s + 2) * eL M s : ℕ) = (M : ℚ) := by exact_mod_cast this
  rw [← this]; push_cast; ring

/-- **The shift identity**: with `μ = 2u_bL` whole and divisible by every `s + 2`,
`W_{n+L,b}(m + μ) = W_{n,b}(m) + V_b((n+L)(n+L-1) - n(n-1))` for `-1 ≤ m ≤ 2n`. -/
theorem Wn_shift (hb : 2 ≤ b) {M L : ℕ} (hM : (M : ℚ) = 2 * u b * L) (hF : Full b M) (n : ℕ)
    {m : ℚ} (hm1 : -1 ≤ m) (hm2 : m ≤ 2 * n) :
    Wn (n + L) b (m + M) = Wn n b m +
      aC b * (((n + L : ℕ) : ℚ) * ((n + L : ℕ) - 1) - (n : ℚ) * (n - 1)) := by
  have hu0 := u_pos b
  have hu1 := u_le_one b
  have huI := u_mul_uInv b
  -- `M = 2h` with `h ≤ L`
  have h4 : 4 ∣ M := hF 2 (mem_Icc.2 ⟨by norm_num, hb⟩)
  obtain ⟨h, hh⟩ : 2 ∣ M := dvd_trans (by norm_num) h4
  have hMh : (M : ℚ) = 2 * h := by rw [hh]; push_cast; ring
  have hML : M ≤ 2 * L := by
    have : (M : ℚ) ≤ 2 * L := by
      rw [hM]; have : (0 : ℚ) ≤ L := Nat.cast_nonneg L; nlinarith
    exact_mod_cast this
  have hhL : h ≤ L := by omega
  set A := L - h with hA
  have hnL : n + L = h + (n + A) := by omega
  have hAq : (A : ℚ) = L - h := by rw [hA]; push_cast [Nat.cast_sub hhL]; ring
  rw [Wn_split, Wn_split]
  -- the bluff part
  have hB : Bsum (n + L) (m + M) = Bsum n m + A * (2 * n - m) + (A : ℚ) * (A - 1) := by
    rw [hnL, hMh]; exact Bsum_shift (by linarith) hm2
  -- the value parts
  have hH : ∀ s ∈ Icc 1 b, cH s * Hsum (qH s) (n + L) (m + M) =
      cH s * Hsum (qH s) n m + m * ((M : ℚ) / 2 * (cH s / qH s)) +
        ((M : ℚ) ^ 2 / 4 * (cH s / qH s)) := by
    intro s hs
    have hq3 := qH_ge_three (mem_Icc.1 hs).1
    have hq0 : (0 : ℚ) ≤ qH s := by linarith
    have hMq := M_eq_qH hF hb hs
    set r := eL M s with hr
    have hrL : r + n ≤ n + L := by
      have h6 : 6 * r ≤ M := by
        have := eL_mul hF hb hs
        have : 6 ≤ (s + 1) * (s + 2) := by
          have := (mem_Icc.1 hs).1; nlinarith
        nlinarith
      omega
    have htr : Hsum (qH s) (n + L) (m + M) = Hsum (qH s) (r + n) (m + M) := by
      refine Hsum_trunc hq0 hrL ?_
      rw [hMq]; push_cast
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [htr, hMq, show 2 * qH s * (r : ℚ) = 2 * qH s * r from rfl,
      Hsum_shift hq0 (by linarith) r n]
    have hqne : qH s ≠ 0 := by linarith
    field_simp
    ring
  rw [hB, sum_congr rfl hH, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cH_div_qH (by omega)]
  push_cast
  have hh2 : (h : ℚ) = u b * L := by linarith
  rw [hAq, hMh, hh2]
  unfold aC
  linear_combination (m * u b * L + u b ^ 2 * L ^ 2 + L * m - L * u b * m + L ^ 2 * u b - L ^ 2 * u b ^ 2) * huI


/-! ### The least value of `W` -/

lemma cvx_mid {f : ℚ → ℚ} (hf : ConvexOn ℚ Set.univ f) {x y z : ℚ} (hxy : x < y) (hyz : y < z) :
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
  have hzx : 0 < z - x := by linarith
  have ha : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hzx.le
  have hb : 0 ≤ (y - x) / (z - x) := div_nonneg (by linarith) hzx.le
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  simp only [smul_eq_mul] at h
  have e : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hzx.le
  have e2 : (z - x) * ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) =
      (z - y) * f x + (y - x) * f z := by field_simp
  linarith

lemma Wn_zero_le {n b : ℕ} {y : ℚ} (hy : y ≤ 0) : Wn n b 0 ≤ Wn n b y := by
  rw [Wn_eq_sum_hinge, Wn_eq_sum_hinge]
  refine sum_le_sum fun k _ => add_le_add (max_le_max (by linarith) le_rfl) ?_
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (cH_pos s).le
  have := qH_ge_three (mem_Icc.1 hs).1
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_right (by nlinarith)]; exact le_max_right _ _

lemma Wn_mono {n b : ℕ} {x y : ℚ} (hx : 2 * (n : ℚ) - 2 ≤ x) (hxy : x ≤ y) :
    Wn n b x ≤ Wn n b y := by
  rw [Wn_eq_sum_hinge, Wn_eq_sum_hinge]
  refine sum_le_sum fun k hk => add_le_add ?_ ?_
  · have : (k : ℚ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl)
      (cH_pos s).le

lemma Wn_nonneg (n b : ℕ) (m : ℚ) : 0 ≤ Wn n b m := by
  rw [Wn_eq_sum_hinge]
  exact sum_nonneg fun k _ => add_nonneg (le_max_right _ _)
    (sum_nonneg fun s _ => mul_nonneg (cH_pos s).le (le_max_right _ _))

/-- The least value of `W_{n,b}` on `[0, 3n]`: in the upper-value form of Theorem 1, the total
value `n(n-1)V(n,b)`. -/
noncomputable def Tval (n b : ℕ) : ℚ := Wn n b (exists_min_Wn n b).choose

lemma Tval_isLeast (n b : ℕ) : IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Tval n b) :=
  (exists_min_Wn n b).choose_spec.2

/-- For `b ≥ 1`, `Tval n b` is the least amount to which the second player can hold the first,
summed over the deals (Theorem 1, upper-value form). -/
lemma Tval_isLeast_brValues {n : ℕ} (hb : 1 ≤ b) : IsLeast (brValues n b) (Tval n b) :=
  (isLeast_brValues_iff hb _).2 (Tval_isLeast n b)

lemma Tval_le {n b : ℕ} {m : ℚ} (h0 : 0 ≤ m) (h3 : m ≤ 3 * n) : Tval n b ≤ Wn n b m :=
  (Tval_isLeast n b).2 ⟨m, ⟨h0, h3⟩, rfl⟩

lemma Tval_le' {n b : ℕ} {m : ℚ} (h3 : m ≤ 3 * n) : Tval n b ≤ Wn n b m := by
  rcases le_total 0 m with h | h
  · exact Tval_le h h3
  · exact (Tval_le le_rfl (by positivity)).trans (Wn_zero_le h)

/-- **The shift of the least value**: `T(n+L) = T(n) + V_b((n+L)(n+L-1) - n(n-1))`. -/
theorem Tval_shift (hb : 2 ≤ b) {M L : ℕ} (hM : (M : ℚ) = 2 * u b * L) (hF : Full b M) (n : ℕ) :
    Tval (n + L) b = Tval n b +
      aC b * (((n + L : ℕ) : ℚ) * ((n + L : ℕ) - 1) - (n : ℚ) * (n - 1)) := by
  set α := aC b * (((n + L : ℕ) : ℚ) * ((n + L : ℕ) - 1) - (n : ℚ) * (n - 1)) with hα
  have hu1 := u_le_one b
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg M
  have hML : (M : ℚ) ≤ 2 * L := by rw [hM]; nlinarith [u_pos b]
  have hcast : ((n + L : ℕ) : ℚ) = n + L := by push_cast; ring
  have E : ∀ y : ℚ, -1 ≤ y → y ≤ 2 * n → Wn (n + L) b (y + M) = Wn n b y + α :=
    fun y h1 h2 => Wn_shift hb hM hF n h1 h2
  have LB : ∀ y : ℚ, -1 ≤ y → y ≤ 2 * n → Tval n b ≤ Wn n b y :=
    fun y _ h2 => Tval_le' (by linarith)
  refine IsLeast.unique (Tval_isLeast (n + L) b) ⟨?_, ?_⟩
  · obtain ⟨m₀, hm₀, hv⟩ := (Tval_isLeast n b).1
    have hm1 : Wn n b (min m₀ (2 * n)) = Tval n b := by
      rcases le_total m₀ (2 * n) with h | h
      · rw [min_eq_left h, hv]
      · rw [min_eq_right h]
        refine le_antisymm ?_ (Tval_le (by positivity) (by linarith))
        rw [← hv]; exact Wn_mono (by linarith) h
    refine ⟨min m₀ (2 * n) + M, ⟨?_, ?_⟩, ?_⟩
    · have := le_min hm₀.1 (by positivity : (0 : ℚ) ≤ 2 * n); linarith
    · rw [hcast]; have := min_le_right m₀ (2 * n); linarith
    · rw [E _ (by have := le_min hm₀.1 (by positivity : (0 : ℚ) ≤ 2 * n); linarith)
        (min_le_right _ _), hm1]
  · rintro _ ⟨x, -, rfl⟩
    have hcv := thm1_convex (n + L) b
    set g := Wn (n + L) b with hg
    rcases lt_or_ge x (M - 1) with hx | hx
    · -- left of the window
      have hm := cvx_mid hcv hx (show (M : ℚ) - 1 < M by linarith)
      have e1 := E (-1) le_rfl (by linarith)
      have e0 := E 0 (by norm_num) (by linarith)
      rw [show (-1 : ℚ) + M = M - 1 by ring] at e1
      rw [zero_add] at e0
      have hle : g M ≤ g (M - 1) := by
        rw [e1, e0]; linarith [Wn_zero_le (n := n) (b := b) (show (-1 : ℚ) ≤ 0 by norm_num)]
      have : g (M - 1) ≤ g x := by nlinarith
      have := LB (-1) le_rfl (by linarith)
      linarith
    rcases le_or_gt x (M + 2 * n) with hx' | hx'
    · -- inside the window
      have := E (x - M) (by linarith) (by linarith)
      rw [sub_add_cancel] at this
      rw [this]; linarith [LB (x - M) (by linarith) (by linarith)]
    · -- right of the window
      have hm := cvx_mid hcv (show (M : ℚ) + 2 * n - 1 < M + 2 * n by linarith) hx'
      have e1 := E (2 * n - 1) (by linarith) (by linarith)
      have e0 := E (2 * n) (by linarith) le_rfl
      rw [show 2 * (n : ℚ) - 1 + M = M + 2 * n - 1 by ring] at e1
      rw [show 2 * (n : ℚ) + M = M + 2 * n by ring] at e0
      have hle : g (M + 2 * n - 1) ≤ g (M + 2 * n) := by
        rw [e1, e0]; linarith [Wn_mono (n := n) (b := b) (x := 2 * n - 1) (y := 2 * n)
          (by linarith) (by linarith)]
      have : g (M + 2 * n) ≤ g x := by nlinarith
      have := LB (2 * n) (by linarith) le_rfl
      linarith

/-! ### The correction `κ_b` -/

/-- `κ_b(n) = n(n-1)(V(n,b) - V_b)`, with `n(n-1)V(n,b) = Tval n b` (upper-value form). -/
noncomputable def kappa (b n : ℕ) : ℚ := Tval n b - (n : ℚ) * (n - 1) * aC b

lemma Tval_zero (b : ℕ) : Tval 0 b = 0 := by
  have h := Tval_le (n := 0) (b := b) le_rfl (by simp)
  have h2 : Wn 0 b 0 = 0 := by simp [Wn]
  have h3 := (Tval_isLeast 0 b).1
  obtain ⟨m, -, hm⟩ := h3
  rw [← hm]; simp [Wn]

lemma Tval_one (b : ℕ) : Tval 1 b = 0 := by
  have h := Tval_le (n := 1) (b := b) le_rfl (by norm_num)
  have h2 : Wn 1 b 0 = 0 := by
    rw [Wn_split]
    simp only [Bsum, Hsum, sum_range_one]
    norm_num
    refine sum_eq_zero fun s hs => ?_
    have := qH_ge_three (mem_Icc.1 hs).1
    rw [max_eq_right (by linarith), mul_zero]
  obtain ⟨m, -, hm⟩ := (Tval_isLeast 1 b).1
  have := Wn_nonneg 1 b m
  linarith

/-- The period: `κ_b(n + L) = κ_b(n)` for every `n`, for every positive `L` such that each
`L t_s` is a whole number. -/
theorem kappa_shift_of (hb : 2 ≤ b) {L : ℕ} (hL : ∀ s ∈ Icc 1 b, ∃ z : ℤ, tC b s * L = z)
    (n : ℕ) : kappa b (n + L) = kappa b n := by
  obtain ⟨M, hM, hF⟩ := exists_M (by omega) hL
  unfold kappa
  rw [Tval_shift hb hM hF n]
  ring

theorem kappa_shift (hb : 2 ≤ b) (n : ℕ) : kappa b (n + Lb b) = kappa b n :=
  kappa_shift_of hb ((Lb_dvd_iff b _).1 dvd_rfl) n

theorem kappa_mod (hb : 2 ≤ b) (n : ℕ) : kappa b n = kappa b (n % Lb b) := by
  conv_lhs => rw [← Nat.mod_add_div n (Lb b)]
  induction n / Lb b with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, kappa_shift hb, ih]

/-- **Theorem `thm:period`** (general part, upper-value form): for `b ≥ 2`,
`κ_b(n + L_b) = κ_b(n)` for every `n ≥ 2`, and `κ_b(n) = 0` if `n ≡ 0` or `1 (mod L_b)`. -/
theorem thm_period_general (hb : 2 ≤ b) :
    (∀ n, 2 ≤ n → kappa b (n + Lb b) = kappa b n) ∧
      (∀ n, 2 ≤ n → (n % Lb b = 0 ∨ n % Lb b = 1) → kappa b n = 0) := by
  refine ⟨fun n _ => kappa_shift hb n, fun n _ h => ?_⟩
  rw [kappa_mod hb]
  rcases h with h | h <;> rw [h] <;> simp [kappa, Tval_zero, Tval_one]

end KNGaps.NewmanPeriod
