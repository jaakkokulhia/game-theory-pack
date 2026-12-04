import KuhnLean.VonNeumann.Value

/-!
# Proposition 1, Theorem 7 and Corollary 2: bounds and closed formulas for the value

`n(n-1)V(n)` is the least value of `U_n` on `[0, n]` (Theorem 2, `theorem2`).  We write
`halfSum N x = ∑_{k<N} (2x - 2k - 1)⁺`, so that (Lemma 10 of the note, `lem:lattice`)
`U_n(C) = halfSum (n-1) x + b · halfSum n y` with `x = n - 1/2 - (b+2)C/2` and `y = C/2`
(`Un_eq_halfSum`), and `halfSum N x = x² - dist(x, ℤ)²` for `-1/2 ≤ x ≤ N + 1/2`.
-/

namespace VonNeumann.Closed

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The lattice lemma -/

/-- `∑_{k=1}^{N} 2(x - k + 1/2)⁺`, written as `∑_{k<N} (2x - 2k - 1)⁺`. -/
def halfSum (N : ℕ) (x : K) : K := ∑ k ∈ range N, max (2 * x - 2 * k - 1) 0

lemma sum_range_lin (a : ℕ) (x : K) :
    ∑ k ∈ range a, (2 * x - 2 * k - 1) = 2 * a * x - (a : K) ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih]; push_cast; ring

lemma halfSum_nonneg (N : ℕ) (x : K) : 0 ≤ halfSum N x :=
  sum_nonneg fun _ _ => le_max_right _ _

lemma halfSum_ge_nat {N a : ℕ} (ha : a ≤ N) (x : K) : 2 * a * x - (a : K) ^ 2 ≤ halfSum N x := by
  rw [← sum_range_lin]
  calc _ ≤ ∑ k ∈ range a, max (2 * x - 2 * k - 1) 0 := sum_le_sum fun k _ => le_max_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ha)
        (fun _ _ _ => le_max_right _ _)

/-- Every integer `a` gives the lower bound `2ax - a² ≤ halfSum N x` when
`-1/2 ≤ x ≤ N + 1/2`. -/
lemma halfSum_ge (N : ℕ) {x : K} (h0 : -1 / 2 ≤ x) (h1 : x ≤ N + 1 / 2) (a : ℤ) :
    2 * a * x - (a : K) ^ 2 ≤ halfSum N x := by
  rcases lt_or_ge a 0 with ha | ha
  · have : (a : K) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    nlinarith [halfSum_nonneg N x]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    push_cast
    rcases le_or_gt m N with hm | hm
    · exact halfSum_ge_nat hm x
    · have hmN : (N : K) + 1 ≤ m := by exact_mod_cast hm
      nlinarith [halfSum_ge_nat (le_refl N) x,
        mul_nonneg (show (0 : K) ≤ m - N by linarith) (show (0 : K) ≤ m + N - 2 * x by linarith)]

/-- At a nearest whole number `a ∈ [0, N]` the bound is attained. -/
lemma halfSum_eq {N a : ℕ} (ha : a ≤ N) {x : K} (h0 : (a : K) - 1 / 2 ≤ x)
    (h1 : x ≤ a + 1 / 2) : halfSum N x = 2 * a * x - (a : K) ^ 2 := by
  unfold halfSum
  rw [← sum_range_add_sum_Ico _ ha, ← sum_range_lin]
  have e1 : ∑ k ∈ range a, max (2 * x - 2 * k - 1) 0 = ∑ k ∈ range a, (2 * x - 2 * k - 1) :=
    sum_congr rfl fun k hk => by
      have : (k : K) + 1 ≤ a := by exact_mod_cast (mem_range.1 hk)
      exact max_eq_left (by linarith)
  have e2 : ∑ k ∈ Ico a N, max (2 * x - 2 * (k : K) - 1) 0 = 0 :=
    sum_eq_zero fun k hk => by
      have : (a : K) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
      exact max_eq_right (by linarith)
  rw [e1, e2, add_zero]

section floor

variable [FloorRing K]

/-- `halfSum N x = x² - dist(x, ℤ)²` in the form: some whole number `a ≤ N` within `1/2` of `x`
attains the bound. -/
lemma exists_halfSum_eq (N : ℕ) {x : K} (h0 : -1 / 2 ≤ x) (h1 : x ≤ N + 1 / 2) :
    ∃ a : ℕ, a ≤ N ∧ (a : K) - 1 / 2 ≤ x ∧ x ≤ a + 1 / 2 ∧
      halfSum N x = 2 * a * x - (a : K) ^ 2 := by
  have hf0 : 0 ≤ ⌊x + 1 / 2⌋ := Int.floor_nonneg.2 (by linarith)
  have fl := Int.floor_le (x + 1 / 2)
  have lt := Int.lt_floor_add_one (x + 1 / 2)
  rcases le_or_gt ⌊x + 1 / 2⌋ N with h | h
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hf0
    rw [ha] at fl lt h
    push_cast at fl lt
    have haN : a ≤ N := by exact_mod_cast h
    exact ⟨a, haN, by linarith, by linarith, halfSum_eq haN (by linarith) (by linarith)⟩
  · have : ((N : ℤ) : K) + 1 ≤ (⌊x + 1 / 2⌋ : K) := by exact_mod_cast h
    push_cast at this
    exact ⟨N, le_rfl, by linarith, by linarith, halfSum_eq le_rfl (by linarith) (by linarith)⟩

lemma halfSum_le_sq (N : ℕ) {x : K} (h0 : -1 / 2 ≤ x) (h1 : x ≤ N + 1 / 2) :
    halfSum N x ≤ x ^ 2 := by
  obtain ⟨a, -, -, -, h⟩ := exists_halfSum_eq N h0 h1
  rw [h]; nlinarith [sq_nonneg (x - a)]

end floor

/-- `U_n(C) = halfSum (n-1) (n - 1/2 - (b+2)C/2) + b · halfSum n (C/2)`. -/
lemma Un_eq_halfSum (n : ℕ) (b C : K) :
    Un n b C = halfSum (n - 1) ((n : K) - 1 / 2 - (b + 2) * C / 2) + b * halfSum n (C / 2) := by
  unfold Un halfSum
  congr 1
  · refine sum_nbij' (fun i => n - 1 - i) (fun k => n - 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro i hi; simp only [mem_Icc] at hi; omega
    · intro i hi; simp only [mem_range] at hi; omega
    · intro i hi
      simp only [mem_Icc] at hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
  · congr 1
    exact sum_congr rfl fun j _ => by congr 1; ring

/-! ### Proposition 1 -/

/-- The point `C* = (b+2)(2n-1)/((b+1)(b+4))` of the proof of Proposition 1. -/
lemma Un_le_bound [FloorRing K] {b : K} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    Un n b ((b + 2) * (2 * n - 1) / ((b + 1) * (b + 4))) ≤
      b * (2 * n - 1) ^ 2 / (4 * ((b + 1) * (b + 4))) := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  set C := (b + 2) * (2 * n - 1) / ((b + 1) * (b + 4)) with hC
  have hCD : C * ((b + 1) * (b + 4)) = (b + 2) * (2 * n - 1) := by
    rw [hC]; field_simp
  have hx : (n : K) - 1 / 2 - (b + 2) * C / 2 = b * (2 * n - 1) / (2 * ((b + 1) * (b + 4))) := by
    field_simp; rw [hC]; field_simp; ring
  have hx0 : 0 ≤ b * (2 * n - 1) / (2 * ((b + 1) * (b + 4))) := by
    apply div_nonneg _ (by positivity); nlinarith
  have hC0 : 0 ≤ C := by rw [hC]; apply div_nonneg _ hD.le; nlinarith
  rw [Un_eq_halfSum, hx]
  have hn1 : ((n - 1 : ℕ) : K) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have e1 := halfSum_le_sq (n - 1) (x := b * (2 * n - 1) / (2 * ((b + 1) * (b + 4))))
    (by linarith) (by rw [hn1, ← hx]; nlinarith)
  have e2 := halfSum_le_sq n (x := C / 2) (by linarith) (by
    have : C ≤ n := by
      rw [hC, div_le_iff₀ hD]
      nlinarith [mul_nonneg (show (0 : K) ≤ n by linarith) (mul_nonneg hb.le hb.le),
        mul_nonneg (show (0 : K) ≤ n by linarith) hb.le]
    linarith)
  calc _ ≤ (b * (2 * n - 1) / (2 * ((b + 1) * (b + 4)))) ^ 2 + b * (C / 2) ^ 2 :=
        add_le_add e1 (mul_le_mul_of_nonneg_left e2 hb.le)
    _ = _ := by rw [hC]; field_simp; ring

lemma bound_mem {b : K} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    (b + 2) * (2 * n - 1) / ((b + 1) * (b + 4)) ∈ Set.Icc (0 : K) n := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  constructor
  · apply div_nonneg _ hD.le; nlinarith
  · rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg (show (0 : K) ≤ n by linarith) (mul_nonneg hb.le hb.le),
      mul_nonneg (show (0 : K) ≤ n by linarith) hb.le]

/-- **Proposition 1** (first part): for every bet `b > 0` and every `n ≥ 1` (the note: `n ≥ 2`),
the least value `v = n(n-1)V(n)` of `U_n` on `[0, n]` is at most
`b(2n-1)²/(4(b+1)(b+4))`. -/
theorem prop_bound [FloorRing K] {b : K} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) {v : K}
    (hv : IsLeast (Un n b '' Set.Icc 0 n) v) :
    v ≤ b * (2 * n - 1) ^ 2 / (4 * ((b + 1) * (b + 4))) :=
  (hv.2 ⟨_, bound_mem hb hn, rfl⟩).trans (Un_le_bound hb hn)

/-! ### `n(n-1)V(n)` and `κ_b` for a real bet -/

lemma exists_isLeast_Un {b : K} (hb : 0 < b) (n : ℕ) : ∃ v, IsLeast (Un n b '' Set.Icc 0 n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨0, by simp, by simp [Un_zero]⟩, by rintro _ ⟨C, _, rfl⟩; simp [Un_zero]⟩
  · obtain ⟨C₀, -, h⟩ := exists_isBreak_isLeast hb hn
    exact ⟨_, h⟩

/-- `n(n-1)V(n)`: the least value of `U_n` on `[0, n]` (Theorem 2). -/
noncomputable def valueSum (n : ℕ) (b : ℝ) : ℝ := sInf (Un n b '' Set.Icc 0 n)

lemma isLeast_valueSum {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IsLeast (Un n b '' Set.Icc 0 n) (valueSum n b) := by
  obtain ⟨v, hv⟩ := exists_isLeast_Un hb n
  rwa [valueSum, hv.csInf_eq]

/-- **`κ_b(r)`** for a whole-number bet `b` (Theorem 2 of the note):
`κ_b(r) = n(n-1)V(n) - b n(n-1)/((b+1)(b+4))` at `n = r mod L`.  By `valueSum_eq_kappa` the same
holds at every `n ≡ r (mod L)`. -/
noncomputable def kappaB (b r : ℕ) : ℝ :=
  valueSum (r % kappaPeriod b) b - mainTerm (r % kappaPeriod b) (b : ℝ)

/-- `n(n-1)V(n) = b n(n-1)/((b+1)(b+4)) + κ_b(n mod L)` for every `n` (whole-number bet `b ≥ 1`). -/
theorem valueSum_eq_kappa {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    valueSum n b = mainTerm n (b : ℝ) + kappaB b (n % kappaPeriod b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set L := kappaPeriod b
  have key : ∀ s r, valueSum (r + L * s) b - mainTerm (r + L * s) (b : ℝ) =
      valueSum r b - mainTerm r (b : ℝ) := by
    intro s r
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← ih, show r + L * (s + 1) = r + L * s + L by ring]
      exact kappa_periodic hb _ (isLeast_valueSum hb' _) (isLeast_valueSum hb' _)
  rw [kappaB, Nat.mod_mod, ← key (n / L) (n % L), Nat.mod_add_div]
  ring

/-- **Proposition 1** (second part): `κ_b(r) ≤ b/(4(b+1)(b+4))` for every whole-number bet
`b ≥ 1` and every `r`. -/
theorem kappa_le {b : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    kappaB b r ≤ b / (4 * ((b + 1) * (b + 4))) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hL : 1 ≤ kappaPeriod b := by
    have := (dp_dt b).2
    rcases Nat.eq_zero_or_pos (kappaPeriod b) with h | h
    · rw [h] at this; nlinarith
    · exact h
  set n := r % kappaPeriod b + kappaPeriod b
  have hn : 1 ≤ n := by omega
  have h := valueSum_eq_kappa hb n
  have hmod : n % kappaPeriod b = r % kappaPeriod b := by simp [n]
  rw [hmod] at h
  have hk : kappaB b (r % kappaPeriod b) = kappaB b r := by rw [kappaB, kappaB, Nat.mod_mod]
  have hbd := prop_bound hb' hn (isLeast_valueSum hb' n)
  rw [h, hk, mainTerm] at hbd
  have hD : (0 : ℝ) < (b + 1) * (b + 4) := by positivity
  have e : (b : ℝ) * (2 * n - 1) ^ 2 / (4 * ((b + 1) * (b + 4))) =
      b * n * (n - 1) / ((b + 1) * (b + 4)) + b / (4 * ((b + 1) * (b + 4))) := by
    field_simp; ring
  linarith

/-! ### Theorem 7: the closed formula -/

section closed

variable [FloorRing K]

/-- `h_t = b(c - tD/(b+2))² + D φ_t(1 - φ_t)` with `φ_t = {bt/(b+2)}`, `c = n - 1/2`,
`D = (b+1)(b+4)`. -/
def hT (n : ℕ) (b : K) (t : ℤ) : K :=
  b * ((n : K) - 1 / 2 - t * ((b + 1) * (b + 4)) / (b + 2)) ^ 2 +
    (b + 1) * (b + 4) * (Int.fract (b * t / (b + 2)) * (1 - Int.fract (b * t / (b + 2))))

/-- `v_p = b(c - pD/b)² + bD ψ_p(1 - ψ_p)` with `ψ_p = {2p/b}`. -/
def vP (n : ℕ) (b : K) (p : ℤ) : K :=
  b * ((n : K) - 1 / 2 - p * ((b + 1) * (b + 4)) / b) ^ 2 +
    b * ((b + 1) * (b + 4)) * (Int.fract (2 * p / b) * (1 - Int.fract (2 * p / b)))

/-- The numbers `h_t` and `v_p`; `M_n` is their least element. -/
def closedSet (n : ℕ) (b : K) : Set K := Set.range (hT n b) ∪ Set.range (vP n b)

/-- The line of the lattice point `(X, Y)`: `2xX - X² + b(2yY - Y²)` with
`x = n - 1/2 - (b+2)C/2` and `y = C/2`, so that `q(P) - q(P - (X,Y))` at `P = (x, y)`. -/
def latL (n : ℕ) (b : K) (X Y : ℤ) (C : K) : K :=
  2 * ((n : K) - 1 / 2 - (b + 2) * C / 2) * X - (X : K) ^ 2 + b * (2 * (C / 2) * Y - (Y : K) ^ 2)

variable {n : ℕ} {b : K}

lemma latL_le (hb : 0 ≤ b) (hn : 1 ≤ n) {C : K} (hC0 : 0 ≤ C) (hC : (b + 2) * C ≤ 2 * n)
    (X Y : ℤ) : latL n b X Y C ≤ Un n b C := by
  have hn1 : ((n - 1 : ℕ) : K) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [Un_eq_halfSum, latL]
  have e1 := halfSum_ge (n - 1) (x := (n : K) - 1 / 2 - (b + 2) * C / 2) (by linarith)
    (by rw [hn1]; nlinarith) X
  have e2 := halfSum_ge n (x := C / 2) (by linarith) (by nlinarith) Y
  nlinarith [mul_le_mul_of_nonneg_left e2 hb]

lemma latL_eq {C : K} (X Y : ℤ) (hX0 : (0 : K) ≤ X) (hX1 : (X : K) + 1 ≤ n) (hY0 : (0 : K) ≤ Y)
    (hY1 : (Y : K) ≤ n) (hx1 : (X : K) - 1 / 2 ≤ (n : K) - 1 / 2 - (b + 2) * C / 2)
    (hx2 : (n : K) - 1 / 2 - (b + 2) * C / 2 ≤ X + 1 / 2) (hy1 : (Y : K) - 1 / 2 ≤ C / 2)
    (hy2 : C / 2 ≤ Y + 1 / 2) : Un n b C = latL n b X Y C := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ X by exact_mod_cast hX0)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ Y by exact_mod_cast hY0)
  push_cast at *
  have ha : a ≤ n - 1 := by
    have : a + 1 ≤ n := by exact_mod_cast hX1
    omega
  have he : e ≤ n := by exact_mod_cast hY1
  rw [Un_eq_halfSum, halfSum_eq ha hx1 hx2, halfSum_eq he hy1 hy2, latL]
  push_cast; ring

omit [FloorRing K] in
lemma latL_sub (X Y : ℤ) (C C' : K) :
    latL n b X Y C - latL n b X Y C' = (C - C') * (b * Y - (b + 2) * X) := by
  unfold latL; ring

omit [FloorRing K] in
lemma row_identity (hb : 0 < b) (X t : ℤ) (θ : K) (hθ : (X : K) + θ = b * t / (b + 2)) (C : K) :
    (1 - θ) * latL n b X t C + θ * latL n b (X + 1) t C =
      (b * ((n : K) - 1 / 2) ^ 2 - (b * ((n : K) - 1 / 2 - t * ((b + 1) * (b + 4)) / (b + 2)) ^ 2
        + (b + 1) * (b + 4) * (θ * (1 - θ)))) / ((b + 1) * (b + 4)) := by
  have hX : (X : K) = b * t / (b + 2) - θ := by linarith
  have hb2 : b + 2 ≠ 0 := by positivity
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  unfold latL
  push_cast
  rw [hX]
  field_simp
  ring

omit [FloorRing K] in
lemma col_identity (hb : 0 < b) (p Y : ℤ) (θ : K) (hθ : (Y : K) + θ = (b + 2) * p / b) (C : K) :
    (1 - θ) * latL n b p Y C + θ * latL n b p (Y + 1) C =
      (b * ((n : K) - 1 / 2) ^ 2 - (b * ((n : K) - 1 / 2 - p * ((b + 1) * (b + 4)) / b) ^ 2
        + b * ((b + 1) * (b + 4)) * (θ * (1 - θ)))) / ((b + 1) * (b + 4)) := by
  have hY : (Y : K) = (b + 2) * p / b - θ := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  unfold latL
  push_cast
  rw [hY]
  field_simp
  ring

omit [IsStrictOrderedRing K] in
lemma theta_fract {u : K} {X : ℤ} (h0 : (X : K) ≤ u) (h1 : u ≤ X + 1) :
    (u - X) * (1 - (u - X)) = Int.fract u * (1 - Int.fract u) := by
  rcases lt_or_eq_of_le h1 with h | h
  · have : ⌊u⌋ = X := Int.floor_eq_iff.2 ⟨h0, h⟩
    rw [Int.fract, this]
  · rw [h, show (X : K) + 1 = ((X + 1 : ℤ) : K) by push_cast; ring, Int.fract_intCast]
    push_cast; ring

lemma fract_col (hb : 0 < b) (p : ℤ) : Int.fract ((b + 2) * p / b) = Int.fract (2 * p / b) := by
  rw [show (b + 2) * p / b = (p : K) + 2 * p / b by field_simp, Int.fract_intCast_add]

/-- The lower bound of Theorem 7 on `[0, 2n/(b+2)]`, from row `t`. -/
lemma row_lower (hb : 0 < b) (hn : 1 ≤ n) {C : K} (hC0 : 0 ≤ C) (hC : (b + 2) * C ≤ 2 * n)
    (t : ℤ) : b * ((n : K) - 1 / 2) ^ 2 - hT n b t ≤ (b + 1) * (b + 4) * Un n b C := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  set u := b * t / (b + 2)
  have hθ : (⌊u⌋ : K) + Int.fract u = u := Int.floor_add_fract u
  have id := row_identity (n := n) hb ⌊u⌋ t (Int.fract u) hθ C
  have l1 := latL_le hb.le hn hC0 hC ⌊u⌋ t
  have l2 := latL_le hb.le hn hC0 hC (⌊u⌋ + 1) t
  have f0 := Int.fract_nonneg u
  have f1 := Int.fract_lt_one u
  have comb : (1 - Int.fract u) * latL n b ⌊u⌋ t C + Int.fract u * latL n b (⌊u⌋ + 1) t C ≤
      Un n b C := by nlinarith
  rw [id, div_le_iff₀ hD] at comb
  unfold hT
  linarith

/-- The lower bound of Theorem 7 on `[0, 2n/(b+2)]`, from column `p`. -/
lemma col_lower (hb : 0 < b) (hn : 1 ≤ n) {C : K} (hC0 : 0 ≤ C) (hC : (b + 2) * C ≤ 2 * n)
    (p : ℤ) : b * ((n : K) - 1 / 2) ^ 2 - vP n b p ≤ (b + 1) * (b + 4) * Un n b C := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  set s := (b + 2) * p / b
  have hθ : (⌊s⌋ : K) + Int.fract s = s := Int.floor_add_fract s
  have id := col_identity (n := n) hb p ⌊s⌋ (Int.fract s) hθ C
  have l1 := latL_le hb.le hn hC0 hC p ⌊s⌋
  have l2 := latL_le hb.le hn hC0 hC p (⌊s⌋ + 1)
  have f0 := Int.fract_nonneg s
  have f1 := Int.fract_lt_one s
  have comb : (1 - Int.fract s) * latL n b p ⌊s⌋ C + Int.fract s * latL n b p (⌊s⌋ + 1) C ≤
      Un n b C := by nlinarith
  rw [id, div_le_iff₀ hD] at comb
  unfold vP
  rw [← fract_col hb p]
  linarith

/-- The lower bound of Theorem 7 on all of `[0, n]`: `D U_n(C) ≥ bc² - y` for every `y` among
the `h_t` and `v_p`. -/
lemma closed_lower (hb : 0 < b) (hn : 1 ≤ n) {C : K} (hC : C ∈ Set.Icc (0 : K) n) {y : K}
    (hy : y ∈ closedSet n b) : b * ((n : K) - 1 / 2) ^ 2 - y ≤ (b + 1) * (b + 4) * Un n b C := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  have hb2 : 0 < b + 2 := by linarith
  have base : ∀ C' : K, 0 ≤ C' → (b + 2) * C' ≤ 2 * n →
      b * ((n : K) - 1 / 2) ^ 2 - y ≤ (b + 1) * (b + 4) * Un n b C' := fun C' h0 h1 => by
    rcases hy with ⟨t, rfl⟩ | ⟨p, rfl⟩
    · exact row_lower hb hn h0 h1 t
    · exact col_lower hb hn h0 h1 p
  by_cases h : (b + 2) * C ≤ 2 * n
  · exact base C hC.1 h
  · push Not at h
    set C' := 2 * n / (b + 2)
    have hC' : (b + 2) * C' = 2 * n := by simp only [C']; field_simp
    refine (base C' (by positivity) hC'.le).trans ?_
    have := Un_mono_right (n := n) hb.le (C := C') (C' := C) hC'.ge (by nlinarith)
    exact mul_le_mul_of_nonneg_left this hD.le

/-! #### Attainment at an interior minimiser -/

omit [FloorRing K] in
lemma int_range {z : ℤ} {m : ℕ} (h0 : (-1 : K) < z) (h1 : (z : K) < m) :
    (0 : K) ≤ z ∧ (z : K) + 1 ≤ m := by
  have a : (-1 : ℤ) < z := by exact_mod_cast h0
  have c : z < (m : ℤ) := by exact_mod_cast h1
  exact ⟨by exact_mod_cast (show (0 : ℤ) ≤ z by omega),
    by exact_mod_cast (show z + 1 ≤ (m : ℤ) by omega)⟩

/-- Near a point with `0 < C < 2n/(b+2)`, every lattice point within `1/2` in both coordinates
is in range, and its line attains `U_n`. -/
lemma latL_eq_near (hn : 1 ≤ n) {C : K} (hb : 0 < b) (hC0 : 0 < C) (hC1 : (b + 2) * C < 2 * n)
    (X Y : ℤ) (hx1 : (X : K) - 1 / 2 ≤ (n : K) - 1 / 2 - (b + 2) * C / 2)
    (hx2 : (n : K) - 1 / 2 - (b + 2) * C / 2 ≤ X + 1 / 2) (hy1 : (Y : K) - 1 / 2 ≤ C / 2)
    (hy2 : C / 2 ≤ Y + 1 / 2) : Un n b C = latL n b X Y C := by
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  have hCn : C < n := by nlinarith
  obtain ⟨a1, a2⟩ := int_range (K := K) (z := X) (m := n) (by linarith) (by nlinarith)
  obtain ⟨b1, b2⟩ := int_range (K := K) (z := Y) (m := n + 1) (by linarith)
    (by push_cast; linarith)
  push_cast at b2
  exact latL_eq X Y a1 a2 b1 (by linarith) hx1 hx2 hy1 hy2

lemma local_left (hb : 0 < b) (hn : 1 ≤ n) {C₀ : K}
    (hmin : ∀ C ∈ Set.Icc (0 : K) n, Un n b C₀ ≤ Un n b C) (hC0 : 0 < C₀)
    (hC1 : (b + 2) * C₀ < 2 * n) (X Y : ℤ)
    (hx1 : (X : K) - 1 / 2 ≤ (n : K) - 1 / 2 - (b + 2) * C₀ / 2)
    (hx2 : (n : K) - 1 / 2 - (b + 2) * C₀ / 2 < X + 1 / 2) (hy1 : (Y : K) - 1 / 2 < C₀ / 2)
    (hy2 : C₀ / 2 ≤ Y + 1 / 2) : b * Y - (b + 2) * X ≤ 0 := by
  by_contra hσ
  push Not at hσ
  have hb2 : 0 < b + 2 := by linarith
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  set g := ((X : K) + 1 / 2 - ((n : K) - 1 / 2 - (b + 2) * C₀ / 2)) / (b + 2)
  have hg : (b + 2) * g = (X : K) + 1 / 2 - ((n : K) - 1 / 2 - (b + 2) * C₀ / 2) := by
    simp only [g]; field_simp
  set ε := min (min g (C₀ / 2 - Y + 1 / 2)) (C₀ / 2)
  have hε : 0 < ε := lt_min (lt_min (div_pos (by linarith) hb2) (by linarith)) (by linarith)
  have hε1 : ε ≤ g := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ C₀ / 2 - Y + 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ C₀ / 2 := min_le_right _ _
  have hbe : (b + 2) * ε ≤ (b + 2) * g := mul_le_mul_of_nonneg_left hε1 hb2.le
  have e0 := latL_eq_near hn hb hC0 hC1 X Y hx1 hx2.le hy1.le hy2
  have e1 := latL_eq_near (C := C₀ - ε) hn hb (by linarith) (by nlinarith) X Y
    (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  have hm := hmin (C₀ - ε) ⟨by linarith, by nlinarith⟩
  have hs := latL_sub (n := n) (b := b) X Y C₀ (C₀ - ε)
  nlinarith [mul_pos hε hσ]

lemma local_right (hb : 0 < b) (hn : 1 ≤ n) {C₀ : K}
    (hmin : ∀ C ∈ Set.Icc (0 : K) n, Un n b C₀ ≤ Un n b C) (hC0 : 0 < C₀)
    (hC1 : (b + 2) * C₀ < 2 * n) (X Y : ℤ)
    (hx1 : (X : K) - 1 / 2 < (n : K) - 1 / 2 - (b + 2) * C₀ / 2)
    (hx2 : (n : K) - 1 / 2 - (b + 2) * C₀ / 2 ≤ X + 1 / 2) (hy1 : (Y : K) - 1 / 2 ≤ C₀ / 2)
    (hy2 : C₀ / 2 < Y + 1 / 2) : 0 ≤ b * Y - (b + 2) * X := by
  by_contra hσ
  push Not at hσ
  have hb2 : 0 < b + 2 := by linarith
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  set g := (((n : K) - 1 / 2 - (b + 2) * C₀ / 2) - (X - 1 / 2)) / (b + 2)
  have hg : (b + 2) * g = ((n : K) - 1 / 2 - (b + 2) * C₀ / 2) - (X - 1 / 2) := by
    simp only [g]; field_simp
  set ε := min (min g (Y + 1 / 2 - C₀ / 2)) ((2 * n - (b + 2) * C₀) / (2 * (b + 2)))
  have hε : 0 < ε := lt_min (lt_min (div_pos (by linarith) hb2) (by linarith))
    (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ g := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ Y + 1 / 2 - C₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (2 * n - (b + 2) * C₀) / (2 * (b + 2)) := min_le_right _ _
  have hε3' : 2 * ((b + 2) * ε) ≤ 2 * n - (b + 2) * C₀ := by
    have := mul_le_mul_of_nonneg_left hε3 (show (0 : K) ≤ 2 * (b + 2) by linarith)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hbe : (b + 2) * ε ≤ (b + 2) * g := mul_le_mul_of_nonneg_left hε1 hb2.le
  have e0 := latL_eq_near hn hb hC0 hC1 X Y hx1.le hx2 hy1 hy2.le
  have e1 := latL_eq_near (C := C₀ + ε) hn hb (by linarith) (by nlinarith) X Y
    (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  have hm := hmin (C₀ + ε) ⟨by linarith, by nlinarith⟩
  have hs := latL_sub (n := n) (b := b) X Y (C₀ + ε) C₀
  nlinarith [mul_pos hε (show 0 < -(b * Y - (b + 2) * X) by linarith)]

lemma row_attain (hb : 0 < b) {C : K} (X Y : ℤ) (hσ1 : 0 ≤ b * Y - (b + 2) * X)
    (hσ2 : b * Y - (b + 2) * (X + 1) ≤ 0) (h1 : Un n b C = latL n b X Y C)
    (h2 : Un n b C = latL n b (X + 1) Y C ∨ b * Y - (b + 2) * X = 0) :
    (b + 1) * (b + 4) * Un n b C = b * ((n : K) - 1 / 2) ^ 2 - hT n b Y := by
  have hb2 : 0 < b + 2 := by linarith
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  set u := b * Y / (b + 2) with hu
  have hu0 : (X : K) ≤ u := by rw [hu, le_div_iff₀ hb2]; linarith
  have hu1 : u ≤ X + 1 := by rw [hu, div_le_iff₀ hb2]; linarith
  have id := row_identity (n := n) hb X Y (u - X) (by ring) C
  have tf := theta_fract hu0 hu1
  have comb : (1 - (u - X)) * latL n b X Y C + (u - X) * latL n b (X + 1) Y C = Un n b C := by
    rcases h2 with h2 | h2
    · rw [← h1, ← h2]; ring
    · have : u - X = 0 := by
        rw [hu, sub_eq_zero, div_eq_iff hb2.ne']; linarith
      rw [this, ← h1]; ring
  rw [id, tf] at comb
  unfold hT
  rw [← hu, ← comb]
  field_simp

lemma col_attain (hb : 0 < b) {C : K} (X Y : ℤ) (hσ1 : b * Y - (b + 2) * X ≤ 0)
    (hσ2 : 0 ≤ b * (Y + 1) - (b + 2) * X) (h1 : Un n b C = latL n b X Y C)
    (h2 : Un n b C = latL n b X (Y + 1) C) :
    (b + 1) * (b + 4) * Un n b C = b * ((n : K) - 1 / 2) ^ 2 - vP n b X := by
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  set s := (b + 2) * X / b with hs
  have hs0 : (Y : K) ≤ s := by rw [hs, le_div_iff₀ hb]; linarith
  have hs1 : s ≤ Y + 1 := by rw [hs, div_le_iff₀ hb]; linarith
  have id := col_identity (n := n) hb X Y (s - Y) (by ring) C
  have tf := theta_fract hs0 hs1
  have comb : (1 - (s - Y)) * latL n b X Y C + (s - Y) * latL n b X (Y + 1) C = Un n b C := by
    rw [← h1, ← h2]; ring
  rw [id, tf, hs, fract_col hb] at comb
  unfold vP
  rw [← comb]
  field_simp

/-- At a minimiser `C₀` of `U_n` with `0 < C₀ < 2n/(b+2)`, `D U_n(C₀) = bc² - y` for one of the
numbers `y = h_t` or `y = v_p`. -/
lemma attain (hb : 0 < b) (hn : 1 ≤ n) {C₀ : K}
    (hmin : ∀ C ∈ Set.Icc (0 : K) n, Un n b C₀ ≤ Un n b C) (hC0 : 0 < C₀)
    (hC1 : (b + 2) * C₀ < 2 * n) :
    ∃ y ∈ closedSet n b, (b + 1) * (b + 4) * Un n b C₀ = b * ((n : K) - 1 / 2) ^ 2 - y := by
  set x₀ := (n : K) - 1 / 2 - (b + 2) * C₀ / 2 with hx₀
  have hcast : ∀ z w : ℤ, (z : K) < w + 1 → z ≤ w := fun z w h => by
    have : (z : K) < ((w + 1 : ℤ) : K) := by push_cast; exact h
    have := Int.cast_lt.mp this; omega
  set XL := ⌊x₀ + 1 / 2⌋
  set XR := ⌈x₀ - 1 / 2⌉
  set YL := ⌈C₀ / 2 - 1 / 2⌉
  set YR := ⌊C₀ / 2 + 1 / 2⌋
  have a1 : (XL : K) ≤ x₀ + 1 / 2 := Int.floor_le _
  have a2 : x₀ + 1 / 2 < XL + 1 := Int.lt_floor_add_one _
  have b1 : x₀ - 1 / 2 ≤ XR := Int.le_ceil _
  have b2 : (XR : K) < x₀ - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have c1 : C₀ / 2 - 1 / 2 ≤ YL := Int.le_ceil _
  have c2 : (YL : K) < C₀ / 2 - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have d1 : (YR : K) ≤ C₀ / 2 + 1 / 2 := Int.floor_le _
  have d2 : C₀ / 2 + 1 / 2 < YR + 1 := Int.lt_floor_add_one _
  have hX1 : XR ≤ XL := hcast _ _ (by linarith)
  have hX2 : XL ≤ XR + 1 := hcast _ _ (by push_cast; linarith)
  have hY1 : YL ≤ YR := hcast _ _ (by linarith)
  have hY2 : YR ≤ YL + 1 := hcast _ _ (by push_cast; linarith)
  have act := fun X Y => latL_eq_near (b := b) (n := n) hn hb hC0 hC1 X Y
  have sL := local_left hb hn hmin hC0 hC1 XL YL (by linarith) (by linarith) (by linarith)
    (by linarith)
  have sR := local_right hb hn hmin hC0 hC1 XR YR (by linarith) (by linarith) (by linarith)
    (by linarith)
  have eL := act XL YL (by linarith) (by linarith) (by linarith) (by linarith)
  have eR := act XR YR (by linarith) (by linarith) (by linarith) (by linarith)
  rcases (show XL = XR ∨ XL = XR + 1 by omega) with hx | hx <;>
    rcases (show YR = YL ∨ YR = YL + 1 by omega) with hy | hy
  · -- a single nearest point, with `σ = 0`
    rw [hx, ← hy] at sL eL
    exact ⟨_, Or.inl ⟨YR, rfl⟩, row_attain hb XR YR (by linarith)
      (by linarith) eR (Or.inr (by linarith))⟩
  · -- two nearest points in a column
    rw [hx] at sL eL
    rw [hy] at sR eR
    exact ⟨_, Or.inr ⟨XR, rfl⟩, col_attain hb XR YL sL (by push_cast at sR; linarith) eL eR⟩
  · -- two nearest points in a row
    rw [← hy] at sL eL
    rw [hx] at sL eL
    exact ⟨_, Or.inl ⟨YR, rfl⟩, row_attain hb XR YR sR (by push_cast at sL ⊢; linarith) eR
      (Or.inl (by rw [eL]))⟩
  · -- four nearest points at a corner
    rw [hx] at sL eL a1 a2
    rw [hy] at sR eR d1 d2
    push_cast at a1 a2 d1 d2 sL sR
    have hxe : x₀ = XR + 1 / 2 := by linarith
    have hye : C₀ / 2 = YL + 1 / 2 := by linarith
    have e00 := act XR YL (by linarith) (by linarith) (by linarith) (by linarith)
    have e11 := act (XR + 1) (YL + 1) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    by_cases h : 0 ≤ b * YL - (b + 2) * XR
    · exact ⟨_, Or.inl ⟨YL, rfl⟩, row_attain hb XR YL h (by linarith) e00
        (Or.inl eL)⟩
    · push Not at h
      refine ⟨_, Or.inl ⟨YL + 1, rfl⟩, row_attain hb XR (YL + 1) (by push_cast; linarith)
        (by push_cast; linarith) eR (Or.inl e11)⟩

/-! #### A minimiser strictly inside `(0, 2n/(b+2))` -/

lemma Un_incr (hb : 0 ≤ b) (hn : 1 ≤ n) {c0 C : K} (h1 : 1 ≤ c0)
    (h2 : 2 * ((n : K) - 1) ≤ (b + 2) * c0) (h : c0 ≤ C) :
    Un n b c0 + b * (C - c0) ≤ Un n b C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  push_cast at h2
  unfold Un
  have z : ∀ x : K, c0 ≤ x → ∑ i ∈ Icc 1 (m + 1 - 1), max (2 * (i : K) - (b + 2) * x) 0 = 0 :=
    fun x hx => sum_eq_zero fun i hi => by
      have : (i : K) ≤ m := by
        exact_mod_cast (show i ≤ m by simp only [mem_Icc] at hi; omega)
      apply max_eq_right; nlinarith
  rw [z c0 le_rfl, z C h, sum_range_succ', sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [max_eq_left (by linarith : (0 : K) ≤ c0 - 1), max_eq_left (by linarith : (0 : K) ≤ C - 1)]
  have : ∑ j ∈ range m, max (c0 - 1 - 2 * ((j + 1 : ℕ) : K)) 0 ≤
      ∑ j ∈ range m, max (C - 1 - 2 * ((j + 1 : ℕ) : K)) 0 :=
    sum_le_sum fun j _ => max_le_max (by linarith) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left this hb]

lemma interior_min (hb : 0 < b) (hn : 2 + b / 2 < (n : K)) :
    ∃ C₀ : K, 0 < C₀ ∧ (b + 2) * C₀ < 2 * n ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C₀) := by
  have hb2 : 0 < b + 2 := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : K) ≤ n by linarith)
  obtain ⟨C₁, -, hmin⟩ := exists_isBreak_isLeast hb hn1
  obtain ⟨C₀, ⟨h0, hn'⟩, heq⟩ := hmin.1
  rw [← heq] at hmin
  refine ⟨C₀, ?_, ?_, hmin⟩
  · rcases lt_or_eq_of_le h0 with h | h
    · exact h
    · exfalso
      have a := hmin.2 ⟨_, bound_mem hb hn1, rfl⟩
      have b1 := Un_le_bound hb hn1
      have c1 := latL_le (n := n) hb.le hn1 (C := 0) le_rfl (by simp)
        ((n : ℤ) - 1) 0
      subst h
      unfold latL at c1
      push_cast at c1
      have c2 : (n : K) * (n - 1) ≤ Un n b 0 := by linarith
      have hD : 0 < (b + 1) * (b + 4) := by positivity
      have key : b * (2 * n - 1) ^ 2 / (4 * ((b + 1) * (b + 4))) < n * (n - 1) := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos (mul_pos hb2 hb2) (show (0 : K) < n * (n - 1) by nlinarith)]
      nlinarith
  · by_contra hc
    push Not at hc
    set c0 := (2 * (n : K) - 1) / (b + 2)
    have hc0 : (b + 2) * c0 = 2 * n - 1 := by simp only [c0]; field_simp
    have hi := Un_incr hb.le hn1 (c0 := c0) (C := C₀) (by nlinarith) (by linarith)
      (by nlinarith)
    have hm := hmin.2 ⟨c0, ⟨by nlinarith, by nlinarith⟩, rfl⟩
    have : c0 < C₀ := by nlinarith
    nlinarith

/-- **Theorem 7**: for every bet `b > 0` (in an ordered field with a floor) and every
`n > 2 + b/2`, the numbers `h_t` and `v_p` (`t, p ∈ ℤ`) have a least element `M_n`, and
`n(n-1)V(n)`, the least value of `U_n` on `[0, n]`, is `(b c² - M_n)/D` with `c = n - 1/2` and
`D = (b+1)(b+4)`. -/
theorem closed_formula (hb : 0 < b) (hn : 2 + b / 2 < (n : K)) :
    ∃ M, IsLeast (closedSet n b) M ∧
      IsLeast (Un n b '' Set.Icc 0 n) ((b * ((n : K) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) := by
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : K) ≤ n by linarith)
  have hD : 0 < (b + 1) * (b + 4) := by positivity
  obtain ⟨C₀, hC0, hC1, hmin⟩ := interior_min hb hn
  have hmin' : ∀ C ∈ Set.Icc (0 : K) n, Un n b C₀ ≤ Un n b C := fun C hC => hmin.2 ⟨C, hC, rfl⟩
  obtain ⟨y, hy, hyeq⟩ := attain hb hn1 hmin' hC0 hC1
  have hCn : C₀ ≤ n := by nlinarith
  refine ⟨y, ⟨hy, fun y' hy' => ?_⟩, ?_⟩
  · have := closed_lower hb hn1 (C := C₀) ⟨hC0.le, hCn⟩ hy'
    linarith
  · rw [show (b * ((n : K) - 1 / 2) ^ 2 - y) / ((b + 1) * (b + 4)) = Un n b C₀ by
      rw [← hyeq]; field_simp]
    exact hmin

end closed

/-- **Theorem 7** (second part): if `b ≥ 1`, the least `M_n` of the `h_t` and `v_p` is the least
of `h_t` and `v_p` for `t ∈ {t₁, t₁+1}` and `p ∈ {p₁, p₁+1}`, where `t₁ = ⌊(b+2)c/D⌋` and
`p₁ = ⌊bc/D⌋`.  (This part holds for every `n`.) -/
theorem closed_candidates [FloorRing K] {b : K} (hb : 1 ≤ b) (n : ℕ) {M : K}
    (hM : IsLeast (closedSet n b) M) :
    IsLeast ({hT n b ⌊(b + 2) * ((n : K) - 1 / 2) / ((b + 1) * (b + 4))⌋,
      hT n b (⌊(b + 2) * ((n : K) - 1 / 2) / ((b + 1) * (b + 4))⌋ + 1),
      vP n b ⌊b * ((n : K) - 1 / 2) / ((b + 1) * (b + 4))⌋,
      vP n b (⌊b * ((n : K) - 1 / 2) / ((b + 1) * (b + 4))⌋ + 1)} : Set K) M := by
  have hb0 : 0 < b := by linarith
  have hb2 : 0 < b + 2 := by linarith
  set D := (b + 1) * (b + 4) with hD
  have hD0 : 0 < D := by positivity
  set c := (n : K) - 1 / 2
  set w := (b + 2) * c / D
  set z := b * c / D
  have ht : ∀ t : ℤ, hT n b t = b * (D / (b + 2)) ^ 2 * (w - t) ^ 2 +
      D * (Int.fract (b * t / (b + 2)) * (1 - Int.fract (b * t / (b + 2)))) := fun t => by
    unfold hT; congr 1; simp only [w, c, D]; field_simp
  have hp : ∀ p : ℤ, vP n b p = b * (D / b) ^ 2 * (z - p) ^ 2 +
      b * D * (Int.fract (2 * p / b) * (1 - Int.fract (2 * p / b))) := fun p => by
    unfold vP; congr 1; simp only [z, c, D]; field_simp
  have fr : ∀ a : K,
      0 ≤ Int.fract a * (1 - Int.fract a) ∧ Int.fract a * (1 - Int.fract a) ≤ 1 / 4 :=
    fun a => ⟨mul_nonneg (Int.fract_nonneg a) (by linarith [Int.fract_lt_one a]),
      by nlinarith [sq_nonneg (Int.fract a - 1 / 2)]⟩
  set T := b * (D / (b + 2)) ^ 2 / 4 + D / 4
  -- a nearest `t` gives at most `T`
  have hnear : ∃ t ∈ ({⌊w⌋, ⌊w⌋ + 1} : Set ℤ), hT n b t ≤ T := by
    have f0 := Int.floor_le w
    have f1 := Int.lt_floor_add_one w
    have hq : 0 ≤ b * (D / (b + 2)) ^ 2 := by positivity
    by_cases h : w - ⌊w⌋ ≤ 1 / 2
    · refine ⟨⌊w⌋, by simp, ?_⟩
      rw [ht]; simp only [T]
      have : (w - ⌊w⌋) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (fr (b * ⌊w⌋ / (b + 2))).2 hD0.le,
        mul_le_mul_of_nonneg_left this hq]
    · refine ⟨⌊w⌋ + 1, by simp, ?_⟩
      rw [ht]; simp only [T]
      have : (w - ((⌊w⌋ + 1 : ℤ) : K)) ^ 2 ≤ 1 / 4 := by push_cast; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (fr (b * ((⌊w⌋ + 1 : ℤ) : K) / (b + 2))).2 hD0.le,
        mul_le_mul_of_nonneg_left this hq]
  obtain ⟨t₀, ht₀, hT₀⟩ := hnear
  have hMT : M ≤ T := (hM.2 (Or.inl ⟨t₀, rfl⟩)).trans hT₀
  have far : ∀ (v : K) (k : ℤ), k ≠ ⌊v⌋ → k ≠ ⌊v⌋ + 1 → 1 ≤ (v - k) ^ 2 := fun v k h1 h2 => by
    have f0 := Int.floor_le v
    have f1 := Int.lt_floor_add_one v
    rcases lt_or_gt_of_ne h1 with h | h
    · have : (k : K) + 1 ≤ ⌊v⌋ := by exact_mod_cast h
      nlinarith
    · have : ⌊v⌋ + 2 ≤ k := by omega
      have : ((⌊v⌋ : ℤ) : K) + 2 ≤ k := by exact_mod_cast this
      nlinarith
  have key1 : T < b * (D / (b + 2)) ^ 2 := by
    simp only [T]
    have e : D = (b + 2) ^ 2 + b := by simp only [D]; ring
    rw [div_pow, e]
    rw [show b * (((b + 2) ^ 2 + b) ^ 2 / (b + 2) ^ 2) / 4 + ((b + 2) ^ 2 + b) / 4 =
      (b * ((b + 2) ^ 2 + b) ^ 2 + (b + 2) ^ 2 * ((b + 2) ^ 2 + b)) / (4 * (b + 2) ^ 2) by
        field_simp]
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos hb0 hb0, mul_pos (mul_pos hb0 hb0) hb0, pow_pos hb2 4, pow_pos hb2 2,
      mul_pos hb0 (pow_pos hb2 2), mul_pos (mul_pos hb0 hb0) (pow_pos hb2 2)]
  have key2 : T < b * (D / b) ^ 2 := by
    simp only [T]
    have e : D = (b + 2) ^ 2 + b := by simp only [D]; ring
    rw [div_pow, div_pow, e]
    rw [show b * (((b + 2) ^ 2 + b) ^ 2 / (b + 2) ^ 2) / 4 + ((b + 2) ^ 2 + b) / 4 =
      (b * ((b + 2) ^ 2 + b) ^ 2 + (b + 2) ^ 2 * ((b + 2) ^ 2 + b)) / (4 * (b + 2) ^ 2) by
        field_simp]
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos hb0 hb0, mul_pos (mul_pos hb0 hb0) hb0, pow_pos hb2 4, pow_pos hb2 2,
      mul_pos hb0 (pow_pos hb2 2), mul_pos (mul_pos hb0 hb0) (pow_pos hb2 2),
      mul_pos (pow_pos hb2 2) (pow_pos hb2 2)]
  refine ⟨?_, fun y hy => hM.2 ?_⟩
  · rcases hM.1 with ⟨t, ht'⟩ | ⟨p, hp'⟩
    · by_cases h1 : t = ⌊w⌋
      · subst h1; rw [← ht']; simp
      by_cases h2 : t = ⌊w⌋ + 1
      · subst h2; rw [← ht']; simp
      exfalso
      have := far w t h1 h2
      have hq : 0 < b * (D / (b + 2)) ^ 2 := by positivity
      have := ht t
      nlinarith [mul_nonneg hD0.le (fr (b * t / (b + 2))).1,
        mul_le_mul_of_nonneg_left (far w t h1 h2) hq.le]
    · by_cases h1 : p = ⌊z⌋
      · subst h1; rw [← hp']; simp
      by_cases h2 : p = ⌊z⌋ + 1
      · subst h2; rw [← hp']; simp
      exfalso
      have hq : 0 < b * (D / b) ^ 2 := by positivity
      have := hp p
      nlinarith [mul_nonneg (mul_pos hb0 hD0).le (fr (2 * p / b)).1,
        mul_le_mul_of_nonneg_left (far z p h1 h2) hq.le]
  · rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- Theorem 7 for a real bet, in terms of `valueSum n b = n(n-1)V(n)`. -/
theorem valueSum_closed {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 + b / 2 < (n : ℝ)) :
    ∃ M, IsLeast (closedSet n b) M ∧
      valueSum n b = (b * ((n : ℝ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) := by
  obtain ⟨M, hM, hv⟩ := closed_formula hb hn
  exact ⟨M, hM, (isLeast_valueSum hb n).unique hv⟩

/-! ### Corollary 2: `κ_b` in closed form -/

lemma kappaPeriod_pos (b : ℕ) : 1 ≤ kappaPeriod b := by
  have := (dp_dt b).2
  rcases Nat.eq_zero_or_pos (kappaPeriod b) with h | h
  · rw [h] at this; nlinarith
  · exact h

section whole

variable [FloorRing K] {b : ℕ}

lemma hdp (hb : 1 ≤ b) : (dp b : K) = b * dt b / (b + 2) := by
  have h1 := cast_dp_dt (K := K) (b := b)
  have : (b : K) + 2 ≠ 0 := by positivity
  field_simp; linarith

lemma hT_shift (hb : 1 ≤ b) (n : ℕ) (t : ℤ) :
    hT (n + kappaPeriod b) (b : K) (t + dt b) = hT n (b : K) t := by
  have hb2 : (b : K) + 2 ≠ 0 := by positivity
  have hf : (b : K) * ((t + dt b : ℤ) : K) / (b + 2) = b * t / (b + 2) + ((dp b : ℤ) : K) := by
    push_cast; rw [hdp hb]; field_simp
  unfold hT
  rw [hf, Int.fract_add_intCast]
  congr 1
  simp only [kappaPeriod]
  push_cast
  rw [hdp hb]
  field_simp
  ring

lemma vP_shift (hb : 1 ≤ b) (n : ℕ) (p : ℤ) :
    vP (n + kappaPeriod b) (b : K) (p + dp b) = vP n (b : K) p := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hb2 : (b : K) + 2 ≠ 0 := by positivity
  have hf : ((b : K) + 2) * ((p + dp b : ℤ) : K) / b = (b + 2) * p / b + ((dt b : ℤ) : K) := by
    push_cast; rw [hdp hb]; field_simp
  unfold vP
  rw [← fract_col hb', ← fract_col hb', hf, Int.fract_add_intCast]
  congr 1
  simp only [kappaPeriod]
  push_cast
  rw [hdp hb]
  field_simp
  ring

lemma closedSet_shift (hb : 1 ≤ b) (n : ℕ) :
    closedSet (n + kappaPeriod b) (b : K) = closedSet n (b : K) := by
  ext y
  simp only [closedSet, Set.mem_union, Set.mem_range]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨t - dt b, by rw [← hT_shift hb n (t - dt b), sub_add_cancel]⟩
    · exact Or.inr ⟨p - dp b, by rw [← vP_shift hb n (p - dp b), sub_add_cancel]⟩
  · rintro (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨t + dt b, hT_shift hb n t⟩
    · exact Or.inr ⟨p + dp b, vP_shift hb n p⟩

lemma closedSet_shift_mul (hb : 1 ≤ b) (n k : ℕ) :
    closedSet (n + kappaPeriod b * k) (b : K) = closedSet n (b : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + kappaPeriod b * (k + 1) = n + kappaPeriod b * k + kappaPeriod b by ring,
      closedSet_shift hb, ih]

/-- `M_n` depends only on `n mod L` (whole-number bet). -/
lemma closedSet_mod (hb : 1 ≤ b) (n : ℕ) :
    closedSet n (b : K) = closedSet (n % kappaPeriod b) (b : K) := by
  conv_lhs => rw [← Nat.mod_add_div n (kappaPeriod b)]
  exact closedSet_shift_mul hb _ _

end whole

/-- **Corollary 2** (first part): for a whole-number bet `b ≥ 1`,
`κ_b(r) = (b/4 - M_n)/D` for every `n ≡ r (mod L)`, where `M_n` is the least of the `h_t` and
`v_p`. -/
theorem cor_kappa {b : ℕ} (hb : 1 ≤ b) {n r : ℕ} (hnr : n % kappaPeriod b = r % kappaPeriod b)
    {M : ℝ} (hM : IsLeast (closedSet n (b : ℝ)) M) :
    kappaB b r = ((b : ℝ) / 4 - M) / ((b + 1) * (b + 4)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : (0 : ℝ) < (b + 1) * (b + 4) := by positivity
  set L := kappaPeriod b
  have hL : 1 ≤ L := kappaPeriod_pos b
  set N := n + L * (b + 4)
  have hN : 2 + (b : ℝ) / 2 < N := by
    have h1 : (b : ℝ) + 4 ≤ (L * (b + 4) : ℕ) := by
      push_cast; nlinarith [(show (1 : ℝ) ≤ L by exact_mod_cast hL)]
    have : (L * (b + 4) : ℕ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
    nlinarith
  have hMN : IsLeast (closedSet N (b : ℝ)) M := by
    rw [closedSet_shift_mul hb]; exact hM
  obtain ⟨M', hM', hv⟩ := closed_formula hb' hN
  rw [hM'.unique hMN] at hv
  have hval := valueSum_eq_kappa hb N
  rw [(isLeast_valueSum hb' N).unique hv] at hval
  have hmod : N % L = r % L := by simp only [N]; rw [Nat.add_mul_mod_self_left, hnr]
  have hk : kappaB b (N % L) = kappaB b r := by rw [hmod, kappaB, kappaB, Nat.mod_mod]
  rw [hk, mainTerm] at hval
  have e : kappaB b r = (b * ((N : ℝ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) -
      b * N * (N - 1) / ((b + 1) * (b + 4)) := by linarith
  rw [e]
  field_simp
  ring

/-! ### Corollary 2: the bounds and the equality cases -/

lemma kappaPeriod_ge (b : ℕ) (hb : 1 ≤ b) : 5 ≤ kappaPeriod b := by
  have h := (dp_dt b).2
  have hg : Nat.gcd b 2 ≤ 2 := Nat.gcd_le_right _ two_pos
  by_contra hc
  push Not at hc
  have : kappaPeriod b * Nat.gcd b 2 ≤ 4 * 2 := Nat.mul_le_mul (by omega) hg
  nlinarith

/-- A lattice point `(p, t)` with `σ = bt - (b+2)p = 0` is a multiple of `(δp, δt)`, so
`m = p + (b+2)t` is a multiple of `L`. -/
lemma sigma_zero {b : ℕ} (hb : 1 ≤ b) {p t : ℤ} (h : (b : ℤ) * t = (b + 2) * p) :
    ∃ s : ℤ, p + (b + 2) * t = s * kappaPeriod b := by
  have hc : Nat.Coprime (dp b) (dt b) := by
    unfold dp dt
    rw [show Nat.gcd b 2 = Nat.gcd b (b + 2) by rw [add_comm b 2, Nat.gcd_add_self_right]]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  have hic : IsCoprime (dt b : ℤ) (dp b) := (Nat.isCoprime_iff_coprime.2 hc).symm
  have e1 : ((b : ℤ) + 2) * dp b = b * dt b := by exact_mod_cast (dp_dt b).1
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have e2 : t * dp b = dt b * p := by
    apply mul_left_cancel₀ hb0
    linear_combination (dp b : ℤ) * h + p * e1
  obtain ⟨s, hs⟩ := hic.dvd_of_dvd_mul_right ⟨p, e2⟩
  have hdt : (dt b : ℤ) ≠ 0 := by
    have : 0 < dt b := Nat.div_pos ((Nat.gcd_le_right _ two_pos : Nat.gcd b 2 ≤ 2).trans (by omega))
      (Nat.gcd_pos_of_pos_right _ two_pos)
    exact_mod_cast this.ne'
  have hp : p = s * dp b := by
    apply mul_left_cancel₀ hdt
    rw [← e2, hs]; ring
  refine ⟨s, ?_⟩
  simp only [kappaPeriod]
  push_cast
  rw [hp, hs]; ring

lemma not_mod_of {b n : ℕ} (hb : 1 ≤ b) (h0 : n % kappaPeriod b ≠ 0)
    (h1 : n % kappaPeriod b ≠ 1) (s : ℤ) :
    (n : ℤ) ≠ s * kappaPeriod b ∧ (n : ℤ) ≠ s * kappaPeriod b + 1 := by
  have hL := kappaPeriod_ge b hb
  have hc : (n : ℤ) % (kappaPeriod b : ℤ) = ((n % kappaPeriod b : ℕ) : ℤ) :=
    (Int.natCast_mod n _).symm
  constructor
  · intro h
    rw [h, Int.mul_emod_left] at hc
    omega
  · intro h
    rw [h, show s * (kappaPeriod b : ℤ) + 1 = 1 + kappaPeriod b * s by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)] at hc
    omega

lemma consec_nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
  rcases le_or_gt 0 k with h | h <;> nlinarith

lemma consec_two (k : ℤ) (h0 : k ≠ 0) (h1 : k ≠ -1) : 2 ≤ k * (k + 1) := by
  rcases le_or_gt 1 k with h | h
  · nlinarith
  · have : k ≤ -2 := by omega
    nlinarith

section bounds

variable [FloorRing K]

lemma hT_formula (b n : ℕ) (t p₀ : ℤ)
    (hf : Int.fract ((b : K) * t / (b + 2)) = (((b : ℤ) * t - (b + 2) * p₀ : ℤ) : K) / (b + 2)) :
    hT n (b : K) t = b / 4 + ((((b : ℤ) * t - (b + 2) * p₀) *
      ((b + 2) - ((b : ℤ) * t - (b + 2) * p₀))
      * (b + 2) + b * (((b + 2) - ((b : ℤ) * t - (b + 2) * p₀)) *
        ((n - 1 - (p₀ + (b + 2) * t)) * (n - 1 - (p₀ + (b + 2) * t) + 1)) +
        ((b : ℤ) * t - (b + 2) * p₀) * ((n - 1 - (p₀ + (b + 2) * t) - 1) *
          (n - 1 - (p₀ + (b + 2) * t)))) : ℤ) : K) / (b + 2) := by
  have hb2 : (b : K) + 2 ≠ 0 := by positivity
  unfold hT
  rw [hf]
  push_cast
  field_simp
  ring

lemma vP_formula {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (p t₀ : ℤ)
    (hf : Int.fract (((b : K) + 2) * p / b) = ((((b : ℤ) + 2) * p - b * t₀ : ℤ) : K) / b) :
    vP n (b : K) p = b / 4 + (((b - ((b + 2) * p - b * t₀)) *
        ((n - 1 - (p + (b + 2) * t₀)) * (n - 1 - (p + (b + 2) * t₀) + 1)) +
      ((b + 2) * p - b * t₀) * ((n - 1 - (p + (b + 2) * t₀) - (b + 2)) *
        (n - 1 - (p + (b + 2) * t₀) - (b + 2) + 1)) +
      (b - ((b + 2) * p - b * t₀)) * ((b + 2) * p - b * t₀) : ℤ) : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hb0 : (b : K) ≠ 0 := hb'.ne'
  unfold vP
  rw [← fract_col hb', hf]
  push_cast
  field_simp
  ring

/-- For `n ≢ 0, 1 (mod L)` every `h_t` is at least `b/4 + b + 1`, and at least `b/4 + 2b` for
even `b`. -/
lemma hT_bound {b n : ℕ} (hb : 1 ≤ b) (h0 : n % kappaPeriod b ≠ 0)
    (h1 : n % kappaPeriod b ≠ 1) (t : ℤ) :
    (b : K) / 4 + (b + 1) ≤ hT n (b : K) t ∧ (Even b → (b : K) / 4 + 2 * b ≤ hT n (b : K) t) := by
  have hb2 : (0 : K) < b + 2 := by positivity
  set p₀ := ⌊(b : K) * t / (b + 2)⌋
  have hf : Int.fract ((b : K) * t / (b + 2)) =
      (((b : ℤ) * t - (b + 2) * p₀ : ℤ) : K) / (b + 2) := by
    rw [Int.fract]; push_cast; field_simp; rfl
  have hfor := hT_formula (K := K) b n t p₀ hf
  set x : ℤ := (b : ℤ) * t - (b + 2) * p₀ with hx
  set k : ℤ := n - 1 - (p₀ + (b + 2) * t) with hk
  have fx0 := Int.fract_nonneg ((b : K) * t / (b + 2))
  have fx1 := Int.fract_lt_one ((b : K) * t / (b + 2))
  rw [hf, le_div_iff₀ hb2] at fx0
  rw [hf, div_lt_iff₀ hb2] at fx1
  have x0 : 0 ≤ x := by exact_mod_cast (by linarith : (0 : K) ≤ x)
  have x1 : x < b + 2 := by
    have : (x : K) < ((b + 2 : ℤ) : K) := by push_cast; linarith
    exact_mod_cast this
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  -- the integer lower bounds
  have main : ((b : ℤ) + 1) * (b + 2) ≤ x * (b + 2 - x) * (b + 2) +
      b * ((b + 2 - x) * (k * (k + 1)) + x * ((k - 1) * k)) ∧
      (Even b → 2 * (b : ℤ) * (b + 2) ≤ x * (b + 2 - x) * (b + 2) +
        b * ((b + 2 - x) * (k * (k + 1)) + x * ((k - 1) * k))) := by
    have c1 := consec_nonneg k
    have c2 := consec_nonneg (k - 1)
    rw [show (k - 1 + 1) = k by ring] at c2
    rcases eq_or_lt_of_le x0 with hx0 | hx0
    · -- `σ = 0`: then `m ≡ 0 (mod L)` and `k ∉ {0, -1}`
      rw [← hx0]
      obtain ⟨s, hs⟩ := sigma_zero hb (p := p₀) (t := t) (by linarith [hx0])
      have nm := not_mod_of hb h0 h1 s
      have k2 := consec_two k (by omega) (by omega)
      have hm := mul_le_mul_of_nonneg_left k2 (show (0 : ℤ) ≤ b * (b + 2) by positivity)
      constructor
      · nlinarith
      · intro _; nlinarith
    · have hy : 1 ≤ b + 2 - x := by omega
      have hxy : (b : ℤ) + 1 ≤ x * (b + 2 - x) := by nlinarith
      have hrest : 0 ≤ (b : ℤ) * ((b + 2 - x) * (k * (k + 1)) + x * ((k - 1) * k)) := by
        apply mul_nonneg (by omega)
        nlinarith
      refine ⟨by nlinarith, fun ⟨j, hj⟩ => ?_⟩
      obtain ⟨e, he⟩ : ∃ e, x = 2 * e := ⟨j * t - (j + 1) * p₀, by rw [hx, hj]; push_cast; ring⟩
      have hx2 : 2 ≤ x := by omega
      have hy2 : 2 ≤ b + 2 - x := by omega
      have : 2 * (b : ℤ) ≤ x * (b + 2 - x) := by nlinarith
      nlinarith
  rw [hfor]
  constructor
  · have := main.1
    have hc : (((b : ℤ) + 1) * (b + 2) : K) ≤ ((x * (b + 2 - x) * (b + 2) +
        b * ((b + 2 - x) * (k * (k + 1)) + x * ((k - 1) * k)) : ℤ) : K) := by exact_mod_cast this
    have := div_le_div_of_nonneg_right hc hb2.le
    rw [show (((b : ℤ) + 1) * (b + 2) : K) / (b + 2) = b + 1 by push_cast; field_simp] at this
    push_cast at this ⊢
    linarith
  · intro he
    have := main.2 he
    have hc : ((2 * (b : ℤ) * (b + 2)) : K) ≤ ((x * (b + 2 - x) * (b + 2) +
        b * ((b + 2 - x) * (k * (k + 1)) + x * ((k - 1) * k)) : ℤ) : K) := by exact_mod_cast this
    have := div_le_div_of_nonneg_right hc hb2.le
    rw [show ((2 * (b : ℤ) * (b + 2)) : K) / (b + 2) = 2 * b by push_cast; field_simp] at this
    push_cast at this ⊢
    linarith

/-- For `n ≢ 0, 1 (mod L)` every `v_p` is at least `b/4 + 2b`. -/
lemma vP_bound {b n : ℕ} (hb : 1 ≤ b) (h0 : n % kappaPeriod b ≠ 0)
    (h1 : n % kappaPeriod b ≠ 1) (p : ℤ) : (b : K) / 4 + 2 * b ≤ vP n (b : K) p := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  set t₀ := ⌊((b : K) + 2) * p / b⌋
  have hf : Int.fract (((b : K) + 2) * p / b) = ((((b : ℤ) + 2) * p - b * t₀ : ℤ) : K) / b := by
    rw [Int.fract]; push_cast; field_simp; rfl
  have hfor := vP_formula (K := K) hb n p t₀ hf
  set y : ℤ := ((b : ℤ) + 2) * p - b * t₀ with hy
  set k : ℤ := n - 1 - (p + (b + 2) * t₀) with hk
  have fy0 := Int.fract_nonneg (((b : K) + 2) * p / b)
  have fy1 := Int.fract_lt_one (((b : K) + 2) * p / b)
  rw [hf, le_div_iff₀ hb'] at fy0
  rw [hf, div_lt_iff₀ hb'] at fy1
  have y0 : 0 ≤ y := by exact_mod_cast (by linarith : (0 : K) ≤ y)
  have y1 : y < b := by
    have : (y : K) < ((b : ℤ) : K) := by push_cast; linarith
    exact_mod_cast this
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have main : 2 * (b : ℤ) ≤ (b - y) * (k * (k + 1)) + y * ((k - (b + 2)) * (k - (b + 2) + 1)) +
      (b - y) * y := by
    have c1 := consec_nonneg k
    have c2 := consec_nonneg (k - (b + 2))
    rcases eq_or_lt_of_le y0 with hy0 | hy0
    · rw [← hy0]
      obtain ⟨s, hs⟩ := sigma_zero hb (p := p) (t := t₀) (by linarith [hy0])
      have nm := not_mod_of hb h0 h1 s
      have k2 := consec_two k (by omega) (by omega)
      nlinarith
    · have hx : 1 ≤ b - y := by omega
      by_cases hk0 : k = 0 ∨ k = -1
      · have : k - (b + 2) ≤ -(b + 2) := by omega
        have : ((b : ℤ) + 1) * (b + 2) ≤ (k - (b + 2)) * (k - (b + 2) + 1) := by nlinarith
        nlinarith
      · push Not at hk0
        have k2 := consec_two k hk0.1 hk0.2
        by_cases hk1 : k - (b + 2) = 0 ∨ k - (b + 2) = -1
        · have : (b : ℤ) + 1 ≤ k := by omega
          have : ((b : ℤ) + 1) * (b + 2) ≤ k * (k + 1) := by nlinarith
          nlinarith
        · push Not at hk1
          have k3 := consec_two _ hk1.1 hk1.2
          nlinarith
  rw [hfor]
  have hc : ((2 * (b : ℤ)) : K) ≤ (((b - y) * (k * (k + 1)) +
      y * ((k - (b + 2)) * (k - (b + 2) + 1)) + (b - y) * y : ℤ) : K) := by exact_mod_cast main
  push_cast at hc ⊢
  linarith

end bounds

lemma exists_M {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : ∃ M, IsLeast (closedSet n (b : ℝ)) M := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set N := n + kappaPeriod b * (b + 4)
  have hL : (1 : ℝ) ≤ kappaPeriod b := by exact_mod_cast kappaPeriod_pos b
  have hN : 2 + (b : ℝ) / 2 < N := by
    simp only [N]; push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨M, hM, -⟩ := closed_formula hb' hN
  exact ⟨M, by rwa [closedSet_shift_mul hb] at hM⟩

/-- **Corollary 2** (bounds): for a whole-number bet `b ≥ 1` and `r ≢ 0, 1 (mod L)`,
`κ_b(r) ≤ -(b+1)/D`, and `κ_b(r) ≤ -2b/D` if `b` is even, with `D = (b+1)(b+4)`; as `L = D`
for odd and `L = D/2` for even `b`, these are the note's bounds `-(b+1)/L` and `-b/L`
(`cor_kappa_bound_L`). -/
theorem cor_kappa_bound {b : ℕ} (hb : 1 ≤ b) {r : ℕ} (h0 : r % kappaPeriod b ≠ 0)
    (h1 : r % kappaPeriod b ≠ 1) :
    kappaB b r ≤ -((b : ℝ) + 1) / ((b + 1) * (b + 4)) ∧
      (Even b → kappaB b r ≤ -(2 * (b : ℝ)) / ((b + 1) * (b + 4))) := by
  have hD : (0 : ℝ) < (b + 1) * (b + 4) := by positivity
  obtain ⟨M, hM⟩ := exists_M hb r
  rw [cor_kappa hb rfl hM]
  have hb1 : (b : ℝ) / 4 + (b + 1) ≤ M ∧ (Even b → (b : ℝ) / 4 + 2 * b ≤ M) := by
    rcases hM.1 with ⟨t, rfl⟩ | ⟨p, rfl⟩
    · exact hT_bound hb h0 h1 t
    · have := vP_bound (K := ℝ) hb h0 h1 p
      have : (b : ℝ) + 1 ≤ 2 * b := by
        have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        linarith
      exact ⟨by linarith, fun _ => by linarith⟩
  constructor
  · exact div_le_div_of_nonneg_right (by linarith [hb1.1]) hD.le
  · intro he; exact div_le_div_of_nonneg_right (by linarith [hb1.2 he]) hD.le

/-- The period in terms of `D`: `L = D` for odd and `2L = D` for even `b`. -/
lemma kappaPeriod_odd {b : ℕ} (h : Odd b) : (kappaPeriod b : ℝ) = (b + 1) * (b + 4) := by
  have e := (dp_dt b).2
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.2 h), mul_one] at e
  exact_mod_cast e

lemma kappaPeriod_even {b : ℕ} (h : Even b) : 2 * (kappaPeriod b : ℝ) = (b + 1) * (b + 4) := by
  have e := (dp_dt b).2
  rw [Nat.gcd_eq_right (even_iff_two_dvd.1 h)] at e
  have : ((kappaPeriod b * 2 : ℕ) : ℝ) = (((b + 1) * (b + 4) : ℕ) : ℝ) := by rw [e]
  push_cast at this
  linarith

/-- **Corollary 2** (bounds) in the note's form: `κ_b(r) ≤ -(b+1)/L` for odd and
`κ_b(r) ≤ -b/L` for even `b`, when `r ≢ 0, 1 (mod L)`. -/
theorem cor_kappa_bound_L {b : ℕ} (hb : 1 ≤ b) {r : ℕ} (h0 : r % kappaPeriod b ≠ 0)
    (h1 : r % kappaPeriod b ≠ 1) :
    (Odd b → kappaB b r ≤ -((b : ℝ) + 1) / kappaPeriod b) ∧
      (Even b → kappaB b r ≤ -(b : ℝ) / kappaPeriod b) := by
  have hc := cor_kappa_bound hb h0 h1
  refine ⟨fun ho => by rw [kappaPeriod_odd ho]; exact hc.1, fun he => ?_⟩
  have hL : (0 : ℝ) < kappaPeriod b := by exact_mod_cast kappaPeriod_pos b
  have e := kappaPeriod_even he
  have := hc.2 he
  rw [← e] at this
  rwa [show -(2 * (b : ℝ)) / (2 * kappaPeriod b) = -(b : ℝ) / kappaPeriod b by
    field_simp] at this

/-- **Corollary 2** (equality, even `b`): `κ_b(2) = -2b/D = -b/L`. -/
theorem cor_kappa_even_eq {b : ℕ} (hb : 1 ≤ b) (he : Even b) :
    kappaB b 2 = -(2 * (b : ℝ)) / ((b + 1) * (b + 4)) := by
  have hL := kappaPeriod_ge b hb
  have h2 : 2 % kappaPeriod b = 2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨M, hM⟩ := exists_M hb 2
  have hle := (cor_kappa_bound hb (by rw [h2]; norm_num) (by rw [h2]; norm_num)).2 he
  rw [cor_kappa hb rfl hM] at hle ⊢
  have hD : (0 : ℝ) < (b + 1) * (b + 4) := by positivity
  have hM2 : M ≤ hT 2 (b : ℝ) 0 := hM.2 (Or.inl ⟨0, rfl⟩)
  have h0 : hT 2 (b : ℝ) 0 = b / 4 + 2 * b := by unfold hT; simp; ring
  rw [div_le_div_iff_of_pos_right hD] at hle
  apply le_antisymm (by rw [div_le_div_iff_of_pos_right hD]; linarith)
  rw [div_le_div_iff_of_pos_right hD]; linarith

/-- **Corollary 2** (equality, odd `b`): `κ_b(r) = -(b+1)/D = -(b+1)/L` at
`r = (b+1)(b+3)/2`. -/
theorem cor_kappa_odd_eq {b : ℕ} (hb : 1 ≤ b) (ho : Odd b) :
    kappaB b ((b + 1) * (b + 3) / 2) = -((b : ℝ) + 1) / ((b + 1) * (b + 4)) := by
  obtain ⟨j, rfl⟩ := ho
  have hr : (2 * j + 1 + 1) * (2 * j + 1 + 3) / 2 = 2 * (j + 1) * (j + 2) := by
    rw [show (2 * j + 1 + 1) * (2 * j + 1 + 3) = 2 * (2 * (j + 1) * (j + 2)) by ring]
    omega
  rw [hr]
  have hLe : (kappaPeriod (2 * j + 1) : ℝ) = (2 * j + 1 + 1) * (2 * j + 1 + 4) := by
    rw [kappaPeriod_odd ⟨j, rfl⟩]; push_cast; ring
  have hLn : kappaPeriod (2 * j + 1) = (2 * j + 2) * (2 * j + 5) := by
    have : ((kappaPeriod (2 * j + 1) : ℕ) : ℝ) = (((2 * j + 2) * (2 * j + 5) : ℕ) : ℝ) := by
      rw [hLe]; push_cast; ring
    exact_mod_cast this
  have hmod : 2 * (j + 1) * (j + 2) % kappaPeriod (2 * j + 1) = 2 * (j + 1) * (j + 2) := by
    rw [hLn]; apply Nat.mod_eq_of_lt; nlinarith
  obtain ⟨M, hM⟩ := exists_M hb (2 * (j + 1) * (j + 2))
  have hle := (cor_kappa_bound hb (by rw [hmod]; nlinarith) (by rw [hmod]; nlinarith)).1
  rw [cor_kappa hb rfl hM] at hle ⊢
  have hD : (0 : ℝ) < ((2 * j + 1 : ℕ) + 1) * ((2 * j + 1 : ℕ) + 4) := by positivity
  have hM2 : M ≤ hT (2 * (j + 1) * (j + 2)) ((2 * j + 1 : ℕ) : ℝ) (j + 1) :=
    hM.2 (Or.inl ⟨_, rfl⟩)
  have hf : Int.fract (((2 * j + 1 : ℕ) : ℝ) * ((j + 1 : ℤ) : ℝ) / ((2 * j + 1 : ℕ) + 2)) =
      ((((2 * j + 1 : ℕ) : ℤ) * (j + 1) - ((2 * j + 1 : ℕ) + 2) * (j : ℤ) : ℤ) : ℝ) /
        ((2 * j + 1 : ℕ) + 2) := by
    have hnum : (((2 * j + 1 : ℕ) : ℤ) * (j + 1) - ((2 * j + 1 : ℕ) + 2) * (j : ℤ) : ℤ) = 1 := by
      push_cast; ring
    rw [hnum, Int.fract_eq_iff]
    push_cast
    refine ⟨by positivity, ?_, ⟨j, ?_⟩⟩
    · rw [div_lt_one (by positivity)]; linarith
    · field_simp; push_cast; ring
  have h0 := hT_formula (K := ℝ) (2 * j + 1) (2 * (j + 1) * (j + 2)) (j + 1) j hf
  have hv : hT (2 * (j + 1) * (j + 2)) ((2 * j + 1 : ℕ) : ℝ) (j + 1) =
      ((2 * j + 1 : ℕ) : ℝ) / 4 + ((2 * j + 1 : ℕ) + 1) := by
    rw [h0]; push_cast; field_simp; ring
  rw [div_le_div_iff_of_pos_right hD] at hle
  apply le_antisymm (by rw [div_le_div_iff_of_pos_right hD]; linarith)
  rw [div_le_div_iff_of_pos_right hD]; linarith

end VonNeumann.Closed
