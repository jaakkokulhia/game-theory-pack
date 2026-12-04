import KuhnLean.VonNeumann.Theorem3

/-!
# Theorems 5 and 8: the second player's best guarantee without randomisation

* `theorem5_pure`: the least that the second player can hold the first player to with a pure
  strategy, `n(n-1)V₂(n)`, is the least of `U_n(0), U_n(1), …, U_n(n)`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The values of `bestReply` at the second player's pure strategies. -/
def pureValues (n : ℕ) (b : K) : Set K := {v | ∃ γ, IsPure n γ ∧ bestReply n b γ = v}

/-- The values `U_n(0), U_n(1), …, U_n(n)`. -/
def pureUn (n : ℕ) (b : K) : Set K := (fun C : ℕ => Un n b C) '' Set.Iic n

section part1

variable {n : ℕ} {b : K}

omit [IsStrictOrderedRing K] in
lemma exists_isLeast_pureUn (n : ℕ) (b : K) :
    ∃ C : ℕ, C ≤ n ∧ IsLeast (pureUn n b) (Un n b C) := by
  obtain ⟨C, hC, hmin⟩ := (range (n + 1)).exists_min_image (fun C : ℕ => Un n b C)
    ⟨0, by simp⟩
  refine ⟨C, by simpa [Nat.lt_succ_iff] using hC, ⟨C, by simpa [Nat.lt_succ_iff] using hC, rfl⟩,
    ?_⟩
  rintro _ ⟨C', hC', rfl⟩
  exact hmin C' (by simpa [Nat.lt_succ_iff] using hC')

/-- `γ_C` for a whole number `C ≤ n` is pure, and the first player wins `U_n(C)` against it. -/
lemma pure_gammaC_whole (hb : 0 < b) (hn : 1 ≤ n) {C : ℕ} (hC : C ≤ n) :
    ∃ γ : ℕ → K, IsPure n γ ∧ bestReply n b γ = Un n b C := by
  rcases Nat.lt_or_ge C n with h | h
  · refine ⟨gammaC n C 0, gammaC_isPure (Or.inl rfl), ?_⟩
    rw [bestReply_gammaC hb h le_rfl zero_le_one, add_zero]
  · have hCn : C = n := le_antisymm hC h
    refine ⟨gammaC n (n - 1) 1, gammaC_isPure (Or.inr rfl), ?_⟩
    rw [bestReply_gammaC hb (by omega) zero_le_one le_rfl, hCn, Nat.cast_sub hn]
    simp

/-- Against a pure strategy the first player wins at least `U_n(C)` for some whole `C ≤ n`. -/
lemma pure_ge_Un (hb : 0 < b) (hn : 1 ≤ n) {γ : ℕ → K} (hγ : IsPure n γ) :
    ∃ C : ℕ, C ≤ n ∧ Un n b C ≤ bestReply n b γ := by
  obtain ⟨k, θ, hk, hθ, hsum⟩ := exists_split_of_pure hn hγ
  have hle := Un_total_le_bestReply hb hn hγ.isStrategy
  rw [hsum] at hle
  rcases hθ with rfl | rfl
  · exact ⟨k, hk.le, by simpa using hle⟩
  · exact ⟨k + 1, hk, by push_cast; exact hle⟩

/-- **Theorem 5**, first part: `n(n-1)V₂(n)`, the least value of `bestReply` over the second
player's pure strategies, exists and is the least of `U_n(0), …, U_n(n)`. -/
theorem theorem5_pure (hb : 0 < b) (hn : 1 ≤ n) :
    ∃ v, IsLeast (pureValues n b) v ∧ IsLeast (pureUn n b) v := by
  obtain ⟨C, hC, hmin⟩ := exists_isLeast_pureUn n b
  refine ⟨_, ⟨?_, ?_⟩, hmin⟩
  · obtain ⟨γ, hγ, he⟩ := pure_gammaC_whole hb hn hC
    exact ⟨γ, hγ, he⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨C', hC', hle⟩ := pure_ge_Un hb hn hγ
    exact (hmin.2 ⟨C', hC', rfl⟩).trans hle

theorem isLeast_pureValues_iff (hb : 0 < b) (hn : 1 ≤ n) {v : K} :
    IsLeast (pureValues n b) v ↔ IsLeast (pureUn n b) v := by
  obtain ⟨w, h1, h2⟩ := theorem5_pure hb hn
  constructor
  · intro h; rwa [h.unique h1]
  · intro h; rwa [h.unique h2]

end part1

/-! ### Theorem 5, second part: the shift by `L` -/

section shift2

variable {n p t m : ℕ} {b : K}

/-- The least of `U_n(0), …, U_n(n)` is a lower bound for `W_n` at every whole number. -/
lemma le_Wn_of_pure (hb : 0 ≤ b) {W : K} (hW : IsLeast (pureUn n b) W) (z : ℤ) :
    W ≤ Wn n b z := by
  rcases le_total z 0 with h | h
  · have h' : (z : K) ≤ 0 := by exact_mod_cast h
    refine le_trans ?_ (Wn_zero_le hb h')
    rw [← Un_eq_Wn n hb le_rfl]
    exact hW.2 ⟨0, by simp, by simp⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hk : ((k : ℤ) : K) = (k : K) := by simp
    rw [hk, ← Un_eq_Wn n hb (Nat.cast_nonneg k)]
    rcases le_total k n with h' | h'
    · exact hW.2 ⟨k, h', rfl⟩
    · refine (hW.2 ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩).trans (Un_mono_right hb ?_ (by exact_mod_cast h'))
      have : (0 : K) ≤ n := Nat.cast_nonneg n
      nlinarith

/-- Pure guarantees after the shift: `V₂` grows at least by the shift constant. -/
theorem pure_shift_ge (hb : 0 < b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m)
    {W W' : K} (hW : IsLeast (pureUn n b) W) (hW' : IsLeast (pureUn (n + p + m) b) W') :
    W + (p * (2 * n + p - 1) + b * t ^ 2) ≤ W' := by
  obtain ⟨⟨C', -, rfl⟩, -⟩ := hW'
  have h := Wn_shift_ge (n := n) hb.le hpt hm (((C' : ℤ) - 2 * t : ℤ) : K)
  have e : ((((C' : ℤ) - 2 * t : ℤ) : K)) + 2 * t = C' := by push_cast; ring
  rw [e, ← Un_eq_Wn _ hb.le (Nat.cast_nonneg _), show m + (n + p) = n + p + m by ring] at h
  have := le_Wn_of_pure hb.le hW ((C' : ℤ) - 2 * t)
  linarith

/-- If the least of `U_n(0), …, U_n(n)` is attained at a whole `C ≤ 2n/(b+2)`, the shift adds
exactly the shift constant. -/
theorem pure_shift_le (hb : 0 < b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m)
    {W W' : K} {C : ℕ} (hC : C ≤ n) (hCw : (b + 2) * C ≤ 2 * n) (hWC : Un n b C = W)
    (hW' : IsLeast (pureUn (n + p + m) b) W') :
    W' ≤ W + (p * (2 * n + p - 1) + b * t ^ 2) := by
  have ht : 2 * t ≤ m := by
    have : 2 * (t : K) ≤ m := by rw [← hm]; nlinarith [(Nat.cast_nonneg t : (0 : K) ≤ t)]
    exact_mod_cast this
  have h := hW'.2 ⟨C + 2 * t, by simp only [Set.mem_Iic]; omega, rfl⟩
  have e := Un_shift (n := n) hb.le hpt hm (Nat.cast_nonneg C) hCw
  push_cast at h
  rw [e, hWC] at h
  exact h

end shift2

/-! ### Whole-number bets: where the pure minimum is attained -/

section wholeB

variable {B n : ℕ}

/-- For a whole-number bet `B ≥ 1` and `(B+2)² ≤ 2n`, `U_n` does not decrease to the right of
`k = ⌊2n/(B+2)⌋`: its right-hand slope there, `B⌈k/2⌉ - (B+2)A(k)`, is nonnegative. -/
lemma slope_nonneg_at (hB : 1 ≤ B) (hn : (B + 2) ^ 2 ≤ 2 * n) :
    (B : K) * halfUp (2 * n / (B + 2)) ≥ ((B : K) + 2) * cntA n (B : K) (2 * n / (B + 2)) := by
  set k := 2 * n / (B + 2) with hk
  have hk1 : (B + 2) * k ≤ 2 * n := by rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hk2 : 2 * n < (B + 2) * k + (B + 2) := by
    have := Nat.lt_mul_div_succ (2 * n) (show 0 < B + 2 by omega)
    rw [← hk] at this; linarith
  have hkB : B + 2 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hcnt : 2 * cntA n (B : K) k ≤ B := by
    have hsub : (Icc 1 (n - 1)).filter (fun i : ℕ => ((B : K) + 2) * k < 2 * (i : K)) ⊆
        Ioc ((B + 2) * k / 2) (n - 1) := by
      intro i hi
      rw [mem_filter, mem_Icc] at hi
      have : (B + 2) * k < 2 * i := by exact_mod_cast hi.2
      rw [mem_Ioc]; omega
    have := card_le_card hsub
    rw [Nat.card_Ioc] at this
    unfold cntA
    generalize (B + 2) * k = a at *
    omega
  have hh : k ≤ 2 * halfUp k := by unfold halfUp; omega
  have h1 : (B : ℕ) * (2 * cntA n (B : K) k) ≤ B * B := Nat.mul_le_mul_left _ hcnt
  have h2 : (B + 2) * (2 * cntA n (B : K) k) ≤ (B + 2) * B := Nat.mul_le_mul_left _ hcnt
  have h3 : B * (B + 2) ≤ B * (2 * halfUp k) := Nat.mul_le_mul_left _ (hkB.trans hh)
  have : (B + 2) * cntA n (B : K) k ≤ B * halfUp k := by nlinarith
  exact_mod_cast this

/-- For a whole-number bet `B ≥ 1` and `(B+2)² ≤ 2n`, the least of `U_n(0), …, U_n(n)` is
attained at a whole number `C` with `(B+2)C ≤ 2n`. -/
lemma pure_min_in_window (hB : 1 ≤ B) (hn : (B + 2) ^ 2 ≤ 2 * n) {W : K}
    (hW : IsLeast (pureUn n (B : K)) W) :
    ∃ C : ℕ, C ≤ n ∧ (B + 2) * C ≤ 2 * n ∧ Un n (B : K) C = W := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  set k := 2 * n / (B + 2) with hk
  have hk1 : (B + 2) * k ≤ 2 * n := by rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hkn : k < n := by
    rw [hk, Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  obtain ⟨⟨C, hC, rfl⟩, hl⟩ := hW
  rcases le_total C k with h | h
  · exact ⟨C, hC, le_trans (Nat.mul_le_mul_left _ h) hk1, rfl⟩
  · refine ⟨k, hkn.le, hk1, le_antisymm ?_ (hl ⟨k, hkn.le, rfl⟩)⟩
    have := Un_ge_left hb hkn (C : K)
    have hs := slope_nonneg_at (K := K) hB hn
    have hCk : (k : K) ≤ C := by exact_mod_cast h
    nlinarith

end wholeB

/-! ### Theorem 5 for whole-number bets: what randomisation is worth to the second player

With `V` the least value of `U_n` on `[0, n]` (`n(n-1)V(n)`, Theorem 2) and `W` the least of
`U_n(0), …, U_n(n)` (`n(n-1)V₂(n)`, `theorem5_pure`), randomisation is worth `W - V` to the
second player, summed over the deals. -/

section worth

variable {B : ℕ}

lemma shift_eq_period (n : ℕ) : n + dp B + (B + 2) * dt B = n + kappaPeriod B := by
  rw [kappaPeriod]; ring

/-- **Theorem 5** (monotonicity): for a whole-number bet, randomisation is worth at least as much
to the second player with `n + L` cards as with `n` cards.  This holds for every `n`, not only
for `n > 2 + b/2`. -/
theorem worth2_mono (hB : 1 ≤ B) (n : ℕ) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un (n + kappaPeriod B) (B : K) '' Set.Icc 0 ((n + kappaPeriod B : ℕ) : K)) V')
    (hW' : IsLeast (pureUn (n + kappaPeriod B) (B : K)) W') :
    W - V ≤ W' - V' := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  have h1 := isLeast_shift hb cast_dp_dt cast_dt hV
  rw [shift_eq_period] at h1
  have h2 := pure_shift_ge (n := n) hb cast_dp_dt cast_dt hW (by rwa [shift_eq_period])
  rw [hV'.unique h1]
  linarith

/-- **Theorem 5** (equality), in the stronger form proved here: for a whole-number bet `B ≥ 1`
and `(B+2)² ≤ 2n`, randomisation is worth exactly as much to the second player with `n + L`
cards as with `n` cards. -/
theorem worth2_shift_eq (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un (n + kappaPeriod B) (B : K) '' Set.Icc 0 ((n + kappaPeriod B : ℕ) : K)) V')
    (hW' : IsLeast (pureUn (n + kappaPeriod B) (B : K)) W') :
    W' - V' = W - V := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  have h1 := isLeast_shift hb cast_dp_dt cast_dt hV
  rw [shift_eq_period] at h1
  have h2 := pure_shift_ge (n := n) hb cast_dp_dt cast_dt hW (by rwa [shift_eq_period])
  obtain ⟨C, hC, hCw, hWC⟩ := pure_min_in_window (K := K) hB hn hW
  have h3 := pure_shift_le (n := n) hb cast_dp_dt cast_dt hC (by exact_mod_cast hCw) hWC
    (by rwa [shift_eq_period])
  rw [hV'.unique h1]
  linarith

/-- The note's bound `n ≥ 3(b+1)(b+2)(b+4)/(4b)` implies `(b+2)² ≤ 2n`. -/
lemma window_of_note_bound (hB : 1 ≤ B) {n : ℕ}
    (hn : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n) : (B + 2) ^ 2 ≤ 2 * n := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)] at hn
  have : ((B : K) + 2) ^ 2 ≤ 2 * n := by nlinarith
  exact_mod_cast this

/-- **Theorem 5** (equality), as stated in the note: for `n ≥ 3(b+1)(b+2)(b+4)/(4b)`. -/
theorem worth2_shift_eq_note (hB : 1 ≤ B) {n : ℕ}
    (hn : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un (n + kappaPeriod B) (B : K) '' Set.Icc 0 ((n + kappaPeriod B : ℕ) : K)) V')
    (hW' : IsLeast (pureUn (n + kappaPeriod B) (B : K)) W') :
    W' - V' = W - V :=
  worth2_shift_eq hB (window_of_note_bound hB hn) hV hW hV' hW'

end worth


/-! ### The lattice lemma (Lemma 7) -/

section lattice

variable [FloorRing K]

/-- `dist(x, ℤ) = |x - round x|`. -/
def distZ (x : K) : K := |x - round x|

lemma distZ_nonneg (x : K) : 0 ≤ distZ x := abs_nonneg _

lemma distZ_le (x : K) (z : ℤ) : distZ x ≤ |x - z| := round_le x z

lemma distZ_le_half (x : K) : distZ x ≤ 1 / 2 := abs_sub_round x

lemma distZ_sq_le (x : K) : distZ x ^ 2 ≤ 1 / 4 := by
  have := distZ_le_half x; have := distZ_nonneg x; nlinarith

lemma distZ_add_int (x : K) (z : ℤ) : distZ (x + z) = distZ x := by
  apply le_antisymm
  · have := distZ_le (x + z) (round x + z)
    push_cast at this; rwa [show x + z - (round x + z) = x - round x by ring] at this
  · have := distZ_le x (round (x + z) - z)
    push_cast at this; rwa [show x - (round (x + z) - z) = x + z - round (x + z) by ring] at this

lemma distZ_int_sub (x : K) (z : ℤ) : distZ ((z : K) - x) = distZ x := by
  apply le_antisymm
  · have := distZ_le ((z : K) - x) (z - round x)
    push_cast at this
    rwa [show (z : K) - x - (z - round x) = -(x - round x) by ring, abs_neg] at this
  · have := distZ_le x (z - round ((z : K) - x))
    push_cast at this
    rwa [show x - (z - round ((z : K) - x)) = -((z : K) - x - round ((z : K) - x)) by ring,
      abs_neg] at this

lemma distZ_eq_of_near {x : K} {m : ℤ} (h : |x - m| ≤ 1 / 2) : distZ x = |x - m| := by
  refine le_antisymm (distZ_le x m) ?_
  by_cases hm : m = round x
  · rw [distZ, hm]
  · have h1 : (1 : K) ≤ |(m : K) - round x| := by
      have := Int.one_le_abs (sub_ne_zero.2 hm); exact_mod_cast this
    have h2 : |(m : K) - round x| ≤ |x - m| + distZ x := by
      rw [distZ]
      calc |(m : K) - round x| = |-(x - m) + (x - round x)| := by ring_nf
        _ ≤ |-(x - m)| + |x - round x| := abs_add_le _ _
        _ = |x - m| + |x - round x| := by rw [abs_neg]
    linarith

lemma distZ_le_abs (x : K) : distZ x ≤ |x| := by simpa using distZ_le x 0

omit [FloorRing K] in
/-- The terms `(2x - 2k + 1)⁺` with `k ≤ m` are positive and the others vanish. -/
lemma lattice_sum_of_near {x : K} {m N : ℕ} (hm : m ≤ N) (h : |x - m| ≤ 1 / 2) :
    ∑ k ∈ Icc 1 N, max (2 * x - 2 * k + 1) 0 = 2 * m * x - m ^ 2 := by
  have hab := abs_le.1 h
  have e : ∀ k ∈ Icc 1 N, max (2 * x - 2 * (k : K) + 1) 0 =
      if k ≤ m then 2 * x - 2 * k + 1 else 0 := by
    intro k _
    split_ifs with hk
    · have : (k : K) ≤ m := by exact_mod_cast hk
      exact max_eq_left (by linarith)
    · have : (m : K) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      exact max_eq_right (by linarith)
  rw [sum_congr rfl e, ← sum_filter]
  have hf : (Icc 1 N).filter (fun k => k ≤ m) = Icc 1 m := by
    ext k; simp only [mem_filter, mem_Icc]; omega
  rw [hf]
  clear e hf hab h hm
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma exists_near {x : K} {N : ℕ} (h0 : -1 / 2 ≤ x) (h1 : x ≤ N + 1 / 2) :
    ∃ m : ℕ, m ≤ N ∧ |x - m| ≤ 1 / 2 := by
  have hx : 0 ≤ x + 1 / 2 := by linarith
  rcases le_total ⌊x + 1 / 2⌋₊ N with h | h
  · refine ⟨_, h, abs_le.2 ⟨?_, ?_⟩⟩
    · have := Nat.floor_le hx; linarith
    · have := Nat.lt_floor_add_one (x + 1 / 2); linarith
  · refine ⟨N, le_rfl, abs_le.2 ⟨?_, by linarith⟩⟩
    have : (N : K) ≤ ⌊x + 1 / 2⌋₊ := by exact_mod_cast h
    have := Nat.floor_le hx; linarith

/-- **Lemma 7**: `∑_{k=1}^N 2(x - k + 1/2)⁺ = x² - dist(x, ℤ)²` for `-1/2 ≤ x ≤ N + 1/2`. -/
theorem lattice_sum {x : K} {N : ℕ} (h0 : -1 / 2 ≤ x) (h1 : x ≤ N + 1 / 2) :
    ∑ k ∈ Icc 1 N, max (2 * x - 2 * k + 1) 0 = x ^ 2 - distZ x ^ 2 := by
  obtain ⟨m, hm, h⟩ := exists_near h0 h1
  rw [lattice_sum_of_near hm h]
  have := distZ_eq_of_near (x := x) (m := (m : ℤ)) (by rw [Int.cast_natCast]; exact h)
  rw [this]; simp only [Int.cast_natCast, sq_abs]; ring

/-- Below `-1/2` the sum vanishes, so `≤` holds for every `x ≤ N + 1/2`. -/
lemma lattice_sum_le {x : K} {N : ℕ} (h1 : x ≤ N + 1 / 2) :
    ∑ k ∈ Icc 1 N, max (2 * x - 2 * k + 1) 0 ≤ x ^ 2 - distZ x ^ 2 := by
  rcases le_total (-1 / 2) x with h0 | h0
  · exact (lattice_sum h0 h1).le
  · rw [sum_eq_zero fun k hk => max_eq_right (by
      have : (1 : K) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
      linarith)]
    have := distZ_le_abs x
    have := distZ_nonneg x
    nlinarith [sq_abs x, abs_nonneg x]

variable {n : ℕ} {b : K}

/-- `C_n = (b+2)(2n-1)/D`, the value of `C` at the point of `ℓ_n` nearest to the origin. -/
def Cn (n : ℕ) (b : K) : K := (b + 2) * (2 * n - 1) / ((b + 1) * (b + 4))

/-- `b c²/D` with `c = n - 1/2`: the main term `q(P_n)`. -/
def baseTerm (n : ℕ) (b : K) : K := b * ((n : K) - 1 / 2) ^ 2 / ((b + 1) * (b + 4))

/-- `g_n(C) = D(C - C_n)²/4 - dist(c - (b+2)C/2, ℤ)² - b dist(C/2, ℤ)²`. -/
def gn (n : ℕ) (b C : K) : K :=
  (b + 1) * (b + 4) * (C - Cn n b) ^ 2 / 4 - distZ ((n : K) - 1 / 2 - (b + 2) * C / 2) ^ 2 -
    b * distZ (C / 2) ^ 2

lemma pythagoras (hb : 0 ≤ b) (C : K) :
    (((n : K) - 1 / 2 - (b + 2) * C / 2) ^ 2 - distZ ((n : K) - 1 / 2 - (b + 2) * C / 2) ^ 2) +
      b * ((C / 2) ^ 2 - distZ (C / 2) ^ 2) = baseTerm n b + gn n b C := by
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  unfold baseTerm gn Cn
  field_simp
  ring

omit [IsStrictOrderedRing K] in
lemma first_sum_eq (hn : 1 ≤ n) (C : K) :
    ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * C) 0 =
      ∑ k ∈ Icc 1 (n - 1), max (2 * ((n : K) - 1 / 2 - (b + 2) * C / 2) - 2 * k + 1) 0 := by
  rw [sum_Icc_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sub (by simp only [mem_Icc] at hk; omega)]
  ring_nf

omit [FloorRing K] in
lemma second_sum_eq (C : K) :
    ∑ j ∈ range n, max (C - 1 - 2 * (j : K)) 0 =
      ∑ k ∈ Icc 1 n, max (2 * (C / 2) - 2 * k + 1) 0 := by
  rw [sum_Icc_one_eq_range]
  refine sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

lemma Un_le_g (hb : 0 ≤ b) (hn : 1 ≤ n) {C : K} (hC0 : 0 ≤ C) (hCn : C ≤ n) :
    Un n b C ≤ baseTerm n b + gn n b C := by
  rw [← pythagoras hb, Un, first_sum_eq hn, second_sum_eq]
  have hn1 : ((n - 1 : ℕ) : K) = n - 1 := by rw [Nat.cast_sub hn]; simp
  refine add_le_add (lattice_sum_le (by rw [hn1]; nlinarith)) (mul_le_mul_of_nonneg_left ?_ hb)
  exact (lattice_sum (by linarith) (by linarith)).le

lemma Un_eq_g (hb : 0 ≤ b) (hn : 1 ≤ n) {C : K} (hC0 : 0 ≤ C) (hCw : (b + 2) * C ≤ 2 * n) :
    Un n b C = baseTerm n b + gn n b C := by
  have hCn : C ≤ n := by nlinarith
  rw [← pythagoras hb, Un, first_sum_eq hn, second_sum_eq]
  have hn1 : ((n - 1 : ℕ) : K) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [lattice_sum (by linarith) (by rw [hn1]; nlinarith), lattice_sum (by linarith) (by linarith)]

end lattice


/-! ### Theorem 8: `n(n-1)V₂(n)` in closed form -/

section theorem8

variable [FloorRing K] {n : ℕ} {b : K}

/-- `μ₂(n) = min(g_n(⌊C_n⌋), g_n(⌈C_n⌉))`. -/
def mu2 (n : ℕ) (b : K) : K := min (gn n b ⌊Cn n b⌋₊) (gn n b ⌈Cn n b⌉₊)

/-- `C₀ = ⌊2n/(b+2)⌋ + 1`. -/
def C0 (n : ℕ) (b : K) : ℕ := ⌊2 * (n : K) / (b + 2)⌋₊ + 1

lemma Cn_nonneg (hb : 0 < b) (hn : 1 ≤ n) : 0 ≤ Cn n b := by
  have : (1 : K) ≤ n := by exact_mod_cast hn
  unfold Cn; apply div_nonneg <;> nlinarith

lemma Cn_le (hb : 0 < b) (hn : 1 ≤ n) : Cn n b ≤ n := by
  have : (1 : K) ≤ n := by exact_mod_cast hn
  unfold Cn; rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : K) ≤ n) (sq_nonneg b),
    mul_nonneg (Nat.cast_nonneg n : (0 : K) ≤ n) hb.le]

lemma gn_far (hb : 0 < b) {C : K} (h : 1 ≤ |C - Cn n b|) :
    ((b + 1) * (b + 4) - (1 + b)) / 4 ≤ gn n b C := by
  have h1 : 1 ≤ (C - Cn n b) ^ 2 := by rw [← sq_abs]; nlinarith
  have := distZ_sq_le ((n : K) - 1 / 2 - (b + 2) * C / 2)
  have h3 := distZ_sq_le (C / 2)
  have P : 0 ≤ (b + 1) * (b + 4) := by positivity
  unfold gn; nlinarith [mul_le_mul_of_nonneg_left h1 P, mul_le_mul_of_nonneg_left h3 hb.le]

lemma gn_near {C : K} (h : |C - Cn n b| ≤ 1 / 2) (hb : 0 < b) :
    gn n b C ≤ (b + 1) * (b + 4) / 16 := by
  have h1 : (C - Cn n b) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; have := abs_nonneg (C - Cn n b); nlinarith
  have := distZ_nonneg ((n : K) - 1 / 2 - (b + 2) * C / 2)
  have P : 0 ≤ (b + 1) * (b + 4) := by positivity
  unfold gn
  nlinarith [mul_le_mul_of_nonneg_left h1 P, sq_nonneg (distZ ((n : K) - 1 / 2 - (b + 2) * C / 2)),
    mul_nonneg hb.le (sq_nonneg (distZ (C / 2)))]

lemma far_ge_near (hb : 0 < b) : (b + 1) * (b + 4) / 16 ≤ ((b + 1) * (b + 4) - (1 + b)) / 4 := by
  nlinarith

lemma mu2_le_near (hb : 0 < b) (hn : 1 ≤ n) : mu2 n b ≤ (b + 1) * (b + 4) / 16 := by
  have h0 := Cn_nonneg hb hn
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (Cn n b)
  have c1 := Nat.le_ceil (Cn n b)
  have c2 : (⌈Cn n b⌉₊ : K) ≤ ⌊Cn n b⌋₊ + 1 := by exact_mod_cast Nat.ceil_le_floor_add_one _
  rcases le_total (Cn n b - ⌊Cn n b⌋₊) (1 / 2) with h | h
  · exact (min_le_left _ _).trans (gn_near (abs_le.2 ⟨by linarith, by linarith⟩) hb)
  · exact (min_le_right _ _).trans (gn_near (abs_le.2 ⟨by linarith, by linarith⟩) hb)

/-- `μ₂(n)` is the least value of `g_n` over all whole numbers. -/
theorem mu2_le (hb : 0 < b) (hn : 1 ≤ n) (z : ℤ) : mu2 n b ≤ gn n b z := by
  have h0 := Cn_nonneg hb hn
  by_cases hfar : 1 ≤ |(z : K) - Cn n b|
  · exact (mu2_le_near hb hn).trans ((far_ge_near hb).trans (gn_far hb hfar))
  · push Not at hfar
    obtain ⟨h1, h2⟩ := abs_lt.1 hfar
    have hz : 0 ≤ z := by
      by_contra hz; push Not at hz
      have : (z : K) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      linarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [Int.cast_natCast] at h1 h2 ⊢
    rcases le_total (k : K) (Cn n b) with h | h
    · have e : ⌊Cn n b⌋₊ = k := by
        apply le_antisymm
        · have := Nat.floor_le h0
          have : (⌊Cn n b⌋₊ : K) < k + 1 := by linarith
          exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
        · exact Nat.le_floor h
      rw [← e]; exact min_le_left _ _
    · have e : ⌈Cn n b⌉₊ = k := by
        apply le_antisymm (Nat.ceil_le.2 h)
        have := Nat.le_ceil (Cn n b)
        have : (k : K) < ⌈Cn n b⌉₊ + 1 := by linarith
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      rw [← e]; exact min_le_right _ _

omit [FloorRing K] in
/-- For a whole number `C ≤ 2n`, `∑_{j<n} (C - 1 - 2j)⁺ = ⌊C²/4⌋`. -/
lemma second_sum_nat {C : ℕ} (hC : C ≤ 2 * n) :
    ∑ j ∈ range n, max ((C : K) - 1 - 2 * (j : K)) 0 = ((C ^ 2 / 4 : ℕ) : K) := by
  rw [second_sum_eq]
  rcases Nat.even_or_odd' C with ⟨a, rfl | rfl⟩
  · rw [lattice_sum_of_near (m := a) (by omega) (by push_cast; ring_nf; simp)]
    rw [show (2 * a) ^ 2 / 4 = a ^ 2 by
      rw [show (2 * a) ^ 2 = a ^ 2 * 4 by ring]; simp]
    push_cast; ring
  · rw [lattice_sum_of_near (m := a + 1) (by omega) (by
      push_cast; rw [show (2 * (a : K) + 1) / 2 - (a + 1) = -(1 / 2) by ring, abs_neg,
        abs_of_pos (by norm_num)])]
    rw [show (2 * a + 1) ^ 2 / 4 = a ^ 2 + a by
      rw [show (2 * a + 1) ^ 2 = (a ^ 2 + a) * 4 + 1 by ring]; omega]
    push_cast; ring

omit [FloorRing K] in
/-- For whole `C ≤ n` with `(b+2)C > 2n`, `U_n(C) = b⌊C²/4⌋`. -/
lemma Un_big {C : ℕ} (hC : C ≤ n) (hw : 2 * (n : K) < (b + 2) * C) :
    Un n b C = b * ((C ^ 2 / 4 : ℕ) : K) := by
  unfold Un
  rw [second_sum_nat (by omega), sum_eq_zero fun i hi => max_eq_right (by
    have : (i : K) + 1 ≤ n := by
      have := mem_Icc.1 hi; exact_mod_cast (show i + 1 ≤ n by omega)
    linarith), zero_add]

/-- **Theorem 8**: for every bet `b > 0` and every `n ≥ 2`, the least of `U_n(0), …, U_n(n)`,
that is `n(n-1)V₂(n)` (`theorem5_pure`), is `min(bc²/D + μ₂(n), b⌊C₀²/4⌋)`. -/
theorem theorem8 (hb : 0 < b) (hn : 2 ≤ n) :
    IsLeast (pureUn n b) (min (baseTerm n b + mu2 n b) (b * ((C0 n b ^ 2 / 4 : ℕ) : K))) := by
  have hn1 : 1 ≤ n := by omega
  have hb2 : 0 < b + 2 := by linarith
  have hnK : (2 : K) ≤ n := by exact_mod_cast hn
  have hq : (b + 2) * (2 * n / (b + 2)) = 2 * (n : K) := mul_div_cancel₀ _ hb2.ne'
  -- C₀ lies in `[0, n]`, beyond `2n/(b+2)`
  have hC0w : 2 * (n : K) < (b + 2) * C0 n b := by
    have := Nat.lt_floor_add_one (2 * (n : K) / (b + 2))
    unfold C0; push_cast
    nlinarith
  have hC0n : C0 n b ≤ n := by
    unfold C0
    have : ⌊2 * (n : K) / (b + 2)⌋₊ < n := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hb2]; nlinarith
    omega
  have hUC0 := Un_big hC0n hC0w
  -- lower bound
  have low : ∀ C : ℕ, C ≤ n →
      min (baseTerm n b + mu2 n b) (b * ((C0 n b ^ 2 / 4 : ℕ) : K)) ≤ Un n b C := by
    intro C hC
    rcases le_or_gt ((b + 2) * C) (2 * (n : K)) with h | h
    · rw [Un_eq_g hb.le hn1 (Nat.cast_nonneg C) h]
      have := mu2_le hb hn1 C
      simp only [Int.cast_natCast] at this
      exact (min_le_left _ _).trans (by linarith)
    · rw [Un_big hC h]
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
      have : C0 n b ≤ C := by
        unfold C0
        have : ⌊2 * (n : K) / (b + 2)⌋₊ < C := by
          rw [Nat.floor_lt (by positivity), div_lt_iff₀ hb2]; linarith
        omega
      exact_mod_cast Nat.div_le_div_right (Nat.pow_le_pow_left this 2)
  refine ⟨?_, by rintro _ ⟨C, hC, rfl⟩; exact low C hC⟩
  rcases le_total (baseTerm n b + mu2 n b) (b * ((C0 n b ^ 2 / 4 : ℕ) : K)) with h | h
  · rw [min_eq_left h]
    have hCn := Cn_le hb hn1
    have hfl : ⌊Cn n b⌋₊ ≤ n := (Nat.floor_le_floor hCn).trans (by simp)
    have hcl : ⌈Cn n b⌉₊ ≤ n := Nat.ceil_le.2 hCn
    have key : ∀ C : ℕ, C ≤ n → gn n b C = mu2 n b →
        baseTerm n b + mu2 n b ∈ pureUn n b := fun C hC he => by
      refine ⟨C, hC, le_antisymm ?_ ?_⟩
      · rw [← he]; exact Un_le_g hb.le hn1 (Nat.cast_nonneg C) (by exact_mod_cast hC)
      · have := low C hC; rwa [min_eq_left h] at this
    rcases min_choice (gn n b ⌊Cn n b⌋₊) (gn n b ⌈Cn n b⌉₊) with he | he
    · exact key _ hfl he.symm
    · exact key _ hcl he.symm
  · rw [min_eq_right h]; exact ⟨C0 n b, hC0n, hUC0⟩

end theorem8


/-! ### Theorem 5 for large `n`: periodicity and the symmetry `r ↔ 1 - r` -/

section symmetry

variable [FloorRing K] {B : ℕ}

lemma period_mul_two (B : ℕ) : (B + 2) * kappaPeriod B = (B + 1) * (B + 4) * dt B := by
  have hg : 0 < Nat.gcd B 2 := Nat.gcd_pos_of_pos_right _ two_pos
  have h1 := (dp_dt B).2
  have h2 : dt B * Nat.gcd B 2 = B + 2 :=
    Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left B 2) (Nat.gcd_dvd_right B 2))
  apply Nat.eq_of_mul_eq_mul_right hg
  calc (B + 2) * kappaPeriod B * Nat.gcd B 2 = (B + 2) * (kappaPeriod B * Nat.gcd B 2) := by ring
    _ = (B + 1) * (B + 4) * (dt B * Nat.gcd B 2) := by rw [h1, h2]; ring
    _ = _ := by ring

omit [IsStrictOrderedRing K] in
lemma cast_period_mul : ((B : K) + 2) * kappaPeriod B = ((B : K) + 1) * (B + 4) * dt B := by
  exact_mod_cast period_mul_two B

omit [FloorRing K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma cast_period : (kappaPeriod B : K) = dp B + ((B : K) + 2) * dt B := by
  rw [kappaPeriod]; push_cast; ring

/-- Translation by `j z₀`: `g_{n+jL}(C + 2jt) = g_n(C)`. -/
lemma gn_period (n j : ℕ) (C : K) :
    gn (n + j * kappaPeriod B) (B : K) (C + 2 * j * dt B) = gn n (B : K) C := by
  have hD : ((B : K) + 1) * (B + 4) ≠ 0 := by positivity
  have hC : Cn (n + j * kappaPeriod B) (B : K) = Cn n (B : K) + 2 * j * dt B := by
    unfold Cn; push_cast; field_simp
    linear_combination (2 * (j : K)) * cast_period_mul (K := K) (B := B)
  have e1 : ((n + j * kappaPeriod B : ℕ) : K) - 1 / 2 - ((B : K) + 2) * (C + 2 * j * dt B) / 2 =
      ((n : K) - 1 / 2 - ((B : K) + 2) * C / 2) + ((j * dp B : ℕ) : ℤ) := by
    push_cast; rw [cast_period]; ring
  have e2 : (C + 2 * j * dt B) / 2 = C / 2 + ((j * dt B : ℕ) : ℤ) := by push_cast; ring
  unfold gn
  rw [hC, e1, e2, distZ_add_int, distZ_add_int]
  ring

/-- Reflection `P ↦ j z₀ - P`: if `n + n' = jL + 1`, then `g_{n'}(2jt - C) = g_n(C)`. -/
lemma gn_reflect {n n' j : ℕ} (h : n + n' = j * kappaPeriod B + 1) (C : K) :
    gn n' (B : K) (2 * j * dt B - C) = gn n (B : K) C := by
  have hD : ((B : K) + 1) * (B + 4) ≠ 0 := by positivity
  have hn' : (n' : K) = j * kappaPeriod B + 1 - n := by
    have : ((n + n' : ℕ) : K) = ((j * kappaPeriod B + 1 : ℕ) : K) := by rw [h]
    push_cast at this; linarith
  have hC : Cn n' (B : K) = 2 * j * dt B - Cn n (B : K) := by
    unfold Cn; rw [hn']; field_simp
    linear_combination (2 * (j : K)) * cast_period_mul (K := K) (B := B)
  have e1 : (n' : K) - 1 / 2 - ((B : K) + 2) * (2 * j * dt B - C) / 2 =
      (((j * dp B : ℕ) : ℤ) : K) - ((n : K) - 1 / 2 - ((B : K) + 2) * C / 2) := by
    rw [hn']; push_cast; rw [cast_period]; ring
  have e2 : (2 * j * dt B - C) / 2 = (((j * dt B : ℕ) : ℤ) : K) - C / 2 := by push_cast; ring
  unfold gn
  rw [hC, e1, e2, distZ_int_sub, distZ_int_sub]
  ring

lemma Cn_bounds (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) :
    1 ≤ Cn n (B : K) ∧ Cn n (B : K) ≤ n - 1 := by
  have hb : (1 : K) ≤ B := by exact_mod_cast hB
  have hnK : ((B : K) + 2) ^ 2 ≤ 2 * n := by exact_mod_cast hn
  have hD : (0 : K) < ((B : K) + 1) * (B + 4) := by positivity
  unfold Cn
  constructor
  · rw [le_div_iff₀ hD]; nlinarith
  · have hn2 : (2 : K) ≤ n := by
      have : 2 ≤ n := by nlinarith
      exact_mod_cast this
    rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg (sub_nonneg.2 hn2) (by positivity : (0 : K) ≤ (B : K) ^ 2 + 3 * B)]

/-- For large `n`, `n(n-1)V(n) - bc²/D` is the least value of `g_n` on all of `K`. -/
theorem isLeast_gn_real (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) {V : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) :
    IsLeast (Set.range (gn n (B : K))) (V - baseTerm n (B : K)) := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨hC1, hC2⟩ := Cn_bounds (K := K) hB hn
  set k := 2 * n / (B + 2) with hk
  have hk1 : (B + 2) * k ≤ 2 * n := by rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hk1' : ((B : K) + 2) * k ≤ 2 * n := by exact_mod_cast hk1
  have hkn : k < n := by rw [hk, Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨C, ⟨h0, h1⟩, hC⟩, hl⟩ := hV
    rcases le_total (((B : K) + 2) * C) (2 * n) with h | h
    · exact ⟨C, by rw [← hC, Un_eq_g hb.le hn1 h0 h]; ring⟩
    · have hCk : (k : K) ≤ C := by
        by_contra hc; push Not at hc
        have : ((B : K) + 2) * C < (B + 2) * k := mul_lt_mul_of_pos_left hc (by positivity)
        linarith
      have := Un_ge_left hb hkn C
      have hs := slope_nonneg_at (K := K) hB hn
      have hle := hl ⟨k, ⟨by positivity, by exact_mod_cast hkn.le⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [show gn n (B : K) k = Un n (B : K) k - baseTerm n (B : K) by
        rw [Un_eq_g hb.le hn1 (Nat.cast_nonneg k) hk1']; ring]
      rw [← hk] at hs
      have : Un n (B : K) k ≤ V := by
        rw [← hC]; nlinarith [mul_nonneg (sub_nonneg.2 hCk) (sub_nonneg.2 hs)]
      linarith
  · rintro _ ⟨C, rfl⟩
    by_cases hC : 0 ≤ C ∧ C ≤ n
    · have := hV.2 ⟨C, ⟨hC.1, hC.2⟩, rfl⟩
      have := Un_le_g hb.le hn1 hC.1 hC.2
      linarith
    · have hfar : 1 ≤ |C - Cn n (B : K)| := by
        rw [not_and_or] at hC
        rcases hC with h | h <;> push Not at h
        · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have g1 := gn_far hb hfar
      have g2 := hV.2 ⟨Cn n (B : K), ⟨by linarith, by linarith⟩, rfl⟩
      have g3 := Un_le_g hb.le hn1 (show 0 ≤ Cn n (B : K) by linarith) (by linarith)
      have g4 : gn n (B : K) (Cn n (B : K)) ≤ 0 := by
        unfold gn
        nlinarith [sq_nonneg (distZ ((n : K) - 1 / 2 - ((B : K) + 2) * Cn n (B : K) / 2)),
          mul_nonneg hb.le (sq_nonneg (distZ (Cn n (B : K) / 2)))]
      have g5 : 0 ≤ (((B : K) + 1) * (B + 4) - (1 + B)) / 4 := by nlinarith
      linarith


/-- For large `n`, `n(n-1)V₂(n) - bc²/D` is the least value of `g_n` over the whole numbers. -/
theorem isLeast_gn_pure (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) {W : K}
    (hW : IsLeast (pureUn n (B : K)) W) :
    IsLeast (Set.range fun z : ℤ => gn n (B : K) z) (W - baseTerm n (B : K)) := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨hC1, hC2⟩ := Cn_bounds (K := K) hB hn
  refine ⟨?_, ?_⟩
  · obtain ⟨C, -, hCw, hC⟩ := pure_min_in_window (K := K) hB hn hW
    refine ⟨C, ?_⟩
    simp only [Int.cast_natCast]
    rw [← hC, Un_eq_g hb.le hn1 (Nat.cast_nonneg C) (by exact_mod_cast hCw)]; ring
  · have hmu : W - baseTerm n (B : K) ≤ mu2 n (B : K) := by
      have hCn : Cn n (B : K) ≤ n := by linarith
      have hfl : ⌊Cn n (B : K)⌋₊ ≤ n := (Nat.floor_le_floor hCn).trans (by simp)
      have hcl : ⌈Cn n (B : K)⌉₊ ≤ n := Nat.ceil_le.2 hCn
      have key : ∀ C : ℕ, C ≤ n → W - baseTerm n (B : K) ≤ gn n (B : K) C := fun C hC => by
        have := hW.2 ⟨C, hC, rfl⟩
        have := Un_le_g hb.le hn1 (Nat.cast_nonneg C) (by exact_mod_cast hC)
        linarith
      exact le_min (key _ hfl) (key _ hcl)
    rintro _ ⟨z, rfl⟩
    exact hmu.trans (mu2_le hb hn1 z)

lemma range_gn_period (n j : ℕ) :
    Set.range (gn (n + j * kappaPeriod B) (B : K)) = Set.range (gn n (B : K)) := by
  ext v; constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C - 2 * j * dt B, by rw [← gn_period n j]; ring_nf⟩
  · rintro ⟨C, rfl⟩; exact ⟨_, gn_period n j C⟩

lemma range_gn_period_int (n j : ℕ) :
    (Set.range fun z : ℤ => gn (n + j * kappaPeriod B) (B : K) z) =
      Set.range fun z : ℤ => gn n (B : K) z := by
  ext v; constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z - 2 * j * dt B, ?_⟩
    simp only
    rw [← gn_period n j]; push_cast; ring_nf
  · rintro ⟨z, rfl⟩
    refine ⟨z + 2 * j * dt B, ?_⟩
    simp only
    rw [← gn_period n j]; push_cast; ring_nf

lemma range_gn_reflect {n n' j : ℕ} (h : n + n' = j * kappaPeriod B + 1) :
    Set.range (gn n' (B : K)) = Set.range (gn n (B : K)) := by
  ext v; constructor
  · rintro ⟨C, rfl⟩
    exact ⟨2 * j * dt B - C, by rw [← gn_reflect h]; ring_nf⟩
  · rintro ⟨C, rfl⟩; exact ⟨_, gn_reflect h C⟩

lemma range_gn_reflect_int {n n' j : ℕ} (h : n + n' = j * kappaPeriod B + 1) :
    (Set.range fun z : ℤ => gn n' (B : K) z) = Set.range fun z : ℤ => gn n (B : K) z := by
  ext v; constructor
  · rintro ⟨z, rfl⟩
    refine ⟨2 * j * dt B - z, ?_⟩
    simp only
    rw [← gn_reflect h]; push_cast; ring_nf
  · rintro ⟨z, rfl⟩
    refine ⟨2 * j * dt B - z, ?_⟩
    simp only
    rw [← gn_reflect h]; push_cast; ring_nf

/-- For large `n`, what randomisation is worth to the second player is `μ₂(n) - μ(n)`, the
difference of the least values of `g_n` over the whole numbers and over `K`. -/
lemma worth_eq_g (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) {V W : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    {μ μ₂ : K} (hμ : IsLeast (Set.range (gn n (B : K))) μ)
    (hμ₂ : IsLeast (Set.range fun z : ℤ => gn n (B : K) z) μ₂) : W - V = μ₂ - μ := by
  have := hμ.unique (isLeast_gn_real hB hn hV)
  have := hμ₂.unique (isLeast_gn_pure hB hn hW)
  linarith

/-- **Theorem 5** (periodicity): for a whole-number bet and `(b+2)² ≤ 2n`, what randomisation is
worth to the second player is the same at `n` and `n + jL`. -/
theorem worth2_periodic (hB : 1 ≤ B) {n : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n) (j : ℕ) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un (n + j * kappaPeriod B) (B : K) ''
      Set.Icc 0 ((n + j * kappaPeriod B : ℕ) : K)) V')
    (hW' : IsLeast (pureUn (n + j * kappaPeriod B) (B : K)) W') :
    W' - V' = W - V := by
  have hn' : (B + 2) ^ 2 ≤ 2 * (n + j * kappaPeriod B) := by omega
  have h1 := isLeast_gn_real hB hn hV
  have h2 := isLeast_gn_pure hB hn hW
  rw [worth_eq_g hB hn' hV' hW' (by rw [range_gn_period]; exact h1)
    (by rw [range_gn_period_int]; exact h2), worth_eq_g hB hn hV hW h1 h2]

/-- **Theorem 5** (symmetry): for a whole-number bet, if `n + n' ≡ 1 (mod L)` and both are large,
what randomisation is worth to the second player is the same at `n` and `n'`. -/
theorem worth2_symm (hB : 1 ≤ B) {n n' j : ℕ} (hn : (B + 2) ^ 2 ≤ 2 * n)
    (hn' : (B + 2) ^ 2 ≤ 2 * n') (h : n + n' = j * kappaPeriod B + 1) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un n' (B : K) '' Set.Icc 0 n') V') (hW' : IsLeast (pureUn n' (B : K)) W') :
    W' - V' = W - V := by
  have h1 := isLeast_gn_real hB hn hV
  have h2 := isLeast_gn_pure hB hn hW
  rw [worth_eq_g hB hn' hV' hW' (by rw [range_gn_reflect h]; exact h1)
    (by rw [range_gn_reflect_int h]; exact h2), worth_eq_g hB hn hV hW h1 h2]

/-- **Theorem 5** (dependence on `r = n mod L` only), with the note's bound. -/
theorem worth2_mod (hB : 1 ≤ B) {n n' : ℕ}
    (hn : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n)
    (hn' : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n')
    (hmod : n ≡ n' [MOD kappaPeriod B]) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un n' (B : K) '' Set.Icc 0 n') V') (hW' : IsLeast (pureUn n' (B : K)) W') :
    W' - V' = W - V := by
  have w := window_of_note_bound hB hn
  have w' := window_of_note_bound hB hn'
  rcases le_total n n' with h | h
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' h).1 hmod
    have e : n' = n + j * kappaPeriod B := by rw [mul_comm]; omega
    subst e; exact worth2_periodic hB w j hV hW hV' hW'
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' h).1 hmod.symm
    have e : n = n' + j * kappaPeriod B := by rw [mul_comm]; omega
    subst e; exact (worth2_periodic hB w' j hV' hW' hV hW).symm

/-- **Theorem 5** (symmetry `r ↔ 1 - r`), with the note's bound. -/
theorem worth2_symm_note (hB : 1 ≤ B) {n n' : ℕ}
    (hn : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n)
    (hn' : (3 * ((B : K) + 1) * (B + 2) * (B + 4)) / (4 * B) ≤ n')
    (hmod : n + n' ≡ 1 [MOD kappaPeriod B]) {V W V' W' : K}
    (hV : IsLeast (Un n (B : K) '' Set.Icc 0 n) V) (hW : IsLeast (pureUn n (B : K)) W)
    (hV' : IsLeast (Un n' (B : K) '' Set.Icc 0 n') V') (hW' : IsLeast (pureUn n' (B : K)) W') :
    W' - V' = W - V := by
  have w := window_of_note_bound hB hn
  have h1 : 1 ≤ n := by nlinarith
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
  exact worth2_symm (j := j) hB w (window_of_note_bound hB hn') (by rw [mul_comm]; omega)
    hV hW hV' hW'

end symmetry

end VonNeumann
