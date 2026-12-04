import KuhnLean.VonNeumann.Value

/-!
# Theorem 4 and Proposition 2: the lattice description of the correction `κ_b`

Notation of the note: `D = (b+1)(b+4)`, `q(x, y) = x² + b y²`, `d(P)² = min_{z ∈ ℤ²} q(P - z)`,
`ℓ_n` the line `x + (b+2) y = n - 1/2` and `P_n = (n - 1/2)(b, b+2)/D`.

* `dsq b x y = (x - round x)² + b (y - round y)²` is `d(P)²` (`isLeast_dsq`).
* `hinge x N = ∑_{k=1}^N (2x - 2k + 1)⁺` equals `x² - dist(x, ℤ)²` for `-1/2 ≤ x ≤ N + 1/2`
  (Lemma 7) and is at most it for every `x`.
* `isLeast_Un_iff_line`: for every bet `b > 0` and every `n ≥ 1`, `v` is the least value of `U_n`
  on `[0, n]` if and only if `v - b(n - 1/2)²/D` is the least value of `q(P - P_n) - d(P)²` on
  `ℓ_n`.
-/

set_option linter.unusedSectionVars false

namespace VonNeumann.Kappa

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ### Lemma 7: the hinge sums and the distance to the integers -/

/-- `∑_{k=1}^N (2x - 2k + 1)⁺`. -/
def hinge (x : K) (N : ℕ) : K := ∑ k ∈ Icc 1 N, max (2 * x - 2 * k + 1) 0

lemma round_bounds (x : K) : (round x : K) ≤ x + 1 / 2 ∧ x + 1 / 2 < round x + 1 := by
  rw [round_eq]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma hinge_eq (x : K) (N : ℕ) :
    hinge x N = x ^ 2 - (x - ((min N (round x).toNat : ℕ) : K)) ^ 2 := by
  induction N with
  | zero => simp [hinge]
  | succ N ih =>
    rw [hinge, sum_Icc_succ_top (by omega), ← hinge, ih]
    obtain ⟨h1, h2⟩ := round_bounds x
    rcases le_or_gt ((N : ℤ) + 1) (round x) with h | h
    · have e1 : min (N + 1) (round x).toNat = N + 1 := by omega
      have e2 : min N (round x).toNat = N := by omega
      rw [e1, e2]
      have : ((N : ℤ) : K) + 1 ≤ (round x : K) := by exact_mod_cast h
      push_cast at this
      rw [max_eq_left (by push_cast; linarith)]; push_cast; ring
    · have e1 : min (N + 1) (round x).toNat = min N (round x).toNat := by omega
      rw [e1]
      have : (round x : K) ≤ ((N : ℤ) : K) := by exact_mod_cast (by omega : round x ≤ (N : ℤ))
      push_cast at this
      rw [max_eq_right (by push_cast; linarith)]; ring

lemma sq_sub_round_le (x : K) (z : ℤ) : (x - round x) ^ 2 ≤ (x - z) ^ 2 :=
  sq_le_sq.2 (round_le x z)

/-- An integer within `1/2` of `x` is a nearest integer. -/
lemma sq_le_of_abs_le {x : K} {X : ℤ} (hX : |x - X| ≤ 1 / 2) (z : ℤ) :
    (x - X) ^ 2 ≤ (x - z) ^ 2 := by
  rcases eq_or_ne z X with rfl | hz
  · exact le_rfl
  · apply sq_le_sq.2
    have h1 : (1 : K) ≤ |(X : K) - z| := by
      have : (1 : ℤ) ≤ |X - z| := Int.one_le_abs (sub_ne_zero.2 hz.symm)
      exact_mod_cast this
    have h2 : |(X : K) - z| ≤ |x - X| + |x - z| := by
      calc |(X : K) - z| = |-(x - X) + (x - z)| := by ring_nf
        _ ≤ |-(x - X)| + |x - z| := abs_add_le _ _
        _ = |x - X| + |x - z| := by rw [abs_neg]
    linarith

lemma hinge_le (x : K) (N : ℕ) : hinge x N ≤ x ^ 2 - (x - round x) ^ 2 := by
  rw [hinge_eq]
  have := sq_sub_round_le x ((min N (round x).toNat : ℕ) : ℤ)
  push_cast at this ⊢
  linarith

/-- **Lemma 7**: `∑_{k=1}^N 2(x - k + 1/2)⁺ = x² - dist(x, ℤ)²` for `-1/2 ≤ x ≤ N + 1/2`. -/
lemma hinge_eq_of {x : K} {N : ℕ} (h0 : -(1 / 2) ≤ x) (h1 : x ≤ N + 1 / 2) :
    hinge x N = x ^ 2 - (x - round x) ^ 2 := by
  rw [hinge_eq]
  obtain ⟨r1, r2⟩ := round_bounds x
  have hR0 : 0 ≤ round x := by
    have : (-1 : K) < round x := by linarith
    have : (-1 : ℤ) < round x := by exact_mod_cast this
    omega
  set m := min N (round x).toNat with hm
  have hmx : |x - ((m : ℤ) : K)| ≤ 1 / 2 := by
    rcases le_or_gt (round x) N with h | h
    · have : (m : ℤ) = round x := by omega
      rw [this]; exact abs_sub_round x
    · have hmN : ((m : ℤ) : K) = N := by rw [show m = N by omega]; simp
      have : ((N : ℤ) : K) + 1 ≤ round x := by exact_mod_cast (show (N : ℤ) + 1 ≤ round x by omega)
      push_cast at this
      rw [abs_le, hmN]; constructor <;> linarith
  have e1 := sq_le_of_abs_le hmx (round x)
  have e2 := sq_sub_round_le x m
  push_cast at e1 e2 ⊢
  linarith

/-! ### The lattice, the line `ℓ_n` and `U_n` -/

/-- The quadratic form `q(x, y) = x² + b y²`. -/
def qf (b x y : K) : K := x ^ 2 + b * y ^ 2

/-- `d(P)²` for `P = (x, y)`: the squared `q`-distance from the integer lattice. -/
def dsq (b x y : K) : K := (x - round x) ^ 2 + b * (y - round y) ^ 2

/-- `d(P)² = min_{z ∈ ℤ²} q(P - z)`. -/
theorem isLeast_dsq {b : K} (hb : 0 ≤ b) (x y : K) :
    IsLeast {v | ∃ z : ℤ × ℤ, v = qf b (x - z.1) (y - z.2)} (dsq b x y) := by
  refine ⟨⟨(round x, round y), rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  unfold dsq qf
  have := sq_sub_round_le x z.1
  have := mul_le_mul_of_nonneg_left (sq_sub_round_le y z.2) hb
  linarith

/-- `D = (b+1)(b+4)`. -/
def Dq (b : K) : K := (b + 1) * (b + 4)

/-- The line `ℓ_n : x + (b+2) y = n - 1/2`. -/
def lineSet (n : ℕ) (b : K) : Set (K × K) := {P | P.1 + (b + 2) * P.2 = n - 1 / 2}

/-- `P_n = (n - 1/2)(b, b+2)/D`, the point of `ℓ_n` at which `q` is least. -/
def Pn (n : ℕ) (b : K) : K × K := ((n - 1 / 2) * b / Dq b, (n - 1 / 2) * (b + 2) / Dq b)

/-- `F_n(P) = q(P - P_n) - d(P)²`. -/
def Fpt (n : ℕ) (b : K) (P : K × K) : K :=
  qf b (P.1 - (Pn n b).1) (P.2 - (Pn n b).2) - dsq b P.1 P.2

/-- The first coordinate `n - 1/2 - (b+2)C/2` of the point `P(C)` of `ℓ_n`. -/
def lineX (n : ℕ) (b C : K) : K := n - 1 / 2 - (b + 2) / 2 * C

/-- `q(P) - d(P)²` at `P(C) = (n - 1/2 - (b+2)C/2, C/2)`. -/
def Gc (n : ℕ) (b C : K) : K := qf b (lineX n b C) (C / 2) - dsq b (lineX n b C) (C / 2)

variable {n : ℕ} {b : K}

lemma Dq_pos (hb : 0 ≤ b) : 0 < Dq b := by unfold Dq; positivity

/-- Pythagoras on `ℓ_n`: `q(P) = q(P_n) + q(P - P_n)`, and `q(P_n) = b(n - 1/2)²/D`. -/
lemma qf_line (hb : 0 ≤ b) {x y : K} (h : x + (b + 2) * y = n - 1 / 2) :
    qf b x y = b * (n - 1 / 2) ^ 2 / Dq b + qf b (x - (Pn n b).1) (y - (Pn n b).2) := by
  have hD := (Dq_pos hb).ne'
  have hx : x = n - 1 / 2 - (b + 2) * y := by linarith
  subst hx
  unfold qf Pn
  field_simp
  unfold Dq
  ring

lemma Fpt_eq (hb : 0 ≤ b) {P : K × K} (hP : P ∈ lineSet n b) :
    Fpt n b P = Gc n b (2 * P.2) - b * (n - 1 / 2) ^ 2 / Dq b := by
  have hP' : P.1 + (b + 2) * P.2 = n - 1 / 2 := hP
  have hx : lineX n b (2 * P.2) = P.1 := by unfold lineX; linarith
  have hy : 2 * P.2 / 2 = P.2 := by ring
  rw [Gc, hx, hy, qf_line hb hP', Fpt]
  ring

lemma mem_lineSet (C : K) : (lineX n b C, C / 2) ∈ lineSet n b := by
  show lineX n b C + (b + 2) * (C / 2) = n - 1 / 2
  unfold lineX; ring

lemma Un_eq_hinge (hn : 1 ≤ n) (C : K) :
    Un n b C = hinge (lineX n b C) (n - 1) + b * hinge (C / 2) n := by
  unfold Un hinge
  congr 1
  · rw [sum_Icc_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_Icc.1 hk
    rw [Nat.cast_sub (by omega)]
    unfold lineX; ring_nf
  · congr 1
    rw [sum_Icc_one_eq_range]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring_nf

lemma Wn_eq_hinge (C : K) :
    Wn n b C = hinge (lineX n b C) n + b * hinge (C / 2) n := by
  unfold Wn hinge
  congr 1
  · rw [sum_range_reflect']
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_Icc.1 hk
    rw [Nat.cast_sub (by omega)]
    unfold lineX; ring_nf
  · congr 1
    rw [sum_Icc_one_eq_range]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring_nf

/-- `W_n(C) ≤ q(P(C)) - d(P(C))²` for every `C`. -/
lemma Wn_le_Gc (hb : 0 ≤ b) (C : K) : Wn n b C ≤ Gc n b C := by
  rw [Wn_eq_hinge, Gc, qf, dsq]
  have := hinge_le (lineX n b C) n
  have := mul_le_mul_of_nonneg_left (hinge_le (C / 2) n) hb
  linarith

/-- `U_n(C) = q(P(C)) - d(P(C))²` for `0 ≤ C ≤ 2n/(b+2)` (Lemma 7). -/
lemma Un_eq_Gc (hb : 0 ≤ b) (hn : 1 ≤ n) {C : K} (h0 : 0 ≤ C) (h1 : (b + 2) * C ≤ 2 * n) :
    Un n b C = Gc n b C := by
  rw [Un_eq_hinge hn, Gc, qf, dsq]
  have hn' : ((n - 1 : ℕ) : K) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hx := hinge_eq_of (x := lineX n b C) (N := n - 1)
    (by unfold lineX; nlinarith) (by rw [hn']; unfold lineX; nlinarith)
  have hy := hinge_eq_of (x := C / 2) (N := n) (by linarith)
    (by have : (0 : K) ≤ b * C := mul_nonneg hb h0; linarith)
  rw [hx, hy]; ring

/-- **The value as a minimum along `ℓ_n`** (Lemma 7 and the proof of Theorem 4(a)), for every
bet `b > 0` and every `n ≥ 1`: `v` is the least value of `U_n` on `[0, n]` if and only if
`v - b(n - 1/2)²/D` is the least value of `F_n(P) = q(P - P_n) - d(P)²` over `P ∈ ℓ_n`. -/
theorem isLeast_Un_iff_line (hb : 0 < b) (hn : 1 ≤ n) {v : K} :
    IsLeast (Un n b '' Set.Icc 0 n) v ↔
      IsLeast (Fpt n b '' lineSet n b) (v - b * (n - 1 / 2) ^ 2 / Dq b) := by
  have fwd : ∀ v, IsLeast (Un n b '' Set.Icc 0 n) v →
      IsLeast (Fpt n b '' lineSet n b) (v - b * (n - 1 / 2) ^ 2 / Dq b) := by
    intro v hv
    have hb2 : 0 < b + 2 := by linarith
    obtain ⟨⟨C0, ⟨h0, h1⟩, hC0⟩, hlow⟩ := hv
    set C1 := min C0 (2 * n / (b + 2)) with hC1def
    have hq : (b + 2) * (2 * n / (b + 2)) = 2 * n := mul_div_cancel₀ _ hb2.ne'
    have hq0 : 0 ≤ 2 * (n : K) / (b + 2) := by positivity
    have hC1a : 0 ≤ C1 := le_min h0 hq0
    have hC1b : (b + 2) * C1 ≤ 2 * n :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb2.le).trans hq.le
    have hC1 : Un n b C1 = v := by
      rcases le_total C0 (2 * n / (b + 2)) with h | h
      · rw [hC1def, min_eq_left h, hC0]
      · rw [hC1def, min_eq_right h]
        refine le_antisymm ?_ (hlow ⟨_, ⟨hq0, by rw [div_le_iff₀ hb2]; nlinarith⟩, rfl⟩)
        rw [← hC0]; exact Un_mono_right hb.le hq.ge h
    refine ⟨⟨(lineX n b C1, C1 / 2), mem_lineSet C1, ?_⟩, ?_⟩
    · rw [Fpt_eq hb.le (mem_lineSet C1), show 2 * (C1 / 2) = C1 by ring,
        ← Un_eq_Gc hb.le hn hC1a hC1b, hC1]
    · rintro _ ⟨P, hP, rfl⟩
      rw [Fpt_eq hb.le hP]
      have := le_Wn_of_isLeast hb.le ⟨⟨C0, ⟨h0, h1⟩, hC0⟩, hlow⟩ (2 * P.2)
      have := Wn_le_Gc (n := n) hb.le (2 * P.2)
      linarith
  refine ⟨fwd v, fun h => ?_⟩
  obtain ⟨C0, -, h0⟩ := exists_isBreak_isLeast hb hn
  have := (fwd _ h0).unique h
  rwa [show v = Un n b C0 by linarith]

/-! ### Theorem 4 for a whole-number bet -/

open Classical in
/-- The least value of `U_n` on `[0, n]` (which is `n(n-1)V(n)` by Theorem 2), or `0` if there
is none. -/
noncomputable def minU (n : ℕ) (b : K) : K :=
  if h : ∃ v, IsLeast (Un n b '' Set.Icc 0 n) v then h.choose else 0

lemma isLeast_minU (hb : 0 < b) (hn : 1 ≤ n) : IsLeast (Un n b '' Set.Icc 0 n) (minU n b) := by
  have h : ∃ v, IsLeast (Un n b '' Set.Icc 0 (n : K)) v :=
    let ⟨_, _, h⟩ := exists_isBreak_isLeast hb hn; ⟨_, h⟩
  unfold minU; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- `κ_b(r)` for a whole-number bet `b`: `n(n-1)V(n) - bn(n-1)/((b+1)(b+4))` at the deck size
`n = (r mod L) + L` (Theorem 2; by `minU_eq_kappa` the same at every `n ≥ 1` with `n ≡ r`). -/
noncomputable def kappa (b r : ℕ) : K :=
  minU (r % kappaPeriod b + kappaPeriod b) (b : K) -
    mainTerm (r % kappaPeriod b + kappaPeriod b) (b : K)

lemma kappaPeriod_pos (b : ℕ) : 0 < kappaPeriod b := by
  have h := (dp_dt b).2
  have : 0 < (b + 1) * (b + 4) := by positivity
  rcases Nat.eq_zero_or_pos (kappaPeriod b) with h0 | h0
  · rw [h0, zero_mul] at h; omega
  · exact h0

lemma kappaPeriod_ge_two (b : ℕ) : 2 ≤ kappaPeriod b := by
  have h := (dp_dt b).2
  have hg : Nat.gcd b 2 ≤ 2 := Nat.le_of_dvd two_pos (Nat.gcd_dvd_right b 2)
  by_contra hc
  have : kappaPeriod b * Nat.gcd b 2 ≤ 1 * 2 := Nat.mul_le_mul (by omega) hg
  nlinarith

lemma Pn_mem (hb : 0 ≤ b) : Pn n b ∈ lineSet n b := by
  have hD := (Dq_pos hb).ne'
  show (n - 1 / 2) * b / Dq b + (b + 2) * ((n - 1 / 2) * (b + 2) / Dq b) = n - 1 / 2
  field_simp; unfold Dq; ring

/-- `q(P_n - z) = (b(n - 1/2 - m)² + σ²)/D` for the lattice point `z = (p, t)`, with
`m = p + (b+2)t` and `σ = bt - (b+2)p` (eq. (decomp)). -/
lemma qf_Pn_sub (hb : 0 ≤ b) (p t : K) :
    qf b ((Pn n b).1 - p) ((Pn n b).2 - t) =
      (b * (n - 1 / 2 - (p + (b + 2) * t)) ^ 2 + (b * t - (b + 2) * p) ^ 2) / Dq b := by
  have hD := (Dq_pos hb).ne'
  unfold qf Pn
  field_simp; unfold Dq; ring

section whole

variable {b : ℕ}

lemma kappa_shift (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    minU (m + j * kappaPeriod b) (b : K) - mainTerm (m + j * kappaPeriod b) (b : K) =
      minU m (b : K) - mainTerm m (b : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, show m + (j + 1) * kappaPeriod b = m + j * kappaPeriod b + kappaPeriod b by ring]
    exact kappa_periodic hb _ (isLeast_minU hb' (by omega)) (isLeast_minU hb' (by omega))

/-- `n(n-1)V(n) = bn(n-1)/((b+1)(b+4)) + κ_b(n mod L)` for **every** `n ≥ 1`. -/
theorem minU_eq_kappa (hb : 1 ≤ b) (hn : 1 ≤ n) :
    minU n (b : K) = mainTerm n (b : K) + kappa b n := by
  set L := kappaPeriod b
  have hL := kappaPeriod_pos b
  have h1 := kappa_shift (K := K) hb (m := n % L + L) (by omega) (n / L)
  have h2 := kappa_shift (K := K) hb (m := n) hn 1
  rw [show n % L + L + n / L * L = n + 1 * L by
    have := Nat.mod_add_div n L; rw [mul_comm] at this; omega] at h1
  unfold kappa
  rw [← h1, h2]; ring

lemma kappa_mod (r : ℕ) : kappa (K := K) b (r % kappaPeriod b) = kappa b r := by
  unfold kappa; rw [Nat.mod_mod]

lemma kappa_congr {r r' : ℕ} (h : r % kappaPeriod b = r' % kappaPeriod b) :
    kappa (K := K) b r = kappa b r' := by
  unfold kappa; rw [h]

/-- `q(P_n) = bn(n-1)/((b+1)(b+4)) + b/(4D)`. -/
lemma qPn_eq {b : K} (hb : 0 ≤ b) (n : ℕ) :
    b * (n - 1 / 2) ^ 2 / Dq b = mainTerm n b + b / (4 * Dq b) := by
  have hD := (Dq_pos hb).ne'
  unfold mainTerm; unfold Dq at hD ⊢; field_simp; ring

/-- **Theorem 4(a)**: for a whole-number bet `b ≥ 1`, every `r` and every `n ≥ 1` with
`n ≡ r (mod L)`, `κ_b(r) = b/(4D) + min_{P ∈ ℓ_n} (q(P - P_n) - d(P)²)`. -/
theorem theorem4a (hb : 1 ≤ b) {r : ℕ} (hn : 1 ≤ n) (hr : n % kappaPeriod b = r % kappaPeriod b) :
    IsLeast (Fpt n (b : K) '' lineSet n (b : K)) (kappa b r - (b : K) / (4 * Dq (b : K))) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have := (isLeast_Un_iff_line hb' hn).1 (isLeast_minU hb' hn)
  rwa [minU_eq_kappa hb hn, qPn_eq hb'.le, kappa_congr hr, add_sub_add_left_eq_sub] at this

/-- Bézout for `δp = b/g` and `δt = (b+2)/g`. -/
lemma dp_dt_bezout (b : ℕ) : ∃ u v : ℤ, u * dp b + v * dt b = 1 := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' b
  · have : Nat.gcd (2 * a) 2 = 2 := by simp [Nat.gcd_comm]
    have e1 : dp (2 * a) = a := by simp only [dp, this]; omega
    have e2 : dt (2 * a) = a + 1 := by simp only [dt, this]; omega
    exact ⟨-1, 1, by rw [e1, e2]; push_cast; ring⟩
  · have : Nat.gcd (2 * a + 1) 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod]
    have e1 : dp (2 * a + 1) = 2 * a + 1 := by simp only [dp, this]; omega
    have e2 : dt (2 * a + 1) = 2 * a + 3 := by simp only [dt, this]; omega
    exact ⟨a + 1, -a, by rw [e1, e2]; push_cast; ring⟩

/-- A lattice point with `σ = 0` is a multiple of `z₀ = (δp, δt)`, so `L ∣ m`. -/
lemma dvd_m_of_sigma_zero {p t : ℤ} (h : (b : ℤ) * t = (b + 2) * p) :
    (kappaPeriod b : ℤ) ∣ p + (b + 2) * t := by
  obtain ⟨u, v, huv⟩ := dp_dt_bezout b
  have e1 : ((b : ℤ) + 2) * dp b = b * dt b := by exact_mod_cast (dp_dt b).1
  have hL : (kappaPeriod b : ℤ) = dp b + (b + 2) * dt b := by unfold kappaPeriod; push_cast; ring
  have hb2 : (0 : ℤ) < b + 2 := by positivity
  have h1 : (dp b : ℤ) * (p + (b + 2) * t) = kappaPeriod b * p := by
    rw [hL]; linear_combination t * e1 + (dt b : ℤ) * h
  have h2 : (dt b : ℤ) * (p + (b + 2) * t) = kappaPeriod b * t := by
    have : ((b : ℤ) + 2) * ((dt b : ℤ) * p - dp b * t) = 0 := by
      linear_combination -(dt b : ℤ) * h - t * e1
    have : (dt b : ℤ) * p = dp b * t := by
      have := (mul_eq_zero.1 this).resolve_left hb2.ne'; linarith
    rw [hL]; linear_combination this
  refine ⟨u * p + v * t, ?_⟩
  calc p + (b + 2) * t = (u * dp b + v * dt b) * (p + (b + 2) * t) := by rw [huv, one_mul]
    _ = u * (dp b * (p + (b + 2) * t)) + v * (dt b * (p + (b + 2) * t)) := by ring
    _ = _ := by rw [h1, h2]; ring

lemma int_sq_half (k : ℤ) : (1 : K) / 4 ≤ ((k : K) - 1 / 2) ^ 2 := by
  have : (0 : ℤ) ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · nlinarith
    · nlinarith
  have : (0 : K) ≤ (k : K) * (k - 1) := by exact_mod_cast this
  nlinarith

lemma int_sq_half' {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ 1) : (9 : K) / 4 ≤ ((k : K) - 1 / 2) ^ 2 := by
  have : (2 : ℤ) ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 2 ≤ k := by omega
      nlinarith
  have : (2 : K) ≤ (k : K) * (k - 1) := by exact_mod_cast this
  nlinarith

/-- `d(P_n)² ≥ b/(4D) + 1/D` when `n ≢ 0, 1 (mod L)` (proof of Theorem 4(b)). -/
theorem dsq_Pn_ge (hb : 1 ≤ b) (h0 : n % kappaPeriod b ≠ 0) (h1 : n % kappaPeriod b ≠ 1) :
    (b : K) / (4 * Dq (b : K)) + 1 / Dq (b : K) ≤ dsq (b : K) (Pn n (b : K)).1 (Pn n (b : K)).2 := by
  have hb' : (1 : K) ≤ b := by exact_mod_cast hb
  have hD := Dq_pos (b := (b : K)) (by linarith)
  set p := round (Pn n (b : K)).1
  set t := round (Pn n (b : K)).2
  have hd : dsq (b : K) (Pn n (b : K)).1 (Pn n (b : K)).2 =
      qf (b : K) ((Pn n (b : K)).1 - p) ((Pn n (b : K)).2 - t) := rfl
  rw [hd, qf_Pn_sub (by linarith)]
  set σ : ℤ := b * t - (b + 2) * p with hσ
  set k : ℤ := n - (p + (b + 2) * t) with hk
  have eσ : (b : K) * t - (b + 2) * p = σ := by rw [hσ]; push_cast; ring
  have ek : (n : K) - 1 / 2 - (p + (b + 2) * t) = (k : K) - 1 / 2 := by rw [hk]; push_cast; ring
  rw [eσ, ek, show (b : K) / (4 * Dq (b : K)) + 1 / Dq (b : K) = ((b : K) / 4 + 1) / Dq (b : K)
    by ring, div_le_div_iff_of_pos_right hD]
  have hk1 := int_sq_half (K := K) k
  rcases eq_or_ne σ 0 with hs | hs
  · have hdvd := dvd_m_of_sigma_zero (b := b) (p := p) (t := t) (by omega)
    have hL2 := kappaPeriod_ge_two b
    have hmod : ((n % kappaPeriod b : ℕ) : ℤ) = (n : ℤ) % (kappaPeriod b : ℤ) := by push_cast; rfl
    obtain ⟨j, hj⟩ := hdvd
    have hk0 : k ≠ 0 := by
      intro hk0
      have : (n : ℤ) % (kappaPeriod b : ℤ) = 0 := by
        rw [show (n : ℤ) = kappaPeriod b * j by omega, Int.mul_emod_right]
      omega
    have hk1' : k ≠ 1 := by
      intro hk1'
      have : (n : ℤ) % (kappaPeriod b : ℤ) = 1 := by
        rw [show (n : ℤ) = 1 + kappaPeriod b * j by omega, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by norm_num) (by omega)
      omega
    have h9 := int_sq_half' (K := K) hk0 hk1'
    rw [hs, Int.cast_zero]
    nlinarith
  · have : (1 : ℤ) ≤ σ ^ 2 := by nlinarith [Int.one_le_abs hs, sq_abs σ]
    have : (1 : K) ≤ (σ : K) ^ 2 := by exact_mod_cast this
    nlinarith

/-- **Theorem 4(b)**: for `r ≢ 0, 1 (mod L)` and every `n ≥ 1` with `n ≡ r`,
`κ_b(r) ≤ b/(4D) - d(P_n)² ≤ -1/D`. -/
theorem theorem4b (hb : 1 ≤ b) {r : ℕ} (h0 : r % kappaPeriod b ≠ 0) (h1 : r % kappaPeriod b ≠ 1)
    (hn : 1 ≤ n) (hr : n % kappaPeriod b = r % kappaPeriod b) :
    kappa b r ≤ (b : K) / (4 * Dq (b : K)) - dsq (b : K) (Pn n (b : K)).1 (Pn n (b : K)).2 ∧
      (b : K) / (4 * Dq (b : K)) - dsq (b : K) (Pn n (b : K)).1 (Pn n (b : K)).2 ≤
        -1 / Dq (b : K) := by
  have hb' : (0 : K) ≤ b := Nat.cast_nonneg b
  constructor
  · have := (theorem4a (K := K) hb hn hr).2 ⟨Pn n (b : K), Pn_mem hb', rfl⟩
    unfold Fpt qf at this
    simp only [sub_self] at this
    linarith
  · have := dsq_Pn_ge (K := K) hb (n := n) (by rwa [hr]) (by rwa [hr])
    have : -1 / Dq (b : K) = -(1 / Dq (b : K)) := by ring
    linarith

/-- `κ_b(r) ≤ -1/D` for `r ≢ 0, 1 (mod L)`. -/
theorem kappa_le (hb : 1 ≤ b) {r : ℕ} (h0 : r % kappaPeriod b ≠ 0)
    (h1 : r % kappaPeriod b ≠ 1) : kappa (K := K) b r ≤ -1 / Dq (b : K) := by
  have := theorem4b (K := K) hb h0 h1 (n := r % kappaPeriod b + kappaPeriod b)
    (by have := kappaPeriod_pos b; omega) (by rw [Nat.add_mod_right, Nat.mod_mod])
  linarith [this.1, this.2]

lemma sq_round_int_sub (a : ℤ) (x : K) : (a - x - round (a - x)) ^ 2 = (x - round x) ^ 2 := by
  apply le_antisymm
  · have := sq_sub_round_le (a - x) (a - round x)
    push_cast at this; convert this using 1; ring
  · have := sq_sub_round_le x (a - round (a - x))
    push_cast at this; convert this using 1; ring

lemma dsq_int_sub (a a' : ℤ) (x y : K) {b : K} : dsq b (a - x) (a' - y) = dsq b x y := by
  unfold dsq; rw [sq_round_int_sub, sq_round_int_sub]

/-- The map `P ↦ k z₀ - P` carries `ℓ_n` onto `ℓ_{n'}` when `n + n' = kL + 1`, and keeps `F`. -/
lemma Fpt_image_subset {n n' k : ℕ} (h : n + n' = k * kappaPeriod b + 1) :
    Fpt n (b : K) '' lineSet n (b : K) ⊆ Fpt n' (b : K) '' lineSet n' (b : K) := by
  have hb' : (0 : K) ≤ b := Nat.cast_nonneg b
  have hD := (Dq_pos hb').ne'
  have e1 : ((b : K) + 2) * dp b = b * dt b := cast_dp_dt
  have hc : (n : K) + n' = k * (dp b + (b + 2) * dt b) + 1 := by
    have : ((n + n' : ℕ) : K) = ((k * kappaPeriod b + 1 : ℕ) : K) := by rw [h]
    push_cast at this; rw [this, kappaPeriod]; push_cast; ring
  rintro _ ⟨P, hP, rfl⟩
  have hP' : P.1 + (b + 2) * P.2 = n - 1 / 2 := hP
  refine ⟨((k * dp b : ℤ) - P.1, (k * dt b : ℤ) - P.2), ?_, ?_⟩
  · show _ + _ * _ = _
    push_cast
    linear_combination -hP' - hc
  · have hPn : Pn n' (b : K) = ((k * dp b : ℤ) - (Pn n (b : K)).1,
        (k * dt b : ℤ) - (Pn n (b : K)).2) := by
      unfold Pn
      have hn' : (n' : K) = k * (dp b + (b + 2) * dt b) + 1 - n := by linarith
      ext <;> simp only <;> push_cast <;> rw [hn'] <;> field_simp <;> unfold Dq
      · linear_combination (-(2 : K) * k * ((b : K) + 2)) * e1
      · linear_combination (2 : K) * k * e1
    unfold Fpt
    rw [hPn, dsq_int_sub]
    unfold qf; ring

/-- **Theorem 4(c)**: `κ_b(r) = κ_b(1 - r)`, the indices taken modulo `L`: if
`r + r' ≡ 1 (mod L)`, then `κ_b(r) = κ_b(r')`. -/
theorem theorem4c (hb : 1 ≤ b) {r r' : ℕ} (h : (r + r') % kappaPeriod b = 1 % kappaPeriod b) :
    kappa (K := K) b r = kappa b r' := by
  set L := kappaPeriod b
  have hL := kappaPeriod_ge_two b
  set n := r % L + L
  set n' := r' % L + L
  have hn : n % L = r % L := by rw [Nat.add_mod_right, Nat.mod_mod]
  have hn' : n' % L = r' % L := by rw [Nat.add_mod_right, Nat.mod_mod]
  have hsum : (n + n') % L = 1 := by
    rw [Nat.add_mod, hn, hn', ← Nat.add_mod, h, Nat.mod_eq_of_lt (by omega)]
  have hk : n + n' = (n + n') / L * L + 1 := by
    have := Nat.mod_add_div (n + n') L; rw [hsum] at this; rw [mul_comm]; omega
  have hk' : n' + n = (n + n') / L * L + 1 := by omega
  have himg : Fpt n (b : K) '' lineSet n (b : K) = Fpt n' (b : K) '' lineSet n' (b : K) :=
    (Fpt_image_subset hk).antisymm (Fpt_image_subset hk')
  have h1 := theorem4a (K := K) hb (n := n) (by omega) hn
  have h2 := theorem4a (K := K) hb (n := n') (by omega) hn'
  rw [himg] at h1
  have := h1.unique h2
  linarith

end whole

/-! ### The closed-form terms `h_t`, `v_p` and Proposition 2 -/

/-- `h_t = b(c - tD/(b+2))² + D φ_t (1 - φ_t)` with `c = n - 1/2`, `φ_t = {bt/(b+2)}`. -/
def hT (b : K) (n : ℕ) (t : ℤ) : K :=
  b * ((n : K) - 1 / 2 - t * Dq b / (b + 2)) ^ 2 +
    Dq b * Int.fract (b * t / (b + 2)) * (1 - Int.fract (b * t / (b + 2)))

/-- `v_p = b(c - pD/b)² + bD ψ_p (1 - ψ_p)` with `c = n - 1/2`, `ψ_p = {2p/b}`. -/
def vP (b : K) (n : ℕ) (p : ℤ) : K :=
  b * ((n : K) - 1 / 2 - p * Dq b / b) ^ 2 +
    b * Dq b * Int.fract (2 * p / b) * (1 - Int.fract (2 * p / b))

/-- `d(P)² - q(P - P_n)` at the point `P(C)` of `ℓ_n` (that is, `-F_n(P(C))`). -/
def Hc (n : ℕ) (b C : K) : K :=
  dsq b (lineX n b C) (C / 2) - qf b (lineX n b C - (Pn n b).1) (C / 2 - (Pn n b).2)

/-- `q(P(C) - z) - q(P(C) - P_n)` for the lattice point `z = (p, t)`. -/
def Lz (n : ℕ) (b C : K) (p t : ℤ) : K :=
  qf b (lineX n b C - p) (C / 2 - t) - qf b (lineX n b C - (Pn n b).1) (C / 2 - (Pn n b).2)

section families

variable {n : ℕ} {b : K}

lemma Fpt_P (C : K) : Fpt n b (lineX n b C, C / 2) = -Hc n b C := by unfold Fpt Hc; ring

lemma Hc_le_Lz (hb : 0 ≤ b) (C : K) (p t : ℤ) : Hc n b C ≤ Lz n b C p t := by
  have := (isLeast_dsq hb (lineX n b C) (C / 2)).2 ⟨(p, t), rfl⟩
  unfold Hc Lz; linarith

lemma Lz_eq_Hc (hb : 0 ≤ b) {C : K} {p t : ℤ} (hx : |lineX n b C - p| ≤ 1 / 2)
    (hy : |C / 2 - t| ≤ 1 / 2) : Lz n b C p t = Hc n b C := by
  refine le_antisymm ?_ (Hc_le_Lz hb C p t)
  have h1 := sq_le_of_abs_le hx (round (lineX n b C))
  have h2 := mul_le_mul_of_nonneg_left (sq_le_of_abs_le hy (round (C / 2))) hb
  unfold Lz Hc dsq qf; linarith

/-- `C ↦ q(P(C) - z) - q(P(C) - P_n)` is affine with slope `-σ`, `σ = bt - (b+2)p`. -/
lemma Lz_sub (hb : 0 ≤ b) (C C' : K) (p t : ℤ) :
    Lz n b C' p t = Lz n b C p t - (b * t - (b + 2) * p) * (C' - C) := by
  have hD := (Dq_pos hb).ne'
  unfold Lz qf Pn lineX
  field_simp; unfold Dq; ring

/-- `h_t` as a convex combination of the lines of the straddling pair of row `t`. -/
lemma hT_row (hb : 0 < b) (C : K) (t : ℤ) :
    hT b n t = (1 - Int.fract (b * t / (b + 2))) * Dq b * Lz n b C ⌊b * t / (b + 2)⌋ t +
      Int.fract (b * t / (b + 2)) * Dq b * Lz n b C (⌊b * t / (b + 2)⌋ + 1) t := by
  have hD := (Dq_pos hb.le).ne'
  have hb2 : b + 2 ≠ 0 := by linarith
  unfold hT
  set p0 := ⌊b * t / (b + 2)⌋
  have hφ : Int.fract (b * t / (b + 2)) = b * t / (b + 2) - p0 := rfl
  rw [hφ]
  unfold Lz qf Pn lineX
  push_cast
  field_simp; unfold Dq; ring

/-- `v_p` as a convex combination of the lines of the straddling pair of column `p`. -/
lemma vP_col (hb : 0 < b) (C : K) (p : ℤ) :
    vP b n p = (1 - Int.fract ((b + 2) * p / b)) * Dq b * Lz n b C p ⌊(b + 2) * p / b⌋ +
      Int.fract ((b + 2) * p / b) * Dq b * Lz n b C p (⌊(b + 2) * p / b⌋ + 1) := by
  have hD := (Dq_pos hb.le).ne'
  have hb0 : b ≠ 0 := hb.ne'
  have e : Int.fract (2 * p / b) = Int.fract ((b + 2) * p / b) := by
    rw [show (b + 2) * p / b = (p : K) + 2 * p / b by field_simp, Int.fract_intCast_add]
  unfold vP
  rw [e]
  set t0 := ⌊(b + 2) * p / b⌋
  have hψ : Int.fract ((b + 2) * p / b) = (b + 2) * p / b - t0 := rfl
  rw [hψ]
  unfold Lz qf Pn lineX
  push_cast
  field_simp; unfold Dq; ring

lemma hT_ge (hb : 0 < b) (C : K) (t : ℤ) : Dq b * Hc n b C ≤ hT b n t := by
  rw [hT_row (n := n) hb C t]
  have hD := Dq_pos hb.le
  set φ := Int.fract (b * t / (b + 2))
  have h0 : 0 ≤ φ := Int.fract_nonneg _
  have h1 : φ < 1 := Int.fract_lt_one _
  have a1 := mul_le_mul_of_nonneg_left (Hc_le_Lz (n := n) hb.le C ⌊b * t / (b + 2)⌋ t)
    (mul_nonneg (sub_nonneg.2 h1.le) hD.le)
  have a2 := mul_le_mul_of_nonneg_left (Hc_le_Lz (n := n) hb.le C (⌊b * t / (b + 2)⌋ + 1) t)
    (mul_nonneg h0 hD.le)
  nlinarith

lemma vP_ge (hb : 0 < b) (C : K) (p : ℤ) : Dq b * Hc n b C ≤ vP b n p := by
  rw [vP_col (n := n) hb C p]
  have hD := Dq_pos hb.le
  set ψ := Int.fract ((b + 2) * p / b)
  have h0 : 0 ≤ ψ := Int.fract_nonneg _
  have h1 : ψ < 1 := Int.fract_lt_one _
  have a1 := mul_le_mul_of_nonneg_left (Hc_le_Lz (n := n) hb.le C p ⌊(b + 2) * p / b⌋)
    (mul_nonneg (sub_nonneg.2 h1.le) hD.le)
  have a2 := mul_le_mul_of_nonneg_left (Hc_le_Lz (n := n) hb.le C p (⌊(b + 2) * p / b⌋ + 1))
    (mul_nonneg h0 hD.le)
  nlinarith

/-- A lattice point with `σ = 0` nearest to `P(C)` gives `h_t = D(d(P)² - q(P - P_n))`. -/
lemma hT_eq_of_zero (hb : 0 < b) {C : K} {X t : ℤ} (h1 : Lz n b C X t = Hc n b C)
    (hs : b * t - (b + 2) * X = 0) : hT b n t = Dq b * Hc n b C := by
  have hb2 : (0 : K) < b + 2 := by linarith
  have hu : b * t / (b + 2) = (X : K) := by field_simp; linarith
  rw [hT_row hb C t, hu, Int.fract_intCast, Int.floor_intCast, h1]; ring

/-- A straddling pair `(X, t), (X+1, t)` of points nearest to `P(C)` gives
`h_t = D(d(P)² - q(P - P_n))`. -/
lemma hT_eq_of_row (hb : 0 < b) {C : K} {X t : ℤ} (h1 : Lz n b C X t = Hc n b C)
    (h2 : Lz n b C (X + 1) t = Hc n b C) (hs1 : 0 ≤ b * t - (b + 2) * X)
    (hs2 : b * t - (b + 2) * (X + 1) ≤ 0) : hT b n t = Dq b * Hc n b C := by
  have hb2 : (0 : K) < b + 2 := by linarith
  have u1 : (X : K) ≤ b * t / (b + 2) := by rw [le_div_iff₀ hb2]; linarith
  have u2 : b * t / (b + 2) ≤ X + 1 := by rw [div_le_iff₀ hb2]; linarith
  rcases u2.lt_or_eq with u2 | u2
  · have hf : ⌊b * t / (b + 2)⌋ = X := Int.floor_eq_iff.2 ⟨u1, u2⟩
    rw [hT_row hb C t, hf, h1, h2]; ring
  · have hu : b * t / (b + 2) = ((X + 1 : ℤ) : K) := by rw [u2]; push_cast; ring
    rw [hT_row hb C t, hu, Int.fract_intCast, Int.floor_intCast, h2]; ring

/-- A straddling pair `(p, Y), (p, Y+1)` of points nearest to `P(C)` gives
`v_p = D(d(P)² - q(P - P_n))`. -/
lemma vP_eq_of_col (hb : 0 < b) {C : K} {p Y : ℤ} (h1 : Lz n b C p Y = Hc n b C)
    (h2 : Lz n b C p (Y + 1) = Hc n b C) (hs1 : b * Y - (b + 2) * p ≤ 0)
    (hs2 : 0 ≤ b * (Y + 1) - (b + 2) * p) : vP b n p = Dq b * Hc n b C := by
  have u1 : (Y : K) ≤ (b + 2) * p / b := by rw [le_div_iff₀ hb]; linarith
  have u2 : (b + 2) * p / b ≤ Y + 1 := by rw [div_le_iff₀ hb]; linarith
  rcases u2.lt_or_eq with u2 | u2
  · have hf : ⌊(b + 2) * p / b⌋ = Y := Int.floor_eq_iff.2 ⟨u1, u2⟩
    rw [vP_col hb C p, hf, h1, h2]; ring
  · have hu : (b + 2) * p / b = ((Y + 1 : ℤ) : K) := by rw [u2]; push_cast; ring
    rw [vP_col hb C p, hu, Int.fract_intCast, Int.floor_intCast, h2]; ring

/-- At a maximiser of `d(P)² - q(P - P_n)` along `ℓ_n`, a lattice point nearest to a point
further along has `σ ≥ 0`. -/
lemma sigma_nonneg_of_max (hb : 0 ≤ b) {C₀ C' : K} (hmax : ∀ C, Hc n b C ≤ Hc n b C₀)
    (hC : C₀ < C') {p t : ℤ} (hx : |lineX n b C' - p| ≤ 1 / 2) (hy : |C' / 2 - t| ≤ 1 / 2) :
    0 ≤ b * t - (b + 2) * p := by
  have e := Lz_sub (n := n) hb C₀ C' p t
  rw [Lz_eq_Hc hb hx hy] at e
  have := hmax C'
  have := Hc_le_Lz (n := n) hb C₀ p t
  have : 0 ≤ (b * t - (b + 2) * p) * (C' - C₀) := by linarith
  exact nonneg_of_mul_nonneg_left this (by linarith)

lemma sigma_nonpos_of_max (hb : 0 ≤ b) {C₀ C' : K} (hmax : ∀ C, Hc n b C ≤ Hc n b C₀)
    (hC : C' < C₀) {p t : ℤ} (hx : |lineX n b C' - p| ≤ 1 / 2) (hy : |C' / 2 - t| ≤ 1 / 2) :
    b * t - (b + 2) * p ≤ 0 := by
  have e := Lz_sub (n := n) hb C₀ C' p t
  rw [Lz_eq_Hc hb hx hy] at e
  have := hmax C'
  have := Hc_le_Lz (n := n) hb C₀ p t
  have : 0 ≤ (-(b * t - (b + 2) * p)) * (C₀ - C') := by linarith
  have := nonneg_of_mul_nonneg_left this (by linarith)
  linarith

lemma lineX_add (C e : K) : lineX n b (C + e) = lineX n b C - (b + 2) / 2 * e := by
  unfold lineX; ring

/-- **Classification at a maximiser** (proof of Theorem 7 and Proposition 2): at a point `C₀`
where `d(P)² - q(P - P_n)` is largest along `ℓ_n`, either some `h_t` equals `D` times that
maximum, or the nearest lattice points are `(X, Y)` and `(X, Y+1)` with `σ < 0 < σ + b`, the point
`P(C₀)` lies on the line `y = Y + 1/2`, and `v_X` equals `D` times the maximum. -/
theorem classify_max (hb : 0 < b) {C₀ : K} (hmax : ∀ C, Hc n b C ≤ Hc n b C₀) :
    (∃ t : ℤ, hT b n t = Dq b * Hc n b C₀) ∨
      ∃ X Y : ℤ, round (lineX n b C₀) = X ∧ ⌈lineX n b C₀ - 1 / 2⌉ = X ∧ C₀ = 2 * Y + 1 ∧
        b * Y - (b + 2) * X < 0 ∧ 0 < b * (Y + 1) - (b + 2) * X ∧
        vP b n X = Dq b * Hc n b C₀ := by
  have hb2 : (0 : K) < b + 2 := by linarith
  set x := lineX n b C₀ with hx
  set y := C₀ / 2 with hy
  set XR := ⌈x - 1 / 2⌉ with hXR
  set YR := round y with hYR
  set XL := round x with hXL
  set YL := ⌈y - 1 / 2⌉ with hYL
  have aXR1 : x - 1 / 2 ≤ XR := Int.le_ceil _
  have aXR2 : (XR : K) < x - 1 / 2 + 1 := Int.ceil_lt_add_one _
  obtain ⟨aXL1, aXL2⟩ := round_bounds x
  obtain ⟨aYR1, aYR2⟩ := round_bounds y
  have aYL1 : y - 1 / 2 ≤ YL := Int.le_ceil _
  have aYL2 : (YL : K) < y - 1 / 2 + 1 := Int.ceil_lt_add_one _
  rw [← hXL] at aXL1 aXL2
  rw [← hYR] at aYR1 aYR2
  have nXR : |x - XR| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have nXL : |x - XL| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have nYR : |y - YR| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have nYL : |y - YL| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  -- the point nearest just after `C₀` has `σ ≥ 0`
  have sR : 0 ≤ b * YR - (b + 2) * XR := by
    obtain ⟨a, ea⟩ : ∃ a : K, a = x - XR + 1 / 2 := ⟨_, rfl⟩
    obtain ⟨a', ea'⟩ : ∃ a' : K, a' = YR + 1 / 2 - y := ⟨_, rfl⟩
    have ha : 0 < a := by linarith
    have ha' : 0 < a' := by linarith
    obtain ⟨ε, eε⟩ : ∃ ε : K, ε = min (a / (b + 2)) a' := ⟨_, rfl⟩
    have hε0 : 0 < ε := eε ▸ lt_min (div_pos ha hb2) ha'
    have hε1 : (b + 2) * ε ≤ a := by
      have := min_le_left (a / (b + 2)) a'; rw [← eε, le_div_iff₀ hb2] at this; linarith
    have hε2 : ε ≤ a' := eε ▸ min_le_right _ _
    refine sigma_nonneg_of_max hb.le hmax (C' := C₀ + ε) (by linarith) ?_ ?_
    · rw [lineX_add, ← hx]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · rw [add_div, ← hy]; exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the point nearest just before `C₀` has `σ ≤ 0`
  have sL : b * YL - (b + 2) * XL ≤ 0 := by
    obtain ⟨a, ea⟩ : ∃ a : K, a = XL + 1 / 2 - x := ⟨_, rfl⟩
    obtain ⟨a', ea'⟩ : ∃ a' : K, a' = y - YL + 1 / 2 := ⟨_, rfl⟩
    have ha : 0 < a := by linarith
    have ha' : 0 < a' := by linarith
    obtain ⟨ε, eε⟩ : ∃ ε : K, ε = min (a / (b + 2)) a' := ⟨_, rfl⟩
    have hε0 : 0 < ε := eε ▸ lt_min (div_pos ha hb2) ha'
    have hε1 : (b + 2) * ε ≤ a := by
      have := min_le_left (a / (b + 2)) a'; rw [← eε, le_div_iff₀ hb2] at this; linarith
    have hε2 : ε ≤ a' := eε ▸ min_le_right _ _
    refine sigma_nonpos_of_max hb.le hmax (C' := C₀ + -ε) (by linarith) ?_ ?_
    · rw [lineX_add, ← hx]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · rw [add_div, ← hy]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have dX1 : XL - XR ≤ 1 := by
    have : ((XL - XR : ℤ) : K) ≤ 1 := by push_cast; linarith
    exact_mod_cast this
  have dX2 : 0 ≤ XL - XR := by
    have : (-1 : K) < ((XL - XR : ℤ) : K) := by push_cast; linarith
    have : (-1 : ℤ) < XL - XR := by exact_mod_cast this
    omega
  have dY1 : YR - YL ≤ 1 := by
    have : ((YR - YL : ℤ) : K) ≤ 1 := by push_cast; linarith
    exact_mod_cast this
  have dY2 : 0 ≤ YR - YL := by
    have : (-1 : K) < ((YR - YL : ℤ) : K) := by push_cast; linarith
    have : (-1 : ℤ) < YR - YL := by exact_mod_cast this
    omega
  have near : ∀ {p t : ℤ}, |x - p| ≤ 1 / 2 → |y - t| ≤ 1 / 2 → Lz n b C₀ p t = Hc n b C₀ :=
    fun h1 h2 => Lz_eq_Hc hb.le h1 h2
  rcases (show XL = XR ∨ XL = XR + 1 by omega) with eX | eX <;>
    rcases (show YR = YL ∨ YR = YL + 1 by omega) with eY | eY
  · -- a single nearest point, with `σ = 0`
    left
    refine ⟨YR, hT_eq_of_zero hb (X := XR) (near nXR nYR) ?_⟩
    rw [eX] at sL; rw [eY] at sR ⊢; linarith
  · -- a column pair
    have cX : (XL : K) = XR := by exact_mod_cast eX
    have cY : (YR : K) = YL + 1 := by exact_mod_cast eY
    rw [cX] at sL
    rw [cY] at sR
    have h1 : Lz n b C₀ XR YL = Hc n b C₀ := near nXR nYL
    have h2 : Lz n b C₀ XR (YL + 1) = Hc n b C₀ := by
      have := near (p := XR) (t := YR) nXR nYR; rwa [eY] at this
    rcases sL.lt_or_eq with sL' | sL'
    · rcases sR.lt_or_eq with sR' | sR'
      · right
        refine ⟨XR, YL, eX, rfl, ?_, sL', sR',
          vP_eq_of_col hb h1 h2 sL'.le sR⟩
        have : y = YL + 1 / 2 := by linarith
        rw [hy] at this; linarith
      · left
        exact ⟨YL + 1, hT_eq_of_zero hb (X := XR) h2 (by push_cast; linarith)⟩
    · left
      exact ⟨YL, hT_eq_of_zero hb (X := XR) h1 sL'⟩
  · -- a row pair
    left
    have cX : (XL : K) = XR + 1 := by exact_mod_cast eX
    have cY : (YR : K) = YL := by exact_mod_cast eY
    have h2 : Lz n b C₀ (XR + 1) YR = Hc n b C₀ := by
      have := near (p := XL) (t := YR) nXL nYR; rwa [eX] at this
    refine ⟨YR, hT_eq_of_row hb (X := XR) (near nXR nYR) h2 sR ?_⟩
    rw [cX] at sL; rw [cY]; linarith
  · -- the four corners of a unit square
    left
    have cX : (XL : K) = XR + 1 := by exact_mod_cast eX
    have cY : (YR : K) = YL + 1 := by exact_mod_cast eY
    rw [cX] at sL nXL
    rw [cY] at sR nYR
    have n00 : Lz n b C₀ XR YL = Hc n b C₀ := near nXR nYL
    have n10 : Lz n b C₀ (XR + 1) YL = Hc n b C₀ := near (by push_cast; exact nXL) nYL
    have n01 : Lz n b C₀ XR (YL + 1) = Hc n b C₀ := near nXR (by push_cast; exact nYR)
    have n11 : Lz n b C₀ (XR + 1) (YL + 1) = Hc n b C₀ :=
      near (by push_cast; exact nXL) (by push_cast; exact nYR)
    rcases le_or_gt 0 (b * YL - (b + 2) * XR) with h0 | h0
    · exact ⟨YL, hT_eq_of_row hb n00 n10 h0 (by linarith)⟩
    · exact ⟨YL + 1, hT_eq_of_row hb n01 n11 (by push_cast; linarith) (by push_cast; linarith)⟩

/-- A maximiser of `d(P)² - q(P - P_n)` along `ℓ_n` gives the least value of `F_n`. -/
lemma isLeast_of_max {C₀ : K} (hmax : ∀ C, Hc n b C ≤ Hc n b C₀) :
    IsLeast (Fpt n b '' lineSet n b) (-Hc n b C₀) := by
  refine ⟨⟨_, mem_lineSet C₀, Fpt_P C₀⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hP' : P.1 + (b + 2) * P.2 = n - 1 / 2 := hP
  have e : P = (lineX n b (2 * P.2), 2 * P.2 / 2) := by
    ext
    · unfold lineX; simp only; linarith
    · simp only; ring
  rw [e, Fpt_P]
  linarith [hmax (2 * P.2)]

lemma exists_max (hb : 0 < b) (hn : 1 ≤ n) : ∃ C₀ : K, ∀ C, Hc n b C ≤ Hc n b C₀ := by
  obtain ⟨⟨P, hP, hPμ⟩, hlow⟩ := (isLeast_Un_iff_line hb hn).1 (isLeast_minU hb hn)
  have hP' : P.1 + (b + 2) * P.2 = n - 1 / 2 := hP
  have e : P = (lineX n b (2 * P.2), 2 * P.2 / 2) := by
    ext
    · unfold lineX; simp only; linarith
    · simp only; ring
  refine ⟨2 * P.2, fun C => ?_⟩
  have h1 := hlow ⟨_, mem_lineSet C, Fpt_P C⟩
  rw [← hPμ, e, Fpt_P] at h1
  linarith

/-- **`M_n` exists** (Theorem 7, second paragraph of the proof), for every bet `b > 0` and every
`n ≥ 1`: the numbers `h_t` and `v_p` have a least element `M_n`, and `M_n = -D μ`, where `μ` is the
least value of `q(P - P_n) - d(P)²` on `ℓ_n`. -/
theorem isLeast_Mn (hb : 0 < b) (hn : 1 ≤ n) {μ : K} (hμ : IsLeast (Fpt n b '' lineSet n b) μ) :
    IsLeast (Set.range (hT b n) ∪ Set.range (vP b n)) (-Dq b * μ) := by
  obtain ⟨C₀, hmax⟩ := exists_max hb hn
  have hμ' : μ = -Hc n b C₀ := hμ.unique (isLeast_of_max hmax)
  rw [hμ', mul_neg, neg_mul, neg_neg]
  refine ⟨?_, ?_⟩
  · rcases classify_max hb hmax with ⟨t, ht⟩ | ⟨X, -, -, -, -, -, -, hv⟩
    · exact Or.inl ⟨t, ht⟩
    · exact Or.inr ⟨X, hv⟩
  · rintro _ (⟨t, rfl⟩ | ⟨p, rfl⟩)
    · exact hT_ge hb C₀ t
    · exact vP_ge hb C₀ p

end families

section families_whole

variable {n b : ℕ}

/-- **Corollary 2, first statement**: `κ_b(r) = (b/4 - M_n)/D` for every `n ≥ 1` with
`n ≡ r (mod L)`, where `M_n` is the least of the numbers `h_t` and `v_p`. -/
theorem kappa_eq_Mn (hb : 1 ≤ b) {r : ℕ} (hn : 1 ≤ n) (hr : n % kappaPeriod b = r % kappaPeriod b)
    {M : K} (hM : IsLeast (Set.range (hT (b : K) n) ∪ Set.range (vP (b : K) n)) M) :
    kappa b r = ((b : K) / 4 - M) / Dq (b : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hD := (Dq_pos hb'.le).ne'
  have := hM.unique (isLeast_Mn hb' hn (theorem4a hb hn hr))
  rw [this]; field_simp; ring

/-- **Proposition 2, even bets**: for an even whole-number bet `b` and every `n ≥ 1`, `M_n` is the
least of the numbers `h_t`. -/
theorem prop2_even (hb : 1 ≤ b) (he : Even b) (hn : 1 ≤ n) :
    ∃ t : ℤ, IsLeast (Set.range (hT (b : K) n) ∪ Set.range (vP (b : K) n)) (hT (b : K) n t) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  obtain ⟨C₀, hmax⟩ := exists_max (K := K) hb' hn
  have hM := isLeast_Mn hb' hn (isLeast_of_max hmax)
  rw [mul_neg, neg_mul, neg_neg] at hM
  rcases classify_max hb' hmax with ⟨t, ht⟩ | ⟨X, Y, h1, h2, h3, -, -, -⟩
  · exact ⟨t, ht ▸ hM⟩
  · exfalso
    obtain ⟨a, rfl⟩ := he
    set N : ℤ := n - (2 * a + 2) * Y - a - 1
    have hxN : lineX n (((a + a : ℕ)) : K) C₀ = (N : K) - 1 / 2 := by
      rw [h3]; unfold lineX; simp only [N]; push_cast; ring
    rw [hxN, round_eq, sub_add_cancel, Int.floor_intCast] at h1
    rw [hxN, show (N : K) - 1 / 2 - 1 / 2 = ((N - 1 : ℤ) : K) by push_cast; ring,
      Int.ceil_intCast] at h2
    omega

end families_whole

lemma kappaPeriod_odd (a : ℕ) : kappaPeriod (2 * a + 1) = (2 * a + 2) * (2 * a + 5) := by
  have : Nat.gcd (2 * a + 1) 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod]
  have e1 : dp (2 * a + 1) = 2 * a + 1 := by simp only [dp, this]; omega
  have e2 : dt (2 * a + 1) = 2 * a + 3 := by simp only [dt, this]; omega
  rw [kappaPeriod, e1, e2]; ring

/-- The congruence of Proposition 2 in terms of `σ_Y = DY - (b+2)(n - (b+3)/2)`, for `b = 2a+1`. -/
lemma family_iff (a n : ℕ) :
    (∃ k, 1 ≤ k ∧ k ≤ 2 * a + 1 - 1 ∧ n % kappaPeriod (2 * a + 1) =
        ((k + 1) * ((2 * a + 1 + 3) / 2) + k * (kappaPeriod (2 * a + 1) / 2)) %
          kappaPeriod (2 * a + 1)) ↔
      ∃ Y : ℤ, -(2 * a + 1 : ℤ) < (2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) ∧
        (2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) < 0 := by
  rw [kappaPeriod_odd]
  have h1 : (2 * a + 1 + 3) / 2 = a + 2 := by omega
  have h2 : (2 * a + 2) * (2 * a + 5) / 2 = (a + 1) * (2 * a + 5) :=
    Nat.div_eq_of_eq_mul_left two_pos (by ring)
  rw [h1, h2]
  constructor
  · rintro ⟨k, hk1, hk2, hk⟩
    have hz : (n : ℤ) % ((2 * a + 2) * (2 * a + 5) : ℕ) =
        (((k + 1) * (a + 2) + k * ((a + 1) * (2 * a + 5)) : ℕ) : ℤ) %
          ((2 * a + 2) * (2 * a + 5) : ℕ) := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hk]
    obtain ⟨j, hj⟩ := (Int.ModEq.dvd hz)
    push_cast at hj
    refine ⟨k * (a + 2) - (2 * a + 3) * j, ?_, ?_⟩
    · have : (2 * a + 2) * (2 * a + 5) * ((k : ℤ) * (a + 2) - (2 * a + 3) * j) -
          (2 * a + 3) * (n - (a + 2)) = -k := by linear_combination (2 * a + 3 : ℤ) * hj
      rw [this]; omega
    · have : (2 * a + 2) * (2 * a + 5) * ((k : ℤ) * (a + 2) - (2 * a + 3) * j) -
          (2 * a + 3) * (n - (a + 2)) = -k := by linear_combination (2 * a + 3 : ℤ) * hj
      rw [this]; omega
  · rintro ⟨Y, hY1, hY2⟩
    set σ : ℤ := (2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) with hσ
    refine ⟨(-σ).toNat, by omega, by omega, ?_⟩
    have hk : (((-σ).toNat : ℕ) : ℤ) = -σ := by omega
    have hdvd : ((((2 * a + 2) * (2 * a + 5) : ℕ)) : ℤ) ∣
        ((((-σ).toNat + 1) * (a + 2) + (-σ).toNat * ((a + 1) * (2 * a + 5)) : ℕ) : ℤ) - n := by
      refine ⟨(n - (a + 2)) * (a + 2) - Y * (2 * a ^ 2 + 8 * a + 7), ?_⟩
      push_cast; rw [hk, hσ]; ring
    have := (Int.modEq_of_dvd hdvd).eq
    rw [← Int.natCast_mod, ← Int.natCast_mod] at this
    exact_mod_cast this

/-- The `b - 1` remainders of Proposition 2 are distinct (`b = 2a + 1`). -/
lemma family_distinct {a k k' : ℕ} (hk : k ≤ 2 * a) (hk' : k' ≤ 2 * a)
    (h : ((k + 1) * ((2 * a + 1 + 3) / 2) + k * (kappaPeriod (2 * a + 1) / 2)) %
        kappaPeriod (2 * a + 1) =
      ((k' + 1) * ((2 * a + 1 + 3) / 2) + k' * (kappaPeriod (2 * a + 1) / 2)) %
        kappaPeriod (2 * a + 1)) : k = k' := by
  rw [kappaPeriod_odd] at h
  have h1 : (2 * a + 1 + 3) / 2 = a + 2 := by omega
  have h2 : (2 * a + 2) * (2 * a + 5) / 2 = (a + 1) * (2 * a + 5) :=
    Nat.div_eq_of_eq_mul_left two_pos (by ring)
  rw [h1, h2] at h
  have hz : (((k + 1) * (a + 2) + k * ((a + 1) * (2 * a + 5)) : ℕ) : ℤ) %
      ((2 * a + 2) * (2 * a + 5) : ℕ) = (((k' + 1) * (a + 2) + k' * ((a + 1) * (2 * a + 5)) : ℕ) : ℤ) %
      ((2 * a + 2) * (2 * a + 5) : ℕ) := by
    rw [← Int.natCast_mod, ← Int.natCast_mod, h]
  obtain ⟨j, hj⟩ := Int.ModEq.dvd hz
  push_cast at hj
  have hd : ((2 * a + 2) * (2 * a + 5) : ℤ) ∣ (k' : ℤ) - k :=
    ⟨(2 * a + 3) * j - ((k' : ℤ) - k) * (a + 2), by linear_combination (2 * a + 3 : ℤ) * hj⟩
  have := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]; constructor <;> nlinarith)
  omega

section odd

variable {n : ℕ}

lemma Lz_sub_Hc {b : K} (C : K) (p t : ℤ) :
    Lz n b C p t - Hc n b C = qf b (lineX n b C - p) (C / 2 - t) - dsq b (lineX n b C) (C / 2) := by
  unfold Lz Hc; ring

/-- **Proposition 2, odd bets**: for an odd whole-number bet `b` and every `n ≥ 1`, the least
`M_n` of the numbers `h_t` and `v_p` exists, and every `h_t` exceeds it if and only if
`n ≡ (k+1)(b+3)/2 + kL/2 (mod L)` for some `k ∈ {1, …, b-1}`. -/
theorem prop2_odd {b : ℕ} (hb : Odd b) (hn : 1 ≤ n) :
    ∃ M : K, IsLeast (Set.range (hT (b : K) n) ∪ Set.range (vP (b : K) n)) M ∧
      ((∀ t, M < hT (b : K) n t) ↔
        ∃ k, 1 ≤ k ∧ k ≤ b - 1 ∧ n % kappaPeriod b =
          ((k + 1) * ((b + 3) / 2) + k * (kappaPeriod b / 2)) % kappaPeriod b) := by
  obtain ⟨a, rfl⟩ := hb
  have hb' : (0 : K) < ((2 * a + 1 : ℕ) : K) := by positivity
  have hD := Dq_pos (b := ((2 * a + 1 : ℕ) : K)) hb'.le
  obtain ⟨C₀, hmax⟩ := exists_max (K := K) hb' hn
  have hM := isLeast_Mn hb' hn (isLeast_of_max hmax)
  rw [mul_neg, neg_mul, neg_neg] at hM
  refine ⟨_, hM, ?_⟩
  rw [family_iff]
  constructor
  · intro hall
    rcases classify_max hb' hmax with ⟨t, ht⟩ | ⟨X, Y, h1, -, h3, h4, h5, -⟩
    · exact absurd ht (hall t).ne'
    · have hx : lineX n ((2 * a + 1 : ℕ) : K) C₀ = ((n - (2 * a + 3) * Y - a - 2 : ℤ) : K) := by
        rw [h3]; unfold lineX; push_cast; ring
      rw [hx, round_intCast] at h1
      rw [← h1] at h4 h5
      refine ⟨Y, ?_, ?_⟩
      · have : ((-(2 * a + 1 : ℤ) : ℤ) : K) <
            (((2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) : ℤ) : K) := by
          push_cast at h5 ⊢; linarith
        exact_mod_cast this
      · have : (((2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) : ℤ) : K) < 0 := by
          push_cast at h4 ⊢; linarith
        exact_mod_cast this
  · rintro ⟨Y, hY1, hY2⟩
    set bK : K := ((2 * a + 1 : ℕ) : K) with hbK
    set X : ℤ := n - (2 * a + 3) * Y - a - 2 with hX
    set CY : K := 2 * Y + 1 with hCY
    have hxC : lineX n bK CY = X := by rw [hCY, hX, hbK]; unfold lineX; push_cast; ring
    have hyC : CY / 2 = Y + 1 / 2 := by rw [hCY]; ring
    have σ1 : bK * Y - (bK + 2) * X < 0 := by
      have : (((2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) : ℤ) : K) < 0 := by
        exact_mod_cast hY2
      rw [hbK, hX]; push_cast at this ⊢; linarith
    have σ2 : 0 < bK * (Y + 1) - (bK + 2) * X := by
      have : ((-(2 * a + 1 : ℤ) : ℤ) : K) <
          (((2 * a + 2) * (2 * a + 5) * Y - (2 * a + 3) * (n - (a + 2)) : ℤ) : K) := by
        exact_mod_cast hY1
      rw [hbK, hX]; push_cast at this ⊢; linarith
    have L1 : Lz n bK CY X Y = Hc n bK CY :=
      Lz_eq_Hc hb'.le (by rw [hxC, sub_self, abs_zero]; norm_num)
        (by rw [hyC, add_sub_cancel_left, abs_of_pos (by norm_num)])
    have L2 : Lz n bK CY X (Y + 1) = Hc n bK CY :=
      Lz_eq_Hc hb'.le (by rw [hxC, sub_self, abs_zero]; norm_num)
        (by rw [hyC]; push_cast; rw [show (Y : K) + 1 / 2 - (Y + 1) = -(1 / 2) by ring,
          abs_neg, abs_of_pos (by norm_num)])
    have hmaxY : ∀ C, Hc n bK C ≤ Hc n bK CY := by
      intro C
      rcases le_total C CY with hC | hC
      · have e := Lz_sub (n := n) hb'.le CY C X Y
        have := Hc_le_Lz (n := n) hb'.le C X Y
        rw [L1] at e
        nlinarith
      · have e := Lz_sub (n := n) hb'.le CY C X (Y + 1)
        have := Hc_le_Lz (n := n) hb'.le C X (Y + 1)
        rw [L2] at e
        push_cast at e σ2
        nlinarith
    have hMY := isLeast_Mn hb' hn (isLeast_of_max hmaxY)
    rw [mul_neg, neg_mul, neg_neg] at hMY
    rw [hM.unique hMY]
    -- the lattice points nearest to `P(C_Y) = (X, Y + 1/2)`
    have nearY : ∀ p t : ℤ, Lz n bK CY p t = Hc n bK CY → p = X ∧ (t = Y ∨ t = Y + 1) := by
      intro p t h
      have e := Lz_sub_Hc (n := n) (b := bK) CY p t
      rw [h, sub_self, hxC, hyC] at e
      have hr1 : round ((X : K)) = X := round_intCast X
      have hr2 : round ((Y : K) + 1 / 2) = Y + 1 := by
        rw [round_eq, show (Y : K) + 1 / 2 + 1 / 2 = ((Y + 1 : ℤ) : K) by push_cast; ring,
          Int.floor_intCast]
      unfold dsq qf at e
      rw [hr1, hr2] at e
      have ek : (Y : K) + 1 / 2 - t = ((Y + 1 - t : ℤ) : K) - 1 / 2 := by push_cast; ring
      have ek' : (Y : K) + 1 / 2 - ((Y + 1 : ℤ) : K) = -(1 / 2) := by push_cast; ring
      rw [ek, ek'] at e
      have q1 := int_sq_half (K := K) (Y + 1 - t)
      have hp : ((X : K) - p) ^ 2 = 0 := by nlinarith [sq_nonneg ((X : K) - p)]
      have hp' : p = X := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hp
        exact_mod_cast (sub_eq_zero.1 this).symm
      refine ⟨hp', ?_⟩
      by_contra hc
      have h0 : Y + 1 - t ≠ 0 := by omega
      have h1 : Y + 1 - t ≠ 1 := by omega
      have q2 := int_sq_half' (K := K) h0 h1
      nlinarith [sq_nonneg ((X : K) - p)]
    intro t
    refine lt_of_le_of_ne (hT_ge hb' CY t) fun heq => ?_
    have hrow := hT_row (n := n) hb' CY t
    set u := bK * t / (bK + 2)
    set φ := Int.fract u
    have hφ0 : 0 ≤ φ := Int.fract_nonneg _
    have hφ1 : φ < 1 := Int.fract_lt_one _
    have a0 := Hc_le_Lz (n := n) hb'.le CY ⌊u⌋ t
    have a1 := Hc_le_Lz (n := n) hb'.le CY (⌊u⌋ + 1) t
    have t0 : 0 ≤ (1 - φ) * Dq bK * (Lz n bK CY ⌊u⌋ t - Hc n bK CY) :=
      mul_nonneg (mul_nonneg (by linarith) hD.le) (by linarith)
    have t1 : 0 ≤ φ * Dq bK * (Lz n bK CY (⌊u⌋ + 1) t - Hc n bK CY) :=
      mul_nonneg (mul_nonneg hφ0 hD.le) (by linarith)
    have hsum : (1 - φ) * Dq bK * (Lz n bK CY ⌊u⌋ t - Hc n bK CY) +
        φ * Dq bK * (Lz n bK CY (⌊u⌋ + 1) t - Hc n bK CY) = 0 := by
      rw [← heq] at hrow; linear_combination -hrow
    have z0 : (1 - φ) * Dq bK * (Lz n bK CY ⌊u⌋ t - Hc n bK CY) = 0 := by linarith
    have e0 : Lz n bK CY ⌊u⌋ t = Hc n bK CY := by
      rcases mul_eq_zero.1 z0 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (by linarith)
        · exact absurd h hD.ne'
      · linarith
    obtain ⟨hp0, ht0⟩ := nearY _ _ e0
    rcases eq_or_ne φ 0 with hφ | hφ
    · have hu : u = X := by
        have : u - ⌊u⌋ = 0 := hφ
        rw [← hp0]; linarith
      have hb2 : bK + 2 ≠ 0 := by linarith
      have hσ : bK * t - (bK + 2) * X = 0 := by
        have := hu; simp only [u] at this; field_simp at this; linarith
      rcases ht0 with rfl | rfl
      · linarith
      · push_cast at hσ; linarith
    · have z1 : φ * Dq bK * (Lz n bK CY (⌊u⌋ + 1) t - Hc n bK CY) = 0 := by linarith
      have e1 : Lz n bK CY (⌊u⌋ + 1) t = Hc n bK CY := by
        rcases mul_eq_zero.1 z1 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hφ
          · exact absurd h hD.ne'
        · linarith
      have := (nearY _ _ e1).1
      omega

end odd

end VonNeumann.Kappa
