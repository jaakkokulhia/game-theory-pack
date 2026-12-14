import KuhnLean.LimRand.Bet1

/-!
# A coin of known bias (Theorem `thm:known`, parts (a) and (b))

For the bet 1, the first player with a coin that lands heads with a known probability `p`, that
is, with probabilities in `{0, p, 1 - p, 1}` (`Works1 n p`):
* `thm_known_a : ThmKnownA` (even `n ≥ 4`): the formulas `eq:pieven`; `p` works if and only if `π`,
  `3π` and `n/2 - 1 - 3π` are sums of `d₁`, `(n-2)/2` and `n/2 - d₁` elements of `{0, p, 1 - p, 1}`
  (`works_iff`, from Theorem `thm:first`(b)); a bias that works for `n` works for `n + 18`
  (`works_shift`); no irrational bias works, nor `1/2`; `1/4` works if and only if
  `n ≡ 0, 4, 8 (mod 18)`; `5/12` works for every even `n` except 4, 6, 8, 10, 12, 20 and 30; and no
  bias works for `n = 6, 10, 12`.
* `thm_known_b : ThmKnownB` (odd `n ≥ 3`): every bias works for `n ≡ 1, 11, 13 (mod 18)`; the biases
  `1/3` and `2/3` for `n ≡ 3, 5, 9, 17`; every bias in `[1/4, 3/4]` for `n ≡ 7, 15`.

A sum of `N` elements of `{0, p, 1 - p, 1}` is `a + ip + j(1 - p)` with `a + i + j ≤ N`
(`sumOf_coin_iff`). For a rational bias `m/D` this is a finite question about natural numbers
(`Fits`, `sumOf_rat_iff`), which `decide` settles for the finitely many decks that the proof needs.
-/

namespace LimRand.Known

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis KNGaps.KuhnWorthBets
open LimRand.Integrality LimRand.Immune LimRand.First LimRand.Optimal LimRand.Bet1

/-! ## Part (b): odd `n` -/

/-- **Theorem `thm:known`(b).** For the bet 1 and odd `n ≥ 3`, the first player can play optimally
with a coin of bias `p`: for every `p ∈ [0, 1]` if `n ≡ 1, 11, 13 (mod 18)` (a strategy without
randomisation); for `p ∈ {1/3, 2/3}` if `n ≡ 3, 5, 9, 17 (mod 18)` (the strategy `x̂_n`); and for
every `p ∈ [1/4, 3/4]` if `n ≡ 7, 15 (mod 18)` (the family `x(u)` with `u = p` or `u = 1 - p`). -/
theorem thm_known_b : ThmKnownB := by
  intro n hn _
  refine ⟨fun h p _ _ => ?_, fun h => ?_, fun h p hp1 hp2 => ?_⟩
  · obtain ⟨xq, hp, hq⟩ := (theorem5 hn).2 h
    obtain ⟨x, hx⟩ := coin_of_pure (by omega) hp hq
    exact ⟨x.play p, behav1_play n x p, hx p⟩
  · obtain ⟨hb, hx⟩ := xhat_behav hn h
    refine ⟨⟨_, hb, hx⟩, ⟨_, ?_, hx⟩⟩
    rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, coinSet_one_sub]
    exact hb
  · by_cases h7 : n = 7 ∧ p < 1 / 3
    · refine ⟨(xuCoin n).play (1 - p), ?_,
        xuCoin_opt h hn (by linarith) (by linarith) (fun _ => by linarith [h7.2])⟩
      rw [← coinSet_one_sub p]
      exact behav1_play n _ _
    · exact ⟨(xuCoin n).play p, behav1_play n _ _,
        xuCoin_opt h hn hp2 hp1 (fun e => not_lt.1 fun hlt => h7 ⟨e, hlt⟩)⟩

/-! ## Sums of elements of `{0, p, 1 - p, 1}` -/

lemma sumOf_zero (S : Set ℝ) (t : ℝ) : SumOf S 0 t ↔ t = 0 := by
  constructor
  · rintro ⟨f, -, hs⟩
    simpa using hs.symm
  · rintro rfl
    exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩

lemma sumOf_succ (S : Set ℝ) (N : ℕ) (t : ℝ) :
    SumOf S (N + 1) t ↔ ∃ e ∈ S, SumOf S N (t - e) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    refine ⟨f N, hf N (by omega), f, fun i hi => hf i (by omega), ?_⟩
    rw [← hs, sum_range_succ]
    ring
  · rintro ⟨e, he, f, hf, hs⟩
    refine ⟨fun i => if i < N then f i else e, fun i hi => ?_, ?_⟩
    · show (if i < N then f i else e) ∈ S
      split_ifs with h
      · exact hf i h
      · exact he
    · have hsum : ∑ i ∈ range N, (if i < N then f i else e) = ∑ i ∈ range N, f i :=
        sum_congr rfl fun i hi => by simp [mem_range.1 hi]
      rw [sum_range_succ, hsum, hs]
      simp

/-- A sum of `N` elements of `{0, p, 1 - p, 1}` is `a + ip + j(1 - p)` with `a + i + j ≤ N`. -/
theorem sumOf_coin_iff (p : ℝ) (N : ℕ) (t : ℝ) : SumOf (coinSet p) N t ↔
    ∃ a i j : ℕ, a + i + j ≤ N ∧ t = a + i * p + j * (1 - p) := by
  induction N generalizing t with
  | zero =>
    rw [sumOf_zero]
    constructor
    · rintro rfl
      exact ⟨0, 0, 0, le_rfl, by simp⟩
    · rintro ⟨a, i, j, h, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ i = 0 ∧ j = 0 := by omega
      simp
  | succ N ih =>
    rw [sumOf_succ]
    constructor
    · rintro ⟨e, he, hs⟩
      obtain ⟨a, i, j, h, ht⟩ := (ih _).1 hs
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨a, i, j, by omega, by linarith⟩
      · exact ⟨a, i + 1, j, by omega, by push_cast; linarith⟩
      · exact ⟨a, i, j + 1, by omega, by push_cast; linarith⟩
      · exact ⟨a + 1, i, j, by omega, by push_cast; linarith⟩
    · rintro ⟨a, i, j, h, rfl⟩
      rcases a with _ | a
      · rcases i with _ | i
        · rcases j with _ | j
          · exact ⟨0, by simp [coinSet], (ih _).2 ⟨0, 0, 0, by omega, by simp⟩⟩
          · exact ⟨1 - p, by simp [coinSet], (ih _).2 ⟨0, 0, j, by omega, by push_cast; ring⟩⟩
        · exact ⟨p, by simp [coinSet], (ih _).2 ⟨0, i, j, by omega, by push_cast; ring⟩⟩
      · exact ⟨1, by simp [coinSet], (ih _).2 ⟨a, i, j, by omega, by push_cast; ring⟩⟩

lemma sumOf_coin_lin {p : ℝ} {N : ℕ} {t : ℝ} (h : SumOf (coinSet p) N t) :
    ∃ A B : ℤ, t = A + B * p := by
  obtain ⟨a, i, j, -, rfl⟩ := (sumOf_coin_iff p N t).1 h
  exact ⟨a + j, (i : ℤ) - j, by push_cast; ring⟩

/-- Adding `m` cards and `J ≤ m` to the total: `J` terms 1 and `m - J` terms 0. -/
lemma sumOf_coin_shift {p : ℝ} {N m J N' : ℕ} {t t' : ℝ} (h : SumOf (coinSet p) N t)
    (hJ : J ≤ m) (ht : t' = t + J) (hN : N' = N + m) : SumOf (coinSet p) N' t' := by
  obtain ⟨a, i, j, h1, rfl⟩ := (sumOf_coin_iff p N t).1 h
  exact (sumOf_coin_iff p N' t').2 ⟨a + J, i, j, by omega, by rw [ht]; push_cast; ring⟩

/-- For a bias `p = m/D` and a total with `Dt = T`: is `T = Da + mi + (D - m)j` with
`a + i + j ≤ N`? -/
def Fits (D m N T : ℕ) : Bool :=
  (List.range (N + 1)).any fun a => (List.range (N + 1)).any fun i =>
    (List.range (N + 1)).any fun j => decide (a + i + j ≤ N ∧ D * a + m * i + (D - m) * j = T)

lemma fits_iff {D m N T : ℕ} : Fits D m N T = true ↔
    ∃ a i j : ℕ, a + i + j ≤ N ∧ D * a + m * i + (D - m) * j = T := by
  simp only [Fits, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, i, -, j, -, h⟩
    exact ⟨a, i, j, h⟩
  · rintro ⟨a, i, j, h1, h2⟩
    exact ⟨a, by omega, i, by omega, j, by omega, h1, h2⟩

lemma sumOf_rat_iff {m D N T : ℕ} (hD : 0 < D) (hm : m ≤ D) {t : ℝ} (ht : (D : ℝ) * t = T) :
    SumOf (coinSet ((m : ℝ) / D)) N t ↔ Fits D m N T = true := by
  rw [fits_iff, sumOf_coin_iff]
  have hD' : (D : ℝ) ≠ 0 := by positivity
  refine exists_congr fun a => exists_congr fun i => exists_congr fun j =>
    and_congr_right fun _ => ?_
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast [Nat.cast_sub hm]
  constructor
  · intro h
    rw [← ht, h]
    field_simp
  · intro h
    apply mul_left_cancel₀ hD'
    rw [ht, ← h]
    field_simp

/-! ## Part (a): even `n` -/

/-- `12π = n - 3 + 2d₁` for even `n`, as a natural number. -/
def gN (n : ℕ) : ℕ := n - 3 + 2 * ((n + 4) / 6)

section even

variable {n : ℕ}

lemma half_cast (he : n % 2 = 0) : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [show 2 * m / 2 = m by omega]
  push_cast
  ring

lemma twelve_pi (hn : 4 ≤ n) (he : n % 2 = 0) : 12 * piK n (1 : ℝ) = (gN n : ℝ) := by
  obtain ⟨h1, -, -, hp, -⟩ := pieven hn he
  rw [hp, h1]
  unfold gN
  rw [Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

lemma gN_odd (hn : 4 ≤ n) (he : n % 2 = 0) : gN n % 2 = 1 := by unfold gN; omega

lemma gN_three (hn : 4 ≤ n) (he : n % 2 = 0) :
    3 ∣ gN n ↔ n % 18 = 0 ∨ n % 18 = 4 ∨ n % 18 = 8 := by
  unfold gN
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 18 ∧ n = 18 * c + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  interval_cases r <;> omega

lemma coinSet_sub (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : coinSet p ⊆ Set.Icc 0 1 := by
  rintro t (rfl | rfl | rfl | rfl) <;> constructor <;> linarith

/-- Theorem `thm:first`(b) with `S = {0, p, 1 - p, 1}` and the totals of `eq:pieven`. -/
theorem works_iff (hn : 4 ≤ n) (he : n % 2 = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Works1 n p ↔ SumOf (coinSet p) (dc1 n (1 : ℝ)) (piK n 1) ∧
      SumOf (coinSet p) ((n - 2) / 2) (3 * piK n 1) ∧
      SumOf (coinSet p) (n / 2 - dc1 n (1 : ℝ)) ((n : ℝ) / 2 - 1 - 3 * piK n 1) := by
  obtain ⟨h1, h2, hs, hp, hps, ht, hd2⟩ := pieven hn he
  unfold Works1
  rw [thm_first_b n 1 (deck0_even hn he) (fract_mu_pos he) (fract_nu_pos he) (coinSet p)
    (coinSet_sub p hp0 hp1) (by simp [coinSet]) (by simp [coinSet])]
  have e1 : n - dc2 n (1 : ℝ) = (n - 2) / 2 := by rw [h2]; omega
  have e2 : (n : ℝ) - tht n 1 = 3 * piK n 1 := by rw [ht]; ring
  have e3 : dc2 n (1 : ℝ) - dc1 n (1 : ℝ) - 1 = n / 2 - dc1 n (1 : ℝ) := by rw [h2]; omega
  have e4 : (dc2 n (1 : ℝ) : ℝ) - 1 - sig n 1 = (n : ℝ) / 2 - 1 - 3 * piK n 1 := by
    rw [hd2, hps]; ring
  rw [e1, e2, e3, e4]

lemma works_one_sub (p : ℝ) : Works1 n (1 - p) ↔ Works1 n p := by
  unfold Works1
  rw [coinSet_one_sub]

/-- A bias that works for `n` works for `n + 18`: `d₁`, `(n-2)/2` and `n/2 - d₁` grow by 3, 9 and 6,
and the three totals by 2, 6 and 3. -/
theorem works_shift (hn : 4 ≤ n) (he : n % 2 = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : Works1 n p) : Works1 (n + 18) p := by
  have hn' : 4 ≤ n + 18 := by omega
  have he' : (n + 18) % 2 = 0 := by omega
  obtain ⟨s1, s2, s3⟩ := (works_iff hn he hp0 hp1).1 h
  rw [works_iff hn' he' hp0 hp1]
  obtain ⟨h1, -⟩ := pieven hn he
  obtain ⟨h1', -⟩ := pieven hn' he'
  have g1 := twelve_pi hn he
  have g2 := twelve_pi hn' he'
  have hg : (gN (n + 18) : ℝ) = gN n + 24 := by
    have : gN (n + 18) = gN n + 24 := by unfold gN; omega
    rw [this]; push_cast; ring
  have hpi : piK (n + 18) (1 : ℝ) = piK n 1 + 2 := by linarith
  refine ⟨sumOf_coin_shift s1 (J := 2) (m := 3) (by norm_num) (by rw [hpi]; push_cast; ring)
      (by rw [h1, h1']; omega),
    sumOf_coin_shift s2 (J := 6) (m := 9) (by norm_num) (by rw [hpi]; push_cast; ring)
      (by omega),
    sumOf_coin_shift s3 (J := 3) (m := 6) (by norm_num) (by rw [hpi]; push_cast; ring)
      (by rw [h1, h1']; omega)⟩

/-- No irrational bias works: `π = A + Bp` forces `B = 0`, and `π` is never whole. -/
theorem no_irrational (hn : 4 ≤ n) (he : n % 2 = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hirr : Irrational p) : ¬ Works1 n p := by
  intro hw
  obtain ⟨A, B, hAB⟩ := sumOf_coin_lin ((works_iff hn he hp0 hp1).1 hw).1
  have hg := twelve_pi hn he
  by_cases hB : B = 0
  · subst hB
    simp only [Int.cast_zero, zero_mul, add_zero] at hAB
    exact piK_not_int n A hAB
  · apply hirr
    refine ⟨((gN n : ℚ) - 12 * A) / (12 * B), ?_⟩
    have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num) hB'), ← hg, hAB]
    ring

/-- The fair coin does not work: sums of halves are multiples of `1/2`, while `12π` is odd. -/
theorem not_half (hn : 4 ≤ n) (he : n % 2 = 0) : ¬ Works1 n (1 / 2) := by
  intro hw
  obtain ⟨A, B, hAB⟩ :=
    sumOf_coin_lin ((works_iff hn he (by norm_num) (by norm_num)).1 hw).1
  have hg := twelve_pi hn he
  have h' : ((gN n : ℕ) : ℤ) = 12 * A + 6 * B := by
    have : (gN n : ℝ) = 12 * A + 6 * B := by rw [← hg, hAB]; ring
    exact_mod_cast this
  have := gN_odd hn he
  omega

/-- A total `t` with `4t` odd and `0 ≤ t ≤ N` is a sum of `N` elements of `{0, 1/4, 3/4, 1}`:
whole terms 1 and one term `1/4` or `3/4`. -/
lemma sumOf_quarter {N : ℕ} {t : ℝ} {z : ℤ} (hz : 4 * t = z) (hodd : z % 2 = 1) (h0 : 0 ≤ t)
    (h1 : t ≤ N) : SumOf (coinSet (1 / 4)) N t := by
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [← hz]; linarith
    exact_mod_cast this
  have hzN : z ≤ 4 * (N : ℤ) := by
    have : (z : ℝ) ≤ 4 * (N : ℝ) := by rw [← hz]; linarith
    exact_mod_cast this
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  have hw : w % 4 = 1 ∨ w % 4 = 3 := by omega
  have hdm := Nat.div_add_mod w 4
  rw [sumOf_coin_iff]
  rcases hw with hw | hw
  · refine ⟨w / 4, 1, 0, by omega, ?_⟩
    have : (w : ℝ) = 4 * ((w / 4 : ℕ) : ℝ) + 1 := by
      have : w = 4 * (w / 4) + 1 := by omega
      exact_mod_cast this
    push_cast at hz
    push_cast
    linarith
  · refine ⟨w / 4, 0, 1, by omega, ?_⟩
    have : (w : ℝ) = 4 * ((w / 4 : ℕ) : ℝ) + 3 := by
      have : w = 4 * (w / 4) + 3 := by omega
      exact_mod_cast this
    push_cast at hz
    push_cast
    linarith

/-- The bias `1/4` works if and only if `n ≡ 0, 4, 8 (mod 18)`. -/
theorem quarter_iff (hn : 4 ≤ n) (he : n % 2 = 0) :
    Works1 n (1 / 4) ↔ n % 18 = 0 ∨ n % 18 = 4 ∨ n % 18 = 8 := by
  have hg := twelve_pi hn he
  have hodd := gN_odd hn he
  constructor
  · intro hw
    obtain ⟨A, B, hAB⟩ :=
      sumOf_coin_lin ((works_iff hn he (by norm_num) (by norm_num)).1 hw).1
    have h' : ((gN n : ℕ) : ℤ) = 12 * A + 3 * B := by
      have : (gN n : ℝ) = 12 * A + 3 * B := by rw [← hg, hAB]; ring
      exact_mod_cast this
    have h3 : 3 ∣ gN n := by omega
    exact (gN_three hn he).1 h3
  · intro hr
    rw [works_iff hn he (by norm_num) (by norm_num)]
    obtain ⟨h1, h2, hs, hp, hps, ht, hd2⟩ := pieven hn he
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := masses' (deck0_even hn he)
    obtain ⟨h, hh⟩ : ∃ h : ℕ, gN n = 3 * h := (gN_three hn he).2 hr
    have hho : h % 2 = 1 := by omega
    have hpi : 4 * piK n (1 : ℝ) = h := by
      have : (gN n : ℝ) = 3 * h := by exact_mod_cast hh
      linarith
    have c1 : (((n - 2) / 2 : ℕ) : ℝ) = (n : ℝ) / 2 - 1 := by
      rw [show (n - 2) / 2 = n / 2 - 1 by omega, Nat.cast_sub (by omega), half_cast he]
      push_cast; ring
    have c2 : ((n / 2 - dc1 n (1 : ℝ) : ℕ) : ℝ) = (n : ℝ) / 2 - dc1 n (1 : ℝ) := by
      rw [Nat.cast_sub (by rw [h1]; omega), half_cast he]
    have hsig : sig n (1 : ℝ) = 3 * piK n 1 + 1 := by rw [hps]; ring
    refine ⟨sumOf_quarter (z := h) (by exact_mod_cast hpi) (by exact_mod_cast hho) m0.le m1.le,
      sumOf_quarter (z := 3 * h) (by push_cast; linarith) (by omega) (by linarith) ?_,
      sumOf_quarter (z := 2 * n - 4 - 3 * h) (by push_cast; linarith) (by omega) ?_ ?_⟩
    · rw [c1]; linarith
    · linarith
    · rw [c2]; linarith

/-- The bias `m/(12c)`, as a finite check. -/
theorem works_rat_iff (hn : 4 ≤ n) (he : n % 2 = 0) {c m : ℕ} (hc : 0 < c) (hm : m ≤ 12 * c) :
    Works1 n ((m : ℝ) / ((12 * c : ℕ) : ℝ)) ↔
      Fits (12 * c) m ((n + 4) / 6) (c * gN n) = true ∧
      Fits (12 * c) m ((n - 2) / 2) (3 * c * gN n) = true ∧
      Fits (12 * c) m (n / 2 - (n + 4) / 6) (c * (6 * n - 12 - 3 * gN n)) = true := by
  have hD : 0 < 12 * c := by omega
  have hp0 : 0 ≤ (m : ℝ) / ((12 * c : ℕ) : ℝ) := by positivity
  have hp1 : (m : ℝ) / ((12 * c : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hm
  rw [works_iff hn he hp0 hp1]
  obtain ⟨h1, -⟩ := pieven hn he
  have hg := twelve_pi hn he
  have hle : 12 + 3 * gN n ≤ 6 * n := by unfold gN; omega
  have hA : 12 ≤ 6 * n := by omega
  have hB : 3 * gN n ≤ 6 * n - 12 := by omega
  rw [h1, sumOf_rat_iff hD hm (T := c * gN n) (by push_cast; linear_combination (c : ℝ) * hg),
    sumOf_rat_iff hD hm (T := 3 * c * gN n)
      (by push_cast; linear_combination 3 * (c : ℝ) * hg),
    sumOf_rat_iff hD hm (T := c * (6 * n - 12 - 3 * gN n))
      (by push_cast [Nat.cast_sub hB, Nat.cast_sub hA]
          linear_combination (-3 * (c : ℝ)) * hg)]

lemma works512_iff (hn : 4 ≤ n) (he : n % 2 = 0) :
    Works1 n (5 / 12) ↔
      Fits 12 5 ((n + 4) / 6) (gN n) = true ∧ Fits 12 5 ((n - 2) / 2) (3 * gN n) = true ∧
      Fits 12 5 (n / 2 - (n + 4) / 6) (6 * n - 12 - 3 * gN n) = true := by
  have e : (5 / 12 : ℝ) = ((5 : ℕ) : ℝ) / ((12 * 1 : ℕ) : ℝ) := by norm_num
  rw [e, works_rat_iff hn he (c := 1) (m := 5) one_pos (by norm_num)]
  simp only [one_mul, Nat.mul_one]

/-- The bias `5/12` works for every even `n ≥ 4` except 4, 6, 8, 10, 12, 20 and 30: a finite check
for the exceptions and for a first deck of each even class modulo 18, then the shift by 18. -/
theorem works512 (hn : 4 ≤ n) (he : n % 2 = 0) :
    Works1 n (5 / 12) ↔ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 10 ∧ n ≠ 12 ∧ n ≠ 20 ∧ n ≠ 30 := by
  constructor
  · intro hw
    rw [works512_iff hn he] at hw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hw <;> decide
  · intro hne
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hb : n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 38 ∨
          n = 48
      · rw [works512_iff hn he]
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
        exact works_shift (by omega) (by omega) (by norm_num) (by norm_num)
          (ih m (by omega) (by omega) (by omega) (by omega))

/-- For `n ∈ {6, 10, 12}` no bias works. -/
theorem no_bias (h : n = 6 ∨ n = 10 ∨ n = 12) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ¬ Works1 n p := by
  have hn : 4 ≤ n := by omega
  have he : n % 2 = 0 := by omega
  have f512 : ¬ Works1 n (5 / 12) := fun hw => by
    have := (works512 hn he).1 hw
    omega
  have f1 : ¬ Works1 n (1 / 12) := by
    rw [show (1 / 12 : ℝ) = ((1 : ℕ) : ℝ) / ((12 * 1 : ℕ) : ℝ) by norm_num,
      works_rat_iff hn he one_pos (by norm_num)]
    rcases h with rfl | rfl | rfl <;> decide
  have f11 : ¬ Works1 n (11 / 24) := by
    rw [show (11 / 24 : ℝ) = ((11 : ℕ) : ℝ) / ((12 * 2 : ℕ) : ℝ) by norm_num,
      works_rat_iff hn he (by norm_num) (by norm_num)]
    rcases h with rfl | rfl | rfl <;> decide
  intro hw
  have hs := ((works_iff hn he hp0 hp1).1 hw).1
  obtain ⟨h1, -, -, hp, -⟩ := pieven hn he
  have key : (dc1 n (1 : ℝ) = 1 ∧ piK n (1 : ℝ) = 5 / 12) ∨
      (dc1 n (1 : ℝ) = 2 ∧ piK n (1 : ℝ) = 11 / 12) ∨
      (dc1 n (1 : ℝ) = 2 ∧ piK n (1 : ℝ) = 13 / 12) := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl ⟨by rw [h1], by rw [hp, h1]; norm_num⟩
    · exact Or.inr (Or.inl ⟨by rw [h1], by rw [hp, h1]; norm_num⟩)
    · exact Or.inr (Or.inr ⟨by rw [h1], by rw [hp, h1]; norm_num⟩)
  rw [sumOf_coin_iff] at hs
  obtain ⟨a, i, j, hij, ht⟩ := hs
  have cand : p = 5 / 12 ∨ p = 7 / 12 ∨ p = 1 / 12 ∨ p = 11 / 12 ∨ p = 11 / 24 ∨
      p = 13 / 24 := by
    have hb : a ≤ 2 ∧ i ≤ 2 ∧ j ≤ 2 := by
      rcases key with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at hij <;> omega
    obtain ⟨ha, hi, hj⟩ := hb
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hij <;> rw [e2] at ht <;>
      interval_cases a <;> interval_cases i <;> interval_cases j <;> (try omega) <;>
      norm_num at ht <;>
      first
        | (exfalso; linarith)
        | (left; linarith)
        | (right; left; linarith)
        | (right; right; left; linarith)
        | (right; right; right; left; linarith)
        | (right; right; right; right; left; linarith)
        | (right; right; right; right; right; linarith)
  rcases cand with rfl | rfl | rfl | rfl | rfl | rfl
  · exact f512 hw
  · exact f512 ((works_one_sub _).1 (by rw [show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num]; exact hw))
  · exact f1 hw
  · exact f1 ((works_one_sub _).1 (by rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num]; exact hw))
  · exact f11 hw
  · exact f11
      ((works_one_sub _).1 (by rw [show (1 : ℝ) - 11 / 24 = 13 / 24 by norm_num]; exact hw))

end even

/-- **Theorem `thm:known`(a).** For the bet 1 and even `n ≥ 4`: `d₁ = (n + 4)/6` (rounded down),
`σ = (n + 1 + 2d₁)/4` and `π = (n - 3 + 2d₁)/12 = (σ - 1)/3`; a coin of bias `p ∈ [0, 1]` lets the
first player play optimally if and only if `π`, `3π` and `n/2 - 1 - 3π` are sums of `d₁`, `(n-2)/2`
and `n/2 - d₁` elements of `{0, p, 1 - p, 1}`; a bias that works for `n` works for `n + 18`; no
irrational bias works, nor `1/2`; `1/4` works if and only if `n ≡ 0, 4, 8 (mod 18)`; `5/12` works
for every even `n` except 4, 6, 8, 10, 12, 20 and 30; and for `n ∈ {6, 10, 12}` no bias works. -/
theorem thm_known_a : ThmKnownA := by
  intro n hn he
  obtain ⟨h1, -, hs, hp, hps, -⟩ := pieven hn he
  exact ⟨⟨h1, hs, hp, hps⟩, fun p hp0 hp1 => works_iff hn he hp0 hp1,
    fun p hp0 hp1 h => works_shift hn he hp0 hp1 h,
    fun p hp0 hp1 hirr => no_irrational hn he hp0 hp1 hirr, not_half hn he, quarter_iff hn he,
    works512 hn he, fun h p hp0 hp1 => no_bias h hp0 hp1⟩

end LimRand.Known
