import KuhnLean.LimRand.Statements

/-!
# Theorem `thm:worth`(b): rounding `y_n` to multiples of `1/k`

* `rnd k p`: the multiple of `1/k` nearest to `p` (ties go up); `rnd_near`: it is at most `1/(2k)`
  away; `rnd_mem`: it is `j/k` with `j ≤ k` for `0 ≤ p ≤ 1`; `rnd_01`: 0 and 1 stay as they are.
* `yk k y`: the strategy `y` with every probability rounded so.
* `FewFrac n y`: `y` is a strategy whose calling probabilities are 0 or 1 except at one card and
  whose betting probabilities are 0 or 1 except at two cards (true of `y_n`: `fewFrac_yn`,
  `fewFrac_small`).
* `Mx_yk`, `sum_Mx_yk`: then the rounding raises what the first player can win with each card by
  at most `max(2, β)/k`, and in total by at most `max(2, β) n/k`.
-/

namespace LimRand.WorthB

open Kuhn Finset KNGaps.KuhnWorthBets

section round

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The multiple of `1/k` nearest to `p`, the upper one at a tie. -/
def rnd (k : ℕ) (p : K) : K := (⌊(k : K) * p + 1 / 2⌋₊ : K) / k

lemma rnd_near {k : ℕ} (hk : 1 ≤ k) {p : K} (h0 : 0 ≤ p) : |rnd k p - p| ≤ 1 / (2 * k) := by
  have hk' : (0 : K) < k := by exact_mod_cast hk
  have hy : 0 ≤ (k : K) * p + 1 / 2 := by positivity
  have f1 := Nat.floor_le hy
  have f2 := Nat.lt_floor_add_one ((k : K) * p + 1 / 2)
  have e : rnd k p - p = ((⌊(k : K) * p + 1 / 2⌋₊ : K) - k * p) / k := by
    rw [rnd]; field_simp
  have ha : |(⌊(k : K) * p + 1 / 2⌋₊ : K) - k * p| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_div, abs_of_pos hk', div_le_div_iff₀ hk' (by positivity)]
  nlinarith

lemma rnd_zero (k : ℕ) : rnd k (0 : K) = 0 := by
  have : ⌊(k : K) * 0 + 1 / 2⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)
  rw [rnd, this]; simp

lemma rnd_one {k : ℕ} (hk : 1 ≤ k) : rnd k (1 : K) = 1 := by
  have hk' : (0 : K) < k := by exact_mod_cast hk
  have : ⌊(k : K) * 1 + 1 / 2⌋₊ = k :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
  rw [rnd, this, div_self hk'.ne']

lemma rnd_01 {k : ℕ} (hk : 1 ≤ k) {v : K} (h : v = 0 ∨ v = 1) : rnd k v = v := by
  rcases h with rfl | rfl
  · exact rnd_zero k
  · exact rnd_one hk

lemma rnd_mem {k : ℕ} (hk : 1 ≤ k) {p : K} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ j : ℕ, j ≤ k ∧ rnd k p = (j : K) / k := by
  have hy : 0 ≤ (k : K) * p + 1 / 2 := by
    have : (0 : K) ≤ k := Nat.cast_nonneg k
    positivity
  refine ⟨_, ?_, rfl⟩
  have : ⌊(k : K) * p + 1 / 2⌋₊ < k + 1 := by
    rw [Nat.floor_lt hy]
    have : (k : K) * p ≤ k := by
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := K) k)
      linarith
    push_cast; linarith
  omega

lemma rnd_nonneg (k : ℕ) (p : K) : 0 ≤ rnd k p := by
  rw [rnd]; positivity

lemma rnd_le_one {k : ℕ} (hk : 1 ≤ k) {p : K} (h0 : 0 ≤ p) (h1 : p ≤ 1) : rnd k p ≤ 1 := by
  obtain ⟨j, hj, e⟩ := rnd_mem hk h0 h1
  have hk' : (0 : K) < k := by exact_mod_cast hk
  rw [e, div_le_one hk']
  exact_mod_cast hj

/-- The strategy `y` with every probability rounded to a nearest multiple of `1/k`. -/
def yk (k : ℕ) (y : Second K) : Second K := ⟨fun d => rnd k (y.call d), fun d => rnd k (y.bet d)⟩

/-- A strategy of the second player whose calling probabilities are 0 or 1 except at one card
and whose betting probabilities are 0 or 1 except at two cards. -/
structure FewFrac (n : ℕ) (y : Second K) : Prop where
  isSecond : IsSecond n y
  call : ∃ a, ∀ d ∈ Icc 1 n, d ≠ a → y.call d = 0 ∨ y.call d = 1
  bet : ∃ a a', a ≠ a' ∧ ∀ d ∈ Icc 1 n, d ≠ a → d ≠ a' → y.bet d = 0 ∨ y.bet d = 1

variable {n k : ℕ} {β : K} {y : Second K}

lemma yk_isSecond (hk : 1 ≤ k) (hy : IsSecond n y) : IsSecond n (yk k y) := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := hy d hd
  exact ⟨rnd_nonneg _ _, rnd_le_one hk h1 h2, rnd_nonneg _ _, rnd_le_one hk h3 h4⟩

/-- The changes of the calling probabilities add up to at most `1/(2k)`. -/
lemma sum_call_k (hk : 1 ≤ k) (hy : FewFrac n y) :
    ∑ d ∈ Icc 1 n, |(yk k y).call d - y.call d| ≤ 1 / (2 * k) := by
  obtain ⟨a, ha⟩ := hy.call
  exact sum_single_le (a := a) (by positivity)
    (fun d hd h => by simp only [yk]; rw [rnd_01 hk (ha d hd h), sub_self, abs_zero])
    fun h => rnd_near hk (hy.isSecond a h).1

/-- The changes of the betting probabilities add up to at most `1/k`. -/
lemma sum_bet_k (hk : 1 ≤ k) (hy : FewFrac n y) :
    ∑ d ∈ Icc 1 n, |(yk k y).bet d - y.bet d| ≤ 1 / k := by
  obtain ⟨a, a', haa, ha⟩ := hy.bet
  have := sum_double_le (S := Icc 1 n) (e := fun d => |(yk k y).bet d - y.bet d|)
    (a := a) (a' := a') (b := (1 : K) / (2 * k)) (b' := (1 : K) / (2 * k))
    (by positivity) (by positivity) haa
    (fun d hd h1 h2 => by simp only [yk]; rw [rnd_01 hk (ha d hd h1 h2), sub_self, abs_zero])
    (fun h => rnd_near hk (hy.isSecond a h).2.2.1) (fun h => rnd_near hk (hy.isSecond a' h).2.2.1)
  have hk' : (0 : K) < k := by exact_mod_cast hk
  have e : (1 : K) / (2 * k) + 1 / (2 * k) = 1 / k := by field_simp; ring
  linarith

lemma WB_yk (hβ : 0 < β) (hk : 1 ≤ k) (hy : FewFrac n y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WB n β (yk k y) c - WB n β y c| ≤ (2 + β) / (2 * k) := by
  have hs := (abs_lo_add_abs_hi (fun d => (yk k y).call d - y.call d) hc).trans
    (sum_call_k hk hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo (yk k y).call c - lo y.call c with ha
  set b := hi n (yk k y).call c - hi n y.call c with hb
  have e : WB n β (yk k y) c - WB n β y c = β * a - (2 + β) * b := by
    rw [ha, hb]; unfold WB; ring
  rw [e]
  calc |β * a - (2 + β) * b| ≤ |β * a| + |(2 + β) * b| := abs_sub _ _
    _ = β * |a| + (2 + β) * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (by linarith : (0 : K) < 2 + β)]
    _ ≤ (2 + β) * (|a| + |b|) := by linarith [abs_nonneg a]
    _ ≤ (2 + β) * (1 / (2 * k)) := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = (2 + β) / (2 * k) := by ring

lemma WK_yk (hβ : 0 < β) (hk : 1 ≤ k) (hy : FewFrac n y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WK n β (yk k y) c - WK n β y c| ≤ β / k := by
  have hs := (abs_lo_add_abs_hi (fun d => (yk k y).bet d - y.bet d) hc).trans (sum_bet_k hk hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo (yk k y).bet c - lo y.bet c with ha
  set b := hi n (yk k y).bet c - hi n y.bet c with hb
  have e : WK n β (yk k y) c - WK n β y c = β * (a - b) := by
    rw [ha, hb]; unfold WK; ring
  rw [e, abs_mul, abs_of_pos hβ]
  calc β * |a - b| ≤ β * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hβ.le
    _ ≤ β * (1 / k) := mul_le_mul_of_nonneg_left hs hβ.le
    _ = β / k := by ring

lemma WF_yk (hk : 1 ≤ k) (hy : FewFrac n y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WF n β (yk k y) c - WF n β y c| ≤ 2 / k := by
  have hs := (abs_lo_add_abs_hi (fun d => (yk k y).bet d - y.bet d) hc).trans (sum_bet_k hk hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo (yk k y).bet c - lo y.bet c with ha
  have e : WF n β (yk k y) c - WF n β y c = -(2 * a) := by
    rw [ha]; unfold WF; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)]
  have := abs_nonneg (hi n (yk k y).bet c - hi n y.bet c)
  have e2 : (2 : K) / k = 2 * (1 / k) := by ring
  rw [e2]
  nlinarith

/-- The rounding raises the largest of `W_B`, `W_K` and `W_F` by at most `max(2, β)/k`. -/
lemma Mx_yk (hβ : 0 < β) (hk : 1 ≤ k) (hy : FewFrac n y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    Mx n β (yk k y) c ≤ Mx n β y c + max 2 β / k := by
  have hk' : (0 : K) < k := by exact_mod_cast hk
  have h1 := (abs_le.1 (WB_yk hβ hk hy hc)).2
  have h2 := (abs_le.1 (WK_yk hβ hk hy hc)).2
  have h3 := (abs_le.1 (WF_yk (β := β) hk hy hc)).2
  have m2 : (2 : K) / k ≤ max 2 β / k := div_le_div_of_nonneg_right (le_max_left _ _) hk'.le
  have mβ : β / k ≤ max 2 β / k := div_le_div_of_nonneg_right (le_max_right _ _) hk'.le
  have mB : (2 + β) / (2 * k) ≤ max 2 β / k := by
    rw [div_le_div_iff₀ (by positivity) hk']
    have := le_max_left 2 β; have := le_max_right 2 β
    nlinarith
  have k1 : WB n β y c ≤ Mx n β y c := le_max_left _ _
  have k2 : WK n β y c ≤ Mx n β y c := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : WF n β y c ≤ Mx n β y c := (le_max_right _ _).trans (le_max_right _ _)
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

/-- Summed over the cards: the rounding raises what the first player can win against `y` by at
most `max(2, β) n/k`. -/
theorem sum_Mx_yk (hβ : 0 < β) (hk : 1 ≤ k) (hy : FewFrac n y) :
    ∑ c ∈ Icc 1 n, Mx n β (yk k y) c ≤ ∑ c ∈ Icc 1 n, Mx n β y c + max 2 β * n / k := by
  calc ∑ c ∈ Icc 1 n, Mx n β (yk k y) c ≤ ∑ c ∈ Icc 1 n, (Mx n β y c + max 2 β / k) :=
        sum_le_sum fun c hc => Mx_yk hβ hk hy hc
    _ = ∑ c ∈ Icc 1 n, Mx n β y c + max 2 β * n / k := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring

/-- For `n ≥ n₀(β)` the strategy `y_n` randomises only at `d₀`, `d₁` and `d₂`. -/
lemma fewFrac_yn (hβ : 0 < β) (hn : n0 β ≤ n) : FewFrac n (yn n β) := by
  have hXY := (hyp_of_le hβ hn).hXY
  refine ⟨(yn_optY hβ hn).1, ⟨n - ⌊lam n β⌋₊, fun d hd h =>
    yn_call_01 hβ hn (mem_Icc.1 hd).2 h⟩, ⟨⌊mu n β⌋₊ + 1, n - ⌊nu n β⌋₊, by omega,
    fun d hd h1 h2 => yn_bet_01 hβ hn (mem_Icc.1 hd).1 (mem_Icc.1 hd).2 h1 h2⟩⟩

end round

/-- For the bet 1 and `n = 3, …, 6`, `y_n` also randomises only at one card when calling and at
two cards when betting. -/
lemma fewFrac_small {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) : FewFrac n (yn n (1 : ℝ)) := by
  refine ⟨yn_isSecond one_pos (by omega), ?_, ?_⟩
  · interval_cases n
    · refine ⟨2, fun d hd hne => ?_⟩
      rw [fs_Icc_1_3] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | norm_num [yn, ov, lam]
    · refine ⟨0, fun d hd hne => ?_⟩
      rw [fs_Icc_1_4] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> norm_num [yn, ov, lam]
    · refine ⟨3, fun d hd hne => ?_⟩
      rw [fs_Icc_1_5] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | norm_num [yn, ov, lam]
    · refine ⟨3, fun d hd hne => ?_⟩
      rw [fs_Icc_1_6] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | norm_num [yn, ov, lam]
  · interval_cases n
    · refine ⟨1, 2, by norm_num, fun d hd h1 h2 => ?_⟩
      rw [fs_Icc_1_3] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [yn, ov, mu, nu]
    · refine ⟨1, 3, by norm_num, fun d hd h1 h2 => ?_⟩
      rw [fs_Icc_1_4] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [yn, ov, mu, nu]
    · refine ⟨1, 2, by norm_num, fun d hd h1 h2 => ?_⟩
      rw [fs_Icc_1_5] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [yn, ov, mu, nu]
    · refine ⟨1, 4, by norm_num, fun d hd h1 h2 => ?_⟩
      rw [fs_Icc_1_6] at hd; simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [yn, ov, mu, nu]

lemma yk_grid {n k : ℕ} (hk : 1 ≤ k) {y : Second ℝ} (hy : IsSecond n y) :
    Behav2 n (grid k) (yk k y) := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := hy d hd
  obtain ⟨j, hj, e⟩ := rnd_mem hk h1 h2
  obtain ⟨j', hj', e'⟩ := rnd_mem hk h3 h4
  exact ⟨⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩

end LimRand.WorthB
