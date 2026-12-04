import KuhnLean.VonNeumann.Equilibria

/-!
# Theorem 2: the value for every deck size (upper-value form)

`bestReply n b γ = ∑_c Δ(c)⁺` is the most that the first player can win against `γ`
(`isGreatest_bestReply`).  `gammaC n k θ` calls with the `k` highest cards and with card `n - k`
with probability `θ`, so that it calls with `C = k + θ` cards on average, and
`Un n b C = ∑_{i=1}^{n-1} (2i - (b+2)C)⁺ + b ∑_{j=0}^{n-1} (C - 1 - 2j)⁺`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The most that the first player can win against `γ`, summed over the deals: `∑_c Δ(c)⁺`. -/
def bestReply (n : ℕ) (b : K) (γ : ℕ → K) : K := ∑ c ∈ Icc 1 n, max (betGain n b γ c) 0

/-- The first player's reply that bets exactly where `Δ > 0`. -/
def bestBet (n : ℕ) (b : K) (γ : ℕ → K) (c : ℕ) : K := if 0 < betGain n b γ c then 1 else 0

/-- `γ_C` for `C = k + θ`: call with the cards above `n - k`, and with card `n - k` with
probability `θ`. -/
def gammaC (n k : ℕ) (θ : K) (d : ℕ) : K := if n - k < d then 1 else if d = n - k then θ else 0

/-- `U_n(C) = ∑_{i=1}^{n-1} (2i - (b+2)C)⁺ + b ∑_{j=0}^{n-1} (C - 1 - 2j)⁺`. -/
def Un (n : ℕ) (b C : K) : K :=
  ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * C) 0 +
    b * ∑ j ∈ range n, max (C - 1 - 2 * (j : K)) 0

/-! ### The most the first player can win -/

lemma sum_Icc_cast (n : ℕ) : ∑ c ∈ Icc 1 n, (c : K) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- `∑_c (2c - n - 1) = 0`: the showdown total vanishes. -/
lemma showdownTotal_eq_zero (n : ℕ) : showdownTotal (K := K) n = 0 := by
  unfold showdownTotal
  have h : ∀ c ∈ Icc 1 n, (∑ d ∈ Icc 1 n, if c = d then (0 : K) else showdown c d) =
      2 * (c : K) - (n + 1) := by
    intro c hc
    have e : ∀ d ∈ Icc 1 n, (if c = d then (0 : K) else showdown c d) =
        if c = d then 0 else if d < c then (1 : K) else -1 := by
      intro d _; unfold showdown; split_ifs <;> rfl
    rw [sum_congr rfl e, sum_split n c hc]
    simp only [sum_const, Nat.card_Ico, Nat.card_Ioc, nsmul_eq_mul, mul_neg, mul_one]
    rw [mem_Icc] at hc
    push_cast [Nat.cast_sub hc.1, Nat.cast_sub hc.2]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_Icc_cast, sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  push_cast
  ring

lemma payoff_eq_sum (n : ℕ) (b : K) (β γ : ℕ → K) :
    payoff n b β γ = ∑ c ∈ Icc 1 n, β c * betGain n b γ c := by
  rw [payoff_eq_betGain, showdownTotal_eq_zero, zero_add]

lemma payoff_le_bestReply {n : ℕ} {b : K} {β : ℕ → K} (hβ : IsStrategy n β) (γ : ℕ → K) :
    payoff n b β γ ≤ bestReply n b γ := by
  rw [payoff_eq_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨h0, h1⟩ := hβ c hc
  rcases le_total 0 (betGain n b γ c) with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]; nlinarith

lemma bestBet_isPure (n : ℕ) (b : K) (γ : ℕ → K) : IsPure n (bestBet n b γ) := by
  intro c _; unfold bestBet; split_ifs <;> simp

lemma payoff_bestBet (n : ℕ) (b : K) (γ : ℕ → K) :
    payoff n b (bestBet n b γ) γ = bestReply n b γ := by
  rw [payoff_eq_sum]
  refine sum_congr rfl fun c _ => ?_
  unfold bestBet
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.1 h)]

/-- `bestReply n b γ = ∑_c Δ(c)⁺` is the most that the first player can win against `γ`,
attained by the pure strategy that bets exactly where `Δ > 0`. -/
theorem isGreatest_bestReply (n : ℕ) (b : K) (γ : ℕ → K) :
    IsGreatest {v | ∃ β, IsStrategy n β ∧ payoff n b β γ = v} (bestReply n b γ) :=
  ⟨⟨bestBet n b γ, (bestBet_isPure n b γ).isStrategy, payoff_bestBet n b γ⟩,
    fun _ ⟨_, hβ, hv⟩ => hv ▸ payoff_le_bestReply hβ γ⟩

/-! ### Lemma 5 -/

section lemma5

variable {n k : ℕ} {b θ : K}

lemma hi_le_of_strategy {γ : ℕ → K} (hγ : IsStrategy n γ) (c : ℕ) :
    hi n γ c ≤ (n : K) - c ∨ n < c := by
  rcases Nat.lt_or_ge n c with h | h
  · exact Or.inr h
  left
  calc hi n γ c ≤ ∑ _x ∈ Ioc c n, (1 : K) := sum_le_sum fun x hx => (hγ x (by
        simp only [mem_Ioc, mem_Icc] at hx ⊢; omega)).2
    _ = (n : K) - c := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub h, mul_one]

lemma lo_nonneg_of_strategy {γ : ℕ → K} (hγ : IsStrategy n γ) (c : ℕ) (hc : c ≤ n + 1) :
    0 ≤ lo γ c :=
  sum_nonneg fun x hx => (hγ x (by simp only [mem_Ico, mem_Icc] at hx ⊢; omega)).1

omit [IsStrictOrderedRing K] in
/-- `Δ(c) = 2(n-c) + bC - (bγ(c) + (2b+2)γ⁺(c))` with `C = ∑ γ`. -/
lemma betGain_eq_total {γ : ℕ → K} {c : ℕ} (hc : c ∈ Icc 1 n) :
    betGain n b γ c = 2 * ((n : K) - c) + b * ∑ x ∈ Icc 1 n, γ x -
      (b * γ c + (2 * b + 2) * hi n γ c) := by
  rw [← lo_add_hi hc]; unfold betGain; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma gammaC_lt {d : ℕ} (h : d < n - k) : gammaC n k θ d = 0 := by
  unfold gammaC; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma gammaC_self : gammaC n k θ (n - k) = θ := by
  unfold gammaC; rw [ite_eq_right (by omega), ite_eq_left rfl]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma gammaC_gt {d : ℕ} (h : n - k < d) : gammaC n k θ d = 1 := by
  unfold gammaC; rw [ite_eq_left h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_gammaC_le {c : ℕ} (hc : c ≤ n - k) : lo (gammaC n k θ) c = 0 :=
  sum_eq_zero fun x hx => gammaC_lt (by simp only [mem_Ico] at hx; omega)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_gammaC_ge {c : ℕ} (hc : n - k ≤ c) (hcn : c ≤ n) :
    hi n (gammaC n k θ) c = (n : K) - c := by
  rw [hi, sum_Ioc_const (k := 1) (fun x hx => gammaC_gt (by simp only [mem_Ioc] at hx; omega))
    hcn, mul_one]

lemma hi_gammaC_lt (hk : k < n) {c : ℕ} (hc : c < n - k) :
    hi n (gammaC n k θ) c = k + θ := by
  have e := hi_sub (n := n) (f := gammaC n k θ) (a := c) (c := n - k) hc.le (by omega)
  rw [sum_eq_single (n - k) (fun x hx hne => gammaC_lt (by simp only [mem_Ioc] at hx; omega))
    (fun h => absurd (by simp only [mem_Ioc]; omega) h), gammaC_self,
    hi_gammaC_ge le_rfl (by omega), Nat.cast_sub hk.le] at e
  linarith

lemma lo_gammaC_gt (hk : k < n) {c : ℕ} (hc : n - k < c) :
    lo (gammaC n k θ) c = θ + ((c : K) - (n - k) - 1) := by
  have e1 := lo_sub (f := gammaC n k θ) (a := n - k + 1) (c := c) (by omega) hc
  rw [sum_Ico_const (k := 1) (fun x hx => gammaC_gt (by simp only [mem_Ico] at hx; omega)) hc]
    at e1
  have e2 := lo_sub (f := gammaC n k θ) (a := n - k) (c := n - k + 1) (by omega) (by omega)
  rw [Nat.Ico_succ_singleton, sum_singleton, gammaC_self, lo_gammaC_le le_rfl] at e2
  push_cast [Nat.cast_sub hk.le] at e1
  linarith

/-- `Δ` against `γ_C`, below card `n - k`. -/
lemma betGain_gammaC_lt (hk : k < n) {c : ℕ} (hc : c < n - k) :
    betGain n b (gammaC n k θ) c = 2 * ((n : K) - c) - (b + 2) * (k + θ) := by
  unfold betGain; rw [lo_gammaC_le hc.le, hi_gammaC_lt hk hc]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `Δ` against `γ_C` at card `n - k`. -/
lemma betGain_gammaC_self (hk : k < n) :
    betGain n b (gammaC n k θ) (n - k) = -(b * k) := by
  unfold betGain; rw [lo_gammaC_le le_rfl, hi_gammaC_ge le_rfl (by omega), Nat.cast_sub hk.le]
  ring

/-- `Δ` against `γ_C`, above card `n - k`. -/
lemma betGain_gammaC_gt (hk : k < n) {c : ℕ} (hc : n - k < c) (hcn : c ≤ n) :
    betGain n b (gammaC n k θ) c = b * ((k : K) + θ - 1 - 2 * ((n : K) - c)) := by
  unfold betGain; rw [lo_gammaC_gt hk hc, hi_gammaC_ge hc.le hcn]; ring

lemma gammaC_isStrategy (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : IsStrategy n (gammaC n k θ) := by
  intro x _; unfold gammaC; split_ifs <;> constructor <;> linarith

lemma gammaC_isPure (hθ : θ = 0 ∨ θ = 1) : IsPure n (gammaC n k θ) := by
  intro x _; unfold gammaC; split_ifs <;> simp [hθ]

omit [IsStrictOrderedRing K] in
/-- `γ_C` calls with `C = k + θ` cards on average. -/
lemma total_gammaC (hk : k < n) : ∑ x ∈ Icc 1 n, gammaC n k θ x = k + θ := by
  rw [← lo_add_hi (mem_Icc.2 ⟨by omega, by omega⟩ : n - k ∈ Icc 1 n), lo_gammaC_le le_rfl,
    gammaC_self, hi_gammaC_ge le_rfl (by omega), Nat.cast_sub hk.le]
  ring

/-- **Lemma 5**: with `C = ∑ γ = k + θ`, `Δ` against `γ_C` is at most `Δ` against `γ` at every
card. -/
theorem betGain_gammaC_le (hb : 0 < b) {γ : ℕ → K} (hγ : IsStrategy n γ) (hk : k < n)
    (hC : ∑ x ∈ Icc 1 n, γ x = k + θ) {c : ℕ} (hc : c ∈ Icc 1 n) :
    betGain n b (gammaC n k θ) c ≤ betGain n b γ c := by
  rw [betGain_eq_total (γ := γ) hc, hC]
  have hc' := mem_Icc.1 hc
  have hx := hγ c hc
  have hy : hi n γ c ≤ (n : K) - c := (hi_le_of_strategy hγ c).resolve_right (by omega)
  have hlo := lo_nonneg_of_strategy hγ c (by omega)
  have hsum := lo_add_hi (f := γ) hc
  rw [hC] at hsum
  have hy0 : 0 ≤ hi n γ c := sum_nonneg fun x hx' => (hγ x (by
    simp only [mem_Ioc, mem_Icc] at hx' ⊢; omega)).1
  have hnk : ((n - k : ℕ) : K) = n - k := Nat.cast_sub hk.le
  rcases lt_trichotomy c (n - k) with h | h | h
  · rw [betGain_gammaC_lt hk h]
    nlinarith [mul_nonneg hb.le hx.1, mul_nonneg (show (0 : K) ≤ 2 * b + 2 by linarith) hlo]
  · subst h
    rw [betGain_gammaC_self hk]
    rw [hnk]
    nlinarith [mul_le_mul_of_nonneg_left hy (show (0 : K) ≤ b + 2 by linarith),
      mul_nonneg hb.le hlo]
  · rw [betGain_gammaC_gt hk h hc'.2]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hb.le,
      mul_le_mul_of_nonneg_left hy (show (0 : K) ≤ 2 * b + 2 by linarith)]

lemma bestReply_mono {γ γ' : ℕ → K} (h : ∀ c ∈ Icc 1 n, betGain n b γ c ≤ betGain n b γ' c) :
    bestReply n b γ ≤ bestReply n b γ' :=
  sum_le_sum fun c hc => max_le_max (h c hc) le_rfl

/-- Lemma 5, summed: the first player wins at most as much against `γ_C` as against `γ`. -/
theorem bestReply_gammaC_le (hb : 0 < b) {γ : ℕ → K} (hγ : IsStrategy n γ) (hk : k < n)
    (hC : ∑ x ∈ Icc 1 n, γ x = k + θ) : bestReply n b (gammaC n k θ) ≤ bestReply n b γ :=
  bestReply_mono fun _ hc => betGain_gammaC_le hb hγ hk hC hc

end lemma5

/-! ### Lemma 6 -/

section lemma6

variable {n k : ℕ} {b θ : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Icc_reflect (n : ℕ) (f : ℕ → K) :
    ∑ i ∈ Icc 1 (n - 1), f i = ∑ c ∈ Icc 1 (n - 1), f (n - c) := by
  refine sum_nbij' (fun i => n - i) (fun c => n - c) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro i hi; simp only [mem_Icc] at hi; congr 1; omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_range_reflect' (n : ℕ) (g : ℕ → K) :
    ∑ j ∈ range n, g j = ∑ c ∈ Icc 1 n, g (n - c) := by
  refine sum_nbij' (fun j => n - j) (fun c => n - c) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro i hi; simp only [mem_range] at hi; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro i hi; simp only [mem_range] at hi; congr 1; omega

/-- `U_n(C)` as a sum over the cards `c = n - i = n - j`. -/
lemma Un_eq_sum (hb : 0 ≤ b) (hn : 1 ≤ n) {C : K} (hC : 0 ≤ C) :
    Un n b C = ∑ c ∈ Icc 1 n, (max (2 * ((n : K) - c) - (b + 2) * C) 0 +
      b * max (C - 1 - 2 * ((n : K) - c)) 0) := by
  unfold Un
  rw [sum_Icc_reflect, sum_range_reflect', sum_add_distrib, mul_sum]
  have e1 : ∑ c ∈ Icc 1 (n - 1), max (2 * ((n - c : ℕ) : K) - (b + 2) * C) 0 =
      ∑ c ∈ Icc 1 n, max (2 * ((n : K) - c) - (b + 2) * C) 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, sum_Icc_succ_top (by omega)]
    have : max (2 * (((m + 1 : ℕ) : K) - ((m + 1 : ℕ) : K)) - (b + 2) * C) 0 = 0 :=
      max_eq_right (by rw [sub_self, mul_zero, zero_sub, neg_nonpos]; positivity)
    rw [this, add_zero]
    exact sum_congr rfl fun c hc => by
      rw [Nat.cast_sub (by simp only [mem_Icc] at hc; omega)]
  have e2 : ∑ c ∈ Icc 1 n, b * max (C - 1 - 2 * ((n - c : ℕ) : K)) 0 =
      ∑ c ∈ Icc 1 n, b * max (C - 1 - 2 * ((n : K) - c)) 0 :=
    sum_congr rfl fun c hc => by rw [Nat.cast_sub (by simp only [mem_Icc] at hc; omega)]
  rw [e1, e2]

/-- **Lemma 6**: the most that the first player can win against `γ_C` is `U_n(C)`. -/
theorem bestReply_gammaC (hb : 0 < b) (hk : k < n) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    bestReply n b (gammaC n k θ) = Un n b (k + θ) := by
  rw [Un_eq_sum hb.le (by omega) (by positivity), bestReply]
  refine sum_congr rfl fun c hc => ?_
  have hc' := mem_Icc.1 hc
  have hnk : ((n - k : ℕ) : K) = n - k := Nat.cast_sub hk.le
  have hk0 : (0 : K) ≤ k := by positivity
  rcases lt_trichotomy c (n - k) with h | h | h
  · rw [betGain_gammaC_lt hk h]
    have : (k : K) + 1 ≤ (n : K) - c := by
      have : ((k + 1 : ℕ) : K) ≤ ((n - c : ℕ) : K) := by
        exact_mod_cast (show k + 1 ≤ n - c by omega)
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    rw [max_eq_right (a := (k : K) + θ - 1 - 2 * ((n : K) - c)) (by linarith), mul_zero, add_zero]
  · subst h
    rw [betGain_gammaC_self hk, max_eq_right (by nlinarith), hnk,
      max_eq_right (a := 2 * ((n : K) - (n - k)) - (b + 2) * (k + θ)) (by nlinarith),
      max_eq_right (a := (k : K) + θ - 1 - 2 * ((n : K) - (n - k))) (by linarith)]
    ring
  · rw [betGain_gammaC_gt hk h hc'.2]
    have : (n : K) - c + 1 ≤ k := by
      have : ((n - c + 1 : ℕ) : K) ≤ (k : K) := by exact_mod_cast (show n - c + 1 ≤ k by omega)
      rw [Nat.cast_add, Nat.cast_sub hc'.2] at this; push_cast at this; linarith
    rw [max_eq_right (a := 2 * ((n : K) - c) - (b + 2) * (k + θ)) (by nlinarith), zero_add]
    rcases le_total 0 ((k : K) + θ - 1 - 2 * ((n : K) - c)) with h' | h'
    · rw [max_eq_left (mul_nonneg hb.le h'), max_eq_left h']
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hb.le h'), max_eq_right h', mul_zero]

end lemma6

/-! ### Theorem 2, upper-value form -/

section theorem2

variable {n : ℕ} {b : K}

/-- Every `0 ≤ C ≤ n` is `k + θ` with `k < n` and `0 ≤ θ ≤ 1`. -/
lemma exists_split {C : K} (hn : 1 ≤ n) (h0 : 0 ≤ C) (hCn : C ≤ n) :
    ∃ k : ℕ, ∃ θ : K, k < n ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ C = k + θ := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, C, by omega, h0, by simpa using hCn, by simp⟩
  | succ n hn ih =>
    by_cases h : C ≤ n
    · obtain ⟨k, θ, hk, h1, h2, h3⟩ := ih h
      exact ⟨k, θ, by omega, h1, h2, h3⟩
    · push Not at h
      exact ⟨n, C - n, by omega, by linarith, by push_cast at hCn; linarith, by ring⟩

/-- For a pure strategy, `θ` can be taken to be `0` or `1`, so that `γ_C` is pure. -/
lemma exists_split_of_pure {γ : ℕ → K} (hn : 1 ≤ n) (hγ : IsPure n γ) :
    ∃ k : ℕ, ∃ θ : K, k < n ∧ (θ = 0 ∨ θ = 1) ∧ ∑ x ∈ Icc 1 n, γ x = k + θ := by
  obtain ⟨C, hC⟩ := total_nat hγ
  have hCn : C ≤ n := by
    have : ∑ x ∈ Icc 1 n, γ x ≤ ∑ _x ∈ Icc 1 n, (1 : K) :=
      sum_le_sum fun x hx => hγ.le_one hx
    rw [hC, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at this
    exact_mod_cast (show (C : K) ≤ n by simpa using this)
  rcases Nat.eq_zero_or_pos C with h | h
  · exact ⟨0, 0, by omega, Or.inl rfl, by rw [hC, h]; simp⟩
  · exact ⟨C - 1, 1, by omega, Or.inr rfl, by rw [hC, Nat.cast_sub h]; ring⟩

lemma total_mem_Icc {γ : ℕ → K} (hγ : IsStrategy n γ) :
    0 ≤ ∑ x ∈ Icc 1 n, γ x ∧ ∑ x ∈ Icc 1 n, γ x ≤ n := by
  refine ⟨sum_nonneg fun x hx => (hγ x hx).1, ?_⟩
  calc ∑ x ∈ Icc 1 n, γ x ≤ ∑ _x ∈ Icc 1 n, (1 : K) := sum_le_sum fun x hx => (hγ x hx).2
    _ = n := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp

/-- The first player wins at least `U_n(C)` against any `γ` with `∑ γ = C` (Lemmas 5 and 6). -/
theorem Un_total_le_bestReply (hb : 0 < b) (hn : 1 ≤ n) {γ : ℕ → K} (hγ : IsStrategy n γ) :
    Un n b (∑ x ∈ Icc 1 n, γ x) ≤ bestReply n b γ := by
  obtain ⟨h0, h1⟩ := total_mem_Icc hγ
  obtain ⟨k, θ, hk, hθ0, hθ1, hC⟩ := exists_split hn h0 h1
  rw [hC, ← bestReply_gammaC hb hk hθ0 hθ1]
  exact bestReply_gammaC_le hb hγ hk hC

/-- The points where the slope of `U_n` may change, and the ends `0` and `n`. -/
def IsBreak (n : ℕ) (b C : K) : Prop :=
  C = 0 ∨ C = n ∨ (∃ i ∈ Icc 1 (n - 1), C = 2 * i / (b + 2)) ∨
    ∃ j : ℕ, 2 * j + 1 < n ∧ C = 2 * j + 1

lemma max_affine {a a' C p s : K} (haC : a ≤ C) (hCa : C ≤ a') (hp : p ≤ a ∨ a' ≤ p) :
    (a' - a) * max (s * (C - p)) 0 =
      (a' - C) * max (s * (a - p)) 0 + (C - a) * max (s * (a' - p)) 0 := by
  rcases le_total 0 s with hs | hs <;> rcases hp with hp | hp
  · rw [max_eq_left (mul_nonneg hs (by linarith)), max_eq_left (mul_nonneg hs (by linarith)),
      max_eq_left (mul_nonneg hs (by linarith))]; ring
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))]; ring
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith))]; ring
  · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith)),
      max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith)),
      max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith))]; ring

/-- `U_n` is affine on any interval `[a, a']` without a break point inside. -/
lemma Un_affine (hb : 0 < b) {a a' C : K} (haC : a ≤ C) (hCa : C ≤ a')
    (h1 : ∀ i ∈ Icc 1 (n - 1), 2 * (i : K) / (b + 2) ≤ a ∨ a' ≤ 2 * (i : K) / (b + 2))
    (h2 : ∀ j ∈ range n, 2 * (j : K) + 1 ≤ a ∨ a' ≤ 2 * (j : K) + 1) :
    (a' - a) * Un n b C = (a' - C) * Un n b a + (C - a) * Un n b a' := by
  have hb2 : b + 2 ≠ 0 := by positivity
  have s1 : (a' - a) * ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * C) 0 =
      (a' - C) * ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * a) 0 +
      (C - a) * ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * a') 0 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : ∀ x : K, 2 * (i : K) - (b + 2) * x = (-(b + 2)) * (x - 2 * i / (b + 2)) := by
      intro x; field_simp; ring
    rw [e C, e a, e a']
    exact max_affine haC hCa (h1 i hi)
  have s2 : (a' - a) * ∑ j ∈ range n, max (C - 1 - 2 * (j : K)) 0 =
      (a' - C) * ∑ j ∈ range n, max (a - 1 - 2 * (j : K)) 0 +
      (C - a) * ∑ j ∈ range n, max (a' - 1 - 2 * (j : K)) 0 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have e : ∀ x : K, x - 1 - 2 * (j : K) = 1 * (x - (2 * j + 1)) := by intro x; ring
    rw [e C, e a, e a']
    exact max_affine haC hCa (h2 j hj)
  unfold Un
  linear_combination s1 + b * s2

/-- `U_n` attains its least value on `[0, n]` at a break point. -/
theorem exists_isBreak_isLeast (hb : 0 < b) (hn : 1 ≤ n) :
    ∃ C₀ : K, IsBreak n b C₀ ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C₀) := by
  classical
  let P : Finset K := ({0, (n : K)} ∪ (Icc 1 (n - 1)).image (fun i : ℕ => 2 * (i : K) / (b + 2)))
    ∪ ((range n).filter (fun j => 2 * j + 1 < n)).image (fun j : ℕ => 2 * (j : K) + 1)
  have hb2 : 0 < b + 2 := by linarith
  have hnq : (1 : K) ≤ n := by exact_mod_cast hn
  have mem0 : (0 : K) ∈ P := by simp [P]
  have memn : (n : K) ∈ P := by simp [P]
  have memi : ∀ i ∈ Icc 1 (n - 1), 2 * (i : K) / (b + 2) ∈ P := fun i hi => by
    simp only [P, mem_union, mem_image]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  have memj : ∀ j ∈ range n, 2 * j + 1 < n → 2 * (j : K) + 1 ∈ P := fun j hj h => by
    simp only [P, mem_union, mem_image, mem_filter]; exact Or.inr ⟨j, ⟨hj, h⟩, rfl⟩
  have hP : ∀ p ∈ P, IsBreak n b p ∧ 0 ≤ p ∧ p ≤ n := by
    intro p hp
    simp only [P, mem_union, mem_insert, mem_singleton, mem_image, mem_filter, mem_range] at hp
    rcases hp with ((rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hj'⟩, rfl⟩
    · exact ⟨Or.inl rfl, le_rfl, by positivity⟩
    · exact ⟨Or.inr (Or.inl rfl), by positivity, le_rfl⟩
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)), by positivity, ?_⟩
      rw [div_le_iff₀ hb2]
      have : (i : K) + 1 ≤ n := by
        have := (mem_Icc.1 hi).2; exact_mod_cast (show i + 1 ≤ n by omega)
      have : (0 : K) ≤ i := by positivity
      nlinarith
    · refine ⟨Or.inr (Or.inr (Or.inr ⟨j, hj', rfl⟩)), by positivity, ?_⟩
      exact_mod_cast hj'.le
  obtain ⟨C₀, hC₀, hmin⟩ := P.exists_min_image (Un n b) ⟨0, mem0⟩
  refine ⟨C₀, (hP C₀ hC₀).1, ⟨C₀, ⟨(hP C₀ hC₀).2.1, (hP C₀ hC₀).2.2⟩, rfl⟩, ?_⟩
  rintro _ ⟨C, ⟨hC0, hCn⟩, rfl⟩
  have hA : (P.filter (· ≤ C)).Nonempty := ⟨0, mem_filter.2 ⟨mem0, hC0⟩⟩
  have hB : (P.filter (C ≤ ·)).Nonempty := ⟨n, mem_filter.2 ⟨memn, hCn⟩⟩
  set a := (P.filter (· ≤ C)).max' hA
  set a' := (P.filter (C ≤ ·)).min' hB
  have ha := mem_filter.1 ((P.filter (· ≤ C)).max'_mem hA)
  have ha' := mem_filter.1 ((P.filter (C ≤ ·)).min'_mem hB)
  have hroot : ∀ p ∈ P, p ≤ a ∨ a' ≤ p := fun p hp => by
    rcases le_total p C with h | h
    · exact Or.inl ((P.filter (· ≤ C)).le_max' p (mem_filter.2 ⟨hp, h⟩))
    · exact Or.inr ((P.filter (C ≤ ·)).min'_le p (mem_filter.2 ⟨hp, h⟩))
  have ha'n : a' ≤ n := (P.filter (C ≤ ·)).min'_le _ (mem_filter.2 ⟨memn, hCn⟩)
  have aff := Un_affine (n := n) hb ha.2 ha'.2 (fun i hi => hroot _ (memi i hi)) (fun j hj => by
    by_cases h : 2 * j + 1 < n
    · exact hroot _ (memj j hj h)
    · right; push Not at h
      have : (n : K) ≤ 2 * (j : K) + 1 := by exact_mod_cast h
      linarith)
  have m1 := hmin a ha.1
  have m2 := hmin a' ha'.1
  rcases eq_or_lt_of_le (show a ≤ a' from ha.2.trans ha'.2) with h | h
  · have : C = a := le_antisymm (by rw [h]; exact ha'.2) ha.2
    rw [this]; exact m1
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left m1 (show (0 : K) ≤ a' - C by linarith [ha'.2]),
      mul_le_mul_of_nonneg_left m2 (show (0 : K) ≤ C - a by linarith [ha.2])]

/-- The values of the most that the first player can win, over the second player's strategies. -/
def bestReplyValues (n : ℕ) (b : K) : Set K := {v | ∃ γ, IsStrategy n γ ∧ bestReply n b γ = v}

/-- `γ_C` holds the first player to the least value of `bestReply` at every minimiser `C` of
`U_n` on `[0, n]`. -/
theorem isLeast_bestReply_gammaC (hb : 0 < b) (hn : 1 ≤ n) {k : ℕ} {θ : K} (hk : k < n)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hmin : IsLeast (Un n b '' Set.Icc 0 n) (Un n b (k + θ))) :
    IsLeast (bestReplyValues n b) (bestReply n b (gammaC n k θ)) := by
  refine ⟨⟨_, gammaC_isStrategy h0 h1, rfl⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  rw [bestReply_gammaC hb hk h0 h1]
  obtain ⟨t0, t1⟩ := total_mem_Icc hγ
  exact (hmin.2 ⟨_, ⟨t0, t1⟩, rfl⟩).trans (Un_total_le_bestReply hb hn hγ)

/-- **Theorem 2, upper-value form**: the least, over the second player's strategies, of the most
that the first player can win exists and equals the least value of `U_n` on `[0, n]`, which is
attained at a break point `C₀`; and `γ_C` attains it at every minimiser `C = k + θ`. -/
theorem theorem2_upper (hb : 0 < b) (hn : 2 ≤ n) :
    ∃ C₀ : K, IsBreak n b C₀ ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C₀) ∧
      IsLeast (bestReplyValues n b) (Un n b C₀) ∧
      ∀ k : ℕ, ∀ θ : K, k < n → 0 ≤ θ → θ ≤ 1 → Un n b (k + θ) = Un n b C₀ →
        bestReply n b (gammaC n k θ) = Un n b C₀ := by
  obtain ⟨C₀, hbrk, hmin⟩ := exists_isBreak_isLeast hb (by omega : 1 ≤ n)
  obtain ⟨C, ⟨hC0, hCn⟩, hCeq⟩ := hmin.1
  obtain ⟨k, θ, hk, h0, h1, rfl⟩ := exists_split (by omega : 1 ≤ n) hC0 hCn
  have hmin' : IsLeast (Un n b '' Set.Icc 0 n) (Un n b (k + θ)) := by rw [hCeq]; exact hmin
  have hl := isLeast_bestReply_gammaC hb (by omega) hk h0 h1 hmin'
  rw [bestReply_gammaC hb hk h0 h1, hCeq] at hl
  refine ⟨C₀, hbrk, hmin, hl, fun k' θ' hk' h0' h1' heq => ?_⟩
  rw [bestReply_gammaC hb hk' h0' h1', heq]

end theorem2

/-! ### Equilibria and the least value of `bestReply` -/

section equilibrium

variable {n : ℕ} {b : K}

/-- At an equilibrium `(β, γ)` the payoff is `bestReply γ`, and that is the least value of
`bestReply`. -/
theorem IsEquilibrium.payoff_eq {β γ : ℕ → K} (h : IsEquilibrium n b β γ) :
    payoff n b β γ = bestReply n b γ ∧ IsLeast (bestReplyValues n b) (payoff n b β γ) := by
  obtain ⟨hβ, hγ, h1, h2⟩ := h
  have e : payoff n b β γ = bestReply n b γ :=
    le_antisymm (payoff_le_bestReply hβ γ)
      (by rw [← payoff_bestBet]; exact h1 _ (bestBet_isPure n b γ).isStrategy)
  refine ⟨e, ⟨γ, hγ, e.symm⟩, ?_⟩
  rintro _ ⟨γ', hγ', rfl⟩
  exact (h2 γ' hγ').trans (payoff_le_bestReply hβ γ')

/-- If `(β, γ)` is an equilibrium and `γ'` holds the first player to the same value, then
`(β, γ')` is an equilibrium too. -/
theorem IsEquilibrium.of_bestReply {β γ γ' : ℕ → K} (h : IsEquilibrium n b β γ)
    (hγ' : IsStrategy n γ') (he : bestReply n b γ' = payoff n b β γ) :
    IsEquilibrium n b β γ' := by
  obtain ⟨hβ, hγ, h1, h2⟩ := h
  have hv : payoff n b β γ' = payoff n b β γ :=
    le_antisymm ((payoff_le_bestReply hβ γ').trans he.le) (h2 γ' hγ')
  refine ⟨hβ, hγ', fun β' hβ' => ?_, fun γ'' hγ'' => ?_⟩
  · rw [hv, ← he]; exact payoff_le_bestReply hβ' γ'
  · rw [hv]; exact h2 γ'' hγ''

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma payoff_congr_left {β β' γ : ℕ → K} (h : ∀ c ∈ Icc 1 n, β c = β' c) :
    payoff n b β γ = payoff n b β' γ := by
  unfold payoff
  exact sum_congr rfl fun c hc => sum_congr rfl fun d _ => by rw [h c hc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma payoff_congr_right {β γ γ' : ℕ → K} (h : ∀ d ∈ Icc 1 n, γ d = γ' d) :
    payoff n b β γ = payoff n b β γ' := by
  unfold payoff
  exact sum_congr rfl fun c _ => sum_congr rfl fun d hd => by rw [h d hd]

end equilibrium

/-! ### Minimax for a real bet (Sion's theorem) -/

section minimax

/-- The strategies as a subset of `ℕ → ℝ`: probabilities on the cards `1..n`, `0` elsewhere. -/
def stratSet (n : ℕ) : Set (ℕ → ℝ) :=
  Set.pi Set.univ fun c => if c ∈ Icc 1 n then Set.Icc 0 1 else {0}

variable {n : ℕ}

lemma isStrategy_of_mem {x : ℕ → ℝ} (hx : x ∈ stratSet n) : IsStrategy n x := by
  intro c hc
  have := hx c (Set.mem_univ _)
  simpa only [hc, ↓reduceIte, Set.mem_Icc] using this

/-- A strategy, cut off outside the cards. -/
def cutoff (n : ℕ) (x : ℕ → ℝ) (c : ℕ) : ℝ := if c ∈ Icc 1 n then x c else 0

lemma cutoff_mem {x : ℕ → ℝ} (hx : IsStrategy n x) : cutoff n x ∈ stratSet n := by
  intro c _
  unfold cutoff
  by_cases hc : c ∈ Icc 1 n
  · simpa only [hc, ↓reduceIte, Set.mem_Icc] using hx c hc
  · simp only [hc, ↓reduceIte, Set.mem_singleton_iff]

lemma cutoff_eq (x : ℕ → ℝ) : ∀ c ∈ Icc 1 n, cutoff n x c = x c := fun c hc => by
  simp only [cutoff, hc, ↓reduceIte]

lemma stratSet_nonempty : (stratSet n).Nonempty :=
  ⟨0, fun c _ => by dsimp only; split_ifs <;> simp⟩

lemma convex_stratSet : Convex ℝ (stratSet n) :=
  convex_pi fun c _ => by split_ifs; exacts [convex_Icc 0 1, convex_singleton 0]

lemma isCompact_stratSet : IsCompact (stratSet n) :=
  isCompact_univ_pi fun c => by split_ifs; exacts [isCompact_Icc, isCompact_singleton]

/-- An affine function of the strategy. -/
lemma affine_on (s : Finset ℕ) (A : ℝ) (w : ℕ → ℝ) (S : Set (ℕ → ℝ)) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun x => A + ∑ c ∈ s, x c * w c) ∧
      ConcaveOn ℝ S (fun x => A + ∑ c ∈ s, x c * w c) := by
  have key : ∀ x y : ℕ → ℝ, ∀ a b' : ℝ, a + b' = 1 →
      A + ∑ c ∈ s, (a • x + b' • y) c * w c =
        a • (A + ∑ c ∈ s, x c * w c) + b' • (A + ∑ c ∈ s, y c * w c) := by
    intro x y a b' hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
      mul_add, mul_assoc]
    linear_combination (-A) * hab
  exact ⟨⟨hS, fun x _ y _ a b' _ _ hab => (key x y a b' hab).le⟩,
    ⟨hS, fun x _ y _ a b' _ _ hab => (key x y a b' hab).ge⟩⟩

lemma continuous_affine (s : Finset ℕ) (A : ℝ) (w : ℕ → ℝ) :
    Continuous (fun x : ℕ → ℝ => A + ∑ c ∈ s, x c * w c) := by fun_prop

/-- **Minimax**: for every real bet the game has an equilibrium (Sion's theorem). -/
theorem exists_equilibrium (n : ℕ) (b : ℝ) : ∃ β γ : ℕ → ℝ, IsEquilibrium n b β γ := by
  have eβ : ∀ γ : ℕ → ℝ, (fun β => payoff n b β γ) =
      fun β => showdownTotal n + ∑ c ∈ Icc 1 n, β c * betGain n b γ c :=
    fun γ => funext fun β => payoff_eq_betGain n b β γ
  have eγ : ∀ β : ℕ → ℝ, (fun γ => payoff n b β γ) =
      fun γ => foldTotal n β + ∑ d ∈ Icc 1 n, γ d * callGain n b β d :=
    fun β => funext fun γ => payoff_eq_callGain n b β γ
  obtain ⟨γ, hγ, β, hβ, hsad⟩ := Sion.exists_isSaddlePointOn
    (f := fun γ β : ℕ → ℝ => payoff n b β γ) (X := stratSet n) (Y := stratSet n)
    stratSet_nonempty convex_stratSet isCompact_stratSet
    (fun β _ => by
      change LowerSemicontinuousOn (fun γ => payoff n b β γ) _
      rw [eγ]; exact (continuous_affine _ _ _).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun β _ => by
      change QuasiconvexOn ℝ _ (fun γ => payoff n b β γ)
      rw [eγ]; exact (affine_on _ _ _ _ convex_stratSet).1.quasiconvexOn)
    convex_stratSet stratSet_nonempty isCompact_stratSet
    (fun γ _ => by
      change UpperSemicontinuousOn (fun β => payoff n b β γ) _
      rw [eβ]; exact (continuous_affine _ _ _).upperSemicontinuous.upperSemicontinuousOn _)
    (fun γ _ => by
      change QuasiconcaveOn ℝ _ (fun β => payoff n b β γ)
      rw [eβ]; exact (affine_on _ _ _ _ convex_stratSet).2.quasiconcaveOn)
  refine ⟨β, γ, isStrategy_of_mem hβ, isStrategy_of_mem hγ, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
  · rw [payoff_congr_left (β' := cutoff n β') fun c hc => (cutoff_eq β' c hc).symm]
    exact hsad γ hγ _ (cutoff_mem hβ')
  · rw [payoff_congr_right (γ' := cutoff n γ') fun c hc => (cutoff_eq γ' c hc).symm]
    exact hsad _ (cutoff_mem hγ') β hβ

/-- **Theorem 2** for a real bet `b > 0`: `U_n` has a least value on `[0, n]`, attained at a
break point `C₀`; the game has an equilibrium; every equilibrium pays the first player `U_n(C₀)`
(the value, summed over the deals); and at every minimiser `C = k + θ` the strategy `γ_C` is an
optimal strategy of the second player. -/
theorem theorem2 {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₀ : ℝ, IsBreak n b C₀ ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C₀) ∧
      (∃ β γ, IsEquilibrium n b β γ) ∧
      (∀ β γ, IsEquilibrium n b β γ → payoff n b β γ = Un n b C₀) ∧
      ∀ k : ℕ, ∀ θ : ℝ, k < n → 0 ≤ θ → θ ≤ 1 → Un n b (k + θ) = Un n b C₀ →
        ∃ β, IsEquilibrium n b β (gammaC n k θ) := by
  obtain ⟨C₀, hbrk, hmin, hl, hγC⟩ := theorem2_upper hb hn
  have hval : ∀ β γ, IsEquilibrium n b β γ → payoff n b β γ = Un n b C₀ :=
    fun β γ h => (h.payoff_eq).2.unique hl
  refine ⟨C₀, hbrk, hmin, exists_equilibrium n b, hval, fun k θ hk h0 h1 heq => ?_⟩
  obtain ⟨β, γ, h⟩ := exists_equilibrium n b
  exact ⟨β, h.of_bestReply (gammaC_isStrategy h0 h1) (by rw [hγC k θ hk h0 h1 heq, hval β γ h])⟩

end minimax

/-! ### The shift identity and `κ` -/

section shift

variable {b : K}

/-- `U_n` with both sums over `0 ≤ i < n`; it equals `U_n(C)` when `C ≥ 0` (`Un_eq_Wn`). -/
def Wn (n : ℕ) (b C : K) : K :=
  ∑ i ∈ range n, max (2 * (i : K) - (b + 2) * C) 0 +
    b * ∑ j ∈ range n, max (C - 1 - 2 * (j : K)) 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Icc_one_eq_range (M : ℕ) (f : ℕ → K) :
    ∑ i ∈ Icc 1 M, f i = ∑ x ∈ range M, f (x + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

lemma Un_eq_Wn (n : ℕ) {C : K} (hb : 0 ≤ b) (hC : 0 ≤ C) : Un n b C = Wn n b C := by
  unfold Un Wn
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, sum_Icc_one_eq_range, sum_range_succ' _ m]
    have : max (2 * ((0 : ℕ) : K) - (b + 2) * C) 0 = 0 :=
      max_eq_right (by rw [Nat.cast_zero, mul_zero, zero_sub, neg_nonpos]; positivity)
    rw [this, add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_range_two_mul_add (n p : ℕ) (X : K) :
    ∑ z ∈ range p, (2 * ((n : K) + z) - X) = p * (2 * n + p - 1) - p * X := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, ih]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_range_sub_two_mul (t : ℕ) (A : K) :
    ∑ j ∈ range t, (A - 2 * (j : K)) = t * A - t * (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; push_cast; ring

variable {n p t m : ℕ}

omit [IsStrictOrderedRing K] in
lemma Wn_split (C : K) (r : ℕ) (hr : t + (n + r) = m + (n + p)) :
    Wn (m + (n + p)) b (C + 2 * t) =
      ∑ x ∈ range m, max (2 * (x : K) - (b + 2) * (C + 2 * t)) 0 +
      ∑ y ∈ range n, max (2 * ((m + y : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 +
      ∑ z ∈ range p, max (2 * ((m + (n + z) : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 +
      b * (∑ j ∈ range t, max (C + 2 * t - 1 - 2 * (j : K)) 0 +
        ∑ y ∈ range n, max (C + 2 * t - 1 - 2 * ((t + y : ℕ) : K)) 0 +
        ∑ z ∈ range r, max (C + 2 * t - 1 - 2 * ((t + (n + z) : ℕ) : K)) 0) := by
  have h1 : ∑ i ∈ range (m + (n + p)), max (2 * (i : K) - (b + 2) * (C + 2 * t)) 0 =
      ∑ x ∈ range m, max (2 * (x : K) - (b + 2) * (C + 2 * t)) 0 +
      ∑ y ∈ range n, max (2 * ((m + y : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 +
      ∑ z ∈ range p, max (2 * ((m + (n + z) : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 := by
    rw [sum_range_add, sum_range_add, add_assoc]
  have h2 : ∑ j ∈ range (m + (n + p)), max (C + 2 * t - 1 - 2 * (j : K)) 0 =
      ∑ j ∈ range t, max (C + 2 * t - 1 - 2 * (j : K)) 0 +
        ∑ y ∈ range n, max (C + 2 * t - 1 - 2 * ((t + y : ℕ) : K)) 0 +
        ∑ z ∈ range r, max (C + 2 * t - 1 - 2 * ((t + (n + z) : ℕ) : K)) 0 := by
    rw [← hr, sum_range_add, sum_range_add, add_assoc]
  unfold Wn
  rw [h1, h2]

/-- The middle blocks of `Wn_split` are `W_n(C)`. -/
lemma Wn_split_mid (hm : (b + 2) * t = m) (C : K) :
    ∑ y ∈ range n, max (2 * ((m + y : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 +
      b * ∑ y ∈ range n, max (C + 2 * t - 1 - 2 * ((t + y : ℕ) : K)) 0 = Wn n b C := by
  unfold Wn
  congr 1
  · exact sum_congr rfl fun y _ => by congr 1; push_cast; linear_combination (-2) * hm
  · congr 1; exact sum_congr rfl fun y _ => by congr 1; push_cast; ring

lemma exists_r (hb : 0 ≤ b) (hm : (b + 2) * t = m) : ∃ r, t + (n + r) = m + (n + p) := by
  have : t ≤ m := by
    have : (t : K) ≤ m := by rw [← hm]; nlinarith [(Nat.cast_nonneg t : (0 : K) ≤ t)]
    exact_mod_cast this
  exact ⟨m + p - t, by omega⟩

/-- The lower bound behind the shift identity, valid for every `C`. -/
lemma Wn_shift_ge (hb : 0 ≤ b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m) (C : K) :
    Wn n b C + (p * (2 * n + p - 1) + b * t ^ 2) ≤ Wn (m + (n + p)) b (C + 2 * t) := by
  obtain ⟨r, hr⟩ := exists_r (n := n) (p := p) hb hm
  rw [Wn_split C r hr, ← Wn_split_mid hm C]
  have hB1 : 0 ≤ ∑ x ∈ range m, max (2 * (x : K) - (b + 2) * (C + 2 * t)) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have hB4 : 0 ≤ ∑ z ∈ range r, max (C + 2 * t - 1 - 2 * ((t + (n + z) : ℕ) : K)) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have hB2 : (p : K) * (2 * n + p - 1) - p * ((b + 2) * C) ≤
      ∑ z ∈ range p, max (2 * ((m + (n + z) : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 := by
    rw [← sum_range_two_mul_add]
    exact sum_le_sum fun z _ => le_trans (le_of_eq (by push_cast; linear_combination 2 * hm))
      (le_max_left _ _)
  have hB3 : (t : K) * (C + 2 * t - 1) - t * (t - 1) ≤
      ∑ j ∈ range t, max (C + 2 * t - 1 - 2 * (j : K)) 0 := by
    rw [← sum_range_sub_two_mul]
    exact sum_le_sum fun j _ => le_max_left _ _
  have hB3' := mul_le_mul_of_nonneg_left hB3 hb
  have hB4' := mul_nonneg hb hB4
  linear_combination hB1 + hB2 + hB3' + hB4' + C * hpt

/-- The shift identity in `Wn` form, on the window `0 ≤ C ≤ 2n/(b+2)`. -/
lemma Wn_shift_eq (hb : 0 ≤ b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m) {C : K}
    (hC0 : 0 ≤ C) (hC : (b + 2) * C ≤ 2 * n) :
    Wn (m + (n + p)) b (C + 2 * t) = Wn n b C + (p * (2 * n + p - 1) + b * t ^ 2) := by
  obtain ⟨r, hr⟩ := exists_r (n := n) (p := p) hb hm
  rw [Wn_split C r hr, ← Wn_split_mid hm C]
  have e : (b + 2) * (C + 2 * t) = (b + 2) * C + 2 * m := by linear_combination 2 * hm
  have hbC : 0 ≤ (b + 2) * C := mul_nonneg (by linarith) hC0
  have hCn : C ≤ n := by nlinarith
  have hB1 : ∑ x ∈ range m, max (2 * (x : K) - (b + 2) * (C + 2 * t)) 0 = 0 :=
    sum_eq_zero fun x hx => max_eq_right (by
      have : (x : K) ≤ m := by exact_mod_cast (mem_range.1 hx).le
      rw [e]; linarith)
  have hB4 : ∑ z ∈ range r, max (C + 2 * t - 1 - 2 * ((t + (n + z) : ℕ) : K)) 0 = 0 :=
    sum_eq_zero fun z _ => max_eq_right (by
      push_cast; have : (0 : K) ≤ z := Nat.cast_nonneg z; linarith)
  have hB2 : ∑ z ∈ range p, max (2 * ((m + (n + z) : ℕ) : K) - (b + 2) * (C + 2 * t)) 0 =
      (p : K) * (2 * n + p - 1) - p * ((b + 2) * C) := by
    rw [← sum_range_two_mul_add]
    exact sum_congr rfl fun z _ => by
      rw [max_eq_left]
      · push_cast; linear_combination (-2) * hm
      · push_cast; rw [e]; have : (0 : K) ≤ z := Nat.cast_nonneg z; linarith
  have hB3 : ∑ j ∈ range t, max (C + 2 * t - 1 - 2 * (j : K)) 0 =
      (t : K) * (C + 2 * t - 1) - t * (t - 1) := by
    rw [← sum_range_sub_two_mul]
    exact sum_congr rfl fun j hj => max_eq_left (by
      have : (j : K) + 1 ≤ t := by exact_mod_cast (mem_range.1 hj)
      linarith)
  rw [hB1, hB2, hB3, hB4]
  linear_combination (-C) * hpt

/-- **Shift identity**: if `(b+2)p = bt` and `(b+2)t = m` are whole numbers, then
`U_{n+p+m}(C + 2t) = U_n(C) + p(2n+p-1) + bt²` for `0 ≤ C ≤ 2n/(b+2)`.  For a whole-number bet
`p = b/g`, `t = (b+2)/g` with `g = gcd(b,2)`, and `p + m = (b+1)(b+4)/g = L`. -/
theorem Un_shift (hb : 0 ≤ b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m) {C : K}
    (hC0 : 0 ≤ C) (hC : (b + 2) * C ≤ 2 * n) :
    Un (n + p + m) b (C + 2 * t) = Un n b C + (p * (2 * n + p - 1) + b * t ^ 2) := by
  rw [show n + p + m = m + (n + p) by ring, Un_eq_Wn _ hb (by positivity), Un_eq_Wn _ hb hC0,
    Wn_shift_eq hb hpt hm hC0 hC]

lemma Wn_zero_le (hb : 0 ≤ b) {C : K} (hC : C ≤ 0) : Wn n b 0 ≤ Wn n b C := by
  unfold Wn
  refine add_le_add (sum_le_sum fun i _ => max_le_max (by nlinarith) le_rfl)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hb)
  rw [max_eq_right (by have : (0 : K) ≤ j := Nat.cast_nonneg j; linarith)]
  exact le_max_right _ _

lemma Un_mono_right (hb : 0 ≤ b) {C C' : K} (h : 2 * n ≤ (b + 2) * C) (hCC : C ≤ C') :
    Un n b C ≤ Un n b C' := by
  unfold Un
  have h' : (b + 2) * C ≤ (b + 2) * C' := mul_le_mul_of_nonneg_left hCC (by linarith)
  refine add_le_add (le_of_eq (sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => max_le_max (by linarith) le_rfl) hb)
  have : (i : K) + 1 ≤ n := by
    have := mem_Icc.1 hi; exact_mod_cast (show i + 1 ≤ n by omega)
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]

/-- A least value of `U_n` on `[0, n]` is a lower bound for `W_n` on all of `K`. -/
lemma le_Wn_of_isLeast (hb : 0 ≤ b) {v : K} (hv : IsLeast (Un n b '' Set.Icc 0 n) v) (C : K) :
    v ≤ Wn n b C := by
  have hn0 : (0 : K) ≤ n := Nat.cast_nonneg n
  rcases le_total C 0 with h | h
  · refine le_trans ?_ (Wn_zero_le hb h)
    rw [← Un_eq_Wn n hb le_rfl]
    exact hv.2 ⟨0, ⟨le_rfl, hn0⟩, rfl⟩
  · rw [← Un_eq_Wn n hb h]
    rcases le_total C n with h' | h'
    · exact hv.2 ⟨C, ⟨h, h'⟩, rfl⟩
    · exact (hv.2 ⟨n, ⟨hn0, le_rfl⟩, rfl⟩).trans (Un_mono_right hb (by nlinarith) h')

/-- The least value of `U_{n+p+m}` on `[0, n+p+m]` is the least value of `U_n` on `[0, n]` plus
`p(2n+p-1) + bt²`. -/
theorem isLeast_shift (hb : 0 < b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m) {v : K}
    (hv : IsLeast (Un n b '' Set.Icc 0 n) v) :
    IsLeast (Un (n + p + m) b '' Set.Icc 0 ((n + p + m : ℕ) : K))
      (v + (p * (2 * n + p - 1) + b * t ^ 2)) := by
  have hb2 : 0 < b + 2 := by linarith
  have hn0 : (0 : K) ≤ n := Nat.cast_nonneg n
  have ht : 2 * (t : K) ≤ m := by rw [← hm]; nlinarith [(Nat.cast_nonneg t : (0 : K) ≤ t)]
  obtain ⟨⟨C0, ⟨h0, h1⟩, hC0⟩, hlow⟩ := hv
  set C1 := min C0 (2 * n / (b + 2)) with hC1def
  have hq : (b + 2) * (2 * n / (b + 2)) = 2 * n := mul_div_cancel₀ _ hb2.ne'
  have hq0 : 0 ≤ 2 * (n : K) / (b + 2) := by positivity
  have hC1a : 0 ≤ C1 := le_min h0 hq0
  have hC1b : (b + 2) * C1 ≤ 2 * n :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb2.le).trans hq.le
  have hC1n : C1 ≤ n := by nlinarith
  have hC1 : Un n b C1 = v := by
    rcases le_total C0 (2 * n / (b + 2)) with h | h
    · rw [hC1def, min_eq_left h, hC0]
    · rw [hC1def, min_eq_right h]
      refine le_antisymm ?_ (hlow ⟨_, ⟨hq0, by rw [div_le_iff₀ hb2]; nlinarith⟩, rfl⟩)
      rw [← hC0]; exact Un_mono_right hb.le hq.ge h
  refine ⟨⟨C1 + 2 * t, ⟨by positivity, by push_cast; linarith⟩, ?_⟩, ?_⟩
  · rw [Un_shift hb.le hpt hm hC1a hC1b, hC1]
  · rintro _ ⟨C', ⟨h0', _⟩, rfl⟩
    have h := Wn_shift_ge (n := n) hb.le hpt hm (C' - 2 * t)
    rw [sub_add_cancel, ← Un_eq_Wn _ hb.le h0', show m + (n + p) = n + p + m by ring] at h
    have := le_Wn_of_isLeast hb.le ⟨⟨C0, ⟨h0, h1⟩, hC0⟩, hlow⟩ (C' - 2 * t)
    linarith

/-- `b n(n-1)/((b+1)(b+4))`, the main term of `n(n-1)V(n)` for a whole-number bet; `κ_b(n)` is
`n(n-1)V(n)` minus this. -/
def mainTerm (n : ℕ) (b : K) : K := b * n * (n - 1) / ((b + 1) * (b + 4))

/-- The shift keeps `κ = n(n-1)V(n) - b n(n-1)/((b+1)(b+4))`. -/
theorem isLeast_kappa_shift (hb : 0 < b) (hpt : (b + 2) * p = b * t) (hm : (b + 2) * t = m)
    {κ : K} (hv : IsLeast (Un n b '' Set.Icc 0 n) (mainTerm n b + κ)) :
    IsLeast (Un (n + p + m) b '' Set.Icc 0 ((n + p + m : ℕ) : K))
      (mainTerm (n + p + m) b + κ) := by
  convert isLeast_shift hb hpt hm hv using 1
  have hQ : (b + 1) * (b + 4) ≠ 0 := by positivity
  have key : b * ((n + p + m : ℕ) : K) * (((n + p + m : ℕ) : K) - 1) =
      b * n * (n - 1) + (p * (2 * n + p - 1) + b * t ^ 2) * ((b + 1) * (b + 4)) := by
    push_cast
    linear_combination ((b + 1) * (b + 4) * t - (b + 2) * (2 * n + p + m - 1)) * hpt +
      (-((b + 1) * (b + 4)) * p - b * (2 * n + p + m - 1)) * hm
  unfold mainTerm
  rw [key, add_div, mul_div_cancel_right₀ _ hQ]
  ring

end shift

/-! ### Whole-number bets: the period `L` and Corollary 1 -/

section whole

/-- `δp = b/g` with `g = gcd(b, 2)`. -/
def dp (b : ℕ) : ℕ := b / Nat.gcd b 2

/-- `δt = (b+2)/g` with `g = gcd(b, 2)`. -/
def dt (b : ℕ) : ℕ := (b + 2) / Nat.gcd b 2

/-- The period `L = δp + (b+2)δt = (b+1)(b+4)/g` of `κ`. -/
def kappaPeriod (b : ℕ) : ℕ := dp b + (b + 2) * dt b

lemma dp_dt (b : ℕ) :
    (b + 2) * dp b = b * dt b ∧ kappaPeriod b * Nat.gcd b 2 = (b + 1) * (b + 4) := by
  have hg : 0 < Nat.gcd b 2 := Nat.gcd_pos_of_pos_right _ two_pos
  obtain ⟨β, hβ⟩ := Nat.gcd_dvd_left b 2
  obtain ⟨δ, hδ⟩ : Nat.gcd b 2 ∣ b + 2 := dvd_add (Nat.gcd_dvd_left b 2) (Nat.gcd_dvd_right b 2)
  have e1 : dp b = β := Nat.div_eq_of_eq_mul_left hg (hβ.trans (mul_comm _ _))
  have e2 : dt b = δ := Nat.div_eq_of_eq_mul_left hg (hδ.trans (mul_comm _ _))
  rw [kappaPeriod, e1, e2]
  constructor
  · apply Nat.eq_of_mul_eq_mul_right hg
    calc (b + 2) * β * Nat.gcd b 2 = (b + 2) * (Nat.gcd b 2 * β) := by ring
      _ = (Nat.gcd b 2 * δ) * b := by rw [← hβ, ← hδ]
      _ = b * δ * Nat.gcd b 2 := by ring
  · calc (β + (b + 2) * δ) * Nat.gcd b 2 = Nat.gcd b 2 * β + (b + 2) * (Nat.gcd b 2 * δ) := by
          ring
      _ = (b + 1) * (b + 4) := by rw [← hβ, ← hδ]; ring

variable {b : ℕ}

lemma cast_dp_dt : ((b : K) + 2) * dp b = b * dt b := by exact_mod_cast (dp_dt b).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma cast_dt : ((b : K) + 2) * dt b = ((b + 2) * dt b : ℕ) := by push_cast; ring

/-- **`κ` is periodic** for a whole-number bet `b ≥ 1`: `κ_b(n + L) = κ_b(n)` for every `n`, where
`n(n-1)V(n)` is the least value of `U_n` on `[0, n]` (Theorem 2). -/
theorem kappa_periodic (hb : 1 ≤ b) (n : ℕ) {v w : K} (hv : IsLeast (Un n (b : K) '' Set.Icc 0 n) v)
    (hw : IsLeast (Un (n + kappaPeriod b) (b : K) '' Set.Icc 0 ((n + kappaPeriod b : ℕ) : K)) w) :
    w - mainTerm (n + kappaPeriod b) (b : K) = v - mainTerm n (b : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hv' : IsLeast (Un n (b : K) '' Set.Icc 0 n)
      (mainTerm n (b : K) + (v - mainTerm n (b : K))) := by
    rwa [add_sub_cancel]
  have := isLeast_kappa_shift hb' cast_dp_dt cast_dt hv'
  rw [show n + dp b + (b + 2) * dt b = n + kappaPeriod b by rw [kappaPeriod]; ring] at this
  rw [hw.unique this]; ring

omit [IsStrictOrderedRing K] in
lemma Un_zero (b C : K) : Un 0 b C = 0 := by simp [Un]

lemma Un_one (b C : K) : Un 1 b C = b * max (C - 1) 0 := by simp [Un]

/-- **Corollary 1**: `κ_b(n) = 0` for `n ≡ 0` and `n ≡ 1 (mod L)`, i.e. the least value of `U_n`
is exactly `b n(n-1)/((b+1)(b+4))` for `n = sL` and `n = sL + 1`. -/
theorem corollary1 (hb : 1 ≤ b) (s : ℕ) :
    IsLeast (Un (s * kappaPeriod b) (b : K) '' Set.Icc 0 ((s * kappaPeriod b : ℕ) : K))
        (mainTerm (s * kappaPeriod b) (b : K)) ∧
      IsLeast (Un (s * kappaPeriod b + 1) (b : K) '' Set.Icc 0 ((s * kappaPeriod b + 1 : ℕ) : K))
        (mainTerm (s * kappaPeriod b + 1) (b : K)) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have step : ∀ n : ℕ, IsLeast (Un n (b : K) '' Set.Icc 0 n) (mainTerm n (b : K) + 0) →
      IsLeast (Un (n + kappaPeriod b) (b : K) '' Set.Icc 0 ((n + kappaPeriod b : ℕ) : K))
        (mainTerm (n + kappaPeriod b) (b : K) + 0) := fun n h => by
    have := isLeast_kappa_shift hb' cast_dp_dt cast_dt h
    rwa [show n + dp b + (b + 2) * dt b = n + kappaPeriod b by rw [kappaPeriod]; ring] at this
  induction s with
  | zero =>
    simp only [zero_mul, zero_add]
    constructor
    · refine ⟨⟨0, by simp, by simp [Un_zero, mainTerm]⟩, ?_⟩
      rintro _ ⟨C, _, rfl⟩; simp [Un_zero, mainTerm]
    · refine ⟨⟨0, by simp, by simp [Un_one, mainTerm]⟩, ?_⟩
      rintro _ ⟨C, _, rfl⟩
      simp only [Un_one, mainTerm, Nat.cast_one, sub_self, mul_zero, zero_div]
      exact mul_nonneg hb'.le (le_max_right _ _)
  | succ s ih =>
    have h0 := step _ (by rw [add_zero]; exact ih.1)
    have h1 := step _ (by rw [add_zero]; exact ih.2)
    rw [add_zero] at h0 h1
    rw [show (s + 1) * kappaPeriod b = s * kappaPeriod b + kappaPeriod b by ring]
    refine ⟨h0, ?_⟩
    rwa [show s * kappaPeriod b + kappaPeriod b + 1 = s * kappaPeriod b + 1 + kappaPeriod b by ring]

end whole

end VonNeumann
