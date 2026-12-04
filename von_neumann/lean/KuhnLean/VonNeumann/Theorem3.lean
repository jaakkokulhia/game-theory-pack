import KuhnLean.VonNeumann.Value

/-!
# Theorem 3: the second player's optimal strategies without randomisation

In upper-value form, for a bet `b > 0` in any ordered field: an optimal strategy of the second
player is one at which the most that the first player can win, `bestReply`, takes its least value
(by `theorem2` this is the value when the field is `ℝ`).

* `theorem3_min`: the second player has an optimal pure strategy if and only if `U_n` attains
  its least value on `[0, n]` at a whole number `C`, and `γ_C` is then one.
* `theorem3_slopes`, `theorem3`: the second player has one if and only if there is no whole
  number `k ≥ 1` with
  `⌊(b+2)k/2⌋ + 1 + b⌈k/2⌉/(b+2) < n < ⌈(b+2)(k+1)/2⌉ + b⌈k/2⌉/(b+2)`.
* `theorem3_small`: every `n ≤ 2 + b/2` has this property (for every bet `b > 0`).
* `theorem3_periodic`: for a whole-number bet and `n > 2 + b/2`, whether `n` has it depends only
  on `n` modulo `L`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An optimal strategy of the second player, in upper-value form: it holds the first player to
the least value of `bestReply`. -/
def IsOptimal2 (n : ℕ) (b : K) (γ : ℕ → K) : Prop :=
  IsStrategy n γ ∧ IsLeast (bestReplyValues n b) (bestReply n b γ)

/-- The second player has an optimal strategy without randomisation. -/
def HasOptimalPure2 (n : ℕ) (b : K) : Prop := ∃ γ, IsPure n γ ∧ IsOptimal2 n b γ

section part1

variable {n : ℕ} {b : K}

lemma gammaC_whole_isOptimal2 (hb : 0 < b) (hn : 2 ≤ n) {C : ℕ} (hC : C ≤ n)
    (hmin : IsLeast (Un n b '' Set.Icc 0 n) (Un n b C)) :
    ∃ k : ℕ, ∃ θ : K, (θ = 0 ∨ θ = 1) ∧ k < n ∧ (k : K) + θ = C ∧
      IsPure n (gammaC n k θ) ∧ IsOptimal2 n b (gammaC n k θ) := by
  rcases Nat.lt_or_ge C n with h | h
  · refine ⟨C, 0, Or.inl rfl, h, by simp, gammaC_isPure (Or.inl rfl),
      gammaC_isStrategy le_rfl zero_le_one, ?_⟩
    exact isLeast_bestReply_gammaC hb (by omega) h le_rfl zero_le_one (by simpa using hmin)
  · have hCn : C = n := le_antisymm hC h
    have e : ((n - 1 : ℕ) : K) + 1 = C := by rw [hCn, Nat.cast_sub (by omega)]; simp
    refine ⟨n - 1, 1, Or.inr rfl, by omega, e, gammaC_isPure (Or.inr rfl),
      gammaC_isStrategy zero_le_one le_rfl, ?_⟩
    exact isLeast_bestReply_gammaC hb (by omega) (by omega) zero_le_one le_rfl
      (by rw [e]; exact hmin)

/-- **Theorem 3**, first part: the second player has an optimal strategy without randomisation if
and only if `U_n` attains its least value on `[0, n]` at a whole number; `γ_C` is then one. -/
theorem theorem3_min (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure2 n b ↔ ∃ C : ℕ, C ≤ n ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C) := by
  constructor
  · rintro ⟨γ, hp, hγ, hl⟩
    obtain ⟨C₀, -, hmin, hl0, -⟩ := theorem2_upper hb hn
    obtain ⟨k, θ, hk, hθ, hsum⟩ := exists_split_of_pure (by omega : 1 ≤ n) hp
    have hle := Un_total_le_bestReply hb (by omega : 1 ≤ n) hγ
    have e : bestReply n b γ = Un n b C₀ := le_antisymm (hl.2 hl0.1) (hl0.2 hl.1)
    rcases hθ with rfl | rfl
    · refine ⟨k, hk.le, ⟨⟨k, ⟨by positivity, by exact_mod_cast hk.le⟩, rfl⟩, ?_⟩⟩
      rintro _ ⟨C, hC, rfl⟩
      rw [hsum, add_zero, e] at hle
      exact hle.trans (hmin.2 ⟨C, hC, rfl⟩)
    · refine ⟨k + 1, hk, ⟨⟨k + 1, ⟨by positivity, by exact_mod_cast hk⟩, by push_cast; rfl⟩, ?_⟩⟩
      rintro _ ⟨C, hC, rfl⟩
      rw [hsum, e] at hle
      push_cast
      exact hle.trans (hmin.2 ⟨C, hC, rfl⟩)
  · rintro ⟨C, hC, hmin⟩
    obtain ⟨k, θ, -, -, -, hp, ho⟩ := gammaC_whole_isOptimal2 hb hn hC hmin
    exact ⟨_, hp, ho⟩

end part1

/-! ### The criterion by slopes -/

section part2

variable {n : ℕ} {b : K}

/-- `⌈k/2⌉ = ⌊(k+1)/2⌋`, the number of whole `j ≥ 0` with `2j + 1 ≤ k`. -/
def halfUp (k : ℕ) : ℕ := (k + 1) / 2

/-- `A(k)`: the number of `1 ≤ i ≤ n - 1` with `2i > (b+2)k`. -/
def cntA (n : ℕ) (b : K) (k : ℕ) : ℕ :=
  ((Icc 1 (n - 1)).filter (fun i : ℕ => (b + 2) * k < 2 * (i : K))).card

/-- `A'(k+1)`: the number of `1 ≤ i ≤ n - 1` with `2i ≥ (b+2)(k+1)`. -/
def cntB (n : ℕ) (b : K) (k : ℕ) : ℕ :=
  ((Icc 1 (n - 1)).filter (fun i : ℕ => (b + 2) * ((k : K) + 1) ≤ 2 * (i : K))).card

lemma exists_small (s : Finset ℕ) (g : ℕ → K) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ ε : K, 0 < ε ∧ ε ≤ 1 ∧ ∀ i ∈ s, ε ≤ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, h0, h1, h2⟩ := ih (fun i hi => hg i (mem_insert_of_mem hi))
    refine ⟨min ε (g a), lt_min h0 (hg a (mem_insert_self a s)), (min_le_left _ _).trans h1, ?_⟩
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 i hi)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_half {k : ℕ} (hk : k < n) :
    ∑ j ∈ range n, (if 2 * j + 1 ≤ k then (1 : K) else 0) = halfUp k := by
  rw [sum_boole]
  have : (range n).filter (fun j => 2 * j + 1 ≤ k) = range (halfUp k) := by
    ext j; simp only [mem_filter, mem_range, halfUp]; omega
  rw [this, card_range]

omit [IsStrictOrderedRing K] in
lemma sum_cntA (k : ℕ) :
    ∑ i ∈ Icc 1 (n - 1), (if (b + 2) * k < 2 * (i : K) then (1 : K) else 0) = cntA n b k := by
  rw [sum_boole]; rfl

omit [IsStrictOrderedRing K] in
lemma sum_cntB (k : ℕ) :
    ∑ i ∈ Icc 1 (n - 1), (if (b + 2) * ((k : K) + 1) ≤ 2 * (i : K) then (1 : K) else 0) =
      cntB n b k := by
  rw [sum_boole]; rfl

/-! Termwise subgradients of the `j`-terms at `k` and at `k + 1`, with equality on `[k, k+1]`. -/

lemma jterm_ge (k j : ℕ) (C : K) :
    max ((k : K) - 1 - 2 * j) 0 + (C - k) * (if 2 * j + 1 ≤ k then 1 else 0) ≤
      max (C - 1 - 2 * (j : K)) 0 := by
  split_ifs with h
  · have : 2 * (j : K) + 1 ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith)]; linarith [le_max_left (C - 1 - 2 * (j : K)) 0]
  · have : (k : K) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
    rw [max_eq_right (by linarith)]; simp

lemma jterm_eq {k j : ℕ} {C : K} (h0 : (k : K) ≤ C) (h1 : C ≤ k + 1) :
    max ((k : K) - 1 - 2 * j) 0 + (C - k) * (if 2 * j + 1 ≤ k then 1 else 0) =
      max (C - 1 - 2 * (j : K)) 0 := by
  split_ifs with h
  · have : 2 * (j : K) + 1 ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have : (k : K) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma jterm_ge' (k j : ℕ) (C : K) :
    max ((k : K) + 1 - 1 - 2 * j) 0 + (C - (k + 1)) * (if 2 * j + 1 ≤ k then 1 else 0) ≤
      max (C - 1 - 2 * (j : K)) 0 := by
  split_ifs with h
  · have : 2 * (j : K) + 1 ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith)]; linarith [le_max_left (C - 1 - 2 * (j : K)) 0]
  · have : (k : K) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
    rw [max_eq_right (by linarith)]; simp

lemma jterm_eq' {k j : ℕ} {C : K} (h0 : (k : K) ≤ C) (h1 : C ≤ k + 1) :
    max ((k : K) + 1 - 1 - 2 * j) 0 + (C - (k + 1)) * (if 2 * j + 1 ≤ k then 1 else 0) =
      max (C - 1 - 2 * (j : K)) 0 := by
  split_ifs with h
  · have : 2 * (j : K) + 1 ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have : (k : K) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-! The same for the `i`-terms. -/

lemma iterm_ge (k i : ℕ) (C : K) :
    max (2 * (i : K) - (b + 2) * k) 0 - (b + 2) * (C - k) *
        (if (b + 2) * k < 2 * (i : K) then 1 else 0) ≤ max (2 * (i : K) - (b + 2) * C) 0 := by
  split_ifs with h
  · rw [max_eq_left (by linarith)]; linarith [le_max_left (2 * (i : K) - (b + 2) * C) 0]
  · rw [max_eq_right (by linarith)]; simp

lemma iterm_eq (hb : 0 < b) {k i : ℕ} {C : K} (h0 : (k : K) ≤ C)
    (hs : (b + 2) * k < 2 * (i : K) → (b + 2) * C ≤ 2 * i) :
    max (2 * (i : K) - (b + 2) * k) 0 - (b + 2) * (C - k) *
        (if (b + 2) * k < 2 * (i : K) then 1 else 0) = max (2 * (i : K) - (b + 2) * C) 0 := by
  split_ifs with h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith [hs h])]; ring
  · have : (b + 2) * k ≤ (b + 2) * C := mul_le_mul_of_nonneg_left h0 (by linarith)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma iterm_ge' (k i : ℕ) (C : K) :
    max (2 * (i : K) - (b + 2) * (k + 1)) 0 + (b + 2) * ((k + 1) - C) *
        (if (b + 2) * ((k : K) + 1) ≤ 2 * (i : K) then 1 else 0) ≤
      max (2 * (i : K) - (b + 2) * C) 0 := by
  split_ifs with h
  · rw [max_eq_left (by linarith)]; linarith [le_max_left (2 * (i : K) - (b + 2) * C) 0]
  · rw [max_eq_right (by linarith)]; simp

lemma iterm_eq' (hb : 0 < b) {k i : ℕ} {C : K} (h1 : C ≤ k + 1)
    (hs : 2 * (i : K) < (b + 2) * (k + 1) → 2 * (i : K) ≤ (b + 2) * C) :
    max (2 * (i : K) - (b + 2) * (k + 1)) 0 + (b + 2) * ((k + 1) - C) *
        (if (b + 2) * ((k : K) + 1) ≤ 2 * (i : K) then 1 else 0) =
      max (2 * (i : K) - (b + 2) * C) 0 := by
  split_ifs with h
  · have : (b + 2) * C ≤ (b + 2) * (k + 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · have := hs (lt_of_not_ge h)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-! Subgradients of `U_n` at `k` and `k + 1`; on `[k, k+1]` they are exact near the ends. -/

/-- `U_n(C) ≥ U_n(k) + (C - k)(b⌈k/2⌉ - (b+2)A(k))` for every `C`. -/
lemma Un_ge_left (hb : 0 < b) {k : ℕ} (hk : k < n) (C : K) :
    Un n b k + (C - k) * (b * halfUp k - (b + 2) * cntA n b k) ≤ Un n b C := by
  have hi := sum_le_sum fun i (_ : i ∈ Icc 1 (n - 1)) => iterm_ge (b := b) k i C
  have hj := sum_le_sum fun j (_ : j ∈ range n) => jterm_ge k j C
  rw [sum_sub_distrib, ← mul_sum, sum_cntA] at hi
  rw [sum_add_distrib, ← mul_sum, sum_half hk] at hj
  unfold Un
  nlinarith

/-- `U_n(C) ≥ U_n(k+1) + (C - k - 1)(b⌈k/2⌉ - (b+2)A'(k+1))` for every `C`. -/
lemma Un_ge_right (hb : 0 < b) {k : ℕ} (hk : k < n) (C : K) :
    Un n b ((k : K) + 1) + (C - (k + 1)) * (b * halfUp k - (b + 2) * cntB n b k) ≤
      Un n b C := by
  have hi := sum_le_sum fun i (_ : i ∈ Icc 1 (n - 1)) => iterm_ge' (b := b) k i C
  have hj := sum_le_sum fun j (_ : j ∈ range n) => jterm_ge' k j C
  rw [sum_add_distrib, ← mul_sum, sum_cntB] at hi
  rw [sum_add_distrib, ← mul_sum, sum_half hk] at hj
  unfold Un
  nlinarith

lemma Un_eq_left (hb : 0 < b) {k : ℕ} (hk : k < n) {C : K} (h0 : (k : K) ≤ C)
    (h1 : C ≤ k + 1) (hs : ∀ i ∈ Icc 1 (n - 1), (b + 2) * k < 2 * (i : K) → (b + 2) * C ≤ 2 * i) :
    Un n b C = Un n b k + (C - k) * (b * halfUp k - (b + 2) * cntA n b k) := by
  have hi := sum_congr rfl fun i (hi : i ∈ Icc 1 (n - 1)) => iterm_eq hb h0 (hs i hi)
  have hj := sum_congr rfl fun j (_ : j ∈ range n) => jterm_eq (j := j) h0 h1
  rw [sum_sub_distrib, ← mul_sum, sum_cntA] at hi
  rw [sum_add_distrib, ← mul_sum, sum_half hk] at hj
  unfold Un
  rw [← hi, ← hj]; ring

lemma Un_eq_right (hb : 0 < b) {k : ℕ} (hk : k < n) {C : K} (h0 : (k : K) ≤ C)
    (h1 : C ≤ k + 1)
    (hs : ∀ i ∈ Icc 1 (n - 1), 2 * (i : K) < (b + 2) * (k + 1) → 2 * (i : K) ≤ (b + 2) * C) :
    Un n b C = Un n b ((k : K) + 1) + (C - (k + 1)) * (b * halfUp k - (b + 2) * cntB n b k) := by
  have hi := sum_congr rfl fun i (hi : i ∈ Icc 1 (n - 1)) => iterm_eq' hb h1 (hs i hi)
  have hj := sum_congr rfl fun j (_ : j ∈ range n) => jterm_eq' (j := j) h0 h1
  rw [sum_add_distrib, ← mul_sum, sum_cntB] at hi
  rw [sum_add_distrib, ← mul_sum, sum_half hk] at hj
  unfold Un
  rw [← hi, ← hj]; ring

/-- If the right-hand slope at `k` is negative, `U_n` takes a smaller value just right of `k`. -/
lemma exists_lt_left (hb : 0 < b) {k : ℕ} (hk : k < n)
    (h : b * halfUp k < (b + 2) * cntA n b k) :
    ∃ ε : K, 0 < ε ∧ ε ≤ 1 ∧ Un n b (k + ε) < Un n b k := by
  have hb2 : 0 < b + 2 := by linarith
  obtain ⟨ε, h0, h1, hε⟩ := exists_small ((Icc 1 (n - 1)).filter
    (fun i : ℕ => (b + 2) * k < 2 * (i : K))) (fun i => (2 * (i : K) - (b + 2) * k) / (b + 2))
    (fun i hi => div_pos (by linarith [(mem_filter.1 hi).2]) hb2)
  refine ⟨ε, h0, h1, ?_⟩
  rw [Un_eq_left hb hk (by linarith) (by linarith) fun i hi hi' => ?_]
  · nlinarith
  · have := (le_div_iff₀ hb2).1 (hε i (mem_filter.2 ⟨hi, hi'⟩))
    nlinarith

/-- If the left-hand slope at `k + 1` is positive, `U_n` takes a smaller value just left of it. -/
lemma exists_lt_right (hb : 0 < b) {k : ℕ} (hk : k < n)
    (h : (b + 2) * cntB n b k < b * halfUp k) :
    ∃ ε : K, 0 < ε ∧ ε ≤ 1 ∧ Un n b (k + 1 - ε) < Un n b ((k : K) + 1) := by
  have hb2 : 0 < b + 2 := by linarith
  obtain ⟨ε, h0, h1, hε⟩ := exists_small ((Icc 1 (n - 1)).filter
    (fun i : ℕ => 2 * (i : K) < (b + 2) * (k + 1)))
    (fun i => ((b + 2) * (k + 1) - 2 * (i : K)) / (b + 2))
    (fun i hi => div_pos (by linarith [(mem_filter.1 hi).2]) hb2)
  refine ⟨ε, h0, h1, ?_⟩
  rw [Un_eq_right hb hk (by linarith) (by linarith) fun i hi hi' => ?_]
  · nlinarith
  · have := (le_div_iff₀ hb2).1 (hε i (mem_filter.2 ⟨hi, hi'⟩))
    nlinarith

/-- **Theorem 3**, by slopes: the second player has an optimal strategy without randomisation if
and only if there is no `k < n` at which `U_n` is strictly decreasing just right of `k` and
strictly increasing just left of `k + 1`. -/
theorem theorem3_slopes (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure2 n b ↔ ¬ ∃ k : ℕ, k < n ∧ b * halfUp k < (b + 2) * cntA n b k ∧
      (b + 2) * cntB n b k < b * halfUp k := by
  rw [theorem3_min hb hn]
  constructor
  · rintro ⟨C, hC, hmin⟩ ⟨k, hk, h1, h2⟩
    have hkn : (k : K) + 1 ≤ n := by exact_mod_cast hk
    obtain ⟨ε, e0, e1, hε⟩ := exists_lt_left hb hk h1
    obtain ⟨δ, d0, d1, hδ⟩ := exists_lt_right hb hk h2
    have m1 := hmin.2 ⟨(k : K) + ε, ⟨by positivity, by linarith⟩, rfl⟩
    have m2 := hmin.2 ⟨(k : K) + 1 - δ,
      ⟨by linarith [(Nat.cast_nonneg k : (0 : K) ≤ k)], by linarith⟩, rfl⟩
    rcases Nat.lt_or_ge k C with h | h
    · have hC' : (k : K) + 1 ≤ C := by exact_mod_cast h
      have := Un_ge_right hb hk (C : K)
      nlinarith
    · have hC' : (C : K) ≤ k := by exact_mod_cast h
      have := Un_ge_left hb hk (C : K)
      nlinarith
  · intro hno
    by_contra hcon
    obtain ⟨C₀, -, ⟨⟨C₁, ⟨c0, c1⟩, hC₁⟩, hmin⟩⟩ := exists_isBreak_isLeast hb (n := n) (by omega)
    obtain ⟨k, θ, hk, t0, t1, rfl⟩ := exists_split (by omega : 1 ≤ n) c0 c1
    have hkn : (k : K) + 1 ≤ n := by exact_mod_cast hk
    have whole : ∀ C : ℕ, C ≤ n → Un n b C ≤ Un n b (k + θ) → False := fun C hC hle =>
      hcon ⟨C, hC, ⟨⟨C, ⟨by positivity, by exact_mod_cast hC⟩, rfl⟩,
        fun _ hy => hle.trans (hC₁ ▸ hmin hy)⟩⟩
    apply hno
    refine ⟨k, hk, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      have := Un_ge_left hb hk ((k : K) + θ)
      exact whole k hk.le (by nlinarith)
    · by_contra h
      rw [not_lt] at h
      have := Un_ge_right hb hk ((k : K) + θ)
      exact whole (k + 1) hk (by push_cast; nlinarith)

end part2

/-! ### The criterion by intervals -/

section part3

variable [FloorRing K] {n : ℕ} {b : K}

lemma ceil_half (k : ℕ) : ⌈(k : K) / 2⌉₊ = halfUp k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show halfUp (2 * j) = j by unfold halfUp; omega]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, Nat.ceil_natCast]
  · rw [show halfUp (2 * j + 1) = j + 1 by unfold halfUp; omega, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

lemma cntA_eq (hb : 0 < b) (k : ℕ) : cntA n b k = n - 1 - ⌊(b + 2) * k / 2⌋₊ := by
  have h0 : (0 : K) ≤ (b + 2) * k / 2 := by positivity
  have : (Icc 1 (n - 1)).filter (fun i : ℕ => (b + 2) * k < 2 * (i : K)) =
      Icc (⌊(b + 2) * k / 2⌋₊ + 1) (n - 1) := by
    ext i
    have e : (b + 2) * k < 2 * (i : K) ↔ ⌊(b + 2) * k / 2⌋₊ < i := by
      rw [Nat.floor_lt h0, div_lt_iff₀ two_pos, mul_comm (i : K)]
    simp only [mem_filter, mem_Icc, e]; omega
  rw [cntA, this, Nat.card_Icc]; omega

lemma cntB_eq (hb : 0 < b) (k : ℕ) : cntB n b k = n - ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ := by
  have hpos : 0 < ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ := Nat.lt_ceil.2 (by push_cast; positivity)
  have : (Icc 1 (n - 1)).filter (fun i : ℕ => (b + 2) * ((k : K) + 1) ≤ 2 * (i : K)) =
      Icc ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ (n - 1) := by
    ext i
    have e : (b + 2) * ((k : K) + 1) ≤ 2 * (i : K) ↔ ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ ≤ i := by
      rw [Nat.ceil_le, div_le_iff₀ two_pos, mul_comm (i : K)]
    simp only [mem_filter, mem_Icc, e]; omega
  rw [cntB, this, Nat.card_Icc]; omega

/-- The open interval `J_k` of Theorem 3. -/
def InJ (b : K) (k n : ℕ) : Prop :=
  (⌊(b + 2) * k / 2⌋₊ : K) + 1 + b * ⌈(k : K) / 2⌉₊ / (b + 2) < n ∧
    (n : K) < ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ + b * ⌈(k : K) / 2⌉₊ / (b + 2)

lemma slopes_iff (hb : 0 < b) (k : ℕ) :
    (k < n ∧ b * halfUp k < (b + 2) * cntA n b k ∧ (b + 2) * cntB n b k < b * halfUp k) ↔
      1 ≤ k ∧ InJ b k n := by
  have hb2 : 0 < b + 2 := by linarith
  set m := ⌊(b + 2) * k / 2⌋₊
  set M := ⌈(b + 2) * ((k : K) + 1) / 2⌉₊
  set T := halfUp k
  have hT : (0 : K) ≤ b * T := by positivity
  have hkm : k ≤ m := Nat.le_floor (by
    have : (0 : K) ≤ k := Nat.cast_nonneg k
    rw [le_div_iff₀ two_pos]; nlinarith)
  have hq : b * T / (b + 2) * (b + 2) = b * T := div_mul_cancel₀ _ hb2.ne'
  rw [cntA_eq hb, cntB_eq hb, InJ, ceil_half]
  constructor
  · rintro ⟨hk, h1, h2⟩
    have hmn : m + 1 < n := by
      by_contra h
      rw [show n - 1 - m = 0 by omega] at h1; simp at h1; linarith
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h1
    push_cast at h1
    have hT1 : 0 < b * T := by
      rcases le_total M n with h | h
      · rw [Nat.cast_sub h] at h2
        have : (M : K) ≤ n := by exact_mod_cast h
        nlinarith
      · rw [show n - M = 0 by omega] at h2; simpa using h2
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      have : T = 0 := by simp only [T, halfUp]; omega
      rw [this] at hT1; simp at hT1
    · nlinarith
    · rcases le_total M n with h | h
      · rw [Nat.cast_sub h] at h2
        nlinarith
      · have : (n : K) ≤ M := by exact_mod_cast h
        have : 0 < b * T / (b + 2) := div_pos hT1 hb2
        linarith
  · rintro ⟨hk, h1, h2⟩
    have hTpos : 1 ≤ T := by simp only [T, halfUp]; omega
    have hT1 : 0 < b * T := by
      have : (1 : K) ≤ T := by exact_mod_cast hTpos
      nlinarith
    have hmn : m + 1 < n := by
      have : 0 ≤ b * T / (b + 2) := by positivity
      exact_mod_cast (show ((m + 1 : ℕ) : K) < n by push_cast; linarith)
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    · rcases le_total M n with h | h
      · rw [Nat.cast_sub h]
        nlinarith
      · rw [show n - M = 0 by omega]; simpa using hT1

/-- **Theorem 3**: the second player has an optimal strategy without randomisation if and only if
there is no whole number `k ≥ 1` with
`⌊(b+2)k/2⌋ + 1 + b⌈k/2⌉/(b+2) < n < ⌈(b+2)(k+1)/2⌉ + b⌈k/2⌉/(b+2)`; the second player then
has one that calls with the `C` highest cards for a whole number `C` (`theorem3_min`). -/
theorem theorem3 (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure2 n b ↔ ¬ ∃ k : ℕ, 1 ≤ k ∧
      (⌊(b + 2) * k / 2⌋₊ : K) + 1 + b * ⌈(k : K) / 2⌉₊ / (b + 2) < n ∧
      (n : K) < ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ + b * ⌈(k : K) / 2⌉₊ / (b + 2) := by
  rw [theorem3_slopes hb hn]
  exact not_congr (exists_congr fun k => slopes_iff hb k)

/-- Every `n ≤ 2 + b/2` lies in no `J_k` (for every bet `b > 0`, not only whole ones). -/
theorem theorem3_small (hb : 0 < b) (hn : 2 ≤ n) (hs : (n : K) ≤ 2 + b / 2) :
    HasOptimalPure2 n b := by
  rw [theorem3 hb hn]
  rintro ⟨k, hk, h1, -⟩
  have hk' : (1 : K) ≤ k := by exact_mod_cast hk
  have e1 : n - 1 ≤ ⌊(b + 2) / 2⌋₊ := Nat.le_floor (by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  have e2 : ⌊(b + 2) / 2⌋₊ ≤ ⌊(b + 2) * k / 2⌋₊ := Nat.floor_mono (by
    apply div_le_div_of_nonneg_right _ zero_le_two; nlinarith)
  have : n ≤ ⌊(b + 2) * k / 2⌋₊ + 1 := by omega
  have : (n : K) ≤ ⌊(b + 2) * k / 2⌋₊ + 1 := by exact_mod_cast this
  have : 0 ≤ b * ⌈(k : K) / 2⌉₊ / (b + 2) := by positivity
  linarith

/-- For a whole-number bet, replacing `k` by `k + 2δt` moves both ends of `J_k` up by `L`. -/
lemma inJ_shift {B : ℕ} (k n : ℕ) :
    InJ (B : K) (k + 2 * dt B) (n + kappaPeriod B) ↔ InJ (B : K) k n := by
  have hb2 : (0 : K) < B + 2 := by positivity
  have hpt : ((B : K) + 2) * dp B = B * dt B := cast_dp_dt
  have e1 : ⌊((B : K) + 2) * ((k + 2 * dt B : ℕ) : K) / 2⌋₊ =
      ⌊((B : K) + 2) * k / 2⌋₊ + (B + 2) * dt B := by
    rw [← Nat.floor_add_natCast (by positivity)]; congr 1; push_cast; ring
  have e2 : ⌈((B : K) + 2) * (((k + 2 * dt B : ℕ) : K) + 1) / 2⌉₊ =
      ⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ + (B + 2) * dt B := by
    rw [← Nat.ceil_add_natCast (by positivity)]; congr 1; push_cast; ring
  have e3 : ((⌈((k + 2 * dt B : ℕ) : K) / 2⌉₊ : ℕ) : K) = ⌈(k : K) / 2⌉₊ + dt B := by
    rw [ceil_half, ceil_half, show halfUp (k + 2 * dt B) = halfUp k + dt B by unfold halfUp; omega]
    push_cast; ring
  have e4 : (B : K) * (⌈(k : K) / 2⌉₊ + dt B) / (B + 2) =
      B * ⌈(k : K) / 2⌉₊ / (B + 2) + dp B := by
    field_simp; linear_combination -hpt
  unfold InJ
  rw [e1, e2, e3, e4, kappaPeriod]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The upper end of `J_{k + 2δt}` is that of `J_k` plus `L`. -/
lemma upper_shift {B : ℕ} (k : ℕ) :
    (⌈((B : K) + 2) * (((k + 2 * dt B : ℕ) : K) + 1) / 2⌉₊ : K) +
        B * ⌈((k + 2 * dt B : ℕ) : K) / 2⌉₊ / (B + 2) =
      ⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ + B * ⌈(k : K) / 2⌉₊ / (B + 2) + kappaPeriod B := by
  have hb2 : (0 : K) < B + 2 := by positivity
  have hpt : ((B : K) + 2) * dp B = B * dt B := cast_dp_dt
  have e2 : ⌈((B : K) + 2) * (((k + 2 * dt B : ℕ) : K) + 1) / 2⌉₊ =
      ⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ + (B + 2) * dt B := by
    rw [← Nat.ceil_add_natCast (by positivity)]; congr 1; push_cast; ring
  have e3 : ((⌈((k + 2 * dt B : ℕ) : K) / 2⌉₊ : ℕ) : K) = ⌈(k : K) / 2⌉₊ + dt B := by
    rw [ceil_half, ceil_half, show halfUp (k + 2 * dt B) = halfUp k + dt B by unfold halfUp; omega]
    push_cast; ring
  have e4 : (B : K) * (⌈(k : K) / 2⌉₊ + dt B) / (B + 2) =
      B * ⌈(k : K) / 2⌉₊ / (B + 2) + dp B := by
    field_simp; linear_combination -hpt
  rw [e2, e3, e4, kappaPeriod]
  push_cast; ring

lemma upper_mono {B : ℕ} {k k' : ℕ} (h : k ≤ k') :
    (⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ : K) + B * ⌈(k : K) / 2⌉₊ / (B + 2) ≤
      ⌈((B : K) + 2) * ((k' : K) + 1) / 2⌉₊ + B * ⌈(k' : K) / 2⌉₊ / (B + 2) := by
  have hk : (k : K) ≤ k' := by exact_mod_cast h
  have c1 : ⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ ≤ ⌈((B : K) + 2) * ((k' : K) + 1) / 2⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) zero_le_two)
  have c2 : ⌈(k : K) / 2⌉₊ ≤ ⌈(k' : K) / 2⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hk zero_le_two)
  have c1' : (⌈((B : K) + 2) * ((k : K) + 1) / 2⌉₊ : K) ≤
      ⌈((B : K) + 2) * ((k' : K) + 1) / 2⌉₊ := by exact_mod_cast c1
  have c2' : (⌈(k : K) / 2⌉₊ : K) ≤ ⌈(k' : K) / 2⌉₊ := by exact_mod_cast c2
  have : (B : K) * ⌈(k : K) / 2⌉₊ / (B + 2) ≤ B * ⌈(k' : K) / 2⌉₊ / (B + 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c2' (by positivity)) (by positivity)
  linarith

/-- **Theorem 3**, periodicity: for a whole-number bet `b ≥ 1` and `n > 2 + b/2`, whether the
second player has an optimal strategy without randomisation depends only on `n` modulo
`L = (b+1)(b+4)/gcd(b,2)`. -/
theorem theorem3_periodic {B : ℕ} (hB : 1 ≤ B) (hn : 2 ≤ n) (hs : 2 + (B : K) / 2 < n) :
    HasOptimalPure2 (n + kappaPeriod B) (B : K) ↔ HasOptimalPure2 n (B : K) := by
  have hb : (0 : K) < B := by exact_mod_cast hB
  rw [theorem3 hb (by omega), theorem3 hb hn]
  refine not_congr ⟨?_, fun ⟨k, hk, h⟩ => ⟨k + 2 * dt B, by omega, (inJ_shift k n).2 h⟩⟩
  rintro ⟨k, hk, h⟩
  by_cases hk2 : 2 * dt B + 1 ≤ k
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 * dt B := ⟨k - 2 * dt B, by omega⟩
    exact ⟨k', by omega, (inJ_shift k' n).1 h⟩
  · exfalso
    have hup := upper_mono (K := K) (B := B) (show k ≤ 0 + 2 * dt B by omega)
    have hc : ⌈((B : K) + 2) * (((0 : ℕ) : K) + 1) / 2⌉₊ ≤ n := Nat.ceil_le.2 (by
      push_cast; linarith)
    have hc' : (⌈((B : K) + 2) * (((0 : ℕ) : K) + 1) / 2⌉₊ : K) ≤ n := by exact_mod_cast hc
    have key := upper_shift (K := K) (B := B) 0
    have hz : (⌈((0 : ℕ) : K) / 2⌉₊ : K) = 0 := by simp
    rw [hz, mul_zero, zero_div, add_zero] at key
    push_cast at h
    linarith [h.2]

end part3

end VonNeumann
