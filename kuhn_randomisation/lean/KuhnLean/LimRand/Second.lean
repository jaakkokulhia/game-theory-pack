import KuhnLean.LimRand.Integrality

/-!
# The second player: Theorems `thm:second`, `thm:p2`, `thm:known`(c) and `thm:immune`(b)

* `thm_second_a`: every optimal strategy of the second player bets after a check with card `d₁`
  with probability `φ` and with card `d₂` with probability `ψ` (Theorem 24(a) and Corollary 25
  of the earlier paper);
* `thm_second_b`: the second player has an optimal strategy with `k` outcomes if and only if `kμ`
  and `kν` are whole numbers, and `y_n` is then one;
* `thm_p2`: for the bet 1, `V₂(n;k) = V(n)` if and only if `6/gcd(n-1, 6)` divides `k`;
* `thm_known_c`: for the bet 1, the biases of a coin with which the second player can play
  optimally;
* `thm_immune_b`: for the bet 1, the second player has a coin strategy that is optimal for every
  bias in an interval of positive length if and only if `n ≡ 1 (mod 6)`.

The probabilities of `y_n` are `0`, `1`, `φ`, `ψ` and `χ`, the fractional part of `λ = μ + ν`
(`yn_call_mem`, `yn_bet_mem`).
-/

namespace LimRand.Second

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis KNGaps.KuhnWorthBets LimRand.Integrality

variable {n : ℕ} {β : ℝ}

/-! ## The decks of Theorem `thm:second` -/

/-- For the decks of Theorem `thm:second`: `β > 0`, `n ≥ 3`, `1 ≤ d₁ < d₂ ≤ n`, and `y_n` is
optimal. -/
lemma deck1_facts (h : Deck1 n β) :
    0 < β ∧ 3 ≤ n ∧ dc1 n β < dc2 n β ∧ dc2 n β ≤ n ∧ OptY n β (yn n β) := by
  rcases h with ⟨hβ, hn⟩ | ⟨rfl, hn⟩
  · have hn0 : n0 β ≤ (n : ℝ) := (le_max_left _ _).trans hn
    have h3 := (deck_opt (Or.inl ⟨hβ, hn0⟩)).1
    obtain ⟨-, -, -, -, -, hc⟩ := KNGaps.KuhnLemMasses.lemma_masses (n := n) hβ
    obtain ⟨-, -, -, h1, h2, -⟩ := hc hn0
    obtain ⟨-, e1, e2⟩ := dc_cast (n := n) hβ (by omega)
    have h12 : ((dc1 n β : ℕ) : ℝ) < dc2 n β := by rw [e1, e2]; linarith
    exact ⟨hβ, h3, by exact_mod_cast h12, Nat.sub_le _ _, yn_optY hβ hn0⟩
  · refine ⟨one_pos, hn, ?_, ?_, (KNGaps.KuhnAll1.opt_one (K := ℝ) hn).2⟩
    · rw [KNGaps.KuhnAll1.dc1_one (by omega), KNGaps.KuhnAll1.dc2_one (by omega)]; omega
    · rw [KNGaps.KuhnAll1.dc2_one (by omega)]; omega

/-! ## The probabilities of `y_n` -/

lemma ov_mem (a b : ℝ) (c : ℕ) (hc : (c : ℝ) ≤ b) :
    ov a b c ∈ ({0, 1, Int.fract (-a)} : Set ℝ) := by
  unfold ov
  rw [min_eq_left hc]
  rcases le_or_gt a ((c : ℝ) - 1) with h | h
  · rw [max_eq_left h]; right; left; norm_num
  · rw [max_eq_right h.le]
    rcases le_or_gt (c : ℝ) a with h' | h'
    · left; exact max_eq_left (by linarith)
    · right; right
      rw [max_eq_right (by linarith)]
      exact (Int.fract_eq_iff.2 ⟨by linarith, by linarith, -c, by push_cast; ring⟩).symm

lemma lam_eq (hβ : 0 < β) : lam n β = mu n β + nu n β := by
  have h1 : (1 + β) ≠ 0 := by positivity
  have h2 : (2 + β) ≠ 0 := by positivity
  unfold lam mu nu; field_simp; ring

/-- `y_n` calls with probability 0, 1 or `χ`. -/
lemma yn_call_mem (d : ℕ) (hd : d ≤ n) :
    (yn n β).call d ∈ ({0, 1, Int.fract (lam n β)} : Set ℝ) := by
  have h := ov_mem ((n : ℝ) - lam n β) n d (by exact_mod_cast hd)
  rwa [neg_sub, Int.fract_sub_natCast] at h

/-- `y_n` bets after a check with probability 0, 1, `φ` or `ψ`. -/
lemma yn_bet_mem (h : Deck1 n β) {d : ℕ} (hd : d ∈ Icc 1 n) :
    (yn n β).bet d ∈ ({0, 1, Int.fract (mu n β), Int.fract (nu n β)} : Set ℝ) := by
  obtain ⟨hβ, h3, h12, -, -⟩ := deck1_facts h
  rw [mem_Icc] at hd
  rw [KNGaps.KuhnAll1.yn_bet hβ (by omega) h12 hd.1 hd.2]
  split_ifs <;> simp

/-- `y_n` has probabilities in `S` if `S` contains 0, 1, `φ`, `ψ` and `χ`. -/
lemma behav2_yn (h : Deck1 n β) (S : Set ℝ) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hφ : Int.fract (mu n β) ∈ S) (hψ : Int.fract (nu n β) ∈ S)
    (hχ : Int.fract (lam n β) ∈ S) : Behav2 n S (yn n β) := by
  intro d hd
  constructor
  · rcases yn_call_mem (β := β) d (mem_Icc.1 hd).2 with e | e | e <;> rw [e] <;> assumption
  · rcases yn_bet_mem h hd with e | e | e | e <;> rw [e] <;> assumption

/-! ## Multiples of `1/k` -/

lemma fract_mem_grid {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (h : ∃ a : ℤ, (k : ℝ) * t = a) :
    Int.fract t ∈ grid k := by
  obtain ⟨a, ha⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (k : ℝ) * Int.fract t = ((a - k * ⌊t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; rw [mul_sub, ha]
  have h0 : (0 : ℝ) ≤ ((a - k * ⌊t⌋ : ℤ) : ℝ) := by
    rw [← hm]; exact mul_nonneg hk'.le (Int.fract_nonneg t)
  have h1 : ((a - k * ⌊t⌋ : ℤ) : ℝ) < k := by
    rw [← hm]; nlinarith [Int.fract_lt_one t]
  have h0' : (0 : ℤ) ≤ a - k * ⌊t⌋ := by exact_mod_cast h0
  have h1' : a - k * ⌊t⌋ < (k : ℤ) := by exact_mod_cast h1
  refine ⟨(a - k * ⌊t⌋).toNat, by omega, ?_⟩
  rw [eq_div_iff hk'.ne', mul_comm, hm]
  have : (((a - k * ⌊t⌋).toNat : ℤ) : ℝ) = ((a - k * ⌊t⌋ : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h0']
  rw [← this, Int.cast_natCast]

lemma whole_of_fract_mem_grid {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (h : Int.fract t ∈ grid k) :
    ∃ a : ℤ, (k : ℝ) * t = a := by
  obtain ⟨j, -, e⟩ := h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  refine ⟨k * ⌊t⌋ + j, ?_⟩
  rw [show (k : ℝ) * t = k * ⌊t⌋ + k * Int.fract t by rw [← mul_add, Int.floor_add_fract], e]
  push_cast
  field_simp

/-! ## Theorem `thm:second` -/

/-- **Theorem `thm:second`(a).** For `β > 0` and `n ≥ n₁(β)`, and for the bet 1 and `n ≥ 3`,
every optimal strategy of the second player bets after a check with card `d₁` with probability
`φ` and with card `d₂` with probability `ψ`; so the second player has an optimal strategy with
probabilities in `S` only if `φ` and `ψ` lie in `S`. -/
theorem thm_second_a : ThmSecondA := by
  intro n β h
  obtain ⟨hβ, h3, h12, h2n, -⟩ := deck1_facts h
  have hbet : ∀ y, OptY n β y → ∀ d, 1 ≤ d → d ≤ n → y.bet d = (yn n β).bet d := by
    rcases h with ⟨hβ, hn⟩ | ⟨rfl, hn⟩
    · intro y hy
      exact (((KNGaps.KuhnAllMain.thm_all_a hβ hn).1 y hy.1).1 hy).bet
    · intro y hy d hd1 hd
      exact (KNGaps.KuhnAllMain.cor_all1 hn).2.1 y hy d hd1 hd
  have hd1 : 1 ≤ dc1 n β := by unfold dc1; omega
  have e1 : (yn n β).bet (dc1 n β) = Int.fract (mu n β) := by
    rw [KNGaps.KuhnAll1.yn_bet hβ (by omega) h12 hd1 (by omega)]; simp
  have e2 : (yn n β).bet (dc2 n β) = Int.fract (nu n β) := by
    rw [KNGaps.KuhnAll1.yn_bet hβ (by omega) h12 (by omega) h2n]
    split_ifs <;> first | rfl | omega
  have main : ∀ y, OptY n β y →
      y.bet (dc1 n β) = Int.fract (mu n β) ∧ y.bet (dc2 n β) = Int.fract (nu n β) :=
    fun y hy => ⟨(hbet y hy _ hd1 (by omega)).trans e1, (hbet y hy _ (by omega) h2n).trans e2⟩
  refine ⟨main, fun S ⟨y, hS, hy⟩ => ?_⟩
  rw [← (main y hy).1, ← (main y hy).2]
  exact ⟨(hS _ (mem_Icc.2 ⟨hd1, by omega⟩)).2, (hS _ (mem_Icc.2 ⟨by omega, h2n⟩)).2⟩

/-- **Theorem `thm:second`(b).** For `β > 0` and `n ≥ n₁(β)`, and for the bet 1 and `n ≥ 3`, the
second player has an optimal strategy with `k` outcomes if and only if `kμ` and `kν` are whole
numbers, and `y_n` is then one. -/
theorem thm_second_b : ThmSecondB := by
  intro n β h k hk
  obtain ⟨hβ, -, -, -, hopt⟩ := deck1_facts h
  have suff : (∃ a : ℤ, (k : ℝ) * mu n β = a) → (∃ b : ℤ, (k : ℝ) * nu n β = b) →
      Behav2 n (grid k) (yn n β) ∧ OptY n β (yn n β) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨behav2_yn h _ (zero_mem_grid k) (one_mem_grid hk) (fract_mem_grid hk ⟨a, ha⟩)
      (fract_mem_grid hk ⟨b, hb⟩) (fract_mem_grid hk ⟨a + b, ?_⟩), hopt⟩
    rw [lam_eq hβ, mul_add, ha, hb]; push_cast; ring
  refine ⟨⟨?_, fun hab => ⟨_, suff hab.1 hab.2⟩⟩, suff⟩
  rintro ⟨y, hy, ho⟩
  obtain ⟨h1, h2⟩ := (thm_second_a n β h).2 (grid k) ⟨y, hy, ho⟩
  exact ⟨whole_of_fract_mem_grid hk h1, whole_of_fract_mem_grid hk h2⟩

/-! ## The bet 1 -/

lemma exists_int_div_iff (m q : ℕ) (hq : 0 < q) : (∃ a : ℤ, (m : ℝ) / q = a) ↔ q ∣ m := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨a, ha⟩
    rw [div_eq_iff hq'] at ha
    have : (m : ℤ) = a * q := by exact_mod_cast ha
    exact Int.natCast_dvd_natCast.1 ⟨a, by rw [this, mul_comm]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by push_cast; field_simp⟩

lemma k_mu_one (hn : 1 ≤ n) (k : ℕ) :
    (k : ℝ) * mu n (1 : ℝ) = ((k * (n - 1) : ℕ) : ℝ) / (6 : ℕ) := by
  unfold mu; rw [Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring

lemma k_nu_one (hn : 1 ≤ n) (k : ℕ) :
    (k : ℝ) * nu n (1 : ℝ) = ((k * (n - 1) : ℕ) : ℝ) / (2 : ℕ) := by
  unfold nu; rw [Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring

lemma p2cond_iff (hn : 1 ≤ n) (k : ℕ) :
    (6 ∣ k * (n - 1) ∧ 2 ∣ k * (n - 1)) ↔ P2cond n k := by
  have key := Nat.mul_mod k (n - 1) 6
  generalize k * (n - 1) = X at key ⊢
  unfold P2cond
  have hk : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  have hm : (n - 1) % 6 = 0 ∨ (n - 1) % 6 = 1 ∨ (n - 1) % 6 = 2 ∨ (n - 1) % 6 = 3 ∨
      (n - 1) % 6 = 4 ∨ (n - 1) % 6 = 5 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk <;>
    rcases hm with hm | hm | hm | hm | hm | hm <;>
    · rw [hk, hm] at key; norm_num at key; omega

/-- **Theorem `thm:p2`.** For the bet 1 and `n ≥ 3`, `V₂(n;k) = V(n)`, that is, the second player
has an optimal strategy with `k` outcomes, if and only if `6/gcd(n-1, 6)` divides `k`. -/
theorem thm_p2 : ThmP2 := by
  intro n k hn hk
  have hd : Deck1 n 1 := Or.inr ⟨rfl, hn⟩
  have e : (∃ y, Behav2 n (grid k) y ∧ OptY n 1 y) ↔ P2cond n k := by
    rw [(thm_second_b n 1 hd k hk).1, k_mu_one (by omega), k_nu_one (by omega),
      exists_int_div_iff _ _ (by norm_num), exists_int_div_iff _ _ (by norm_num)]
    exact p2cond_iff (by omega) k
  exact ⟨(V2k_eq_V_iff hk (Or.inr ⟨rfl, hn⟩)).trans e, e⟩

/-- For the bet 1, the fractional part `χ` of `λ`. -/
lemma fract_lam_one (n : ℕ) : Int.fract (lam n (1 : ℝ)) = (((2 * n + 1) % 3 : ℕ) : ℝ) / 3 := by
  rw [Int.fract_eq_iff]
  refine ⟨by positivity, ?_, (((2 * n + 1) / 3 : ℕ) : ℤ) - 1, ?_⟩
  · rw [div_lt_one (by norm_num)]
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  · have e := Nat.div_add_mod (2 * n + 1) 3
    have e' : (3 : ℝ) * ((2 * n + 1) / 3 : ℕ) + ((2 * n + 1) % 3 : ℕ) = 2 * n + 1 := by
      exact_mod_cast e
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    unfold lam
    linear_combination -e' / 3

/-- **Theorem `thm:known`(c).** For the bet 1 and `n ≥ 3`, the second player can play optimally
with a coin of bias `p` if and only if `n ≡ 1 (mod 6)`; or `n ≡ 4 (mod 6)` and `p = 1/2`; or
`n ≡ 3` or `5 (mod 6)` and `p ∈ {1/3, 2/3}`. -/
theorem thm_known_c : ThmKnownC := by
  intro n hn p hp0 hp1
  have hd : Deck1 n 1 := Or.inr ⟨rfl, hn⟩
  have hφ := KNGaps.KuhnAll1.fract_mu_one (K := ℝ) n
  have hψ := KNGaps.KuhnAll1.fract_nu_one (K := ℝ) n
  have hχ := fract_lam_one n
  have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  constructor
  · rintro ⟨y, hy, ho⟩
    obtain ⟨h1, h2⟩ := (thm_second_a n 1 hd).2 (coinSet p) ⟨y, hy, ho⟩
    rw [hφ] at h1
    rw [hψ] at h2
    simp only [coinSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h6 with h | h | h | h | h | h
    · rw [show (n + 5) % 6 = 5 by omega] at h1
      rw [show (n + 1) % 2 = 1 by omega] at h2
      push_cast at h1 h2
      exfalso
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> linarith
    · exact Or.inl h
    · rw [show (n + 5) % 6 = 1 by omega] at h1
      rw [show (n + 1) % 2 = 1 by omega] at h2
      push_cast at h1 h2
      exfalso
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> linarith
    · rw [show (n + 5) % 6 = 2 by omega] at h1
      right; right; refine ⟨Or.inl h, ?_⟩
      push_cast at h1
      rcases h1 with h1 | h1 | h1 | h1
      · linarith
      · left; linarith
      · right; linarith
      · linarith
    · rw [show (n + 5) % 6 = 3 by omega] at h1
      right; left; refine ⟨h, ?_⟩
      push_cast at h1
      rcases h1 with h1 | h1 | h1 | h1 <;> linarith
    · rw [show (n + 5) % 6 = 4 by omega] at h1
      right; right; refine ⟨Or.inr h, ?_⟩
      push_cast at h1
      rcases h1 with h1 | h1 | h1 | h1
      · linarith
      · right; linarith
      · left; linarith
      · linarith
  · intro hc
    have hmem : Int.fract (mu n (1 : ℝ)) ∈ coinSet p ∧ Int.fract (nu n (1 : ℝ)) ∈ coinSet p ∧
        Int.fract (lam n (1 : ℝ)) ∈ coinSet p := by
      rw [hφ, hψ, hχ]
      simp only [coinSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hc with h | ⟨h, rfl⟩ | ⟨h | h, hp | hp⟩
      · rw [show (n + 5) % 6 = 0 by omega, show (n + 1) % 2 = 0 by omega,
          show (2 * n + 1) % 3 = 0 by omega]
        norm_num
      · rw [show (n + 5) % 6 = 3 by omega, show (n + 1) % 2 = 1 by omega,
          show (2 * n + 1) % 3 = 0 by omega]
        norm_num
      all_goals subst hp
      · rw [show (n + 5) % 6 = 2 by omega, show (n + 1) % 2 = 0 by omega,
          show (2 * n + 1) % 3 = 1 by omega]
        norm_num
      · rw [show (n + 5) % 6 = 2 by omega, show (n + 1) % 2 = 0 by omega,
          show (2 * n + 1) % 3 = 1 by omega]
        norm_num
      · rw [show (n + 5) % 6 = 4 by omega, show (n + 1) % 2 = 0 by omega,
          show (2 * n + 1) % 3 = 2 by omega]
        norm_num
      · rw [show (n + 5) % 6 = 4 by omega, show (n + 1) % 2 = 0 by omega,
          show (2 * n + 1) % 3 = 2 by omega]
        norm_num
    exact ⟨yn n 1, behav2_yn hd _ (by simp [coinSet]) (by simp [coinSet]) hmem.1 hmem.2.1
      hmem.2.2, (KNGaps.KuhnAll1.opt_one (K := ℝ) hn).2⟩

/-! ## Coin strategies -/

/-- Optimality of the second player's strategy depends only on its values on the cards
`1, …, n`. -/
lemma optY_congr {y y' : Second ℝ}
    (h : ∀ d ∈ Icc 1 n, y.call d = y'.call d ∧ y.bet d = y'.bet d) (hy : OptY n β y') :
    OptY n β y := by
  refine ⟨fun d hd => ?_, fun x hx => ?_⟩
  · rw [(h d hd).1, (h d hd).2]; exact hy.1 d hd
  · rw [payoff_congr (x' := x) (y' := y') (fun c _ => ⟨rfl, rfl, rfl⟩) h]; exact hy.2 x hx

/-- **Theorem `thm:immune`(b).** For the bet 1 and `n ≥ 3`, the second player has a coin
strategy that is optimal for every bias in an interval of positive length if and only if
`n ≡ 1 (mod 6)`. -/
theorem thm_immune_b : ThmImmuneB := by
  intro n hn
  have hd : Deck1 n 1 := Or.inr ⟨rfl, hn⟩
  constructor
  · rintro ⟨y, a, b, ha, hab, hb, hopt⟩
    have hφ : ∀ p ∈ Set.Icc a b, (y.bet (dc1 n (1 : ℝ))).val p = Int.fract (mu n (1 : ℝ)) :=
      fun p hp => ((thm_second_a n 1 hd).1 _ (hopt p hp)).1
    have ea := hφ a ⟨le_rfl, hab.le⟩
    have eb := hφ b ⟨hab.le, le_rfl⟩
    have h0 : Int.fract (mu n (1 : ℝ)) = 0 := by
      cases hc : y.bet (dc1 n (1 : ℝ)) <;> simp only [hc, Coin.val] at ea eb
      · exact ea.symm
      · exact absurd ea.symm (Int.fract_lt_one _).ne
      · linarith
      · linarith
    exact (KNGaps.KuhnAll1.fract_mu_one_eq_zero n).1 h0
  · intro h1
    have hpure : Behav2 n {0, 1} (yn n (1 : ℝ)) := by
      refine behav2_yn hd _ (by simp) (by simp) ?_ ?_ ?_
      · left; exact (KNGaps.KuhnAll1.fract_mu_one_eq_zero n).2 h1
      · left; exact (KNGaps.KuhnAll1.fract_nu_one_eq_zero n).2 (by omega)
      · left; rw [fract_lam_one, show (2 * n + 1) % 3 = 0 by omega]; simp
    let y : CoinSecond :=
      ⟨fun d => if (yn n (1 : ℝ)).call d = 1 then .one else .zero,
        fun d => if (yn n (1 : ℝ)).bet d = 1 then .one else .zero⟩
    refine ⟨y, 0, 1, le_rfl, one_pos, le_rfl, fun p _ => optY_congr (fun d hd => ?_)
      (KNGaps.KuhnAll1.opt_one (K := ℝ) hn).2⟩
    obtain ⟨h1, h2⟩ := hpure d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [y, CoinSecond.play, Coin.val, h1, h2]

end LimRand.Second
