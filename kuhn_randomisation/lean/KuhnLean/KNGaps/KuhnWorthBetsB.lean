import KuhnLean.KNGaps.KuhnWorthBetsA

/-!
# Kuhn poker with any bet: Theorem `thm:worthbets`(b), the rounded strategy

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:worthbets`, proof of Theorem
`thm:worthbets`(b).

* `IsRounding n β y`: `y` is the strategy `y_n` with its probabilities rounded to the nearer of 0
  and 1, to either of them where the probability is 1/2 (for `n ≥ n₀(β)` only the probabilities at
  `d₀`, `d₁` and `d₂` can differ from 0 and 1: `IsRounding.call_eq`, `IsRounding.bet_eq`).
* `yr`: such a strategy (a probability of exactly 1/2 becomes 1).
* `WB_round`, `WK_round`, `WF_round`: the rounding changes `W_B` by at most `(2+β)/2`, `W_K` by at
  most `β` and `W_F` by at most 2, at every card.
* `round_cost`, `cert_b`: against a rounded strategy the first player wins at most
  `n(n-1)V(n) + max(2, β) n` over the deals, for every bet `β > 0` and every `n ≥ n₀(β)`.
-/

namespace KNGaps.KuhnWorthBets

open Kuhn Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `y` is a strategy without randomisation whose probabilities differ from those of `y_n` by at
most 1/2: `y_n` with its probabilities rounded to the nearer of 0 and 1. -/
structure IsRounding [FloorRing K] (n : ℕ) (β : K) (y : Second K) : Prop where
  isPure : IsPure2 n y
  call : ∀ d ∈ Icc 1 n, |y.call d - (yn n β).call d| ≤ 1 / 2
  bet : ∀ d ∈ Icc 1 n, |y.bet d - (yn n β).bet d| ≤ 1 / 2

/-- The strategy `y_n` with its probabilities rounded to the nearer of 0 and 1, 1/2 to 1. -/
def yr [FloorRing K] (n : ℕ) (β : K) : Second K where
  call d := if 1 / 2 ≤ (yn n β).call d then 1 else 0
  bet d := if 1 / 2 ≤ (yn n β).bet d then 1 else 0

/-- The nearer of 0 and 1. -/
lemma round_near {v : K} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |(if 1 / 2 ≤ v then 1 else 0) - v| ≤ 1 / 2 := by
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- A strategy without randomisation is a strategy. -/
lemma isSecond_of_pure {n : ℕ} {y : Second K} (hp : IsPure2 n y) : IsSecond n y := by
  intro d hd
  obtain ⟨h1, h2⟩ := hp d hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h1 with h | h <;> simp [h]
  · rcases h1 with h | h <;> simp [h]
  · rcases h2 with h | h <;> simp [h]
  · rcases h2 with h | h <;> simp [h]

/-- Two numbers of `{0, 1}` at a distance of at most 1/2 are equal. -/
lemma eq_of_near {a b : K} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : |a - b| ≤ 1 / 2) :
    a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (norm_num at h)

section sums

omit [IsStrictOrderedRing K] in
/-- The sum of a function that vanishes except at one number. -/
lemma sum_single_le {S : Finset ℕ} {e : ℕ → K} {a : ℕ} {b : K} (hb : 0 ≤ b)
    (h0 : ∀ d ∈ S, d ≠ a → e d = 0) (ha : a ∈ S → e a ≤ b) : ∑ d ∈ S, e d ≤ b := by
  by_cases h : a ∈ S
  · rw [sum_eq_single_of_mem a h h0]; exact ha h
  · rw [sum_eq_zero fun d hd => h0 d hd fun hda => h (hda ▸ hd)]; exact hb

/-- The sum of a function that vanishes except at two numbers. -/
lemma sum_double_le {S : Finset ℕ} {e : ℕ → K} {a a' : ℕ} {b b' : K} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (haa : a ≠ a') (h0 : ∀ d ∈ S, d ≠ a → d ≠ a' → e d = 0) (ha : a ∈ S → e a ≤ b)
    (ha' : a' ∈ S → e a' ≤ b') : ∑ d ∈ S, e d ≤ b + b' := by
  have e1 : ∑ d ∈ S, e d = ∑ d ∈ S, (if d = a then e d else 0) +
      ∑ d ∈ S, (if d = a then 0 else e d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [e1]
  refine add_le_add ?_ ?_
  · refine sum_single_le (a := a) hb (fun d _ hd => by simp [hd]) fun h => ?_
    simpa using ha h
  · refine sum_single_le (a := a') hb' (fun d hd hda => ?_) fun h => ?_
    · by_cases hc : d = a
      · simp [hc]
      · simpa [hc] using h0 d hd hc hda
    · simpa [haa.symm] using ha' h

/-- `|f⁻(c)| + |f⁺(c)| ≤ ∑ |f|`. -/
lemma abs_lo_add_abs_hi {n : ℕ} (f : ℕ → K) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |lo f c| + |hi n f c| ≤ ∑ d ∈ Icc 1 n, |f d| := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hc
  have hdis : Disjoint (Ico 1 c) (Ioc c n) := by
    rw [disjoint_left]; intro d hd hd'
    rw [mem_Ico] at hd; rw [mem_Ioc] at hd'; omega
  calc |lo f c| + |hi n f c| ≤ ∑ d ∈ Ico 1 c, |f d| + ∑ d ∈ Ioc c n, |f d| :=
        add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ = ∑ d ∈ Ico 1 c ∪ Ioc c n, |f d| := (sum_union hdis).symm
    _ ≤ ∑ d ∈ Icc 1 n, |f d| := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => abs_nonneg _
        intro d hd
        rw [mem_union, mem_Ico, mem_Ioc] at hd
        rw [mem_Icc]; omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_sub (f g : ℕ → K) (c : ℕ) : lo (fun d => f d - g d) c = lo f c - lo g c := by
  simp only [lo, sum_sub_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_sub (n : ℕ) (f g : ℕ → K) (c : ℕ) :
    hi n (fun d => f d - g d) c = hi n f c - hi n g c := by
  simp only [hi, sum_sub_distrib]

end sums

section rounding

variable [FloorRing K] {n : ℕ} {β : K}

/-- `yr` is a rounding of `y_n`. -/
lemma yr_isRounding (hβ : 0 < β) (hn : n0 β ≤ n) : IsRounding n β (yr n β) := by
  have hy := (yn_optY hβ hn).1
  refine ⟨fun d _ => ?_, fun d hd => ?_, fun d hd => ?_⟩
  · simp only [yr]
    constructor <;> split_ifs <;> simp
  · obtain ⟨h1, h2, -, -⟩ := hy d hd
    exact round_near h1 h2
  · obtain ⟨-, -, h1, h2⟩ := hy d hd
    exact round_near h1 h2

variable {y : Second K}

/-- The calling probability of `y_n` with a card other than `d₀ = n - ⌊λ⌋` is 0 or 1. -/
lemma yn_call_01 (hβ : 0 < β) (hn : n0 β ≤ n) {d : ℕ} (hdn : d ≤ n) (hd : d ≠ n - ⌊lam n β⌋₊) :
    (yn n β).call d = 0 ∨ (yn n β).call d = 1 := by
  have h := hyp_of_le hβ hn
  have hXL := h.hXL
  have g0 : 0 ≤ (yn n β).call d := ov_nonneg _ _ _
  have g1 : (yn n β).call d ≤ 1 := ov_le_one _ _ _
  rcases (by omega : d + ⌊lam n β⌋₊ < n ∨ n < d + ⌊lam n β⌋₊) with hc | hc
  · left
    refine le_antisymm (not_lt.1 fun hp => ?_) g0
    have := yS_call_pos h hp
    omega
  · right
    refine le_antisymm g1 (not_lt.1 fun hp => ?_)
    have := yS_call_lt h hdn hp
    omega

/-- The betting probability of `y_n` with a card other than `d₁ = ⌊μ⌋ + 1` and `d₂ = n - ⌊ν⌋` is
0 or 1. -/
lemma yn_bet_01 (hβ : 0 < β) (hn : n0 β ≤ n) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h1 : d ≠ ⌊mu n β⌋₊ + 1) (h2 : d ≠ n - ⌊nu n β⌋₊) :
    (yn n β).bet d = 0 ∨ (yn n β).bet d = 1 := by
  have h := hyp_of_le hβ hn
  have hXY := h.hXY
  rcases (by omega : d ≤ ⌊mu n β⌋₊ ∨ (⌊mu n β⌋₊ + 2 ≤ d ∧ d + ⌊nu n β⌋₊ + 1 ≤ n) ∨
    n < d + ⌊nu n β⌋₊) with hc | ⟨hc, hc'⟩ | hc
  · exact Or.inr (yS_bet_low h hd1 hc)
  · exact Or.inl (yS_bet_mid h hc hc')
  · exact Or.inr (yS_bet_top h hc hdn)

/-- The rounding changes the calling probability at `d₀` only. -/
lemma IsRounding.call_eq (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {d : ℕ}
    (hd : d ∈ Icc 1 n) (h : d ≠ n - ⌊lam n β⌋₊) : y.call d = (yn n β).call d :=
  eq_of_near (hy.isPure d hd).1 (yn_call_01 hβ hn (mem_Icc.1 hd).2 h) (hy.call d hd)

/-- The rounding changes the betting probabilities at `d₁` and `d₂` only. -/
lemma IsRounding.bet_eq (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {d : ℕ}
    (hd : d ∈ Icc 1 n) (h1 : d ≠ ⌊mu n β⌋₊ + 1) (h2 : d ≠ n - ⌊nu n β⌋₊) :
    y.bet d = (yn n β).bet d :=
  eq_of_near (hy.isPure d hd).2
    (yn_bet_01 hβ hn (mem_Icc.1 hd).1 (mem_Icc.1 hd).2 h1 h2) (hy.bet d hd)

/-- The changes of the calling probabilities add up to at most 1/2. -/
lemma sum_call (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) :
    ∑ d ∈ Icc 1 n, |y.call d - (yn n β).call d| ≤ 1 / 2 :=
  sum_single_le (a := n - ⌊lam n β⌋₊) (by norm_num)
    (fun d hd h => by rw [hy.call_eq hβ hn hd h, sub_self, abs_zero]) fun h => hy.call _ h

/-- The changes of the betting probabilities add up to at most 1. -/
lemma sum_bet (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) :
    ∑ d ∈ Icc 1 n, |y.bet d - (yn n β).bet d| ≤ 1 := by
  have hXY := (hyp_of_le hβ hn).hXY
  have := sum_double_le (S := Icc 1 n) (e := fun d => |y.bet d - (yn n β).bet d|)
    (a := ⌊mu n β⌋₊ + 1) (a' := n - ⌊nu n β⌋₊) (b := (1 : K) / 2) (b' := (1 : K) / 2)
    (by norm_num) (by norm_num) (by omega)
    (fun d hd h1 h2 => by rw [hy.bet_eq hβ hn hd h1 h2, sub_self, abs_zero])
    (fun h => hy.bet _ h) (fun h => hy.bet _ h)
  linarith

/-- The rounding changes `W_B` by at most `(2+β)/2`. -/
lemma WB_round (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WB n β y c - WB n β (yn n β) c| ≤ (2 + β) / 2 := by
  have hs := (abs_lo_add_abs_hi (fun d => y.call d - (yn n β).call d) hc).trans (sum_call hβ hn hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo y.call c - lo (yn n β).call c with ha
  set b := hi n y.call c - hi n (yn n β).call c with hb
  have e : WB n β y c - WB n β (yn n β) c = β * a - (2 + β) * b := by
    rw [ha, hb]; unfold WB; ring
  rw [e]
  calc |β * a - (2 + β) * b| ≤ |β * a| + |(2 + β) * b| := abs_sub _ _
    _ = β * |a| + (2 + β) * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (by linarith : (0 : K) < 2 + β)]
    _ ≤ (2 + β) * (|a| + |b|) := by linarith [abs_nonneg a]
    _ ≤ (2 + β) * (1 / 2) := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = (2 + β) / 2 := by ring

/-- The rounding changes `W_K` by at most `β`. -/
lemma WK_round (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WK n β y c - WK n β (yn n β) c| ≤ β := by
  have hs := (abs_lo_add_abs_hi (fun d => y.bet d - (yn n β).bet d) hc).trans (sum_bet hβ hn hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo y.bet c - lo (yn n β).bet c with ha
  set b := hi n y.bet c - hi n (yn n β).bet c with hb
  have e : WK n β y c - WK n β (yn n β) c = β * (a - b) := by
    rw [ha, hb]; unfold WK; ring
  rw [e, abs_mul, abs_of_pos hβ]
  calc β * |a - b| ≤ β * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hβ.le
    _ ≤ β * 1 := mul_le_mul_of_nonneg_left hs hβ.le
    _ = β := mul_one β

/-- The rounding changes `W_F` by at most 2. -/
lemma WF_round (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    |WF n β y c - WF n β (yn n β) c| ≤ 2 := by
  have hs := (abs_lo_add_abs_hi (fun d => y.bet d - (yn n β).bet d) hc).trans (sum_bet hβ hn hy)
  rw [lo_sub, hi_sub] at hs
  set a := lo y.bet c - lo (yn n β).bet c with ha
  have e : WF n β y c - WF n β (yn n β) c = -(2 * a) := by
    rw [ha]; unfold WF; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : K) < 2)]
  linarith [abs_nonneg (hi n y.bet c - hi n (yn n β).bet c)]

/-- The rounding raises the largest of `W_B`, `W_K` and `W_F` by at most `max(2, β)`. -/
lemma Mx_round (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {c : ℕ} (hc : c ∈ Icc 1 n) :
    Mx n β y c ≤ Mx n β (yn n β) c + max 2 β := by
  have h1 := (abs_le.1 (WB_round hβ hn hy hc)).2
  have h2 := (abs_le.1 (WK_round hβ hn hy hc)).2
  have h3 := (abs_le.1 (WF_round hβ hn hy hc)).2
  have m2 : (2 : K) ≤ max 2 β := le_max_left _ _
  have mβ : β ≤ max 2 β := le_max_right _ _
  have k1 : WB n β (yn n β) c ≤ Mx n β (yn n β) c := le_max_left _ _
  have k2 : WK n β (yn n β) c ≤ Mx n β (yn n β) c := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : WF n β (yn n β) c ≤ Mx n β (yn n β) c := (le_max_right _ _).trans (le_max_right _ _)
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

/-- For every bet `β > 0` and every `n ≥ n₀(β)`, every strategy of the first player wins at most
`n(n-1)V(n) + max(2, β) n` over the `n(n-1)` deals against `y_n` with its probabilities rounded to
the nearer of 0 and 1. -/
theorem round_cost (hβ : 0 < β) (hn : n0 β ≤ n) (hy : IsRounding n β y) {x : First K}
    (hx : IsFirst n x) : payoff n β x y ≤ valueSum n β + max 2 β * n := by
  refine (payoff_le_Mx y hx).trans ?_
  calc ∑ c ∈ Icc 1 n, Mx n β y c ≤ ∑ c ∈ Icc 1 n, (Mx n β (yn n β) c + max 2 β) :=
        sum_le_sum fun c hc => Mx_round hβ hn hy hc
    _ = valueSum n β + max 2 β * n := by
        rw [sum_add_distrib, sum_Mx_opt hβ hn (yn_optY hβ hn), sum_const, Nat.card_Icc,
          nsmul_eq_mul, Nat.add_sub_cancel]
        ring

/-- **Theorem `thm:worthbets`(b), as a certificate.** For every bet `β > 0` and every `n ≥ n₀(β)`
the second player has a strategy without randomisation against which every strategy of the first
player wins at most `n(n-1)V(n) + max(2, β) n` over the `n(n-1)` deals. -/
theorem cert_b (hβ : 0 < β) (hn : n0 β ≤ n) :
    ∃ y : Second K, IsSecond n y ∧ IsPure2 n y ∧
      ∀ x, IsFirst n x → payoff n β x y ≤ valueSum n β + max 2 β * n := by
  have hr := yr_isRounding hβ hn
  exact ⟨yr n β, isSecond_of_pure hr.isPure, hr.isPure, fun x hx => round_cost hβ hn hr hx⟩

end rounding

end KNGaps.KuhnWorthBets
