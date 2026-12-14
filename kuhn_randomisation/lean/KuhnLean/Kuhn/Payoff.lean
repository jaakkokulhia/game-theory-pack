import KuhnLean.Kuhn.Defs

/-!
# Lemma 1: the payoff card by card, and best replies

`lo f c = f⁻(c) = ∑_{d<c} f d` and `hi n f c = f⁺(c) = ∑_{c<d≤n} f d`.

(a) Against a strategy `y = (γ, η)` of the second player, the first player's winnings with card `c`,
summed over her cards, are `W_B(c)`, `W_K(c)`, `W_F(c)` if he bets, checks and calls, or checks and
folds; so `payoff x y = ∑_c (B(c) W_B(c) + K(c) W_K(c) + F(c) W_F(c))`.

(b) Against a strategy `x = (B, K, F)` of the first player, the second player with card `d`
changes his winnings by `z(d)` if she calls rather than folds, and by `w(d)` if she bets after a
check rather than checks; so `payoff x y = payoff x 0 + ∑_d (γ(d) z(d) + η(d) w(d))`.

From these, a strategy that uses only the best actions card by card is a best reply, and a pair
of such strategies is a saddle point.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `f⁻(c) = ∑_{1 ≤ d < c} f d`. -/
def lo (f : ℕ → K) (c : ℕ) : K := ∑ d ∈ Ico 1 c, f d

/-- `f⁺(c) = ∑_{c < d ≤ n} f d`. -/
def hi (n : ℕ) (f : ℕ → K) (c : ℕ) : K := ∑ d ∈ Ioc c n, f d

/-- `W_B(c) = (n-1) + βγ⁻(c) - (2+β)γ⁺(c)`. -/
def WB (n : ℕ) (β : K) (y : Second K) (c : ℕ) : K :=
  ((n : K) - 1) + β * lo y.call c - (2 + β) * hi n y.call c

/-- `W_K(c) = (2c-n-1) + β(η⁻(c) - η⁺(c))`. -/
def WK (n : ℕ) (β : K) (y : Second K) (c : ℕ) : K :=
  (2 * (c : K) - n - 1) + β * (lo y.bet c - hi n y.bet c)

/-- `W_F(c) = (2c-n-1) - 2η⁻(c)`. -/
def WF (n : ℕ) (_β : K) (y : Second K) (c : ℕ) : K :=
  (2 * (c : K) - n - 1) - 2 * lo y.bet c

/-- `z(d) = βB⁺(d) - (2+β)B⁻(d)`. -/
def zz (n : ℕ) (β : K) (x : First K) (d : ℕ) : K :=
  β * hi n x.bet d - (2 + β) * lo x.bet d

/-- `w(d) = β(K⁺(d) - K⁻(d)) - 2F⁺(d)`. -/
def ww (n : ℕ) (β : K) (x : First K) (d : ℕ) : K :=
  β * (hi n x.call d - lo x.call d) - 2 * hi n x.fold d

/-- The second player's strategy that never calls and never bets. -/
def never : Second K := ⟨fun _ => 0, fun _ => 0⟩

omit [IsStrictOrderedRing K] in
lemma sum_split (n c : ℕ) (hc : c ∈ Icc 1 n) (F G : ℕ → K) :
    ∑ d ∈ Icc 1 n, (if c = d then 0 else if d < c then F d else G d)
      = ∑ d ∈ Ico 1 c, F d + ∑ d ∈ Ioc c n, G d := by
  rw [mem_Icc] at hc
  have h : ∀ d ∈ Icc 1 n, (if c = d then 0 else if d < c then F d else G d)
      = (if d < c then F d else 0) + (if c < d then G d else 0) := by
    intro d _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 2 <;> ext d <;> simp only [mem_filter, mem_Icc, mem_Ico, mem_Ioc] <;> omega

omit [IsStrictOrderedRing K] in
lemma sum_split' (n d : ℕ) (hd : d ∈ Icc 1 n) (F G : ℕ → K) :
    ∑ c ∈ Icc 1 n, (if c = d then 0 else if d < c then F c else G c)
      = ∑ c ∈ Ioc d n, F c + ∑ c ∈ Ico 1 d, G c := by
  rw [mem_Icc] at hd
  have h : ∀ c ∈ Icc 1 n, (if c = d then 0 else if d < c then F c else G c)
      = (if d < c then F c else 0) + (if c < d then G c else 0) := by
    intro c _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 2 <;> ext c <;> simp only [mem_filter, mem_Icc, mem_Ico, mem_Ioc] <;> omega

omit [IsStrictOrderedRing K] in
/-- Lemma 1(a). -/
theorem payoff_eq_W (n : ℕ) (β : K) (x : First K) (y : Second K) :
    payoff n β x y = ∑ c ∈ Icc 1 n,
      (x.bet c * WB n β y c + x.call c * WK n β y c + x.fold c * WF n β y c) := by
  unfold payoff
  refine sum_congr rfl fun c hc => ?_
  have hc' := mem_Icc.1 hc
  have h : ∀ d ∈ Icc 1 n, (if c = d then 0 else dealPayoff β x y c d) =
      if c = d then 0 else if d < c then
        (x.bet c + x.call c + x.fold c) + x.bet c * β * y.call d +
          (β * x.call c - 2 * x.fold c) * y.bet d
      else (x.bet c - x.call c - x.fold c) - x.bet c * (2 + β) * y.call d -
          x.call c * β * y.bet d := by
    intro d _
    unfold dealPayoff showdown
    split_ifs <;> ring
  rw [sum_congr rfl h, sum_split n c hc]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ico, Nat.card_Ioc,
    nsmul_eq_mul]
  rw [Nat.cast_sub hc'.1, Nat.cast_sub hc'.2]
  unfold WB WK WF lo hi
  push_cast
  ring

omit [IsStrictOrderedRing K] in
/-- Lemma 1(b). -/
theorem payoff_eq_zw (n : ℕ) (β : K) (x : First K) (y : Second K) :
    payoff n β x y = payoff n β x never +
      ∑ d ∈ Icc 1 n, (y.call d * zz n β x d + y.bet d * ww n β x d) := by
  unfold payoff
  rw [sum_comm, sum_comm (f := fun c d => if c = d then 0 else dealPayoff β x never c d),
    ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h : ∀ c ∈ Icc 1 n, (if c = d then 0 else dealPayoff β x y c d) =
      (if c = d then 0 else dealPayoff β x never c d) +
      (if c = d then 0 else if d < c then
        y.call d * β * x.bet c + y.bet d * β * x.call c - y.bet d * 2 * x.fold c
      else - (y.call d * (2 + β) * x.bet c) - y.bet d * β * x.call c) := by
    intro c _
    unfold dealPayoff showdown never
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, sum_split' n d hd]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  unfold zz ww lo hi
  ring

section best

variable {n : ℕ} {β : K}

/-- The most the first player can win with card `c` against `y`. -/
def Mx (n : ℕ) (β : K) (y : Second K) (c : ℕ) : K :=
  max (WB n β y c) (max (WK n β y c) (WF n β y c))

/-- The least the second player can concede with card `d` against `x`, beyond `payoff x 0`. -/
def Mn (n : ℕ) (β : K) (x : First K) (d : ℕ) : K :=
  min 0 (zz n β x d) + min 0 (ww n β x d)

lemma payoff_le_Mx {x : First K} (y : Second K) (hx : IsFirst n x) :
    payoff n β x y ≤ ∑ c ∈ Icc 1 n, Mx n β y c := by
  rw [payoff_eq_W]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx c hc
  have e1 : WB n β y c ≤ Mx n β y c := le_max_left _ _
  have e2 : WK n β y c ≤ Mx n β y c := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : WF n β y c ≤ Mx n β y c := (le_max_right _ _).trans (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left e1 h1
  have := mul_le_mul_of_nonneg_left e2 h2
  have := mul_le_mul_of_nonneg_left e3 h3
  have e : Mx n β y c = (x.bet c + x.call c + x.fold c) * Mx n β y c := by rw [h4, one_mul]
  linarith

omit [IsStrictOrderedRing K] in
/-- A strategy that uses only actions that are best at their cards is a best reply. -/
lemma payoff_eq_Mx {x : First K} (y : Second K) (hx : IsFirst n x)
    (h : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β y c ≤ WB n β y c) ∧
      (0 < x.call c → Mx n β y c ≤ WK n β y c) ∧ (0 < x.fold c → Mx n β y c ≤ WF n β y c)) :
    payoff n β x y = ∑ c ∈ Icc 1 n, Mx n β y c := by
  rw [payoff_eq_W]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx c hc
  obtain ⟨g1, g2, g3⟩ := h c hc
  have e1 : WB n β y c ≤ Mx n β y c := le_max_left _ _
  have e2 : WK n β y c ≤ Mx n β y c := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : WF n β y c ≤ Mx n β y c := (le_max_right _ _).trans (le_max_right _ _)
  have k1 : x.bet c * WB n β y c = x.bet c * Mx n β y c := by
    rcases h1.lt_or_eq with h | h
    · rw [le_antisymm e1 (g1 h)]
    · rw [← h]; ring
  have k2 : x.call c * WK n β y c = x.call c * Mx n β y c := by
    rcases h2.lt_or_eq with h | h
    · rw [le_antisymm e2 (g2 h)]
    · rw [← h]; ring
  have k3 : x.fold c * WF n β y c = x.fold c * Mx n β y c := by
    rcases h3.lt_or_eq with h | h
    · rw [le_antisymm e3 (g3 h)]
    · rw [← h]; ring
  rw [k1, k2, k3, ← add_mul, ← add_mul, h4, one_mul]

lemma Mn_le_payoff (x : First K) {y : Second K} (hy : IsSecond n y) :
    payoff n β x never + ∑ d ∈ Icc 1 n, Mn n β x d ≤ payoff n β x y := by
  rw [payoff_eq_zw n β x y]
  gcongr with d hd
  obtain ⟨h1, h2, h3, h4⟩ := hy d hd
  have k1 : min 0 (zz n β x d) ≤ y.call d * zz n β x d := by
    rcases le_total 0 (zz n β x d) with h | h
    · rw [min_eq_left h]; exact mul_nonneg h1 h
    · rw [min_eq_right h]; nlinarith
  have k2 : min 0 (ww n β x d) ≤ y.bet d * ww n β x d := by
    rcases le_total 0 (ww n β x d) with h | h
    · rw [min_eq_left h]; exact mul_nonneg h3 h
    · rw [min_eq_right h]; nlinarith
  unfold Mn
  linarith

omit [IsStrictOrderedRing K] in
/-- A strategy of the second player that calls or bets only where that does not help the first
player, and folds or checks only where that does not help him, is a best reply. -/
lemma payoff_eq_Mn (x : First K) {y : Second K} (hy : IsSecond n y)
    (h : ∀ d ∈ Icc 1 n, (0 < y.call d → zz n β x d ≤ 0) ∧ (y.call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < y.bet d → ww n β x d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n β x d)) :
    payoff n β x y = payoff n β x never + ∑ d ∈ Icc 1 n, Mn n β x d := by
  rw [payoff_eq_zw n β x y]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hy d hd
  obtain ⟨g1, g2, g3, g4⟩ := h d hd
  have k1 : y.call d * zz n β x d = min 0 (zz n β x d) := by
    rcases lt_trichotomy (zz n β x d) 0 with h | h | h
    · rw [min_eq_right h.le, le_antisymm h2 (not_lt.1 fun h' => absurd (g2 h') (not_le.2 h)),
        one_mul]
    · rw [h]; simp
    · rw [min_eq_left h.le, le_antisymm (not_lt.1 fun h' => absurd (g1 h') (not_le.2 h)) h1,
        zero_mul]
  have k2 : y.bet d * ww n β x d = min 0 (ww n β x d) := by
    rcases lt_trichotomy (ww n β x d) 0 with h | h | h
    · rw [min_eq_right h.le, le_antisymm h4 (not_lt.1 fun h' => absurd (g4 h') (not_le.2 h)),
        one_mul]
    · rw [h]; simp
    · rw [min_eq_left h.le, le_antisymm (not_lt.1 fun h' => absurd (g3 h') (not_le.2 h)) h3,
        zero_mul]
  rw [k1, k2, Mn]

/-- Two strategies, each using only best actions card by card against the other, form a saddle
point of the payoff. -/
theorem saddle {x : First K} {y : Second K} (hx : IsFirst n x) (hy : IsSecond n y)
    (hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β y c ≤ WB n β y c) ∧
      (0 < x.call c → Mx n β y c ≤ WK n β y c) ∧ (0 < x.fold c → Mx n β y c ≤ WF n β y c))
    (hyx : ∀ d ∈ Icc 1 n, (0 < y.call d → zz n β x d ≤ 0) ∧ (y.call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < y.bet d → ww n β x d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n β x d)) :
    (∀ x', IsFirst n x' → payoff n β x' y ≤ payoff n β x y) ∧
    (∀ y', IsSecond n y' → payoff n β x y ≤ payoff n β x y') := by
  refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
  · rw [payoff_eq_Mx y hx hxy]; exact payoff_le_Mx y hx'
  · rw [payoff_eq_Mn x hy hyx]; exact Mn_le_payoff x hy'

end best

end Kuhn
