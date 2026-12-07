import KuhnLean.Kuhn.Bet1

/-!
# Kuhn poker with the bet 1: pure strategies, optimality and integrality

The tools for Theorems 5 and 6 and Corollary 2 of the paper.

* `IsPure1`, `IsPure2`: strategies without randomisation; `IsOpt1`, `IsOpt2`: optimal strategies,
  those that guarantee the value `N(n)/(n(n-1))` of Theorem 4 (`theorem4`).
* `bestX`, `bestY`: pure best replies, chosen card by card.
* `support_of_opt`: an optimal strategy of each player uses, against an optimal strategy of the
  other, only actions that are best card by card.
* `pure_int`: two strategies with whole-number probabilities give a whole number of chips over the
  deals; `mod18_of_pure1`, `mod18_of_pure2` (Lemma 6): a player has an optimal strategy without
  randomisation only if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`.
* `ind`, `lo_ind`, `hi_ind`: indicators of blocks of cards and their partial sums; `ov_nat`:
  the overlap of a card with a block whose ends are whole numbers.
-/

namespace Kuhn

open Finset

section general

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A strategy of the first player without randomisation. -/
def IsPure1 (n : ℕ) (x : First K) : Prop :=
  ∀ c ∈ Icc 1 n, (x.bet c = 0 ∨ x.bet c = 1) ∧ (x.call c = 0 ∨ x.call c = 1) ∧
    (x.fold c = 0 ∨ x.fold c = 1)

/-- A strategy of the second player without randomisation. -/
def IsPure2 (n : ℕ) (y : Second K) : Prop :=
  ∀ d ∈ Icc 1 n, (y.call d = 0 ∨ y.call d = 1) ∧ (y.bet d = 0 ∨ y.bet d = 1)

/-- An optimal strategy of the first player for the bet 1: it guarantees `N(n)` over the deals. -/
def IsOpt1 (n : ℕ) (x : First ℚ) : Prop :=
  IsFirst n x ∧ ∀ y, IsSecond n y → N1 n ≤ payoff n 1 x y

/-- An optimal strategy of the second player for the bet 1: it holds the first player to `N(n)`. -/
def IsOpt2 (n : ℕ) (y : Second ℚ) : Prop :=
  IsSecond n y ∧ ∀ x, IsFirst n x → payoff n 1 x y ≤ N1 n

section best

variable {n : ℕ} {β : K}

/-- A pure best reply of the first player: at each card, an action that maximises `W`. -/
def bestX (n : ℕ) (β : K) (y : Second K) : First K :=
  ⟨fun c => if WB n β y c = Mx n β y c then 1 else 0,
   fun c => if WB n β y c ≠ Mx n β y c ∧ WK n β y c = Mx n β y c then 1 else 0,
   fun c => if WB n β y c ≠ Mx n β y c ∧ WK n β y c ≠ Mx n β y c then 1 else 0⟩

lemma bestX_isFirst (y : Second K) : IsFirst n (bestX n β y) := by
  intro c _
  simp only [bestX]
  split_ifs <;> simp_all

lemma bestX_pure (y : Second K) : IsPure1 n (bestX n β y) := by
  intro c _
  simp only [bestX]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp

lemma bestX_support (y : Second K) : ∀ c ∈ Icc 1 n,
    (0 < (bestX n β y).bet c → Mx n β y c ≤ WB n β y c) ∧
    (0 < (bestX n β y).call c → Mx n β y c ≤ WK n β y c) ∧
    (0 < (bestX n β y).fold c → Mx n β y c ≤ WF n β y c) := by
  intro c _
  simp only [bestX]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs at h with h1
    · exact h1.symm.le
    · norm_num at h
  · split_ifs at h with h1
    · exact h1.2.symm.le
    · norm_num at h
  · split_ifs at h with h1
    · have e : Mx n β y c = max (WB n β y c) (max (WK n β y c) (WF n β y c)) := rfl
      rcases max_choice (WB n β y c) (max (WK n β y c) (WF n β y c)) with h2 | h2
      · exact absurd (e.trans h2).symm h1.1
      · rcases max_choice (WK n β y c) (WF n β y c) with h3 | h3
        · exact absurd ((e.trans h2).trans h3).symm h1.2
        · exact ((e.trans h2).trans h3).le
    · norm_num at h

lemma payoff_bestX (y : Second K) :
    payoff n β (bestX n β y) y = ∑ c ∈ Icc 1 n, Mx n β y c :=
  payoff_eq_Mx y (bestX_isFirst y) (bestX_support y)

/-- A pure best reply of the second player: she calls where `z < 0` and bets where `w < 0`. -/
def bestY (n : ℕ) (β : K) (x : First K) : Second K :=
  ⟨fun d => if zz n β x d < 0 then 1 else 0, fun d => if ww n β x d < 0 then 1 else 0⟩

lemma bestY_isSecond (x : First K) : IsSecond n (bestY n β x) := by
  intro d _
  simp only [bestY]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num

lemma bestY_pure (x : First K) : IsPure2 n (bestY n β x) := by
  intro d _
  simp only [bestY]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> simp

lemma payoff_bestY (x : First K) :
    payoff n β x (bestY n β x) = payoff n β x never + ∑ d ∈ Icc 1 n, Mn n β x d := by
  refine payoff_eq_Mn x (bestY_isSecond x) fun d _ => ?_
  simp only [bestY]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> split_ifs at h with h1 <;>
    first | exact h1.le | exact not_lt.1 h1 | norm_num at h

end best

/-- If `x` guarantees `v` and `y` holds the first player to `v`, they are best replies to each
other, card by card. -/
theorem support_of_value {n : ℕ} {β v : K} {x : First K} {y : Second K} (hx1 : IsFirst n x)
    (hy1 : IsSecond n y) (hx : ∀ y', IsSecond n y' → v ≤ payoff n β x y')
    (hy : ∀ x', IsFirst n x' → payoff n β x' y ≤ v) :
    (∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n β y c ≤ WB n β y c) ∧
      (0 < x.call c → Mx n β y c ≤ WK n β y c) ∧ (0 < x.fold c → Mx n β y c ≤ WF n β y c)) ∧
    (∀ d ∈ Icc 1 n, (0 < y.call d → zz n β x d ≤ 0) ∧ (y.call d < 1 → 0 ≤ zz n β x d) ∧
      (0 < y.bet d → ww n β x d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n β x d)) := by
  have hxy1 := hx y hy1
  have hxy2 := hy x hx1
  constructor
  · have h1 := hy _ (bestX_isFirst (n := n) (β := β) y)
    rw [payoff_bestX] at h1
    rw [payoff_eq_W] at hxy1
    set T : ℕ → K := fun c => x.bet c * (Mx n β y c - WB n β y c) +
      x.call c * (Mx n β y c - WK n β y c) + x.fold c * (Mx n β y c - WF n β y c) with hT
    have e1 : ∀ c ∈ Icc 1 n, WB n β y c ≤ Mx n β y c := fun c _ => le_max_left _ _
    have e2 : ∀ c ∈ Icc 1 n, WK n β y c ≤ Mx n β y c :=
      fun c _ => (le_max_left _ _).trans (le_max_right _ _)
    have e3 : ∀ c ∈ Icc 1 n, WF n β y c ≤ Mx n β y c :=
      fun c _ => (le_max_right _ _).trans (le_max_right _ _)
    have hT0 : ∀ c ∈ Icc 1 n, 0 ≤ T c := fun c hc => by
      obtain ⟨b1, b2, b3, -⟩ := hx1 c hc
      have := mul_nonneg b1 (sub_nonneg.2 (e1 c hc))
      have := mul_nonneg b2 (sub_nonneg.2 (e2 c hc))
      have := mul_nonneg b3 (sub_nonneg.2 (e3 c hc))
      simp only [hT]; linarith
    have hsum : ∑ c ∈ Icc 1 n, T c = ∑ c ∈ Icc 1 n, Mx n β y c - ∑ c ∈ Icc 1 n,
        (x.bet c * WB n β y c + x.call c * WK n β y c + x.fold c * WF n β y c) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨-, -, -, b4⟩ := hx1 c hc
      simp only [hT]
      linear_combination (Mx n β y c) * b4
    have hz := (sum_eq_zero_iff_of_nonneg hT0).1 (le_antisymm (by linarith) (sum_nonneg hT0))
    intro c hc
    obtain ⟨b1, b2, b3, -⟩ := hx1 c hc
    have t := hz c hc
    have p1 := mul_nonneg b1 (sub_nonneg.2 (e1 c hc))
    have p2 := mul_nonneg b2 (sub_nonneg.2 (e2 c hc))
    have p3 := mul_nonneg b3 (sub_nonneg.2 (e3 c hc))
    simp only [hT] at t
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : x.bet c * (Mx n β y c - WB n β y c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h.ne'
      · linarith
    · have : x.call c * (Mx n β y c - WK n β y c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h.ne'
      · linarith
    · have : x.fold c * (Mx n β y c - WF n β y c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h.ne'
      · linarith
  · have h1 := hx _ (bestY_isSecond (n := n) (β := β) x)
    rw [payoff_bestY] at h1
    rw [payoff_eq_zw] at hxy2
    have k1 : ∀ d ∈ Icc 1 n, min 0 (zz n β x d) ≤ y.call d * zz n β x d := fun d hd => by
      obtain ⟨h1, h2, -, -⟩ := hy1 d hd
      rcases le_total 0 (zz n β x d) with h | h
      · rw [min_eq_left h]; exact mul_nonneg h1 h
      · rw [min_eq_right h]; nlinarith
    have k2 : ∀ d ∈ Icc 1 n, min 0 (ww n β x d) ≤ y.bet d * ww n β x d := fun d hd => by
      obtain ⟨-, -, h3, h4⟩ := hy1 d hd
      rcases le_total 0 (ww n β x d) with h | h
      · rw [min_eq_left h]; exact mul_nonneg h3 h
      · rw [min_eq_right h]; nlinarith
    set T : ℕ → K := fun d => (y.call d * zz n β x d - min 0 (zz n β x d)) +
      (y.bet d * ww n β x d - min 0 (ww n β x d)) with hT
    have hT0 : ∀ d ∈ Icc 1 n, 0 ≤ T d := fun d hd => by
      have := k1 d hd; have := k2 d hd; simp only [hT]; linarith
    have hsum : ∑ d ∈ Icc 1 n, T d = ∑ d ∈ Icc 1 n, (y.call d * zz n β x d +
        y.bet d * ww n β x d) - ∑ d ∈ Icc 1 n, Mn n β x d := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [hT, Mn]; ring
    have hz := (sum_eq_zero_iff_of_nonneg hT0).1 (le_antisymm (by linarith) (sum_nonneg hT0))
    intro d hd
    obtain ⟨g1, g2, g3, g4⟩ := hy1 d hd
    have t := hz d hd
    have q1 := k1 d hd
    have q2 := k2 d hd
    simp only [hT] at t
    have u1 : y.call d * zz n β x d = min 0 (zz n β x d) := by linarith
    have u2 : y.bet d * ww n β x d = min 0 (ww n β x d) := by linarith
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_contra hc
      rw [not_le] at hc
      rw [min_eq_left hc.le] at u1
      exact (mul_pos h hc).ne' u1
    · by_contra hc
      rw [not_le] at hc
      rw [min_eq_right hc.le] at u1
      nlinarith
    · by_contra hc
      rw [not_le] at hc
      rw [min_eq_left hc.le] at u2
      exact (mul_pos h hc).ne' u2
    · by_contra hc
      rw [not_le] at hc
      rw [min_eq_right hc.le] at u2
      nlinarith

end general

/-- Optimal strategies are best replies to each other, card by card. -/
theorem support_of_opt {n : ℕ} {x : First ℚ} {y : Second ℚ} (hx : IsOpt1 n x) (hy : IsOpt2 n y) :
    (∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n 1 y c ≤ WB n 1 y c) ∧
      (0 < x.call c → Mx n 1 y c ≤ WK n 1 y c) ∧ (0 < x.fold c → Mx n 1 y c ≤ WF n 1 y c)) ∧
    (∀ d ∈ Icc 1 n, (0 < y.call d → zz n 1 x d ≤ 0) ∧ (y.call d < 1 → 0 ≤ zz n 1 x d) ∧
      (0 < y.bet d → ww n 1 x d ≤ 0) ∧ (y.bet d < 1 → 0 ≤ ww n 1 x d)) :=
  support_of_value hx.1 hy.1 hx.2 hy.2

/-- The whole numbers in `ℚ`. -/
def ZR : Subring ℚ := (Int.castRingHom ℚ).range

lemma mem_ZR {q : ℚ} : q ∈ ZR ↔ ∃ z : ℤ, (z : ℚ) = q := by
  simp [ZR, RingHom.mem_range]

lemma mem_ZR_of_01 {q : ℚ} (h : q = 0 ∨ q = 1) : q ∈ ZR := by
  rcases h with rfl | rfl
  · exact zero_mem _
  · exact one_mem _

/-- Two strategies with whole-number probabilities give a whole number of chips over the deals. -/
lemma pure_int {n : ℕ} {x : First ℚ} {y : Second ℚ} (hx : IsPure1 n x) (hy : IsPure2 n y) :
    payoff n 1 x y ∈ ZR := by
  unfold payoff
  refine sum_mem fun c hc => sum_mem fun d hd => ?_
  split_ifs
  · exact zero_mem _
  obtain ⟨b1, b2, b3⟩ := hx c hc
  obtain ⟨g1, g2⟩ := hy d hd
  have hb1 := mem_ZR_of_01 b1
  have hb2 := mem_ZR_of_01 b2
  have hb3 := mem_ZR_of_01 b3
  have hg1 := mem_ZR_of_01 g1
  have hg2 := mem_ZR_of_01 g2
  have hs : showdown c d ∈ ZR := by
    unfold showdown; split_ifs
    · exact one_mem _
    · exact neg_mem (one_mem _)
  unfold dealPayoff
  repeat' first | exact hs | exact hb1 | exact hb2 | exact hb3 | exact hg1 | exact hg2 |
    exact one_mem _ | apply add_mem | apply sub_mem | apply mul_mem

/-- If a player has an optimal strategy without randomisation, `N(n)` is a whole number. -/
lemma N1_int_of_pure2 {n : ℕ} (hn : 3 ≤ n) {y : Second ℚ} (hp : IsPure2 n y) (hy : IsOpt2 n y) :
    N1 n ∈ ZR := by
  obtain ⟨-, -, xo, hxo, hxo'⟩ := theorem4 (K := ℚ) hn
  have h1 := hy.2 _ (bestX_isFirst (n := n) (β := 1) y)
  have h2 := (hxo' y hy.1).trans (payoff_le_Mx (β := 1) y hxo)
  rw [← payoff_bestX] at h2
  rw [le_antisymm h2 h1]
  exact pure_int (bestX_pure y) hp

lemma N1_int_of_pure1 {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} (hp : IsPure1 n x) (hx : IsOpt1 n x) :
    N1 n ∈ ZR := by
  obtain ⟨hyn, hyn', -⟩ := theorem4 (K := ℚ) hn
  have h1 := hx.2 _ (bestY_isSecond (n := n) (β := 1) x)
  have h2 := (Mn_le_payoff (β := 1) x hyn).trans (hyn' x hx.1)
  rw [← payoff_bestY] at h2
  rw [le_antisymm h1 h2]
  exact pure_int hp (bestY_pure x)

/-- `18κ`. -/
def ek : ℕ → ℤ
  | 0 => 9
  | 1 => 2
  | 2 => 9
  | 3 => 6
  | 4 => 11
  | _ => 6

lemma kappa1_ek (m : ℕ) : 18 * (kappa1 m : ℚ) = ek m := by
  rcases m with _ | _ | _ | _ | _ | m <;> norm_num [kappa1, ek]

/-- `N(n)` is a whole number only if `n ≡ 1, 7, 11, 13` or `15 (mod 18)`. -/
lemma mod18_of_N1 {n : ℕ} (h : N1 n ∈ ZR) :
    n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15 := by
  obtain ⟨z, hz⟩ := mem_ZR.1 h
  have e : (18 * z + (n : ℤ) * (n + 1) : ℚ) = ek (n % 6) := by
    rw [hz, N1, ← kappa1_ek]; push_cast; ring
  have e' : 18 * z + (n : ℤ) * (n + 1) = ek (n % 6) := by exact_mod_cast e
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 18 ∧ n = 18 * q + r := ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod n 18).symm⟩
  have h6 : (18 * q + r) % 6 = r % 6 := by omega
  rw [h6] at e'
  have e2 : 18 * (z + 18 * (q : ℤ) ^ 2 + q * (2 * r + 1)) + (r : ℤ) * (r + 1) = ek (r % 6) := by
    rw [← e']; push_cast; ring
  generalize z + 18 * (q : ℤ) ^ 2 + q * (2 * r + 1) = w at e2
  have : (18 * q + r) % 18 = r := by omega
  rw [this]
  interval_cases r <;> norm_num [ek] at e2 ⊢ <;> omega

/-- Lemma 6 for the first player. -/
lemma mod18_of_pure1 {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} (hp : IsPure1 n x) (hx : IsOpt1 n x) :
    n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15 :=
  mod18_of_N1 (N1_int_of_pure1 hn hp hx)

/-- Lemma 6 for the second player. -/
lemma mod18_of_pure2 {n : ℕ} (hn : 3 ≤ n) {y : Second ℚ} (hp : IsPure2 n y) (hy : IsOpt2 n y) :
    n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15 :=
  mod18_of_N1 (N1_int_of_pure2 hn hp hy)

/-- The indicator of the block of cards `a+1, …, b`. -/
def ind (a b : ℕ) (c : ℕ) : ℚ := if a < c ∧ c ≤ b then 1 else 0

lemma lo_ind (a b d : ℕ) : lo (ind a b) d = ((min d (b + 1) - max 1 (a + 1) : ℕ) : ℚ) := by
  unfold lo ind
  rw [sum_boole]
  have : (Ico 1 d).filter (fun c => a < c ∧ c ≤ b) = Ico (max 1 (a + 1)) (min d (b + 1)) := by
    ext c; simp only [mem_filter, mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma hi_ind (n a b d : ℕ) : hi n (ind a b) d = ((min n b - max d a : ℕ) : ℚ) := by
  unfold hi ind
  rw [sum_boole]
  have : (Ioc d n).filter (fun c => a < c ∧ c ≤ b) = Ioc (max d a) (min n b) := by
    ext c; simp only [mem_filter, mem_Ioc]; omega
  rw [this, Nat.card_Ioc]

/-- The overlap of card `c` with a block whose ends are whole numbers. -/
lemma ov_nat (a b c : ℕ) : ov (a : ℚ) b c = ind a b c := by
  unfold ov ind
  split_ifs with h
  · have h1 : (a : ℚ) ≤ c - 1 := by
      have : a + 1 ≤ c := h.1
      have : ((a + 1 : ℕ) : ℚ) ≤ c := by exact_mod_cast this
      push_cast at this; linarith
    have h2 : (c : ℚ) ≤ b := by exact_mod_cast h.2
    rw [min_eq_left h2, max_eq_left h1]; norm_num
  · apply max_eq_left
    rcases not_and_or.1 h with h | h
    · have : (c : ℚ) ≤ a := by exact_mod_cast not_lt.1 h
      linarith [min_le_left (c : ℚ) b, le_max_right ((c : ℚ) - 1) a]
    · have : ((b + 1 : ℕ) : ℚ) ≤ c := by exact_mod_cast (show b + 1 ≤ c by omega)
      push_cast at this
      linarith [min_le_right (c : ℚ) b, le_max_left ((c : ℚ) - 1) a]

lemma ind_01 (a b c : ℕ) : ind a b c = 0 ∨ ind a b c = 1 := by
  unfold ind; split_ifs <;> simp

end Kuhn
