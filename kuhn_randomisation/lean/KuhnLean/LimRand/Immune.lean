import KuhnLean.LimRand.Families

/-!
# Coins of unknown bias (Theorem `thm:immune`, parts (a) and (c))

For the bet 1:
* `thm_immune_a : ThmImmuneA`: the first player has a coin strategy that is optimal for every bias
  in an interval of positive length if and only if `N(n)` is a whole number, that is,
  `n ≡ 1, 7, 11, 13, 15 (mod 18)`; for `n ≡ 7, 15`, `n ≠ 7`, the coin strategy `xuCoin n` is optimal
  for every `p ∈ [1/4, 3/4]` and `R(n;1/4) = V(n)`; for `n = 7` it is optimal for every
  `p ∈ [1/3, 3/4]`; for `n ≡ 15`, no coin strategy is optimal on `[1/2 - ε, 1/2 + ε]` with
  `ε > 1/4`.
* `thm_immune_c : ThmFirstA → ThmImmuneC`: for even `n` a coin strategy is optimal for at most one
  bias, and for `n ≡ 3, 5, 9, 17 (mod 18)` for finitely many. Theorem `thm:first`(a) enters as the
  hypothesis `ThmFirstA` (it is proved in another file); only even `n` uses it.

The first statement of (a) avoids piecewise arguments: if `x_p` is optimal for infinitely many
`p`, the best replies of the second player without randomisation, of which there are finitely many
on the cards `1, …, n`, give one reply `y` with `payoff(x_p, y) = N(n)` for infinitely many `p`.
That payoff is a polynomial in `p` (`payPoly`), so it is constant, and its value at `p = 0` is the
payoff of two strategies without randomisation, a whole number (`N1_int_of_infinite`).
-/

namespace LimRand.Immune

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis KNGaps.KuhnWorthBets Polynomial

/-! ## Coin strategies -/

lemma val_mem (k : Coin) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ k.val p ∧ k.val p ≤ 1 := by
  cases k <;> simp only [Coin.val] <;> constructor <;> linarith

/-- At a bias `p ∈ [0, 1]` a coin strategy plays a strategy. -/
lemma play_isFirst (n : ℕ) (x : CoinFirst) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsFirst n (x.play p) := by
  intro c _
  obtain ⟨a0, a1⟩ := val_mem (x.bet c) h0 h1
  obtain ⟨b0, b1⟩ := val_mem (x.call c) h0 h1
  simp only [CoinFirst.play]
  refine ⟨a0, mul_nonneg (by linarith) b0, mul_nonneg (by linarith) (by linarith), by ring⟩

/-- The constant and the coefficient of `p` in the probability of a decision taken with a coin. -/
def cA : Coin → ℤ
  | .zero => 0
  | .one => 1
  | .heads => 0
  | .tails => 1

def cB : Coin → ℤ
  | .zero => 0
  | .one => 0
  | .heads => 1
  | .tails => -1

lemma val_lin (k : Coin) (p : ℝ) : k.val p = (cA k : ℝ) + (cB k : ℝ) * p := by
  cases k <;> simp [Coin.val, cA, cB]
  ring

/-- A sum of probabilities of decisions taken with a coin is `a + αp` with whole `a` and `α`. -/
lemma sum_val_lin (s : Finset ℕ) (f : ℕ → Coin) :
    ∃ a b : ℤ, ∀ p : ℝ, ∑ c ∈ s, (f c).val p = (a : ℝ) + (b : ℝ) * p :=
  ⟨∑ c ∈ s, cA (f c), ∑ c ∈ s, cB (f c), fun p => by
    simp only [val_lin, sum_add_distrib]; push_cast; rw [sum_mul]⟩

/-! ## The payoff of a coin strategy is a polynomial in the bias -/

/-- The probability of a decision taken with a coin, as a polynomial in the bias. -/
noncomputable def cpoly : Coin → ℝ[X]
  | .zero => 0
  | .one => 1
  | .heads => X
  | .tails => 1 - X

lemma eval_cpoly (k : Coin) (p : ℝ) : (cpoly k).eval p = k.val p := by
  cases k <;> simp [cpoly, Coin.val]

/-- The payoff of the coin strategy `x` against `y`, as a polynomial in the bias. -/
noncomputable def payPoly (n : ℕ) (x : CoinFirst) (y : Second ℝ) : ℝ[X] :=
  ∑ c ∈ Icc 1 n, (C (WB n 1 y c) * cpoly (x.bet c) +
    C (WK n 1 y c) * ((1 - cpoly (x.bet c)) * cpoly (x.call c)) +
    C (WF n 1 y c) * ((1 - cpoly (x.bet c)) * (1 - cpoly (x.call c))))

lemma eval_payPoly (n : ℕ) (x : CoinFirst) (y : Second ℝ) (p : ℝ) :
    (payPoly n x y).eval p = payoff n 1 (x.play p) y := by
  rw [payoff_eq_W, payPoly, eval_finsetSum]
  refine sum_congr rfl fun c _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_cpoly, CoinFirst.play]
  ring

/-! ## Whole payoffs -/

/-- The whole numbers in `ℝ`, as a subring. -/
def Zr : Subring ℝ := (Int.castRingHom ℝ).range

lemma int_mem (z : ℤ) : (z : ℝ) ∈ Zr := ⟨z, rfl⟩

lemma mem_Zr {r : ℝ} (h : r ∈ Zr) : ∃ z : ℤ, r = z := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.symm⟩

/-- Two strategies with whole probabilities give a whole payoff (for the bet 1). -/
lemma payoff_mem {n : ℕ} {x : First ℝ} {y : Second ℝ}
    (hx : ∀ c, x.bet c ∈ Zr ∧ x.call c ∈ Zr ∧ x.fold c ∈ Zr)
    (hy : ∀ d, y.call d ∈ Zr ∧ y.bet d ∈ Zr) : payoff n 1 x y ∈ Zr := by
  refine Subring.sum_mem _ fun c _ => Subring.sum_mem _ fun d _ => ?_
  split_ifs
  · exact Subring.zero_mem _
  · have hs : (showdown c d : ℝ) ∈ Zr := by
      unfold showdown; split_ifs
      · exact Subring.one_mem _
      · exact Subring.neg_mem _ (Subring.one_mem _)
    have h2 : (1 + 1 : ℝ) ∈ Zr := Subring.add_mem _ (Subring.one_mem _) (Subring.one_mem _)
    obtain ⟨b, k, f⟩ := hx c
    obtain ⟨g, e⟩ := hy d
    unfold dealPayoff
    have h1 := Subring.one_mem Zr
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.mul_mem _ b ?_)
      (Subring.mul_mem _ k ?_)) (Subring.mul_mem _ f ?_)
    · exact Subring.add_mem _ (Subring.mul_mem _ g (Subring.mul_mem _ h2 hs))
        (Subring.sub_mem _ h1 g)
    · exact Subring.add_mem _ (Subring.mul_mem _ (Subring.sub_mem _ h1 e) hs)
        (Subring.mul_mem _ e (Subring.mul_mem _ h2 hs))
    · exact Subring.sub_mem _ (Subring.mul_mem _ (Subring.sub_mem _ h1 e) hs) e

/-! ## Optimal for infinitely many biases -/

/-- The pure strategy of the second player with the pattern `s` on the cards `0, …, n`: card `d`
calls if `(s d).1` and bets after a check if `(s d).2`. -/
noncomputable def yOf (n : ℕ) (s : Fin (n + 1) → Bool × Bool) : Second ℝ :=
  ⟨fun d => if h : d < n + 1 then (if (s ⟨d, h⟩).1 then 1 else 0) else 0,
    fun d => if h : d < n + 1 then (if (s ⟨d, h⟩).2 then 1 else 0) else 0⟩

/-- The pattern of the best reply `bestY` to `x` on the cards `0, …, n`. -/
noncomputable def pattern (n : ℕ) (x : First ℝ) : Fin (n + 1) → Bool × Bool :=
  fun d => (decide (zz n 1 x d < 0), decide (ww n 1 x d < 0))

lemma payoff_yOf_pattern (n : ℕ) (x x' : First ℝ) :
    payoff n 1 x' (yOf n (pattern n x)) = payoff n 1 x' (bestY n 1 x) := by
  refine payoff_congr (fun c _ => ⟨rfl, rfl, rfl⟩) fun d hd => ?_
  have hd' : d < n + 1 := by have := (mem_Icc.1 hd).2; omega
  simp only [yOf, pattern, bestY, hd', ↓reduceDIte]
  constructor <;> split_ifs <;> simp_all

/-- If a coin strategy is optimal for infinitely many biases, then `N(n)` is a whole number. -/
theorem N1_int_of_infinite {n : ℕ} (hn : 3 ≤ n) (x : CoinFirst)
    (hinf : {p : ℝ | OptX n 1 (x.play p)}.Infinite) : ∃ z : ℤ, (N1 n : ℝ) = z := by
  set S := {p : ℝ | OptX n 1 (x.play p)} with hS
  -- at every optimal bias, the best reply holds the first player to `N(n)`
  have hbest : ∀ p ∈ S, payoff n 1 (x.play p) (bestY n 1 (x.play p)) = N1 n := by
    intro p hp
    have h4 := (theorem4 (K := ℝ) hn).2.1 _ hp.1
    have hy := Mn_le_payoff (β := (1 : ℝ)) (x.play p) (yn_isSecond (n := n) one_pos (by omega))
    have hle := hp.2 _ (bestY_isSecond (β := (1 : ℝ)) (x.play p))
    rw [valueSum_one (by omega)] at hle
    rw [payoff_bestY] at hle ⊢
    linarith
  -- one pattern serves infinitely many biases
  obtain ⟨s, hs⟩ : ∃ s : Fin (n + 1) → Bool × Bool,
      {p | p ∈ S ∧ pattern n (x.play p) = s}.Infinite := by
    by_contra hcon
    simp only [not_exists, Set.not_infinite] at hcon
    refine hinf (Set.Finite.subset (Set.finite_iUnion fun s => (hcon s)) fun p hp => ?_)
    exact Set.mem_iUnion.2 ⟨pattern n (x.play p), hp, rfl⟩
  -- so the polynomial `payoff(x_p, y) - N(n)` vanishes
  have hzero : payPoly n x (yOf n s) - C (N1 n : ℝ) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hs.mono fun p hp => ?_)
    obtain ⟨hpS, hps⟩ := hp
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_C, eval_payPoly]
    rw [← hps, payoff_yOf_pattern, hbest p hpS, sub_self]
  have h0 := congrArg (eval 0) hzero
  simp only [eval_sub, eval_C, eval_payPoly, eval_zero] at h0
  refine mem_Zr ((sub_eq_zero.1 h0) ▸ payoff_mem (fun c => ?_) (fun d => ?_))
  · have hv : ∀ k : Coin, k.val (0 : ℝ) ∈ Zr := fun k => by
      rw [val_lin, mul_zero, add_zero]; exact int_mem _
    simp only [CoinFirst.play]
    have h1 := Subring.one_mem Zr
    exact ⟨hv _, Subring.mul_mem _ (Subring.sub_mem _ h1 (hv _)) (hv _),
      Subring.mul_mem _ (Subring.sub_mem _ h1 (hv _)) (Subring.sub_mem _ h1 (hv _))⟩
  · simp only [yOf]
    constructor <;> split_ifs <;> first | exact Subring.one_mem _ | exact Subring.zero_mem _

/-! ## Strategies with rational probabilities -/

/-- A strategy of the first player with rational probabilities, read with real ones. -/
def castF (x : First ℚ) : First ℝ := ⟨fun c => x.bet c, fun c => x.call c, fun c => x.fold c⟩

lemma payoff_castF (n : ℕ) (x : First ℚ) :
    payoff n 1 (castF x) never = ((payoff n 1 x never : ℚ) : ℝ) := by
  simp only [payoff, dealPayoff, showdown, never, castF]
  push_cast
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  split_ifs <;> push_cast <;> ring

lemma Mn_castF (n : ℕ) (x : First ℚ) (d : ℕ) :
    Mn n 1 (castF x) d = ((Mn n 1 x d : ℚ) : ℝ) := by
  simp only [Mn, zz, ww, hi, lo, castF]
  push_cast
  ring_nf

lemma N1_cast (n : ℕ) : ((N1 n : ℚ) : ℝ) = N1 n := by
  have hk : ((kappa1 (n % 6) : ℚ) : ℝ) = kappa1 (n % 6) := by
    have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases (n % 6) <;> norm_num [kappa1]
  simp only [N1]
  push_cast
  rw [hk]

/-- A strategy without randomisation that is optimal among the strategies with rational
probabilities gives a coin strategy (which never uses the coin) that is optimal at every bias. -/
theorem coin_of_pure {n : ℕ} (hn : 1 ≤ n) {xq : First ℚ} (hp : IsPure1 n xq)
    (ho : IsOpt1 n xq) :
    ∃ x : CoinFirst, ∀ p : ℝ, OptX n 1 (x.play p) := by
  refine ⟨⟨fun c => if xq.bet c = 1 then .one else .zero,
    fun c => if xq.call c = 1 then .one else .zero⟩, fun p => ?_⟩
  set x : CoinFirst := ⟨fun c => if xq.bet c = 1 then .one else .zero,
    fun c => if xq.call c = 1 then .one else .zero⟩ with hxdef
  have hag : ∀ c ∈ Icc 1 n, (x.play p).bet c = (castF xq).bet c ∧
      (x.play p).call c = (castF xq).call c ∧ (x.play p).fold c = (castF xq).fold c := by
    intro c hc
    obtain ⟨b0, k0, f0, hs⟩ := ho.1 c hc
    obtain ⟨hb, hk, -⟩ := hp c hc
    simp only [CoinFirst.play, castF, hxdef]
    rcases hb with hb | hb
    · rcases hk with hk | hk
      · have hf : xq.fold c = 1 := by linarith
        simp [hb, hk, hf, Coin.val]
      · have hf : xq.fold c = 0 := by linarith
        simp [hb, hk, hf, Coin.val]
    · have hk' : xq.call c = 0 := by linarith
      have hf : xq.fold c = 0 := by linarith
      simp [hb, hk', hf, Coin.val]
  have hpay : ∀ y, payoff n 1 (x.play p) y = payoff n 1 (castF xq) y := fun y =>
    payoff_congr hag fun d _ => ⟨rfl, rfl⟩
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hag c hc
    obtain ⟨b0, k0, f0, hs⟩ := ho.1 c hc
    rw [e1, e2, e3]
    simp only [castF]
    exact ⟨by exact_mod_cast b0, by exact_mod_cast k0, by exact_mod_cast f0, by exact_mod_cast hs⟩
  · rw [hpay, valueSum_one hn]
    refine le_trans ?_ (Mn_le_payoff (castF xq) hy)
    have h1 := ho.2 _ (bestY_isSecond (β := (1 : ℚ)) xq)
    rw [payoff_bestY] at h1
    rw [payoff_castF, ← N1_cast]
    simp only [Mn_castF]
    rw [← Rat.cast_sum, ← Rat.cast_add]
    exact_mod_cast h1

/-! ## `N(n)` whole -/

lemma N1_int_iff (n : ℕ) : (∃ z : ℤ, (N1 n : ℝ) = z) ↔
    n % 18 = 1 ∨ n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 13 ∨ n % 18 = 15 := by
  rw [← KNGaps.KuhnLemInteger.lemma_integer.2.2.2 n]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← N1_cast] at hz
    exact_mod_cast hz.symm
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← N1_cast, ← hz]; push_cast; rfl⟩

/-! ## Guarantees -/

lemma dealPayoff_ge {x : First ℝ} {y : Second ℝ} {c d : ℕ}
    (hx : 0 ≤ x.bet c ∧ 0 ≤ x.call c ∧ 0 ≤ x.fold c ∧ x.bet c + x.call c + x.fold c = 1)
    (hy : 0 ≤ y.call d ∧ y.call d ≤ 1 ∧ 0 ≤ y.bet d ∧ y.bet d ≤ 1) :
    -2 ≤ dealPayoff 1 x y c d := by
  obtain ⟨b0, k0, f0, hs⟩ := hx
  obtain ⟨g0, g1, e0, e1⟩ := hy
  unfold dealPayoff showdown
  split_ifs
  · nlinarith [mul_nonneg b0 g0, mul_nonneg k0 e0, mul_nonneg f0 (sub_nonneg.2 e1)]
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 g1), mul_nonneg k0 (sub_nonneg.2 e1), mul_nonneg f0 e0,
      mul_nonneg b0 g0, mul_nonneg k0 e0]

lemma payoff_ge {n : ℕ} {x : First ℝ} {y : Second ℝ} (hx : IsFirst n x) (hy : IsSecond n y) :
    -2 * ((n : ℝ) * n) ≤ payoff n 1 x y := by
  have h : ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, (-2 : ℝ) ≤ payoff n 1 x y :=
    sum_le_sum fun c hc => sum_le_sum fun d hd => by
      split_ifs
      · norm_num
      · exact dealPayoff_ge (hx c hc) (hy d hd)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  linarith

/-- A lower bound of the guarantees, so that the infimum in `R(n;ε)` is that of a bounded set. -/
lemma guarantee_ge {n : ℕ} {x : First ℝ} (hx : IsFirst n x) :
    -2 * ((n : ℝ) * n) / ((n : ℝ) * (n - 1)) ≤ guarantee n 1 x := by
  obtain ⟨⟨y, hy⟩, hyq⟩ := (guarantee_isLeast n 1 x).1.1
  rw [← hyq]
  exact div_le_div_of_nonneg_right (payoff_ge hx hy) (deals_nonneg n)

lemma guarantee_le_V {n : ℕ} (h7 : 7 ≤ n) {x : First ℝ} (hx : IsFirst n x) :
    guarantee n 1 x ≤ V n 1 :=
  (V_isGreatest_isLeast one_pos (by rw [Families.n0_one]; exact_mod_cast h7)).1.2 ⟨⟨x, hx⟩, rfl⟩

lemma V_le_guarantee {n : ℕ} (h7 : 7 ≤ n) {x : First ℝ} (hx : OptX n 1 x) :
    V n 1 ≤ guarantee n 1 x := by
  have hn0 : n0 (1 : ℝ) ≤ n := by rw [Families.n0_one]; exact_mod_cast h7
  obtain ⟨⟨y, hy⟩, hyq⟩ := (guarantee_isLeast n 1 x).1.1
  rw [← hyq]
  unfold perDeal
  rw [le_div_iff₀ (deals_pos one_pos hn0), mul_comm, V_mul one_pos hn0]
  exact hx.2 y hy

/-! ## The coin strategy `xuCoin n` -/

/-- For `n ≡ 7, 15 (mod 18)` the coin strategy `xuCoin n` is optimal for every bias in
`[1/4, 3/4]`, except for `n = 7`, and for `n = 7` for every bias in `[1/3, 3/4]`. -/
lemma xuCoin_opt {n : ℕ} (h : n % 18 = 7 ∨ n % 18 = 15) (hn : 3 ≤ n) {p : ℝ} (hp2 : p ≤ 3 / 4)
    (hp1 : 1 / 4 ≤ p) (h7 : n = 7 → 1 / 3 ≤ p) : OptX n 1 ((xuCoin n).play p) := by
  rw [Families.xuCoin_play]
  by_cases hn7 : n = 7
  · subst hn7
    exact (Families.lem_families.2 p (by linarith) (by linarith)).2 ⟨h7 rfl, hp2⟩
  · exact (Families.lem_families.1 n (by omega) p (by linarith) (by linarith)).2 ⟨hp1, hp2⟩

/-! ## The window for `n ≡ 15 (mod 18)` -/

lemma sum_Ioc_pred (f : ℕ → ℝ) {b : ℕ} (hb : 1 ≤ b) : ∑ c ∈ Ioc (b - 1) b, f c = f b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.Ioc_succ_singleton, sum_singleton]

/-- The window `eq:window`: for `n = 18ℓ + 15`, every optimal strategy of the first player has
`8ℓ + 5 + B(d₂ + 1) ≤ 4b_L ≤ 8ℓ + 6 + K(d₂)`. -/
theorem window15 {n : ℕ} (h : n % 18 = 15) {x : First ℝ} (hx : OptX n 1 x) :
    8 * ((n / 18 : ℕ) : ℝ) + 5 + x.bet (dc2 n (1 : ℝ) + 1) ≤ 4 * bL n 1 x ∧
      4 * bL n 1 x ≤ 8 * ((n / 18 : ℕ) : ℝ) + 6 + x.call (dc2 n (1 : ℝ)) := by
  obtain ⟨c1, c2, f1, f2⟩ := Families.cards15 h
  have hB := KNGaps.KuhnAll.BAux.condB_of_optX (n := n) (β := 1) one_pos
    (by rw [Families.n0_one]; exact_mod_cast (by omega : 7 ≤ n)) hx
  have hF := hx.1
  set ℓ := n / 18 with hℓ
  set d1 := dc1 n (1 : ℝ) with hd1
  set d2 := dc2 n (1 : ℝ) with hd2
  set KM := ∑ c ∈ Ioc d1 (d2 - 1), x.call c with hKM
  set KH := ∑ c ∈ Ioc d2 n, x.call c with hKH
  have hnr : (n : ℝ) = 18 * ℓ + 15 := by
    have : n = 18 * ℓ + 15 := by omega
    rw [this]; push_cast; ring
  have hd1r : (d1 : ℝ) = 3 * ℓ + 3 := by rw [c1]; push_cast; ring
  have hd2r : (d2 : ℝ) = 9 * ℓ + 8 := by rw [c2]; push_cast; ring
  have hcall0 : ∀ c, 1 ≤ c → c ≤ d1 → x.call c = 0 := fun c h1 h2 => by
    rcases lt_or_eq_of_le h2 with h2 | h2
    · exact hB.low c h1 h2
    · rw [h2]; exact hB.atd1 (by rw [f1]; norm_num)
  have hfoldM : ∑ c ∈ Ioc d1 (d2 - 1), x.fold c = ((d2 : ℝ) - 1 - d1) - KM := by
    have e : ∀ c ∈ Ioc d1 (d2 - 1), x.fold c = 1 - x.call c := fun c hc => by
      have hc' := mem_Ioc.1 hc
      have h1 := (hF c (mem_Icc.2 ⟨by omega, by omega⟩)).2.2.2
      have h2 := hB.mid c hc'.1 (by omega)
      linarith
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
    rfl
  have hfold2 : x.fold d2 = 1 - x.call d2 := by
    have h1 := (hF d2 (mem_Icc.2 ⟨by omega, by omega⟩)).2.2.2
    have h2 := hB.atd2
    linarith
  have hfoldH : ∑ c ∈ Ioc d2 n, x.fold c = 0 :=
    sum_eq_zero fun c hc => hB.high c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2
  have hKHe : KH = ((n : ℝ) - d2) - bH n 1 x := by
    have e : ∀ c ∈ Ioc d2 n, x.call c = 1 - x.bet c := fun c hc => by
      have hc' := mem_Ioc.1 hc
      have h1 := (hF c (mem_Icc.2 ⟨by omega, hc'.2⟩)).2.2.2
      have h2 := hB.high c hc'.1 hc'.2
      linarith
    rw [hKH, sum_congr rfl e, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    simp (disch := omega) only [Nat.cast_sub]
    rfl
  have hw1 : ww n 1 x d1 = KM + x.call d2 + KH - 2 * ((((d2 : ℝ) - 1 - d1) - KM) +
      (1 - x.call d2)) := by
    have hhi : hi n x.call d1 = KM + x.call d2 + KH := by
      unfold hi
      rw [Families.sum_split _ (show d1 ≤ d2 - 1 by omega) (show d2 - 1 ≤ n by omega),
        Families.sum_split _ (show d2 - 1 ≤ d2 by omega) (show d2 ≤ n by omega),
        sum_Ioc_pred _ (show 1 ≤ d2 by omega)]
      ring
    have hlo : lo x.call d1 = 0 := by
      rw [Families.lo_eq]
      exact sum_eq_zero fun c hc => hcall0 c (mem_Ioc.1 hc).1 (by have := (mem_Ioc.1 hc).2; omega)
    have hfo : hi n x.fold d1 = (((d2 : ℝ) - 1 - d1) - KM) + (1 - x.call d2) := by
      unfold hi
      rw [Families.sum_split _ (show d1 ≤ d2 - 1 by omega) (show d2 - 1 ≤ n by omega),
        Families.sum_split _ (show d2 - 1 ≤ d2 by omega) (show d2 ≤ n by omega),
        sum_Ioc_pred _ (show 1 ≤ d2 by omega), hfoldM, hfold2, hfoldH]
      ring
    unfold ww
    rw [hhi, hlo, hfo]
    ring
  have hw2 : ww n 1 x d2 = KH - KM := by
    have hlo : lo x.call d2 = KM := by
      rw [Families.lo_eq, Families.sum_split _ (show 0 ≤ d1 by omega) (show d1 ≤ d2 - 1 by omega),
        sum_eq_zero fun c hc => hcall0 c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2, zero_add]
    unfold ww
    rw [hlo, show hi n x.fold d2 = 0 from hfoldH]
    simp only [hi, hKH]
    ring
  have hw3 : ww n 1 x (d2 + 1) = ww n 1 x d2 - x.call d2 - (1 - x.bet (d2 + 1)) := by
    rw [Families.ww_step n x (by omega) (by omega), hB.high (d2 + 1) (by omega) (by omega)]
    have h1 := (hF (d2 + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).2.2.2
    have h2 := hB.high (d2 + 1) (by omega) (by omega)
    have : x.call (d2 + 1) = 1 - x.bet (d2 + 1) := by linarith
    rw [this]
    ring
  have e1 := hB.w_d1 (by rw [f1]; norm_num)
  have e2 := hB.w_mid d2 (by omega) le_rfl
  have e3 := hB.w_high (d2 + 1) (by omega) (by omega)
  have e4 := hB.bets
  constructor <;> linarith

/-! ## Part (a) -/

/-- If a coin strategy is optimal for every bias in `[1/2 - ε, 1/2 + ε]`, with `0 ≤ ε ≤ 1/2` and
`n ≥ 7`, then `R(n;ε) = V(n)`. -/
lemma rob_eq_V {n : ℕ} (h7' : 7 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (x : CoinFirst)
    (hx : ∀ p ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε), OptX n 1 (x.play p)) : Rob n ε = V n 1 := by
  have : Nonempty CoinFirst := ⟨x⟩
  have : Nonempty (Set.Icc (1 / 2 - ε : ℝ) (1 / 2 + ε)) :=
    ⟨⟨1 / 2, by linarith, by linarith⟩⟩
  have hlow : ∀ x : CoinFirst, (⨅ p : Set.Icc (1 / 2 - ε : ℝ) (1 / 2 + ε),
      guarantee n 1 (x.play (p : ℝ))) ≤ V n 1 := by
    intro x
    refine (ciInf_le ⟨-2 * ((n : ℝ) * n) / ((n : ℝ) * (n - 1)), ?_⟩
      ⟨1 / 2, by linarith, by linarith⟩).trans
      (guarantee_le_V h7' (play_isFirst n x (by norm_num) (by norm_num)))
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact guarantee_ge (play_isFirst n x (by linarith [hp.1]) (by linarith [hp.2]))
  unfold Rob
  apply le_antisymm (ciSup_le hlow)
  refine le_trans ?_ (le_ciSup ⟨V n 1, ?_⟩ x)
  · exact le_ciInf fun ⟨p, hp⟩ => V_le_guarantee h7' (hx p hp)
  · rintro _ ⟨x, rfl⟩
    exact hlow x

/-- **Theorem `thm:immune`(a).** For the bet 1: the first player has a coin strategy that is
optimal for every bias in an interval of positive length if and only if `N(n)` is a whole number,
that is, `n ≡ 1, 7, 11, 13, 15 (mod 18)`. For `n ≡ 15`, and for `n ≡ 7` with `n ≥ 25`, the coin
strategy `xuCoin n` is optimal for every `p ∈ [1/4, 3/4]`, and `R(n;1/4) = V(n)`; for `n = 7` it is
optimal for every `p ∈ [1/3, 3/4]`, and `R(7;1/6) = V(7)`. For `n ≡ 15 (mod 18)` no coin strategy is
optimal for every `p ∈ [1/2 - ε, 1/2 + ε]` with `ε > 1/4`. -/
theorem thm_immune_a : ThmImmuneA := by
  intro n hn
  refine ⟨⟨fun ⟨x, a, b, _, hab, _, hall⟩ => N1_int_of_infinite hn x
      ((Set.Icc_infinite hab).mono fun p hp => hall p hp), fun hz => ?_⟩, N1_int_iff n,
    fun h => ⟨fun p h1 h2 => xuCoin_opt (by omega) hn h2 h1 (fun e => absurd e (by omega)), ?_⟩,
    fun h7 => ⟨fun p h1 h2 => xuCoin_opt (by subst h7; norm_num) hn h2 (by linarith) (fun _ => h1),
      ?_⟩, ?_⟩
  · -- the converse of the first statement
    have hxu : n % 18 = 7 ∨ n % 18 = 15 →
        ∃ (x : CoinFirst) (a b : ℝ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
          ∀ p ∈ Set.Icc a b, OptX n 1 (x.play p) := fun h =>
      ⟨xuCoin n, 1 / 3, 3 / 4, by norm_num, by norm_num, by norm_num,
        fun p hp => xuCoin_opt h hn hp.2 (by linarith [hp.1]) (fun _ => hp.1)⟩
    have hpure : ∀ xq : First ℚ, IsPure1 n xq ∧ IsOpt1 n xq →
        ∃ (x : CoinFirst) (a b : ℝ), 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
          ∀ p ∈ Set.Icc a b, OptX n 1 (x.play p) := fun xq ⟨hp, ho⟩ => by
      obtain ⟨x, hx⟩ := coin_of_pure (by omega) hp ho
      exact ⟨x, 0, 1, le_rfl, one_pos, le_rfl, fun p _ => hx p⟩
    rcases (N1_int_iff n).1 hz with h | h | h | h | h
    · exact hpure _ ((theorem5_blocks hn).1 h)
    · exact hxu (Or.inl h)
    · exact hpure _ ((theorem5_blocks hn).2.1 h)
    · exact hpure _ ((theorem5_blocks hn).2.2 h)
    · exact hxu (Or.inr h)
  · -- `R(n;1/4) = V(n)`
    exact rob_eq_V (by omega) (by norm_num) (by norm_num) (xuCoin n) fun p hp =>
      xuCoin_opt (by omega) hn (by linarith [hp.2]) (by linarith [hp.1])
        (fun e => absurd e (by omega))
  · -- `R(7;1/6) = V(7)`
    subst h7
    exact rob_eq_V le_rfl (by norm_num) (by norm_num) (xuCoin 7) fun p hp =>
      xuCoin_opt (by norm_num) hn (by linarith [hp.2]) (by linarith [hp.1])
        (fun _ => by linarith [hp.1])
  · -- no band wider than `1/4` for `n ≡ 15`
    intro h15 x ε hε hall
    set e := min ε (1 / 2) with he
    have he1 : 1 / 4 < e := lt_min hε (by norm_num)
    have he2 : e ≤ ε := min_le_left _ _
    have he3 : e ≤ 1 / 2 := min_le_right _ _
    obtain ⟨a, α, hlin⟩ := sum_val_lin (Icc 1 (dc1 n (1 : ℝ))) x.bet
    have o1 := hall (1 / 2 - e) ⟨by linarith, by linarith⟩
    have o2 := hall (1 / 2 + e) ⟨by linarith, by linarith⟩
    obtain ⟨c1, c2, -, -⟩ := Families.cards15 h15
    have hm1 : dc2 n (1 : ℝ) + 1 ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    have hm2 : dc2 n (1 : ℝ) ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    obtain ⟨w1, w1'⟩ := window15 h15 o1
    obtain ⟨w2, w2'⟩ := window15 h15 o2
    obtain ⟨b1, -, -, -⟩ := o1.1 _ hm1
    obtain ⟨b2, -, -, -⟩ := o2.1 _ hm1
    obtain ⟨p1, q1, r1, s1⟩ := o1.1 _ hm2
    obtain ⟨p2, q2, r2, s2⟩ := o2.1 _ hm2
    have l1 : bL n 1 (x.play (1 / 2 - e)) = a + α * (1 / 2 - e) := hlin _
    have l2 : bL n 1 (x.play (1 / 2 + e)) = a + α * (1 / 2 + e) := hlin _
    rw [l1] at w1 w1'
    rw [l2] at w2 w2'
    rcases lt_trichotomy α 0 with hα | hα | hα
    · have : (α : ℝ) ≤ -1 := by exact_mod_cast (show α ≤ -1 by omega)
      nlinarith
    · subst hα
      generalize n / 18 = L at w1 w1'
      simp only [Int.cast_zero, zero_mul, add_zero] at w1 w1'
      have i1 : 8 * (L : ℝ) + 5 ≤ 4 * a := by linarith
      have i2 : 4 * (a : ℝ) ≤ 8 * L + 7 := by linarith
      have j1 : 8 * (L : ℤ) + 5 ≤ 4 * a := by exact_mod_cast i1
      have j2 : 4 * a ≤ 8 * (L : ℤ) + 7 := by exact_mod_cast i2
      omega
    · have : (1 : ℝ) ≤ α := by exact_mod_cast (show 1 ≤ α by omega)
      nlinarith

/-! ## Part (c) -/

lemma fract_pos_of {r : ℝ} (h : ∀ z : ℤ, r ≠ z) : 0 < Int.fract r := by
  rcases (Int.fract_nonneg r).lt_or_eq with h' | h'
  · exact h'
  · unfold Int.fract at h'
    exact absurd (by linarith) (h ⌊r⌋)

/-- For the bet 1, `12π = 2⌊μ⌋ + 6⌊ν⌋ - 2n + 5` is odd, so `π` is not a whole number. -/
lemma piK_not_int (n : ℕ) (a : ℤ) : piK n (1 : ℝ) ≠ a := by
  intro h
  have e : (12 * a : ℝ) = -2 * n + 6 * ⌊nu n (1 : ℝ)⌋ + 2 * ⌊mu n (1 : ℝ)⌋ + 5 := by
    rw [← h]; unfold piK tht sig d1 d2; ring
  have e' : 12 * a = -2 * (n : ℤ) + 6 * ⌊nu n (1 : ℝ)⌋ + 2 * ⌊mu n (1 : ℝ)⌋ + 5 := by
    exact_mod_cast e
  omega

/-- **Theorem `thm:immune`(c).** For the bet 1: for even `n` every coin strategy of the first
player is optimal for at most one bias; for `n ≡ 3, 5, 9, 17 (mod 18)`, for at most finitely many.
Theorem `thm:first`(a) enters as the hypothesis `hA`, and only for even `n`. -/
theorem thm_immune_c (hA : ThmFirstA) : ThmImmuneC := by
  intro n hn
  refine ⟨fun heven x p hp q hq => ?_, fun hmod x => ?_⟩
  · have hdeck : Deck0 n 1 := by
      by_cases h7 : 7 ≤ n
      · exact Or.inl ⟨one_pos, by rw [Families.n0_one]; exact_mod_cast h7⟩
      · exact Or.inr ⟨rfl, by omega⟩
    have hphi : 0 < Int.fract (mu n (1 : ℝ)) := fract_pos_of fun z hz => by
      rw [Families.mu_one] at hz
      have h1 : (n : ℝ) - 1 = 6 * z := by linarith
      have h2 : (n : ℤ) - 1 = 6 * z := by exact_mod_cast h1
      omega
    have hpsi : 0 < Int.fract (nu n (1 : ℝ)) := fract_pos_of fun z hz => by
      rw [Families.nu_one] at hz
      have h1 : (n : ℝ) - 1 = 2 * z := by linarith
      have h2 : (n : ℤ) - 1 = 2 * z := by exact_mod_cast h1
      omega
    obtain ⟨a, α, hlin⟩ := sum_val_lin (Icc 1 (dc1 n (1 : ℝ))) x.bet
    have e1 := (hA n 1 hdeck hphi hpsi _ hp).1
    have e2 := (hA n 1 hdeck hphi hpsi _ hq).1
    have l1 : bL n 1 (x.play p) = a + α * p := hlin p
    have l2 : bL n 1 (x.play q) = a + α * q := hlin q
    by_contra hne
    have hα : (α : ℝ) = 0 := by
      have : (α : ℝ) * (p - q) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hne
    exact piK_not_int n a (by rw [← e1, l1, hα]; ring)
  · by_contra hfin
    have := (N1_int_iff n).1 (N1_int_of_infinite hn x hfin)
    omega

end LimRand.Immune

#print axioms LimRand.Immune.thm_immune_a
#print axioms LimRand.Immune.thm_immune_c
