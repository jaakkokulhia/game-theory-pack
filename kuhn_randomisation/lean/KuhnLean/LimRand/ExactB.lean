import KuhnLean.LimRand.Bet1
import KuhnLean.LimRand.Worth

/-!
# Proposition `prop:exact`(b): the first player with `k` outcomes, `n = 4` and `n = 8`

For the bet 1 the loss `n(n-1)(V(n) - V₁(n;k))` is

* `0` if `4 ∣ k` (Theorem `thm:p1`, `LimRand.Bet1.thm_p1`);
* at least `1/(2k)` for odd `k` and at least `1/k` for `k ≡ 2 (mod 4)`, for every `k`
  (`lower4`, `lower8`): strategies of the second player with penalties on betting with the cards
  1 and 2 (`certificate_b` of the data file of the paper) bound the guarantee of every strategy
  `x` of the first player by `N(8) - 2|b - 3/4|` with `b = B(1) + B(2)` for `n = 8`, and by
  `N(4) - max(2(B(1) - 1/4), 2(1/4 - B(1)) - B(2), B(2))` for `n = 4`; for a strategy with `k`
  outcomes these numbers are multiples of `1/k`;
* equal to these bounds for `k ≤ 24` (`n = 4`) and `k ≤ 16` (`n = 8`), by the strategies with
  `k` outcomes of the data file (`integer_programmes.b`), whose guarantees are computed exactly
  (`dataB_good`, `decide +kernel`).

The main theorem is `prop_exact_b : PropExactB`. The helpers `loss_ge` and `loss_le` turn bounds
on guarantees into bounds on the loss; part (a) uses them too.
-/

namespace LimRand.ExactB

open Kuhn Finset KNGaps.KuhnWorthBets LimRand.Integrality LimRand.Immune LimRand.Bet1

/-! ## The loss through the guarantees -/

lemma N_eq {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) * (n - 1) * V n 1 = N1 n := by
  rw [V_mul' (Or.inr ⟨rfl, hn⟩), valueSum_one (by omega)]

lemma guarantee_mul {n : ℕ} (hn : 3 ≤ n) (x : First ℝ) :
    (n : ℝ) * (n - 1) * guarantee n 1 x = guar n 1 x := by
  rw [(guarantee_isLeast n 1 x).2, mul_div_cancel₀ _ (deals_pos3 hn).ne']

/-- If every strategy with `k` outcomes guarantees at most `N(n) - L` (summed over the deals),
the loss is at least `L`. -/
lemma loss_ge {n k : ℕ} (hn : 3 ≤ n) {L : ℝ}
    (h : ∀ x : First ℝ, IsFirst n x → Behav1 n (grid k) x → guar n 1 x ≤ N1 n - L) :
    L ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) := by
  obtain ⟨⟨⟨x, hx, hb⟩, e⟩, -⟩ := V1k_isGreatest n 1 k
  simp only at e
  have h1 := h x hx hb
  rw [mul_sub, N_eq hn, ← e, guarantee_mul hn]
  linarith

/-- If a strategy with `k` outcomes guarantees at least `N(n) - L`, the loss is at most `L`. -/
lemma loss_le {n k : ℕ} (hn : 3 ≤ n) {L : ℝ} {x : First ℝ} (hb : Behav1 n (grid k) x)
    (h : N1 n - L ≤ guar n 1 x) : (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) ≤ L := by
  have hx := isFirst_of_behav1 hb
  have h1 : guarantee n 1 x ≤ V1k n 1 k := (V1k_isGreatest n 1 k).2 ⟨⟨x, hx, hb⟩, rfl⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (deals_pos3 hn).le
  rw [guarantee_mul hn] at h2
  rw [mul_sub, N_eq hn]
  linarith

/-! ## Penalised certificates of the second player -/

/-- The rational strategy of the second player that calls a bet with card `d` with probability
`γ[d-1]` and bets after a check with probability `η[d-1]`. -/
def secL (γ η : List ℚ) : Second ℚ := ⟨fun d => γ.getD (d - 1) 0, fun d => η.getD (d - 1) 0⟩

/-- The most that the first player wins with card `c` against `y` when the winnings from
betting are increased by `e c`. -/
def MxE (n : ℕ) (y : Second ℚ) (e : ℕ → ℚ) (c : ℕ) : ℚ :=
  max (WB n 1 y c + e c) (max (WK n 1 y c) (WF n 1 y c))

lemma castS_W (n : ℕ) (y : Second ℚ) (c : ℕ) :
    WB n 1 (castS y) c = ((WB n 1 y c : ℚ) : ℝ) ∧ WK n 1 (castS y) c = ((WK n 1 y c : ℚ) : ℝ) ∧
      WF n 1 (castS y) c = ((WF n 1 y c : ℚ) : ℝ) := by
  simp only [WB, WK, WF, lo, hi, castS]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

lemma castS_isSecond {n : ℕ} {y : Second ℚ} (h : IsSecond n y) : IsSecond n (castS y) := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := h d hd
  simp only [castS]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- The penalised winnings `P(x, y) + Σ e_c B(c)` are at most `Σ_c MxE c`. -/
lemma payoff_pen_le {n : ℕ} {x : First ℝ} (hx : IsFirst n x) (y : Second ℚ) (e : ℕ → ℚ) :
    payoff n 1 x (castS y) + ∑ c ∈ Icc 1 n, (e c : ℝ) * x.bet c ≤
      ((∑ c ∈ Icc 1 n, MxE n y e c : ℚ) : ℝ) := by
  rw [payoff_eq_W, ← sum_add_distrib, Rat.cast_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx c hc
  obtain ⟨e1, e2, e3⟩ := castS_W n y c
  rw [e1, e2, e3]
  have m1 : ((WB n 1 y c + e c : ℚ) : ℝ) ≤ (MxE n y e c : ℝ) := by
    exact_mod_cast le_max_left _ _
  have m2 : ((WK n 1 y c : ℚ) : ℝ) ≤ (MxE n y e c : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
  have m3 : ((WF n 1 y c : ℚ) : ℝ) ≤ (MxE n y e c : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
  push_cast at m1
  have := mul_le_mul_of_nonneg_left m1 h1
  have := mul_le_mul_of_nonneg_left m2 h2
  have := mul_le_mul_of_nonneg_left m3 h3
  have e : (MxE n y e c : ℝ) = (x.bet c + x.call c + x.fold c) * (MxE n y e c : ℝ) := by
    rw [h4, one_mul]
  linarith

/-- A certificate bounds the guarantee: `n(n-1)g(x) ≤ E - Σ e_c B(c)`. -/
lemma guar_le_cert {n : ℕ} {x : First ℝ} (hx : IsFirst n x) (y : Second ℚ) (hy : IsSecond n y)
    (e : ℕ → ℚ) {E : ℚ} (hE : ∑ c ∈ Icc 1 n, MxE n y e c = E) :
    guar n 1 x ≤ E - ∑ c ∈ Icc 1 n, (e c : ℝ) * x.bet c := by
  have h1 := guar_le (n := n) (β := (1 : ℝ)) x (castS_isSecond hy)
  have h2 := payoff_pen_le hx y e
  rw [hE] at h2
  linarith

/-- The penalty `a` on betting with card 1 and `b` on betting with card 2. -/
def pen (a b : ℚ) (c : ℕ) : ℚ := if c = 1 then a else if c = 2 then b else 0

lemma sum_pen {n : ℕ} (hn : 2 ≤ n) (a b : ℚ) (x : First ℝ) :
    ∑ c ∈ Icc 1 n, (pen a b c : ℝ) * x.bet c = a * x.bet 1 + b * x.bet 2 := by
  rw [sum_eq_add_of_mem 1 2 (by simp; omega) (by simp; omega) (by norm_num) ?_]
  · simp [pen]
  · intro c _ h
    simp [pen, h.1, h.2]

/-- `n = 8`, the side `b ≤ 3/4`: `P(x, y) - 2b ≤ -5`. -/
def y8lo : Second ℚ := secL [0, 0, 0, 0, 1, 1, 1, 1] [1, 0, 0, 0, 0, 1, 1, 1]
/-- `n = 8`, the side `b ≥ 3/4`: `P(x, y) + 2b ≤ -2`. -/
def y8hi : Second ℚ := secL [0, 0, 1, 1/3, 1, 1, 1, 1] [1, 1/3, 0, 0, 1, 1, 1, 1]
/-- `n = 4`: `P(x, y) + 2B(1) ≤ 0`. -/
def y4a : Second ℚ := secL [0, 2/3, 1, 1] [2/3, 0, 1, 1]
/-- `n = 4`: `P(x, y) - 2B(1) - B(2) ≤ -1`. -/
def y4b : Second ℚ := secL [0, 1/9, 2/9, 1] [1/3, 0, 0, 1]
/-- `n = 4`: `P(x, y) + B(2) ≤ -1/2`. -/
def y4c : Second ℚ := secL [0, 0, 1, 1] [1/2, 0, 1/2, 1]

lemma y8lo_ok : IsSecond 8 y8lo ∧ ∑ c ∈ Icc 1 8, MxE 8 y8lo (pen (-2) (-2)) c = -5 :=
  ⟨by unfold IsSecond; decide +kernel, by decide +kernel⟩
lemma y8hi_ok : IsSecond 8 y8hi ∧ ∑ c ∈ Icc 1 8, MxE 8 y8hi (pen 2 2) c = -2 :=
  ⟨by unfold IsSecond; decide +kernel, by decide +kernel⟩
lemma y4a_ok : IsSecond 4 y4a ∧ ∑ c ∈ Icc 1 4, MxE 4 y4a (pen 2 0) c = 0 :=
  ⟨by unfold IsSecond; decide +kernel, by decide +kernel⟩
lemma y4b_ok : IsSecond 4 y4b ∧ ∑ c ∈ Icc 1 4, MxE 4 y4b (pen (-2) (-1)) c = -1 :=
  ⟨by unfold IsSecond; decide +kernel, by decide +kernel⟩
lemma y4c_ok : IsSecond 4 y4c ∧ ∑ c ∈ Icc 1 4, MxE 4 y4c (pen 0 1) c = -1/2 :=
  ⟨by unfold IsSecond; decide +kernel, by decide +kernel⟩

/-- For `n = 8`: `n(n-1)g(x) ≤ N(8) - 2(3/4 - b)` and `≤ N(8) - 2(b - 3/4)`. -/
lemma guar8 {x : First ℝ} (hx : IsFirst 8 x) :
    guar 8 1 x ≤ -5 + 2 * (x.bet 1 + x.bet 2) ∧ guar 8 1 x ≤ -2 - 2 * (x.bet 1 + x.bet 2) := by
  have h1 := guar_le_cert hx _ y8lo_ok.1 _ y8lo_ok.2
  have h2 := guar_le_cert hx _ y8hi_ok.1 _ y8hi_ok.2
  rw [sum_pen (by norm_num)] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- For `n = 4`: the three bounds on `n(n-1)g(x)`. -/
lemma guar4 {x : First ℝ} (hx : IsFirst 4 x) :
    guar 4 1 x ≤ -2 * x.bet 1 ∧ guar 4 1 x ≤ -1 + 2 * x.bet 1 + x.bet 2 ∧
      guar 4 1 x ≤ -1/2 - x.bet 2 := by
  have h1 := guar_le_cert hx _ y4a_ok.1 _ y4a_ok.2
  have h2 := guar_le_cert hx _ y4b_ok.1 _ y4b_ok.2
  have h3 := guar_le_cert hx _ y4c_ok.1 _ y4c_ok.2
  rw [sum_pen (by norm_num)] at h1 h2 h3
  push_cast at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma N1_four : (N1 4 : ℝ) = -1/2 := by norm_num [N1, kappa1]
lemma N1_eight : (N1 8 : ℝ) = -7/2 := by norm_num [N1, kappa1]

lemma bet_grid {n k : ℕ} {x : First ℝ} (hb : Behav1 n (grid k) x) {c : ℕ} (hc : c ∈ Icc 1 n) :
    ∃ i : ℕ, i ≤ k ∧ x.bet c = (i : ℝ) / k := by
  obtain ⟨s, ⟨i, hi, rfl⟩, -, -, h1, -⟩ := hb c hc
  exact ⟨i, hi, h1⟩

/-- `c = 1` for odd `k` and `c = 2` for `k ≡ 2 (mod 4)`: then `4m - 3k` and `4m - k` are at least
`c` away from `0`. -/
def Gap (k c : ℕ) : Prop := (k % 2 = 1 ∧ c = 1) ∨ (k % 4 = 2 ∧ c = 2)

lemma gap_far {k c : ℕ} (h : Gap k c) (a m : ℕ) (ha : a = 1 ∨ a = 3) :
    4 * m + c ≤ a * k ∨ a * k + c ≤ 4 * m := by
  rcases ha with rfl | rfl <;> rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> omega

lemma frac_le {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (h : p ≤ q) : p / (2 * k) ≤ q / (2 * k) := by
  have : (0 : ℝ) < 2 * k := by positivity
  exact div_le_div_of_nonneg_right h this.le

/-- **The lower bound for `n = 8`.** -/
theorem lower8 {k c : ℕ} (hk : 1 ≤ k) (hg : Gap k c) :
    (c : ℝ) / (2 * k) ≤ (8 : ℕ) * ((8 : ℕ) - 1 : ℝ) * (V 8 1 - V1k 8 1 k) := by
  refine loss_ge (by norm_num) fun x hx hb => ?_
  obtain ⟨g1, g2⟩ := guar8 hx
  obtain ⟨i, -, e1⟩ := bet_grid hb (c := 1) (by simp)
  obtain ⟨j, -, e2⟩ := bet_grid hb (c := 2) (by simp)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb' : x.bet 1 + x.bet 2 = (4 * ((i + j : ℕ) : ℝ)) / (2 * k) / 2 := by
    rw [e1, e2]; push_cast; field_simp; ring
  rw [N1_eight]
  rcases gap_far hg 3 (i + j) (by norm_num) with h | h
  · have h' : (4 * ((i + j : ℕ) : ℝ) + c) ≤ 3 * k := by exact_mod_cast h
    have := frac_le hk h'
    have e3 : (3 * (k : ℝ)) / (2 * k) = 3 / 2 := by field_simp
    rw [add_div, e3] at this
    linarith
  · have h' : 3 * (k : ℝ) + c ≤ 4 * ((i + j : ℕ) : ℝ) := by exact_mod_cast h
    have := frac_le hk h'
    have e3 : (3 * (k : ℝ)) / (2 * k) = 3 / 2 := by field_simp
    rw [add_div, e3] at this
    linarith

/-- **The lower bound for `n = 4`.** -/
theorem lower4 {k c : ℕ} (hk : 1 ≤ k) (hg : Gap k c) :
    (c : ℝ) / (2 * k) ≤ (4 : ℕ) * ((4 : ℕ) - 1 : ℝ) * (V 4 1 - V1k 4 1 k) := by
  refine loss_ge (by norm_num) fun x hx hb => ?_
  obtain ⟨g1, g2, g3⟩ := guar4 hx
  obtain ⟨i, -, e1⟩ := bet_grid hb (c := 1) (by simp)
  obtain ⟨j, -, e2⟩ := bet_grid hb (c := 2) (by simp)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc2 : (c : ℝ) ≤ 2 := by rcases hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have e3 : (k : ℝ) / (2 * k) = 1 / 2 := by field_simp
  have hb1 : x.bet 1 = (4 * (i : ℝ)) / (2 * k) / 2 := by rw [e1]; field_simp; ring
  rw [N1_four]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hb2 : x.bet 2 = 0 := by rw [e2]; simp
    rcases gap_far hg 1 i (by norm_num) with h | h
    · have h' : (4 * (i : ℝ) + c) ≤ 1 * k := by exact_mod_cast h
      have := frac_le hk h'
      rw [add_div, one_mul, e3] at this
      linarith
    · have h' : 1 * (k : ℝ) + c ≤ 4 * (i : ℝ) := by exact_mod_cast h
      have := frac_le hk h'
      rw [add_div, one_mul, e3] at this
      linarith
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h4 : (c : ℝ) / (2 * k) ≤ x.bet 2 := by
      rw [e2, div_le_div_iff₀ (by positivity) hk']
      nlinarith
    linarith

/-! ## The strategies with `k` outcomes of the data file -/

/-- A strategy of the data file: `n`, `k`, and for the cards `1, …, n` the numerators of the
probabilities of betting and of calling after a check and a bet. -/
structure Rec where
  n : ℕ
  k : ℕ
  bet : List ℕ
  call : List ℕ

/-- The rational strategy that bets with card `c` with probability `I[c-1]/k` and calls after a
check and a bet with probability `J[c-1]/k`. -/
def xQ (k : ℕ) (I J : List ℕ) : First ℚ where
  bet c := (I.getD (c - 1) 0 : ℚ) / k
  call c := (1 - (I.getD (c - 1) 0 : ℚ) / k) * ((J.getD (c - 1) 0 : ℚ) / k)
  fold c := (1 - (I.getD (c - 1) 0 : ℚ) / k) * (1 - (J.getD (c - 1) 0 : ℚ) / k)

/-- `n(n-1)` times the guarantee, over `ℚ`. -/
def guarQ (n : ℕ) (x : First ℚ) : ℚ := payoff n 1 x never + ∑ d ∈ Icc 1 n, Mn n 1 x d

/-- The loss claimed by the proposition. -/
def lossF (k : ℕ) : ℚ := if k % 4 = 0 then 0 else if k % 2 = 1 then 1 / (2 * k) else 1 / k

/-- The check of one strategy: its numerators are at most `k`, and its guarantee is
`N(n) - lossF k`. -/
def good (r : Rec) : Bool :=
  r.bet.all (· ≤ r.k) && r.call.all (· ≤ r.k) &&
    decide (guarQ r.n (xQ r.k r.bet r.call) = N1 r.n - lossF r.k)

/-- The 40 strategies of the data file (`integer_programmes.b`): `n`, `k` and the
numerators of the probabilities of betting and of calling after a check and a bet. -/
def dataB : List Rec := [
  ⟨4, 1, [0,0,0,0], [0,0,1,1]⟩,
  ⟨4, 2, [1,0,2,1], [0,1,0,2]⟩,
  ⟨4, 3, [1,0,0,3], [0,1,3,0]⟩,
  ⟨4, 4, [1,0,0,3], [0,1,4,4]⟩,
  ⟨4, 5, [1,0,0,3], [0,2,4,5]⟩,
  ⟨4, 6, [2,0,2,4], [0,2,6,6]⟩,
  ⟨4, 7, [2,0,1,5], [0,2,7,7]⟩,
  ⟨4, 8, [2,0,0,6], [0,2,8,8]⟩,
  ⟨4, 9, [2,0,0,6], [0,2,9,9]⟩,
  ⟨4, 10, [3,0,1,8], [0,3,10,10]⟩,
  ⟨4, 11, [3,0,1,8], [0,3,11,11]⟩,
  ⟨4, 12, [3,0,0,9], [0,3,12,12]⟩,
  ⟨4, 13, [3,0,0,9], [0,3,13,13]⟩,
  ⟨4, 14, [4,0,1,11], [0,4,14,14]⟩,
  ⟨4, 15, [4,0,0,12], [0,4,15,15]⟩,
  ⟨4, 16, [4,0,0,12], [0,4,16,16]⟩,
  ⟨4, 17, [4,0,0,12], [0,5,16,17]⟩,
  ⟨4, 18, [5,0,1,14], [0,5,18,18]⟩,
  ⟨4, 19, [5,0,1,14], [0,5,19,19]⟩,
  ⟨4, 20, [5,0,0,15], [0,5,20,20]⟩,
  ⟨4, 21, [5,0,0,15], [0,5,21,21]⟩,
  ⟨4, 22, [6,0,1,17], [0,6,22,22]⟩,
  ⟨4, 23, [6,0,1,17], [0,6,23,23]⟩,
  ⟨4, 24, [6,0,0,18], [0,6,24,24]⟩,
  ⟨8, 1, [1,0,0,0,0,1,1,1], [0,0,0,1,1,0,0,0]⟩,
  ⟨8, 2, [1,1,0,0,0,2,2,2], [0,0,1,1,2,0,0,0]⟩,
  ⟨8, 3, [2,0,0,0,0,3,3,0], [0,0,1,1,3,0,0,3]⟩,
  ⟨8, 4, [3,0,0,0,0,4,4,1], [0,0,2,1,4,0,0,4]⟩,
  ⟨8, 5, [3,1,0,0,0,4,5,3], [0,0,2,2,5,5,0,5]⟩,
  ⟨8, 6, [3,1,0,0,0,6,6,0], [0,0,5,0,6,0,0,6]⟩,
  ⟨8, 7, [1,4,0,0,0,5,7,3], [0,0,3,2,7,7,0,7]⟩,
  ⟨8, 8, [1,5,0,0,0,5,7,6], [0,0,4,2,8,8,8,8]⟩,
  ⟨8, 9, [6,1,0,0,0,7,7,7], [0,0,6,1,9,9,9,9]⟩,
  ⟨8, 10, [3,5,0,0,0,9,10,5], [0,0,5,3,10,10,0,10]⟩,
  ⟨8, 11, [0,8,0,0,0,11,9,4], [0,0,3,5,11,0,11,11]⟩,
  ⟨8, 12, [1,8,0,0,0,12,12,3], [0,0,3,6,12,0,0,12]⟩,
  ⟨8, 13, [9,1,0,0,0,5,12,13], [0,0,7,3,13,13,13,0]⟩,
  ⟨8, 14, [9,2,0,0,1,12,9,11], [0,0,8,3,14,14,14,14]⟩,
  ⟨8, 15, [0,11,0,0,0,15,15,3], [0,0,7,4,15,0,0,15]⟩,
  ⟨8, 16, [1,11,0,0,0,15,5,16], [0,0,7,5,16,16,16,0]⟩]

/-- Every strategy of the data file passes the check (exact computation). -/
theorem dataB_good : dataB.all good = true := by decide +kernel

/-- The data file has a strategy for every `k ≤ 24` when `n = 4` and every `k ≤ 16` when `n = 8`. -/
theorem dataB_cover :
    ((List.range 24).all fun i => dataB.any fun r => r.n = 4 && r.k = i + 1) &&
      ((List.range 16).all fun i => dataB.any fun r => r.n = 8 && r.k = i + 1) = true := by
  decide +kernel

lemma getD_le {I : List ℕ} {k i : ℕ} (h : ∀ a ∈ I, a ≤ k) : I.getD i 0 ≤ k := by
  rw [List.getD_eq_getElem?_getD]
  cases hI : I[i]? with
  | none => simp
  | some a => simpa using h a (List.mem_of_getElem? hI)

lemma behav_xQ {n k : ℕ} {I J : List ℕ} (hI : ∀ a ∈ I, a ≤ k) (hJ : ∀ a ∈ J, a ≤ k) :
    Behav1 n (grid k) (castF (xQ k I J)) := by
  intro c _
  refine ⟨(I.getD (c - 1) 0 : ℝ) / k, ⟨_, getD_le hI, rfl⟩, (J.getD (c - 1) 0 : ℝ) / k,
    ⟨_, getD_le hJ, rfl⟩, ?_, ?_, ?_⟩ <;> simp [castF, xQ]

lemma guar_castF (n : ℕ) (x : First ℚ) : guar n 1 (castF x) = ((guarQ n x : ℚ) : ℝ) := by
  simp only [guar, guarQ, payoff_castF, Mn_castF, Rat.cast_add, Rat.cast_sum]

/-- For `n = 4` and `k ≤ 24`, and `n = 8` and `k ≤ 16`, a strategy with `k` outcomes loses at most
`lossF k`. -/
theorem upper {n k : ℕ} (hk : 1 ≤ k) (h : (n = 4 ∧ k ≤ 24) ∨ (n = 8 ∧ k ≤ 16)) :
    (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) ≤ (lossF k : ℝ) := by
  have hc := dataB_cover
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hc
  have hr : ∃ r ∈ dataB, r.n = n ∧ r.k = k := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨r, hr, e⟩ := hc.1 (k - 1) (by omega)
      exact ⟨r, hr, e.1, by omega⟩
    · obtain ⟨r, hr, e⟩ := hc.2 (k - 1) (by omega)
      exact ⟨r, hr, e.1, by omega⟩
  obtain ⟨r, hr, rfl, rfl⟩ := hr
  have hg := List.all_eq_true.1 dataB_good r hr
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hI, hJ⟩, he⟩ := hg
  have h3 : 3 ≤ r.n := by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine loss_le h3 (behav_xQ hI hJ) ?_
  rw [guar_castF, he, ← N1_cast]
  push_cast
  exact le_rfl

/-! ## The proposition -/

/-- **Proposition `prop:exact`(b).** For the bet 1 and `n = 4` or `8`, the loss
`n(n-1)(V(n) - V₁(n;k))` of the first player with `k` outcomes is `0` if `4 ∣ k`, at least
`1/(2k)` for odd `k` and at least `1/k` for `k ≡ 2 (mod 4)`, with equality for `k ≤ 24` when
`n = 4` and for `k ≤ 16` when `n = 8`. -/
theorem prop_exact_b : PropExactB := by
  intro n hn k hk
  have h3 : 3 ≤ n := by omega
  have lower : ∀ c : ℕ, Gap k c → (c : ℝ) / (2 * k) ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) := by
    intro c hg
    rcases hn with rfl | rfl
    · exact lower4 hk hg
    · exact lower8 hk hg
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have odd_lb : k % 2 = 1 → 1 / (2 * (k : ℝ)) ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) := by
    intro h
    have := lower 1 (Or.inl ⟨h, rfl⟩)
    simpa using this
  have two_lb : k % 4 = 2 → 1 / (k : ℝ) ≤ (n : ℝ) * (n - 1) * (V n 1 - V1k n 1 k) := by
    intro h
    have := lower 2 (Or.inr ⟨h, rfl⟩)
    have e : ((2 : ℕ) : ℝ) / (2 * k) = 1 / k := by field_simp; ring
    rwa [e] at this
  refine ⟨fun h4 => ?_, odd_lb, two_lb, fun hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hp : P1cond (n % 18) k := by
      right; right; right; left
      exact ⟨by rcases hn with rfl | rfl <;> norm_num, Nat.dvd_of_mod_eq_zero h4⟩
    rw [((thm_p1 n k h3 hk).1.2 hp), sub_self, mul_zero]
  · have hu := upper (n := n) hk (by rcases hn with rfl | rfl <;> omega)
    have e : (lossF k : ℝ) = 1 / (2 * k) := by
      simp only [lossF, show k % 4 ≠ 0 by omega, h, ite_false, ite_true]; push_cast; ring
    rw [e] at hu
    exact le_antisymm hu (odd_lb h)
  · have hu := upper (n := n) hk (by rcases hn with rfl | rfl <;> omega)
    have e : (lossF k : ℝ) = 1 / k := by
      simp only [lossF, show k % 4 ≠ 0 by omega, show k % 2 ≠ 1 by omega, ite_false]; push_cast
      ring
    rw [e] at hu
    exact le_antisymm hu (two_lb h)

end LimRand.ExactB
