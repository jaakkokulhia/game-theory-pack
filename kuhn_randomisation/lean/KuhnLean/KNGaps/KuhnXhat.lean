import KuhnLean.Kuhn.First1

/-!
# Kuhn poker with the bet 1: the strategy `x̂_n` of the first player is optimal

The paper *Kuhn Poker with n Cards and Any Bet Size*, Theorem `thm:value1` (the part about `x̂_n`)
and the strategy `x̂_n` of Table `tab:x`.

For `n = 18ℓ + r ≥ 4` the strategy `x̂_n` is given by three cards `P < F < Q` and three
probabilities `a_P`, `a_F`, `a_Q`: the first player bets with the cards `1, …, P-1`; with `P`
bets with probability `a_P` and otherwise checks and folds; checks and folds with
`P+1, …, F-1`; with `F` checks and calls with probability `a_F` and otherwise checks and folds;
checks and calls with `F+1, …, Q-1`; with `Q` bets with probability `a_Q` and otherwise
checks and calls; and bets with the cards above `Q`. For `n = 3` it is Kuhn's strategy
(`Kuhn.xhat 3`).

The paper proves the optimality of `x̂_n` with the computer checks of `kuhn_verify.py` (best replies
on stretches with ends affine in `ℓ`, and the payoff of the pair as a polynomial in `ℓ`). Here no
payoff is computed: for `n ≥ 7`
* `x̂_n` uses only actions that are best against `y_n` (Lemma 2 of the paper, `Kuhn.his`), and
* `y_n` uses only replies that are best against `x̂_n`: the signs of `z(d)` and `w(d)`, which are
  written exactly (times 12) as integers (`zz_xt`, `ww_xt`) and checked by `omega` for every `ℓ`
  and every card `d`, one lemma per residue `r` (`case0`, …, `case17`);
so `x̂_n` and `y_n` form a saddle point, and since `y_n` holds the first player to `N(n)`
(`Kuhn.theorem4`), `x̂_n` guarantees `N(n)` (`Kuhn.opt_of_reply`). For `n = 3, …, 6` the strategy
coincides on the cards with `Kuhn.xhat n`, whose guarantee is computed in `Kuhn.theorem4_xhat`.

This file: the definition `xhat'` of `x̂_n`, the integer forms `zI`, `wI` of `12 z`, `12 w`, and the
checks `case0`, …, `case17`, `fits`. Main results in `KuhnXhatThm.lean`:
* `xhat_isOpt`, `xhat_isFirst'`, `xhat_guarantee`, `xhat_optimal` (Theorem `thm:value1` for `x̂_n`,
  every `n ≥ 3`);
* `xhat_blocks`, `xhat_pure` (Theorem `thm:first1`, the strategies): for `r = 1, 11, 13` the
  strategy `x̂_n` is the block strategy with the block lengths `(p, q, s, t)` of the paper, so it
  does not randomise.
-/

namespace KNGaps.KuhnXhat

open Kuhn Finset

/-! ### Table `tab:x` -/

/-- `P = 2ℓ + p₀(r)`. -/
def p0 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1
  | 10 => 1 | 11 => 1 | 12 => 2 | 13 => 1 | 14 => 2 | 15 => 2 | 16 => 2 | _ => 2

/-- `F = 6ℓ + f₀(r)`. -/
def f0 : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 | 8 => 4 | 9 => 4
  | 10 => 4 | 11 => 4 | 12 => 5 | 13 => 5 | 14 => 6 | 15 => 6 | 16 => 6 | _ => 6

/-- `Q = 12ℓ + q₀(r)`. -/
def q0 : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 5 | 7 => 5 | 8 => 6 | 9 => 6
  | 10 => 8 | 11 => 8 | 12 => 9 | 13 => 10 | 14 => 10 | 15 => 10 | 16 => 12 | _ => 12

/-- `12 a_P`: `a_P = 3/4, 1, 1/12, 1, 1/4, 1/3, 5/12, 2/3, 3/4, 1, 11/12, 1, 1/12, 1, 5/12, 2/3,
7/12, 2/3` for `r = 0, …, 17`. -/
def aP12 : ℕ → ℕ
  | 0 => 9 | 1 => 12 | 2 => 1 | 3 => 12 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 8 | 8 => 9 | 9 => 12
  | 10 => 11 | 11 => 12 | 12 => 1 | 13 => 12 | 14 => 5 | 15 => 8 | 16 => 7 | _ => 8

/-- `12 a_F`: `a_F = 3/4, 0, 3/4, 1/3, 1/4, 0, 3/4, 0, 3/4, 2/3, 1/4, 0, 3/4, 0, 3/4, 2/3, 1/4,
0`. -/
def aF12 : ℕ → ℕ
  | 0 => 9 | 1 => 0 | 2 => 9 | 3 => 4 | 4 => 3 | 5 => 0 | 6 => 9 | 7 => 0 | 8 => 9 | 9 => 8
  | 10 => 3 | 11 => 0 | 12 => 9 | 13 => 0 | 14 => 9 | 15 => 8 | 16 => 3 | _ => 0

/-- `12 a_Q`: `a_Q = 1/4, 0, 1/4, 0, 3/4, 0, 1/4, 0, 1/4, 0, 3/4, 0, 1/4, 0, 1/4, 0, 3/4, 0`. -/
def aQ12 : ℕ → ℕ
  | 0 => 3 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 9 | 5 => 0 | 6 => 3 | 7 => 0 | 8 => 3 | 9 => 0
  | 10 => 9 | 11 => 0 | 12 => 3 | 13 => 0 | 14 => 3 | 15 => 0 | 16 => 9 | _ => 0

/-- The cards `P`, `F`, `Q` of Table `tab:x` for `n = 18ℓ + r`. -/
def Pc (n : ℕ) : ℕ := 2 * (n / 18) + p0 (n % 18)
def Fc (n : ℕ) : ℕ := 6 * (n / 18) + f0 (n % 18)
def Qc (n : ℕ) : ℕ := 12 * (n / 18) + q0 (n % 18)

/-- The strategy with cards `P < F < Q` and probabilities `a_P = AP/12`, `a_F = AF/12`,
`a_Q = AQ/12`, as in the text before Table `tab:x`. -/
def xt (n P F Q AP AF AQ : ℕ) : First ℚ where
  bet := fun c => ind 0 (P - 1) c + (AP : ℚ) / 12 * ind (P - 1) P c +
    (AQ : ℚ) / 12 * ind (Q - 1) Q c + ind Q n c
  call := fun c => (AF : ℚ) / 12 * ind (F - 1) F c + ind F (Q - 1) c +
    (1 - (AQ : ℚ) / 12) * ind (Q - 1) Q c
  fold := fun c => (1 - (AP : ℚ) / 12) * ind (P - 1) P c + ind P (F - 1) c +
    (1 - (AF : ℚ) / 12) * ind (F - 1) F c

/-- The strategy `x̂_n` of the paper: Table `tab:x` for `n ≥ 4`, Kuhn's strategy for `n = 3`. -/
def xhat' (n : ℕ) : First ℚ :=
  if n = 3 then xhat 3
  else xt n (Pc n) (Fc n) (Qc n) (aP12 (n % 18)) (aF12 (n % 18)) (aQ12 (n % 18))

/-! ### `z` and `w` of the strategy, times 12, as integers -/

/-- The number of cards `c` with `d < c ≤ n` and `a < c ≤ b`. -/
def H (n a b d : ℕ) : ℤ := ((min n b - max d a : ℕ) : ℤ)
/-- The number of cards `c` with `1 ≤ c < d` and `a < c ≤ b`. -/
def L (a b d : ℕ) : ℤ := ((min d (b + 1) - max 1 (a + 1) : ℕ) : ℤ)

/-- `12 z(d)`. -/
def zI (n P Q AP AQ d : ℕ) : ℤ :=
  (12 * H n 0 (P - 1) d + AP * H n (P - 1) P d + AQ * H n (Q - 1) Q d + 12 * H n Q n d) -
    3 * (12 * L 0 (P - 1) d + AP * L (P - 1) P d + AQ * L (Q - 1) Q d + 12 * L Q n d)

/-- `12 w(d)`. -/
def wI (n P F Q AP AF AQ d : ℕ) : ℤ :=
  ((AF * H n (F - 1) F d + 12 * H n F (Q - 1) d + (12 - (AQ : ℤ)) * H n (Q - 1) Q d) -
    (AF * L (F - 1) F d + 12 * L F (Q - 1) d + (12 - (AQ : ℤ)) * L (Q - 1) Q d)) -
    2 * ((12 - (AP : ℤ)) * H n (P - 1) P d + 12 * H n P (F - 1) d +
      (12 - (AF : ℤ)) * H n (F - 1) F d)

lemma lo_mul (a : ℚ) (f : ℕ → ℚ) (c : ℕ) : lo (fun d => a * f d) c = a * lo f c := by
  unfold lo; rw [mul_sum]

lemma hi_mul (n : ℕ) (a : ℚ) (f : ℕ → ℚ) (c : ℕ) :
    hi n (fun d => a * f d) c = a * hi n f c := by
  unfold hi; rw [mul_sum]

lemma zz_xt (n P F Q AP AF AQ d : ℕ) :
    12 * zz n (1 : ℚ) (xt n P F Q AP AF AQ) d = (zI n P Q AP AQ d : ℚ) := by
  unfold zz xt
  simp only [hi_add, lo_add, hi_mul, lo_mul, hi_ind, lo_ind]
  unfold zI H L
  push_cast; ring

lemma ww_xt (n P F Q AP AF AQ d : ℕ) :
    12 * ww n (1 : ℚ) (xt n P F Q AP AF AQ) d = (wI n P F Q AP AF AQ d : ℚ) := by
  unfold ww xt
  simp only [hi_add, lo_add, hi_mul, lo_mul, hi_ind, lo_ind]
  unfold wI H L
  push_cast; ring

/-! ### The strategy is a strategy, and the cards where it uses each action -/

lemma xt_isFirst {n P F Q AP AF AQ : ℕ} (h1 : 1 ≤ P) (h2 : P < F) (h3 : F < Q)
    (hP : AP ≤ 12) (hF : AF ≤ 12) (hQ : AQ ≤ 12) : IsFirst n (xt n P F Q AP AF AQ) := by
  have hP' : (AP : ℚ) ≤ 12 := by exact_mod_cast hP
  have hF' : (AF : ℚ) ≤ 12 := by exact_mod_cast hF
  have hQ' : (AQ : ℚ) ≤ 12 := by exact_mod_cast hQ
  have hP0 : (0 : ℚ) ≤ AP := Nat.cast_nonneg _
  have hF0 : (0 : ℚ) ≤ AF := Nat.cast_nonneg _
  have hQ0 : (0 : ℚ) ≤ AQ := Nat.cast_nonneg _
  intro c hc
  have hc' := mem_Icc.1 hc
  simp only [xt, ind]
  split_ifs <;> first | (exfalso; omega) |
    (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linarith)

lemma ind_zero {a b c : ℕ} (h : ¬(a < c ∧ c ≤ b)) : ind a b c = 0 := by
  unfold ind; simp [h]

lemma xt_bet_pos {n P F Q AP AF AQ c : ℕ} (h : 0 < (xt n P F Q AP AF AQ).bet c) :
    (0 < c ∧ c ≤ P - 1) ∨ (c = P ∧ 0 < AP) ∨ (c = Q ∧ 0 < AQ) ∨ Q < c := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3, k4⟩ := hn
  have e2 : (AP : ℚ) / 12 * ind (P - 1) P c = 0 := by
    rcases Nat.eq_zero_or_pos AP with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e3 : (AQ : ℚ) / 12 * ind (Q - 1) Q c = 0 := by
    rcases Nat.eq_zero_or_pos AQ with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e1 : ind 0 (P - 1) c = 0 := by rw [ind_zero (by omega)]
  have e4 : ind Q n c = 0 := by rw [ind_zero (by omega)]
  change 0 < ind 0 (P - 1) c + (AP : ℚ) / 12 * ind (P - 1) P c +
    (AQ : ℚ) / 12 * ind (Q - 1) Q c + ind Q n c at h
  rw [e1, e2, e3, e4] at h
  norm_num at h

lemma xt_call_pos {n P F Q AP AF AQ c : ℕ} (hQ : AQ ≤ 12)
    (h : 0 < (xt n P F Q AP AF AQ).call c) :
    (c = F ∧ 0 < AF) ∨ (F < c ∧ c ≤ Q - 1) ∨ (c = Q ∧ AQ < 12) := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3⟩ := hn
  have e1 : (AF : ℚ) / 12 * ind (F - 1) F c = 0 := by
    rcases Nat.eq_zero_or_pos AF with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e3 : (1 - (AQ : ℚ) / 12) * ind (Q - 1) Q c = 0 := by
    rcases lt_or_eq_of_le hQ with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e2 : ind F (Q - 1) c = 0 := by rw [ind_zero (by omega)]
  change 0 < (AF : ℚ) / 12 * ind (F - 1) F c + ind F (Q - 1) c +
    (1 - (AQ : ℚ) / 12) * ind (Q - 1) Q c at h
  rw [e1, e2, e3] at h
  norm_num at h

lemma xt_fold_pos {n P F Q AP AF AQ c : ℕ} (hP : AP ≤ 12) (hF : AF ≤ 12)
    (h : 0 < (xt n P F Q AP AF AQ).fold c) :
    (c = P ∧ AP < 12) ∨ (P < c ∧ c ≤ F - 1) ∨ (c = F ∧ AF < 12) := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3⟩ := hn
  have e1 : (1 - (AP : ℚ) / 12) * ind (P - 1) P c = 0 := by
    rcases lt_or_eq_of_le hP with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e3 : (1 - (AF : ℚ) / 12) * ind (F - 1) F c = 0 := by
    rcases lt_or_eq_of_le hF with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e2 : ind P (F - 1) c = 0 := by rw [ind_zero (by omega)]
  change 0 < (1 - (AP : ℚ) / 12) * ind (P - 1) P c + ind P (F - 1) c +
    (1 - (AF : ℚ) / 12) * ind (F - 1) F c at h
  rw [e1, e2, e3] at h
  norm_num at h

/-! ### What has to be checked for each deck size -/

/-- The signs of `z(d)` and `w(d)` that make `y_n` a best reply: the second player calls above `n - λ = (n+2)/3`,
folds below, bets after a check below `μ + 1 = (n+5)/6` and above `n - ν = (n+1)/2`, and checks
between. -/
def ZW (n P F Q AP AF AQ d : ℕ) : Prop :=
  (n + 2 < 3 * d → zI n P Q AP AQ d ≤ 0) ∧ (3 * d < n + 5 → 0 ≤ zI n P Q AP AQ d) ∧
    (6 * d < n + 5 ∨ n + 1 < 2 * d → wI n P F Q AP AF AQ d ≤ 0) ∧
    (n < 6 * d + 1 ∧ 2 * d < n + 3 → 0 ≤ wI n P F Q AP AF AQ d)

/-- The cards are ordered, the probabilities are probabilities, and `y_n` is a best reply. -/
def Fits (n P F Q AP AF AQ : ℕ) : Prop :=
  1 ≤ P ∧ P < F ∧ F < Q ∧ Q ≤ n ∧ AP ≤ 12 ∧ AF ≤ 12 ∧ AQ ≤ 12 ∧
    ∀ d, 1 ≤ d → d ≤ n → ZW n P F Q AP AF AQ d

/-- Each action of the strategy is used only where Lemma 2 (`Kuhn.his`, with
`X = ⌊μ⌋ = ⌊(n-1)/6⌋` and `Y = ⌊ν⌋ = ⌊(n-1)/2⌋`) makes it a best action against `y_n`. -/
def FitsB (n P F Q AP AF AQ : ℕ) : Prop :=
  (∀ c, 1 ≤ c → c ≤ n → ((0 < c ∧ c ≤ P - 1) ∨ (c = P ∧ 0 < AP) ∨ (c = Q ∧ 0 < AQ) ∨ Q < c) →
      c ≤ (n - 1) / 6 + 1 ∨ n < c + (n - 1) / 2) ∧
    (∀ c, 1 ≤ c → c ≤ n → ((c = F ∧ 0 < AF) ∨ (F < c ∧ c ≤ Q - 1) ∨ (c = Q ∧ AQ < 12)) →
      (n - 1) / 6 + 2 ≤ c) ∧
    (∀ c, 1 ≤ c → c ≤ n → ((c = P ∧ AP < 12) ∨ (P < c ∧ c ≤ F - 1) ∨ (c = F ∧ AF < 12)) →
      c + (n - 1) / 2 < n)

/-! ### The checks, one residue `r = n mod 18` at a time, for every `ℓ` -/

set_option maxHeartbeats 4000000 in
lemma case0 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 0) :
    Fits (18 * ℓ + 0) (2 * ℓ + 0) (6 * ℓ + 1) (12 * ℓ + 1) 9 9 3 ∧
      (7 ≤ 18 * ℓ + 0 → FitsB (18 * ℓ + 0) (2 * ℓ + 0) (6 * ℓ + 1) (12 * ℓ + 1) 9 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case1 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 1) :
    Fits (18 * ℓ + 1) (2 * ℓ + 0) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0 ∧
      (7 ≤ 18 * ℓ + 1 → FitsB (18 * ℓ + 1) (2 * ℓ + 0) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case2 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 2) :
    Fits (18 * ℓ + 2) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 1 9 3 ∧
      (7 ≤ 18 * ℓ + 2 → FitsB (18 * ℓ + 2) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 1 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case3 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 3) :
    Fits (18 * ℓ + 3) (2 * ℓ + 0) (6 * ℓ + 2) (12 * ℓ + 3) 12 4 0 ∧
      (7 ≤ 18 * ℓ + 3 → FitsB (18 * ℓ + 3) (2 * ℓ + 0) (6 * ℓ + 2) (12 * ℓ + 3) 12 4 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case4 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 4) :
    Fits (18 * ℓ + 4) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 3 3 9 ∧
      (7 ≤ 18 * ℓ + 4 → FitsB (18 * ℓ + 4) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 3 3 9) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case5 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 5) :
    Fits (18 * ℓ + 5) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 4 0 0 ∧
      (7 ≤ 18 * ℓ + 5 → FitsB (18 * ℓ + 5) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 4 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case6 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 6) :
    Fits (18 * ℓ + 6) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 5 9 3 ∧
      (7 ≤ 18 * ℓ + 6 → FitsB (18 * ℓ + 6) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 5 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case7 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 7) :
    Fits (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0 ∧
      (7 ≤ 18 * ℓ + 7 → FitsB (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case8 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 8) :
    Fits (18 * ℓ + 8) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 9 9 3 ∧
      (7 ≤ 18 * ℓ + 8 → FitsB (18 * ℓ + 8) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 9 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case9 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 9) :
    Fits (18 * ℓ + 9) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 12 8 0 ∧
      (7 ≤ 18 * ℓ + 9 → FitsB (18 * ℓ + 9) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 12 8 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case10 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 10) :
    Fits (18 * ℓ + 10) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 8) 11 3 9 ∧
      (7 ≤ 18 * ℓ + 10 → FitsB (18 * ℓ + 10) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 8) 11 3 9) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case11 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 11) :
    Fits (18 * ℓ + 11) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 8) 12 0 0 ∧
      (7 ≤ 18 * ℓ + 11 → FitsB (18 * ℓ + 11) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 8) 12 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case12 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 12) :
    Fits (18 * ℓ + 12) (2 * ℓ + 2) (6 * ℓ + 5) (12 * ℓ + 9) 1 9 3 ∧
      (7 ≤ 18 * ℓ + 12 → FitsB (18 * ℓ + 12) (2 * ℓ + 2) (6 * ℓ + 5) (12 * ℓ + 9) 1 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case13 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 13) :
    Fits (18 * ℓ + 13) (2 * ℓ + 1) (6 * ℓ + 5) (12 * ℓ + 10) 12 0 0 ∧
      (7 ≤ 18 * ℓ + 13 → FitsB (18 * ℓ + 13) (2 * ℓ + 1) (6 * ℓ + 5) (12 * ℓ + 10) 12 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case14 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 14) :
    Fits (18 * ℓ + 14) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 5 9 3 ∧
      (7 ≤ 18 * ℓ + 14 → FitsB (18 * ℓ + 14) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 5 9 3) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case15 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 15) :
    Fits (18 * ℓ + 15) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 8 8 0 ∧
      (7 ≤ 18 * ℓ + 15 → FitsB (18 * ℓ + 15) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 8 8 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case16 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 16) :
    Fits (18 * ℓ + 16) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 7 3 9 ∧
      (7 ≤ 18 * ℓ + 16 → FitsB (18 * ℓ + 16) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 7 3 9) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
lemma case17 (ℓ : ℕ) (h4 : 4 ≤ 18 * ℓ + 17) :
    Fits (18 * ℓ + 17) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 8 0 0 ∧
      (7 ≤ 18 * ℓ + 17 → FitsB (18 * ℓ + 17) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 8 0 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun d hd1 hdn => ?_⟩,
    fun h7 => ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW zI wI H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma fits {n : ℕ} (hn : 4 ≤ n) :
    Fits n (Pc n) (Fc n) (Qc n) (aP12 (n % 18)) (aF12 (n % 18)) (aQ12 (n % 18)) ∧
      (7 ≤ n → FitsB n (Pc n) (Fc n) (Qc n) (aP12 (n % 18)) (aF12 (n % 18)) (aQ12 (n % 18))) := by
  obtain ⟨ℓ, r, hr, rfl⟩ : ∃ ℓ r, r < 18 ∧ n = 18 * ℓ + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  have e1 : (18 * ℓ + r) / 18 = ℓ := by omega
  have e2 : (18 * ℓ + r) % 18 = r := by omega
  simp only [Pc, Fc, Qc, e1, e2]
  interval_cases r
  exacts [case0 ℓ hn, case1 ℓ hn, case2 ℓ hn, case3 ℓ hn, case4 ℓ hn, case5 ℓ hn, case6 ℓ hn,
    case7 ℓ hn, case8 ℓ hn, case9 ℓ hn, case10 ℓ hn, case11 ℓ hn, case12 ℓ hn, case13 ℓ hn,
    case14 ℓ hn, case15 ℓ hn, case16 ℓ hn, case17 ℓ hn]

end KNGaps.KuhnXhat
