import KuhnLean.Kuhn.Value

/-!
# Theorem 4: the bet 1, every deck size `n ≥ 3`

For the bet `β = 1` and every `n ≥ 3`, `n(n-1)` times the value of the game is
`N(n) = κ - n(n+1)/18`, where `κ` is `1/2, 1/9, 1/2, 1/3, 11/18, 1/3` as `n ≡ 0, …, 5 (mod 6)`;
the strategy `y_n` of the second player is optimal.

* For `n ≥ 7 = n₀(1)` this is Theorem 1 with `β = 1` (`valueSum_one` evaluates the value there), and
  `x_n` is an optimal strategy of the first player.
* For `n = 3, …, 6` it is a finite exact computation, in which the strategy `x̂_n` of the paper
  (Table 2, and Kuhn's strategy for `n = 3`) is an optimal strategy of the first player.

The optimality of `x̂_n` for `n ≥ 7` rests on the paper's computer-assisted checks and is not
proved here.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `κ` as `n ≡ 0, …, 5 (mod 6)`. -/
def kappa1 : ℕ → K
  | 0 => 1 / 2
  | 1 => 1 / 9
  | 2 => 1 / 2
  | 3 => 1 / 3
  | 4 => 11 / 18
  | _ => 1 / 3

/-- `N(n) = κ - n(n+1)/18`, `n(n-1)` times the value for the bet 1. -/
def N1 (n : ℕ) : K := kappa1 (n % 6) - (n : K) * (n + 1) / 18

/-- The betting probabilities of `x̂_n` for `n = 3, …, 6`. -/
def xhatBet (n c : ℕ) : K :=
  if n = 4 then (if c = 1 then 1 / 4 else if c = 4 then 3 / 4 else 0)
  else if n = 5 then (if c = 1 then 1 / 3 else if c = 5 then 1 else 0)
  else if n = 6 then (if c = 1 then 5 / 12 else if c = 5 then 1 / 4 else if c = 6 then 1 else 0)
  else 0

/-- The probabilities of checking and calling of `x̂_n` for `n = 3, …, 6`. -/
def xhatCall (n c : ℕ) : K :=
  if n = 3 then (if c = 2 then 1 / 3 else if c = 3 then 1 else 0)
  else if n = 4 then (if c = 2 then 1 / 4 else if c = 3 then 1 else if c = 4 then 1 / 4 else 0)
  else if n = 5 then (if c = 3 then 1 else if c = 4 then 1 else 0)
  else if n = 6 then (if c = 3 then 3 / 4 else if c = 4 then 1 else if c = 5 then 3 / 4 else 0)
  else 0

/-- The strategy `x̂_n` of the first player for `n = 3, …, 6`; he checks and folds with the rest
of the probability. -/
def xhat (n : ℕ) : First K :=
  ⟨xhatBet n, xhatCall n, fun c => 1 - xhatBet n c - xhatCall n c⟩

section finite

lemma fs_Icc_1_3 : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
lemma fs_Icc_1_4 : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
lemma fs_Icc_1_5 : Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
lemma fs_Icc_1_6 : Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
lemma fs_Ico_1_2 : Ico 1 2 = ({1} : Finset ℕ) := by decide
lemma fs_Ico_1_3 : Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
lemma fs_Ico_1_4 : Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
lemma fs_Ico_1_5 : Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
lemma fs_Ico_1_6 : Ico 1 6 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
lemma fs_Ioc_1_3 : Ioc 1 3 = ({2, 3} : Finset ℕ) := by decide
lemma fs_Ioc_2_3 : Ioc 2 3 = ({3} : Finset ℕ) := by decide
lemma fs_Ioc_1_4 : Ioc 1 4 = ({2, 3, 4} : Finset ℕ) := by decide
lemma fs_Ioc_2_4 : Ioc 2 4 = ({3, 4} : Finset ℕ) := by decide
lemma fs_Ioc_3_4 : Ioc 3 4 = ({4} : Finset ℕ) := by decide
lemma fs_Ioc_1_5 : Ioc 1 5 = ({2, 3, 4, 5} : Finset ℕ) := by decide
lemma fs_Ioc_2_5 : Ioc 2 5 = ({3, 4, 5} : Finset ℕ) := by decide
lemma fs_Ioc_3_5 : Ioc 3 5 = ({4, 5} : Finset ℕ) := by decide
lemma fs_Ioc_4_5 : Ioc 4 5 = ({5} : Finset ℕ) := by decide
lemma fs_Ioc_1_6 : Ioc 1 6 = ({2, 3, 4, 5, 6} : Finset ℕ) := by decide
lemma fs_Ioc_2_6 : Ioc 2 6 = ({3, 4, 5, 6} : Finset ℕ) := by decide
lemma fs_Ioc_3_6 : Ioc 3 6 = ({4, 5, 6} : Finset ℕ) := by decide
lemma fs_Ioc_4_6 : Ioc 4 6 = ({5, 6} : Finset ℕ) := by decide
lemma fs_Ioc_5_6 : Ioc 5 6 = ({6} : Finset ℕ) := by decide

end finite

section bet1

variable [FloorRing K]

/-- `y_n` is a strategy for every bet and every deck. -/
lemma yn_isSecond {n : ℕ} {β : K} (hβ : 0 < β) (hn : 1 ≤ n) : IsSecond n (yn n β) := by
  intro d _
  have hm : (0 : K) ≤ n - 1 := by
    have : (1 : K) ≤ n := by exact_mod_cast hn
    linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hμ0 : 0 ≤ mu n β := by unfold mu; exact div_nonneg (mul_nonneg hβ.le hm) (by positivity)
  have hν0 : 0 ≤ nu n β := by unfold nu; exact div_nonneg hm h1β.le
  have hsum : mu n β + nu n β ≤ n := by
    have e : mu n β + nu n β = ((n : K) - 1) - ((n : K) - 1) * β / (2 + β) := by
      unfold mu nu; field_simp; ring
    have : 0 ≤ ((n : K) - 1) * β / (2 + β) := by positivity
    linarith
  refine ⟨ov_nonneg _ _ _, ov_le_one _ _ _, add_nonneg (ov_nonneg _ _ _) (ov_nonneg _ _ _), ?_⟩
  change ov 0 (mu n β) d + ov ((n : K) - nu n β) n d ≤ 1
  have := ov_add hμ0 (by linarith : mu n β ≤ (n : K) - nu n β) d
  have := ov_add (by linarith : 0 ≤ (n : K) - nu n β) (by linarith : (n : K) - nu n β ≤ n) d
  linarith [ov_nonneg (mu n β) ((n : K) - nu n β) d, ov_le_one (0 : K) n d]

/-- For `n ≥ 1` and the bet 1, the value of Theorem 1 is `N(n)`. -/
lemma valueSum_one {n : ℕ} (hn : 1 ≤ n) : valueSum n (1 : K) = N1 n := by
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  have h6 : Int.fract (mu n (1 : K)) = (((n + 5) % 6 : ℕ) : K) / 6 := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, (((n + 5) / 6 : ℕ) : ℤ) - 1, ?_⟩
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast Nat.mod_lt _ (by norm_num)
    · have e := Nat.div_add_mod (n + 5) 6
      have e' : (6 : K) * ((n + 5) / 6 : ℕ) + ((n + 5) % 6 : ℕ) = n + 5 := by exact_mod_cast e
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      unfold mu
      linear_combination -e' / 6
  have h2 : Int.fract (nu n (1 : K)) = (((n + 1) % 2 : ℕ) : K) / 2 := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, (((n + 1) / 2 : ℕ) : ℤ) - 1, ?_⟩
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast Nat.mod_lt _ (by norm_num)
    · have e := Nat.div_add_mod (n + 1) 2
      have e' : (2 : K) * ((n + 1) / 2 : ℕ) + ((n + 1) % 2 : ℕ) = n + 1 := by exact_mod_cast e
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      unfold nu
      linear_combination -e' / 2
  rw [valueSum, h6, h2, N1, show (n + 5) % 6 = (n % 6 + 5) % 6 by omega,
    show (n + 1) % 2 = (n % 6 + 1) % 2 by omega]
  have hr := Nat.mod_lt n (show 0 < 6 by norm_num)
  generalize n % 6 = r at hr ⊢
  interval_cases r <;> norm_num [kappa1] <;> ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma upper_3 : ∑ c ∈ Icc 1 3, Mx 3 (1 : K) (yn 3 1) c = N1 3 := by
  simp [Mx, WB, WK, WF, lo, hi, yn, ov, lam, mu, nu, N1, kappa1, fs_Icc_1_3, fs_Icc_1_4,
    fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma lower_3 :
    payoff 3 (1 : K) (xhat 3) never + ∑ d ∈ Icc 1 3, Mn 3 1 (xhat 3) d = N1 3 := by
  simp [payoff, dealPayoff, showdown, never, Mn, zz, ww, lo, hi, xhat, xhatBet, xhatCall, N1,
    kappa1, fs_Icc_1_3, fs_Icc_1_4, fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma upper_4 : ∑ c ∈ Icc 1 4, Mx 4 (1 : K) (yn 4 1) c = N1 4 := by
  simp [Mx, WB, WK, WF, lo, hi, yn, ov, lam, mu, nu, N1, kappa1, fs_Icc_1_3, fs_Icc_1_4,
    fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma lower_4 :
    payoff 4 (1 : K) (xhat 4) never + ∑ d ∈ Icc 1 4, Mn 4 1 (xhat 4) d = N1 4 := by
  simp [payoff, dealPayoff, showdown, never, Mn, zz, ww, lo, hi, xhat, xhatBet, xhatCall, N1,
    kappa1, fs_Icc_1_3, fs_Icc_1_4, fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma upper_5 : ∑ c ∈ Icc 1 5, Mx 5 (1 : K) (yn 5 1) c = N1 5 := by
  simp [Mx, WB, WK, WF, lo, hi, yn, ov, lam, mu, nu, N1, kappa1, fs_Icc_1_3, fs_Icc_1_4,
    fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma lower_5 :
    payoff 5 (1 : K) (xhat 5) never + ∑ d ∈ Icc 1 5, Mn 5 1 (xhat 5) d = N1 5 := by
  simp [payoff, dealPayoff, showdown, never, Mn, zz, ww, lo, hi, xhat, xhatBet, xhatCall, N1,
    kappa1, fs_Icc_1_3, fs_Icc_1_4, fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma upper_6 : ∑ c ∈ Icc 1 6, Mx 6 (1 : K) (yn 6 1) c = N1 6 := by
  simp [Mx, WB, WK, WF, lo, hi, yn, ov, lam, mu, nu, N1, kappa1, fs_Icc_1_3, fs_Icc_1_4,
    fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in -- evaluating every card sum exactly takes long
lemma lower_6 :
    payoff 6 (1 : K) (xhat 6) never + ∑ d ∈ Icc 1 6, Mn 6 1 (xhat 6) d = N1 6 := by
  simp [payoff, dealPayoff, showdown, never, Mn, zz, ww, lo, hi, xhat, xhatBet, xhatCall, N1,
    kappa1, fs_Icc_1_3, fs_Icc_1_4, fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6]
  norm_num [max_def, min_def]

/-- The upper bound for `n = 3, …, 6`: the most the first player can win against `y_n`. -/
lemma small_upper {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) :
    ∑ c ∈ Icc 1 n, Mx n (1 : K) (yn n 1) c = N1 n := by
  interval_cases n
  exacts [upper_3, upper_4, upper_5, upper_6]

/-- The lower bound for `n = 3, …, 6`: what `x̂_n` guarantees. -/
lemma small_lower {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) :
    payoff n (1 : K) (xhat n) never + ∑ d ∈ Icc 1 n, Mn n 1 (xhat n) d = N1 n := by
  interval_cases n
  exacts [lower_3, lower_4, lower_5, lower_6]

set_option linter.unusedSimpArgs false in
lemma xhat_isFirst {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) : IsFirst n (xhat (K := K) n) := by
  interval_cases n <;>
  · intro c hc
    simp only [fs_Icc_1_3, fs_Icc_1_4, fs_Icc_1_5, fs_Icc_1_6,
    fs_Ico_1_2, fs_Ico_1_3, fs_Ico_1_4, fs_Ico_1_5, fs_Ico_1_6, fs_Ioc_1_3, fs_Ioc_2_3,
    fs_Ioc_1_4, fs_Ioc_2_4, fs_Ioc_3_4, fs_Ioc_1_5, fs_Ioc_2_5, fs_Ioc_3_5, fs_Ioc_4_5,
    fs_Ioc_1_6, fs_Ioc_2_6, fs_Ioc_3_6, fs_Ioc_4_6, fs_Ioc_5_6, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [xhat, xhatBet, xhatCall]

/-- Theorem 4: for the bet 1 and every `n ≥ 3`, `n(n-1)` times the value is `N(n)`; `y_n` is an
optimal strategy of the second player, and the first player has a strategy that guarantees
`N(n)`. -/
theorem theorem4 {n : ℕ} (hn : 3 ≤ n) :
    IsSecond n (yn n (1 : K)) ∧ (∀ x, IsFirst n x → payoff n (1 : K) x (yn n 1) ≤ N1 n) ∧
      ∃ x : First K, IsFirst n x ∧ ∀ y, IsSecond n y → N1 n ≤ payoff n (1 : K) x y := by
  refine ⟨yn_isSecond one_pos (by omega), ?_⟩
  rcases le_or_gt 7 n with h7 | h7
  · have hn0 : n0 (1 : K) ≤ n := by
      have : (7 : K) ≤ n := by exact_mod_cast h7
      unfold n0
      rw [max_le_iff]
      constructor <;> norm_num <;> linarith
    obtain ⟨hx, -, s1, s2, hv⟩ := theorem1 (one_pos (α := K)) hn0
    rw [valueSum_one (by omega)] at hv
    exact ⟨fun x hx' => hv ▸ s1 x hx', xn n 1, hx, fun y hy => hv ▸ s2 y hy⟩
  · refine ⟨fun x hx => ?_, xhat n, xhat_isFirst hn (by omega), fun y hy => ?_⟩
    · rw [← small_upper (K := K) hn (by omega)]; exact payoff_le_Mx _ hx
    · rw [← small_lower (K := K) hn (by omega)]; exact Mn_le_payoff _ hy

/-- Theorem 4 for `n = 3, …, 6`, with the strategy `x̂_n` of the paper. -/
theorem theorem4_xhat {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) :
    IsFirst n (xhat (K := K) n) ∧ ∀ y, IsSecond n y → N1 n ≤ payoff n (1 : K) (xhat n) y :=
  ⟨xhat_isFirst h3 h6, fun y hy => by
    rw [← small_lower (K := K) h3 h6]; exact Mn_le_payoff _ hy⟩

end bet1

end Kuhn
