import KuhnLean.Kuhn.Pure
import KuhnLean.KNGaps.KuhnWorth2Arith

/-!
# Theorem `thm:worth2` and Corollary `cor:worth2` of the Kuhn paper

Bet 1.  `V₂(n)` is the least to which the second player can hold the first with a strategy that
never randomises.  The statement is a certificate:

* `worth2_lower`: against every pure strategy `y` of the second player, the first player has a
  strategy (the pure best reply `bestX`) that wins at least `n(n-1)V₂(n)` summed over the deals;
* `worth2_upper`: the pure strategy `ystar n` of the theorem holds the first player to `n(n-1)V₂(n)`.

The proof follows Section `sec:pw2`: Lemma `lem:threshold` and Lemma `lem:twoblocks` reduce every
pure strategy to a reduced one `(C, μ, ν)` card by card (`Mx_yred_le`), and the integer bound
over the reduced strategies is in `KuhnWorth2Arith`.
-/

namespace KNGaps.KuhnWorth2

open Finset Kuhn KNGaps.KuhnWorth2Arith

/-- The reduced pure strategy `(C, μ, ν)`: the second player calls with the `C` highest cards and, after a
check, bets with the `μ` lowest and the `ν` highest cards. -/
def yred (n C μ ν : ℕ) : Second ℚ := ⟨ind (n - C) n, fun d => ind 0 μ d + ind (n - ν) n d⟩

lemma yred_pure {n C μ ν : ℕ} (h : μ + ν ≤ n) : IsPure2 n (yred n C μ ν) := by
  intro d _
  refine ⟨ind_01 _ _ _, ?_⟩
  simp only [yred, ind]
  split_ifs <;> first | omega | norm_num

lemma yred_isSecond {n C μ ν : ℕ} (h : μ + ν ≤ n) : IsSecond n (yred n C μ ν) := by
  intro d hd
  obtain ⟨h1, h2⟩ := yred_pure (C := C) h d hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [h1, h2] <;> norm_num

lemma lo_add (f g : ℕ → ℚ) (c : ℕ) : lo (fun d => f d + g d) c = lo f c + lo g c := by
  unfold lo; exact sum_add_distrib

lemma hi_add (n : ℕ) (f g : ℕ → ℚ) (c : ℕ) :
    hi n (fun d => f d + g d) c = hi n f c + hi n g c := by
  unfold hi; exact sum_add_distrib

lemma Mx_yred {n C μ ν c : ℕ} (hc : c ∈ Icc 1 n) (hC : C ≤ n) (hτ : μ + ν ≤ n) :
    Mx n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 + phiC n C μ ν c : ℤ) : ℚ) := by
  rw [mem_Icc] at hc
  have eB : WB n 1 (yred n C μ ν) c = (((n : ℤ) - 1 + ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℤ)
      - 3 * ((min n n - max c (n - C) : ℕ) : ℤ) : ℤ) : ℚ) := by
    simp only [WB, yred, lo_ind, hi_ind]; push_cast; ring
  have eK : WK n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 +
      (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) + ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) -
      (((min n μ - max c 0 : ℕ) : ℤ) + ((min n n - max c (n - ν) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WK, yred, lo_add, hi_add, lo_ind, hi_ind]; push_cast; ring
  have eF : WF n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 -
      2 * (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) +
        ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WF, yred, lo_add, lo_ind]; push_cast; ring
  have k1 : ((n : ℤ) - 1 + ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℤ)
      - 3 * ((min n n - max c (n - C) : ℕ) : ℤ)) =
      2 * (c : ℤ) - n - 1 + max (2 * (n : ℤ) - 3 * C - 2 * c) (2 * (c : ℤ) - 2 * n + C - 1) := by
    omega
  have k2 : max (2 * (c : ℤ) - n - 1 +
      (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) + ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) -
      (((min n μ - max c 0 : ℕ) : ℤ) + ((min n n - max c (n - ν) : ℕ) : ℤ)))
      (2 * (c : ℤ) - n - 1 - 2 * (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) +
        ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ))) =
      2 * (c : ℤ) - n - 1 + max (aZ n μ ν c + aZ n μ ν (c + 1) - (μ + ν)) (-2 * aZ n μ ν c) := by
    have t1 : (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ)) = min ((c : ℤ) - 1) μ := by omega
    have t2 : (((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) = max 0 ((c : ℤ) - 1 - (n - ν)) := by
      omega
    have t3 : (((min n μ - max c 0 : ℕ) : ℤ)) = max 0 ((μ : ℤ) - c) := by omega
    have t4 : (((min n n - max c (n - ν) : ℕ) : ℤ)) = n - max (c : ℤ) (n - ν) := by omega
    rw [t1, t2, t3, t4]
    unfold aZ
    omega
  unfold Mx
  rw [eB, eK, eF, ← Int.cast_max, ← Int.cast_max, k2, k1]
  unfold phiC
  push_cast
  rw [max_add_add_left]

lemma sum_lin (n : ℕ) : ∑ c ∈ Icc 1 n, ((2 * (c : ℤ) - n - 1 : ℤ) : ℚ) = 0 := by
  have h : ∀ m : ℕ, ∑ c ∈ Icc 1 m, (2 * (c : ℚ)) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  push_cast
  rw [sum_sub_distrib, sum_sub_distrib, h]
  simp; ring

lemma sum_Mx_yred {n C μ ν : ℕ} (hC : C ≤ n) (hτ : μ + ν ≤ n) :
    ∑ c ∈ Icc 1 n, Mx n 1 (yred n C μ ν) c = (Phi n C μ ν : ℚ) := by
  rw [sum_congr rfl fun c hc => Mx_yred hc hC hτ]
  unfold Phi
  push_cast
  rw [sum_add_distrib]
  have := sum_lin n
  push_cast at this
  rw [this, zero_add]

/-! ## Lemmas `lem:threshold` and `lem:twoblocks`: reduction to the reduced strategies -/

lemma lo_card {n : ℕ} (f : ℕ → ℚ) (hf : ∀ d ∈ Icc 1 n, f d = 0 ∨ f d = 1) {c : ℕ}
    (hc : c ≤ n + 1) : lo f c = (((Ico 1 c).filter (fun d => f d = 1)).card : ℚ) := by
  unfold lo
  rw [← sum_boole]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Ico] at hd
  rcases hf d (mem_Icc.2 ⟨hd.1, by omega⟩) with h | h <;> simp [h]

lemma hi_card {n : ℕ} (f : ℕ → ℚ) (hf : ∀ d ∈ Icc 1 n, f d = 0 ∨ f d = 1) (c : ℕ) :
    hi n f c = (((Ioc c n).filter (fun d => f d = 1)).card : ℚ) := by
  unfold hi
  rw [← sum_boole]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Ioc] at hd
  rcases hf d (mem_Icc.2 ⟨by omega, hd.2⟩) with h | h <;> simp [h]

lemma lo_split {n : ℕ} (f : ℕ → ℚ) {c : ℕ} (hc : c ∈ Icc 1 n) :
    lo f c + f c + hi n f c = lo f (n + 1) := by
  rw [mem_Icc] at hc
  unfold lo hi
  have e : Ioc c n = Ico (c + 1) (n + 1) := by ext; simp only [mem_Ioc, mem_Ico]; omega
  rw [← sum_Ico_succ_top hc.1, e, sum_Ico_consecutive _ (by omega : 1 ≤ c + 1) (by omega : c + 1 ≤ n + 1)]

lemma card_lo_le (p : ℕ → Prop) [DecidablePred p] (c : ℕ) :
    ((Ico 1 c).filter p).card ≤ c - 1 :=
  (card_filter_le _ _).trans (by simp)

lemma card_hi_le (p : ℕ → Prop) [DecidablePred p] (n c : ℕ) :
    ((Ioc c n).filter p).card ≤ n - c :=
  (card_filter_le _ _).trans (by simp)

/-- Lemmas `lem:threshold` and `lem:twoblocks`: every pure strategy of the second player can be
replaced by a reduced one `(C, μ, ν)` with `ν - 3μ ∈ {-2, -1, 0, 1}` without increasing the first
player's best payoff at any card. -/
theorem Mx_yred_le {n : ℕ} (y : Second ℚ) (hy : IsPure2 n y) :
    ∃ C μ ν : ℕ, C ≤ n ∧ μ + ν ≤ n ∧ 3 * μ ≤ ν + 2 ∧ ν ≤ 3 * μ + 1 ∧
      ∀ c ∈ Icc 1 n, Mx n 1 (yred n C μ ν) c ≤ Mx n 1 y c := by
  have hγ : ∀ d ∈ Icc 1 n, y.call d = 0 ∨ y.call d = 1 := fun d hd => (hy d hd).1
  have hη : ∀ d ∈ Icc 1 n, y.bet d = 0 ∨ y.bet d = 1 := fun d hd => (hy d hd).2
  set C := ((Ico 1 (n + 1)).filter (fun d => y.call d = 1)).card with hCdef
  set T := ((Ico 1 (n + 1)).filter (fun d => y.bet d = 1)).card with hTdef
  have hCn : C ≤ n := (card_lo_le _ _).trans (by omega)
  have hTn : T ≤ n := (card_lo_le _ _).trans (by omega)
  refine ⟨C, (T + 2) / 4, T - (T + 2) / 4, hCn, by omega, by omega, by omega, fun c hc => ?_⟩
  have hc' := mem_Icc.1 hc
  have hCq : lo y.call (n + 1) = C := lo_card _ hγ le_rfl
  have hTq : lo y.bet (n + 1) = T := lo_card _ hη le_rfl
  -- the call side (Lemma `lem:threshold`)
  have hB : WB n 1 (yred n C ((T + 2) / 4) (T - (T + 2) / 4)) c ≤ WB n 1 y c := by
    have e1 := lo_card _ hγ (show c ≤ n + 1 by omega)
    have e2 := hi_card _ hγ c
    have e3 := lo_split y.call hc
    have b1 := card_lo_le (fun d => y.call d = 1) c
    have b2 := card_hi_le (fun d => y.call d = 1) n c
    set g := ((Ico 1 c).filter (fun d => y.call d = 1)).card
    set h := ((Ioc c n).filter (fun d => y.call d = 1)).card
    have eB : WB n 1 (yred n C ((T + 2) / 4) (T - (T + 2) / 4)) c =
        (((n : ℤ) - 1 + ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℤ)
        - 3 * ((min n n - max c (n - C) : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [WB, yred, lo_ind, hi_ind]; push_cast; ring
    have eB' : WB n 1 y c = (((n : ℤ) - 1 + g - 3 * h : ℤ) : ℚ) := by
      simp only [WB, e1, e2]; push_cast; ring
    rw [eB, eB']
    rcases hγ c hc with hc0 | hc1
    · rw [hc0, e1, e2, hCq] at e3
      have : g + h = C := by exact_mod_cast (show (g : ℚ) + h = C by linarith)
      exact_mod_cast (show _ ≤ _ by omega)
    · rw [hc1, e1, e2, hCq] at e3
      have : g + 1 + h = C := by exact_mod_cast (show (g : ℚ) + 1 + h = C by linarith)
      exact_mod_cast (show _ ≤ _ by omega)
  -- the betting side (Lemma `lem:twoblocks`)
  have hKF : max (WK n 1 (yred n C ((T + 2) / 4) (T - (T + 2) / 4)) c)
      (WF n 1 (yred n C ((T + 2) / 4) (T - (T + 2) / 4)) c) ≤
      max (WK n 1 y c) (WF n 1 y c) := by
    set μ := (T + 2) / 4
    set ν := T - (T + 2) / 4
    have e1 := lo_card _ hη (show c ≤ n + 1 by omega)
    have e2 := hi_card _ hη c
    have e3 := lo_split y.bet hc
    have b1 := card_lo_le (fun d => y.bet d = 1) c
    have b2 := card_hi_le (fun d => y.bet d = 1) n c
    set a := ((Ico 1 c).filter (fun d => y.bet d = 1)).card
    set h := ((Ioc c n).filter (fun d => y.bet d = 1)).card
    have eK : WK n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 +
        (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) + ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) -
        (((min n μ - max c 0 : ℕ) : ℤ) + ((min n n - max c (n - ν) : ℕ) : ℤ)) : ℤ) : ℚ) := by
      simp only [WK, yred, lo_add, hi_add, lo_ind, hi_ind]; push_cast; ring
    have eF : WF n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 -
        2 * (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) +
          ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) : ℤ) : ℚ) := by
      simp only [WF, yred, lo_add, lo_ind]; push_cast; ring
    have eK' : WK n 1 y c = ((2 * (c : ℤ) - n - 1 + a - h : ℤ) : ℚ) := by
      simp only [WK, e1, e2]; push_cast; ring
    have eF' : WF n 1 y c = ((2 * (c : ℤ) - n - 1 - 2 * a : ℤ) : ℚ) := by
      simp only [WF, e1]; push_cast; ring
    rw [eK, eF, eK', eF', ← Int.cast_max, ← Int.cast_max]
    rcases hη c hc with hc0 | hc1
    · rw [hc0, e1, e2, hTq] at e3
      have : a + h = T := by exact_mod_cast (show (a : ℚ) + h = T by linarith)
      exact_mod_cast (show _ ≤ _ by omega)
    · rw [hc1, e1, e2, hTq] at e3
      have : a + 1 + h = T := by exact_mod_cast (show (a : ℚ) + 1 + h = T by linarith)
      exact_mod_cast (show _ ≤ _ by omega)
  exact max_le_max hB hKF


/-! ## Theorem `thm:worth2` -/

/-- The pure strategy of Theorem `thm:worth2`. -/
def ystar (n : ℕ) : Second ℚ := yred n (KuhnWorth2Arith.star n).1 (KuhnWorth2Arith.star n).2.1 (KuhnWorth2Arith.star n).2.2

/-- Lower bound: against every pure strategy `y` of the second player, the first player's pure
best reply `bestX n 1 y` wins at least `n(n-1)V₂(n)` summed over the deals. -/
theorem worth2_lower {n : ℕ} (hn : 3 ≤ n) (y : Second ℚ) (hy : IsPure2 n y) :
    IsFirst n (bestX n 1 y) ∧ (V2 n : ℚ) ≤ payoff n 1 (bestX n 1 y) y := by
  refine ⟨bestX_isFirst y, ?_⟩
  rw [payoff_bestX]
  obtain ⟨C, μ, ν, hC, hτ, h1, h2, hle⟩ := Mx_yred_le y hy
  calc (V2 n : ℚ) ≤ (Phi n C μ ν : ℚ) := by exact_mod_cast Phi_lower hn hC hτ h1 h2
    _ = ∑ c ∈ Icc 1 n, Mx n 1 (yred n C μ ν) c := (sum_Mx_yred hC hτ).symm
    _ ≤ ∑ c ∈ Icc 1 n, Mx n 1 y c := sum_le_sum hle

/-- Upper bound: the pure strategy `ystar n` holds the first player to `n(n-1)V₂(n)`. -/
theorem worth2_upper {n : ℕ} (hn : 3 ≤ n) :
    IsSecond n (ystar n) ∧ IsPure2 n (ystar n) ∧
      ∀ x, IsFirst n x → payoff n 1 x (ystar n) ≤ (V2 n : ℚ) := by
  have hs := star_sum n hn
  refine ⟨yred_isSecond hs, yred_pure hs, fun x hx => ?_⟩
  calc payoff n 1 x (ystar n) ≤ ∑ c ∈ Icc 1 n, Mx n 1 (ystar n) c := payoff_le_Mx _ hx
    _ = (Phi n (KuhnWorth2Arith.star n).1 (KuhnWorth2Arith.star n).2.1 (KuhnWorth2Arith.star n).2.2 : ℚ) := sum_Mx_yred (star_C n hn) hs
    _ ≤ V2 n := by exact_mod_cast Phi_star hn

/-- Theorem `thm:worth2`, for `n ≥ 3`, `n ≠ 8`, `n = 6k + s`: `n(n-1)V₂(n) = -2k² + ε_s`, in
certificate form; the bound is attained by the strategy that calls with the `C` highest cards and
after a check bets with the `μ` lowest and `ν` highest cards, `(C, μ, ν) = starF k s`. -/
theorem thm_worth2 {n : ℕ} (hn : 3 ≤ n) (h8 : n ≠ 8) :
    (∀ y : Second ℚ, IsPure2 n y → ∃ x, IsFirst n x ∧
        ((-2 * ((n / 6 : ℕ) : ℤ) ^ 2 + eps ((n / 6 : ℕ) : ℤ) (n % 6) : ℤ) : ℚ) ≤ payoff n 1 x y) ∧
      ystar n = yred n (starF (n / 6) (n % 6)).1 (starF (n / 6) (n % 6)).2.1
        (starF (n / 6) (n % 6)).2.2 ∧
      IsSecond n (ystar n) ∧ IsPure2 n (ystar n) ∧
      ∀ x, IsFirst n x → payoff n 1 x (ystar n) ≤
        ((-2 * ((n / 6 : ℕ) : ℤ) ^ 2 + eps ((n / 6 : ℕ) : ℤ) (n % 6) : ℤ) : ℚ) := by
  have hV : V2 n = -2 * ((n / 6 : ℕ) : ℤ) ^ 2 + eps ((n / 6 : ℕ) : ℤ) (n % 6) := by
    unfold V2 V2f; simp [h8]
  rw [← hV]
  obtain ⟨u1, u2, u3⟩ := worth2_upper hn
  exact ⟨fun y hy => ⟨_, worth2_lower hn y hy⟩, by unfold ystar; rw [star_eq n h8], u1, u2, u3⟩

/-- Theorem `thm:worth2` for `n = 8`: `n(n-1)V₂(8) = -2`, attained with `(C, μ, ν) = (5, 1, 3)`. -/
theorem thm_worth2_eight :
    (∀ y : Second ℚ, IsPure2 8 y → ∃ x, IsFirst 8 x ∧ (-2 : ℚ) ≤ payoff 8 1 x y) ∧
      ystar 8 = yred 8 5 1 3 ∧ IsSecond 8 (ystar 8) ∧ IsPure2 8 (ystar 8) ∧
      ∀ x, IsFirst 8 x → payoff 8 1 x (ystar 8) ≤ -2 := by
  have hV : (V2 8 : ℚ) = -2 := by norm_num [V2]
  obtain ⟨u1, u2, u3⟩ := worth2_upper (n := 8) (by norm_num)
  refine ⟨fun y hy => ⟨_, hV ▸ worth2_lower (by norm_num) y hy⟩, by unfold ystar KuhnWorth2Arith.star; rfl, u1, u2, fun x hx => ?_⟩
  rw [← hV]; exact u3 x hx

/-! ## Corollary `cor:worth2` -/

/-- The affine functions of Table `tab:excess`, by `n mod 6`. -/
def excess (n : ℕ) : ℚ :=
  match n % 6 with
  | 0 => 2 * n / 9 - 1 / 2
  | 1 => 0
  | 2 => n / 9 + 29 / 18
  | 3 => 2 * n / 9 + 2 / 3
  | 4 => n / 3 + 1 / 6
  | _ => 5 * n / 18 - 1 / 18

/-- Corollary `cor:worth2`: `n(n-1)(V₂(n) - V(n)) = excess n` for `n ≥ 3`, `n ≠ 8`, and `3/2` for
`n = 8`; here `n(n-1)V(n) = N(n)` (`theorem4`). -/
theorem cor_worth2 {n : ℕ} (hn : 3 ≤ n) :
    (n ≠ 8 → (V2 n : ℚ) - N1 n = excess n) ∧ (n = 8 → (V2 n : ℚ) - N1 n = 3 / 2) := by
  refine ⟨fun h8 => ?_, fun h8 => ?_⟩
  · unfold V2 V2f N1 excess
    simp only [h8, ↓reduceIte]
    have e := Nat.div_add_mod n 6
    have hs : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    obtain ⟨k, hk⟩ : ∃ k, k = n / 6 := ⟨_, rfl⟩
    rw [← hk] at e ⊢
    interval_cases h : n % 6 <;> simp only [eps, kappa1] <;>
      (rw [← e]; push_cast; ring)
  · subst h8; norm_num [V2, N1, kappa1]

end KNGaps.KuhnWorth2
