import KuhnLean.Newman.Defs

/-!
# Newman's poker: the payoff, card by card and coordinate by coordinate

* `payoff_eq_D`: the payoff is `∑_c ∑_o σ c o · D o c`, where `D o c` is what the option `o` gains
  over checking with the card `c`, summed over her cards (`D 0 c = 0`).
* `payoff_le_BR`, `exists_pure_BR`: the most the first player can win against `γ` is
  `BR γ = ∑_c max_o D o c`, attained by a pure strategy (Lemma 1, second statement).
* `D_formula`: `D s c = 2(n - c) + s γ⁻ - (s + 2) γ⁺` (proof of Lemma 1).
* `payoff_sub`: the payoff is affine in each calling probability, with coefficient `H s j`;
  `H_pure` gives `H` for a pure strategy of the first player (proof of Lemma 3).
-/

namespace Newman

open Finset

variable {n b : ℕ}

/-- `V o c`: the payoff of the option `o` with the card `c`, summed over her cards. -/
def V (n : ℕ) (γ : ℕ → ℕ → ℚ) (o c : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 n, if c = j then 0 else optPay o c j (γ o j)

/-- `D o c`: what the option `o` gains over checking with the card `c`. -/
def D (n : ℕ) (γ : ℕ → ℕ → ℚ) (o c : ℕ) : ℚ := V n γ o c - V n γ 0 c

lemma D_zero (n : ℕ) (γ : ℕ → ℕ → ℚ) (c : ℕ) : D n γ 0 c = 0 := sub_self _

lemma payoff_eq_V (σ γ : ℕ → ℕ → ℚ) :
    payoff n b σ γ = ∑ c ∈ Icc 1 n, ∑ o ∈ range (b + 1), σ c o * V n γ o c := by
  unfold payoff V
  refine sum_congr rfl fun c _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma sgn_anti {c j : ℕ} (h : c ≠ j) : sgn j c = - sgn c j := by
  unfold sgn
  split_ifs <;> first | omega | norm_num

lemma sum_V0 (γ : ℕ → ℕ → ℚ) : ∑ c ∈ Icc 1 n, V n γ 0 c = 0 := by
  unfold V optPay
  simp only [ite_true]
  have h : ∑ c ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if c = j then (0 : ℚ) else sgn c j) =
      - ∑ c ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if c = j then (0 : ℚ) else sgn c j) := by
    conv_rhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : c = j
    · subst h; simp
    · rw [ite_F h, ite_F (Ne.symm h), sgn_anti h, neg_neg]
  linarith

/-- The payoff, card by card, as gains over checking. -/
lemma payoff_eq_D {σ : ℕ → ℕ → ℚ} (γ : ℕ → ℕ → ℚ) (hσ : IsStrat1 n b σ) :
    payoff n b σ γ = ∑ c ∈ Icc 1 n, ∑ o ∈ range (b + 1), σ c o * D n γ o c := by
  rw [payoff_eq_V]
  have h : ∀ c ∈ Icc 1 n, ∑ o ∈ range (b + 1), σ c o * V n γ o c =
      ∑ o ∈ range (b + 1), σ c o * D n γ o c + V n γ 0 c := by
    intro c hc
    unfold D
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, (hσ c hc).2]; ring
  rw [sum_congr rfl h, sum_add_distrib, sum_V0]; ring

/-! ### The best reply of the first player -/

lemma range_nonempty (b : ℕ) : (range (b + 1)).Nonempty := ⟨0, by simp⟩

/-- The largest gain over checking with the card `c`. -/
def Mx (n b : ℕ) (γ : ℕ → ℕ → ℚ) (c : ℕ) : ℚ := (range (b + 1)).sup' (range_nonempty b) (D n γ · c)

/-- The most that the first player can win against `γ`. -/
def BR (n b : ℕ) (γ : ℕ → ℕ → ℚ) : ℚ := ∑ c ∈ Icc 1 n, Mx n b γ c

lemma D_le_Mx (γ : ℕ → ℕ → ℚ) {o : ℕ} (ho : o ∈ range (b + 1)) (c : ℕ) : D n γ o c ≤ Mx n b γ c :=
  le_sup' (D n γ · c) ho

lemma Mx_nonneg (γ : ℕ → ℕ → ℚ) (c : ℕ) : 0 ≤ Mx n b γ c := by
  have := D_le_Mx (n := n) (b := b) γ (o := 0) (by simp) c
  rwa [D_zero] at this

lemma payoff_le_BR {σ : ℕ → ℕ → ℚ} (γ : ℕ → ℕ → ℚ) (hσ : IsStrat1 n b σ) :
    payoff n b σ γ ≤ BR n b γ := by
  rw [payoff_eq_D γ hσ, BR]
  refine sum_le_sum fun c hc => ?_
  calc ∑ o ∈ range (b + 1), σ c o * D n γ o c ≤ ∑ o ∈ range (b + 1), σ c o * Mx n b γ c :=
        sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (D_le_Mx γ ho c) ((hσ c hc).1 o ho)
    _ = Mx n b γ c := by rw [← sum_mul, (hσ c hc).2, one_mul]

/-- The pure strategy that plays `S c` with the card `c`. -/
def pureOf (S : ℕ → ℕ) : ℕ → ℕ → ℚ := fun c o => if o = S c then 1 else 0

lemma pureOf_strat {S : ℕ → ℕ} (hS : ∀ c ∈ Icc 1 n, S c ≤ b) : IsStrat1 n b (pureOf S) := by
  intro c hc
  refine ⟨fun o _ => by unfold pureOf; split_ifs <;> norm_num, ?_⟩
  unfold pureOf
  rw [sum_ite_eq' (range (b + 1)) (S c)]
  rw [ite_T (by simp; have := hS c hc; omega)]

lemma pureOf_pure (S : ℕ → ℕ) : IsPure1 n b (pureOf S) := by
  intro c _ o _; unfold pureOf; split_ifs <;> simp

lemma payoff_pureOf {S : ℕ → ℕ} (γ : ℕ → ℕ → ℚ) (hS : ∀ c ∈ Icc 1 n, S c ≤ b) :
    payoff n b (pureOf S) γ = ∑ c ∈ Icc 1 n, D n γ (S c) c := by
  rw [payoff_eq_D γ (pureOf_strat hS)]
  refine sum_congr rfl fun c hc => ?_
  unfold pureOf
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range (b + 1)) (S c), ite_T (by simp; have := hS c hc; omega)]

/-- A best option with each card. -/
noncomputable def argBest (n b : ℕ) (γ : ℕ → ℕ → ℚ) (c : ℕ) : ℕ :=
  Classical.choose (exists_max_image (range (b + 1)) (D n γ · c) (range_nonempty b))

lemma argBest_spec (γ : ℕ → ℕ → ℚ) (c : ℕ) :
    argBest n b γ c ∈ range (b + 1) ∧ D n γ (argBest n b γ c) c = Mx n b γ c := by
  have h := Classical.choose_spec (exists_max_image (range (b + 1)) (D n γ · c) (range_nonempty b))
  refine ⟨h.1, le_antisymm (D_le_Mx γ h.1 c) ?_⟩
  exact sup'_le _ _ fun o ho => h.2 o ho

lemma exists_pure_BR (γ : ℕ → ℕ → ℚ) :
    ∃ σ, IsStrat1 n b σ ∧ IsPure1 n b σ ∧ payoff n b σ γ = BR n b γ := by
  have hS : ∀ c ∈ Icc 1 n, argBest n b γ c ≤ b := fun c _ => by
    have := (argBest_spec (n := n) (b := b) γ c).1; simp at this; omega
  refine ⟨pureOf (argBest n b γ), pureOf_strat hS, pureOf_pure _, ?_⟩
  rw [payoff_pureOf γ hS, BR]
  exact sum_congr rfl fun c _ => (argBest_spec γ c).2

/-- A pure strategy is `pureOf` of its choices. -/
lemma pure_eq_pureOf {σ : ℕ → ℕ → ℚ} (hσ : IsStrat1 n b σ) (hp : IsPure1 n b σ) :
    ∃ S : ℕ → ℕ, (∀ c ∈ Icc 1 n, S c ≤ b) ∧ ∀ c ∈ Icc 1 n, ∀ o ∈ range (b + 1),
      σ c o = pureOf S c o := by
  have hex : ∀ c ∈ Icc 1 n, ∃ o ∈ range (b + 1), σ c o = 1 := by
    intro c hc
    by_contra h
    push_neg at h
    have : ∑ o ∈ range (b + 1), σ c o = 0 :=
      sum_eq_zero fun o ho => (hp c hc o ho).resolve_right (h o ho)
    rw [(hσ c hc).2] at this; norm_num at this
  classical
  let S : ℕ → ℕ := fun c => if h : c ∈ Icc 1 n then Classical.choose (hex c h) else 0
  have hSspec : ∀ c (hc : c ∈ Icc 1 n), S c ∈ range (b + 1) ∧ σ c (S c) = 1 := fun c hc => by
    have e : S c = Classical.choose (hex c hc) := by simp only [S]; exact dif_pos hc
    rw [e]; exact Classical.choose_spec (hex c hc)
  refine ⟨S, fun c hc => by have := (hSspec c hc).1; simp at this; omega, fun c hc o ho => ?_⟩
  unfold pureOf
  split_ifs with h
  · rw [h]; exact (hSspec c hc).2
  · have hsum := (hσ c hc).2
    rw [← add_sum_erase _ _ (hSspec c hc).1, (hSspec c hc).2] at hsum
    have hz : ∑ x ∈ (range (b + 1)).erase (S c), σ c x = 0 := by linarith
    have := (sum_eq_zero_iff_of_nonneg (fun x hx => (hσ c hc).1 x (mem_of_mem_erase hx))).1 hz o
      (mem_erase.2 ⟨h, ho⟩)
    exact this

lemma payoff_congr1 {σ σ' : ℕ → ℕ → ℚ} (γ : ℕ → ℕ → ℚ)
    (h : ∀ c ∈ Icc 1 n, ∀ o ∈ range (b + 1), σ c o = σ' c o) :
    payoff n b σ γ = payoff n b σ' γ := by
  rw [payoff_eq_V, payoff_eq_V]
  exact sum_congr rfl fun c hc => sum_congr rfl fun o ho => by rw [h c hc o ho]

/-! ### `D` in terms of the calls above and below -/

/-- The calls of the bet `s` with her cards below `c`. -/
def gLo (n : ℕ) (γ : ℕ → ℕ → ℚ) (s c : ℕ) : ℚ := ∑ j ∈ (Icc 1 n).filter (· < c), γ s j
/-- The calls of the bet `s` with her cards above `c`. -/
def gHi (n : ℕ) (γ : ℕ → ℕ → ℚ) (s c : ℕ) : ℚ := ∑ j ∈ (Icc 1 n).filter (c < ·), γ s j

lemma sum_split (f : ℕ → ℚ) (c : ℕ) :
    ∑ j ∈ Icc 1 n, (if c = j then 0 else f j) =
      ∑ j ∈ (Icc 1 n).filter (· < c), f j + ∑ j ∈ (Icc 1 n).filter (c < ·), f j := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (· < c)]
  congr 1
  · exact sum_congr rfl fun j hj => by simp at hj; rw [ite_F (by omega)]
  · rw [← sum_filter_add_sum_filter_not ((Icc 1 n).filter fun j => ¬ j < c) (c < ·)]
    rw [filter_filter]
    have e1 : (Icc 1 n).filter (fun j => ¬ j < c ∧ c < j) = (Icc 1 n).filter (c < ·) := by
      ext j; simp; omega
    have e2 : ∑ j ∈ ((Icc 1 n).filter fun j => ¬ j < c).filter (fun j => ¬ c < j),
        (if c = j then 0 else f j) = 0 :=
      sum_eq_zero fun j hj => by simp at hj; rw [ite_T (by omega)]
    rw [e1, e2, add_zero]
    exact sum_congr rfl fun j hj => by simp at hj; rw [ite_F (by omega)]

lemma card_hi {c : ℕ} (hc : c ∈ Icc 1 n) : ((Icc 1 n).filter (c < ·)).card = n - c := by
  have : (Icc 1 n).filter (c < ·) = Ioc c n := by ext j; simp at hc ⊢; omega
  rw [this, Nat.card_Ioc]

/-- Proof of Lemma 1: `D s c = 2(n - c) + s γ⁻ - (s + 2) γ⁺`. -/
lemma D_formula (γ : ℕ → ℕ → ℚ) {s c : ℕ} (hs : 1 ≤ s) (hc : c ∈ Icc 1 n) :
    D n γ s c = 2 * ((n - c : ℕ) : ℚ) + s * gLo n γ s c - (s + 2) * gHi n γ s c := by
  unfold D V
  rw [← sum_sub_distrib]
  have e : ∀ j ∈ Icc 1 n, ((if c = j then 0 else optPay s c j (γ s j)) -
      if c = j then 0 else optPay 0 c j (γ 0 j)) =
      if c = j then 0 else (if j < c then s * γ s j else 2 - (s + 2) * γ s j) := by
    intro j _
    split_ifs with h1 h2
    · ring
    · unfold optPay sgn; split_ifs <;> first | omega | ring
    · unfold optPay sgn; split_ifs <;> first | omega | ring
  rw [sum_congr rfl e, sum_split]
  have h1 : ∑ j ∈ (Icc 1 n).filter (· < c),
      (if j < c then (s : ℚ) * γ s j else 2 - (s + 2) * γ s j) = s * gLo n γ s c := by
    rw [gLo, mul_sum]; exact sum_congr rfl fun j hj => by simp at hj; rw [ite_T hj.2]
  have h2 : ∑ j ∈ (Icc 1 n).filter (c < ·),
      (if j < c then (s : ℚ) * γ s j else 2 - (s + 2) * γ s j) =
        2 * ((n - c : ℕ) : ℚ) - (s + 2) * gHi n γ s c := by
    rw [gHi, mul_sum, sum_congr rfl (fun j hj => by simp at hj; rw [ite_F (by omega)]),
      sum_sub_distrib, sum_const, card_hi hc]
    simp; ring
  rw [h1, h2]; ring

/-! ### The payoff as a function of the calling probabilities -/

/-- `H s j`: what a call of the bet `s` with her card `j` adds to the first player's payoff. -/
def H (n : ℕ) (σ : ℕ → ℕ → ℚ) (s j : ℕ) : ℚ :=
  ∑ c ∈ Icc 1 n, if c = j then 0 else σ c s * ((1 + s) * sgn c j - 1)

lemma optPay_lin (o c j : ℕ) (y : ℚ) :
    optPay o c j y = optPay o c j 0 + y * (if o = 0 then 0 else (1 + o) * sgn c j - 1) := by
  unfold optPay; split_ifs <;> ring

lemma range_insert (b : ℕ) : range (b + 1) = insert 0 (Icc 1 b) := by
  ext o; simp; omega

lemma payoff_sub (σ γ γ' : ℕ → ℕ → ℚ) :
    payoff n b σ γ - payoff n b σ γ' =
      ∑ s ∈ Icc 1 b, ∑ j ∈ Icc 1 n, (γ s j - γ' s j) * H n σ s j := by
  unfold payoff H
  rw [← sum_sub_distrib]
  have e : ∀ c ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      ((if c = j then 0 else ∑ o ∈ range (b + 1), σ c o * optPay o c j (γ o j)) -
        if c = j then 0 else ∑ o ∈ range (b + 1), σ c o * optPay o c j (γ' o j)) =
      ∑ s ∈ Icc 1 b, (γ s j - γ' s j) * (if c = j then 0 else σ c s * ((1 + s) * sgn c j - 1)) := by
    intro c _ j _
    split_ifs with h
    · simp
    · rw [← sum_sub_distrib, range_insert, sum_insert (by simp)]
      have h0 : σ c 0 * optPay 0 c j (γ 0 j) - σ c 0 * optPay 0 c j (γ' 0 j) = 0 := by
        rw [optPay_lin 0 c j (γ 0 j), optPay_lin 0 c j (γ' 0 j)]; simp
      rw [h0, zero_add]
      refine sum_congr rfl fun s hs => ?_
      simp at hs
      rw [optPay_lin s c j (γ s j), optPay_lin s c j (γ' s j), ite_F (by omega)]; ring
  simp_rw [← sum_sub_distrib]
  rw [sum_congr rfl fun c hc => sum_congr rfl fun j hj => e c hc j hj]
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun j _ => sum_comm]
  rw [sum_comm]

end Newman
