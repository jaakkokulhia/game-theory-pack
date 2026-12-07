import KuhnLean.Auctions.FirstPriceDom

/-!
# Part I, Section `fp:sec:related`: other numbers of bidders and asymmetric equilibria

The claims of the section that the paper states as proved (not its computations):

* `winProbabilityN_eq`: with `n` bidders and the same rules, the bid `b` wins with probability
  `(H(b)ⁿ - L(b)ⁿ) / (n (H(b) - L(b)) S^(n-1))`, read as `L(b)^(n-1) / S^(n-1)` when
  `H(b) = L(b)` ("the argument of Lemma 1"). `winProbabilityN_two` checks that for `n = 3` this is
  the probability of Lemma 1.
* `winProbabilityN_mono`: this probability does not decrease with the bid; `basicN_a`,
  `basicN_b`, `basicN_d`: parts (a), (b) and (d) of Lemma 4 hold for `n` bidders.
* `undominated_fun_iff`: by Proposition 3, the bidding functions in undominated bids are those
  with `β(0) = β(1) = 0` and `1 ≤ β(v) ≤ v - 1` for `v ≥ 2`.
* `asym_mono`: for three bidders, in a pure equilibrium (not necessarily symmetric) in
  undominated strategies every bid wins with positive probability, and every bidding function is
  nondecreasing ("the argument of Lemma 4(d)").

With `n = m + 1` bidders, a bidder faces `m` rivals; the rivals' values form a profile
`u : Fin m → X`, and the winning probability is the exact rational
`(∑ over the S^m profiles u of winProbN b (β ∘ u)) / S^m`.
-/

namespace Auctions.FirstPriceRelated

open Finset Auctions.FirstPrice Auctions.FirstPriceBlocks Auctions.FirstPriceDom

variable {x : ℕ}

/-! ### The model with `n = m + 1` bidders -/

/-- The probability that the bid `b` wins against the rival bids `r : Fin m → ℕ`: the highest bid
wins, and if `j` bidders submit the highest bid, each of them wins with probability `1/j`. -/
def winProbN {m : ℕ} (b : ℕ) (r : Fin m → ℕ) : ℚ :=
  if ∀ i, r i ≤ b then 1 / (1 + ((univ.filter fun i => r i = b).card : ℚ)) else 0

/-- The probability that the bid `b` wins when the `m` other bidders bid according to `β`. -/
def winProbabilityN (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℚ :=
  (∑ u : Fin m → Fin (x + 1), winProbN b (fun i => (β (u i) : ℕ))) / ((x : ℚ) + 1) ^ m

/-- The expected payoff of a bidder with value `v` who bids `b` when the `m` other bidders bid
according to `β`. -/
def expPayoffN (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℚ :=
  (∑ u : Fin m → Fin (x + 1), ((v : ℚ) - b) * winProbN b (fun i => (β (u i) : ℕ))) /
    ((x : ℚ) + 1) ^ m

/-- A symmetric pure equilibrium with `m + 1` bidders. -/
def IsSymEqN (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) : Prop :=
  ∀ v b : Fin (x + 1), expPayoffN m β v b ≤ expPayoffN m β v (β v)

lemma expPayoffN_eq (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    expPayoffN m β v b = ((v : ℚ) - b) * winProbabilityN m β b := by
  unfold expPayoffN winProbabilityN
  rw [← mul_sum, mul_div_assoc]

/-! ### The winning probability -/

lemma sum_fun_succ {α : Type*} [Fintype α] {m : ℕ} (F : (Fin (m + 1) → α) → ℚ) :
    ∑ u, F u = ∑ a, ∑ u' : Fin m → α, F (Fin.cons a u') := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Pascal's rule, in the form needed for the induction of `sum_weight`. -/
lemma pascal_sum (m : ℕ) (L c : ℚ) (φ : ℕ → ℚ) :
    L * ∑ j ∈ range (m + 1), (m.choose j : ℚ) * c ^ j * L ^ (m - j) * φ j +
        c * ∑ j ∈ range (m + 1), (m.choose j : ℚ) * c ^ j * L ^ (m - j) * φ (j + 1) =
      ∑ j ∈ range (m + 2), ((m + 1).choose j : ℚ) * c ^ j * L ^ (m + 1 - j) * φ j := by
  rw [sum_range_succ' _ (m + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
  rw [sum_range_succ' _ m, sum_range_succ (fun j => ((m.choose (j + 1) : ℕ) : ℚ) * _ * _ * _) m]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_add, mul_sum]
  have h1 : ∀ j ∈ range m, L * ((m.choose (j + 1) : ℚ) * c ^ (j + 1) * L ^ (m - (j + 1)) *
      φ (j + 1)) = (m.choose (j + 1) : ℚ) * c ^ (j + 1) * L ^ (m + 1 - (j + 1)) * φ (j + 1) := by
    intro j hj
    rw [mem_range] at hj
    rw [show m + 1 - (j + 1) = m - (j + 1) + 1 by omega, pow_succ]
    ring
  have h2 : ∀ j ∈ range (m + 1), c * ((m.choose j : ℚ) * c ^ j * L ^ (m - j) * φ (j + 1)) =
      (m.choose j : ℚ) * c ^ (j + 1) * L ^ (m + 1 - (j + 1)) * φ (j + 1) := by
    intro j _
    rw [show m + 1 - (j + 1) = m - j by omega, pow_succ]
    ring
  rw [sum_congr rfl h1, sum_congr rfl h2]
  ring

/-- Counting the rival value profiles by the number of rivals that tie: for every weight `φ`,
`∑_u [all rivals bid at most b] φ(#rivals bidding b) = ∑_j C(m,j) c(b)^j L(b)^(m-j) φ(j)`. -/
lemma sum_weight (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    ∀ (m : ℕ) (φ : ℕ → ℚ),
      ∑ u : Fin m → Fin (x + 1),
          (if ∀ i, (β (u i) : ℕ) ≤ b then φ (univ.filter fun i => (β (u i) : ℕ) = b).card
            else 0) =
        ∑ j ∈ range (m + 1),
          (m.choose j : ℚ) * (cnt β b : ℚ) ^ j * (below β b : ℚ) ^ (m - j) * φ j := by
  intro m
  induction m with
  | zero =>
    intro φ
    simp
  | succ m ih =>
    intro φ
    rw [sum_fun_succ]
    set T : (ℕ → ℚ) → ℚ := fun ψ => ∑ u : Fin m → Fin (x + 1),
      (if ∀ i, (β (u i) : ℕ) ≤ b then ψ (univ.filter fun i => (β (u i) : ℕ) = b).card else 0)
      with hT
    have step : ∀ a : Fin (x + 1),
        ∑ u' : Fin m → Fin (x + 1),
            (if ∀ i, (β ((Fin.cons a u' : Fin (m + 1) → Fin (x + 1)) i) : ℕ) ≤ b then
              φ (univ.filter fun i =>
                (β ((Fin.cons a u' : Fin (m + 1) → Fin (x + 1)) i) : ℕ) = b).card
            else 0) =
          (if (β a : ℕ) < b then T φ else 0) + (if (β a : ℕ) = b then T (fun j => φ (j + 1)) else 0) := by
      intro a
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.card_filter_univ_succ']
      rcases lt_trichotomy (β a : ℕ) b with h | h | h
      · simp only [hT, h, h.le, h.ne, true_and, ite_true, ite_false, add_zero, zero_add]
      · simp only [hT, h, le_rfl, true_and, ite_true, lt_irrefl, ite_false, zero_add]
        apply sum_congr rfl
        intro u' _
        split_ifs <;> simp [add_comm]
      · have h1 : ¬ (β a : ℕ) ≤ b := by omega
        have h2 : ¬ (β a : ℕ) < b := by omega
        have h3 : (β a : ℕ) ≠ b := by omega
        simp [h1, h2, h3]
    rw [sum_congr rfl fun a _ => step a, sum_add_distrib]
    rw [sum_ite, sum_ite]
    simp only [sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hL : ((univ.filter fun a : Fin (x + 1) => (β a : ℕ) < b).card : ℚ) = below β b := rfl
    have hc : ((univ.filter fun a : Fin (x + 1) => (β a : ℕ) = b).card : ℚ) = cnt β b := rfl
    have ih2 := ih (fun j => φ (j + 1))
    simp only [hT]
    rw [hL, hc, ih φ, ih2]
    exact pascal_sum m _ _ φ

/-- With `m + 1` bidders: `P(b) · (m + 1) c(b) S^m = H(b)^(m+1) - L(b)^(m+1)`, where `P(b)` is the
winning probability of the bid `b`. -/
theorem winProbabilityN_mul (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    winProbabilityN m β b * ((m + 1 : ℚ) * cnt β b * ((x : ℚ) + 1) ^ m) =
      (atMost β b : ℚ) ^ (m + 1) - (below β b : ℚ) ^ (m + 1) := by
  have hS : ((x : ℚ) + 1) ^ m ≠ 0 := by positivity
  have hsum : ∑ u : Fin m → Fin (x + 1), winProbN b (fun i => (β (u i) : ℕ)) =
      ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (cnt β b : ℚ) ^ j * (below β b : ℚ) ^ (m - j) *
        (1 / (1 + (j : ℚ))) :=
    sum_weight β b m (fun j => 1 / (1 + (j : ℚ)))
  have hpow : ((below β b : ℚ) + cnt β b) ^ (m + 1) - (below β b : ℚ) ^ (m + 1) =
      ∑ j ∈ range (m + 1),
        ((m + 1).choose (j + 1) : ℚ) * (cnt β b : ℚ) ^ (j + 1) * (below β b : ℚ) ^ (m - j) := by
    rw [add_comm, add_pow, sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, mul_one, Nat.sub_zero,
      add_sub_cancel_right]
    apply sum_congr rfl
    intro j _
    rw [show m + 1 - (j + 1) = m - j by omega]
    ring
  unfold winProbabilityN
  rw [hsum, atMost_eq_below_add_cnt]
  push_cast
  rw [hpow, div_mul_eq_mul_div, div_eq_iff hS]
  suffices key : ((m : ℚ) + 1) * (cnt β b : ℚ) *
      ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (cnt β b : ℚ) ^ j * (below β b : ℚ) ^ (m - j) *
        (1 / (1 + (j : ℚ))) =
      ∑ j ∈ range (m + 1),
        ((m + 1).choose (j + 1) : ℚ) * (cnt β b : ℚ) ^ (j + 1) * (below β b : ℚ) ^ (m - j) by
    rw [← key]
    ring
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have h := Nat.add_one_mul_choose_eq m j
  have h' : ((m : ℚ) + 1) * (m.choose j : ℚ) = ((m + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) := by
    exact_mod_cast h
  have hj : (1 + (j : ℚ)) ≠ 0 := by positivity
  calc ((m : ℚ) + 1) * (cnt β b : ℚ) *
        ((m.choose j : ℚ) * (cnt β b : ℚ) ^ j * (below β b : ℚ) ^ (m - j) * (1 / (1 + (j : ℚ))))
      = (((m : ℚ) + 1) * (m.choose j : ℚ)) * (cnt β b : ℚ) ^ (j + 1) *
          (below β b : ℚ) ^ (m - j) / (1 + (j : ℚ)) := by ring
    _ = (((m + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1)) * (cnt β b : ℚ) ^ (j + 1) *
          (below β b : ℚ) ^ (m - j) / (1 + (j : ℚ)) := by rw [h']
    _ = ((m + 1).choose (j + 1) : ℚ) * (cnt β b : ℚ) ^ (j + 1) * (below β b : ℚ) ^ (m - j) := by
          rw [add_comm (j : ℚ) 1]
          field_simp

/-- If no value bids `b`, the bid `b` wins with probability `L(b)^m / S^m` against `m` rivals. -/
lemma winProbabilityN_of_cnt_zero (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ)
    (h : cnt β b = 0) :
    winProbabilityN m β b = (below β b : ℚ) ^ m / ((x : ℚ) + 1) ^ m := by
  have hsum : ∑ u : Fin m → Fin (x + 1), winProbN b (fun i => (β (u i) : ℕ)) =
      ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (cnt β b : ℚ) ^ j * (below β b : ℚ) ^ (m - j) *
        (1 / (1 + (j : ℚ))) :=
    sum_weight β b m (fun j => 1 / (1 + (j : ℚ)))
  unfold winProbabilityN
  rw [hsum, h, sum_range_succ']
  simp

/-- **The winning probability with `n` bidders** (Section `fp:sec:related`): with `n ≥ 1` bidders
and the same rules, the bid `b` wins with probability
`(H(b)ⁿ - L(b)ⁿ) / (n (H(b) - L(b)) S^(n-1))`, read as `L(b)^(n-1) / S^(n-1)` when
`H(b) = L(b)`. -/
theorem winProbabilityN_eq (n : ℕ) (hn : 1 ≤ n) (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    winProbabilityN (n - 1) β b =
      if atMost β b = below β b then (below β b : ℚ) ^ (n - 1) / ((x : ℚ) + 1) ^ (n - 1)
      else ((atMost β b : ℚ) ^ n - (below β b : ℚ) ^ n) /
        (n * ((atMost β b : ℚ) - below β b) * ((x : ℚ) + 1) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hHL := atMost_eq_below_add_cnt β b
  split_ifs with h
  · exact winProbabilityN_of_cnt_zero m β b (by omega)
  · have hc : (cnt β b : ℚ) ≠ 0 := by
      have : cnt β b ≠ 0 := by omega
      exact_mod_cast this
    have hS : ((x : ℚ) + 1) ^ m ≠ 0 := by positivity
    have hdiff : (atMost β b : ℚ) - below β b = cnt β b := by
      rw [hHL]
      push_cast
      ring
    rw [hdiff, eq_div_iff (by positivity), ← winProbabilityN_mul]
    push_cast
    ring

/-- For three bidders the formula is the winning probability `Q(b)/(3S²)` of Lemma 1. -/
theorem winProbabilityN_two (β : Fin (x + 1) → Fin (x + 1)) (b : ℕ) :
    winProbabilityN 2 β b = winProbability β b := by
  have h := winProbabilityN_eq 3 (by norm_num) β b
  simp only [show 3 - 1 = 2 by rfl] at h
  rw [h, winProbability_eq]
  unfold Q
  have hS : ((x : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  split_ifs with hHL
  · rw [hHL]
    push_cast
    field_simp
    ring
  · have hne : (atMost β b : ℚ) - below β b ≠ 0 := by
      intro h0
      apply hHL
      exact_mod_cast (sub_eq_zero.mp h0)
    push_cast
    field_simp
    ring

/-! ### Parts (a), (b) and (d) of Lemma 4 with `n` bidders -/

lemma winProbN_nonneg {m : ℕ} (b : ℕ) (r : Fin m → ℕ) : 0 ≤ winProbN b r := by
  unfold winProbN
  split_ifs <;> positivity

lemma winProbN_pos {m : ℕ} {b : ℕ} {r : Fin m → ℕ} (h : ∀ i, r i ≤ b) : 0 < winProbN b r := by
  unfold winProbN
  rw [ite_eq_left h]
  positivity

lemma winProbN_mono {m : ℕ} {b b' : ℕ} (h : b ≤ b') (r : Fin m → ℕ) :
    winProbN b r ≤ winProbN b' r := by
  by_cases hall : ∀ i, r i ≤ b
  · have hall' : ∀ i, r i ≤ b' := fun i => le_trans (hall i) h
    rcases h.lt_or_eq with hlt | heq
    · have hempty : (univ.filter fun i => r i = b') = ∅ := by
        apply filter_false_of_mem
        intro i _
        have := hall i
        omega
      unfold winProbN
      rw [ite_eq_left hall, ite_eq_left hall', hempty]
      simp only [card_empty, Nat.cast_zero, add_zero, div_one]
      rw [div_le_one (by positivity)]
      simp
    · rw [heq]
  · unfold winProbN
    rw [ite_eq_right hall]
    exact winProbN_nonneg b' r

/-- With `n` bidders the winning probability does not decrease with the bid. -/
theorem winProbabilityN_mono (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) {b b' : ℕ} (h : b ≤ b') :
    winProbabilityN m β b ≤ winProbabilityN m β b' := by
  unfold winProbabilityN
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun u _ => winProbN_mono h _

lemma winProbabilityN_pos (m : ℕ) (β : Fin (x + 1) → Fin (x + 1)) {b : ℕ} (u₀ : Fin (x + 1))
    (h : (β u₀ : ℕ) ≤ b) : 0 < winProbabilityN m β b := by
  unfold winProbabilityN
  apply div_pos _ (by positivity)
  calc (0 : ℚ) < winProbN b (fun i => (β ((fun _ => u₀) i) : ℕ)) := winProbN_pos fun _ => h
    _ ≤ _ := single_le_sum (f := fun u : Fin m → Fin (x + 1) => winProbN b fun i => (β (u i) : ℕ))
          (fun u _ => winProbN_nonneg b _) (mem_univ _)

/-- The argument of Lemma 4(d): if the probability of winning `P(b)` does not decrease with the bid
and is positive for every bid, every bidding function whose bids are best replies is
nondecreasing. -/
lemma mono_of_best (P : ℕ → ℚ) (hmono : ∀ b b', b ≤ b' → P b ≤ P b') (hpos : ∀ b, 0 < P b)
    (β : Fin (x + 1) → Fin (x + 1))
    (hbest : ∀ v b : Fin (x + 1),
      (((v : ℕ) : ℚ) - ((b : ℕ) : ℚ)) * P b ≤ (((v : ℕ) : ℚ) - ((β v : ℕ) : ℚ)) * P (β v)) :
    Monotone β := by
  intro v v' hvv'
  by_contra h
  push Not at h
  have hlt' : (β v' : ℕ) < (β v : ℕ) := h
  have hne : v ≠ v' := by
    rintro rfl
    exact lt_irrefl _ h
  have hlt : (v : ℕ) < v' := lt_of_le_of_ne (Fin.le_def.mp hvv') (fun h' => hne (Fin.ext h'))
  have h1 := hbest v (β v')
  have h2 := hbest v' (β v)
  have hP := hmono _ _ (le_of_lt hlt')
  have hP0 := hpos (β v')
  have hlt1 : ((v : ℕ) : ℚ) < ((v' : ℕ) : ℚ) := by exact_mod_cast hlt
  have hlt2 : ((β v' : ℕ) : ℚ) < ((β v : ℕ) : ℚ) := by exact_mod_cast hlt'
  have step1 : (((v' : ℕ) : ℚ) - ((v : ℕ) : ℚ)) * P (β v) ≤
      (((v' : ℕ) : ℚ) - ((v : ℕ) : ℚ)) * P (β v') := by linarith
  have step2 : P (β v) ≤ P (β v') := le_of_mul_le_mul_left step1 (by linarith)
  have hEq : P (β v) = P (β v') := le_antisymm step2 hP
  rw [hEq] at h1
  nlinarith

section n_bidders

variable {m : ℕ} {β : Fin (x + 1) → Fin (x + 1)}

/-- **Lemma 4 (a)** with `m + 1` bidders: `β(0) = 0`. -/
theorem basicN_a (hβ : IsSymEqN m β) : (β 0 : ℕ) = 0 := by
  by_contra h
  have hb : 1 ≤ (β 0 : ℕ) := Nat.one_le_iff_ne_zero.mpr h
  have hP := winProbabilityN_pos m β (b := β 0) 0 le_rfl
  have := hβ 0 0
  rw [expPayoffN_eq, expPayoffN_eq] at this
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, zero_mul] at this
  have hb' : (1 : ℚ) ≤ ((β 0 : ℕ) : ℚ) := by exact_mod_cast hb
  nlinarith

/-- **Lemma 4 (b)** with `m + 1` bidders: `β(v) ≤ v - 1` for every `v ≥ 1`. -/
theorem basicN_b (hβ : IsSymEqN m β) (v : Fin (x + 1)) (hv : 1 ≤ (v : ℕ)) :
    (β v : ℕ) ≤ v - 1 := by
  have h0 := basicN_a hβ
  by_contra h
  push Not at h
  have hP0 := winProbabilityN_pos m β (b := 0) 0 (by rw [h0])
  have hPb := winProbabilityN_pos m β (b := β v) 0 (by rw [h0]; exact Nat.zero_le _)
  have := hβ v 0
  rw [expPayoffN_eq, expPayoffN_eq] at this
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at this
  have hvb : ((v : ℕ) : ℚ) ≤ ((β v : ℕ) : ℚ) := by exact_mod_cast (show (v : ℕ) ≤ β v by omega)
  have hv' : (1 : ℚ) ≤ ((v : ℕ) : ℚ) := by exact_mod_cast hv
  nlinarith

/-- **Lemma 4 (d)** with `m + 1` bidders: `β` is nondecreasing. -/
theorem basicN_d (hβ : IsSymEqN m β) : Monotone β := by
  have h0 := basicN_a hβ
  apply mono_of_best (winProbabilityN m β) (fun b b' h => winProbabilityN_mono m β h)
    (fun b => winProbabilityN_pos m β 0 (by rw [h0]; exact Nat.zero_le _)) β
  intro v b
  have := hβ v b
  rwa [expPayoffN_eq, expPayoffN_eq] at this

/-- **Lemma 4 (a), (b), (d) with `n` bidders** (Section `fp:sec:related`): with `m + 1` bidders
and the same rules, a symmetric pure equilibrium has `β(0) = 0`, `β(v) ≤ v - 1` for every
`v ≥ 1`, and is nondecreasing. -/
theorem basicN (hβ : IsSymEqN m β) :
    (β 0 : ℕ) = 0 ∧ (∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β v : ℕ) ≤ v - 1) ∧ Monotone β :=
  ⟨basicN_a hβ, basicN_b hβ, basicN_d hβ⟩

end n_bidders

/-! ### Three bidders: pure equilibria in undominated strategies -/

/-- By Proposition 3, a bidding function makes only undominated bids if and only if
`β(0) = β(1) = 0` and `1 ≤ β(v) ≤ v - 1` for `v ≥ 2`. -/
theorem undominated_fun_iff (β : Fin (x + 1) → Fin (x + 1)) :
    (∀ v : Fin (x + 1), ¬ WeaklyDominated (v : ℕ) (β v)) ↔
      (∀ v : Fin (x + 1), (v : ℕ) ≤ 1 → (β v : ℕ) = 0) ∧
        (∀ v : Fin (x + 1), 2 ≤ (v : ℕ) → 1 ≤ (β v : ℕ) ∧ (β v : ℕ) ≤ v - 1) := by
  simp only [undominated_iff]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases h v with h' | h'
      · exact h'.2
      · omega
    · rcases h v with h' | h'
      · omega
      · exact h'.2
  · rintro ⟨h1, h2⟩ v
    rcases Nat.lt_or_ge (v : ℕ) 2 with hv | hv
    · exact Or.inl ⟨by omega, h1 v (by omega)⟩
    · exact Or.inr ⟨hv, h2 v hv⟩

/-- The expected payoff of a bidder with value `v` who bids `b` when the two other bidders bid
according to `β₁` and `β₂`. -/
def expPayoffVs (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) : ℚ :=
  (∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), payoff v b (β₁ u₁) (β₂ u₂)) / ((x : ℚ) + 1) ^ 2

/-- The probability that the bid `b` wins when the two other bidders bid according to `β₁` and
`β₂`. -/
def winProbVs (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) (b : ℕ) : ℚ :=
  (∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), winProb b (β₁ u₁) (β₂ u₂)) / ((x : ℚ) + 1) ^ 2

/-- A pure equilibrium of the auction with three bidders, not necessarily symmetric: every value
of every bidder `i` makes a best reply to the bidding functions of the two other bidders,
`i + 1` and `i + 2` (mod 3). -/
def IsPureEq3 (β : Fin 3 → Fin (x + 1) → Fin (x + 1)) : Prop :=
  ∀ i : Fin 3, ∀ v b : Fin (x + 1),
    expPayoffVs (β (i + 1)) (β (i + 2)) v b ≤ expPayoffVs (β (i + 1)) (β (i + 2)) v (β i v)

lemma expPayoffVs_eq (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) (v b : ℕ) :
    expPayoffVs β₁ β₂ v b = ((v : ℚ) - b) * winProbVs β₁ β₂ b := by
  unfold expPayoffVs winProbVs payoff
  simp_rw [← mul_sum]
  rw [mul_div_assoc]

lemma winProb_le_one (b r₁ r₂ : ℕ) : winProb b r₁ r₂ ≤ 1 := by
  unfold winProb
  split_ifs <;> norm_num

lemma winProb_mono {b b' : ℕ} (h : b ≤ b') (r₁ r₂ : ℕ) : winProb b r₁ r₂ ≤ winProb b' r₁ r₂ := by
  by_cases hall : r₁ ≤ b ∧ r₂ ≤ b
  · rcases h.lt_or_eq with hlt | heq
    · rw [winProb_of_lt (b := b') (r₁ := r₁) (r₂ := r₂) (by omega) (by omega)]
      exact winProb_le_one b r₁ r₂
    · rw [heq]
  · have : winProb b r₁ r₂ = 0 := by
      unfold winProb
      rw [ite_eq_right hall]
    rw [this]
    exact winProb_nonneg b' r₁ r₂

/-- **Asymmetric equilibria in undominated strategies** (Section `fp:sec:related`): in a pure
equilibrium of the auction with three bidders in which every bidder makes only undominated bids,
every bid wins with positive probability against the two other bidders, and, by the argument of
Lemma 4(d), every bidding function is nondecreasing. -/
theorem asym_mono (β : Fin 3 → Fin (x + 1) → Fin (x + 1)) (hβ : IsPureEq3 β)
    (hund : ∀ i : Fin 3, ∀ v : Fin (x + 1), ¬ WeaklyDominated (v : ℕ) (β i v)) :
    (∀ i : Fin 3, ∀ b : ℕ, 0 < winProbVs (β (i + 1)) (β (i + 2)) b) ∧
      ∀ i : Fin 3, Monotone (β i) := by
  have h0 : ∀ j : Fin 3, (β j 0 : ℕ) = 0 := by
    intro j
    exact ((undominated_fun_iff (β j)).mp (hund j)).1 0 (by simp)
  have hpos : ∀ i : Fin 3, ∀ b : ℕ, 0 < winProbVs (β (i + 1)) (β (i + 2)) b := by
    intro i b
    unfold winProbVs
    apply div_pos _ (by positivity)
    have hw : 0 < winProb b (β (i + 1) 0) (β (i + 2) 0) := by
      rw [h0, h0]
      unfold winProb
      rw [ite_eq_left ⟨Nat.zero_le _, Nat.zero_le _⟩]
      positivity
    have hnn : ∀ u₁ u₂ : Fin (x + 1), 0 ≤ winProb b (β (i + 1) u₁) (β (i + 2) u₂) :=
      fun _ _ => winProb_nonneg _ _ _
    calc (0 : ℚ) < winProb b (β (i + 1) 0) (β (i + 2) 0) := hw
      _ ≤ ∑ u₂ : Fin (x + 1), winProb b (β (i + 1) 0) (β (i + 2) u₂) :=
          single_le_sum (f := fun u₂ => winProb b (β (i + 1) 0) (β (i + 2) u₂))
            (fun u₂ _ => hnn 0 u₂) (mem_univ 0)
      _ ≤ ∑ u₁ : Fin (x + 1), ∑ u₂ : Fin (x + 1), winProb b (β (i + 1) u₁) (β (i + 2) u₂) :=
          single_le_sum (f := fun u₁ => ∑ u₂ : Fin (x + 1), winProb b (β (i + 1) u₁) (β (i + 2) u₂))
            (fun u₁ _ => sum_nonneg fun u₂ _ => hnn u₁ u₂) (mem_univ 0)
  refine ⟨hpos, fun i => ?_⟩
  apply mono_of_best (winProbVs (β (i + 1)) (β (i + 2))) _ (hpos i) (β i)
  · intro v b
    have := hβ i v b
    rwa [expPayoffVs_eq, expPayoffVs_eq] at this
  · intro b b' h
    unfold winProbVs
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun u₁ _ => sum_le_sum fun u₂ _ => winProb_mono h _ _

end Auctions.FirstPriceRelated
