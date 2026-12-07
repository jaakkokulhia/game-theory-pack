import KuhnLean.Auctions.FirstPriceBlocks

/-!
# Part I: Proposition 3 (`fp:prop:dom`), the bids that are not weakly dominated

A mixture of bids is a probability vector `σ` over `X` with rational entries. Following the paper
(payoffs against mixed strategies of the rivals are averages of payoffs against pairs of bids), a
bid `b` of a bidder with value `v` is *weakly dominated* if some mixture `σ` does at least as well
as `b` against every pair of rival bids in `X` and better against some pair. A pure bid is the
mixture concentrated on it, so this covers domination by another bid and by a mixture of bids.

* `undominated_iff` (Proposition 3): the bids that are not weakly dominated are `0` if `v ≤ 1`,
  and `1, …, v - 1` if `v ≥ 2`.
* `isSymEq_undominated`: by Proposition 3 and Lemma 4, every value of a symmetric pure
  equilibrium makes a bid that is not weakly dominated.
-/

namespace Auctions.FirstPriceDom

open Finset Auctions.FirstPrice Auctions.FirstPriceBlocks

variable {x : ℕ}

/-- A mixture of bids: a probability vector over `X` with rational entries. -/
def IsMixture (σ : Fin (x + 1) → ℚ) : Prop := (∀ b, 0 ≤ σ b) ∧ ∑ b, σ b = 1

/-- The payoff of the mixture `σ` of a bidder with value `v` against the rival bids `r₁`, `r₂`. -/
def mixPayoff (σ : Fin (x + 1) → ℚ) (v r₁ r₂ : ℕ) : ℚ :=
  ∑ b : Fin (x + 1), σ b * payoff v b r₁ r₂

/-- The bid `b ∈ X` of a bidder with value `v` is weakly dominated, by another bid or by a mixture
of bids: some mixture does at least as well against every pair of rival bids and better against
some pair. -/
def WeaklyDominated (v : ℕ) (b : Fin (x + 1)) : Prop :=
  ∃ σ : Fin (x + 1) → ℚ, IsMixture σ ∧
    (∀ r₁ r₂ : Fin (x + 1), payoff v b r₁ r₂ ≤ mixPayoff σ v r₁ r₂) ∧
    ∃ r₁ r₂ : Fin (x + 1), payoff v b r₁ r₂ < mixPayoff σ v r₁ r₂

/-! ### The tie rule -/

lemma winProb_nonneg (b r₁ r₂ : ℕ) : 0 ≤ winProb b r₁ r₂ := by
  unfold winProb
  split_ifs <;> norm_num

lemma winProb_of_lt {b r₁ r₂ : ℕ} (h₁ : r₁ < b) (h₂ : r₂ < b) : winProb b r₁ r₂ = 1 := by
  unfold winProb
  split_ifs <;> first | omega | norm_num

lemma winProb_of_gt {b r₁ r₂ : ℕ} (h : b < r₁ ∨ b < r₂) : winProb b r₁ r₂ = 0 := by
  unfold winProb
  split_ifs <;> first | omega | norm_num

lemma winProb_self (b : ℕ) : winProb b b b = 1 / 3 := by
  unfold winProb
  norm_num

lemma payoff_nonneg {v b : ℕ} (h : b ≤ v) (r₁ r₂ : ℕ) : 0 ≤ payoff v b r₁ r₂ := by
  unfold payoff
  have : (b : ℚ) ≤ v := by exact_mod_cast h
  exact mul_nonneg (by linarith) (winProb_nonneg b r₁ r₂)

lemma payoff_nonpos {v b : ℕ} (h : v ≤ b) (r₁ r₂ : ℕ) : payoff v b r₁ r₂ ≤ 0 := by
  unfold payoff
  have : (v : ℚ) ≤ b := by exact_mod_cast h
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (winProb_nonneg b r₁ r₂)

/-! ### Domination by a bid, and bids that are the only best reply -/

/-- The mixture concentrated on the bid `b'`. -/
def pureMix (b' : Fin (x + 1)) : Fin (x + 1) → ℚ := fun b => if b = b' then 1 else 0

lemma isMixture_pureMix (b' : Fin (x + 1)) : IsMixture (pureMix b') := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold pureMix
    split_ifs <;> norm_num
  · unfold pureMix
    simp

lemma mixPayoff_pureMix (b' : Fin (x + 1)) (v r₁ r₂ : ℕ) :
    mixPayoff (pureMix b') v r₁ r₂ = payoff v b' r₁ r₂ := by
  unfold mixPayoff pureMix
  simp

/-- A bid that does at least as well as `b` against every pair of rival bids and better against
some pair weakly dominates `b`. -/
lemma dominated_of_bid {v : ℕ} {b : Fin (x + 1)} (b' : Fin (x + 1))
    (hle : ∀ r₁ r₂ : Fin (x + 1), payoff v b r₁ r₂ ≤ payoff v b' r₁ r₂)
    (hlt : ∃ r₁ r₂ : Fin (x + 1), payoff v b r₁ r₂ < payoff v b' r₁ r₂) :
    WeaklyDominated v b := by
  refine ⟨pureMix b', isMixture_pureMix b', fun r₁ r₂ => ?_, ?_⟩
  · rw [mixPayoff_pureMix]
    exact hle r₁ r₂
  · obtain ⟨r₁, r₂, h⟩ := hlt
    exact ⟨r₁, r₂, by rw [mixPayoff_pureMix]; exact h⟩

/-- A bid that is the only best reply to some pair of rival bids is not weakly dominated, by a bid
or by a mixture of bids: a dominating mixture would have to put all its weight on `b`. -/
lemma not_dominated_of_unique {v : ℕ} {b : Fin (x + 1)} (r₁ r₂ : Fin (x + 1))
    (h : ∀ b' : Fin (x + 1), b' ≠ b → payoff v b' r₁ r₂ < payoff v b r₁ r₂) :
    ¬ WeaklyDominated v b := by
  rintro ⟨σ, ⟨hσ0, hσ1⟩, hle, s₁, s₂, hlt⟩
  have hsum : ∑ b' : Fin (x + 1), σ b' * (payoff v b r₁ r₂ - payoff v b' r₁ r₂) =
      payoff v b r₁ r₂ - mixPayoff σ v r₁ r₂ := by
    unfold mixPayoff
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hσ1, one_mul]
  have hnn : ∀ b' ∈ (univ : Finset (Fin (x + 1))),
      0 ≤ σ b' * (payoff v b r₁ r₂ - payoff v b' r₁ r₂) := by
    intro b' _
    apply mul_nonneg (hσ0 b')
    by_cases hb' : b' = b
    · rw [hb', sub_self]
    · linarith [h b' hb']
  have hzero : ∑ b' : Fin (x + 1), σ b' * (payoff v b r₁ r₂ - payoff v b' r₁ r₂) = 0 := by
    apply le_antisymm
    · rw [hsum]
      linarith [hle r₁ r₂]
    · exact sum_nonneg hnn
  have hσz : ∀ b' : Fin (x + 1), b' ≠ b → σ b' = 0 := by
    intro b' hb'
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hzero b' (mem_univ _)
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · linarith [h b' hb']
  have hσb : σ b = 1 := by
    rw [← hσ1, sum_eq_single b (fun b' _ hb' => hσz b' hb') (by simp)]
  have hmix : mixPayoff σ v s₁ s₂ = payoff v b s₁ s₂ := by
    unfold mixPayoff
    rw [sum_eq_single b (fun b' _ hb' => by rw [hσz b' hb', zero_mul]) (by simp), hσb, one_mul]
  rw [hmix] at hlt
  exact lt_irrefl _ hlt

/-! ### Proposition 3 -/

/-- **Proposition 3** (`fp:prop:dom`): for a bidder with value `v`, the bids that are not weakly
dominated, by another bid or by a mixture of bids, are `0` if `v ≤ 1`, and `1, …, v - 1` if
`v ≥ 2`. -/
theorem undominated_iff (v b : Fin (x + 1)) :
    ¬ WeaklyDominated (v : ℕ) b ↔
      ((v : ℕ) ≤ 1 ∧ (b : ℕ) = 0) ∨ (2 ≤ (v : ℕ) ∧ 1 ≤ (b : ℕ) ∧ (b : ℕ) ≤ (v : ℕ) - 1) := by
  have hvx := v.isLt
  have hbx := b.isLt
  constructor
  · -- every other bid is weakly dominated by a bid
    intro hnd
    by_contra hcon
    apply hnd
    rcases Nat.eq_zero_or_pos (v : ℕ) with hv0 | hv0
    · -- `v = 0`, `b ≥ 1`: dominated by `0`
      have hb : 1 ≤ (b : ℕ) := by omega
      refine dominated_of_bid 0 (fun r₁ r₂ => ?_) ⟨0, 0, ?_⟩
      · rw [hv0]
        have h1 := payoff_nonpos (v := 0) (b := b) (Nat.zero_le _) r₁ r₂
        have h2 : payoff 0 ((0 : Fin (x + 1)) : ℕ) r₁ r₂ = 0 := by
          simp [payoff]
        linarith
      · rw [hv0]
        simp only [Fin.val_zero]
        unfold payoff
        rw [winProb_of_lt (by omega) (by omega)]
        have : (1 : ℚ) ≤ (b : ℕ) := by exact_mod_cast hb
        simp only [Nat.cast_zero]
        linarith
    · rcases Nat.lt_or_ge (b : ℕ) (v : ℕ) with hbv | hbv
      · -- `v ≥ 2` and `b = 0`: dominated by `1`
        have hb0 : (b : ℕ) = 0 := by omega
        have hv2 : 2 ≤ (v : ℕ) := by omega
        have hv2' : (2 : ℚ) ≤ ((v : ℕ) : ℚ) := by exact_mod_cast hv2
        refine dominated_of_bid ⟨1, by omega⟩ (fun r₁ r₂ => ?_) ⟨0, 0, ?_⟩
        · rw [hb0]
          show payoff v 0 r₁ r₂ ≤ payoff v 1 r₁ r₂
          by_cases hr : (r₁ : ℕ) = 0 ∧ (r₂ : ℕ) = 0
          · rw [hr.1, hr.2]
            unfold payoff
            rw [winProb_self, winProb_of_lt (by omega) (by omega)]
            push_cast
            linarith
          · have h0 : payoff v 0 r₁ r₂ = 0 := by
              unfold payoff
              rw [winProb_of_gt (by omega)]
              ring
            rw [h0]
            exact payoff_nonneg (by omega) _ _
        · rw [hb0]
          simp only [Fin.val_zero]
          unfold payoff
          rw [winProb_self, winProb_of_lt (by omega) (by omega)]
          push_cast
          linarith
      · -- `v ≥ 1` and `b ≥ v`: dominated by `v - 1`
        refine dominated_of_bid ⟨(v : ℕ) - 1, by omega⟩ (fun r₁ r₂ => ?_)
          ⟨⟨(v : ℕ) - 1, by omega⟩, ⟨(v : ℕ) - 1, by omega⟩, ?_⟩
        · exact le_trans (payoff_nonpos hbv _ _) (payoff_nonneg (by simp) _ _)
        · have h1 : payoff v ((v : ℕ) - 1) ((v : ℕ) - 1) ((v : ℕ) - 1) = 1 / 3 := by
            unfold payoff
            rw [winProb_self]
            push_cast [Nat.cast_sub (show 1 ≤ (v : ℕ) by omega)]
            ring
          have h2 := payoff_nonpos hbv ((v : ℕ) - 1) ((v : ℕ) - 1)
          rw [h1]
          linarith
  · -- the remaining bids are the only best reply to two rival bids
    rintro (⟨hv1, hb0⟩ | ⟨hv2, hb1, hbv⟩)
    · apply not_dominated_of_unique 0 0
      intro b' hb'
      have hb'1 : 1 ≤ (b' : ℕ) := by
        by_contra h
        exact hb' (Fin.ext (by omega))
      rw [hb0]
      simp only [Fin.val_zero]
      unfold payoff
      rw [winProb_self, winProb_of_lt (by omega) (by omega)]
      have h1 : ((v : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hv1
      have h2 : (1 : ℚ) ≤ ((b' : ℕ) : ℚ) := by exact_mod_cast hb'1
      have h3 : (0 : ℚ) ≤ ((v : ℕ) : ℚ) := by positivity
      simp only [Nat.cast_zero]
      nlinarith
    · apply not_dominated_of_unique ⟨(b : ℕ) - 1, by omega⟩ ⟨(b : ℕ) - 1, by omega⟩
      intro b' hb'
      have hbne : (b' : ℕ) ≠ (b : ℕ) := fun h => hb' (Fin.ext h)
      dsimp only
      have hpb : payoff v b ((b : ℕ) - 1) ((b : ℕ) - 1) = (v : ℕ) - (b : ℕ) := by
        unfold payoff
        rw [winProb_of_lt (by omega) (by omega)]
        ring
      rw [hpb]
      have hvb : (1 : ℚ) ≤ ((v : ℕ) : ℚ) - ((b : ℕ) : ℚ) := by
        have : (b : ℕ) + 1 ≤ (v : ℕ) := by omega
        have : (((b : ℕ) + 1 : ℕ) : ℚ) ≤ ((v : ℕ) : ℚ) := by exact_mod_cast this
        push_cast at this
        linarith
      rcases Nat.lt_or_gt_of_ne hbne with hlt | hgt
      · rcases Nat.lt_or_ge (b' : ℕ) ((b : ℕ) - 1) with hlt' | hge'
        · -- a lower bid loses
          unfold payoff
          rw [winProb_of_gt (by omega)]
          linarith
        · -- the bid `b - 1` ties with both rivals
          have hb'eq : (b' : ℕ) = (b : ℕ) - 1 := by omega
          unfold payoff
          rw [hb'eq, winProb_self]
          push_cast [Nat.cast_sub (show 1 ≤ (b : ℕ) by omega)]
          linarith
      · -- a higher bid wins and pays more
        unfold payoff
        rw [winProb_of_lt (by omega) (by omega)]
        have : ((b : ℕ) : ℚ) < ((b' : ℕ) : ℚ) := by exact_mod_cast hgt
        linarith

/-- Every value of a symmetric pure equilibrium makes a bid that is not weakly dominated (by
Proposition 3 and Lemma 4), so symmetric pure equilibria satisfy the restriction to undominated
strategies. -/
theorem isSymEq_undominated {β : Fin (x + 1) → Fin (x + 1)} (hβ : IsSymEq β) (v : Fin (x + 1)) :
    ¬ WeaklyDominated (v : ℕ) (β v) := by
  rw [undominated_iff]
  rcases Nat.lt_or_ge (v : ℕ) 2 with hv | hv
  · left
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos (v : ℕ) with hv0 | hv0
    · have : v = 0 := Fin.ext (by rw [Fin.val_zero]; exact hv0)
      rw [this]
      exact basic_a hβ
    · have := basic_b hβ v hv0
      omega
  · right
    exact ⟨hv, basic_c hβ v hv, basic_b hβ v (by omega)⟩

end Auctions.FirstPriceDom
