import KuhnLean.VNOpen.ScanA

/-!
# Some good strategy bids low and then sees

The first statement of Proposition `oq:prop:scan` of the paper is that for all bids `a > b > 0` and
every `S ≥ 1` some good strategy bids low and then sees with positive probability. `exists_good_see`
proves it. (The file `Scan.lean` does not use this.)

The proof uses strict complementarity (`strict_complementarity`, from Farkas' lemma `farkas`):
either some good strategy sees with positive probability with the highest hand, or there is a good
strategy `σ` against which it is not a best reply to see with the highest hand. Suppose that no good
strategy sees; then `σ` does not see. Against a strategy that never sees it is worse to pass with
the highest hand than to bid high, so that `σ` bids high with the highest hand. But then seeing with
the highest hand pays as much against `σ` as bidding high, and is a best reply: a contradiction.
-/

open Finset

namespace VNOpen.Sim

namespace ScanAux

/-- **Farkas' lemma**: a linear functional `b` is a combination of the functionals `a i` with
coefficients that are not negative, or it is negative at a point where no `a i` is negative. -/
theorem farkas {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι) :
    ∀ (a : ι → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ),
      (∃ l : ι → ℝ, (∀ i ∈ s, 0 ≤ l i) ∧ b = ∑ i ∈ s, l i • a i) ∨
        ∃ x, (∀ i ∈ s, 0 ≤ a i x) ∧ b x < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b
    by_cases h : b = 0
    · exact Or.inl ⟨0, by simp, by simp [h]⟩
    · obtain ⟨x, hx⟩ : ∃ x, b x ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (LinearMap.ext hc)
      rcases lt_or_gt_of_ne hx with h1 | h1
      · exact Or.inr ⟨x, by simp, h1⟩
      · exact Or.inr ⟨-x, by simp, by simpa using h1⟩
  | insert j s hj ih =>
    intro a b
    have hsum : ∀ (l : ι → ℝ) (c : ℝ), ∑ i ∈ insert j s, Function.update l j c i • a i =
        c • a j + ∑ i ∈ s, l i • a i := by
      intro l c
      rw [sum_insert hj, Function.update_self]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    have hnn : ∀ (l : ι → ℝ) (c : ℝ), (∀ i ∈ s, 0 ≤ l i) → 0 ≤ c →
        ∀ i ∈ insert j s, 0 ≤ Function.update l j c i := by
      intro l c hl hc i hi
      rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]; exact hl i hi
    rcases ih a b with ⟨l, hl, hb⟩ | ⟨x, hx, hbx⟩
    · exact Or.inl ⟨Function.update l j 0, hnn l 0 hl le_rfl,
        by rw [hsum, zero_smul, zero_add]; exact hb⟩
    rcases le_or_gt 0 (a j x) with hjx | hjx
    · refine Or.inr ⟨x, fun i hi => ?_, hbx⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact hjx
      · exact hx i hi
    -- `a j x < 0`: pass to the functionals that vanish at `x`
    rcases ih (fun i => a i - (a i x / a j x) • a j) (b - (b x / a j x) • a j) with
      ⟨l, hl, hb⟩ | ⟨y, hy, hby⟩
    · left
      refine ⟨Function.update l j (b x / a j x - ∑ i ∈ s, l i * (a i x / a j x)),
        hnn _ _ hl ?_, ?_⟩
      · have h1 : 0 ≤ b x / a j x := div_nonneg_of_nonpos hbx.le hjx.le
        have h2 : ∑ i ∈ s, l i * (a i x / a j x) ≤ 0 := sum_nonpos fun i hi =>
          mul_nonpos_of_nonneg_of_nonpos (hl i hi)
            (div_nonpos_of_nonneg_of_nonpos (hx i hi) hjx.le)
        linarith
      · rw [hsum]
        ext y
        have := congrArg (fun f : V →ₗ[ℝ] ℝ => f y) hb
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          smul_eq_mul, LinearMap.add_apply, mul_sub, sum_sub_distrib] at this ⊢
        have e : ∑ i ∈ s, l i * (a i x / a j x * a j y) =
            (∑ i ∈ s, l i * (a i x / a j x)) * a j y := by
          rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
        rw [e] at this
        linarith
    · right
      have key : ∀ f : V →ₗ[ℝ] ℝ, f (y - (a j y / a j x) • x) =
          (f - (f x / a j x) • a j) y := by
        intro f
        simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply]
        ring
      refine ⟨y - (a j y / a j x) • x, fun i hi => ?_, by rw [key]; exact hby⟩
      rw [key]
      rcases mem_insert.1 hi with rfl | hi
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [div_self hjx.ne]; linarith
      · exact hy i hi

/-! ## Strict complementarity -/

/-- The variables of a linear programme: the total weight of every hand, the weights of each hand on
bidding low and seeing and on bidding low and passing, and a lower bound for the payments from each
hand of the opponent. -/
abbrev Var := ℝ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

/-- The weights on the actions. -/
def wts (v : Var) : ℕ → Act → ℝ := mk (fun t => v.1 - v.2.1 t - v.2.2.1 t) v.2.1 v.2.2.1

lemma wts_add (u v : Var) : wts (u + v) = wts u + wts v := by
  funext t i
  cases i <;> simp only [wts, mk, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma wts_smul (c : ℝ) (v : Var) : wts (c • v) = c • wts v := by
  funext t i
  cases i <;> simp only [wts, mk, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma sum_wts (v : Var) (t : ℕ) : wts v t .high + wts v t .see + wts v t .pass = v.1 := by
  simp only [wts, mk]; ring

variable {a b : ℝ} {S : ℕ}

lemma tot2_add (ρ σ : ℕ → Act → ℝ) (j : Act) (s : ℕ) :
    (game a b).tot2 wR S (ρ + σ) j s =
      (game a b).tot2 wR S ρ j s + (game a b).tot2 wR S σ j s := by
  rw [tot2_eq, tot2_eq, tot2_eq, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply]; ring

lemma tot2_smul (c : ℝ) (ρ : ℕ → Act → ℝ) (j : Act) (s : ℕ) :
    (game a b).tot2 wR S (c • ρ) j s = c * (game a b).tot2 wR S ρ j s := by
  rw [tot2_eq, tot2_eq, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The weight of the hand `t` on the action `i`. -/
def evL (t : ℕ) (i : Act) : Var →ₗ[ℝ] ℝ where
  toFun v := wts v t i
  map_add' u v := by rw [wts_add]; rfl
  map_smul' c v := by rw [wts_smul]; rfl

variable (a b S) in
/-- The payment from the hand `s` and the action `j` of the opponent, less the bound. -/
def gapL (s : ℕ) (j : Act) : Var →ₗ[ℝ] ℝ where
  toFun v := (game a b).tot2 wR S (wts v) j s - v.2.2.2 s
  map_add' u v := by
    rw [wts_add, tot2_add]
    simp only [Prod.snd_add, Pi.add_apply]; ring
  map_smul' c v := by
    rw [wts_smul, tot2_smul]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable (S) in
/-- The sum of the bounds. -/
def sumL : Var →ₗ[ℝ] ℝ where
  toFun v := ∑ s ∈ range S, v.2.2.2 s
  map_add' u v := by
    simp only [Prod.snd_add, Pi.add_apply, sum_add_distrib]
  map_smul' c v := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

lemma payW_congr {ρ ρ' σ : ℕ → Act → ℝ} (h : ∀ t < S, ρ t = ρ' t) :
    (game a b).payW wR S ρ σ = (game a b).payW wR S ρ' σ := by
  unfold HandGame.payW
  refine sum_congr rfl fun x hx => ?_
  rw [h x (mem_range.1 hx)]

/-- **Strict complementarity.** For every hand `T` and action `i`, either some good strategy uses
`i` with positive probability with the hand `T`, or against some good strategy `σ` it costs at least
`δ`, for some `δ > 0`, to use `i` with the hand `T`. -/
theorem strict_complementarity {T : ℕ} (hT : T < S) (i : Act) :
    (∃ ρ, IsGood a b S ρ ∧ 0 < ρ T i) ∨
      ∃ σ, IsGood a b S σ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ ρ, IsMixed S ρ → δ * ρ T i ≤ (game a b).payW wR S σ ρ := by
  have hS : 0 < S := by omega
  have hSr : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  rcases farkas ((range S ×ˢ (univ : Finset Act)).disjSum
      ((range S ×ˢ (univ : Finset Act)).disjSum ({()} : Finset Unit)))
      (Sum.elim (fun x => evL x.1 x.2) (Sum.elim (fun x => gapL a b S x.1 x.2) fun _ => sumL S))
      (-(evL T i)) with ⟨l, hl, hb⟩ | ⟨v, hv, hbv⟩
  · -- the functional is a combination: the coefficients give `σ`
    right
    set y : ℕ → Act → ℝ := fun t j => l (Sum.inr (Sum.inl (t, j))) with hy
    set lam : ℝ := l (Sum.inr (Sum.inr ())) with hlam
    have hid : ∀ v : Var, -wts v T i =
        ∑ t ∈ range S, ∑ j, l (Sum.inl (t, j)) * wts v t j +
          (∑ t ∈ range S, ∑ j, y t j * ((game a b).tot2 wR S (wts v) j t - v.2.2.2 t) +
            lam * ∑ s ∈ range S, v.2.2.2 s) := by
      intro v
      have := congrArg (fun f : Var →ₗ[ℝ] ℝ => f v) hb
      simp only [sum_disjSum, sum_singleton, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        sum_product] at this
      exact this
    have hl1 : ∀ t < S, ∀ j, 0 ≤ l (Sum.inl (t, j)) := fun t ht j =>
      hl _ (by simp [ht])
    have hl2 : ∀ t < S, ∀ j, 0 ≤ y t j := fun t ht j => hl _ (by simp [ht])
    have hlam0 : 0 ≤ lam := hl _ (by simp)
    -- the total weight of `y` at every hand is `lam`
    have hy1 : ∀ s < S, ∑ j, y s j = lam := by
      intro s hs
      have h0 : wts ((0, 0, 0, Pi.single s 1) : Var) = 0 := by
        funext t j
        cases j <;> simp [wts, mk]
      have h0' : ∀ j t, (game a b).tot2 wR S (0 : ℕ → Act → ℝ) j t = 0 := fun j t => by
        rw [tot2_eq]; simp
      have := hid (0, 0, 0, Pi.single s 1)
      rw [h0] at this
      simp only [h0', Pi.zero_apply, neg_zero, mul_zero, sum_const_zero, zero_add, zero_sub] at this
      have e1 : ∑ t ∈ range S, ∑ j, y t j * -(Pi.single s (1 : ℝ) : ℕ → ℝ) t = -∑ j, y s j := by
        rw [sum_eq_single s]
        · simp
        · intro t _ hts
          simp [Pi.single_eq_of_ne hts]
        · intro hs'; exact absurd (mem_range.2 hs) hs'
      have e2 : ∑ t ∈ range S, (Pi.single s (1 : ℝ) : ℕ → ℝ) t = 1 := by
        rw [sum_eq_single s]
        · simp
        · intro t _ hts
          exact Pi.single_eq_of_ne hts _
        · intro hs'; exact absurd (mem_range.2 hs) hs'
      rw [e1, e2] at this
      linarith
    -- payments to strategies `ρ` from the holder of `y`
    have hpay : ∀ ρ, IsMixed S ρ → (game a b).payW wR S ρ y ≤ -ρ T i := by
      intro ρ hρ
      have hw : ∀ t < S, wts ((1, fun t => ρ t .see, fun t => ρ t .pass, 0) : Var) t = ρ t := by
        intro t ht
        have := (hρ t ht).2
        rw [sum_act] at this
        funext j
        cases j <;> simp only [wts, mk]
        linarith
      have := hid (1, fun t => ρ t .see, fun t => ρ t .pass, 0)
      simp only [Pi.zero_apply, sub_zero, sum_const_zero, mul_zero, add_zero] at this
      rw [hw T hT, ← HandGame.payW_eq2, payW_congr hw] at this
      have hnn : 0 ≤ ∑ t ∈ range S, ∑ j, l (Sum.inl (t, j)) *
          wts ((1, fun t => ρ t .see, fun t => ρ t .pass, 0) : Var) t j := by
        refine sum_nonneg fun t ht => sum_nonneg fun j _ => ?_
        have ht := mem_range.1 ht
        rw [hw t ht]
        exact mul_nonneg (hl1 t ht j) ((hρ t ht).1 j)
      linarith
    -- `lam` is positive
    have hlam1 : 0 < lam := by
      rcases hlam0.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : ∀ t < S, ∀ j, y t j = 0 := by
          intro t ht j
          have h1 := hy1 t ht
          rw [← h] at h1
          exact (sum_eq_zero_iff_of_nonneg fun j _ => hl2 t ht j).1 h1 j (mem_univ j)
        have h1 := hpay (pureS fun _ => i) (isMixed_pureS S _)
        rw [HandGame.payW_eq2, sum_eq_zero] at h1
        · simp [pureS] at h1
          linarith
        · intro t ht
          refine sum_eq_zero fun j _ => ?_
          rw [h0 t (mem_range.1 ht) j, zero_mul]
    refine ⟨fun t j => lam⁻¹ * y t j, ?_, lam⁻¹, inv_pos.2 hlam1, ?_⟩
    · refine ⟨fun t ht => ⟨fun j => mul_nonneg (inv_nonneg.2 hlam0) (hl2 t ht j), ?_⟩, ?_⟩
      · rw [← mul_sum, hy1 t ht, inv_mul_cancel₀ hlam1.ne']
      · intro ρ hρ
        unfold gain
        rw [payW_mul_left, payW_swap]
        have := hpay ρ hρ
        have := (hρ T hT).1 i
        exact div_nonneg (mul_nonneg (inv_nonneg.2 hlam0) (by linarith)) hSr.le
    · intro ρ hρ
      rw [payW_mul_left, payW_swap]
      have := hpay ρ hρ
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlam0)
  · -- the solution of the linear programme gives `ρ`
    left
    have h1 : ∀ t < S, ∀ j, 0 ≤ wts v t j := fun t ht j => hv (Sum.inl (t, j)) (by simp [ht])
    have h2 : ∀ s < S, ∀ j, v.2.2.2 s ≤ (game a b).tot2 wR S (wts v) j s := fun s hs j =>
      sub_nonneg.1 (hv (Sum.inr (Sum.inl (s, j))) (by simp [hs]))
    have h3 : 0 ≤ ∑ s ∈ range S, v.2.2.2 s := hv (Sum.inr (Sum.inr ())) (by simp)
    have h4 : 0 < wts v T i := by
      have : -wts v T i < 0 := hbv
      linarith
    have hpos : 0 < v.1 := by
      have := sum_wts v T
      have h5 := single_le_sum (f := fun j => wts v T j) (fun j _ => h1 T hT j) (mem_univ i)
      rw [sum_act] at h5
      linarith
    refine ⟨fun t j => v.1⁻¹ * wts v t j, ⟨fun t ht => ⟨fun j =>
      mul_nonneg (inv_nonneg.2 hpos.le) (h1 t ht j), ?_⟩, fun σ hσ => ?_⟩,
      mul_pos (inv_pos.2 hpos) h4⟩
    · rw [← mul_sum, sum_act, sum_wts, inv_mul_cancel₀ hpos.ne']
    · unfold gain
      rw [payW_mul_left]
      refine div_nonneg (mul_nonneg (inv_nonneg.2 hpos.le) ?_) hSr.le
      rw [HandGame.payW_eq2]
      refine h3.trans (sum_le_sum fun s hs => ?_)
      have hs := mem_range.1 hs
      calc v.2.2.2 s = ∑ j, σ s j * v.2.2.2 s := by rw [← sum_mul, (hσ s hs).2, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 s hs j) ((hσ s hs).1 j)

end ScanAux

open ScanAux

/-- **For all bids `a > b > 0` and every number `S ≥ 1` of hands, some good strategy bids low and
then sees with positive probability.** -/
theorem exists_good_see {a b : ℝ} (hb : 0 < b) (hab : b < a) {S : ℕ} (hS : 1 ≤ S) :
    ∃ ρ s, IsGood a b S ρ ∧ s < S ∧ 0 < ρ s .see := by
  by_contra hno
  push Not at hno
  obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
  rcases strict_complementarity (a := a) (b := b) (S := T + 1) (T := T) (by omega) .see with
    ⟨ρ, hρ, h⟩ | ⟨σ, hσ, δ, hδ, h⟩
  · exact absurd h (not_lt.2 (hno ρ T hρ (by omega)))
  · -- `σ` never sees
    have h0 : ∀ s < T + 1, σ s .see = 0 := fun s hs =>
      le_antisymm (hno σ s hσ hs) ((hσ.1 s hs).1 _)
    have hT := (hσ.1 T (by omega)).2
    rw [sum_act, h0 T (by omega)] at hT
    have hTn := (hσ.1 T (by omega)).1
    -- with the highest hand passing is worse than bidding high
    have hD3 : 0 < D3 a b (T + 1) σ T := by
      have e : D3 a b (T + 1) σ T = ∑ t ∈ range T, ((a + b) * σ t .high + (a - b) * σ t .see) +
          b * (σ T .high + σ T .pass) := by
        rw [D3_eq σ (Nat.lt_succ_self T), sum_range_succ, mul_sum]
        have : ∑ t ∈ range T, (2 * b * σ t .pass - (a - b) * (σ t .high + σ t .see)) +
            ∑ t ∈ range T, 2 * (a * σ t .high + (a - b) * σ t .see - b * σ t .pass) =
            ∑ t ∈ range T, ((a + b) * σ t .high + (a - b) * σ t .see) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun t _ => by ring
        linarith
      rw [e, show σ T .high + σ T .pass = 1 by linarith, mul_one]
      refine add_pos_of_nonneg_of_pos (sum_nonneg fun t ht => ?_) hb
      have ht := (hσ.1 t (by have := mem_range.1 ht; omega)).1
      exact add_nonneg (mul_nonneg (by linarith) (ht _)) (mul_nonneg (by linarith) (ht _))
    have hlt : γ a b (T + 1) σ .high T < γ a b (T + 1) σ .pass T := by
      unfold γ
      refine div_lt_div_of_pos_right ?_ (by positivity)
      unfold D3 at hD3
      linarith
    have hpass : σ T .pass = 0 :=
      ((isGood_iff (Nat.succ_pos T) σ).1 hσ).2 T (Nat.lt_succ_self T) _ _ hlt
    have hhigh : σ T .high = 1 := by linarith
    -- seeing with the highest hand pays as much as bidding high
    have hD2 : D2 a b (T + 1) σ T = 0 := by
      have e : D2 a b (T + 1) σ T = ∑ t ∈ range T, (a - b) * σ t .see + b * σ T .pass +
          (0 : ℝ) * σ T .see := by
        rw [D2_eq σ (Nat.lt_succ_self T), sum_range_succ, mul_sum]
        have : ∑ t ∈ range T, (2 * b * σ t .pass - (a - b) * σ t .see) +
            ∑ t ∈ range T, 2 * ((a - b) * σ t .see - b * σ t .pass) =
            ∑ t ∈ range T, (a - b) * σ t .see := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun t _ => by ring
        linarith
      rw [e, hpass, sum_eq_zero]
      · ring
      · intro t ht
        rw [h0 t (by have := mem_range.1 ht; omega), mul_zero]
    -- so that a best reply to `σ` sees with the highest hand: a contradiction
    have hself := payW_self (a := a) (b := b) (S := T + 1) σ
    have hρ : IsMixed (T + 1) fun t j =>
        if t = T then pureS (fun _ : ℕ => Act.see) t j else σ t j := by
      intro t ht
      by_cases htT : t = T
      · subst htT
        simpa using isMixed_pureS (t + 1) (fun _ => Act.see) t ht
      · simpa [htT] using hσ.1 t ht
    have hlast := h _ hρ
    rw [HandGame.payW_eq2, sum_range_succ, sum_act] at hself hlast
    have hsame : ∑ t ∈ range T, ∑ j, (if t = T then pureS (fun _ : ℕ => Act.see) t j else σ t j) *
        (game a b).tot2 wR (T + 1) σ j t =
        ∑ t ∈ range T, ∑ j, σ t j * (game a b).tot2 wR (T + 1) σ j t := by
      refine sum_congr rfl fun t ht => sum_congr rfl fun j _ => ?_
      rw [ite_eq_right (mem_range.1 ht).ne]
    rw [hsame] at hlast
    simp only [ite_true, pureS, reduceCtorEq, ite_false, zero_mul, one_mul, zero_add, add_zero,
      mul_one] at hlast
    rw [hhigh, hpass, h0 T (Nat.lt_succ_self T)] at hself
    unfold D2 at hD2
    linarith

end VNOpen.Sim
