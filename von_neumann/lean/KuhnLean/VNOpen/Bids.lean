import KuhnLean.VNOpen.BidsA

/-!
# Several simultaneous bids: the good strategy, the order of its thresholds, and discrete hands

Results of the chapter "Discrete hands" of the paper *Solutions to twenty-eight problems on von
Neumann poker* about the game with the simultaneous bids `a_1 > a_2 > … > a_m > 0`: the description
of the good strategy that the paper quotes from Part II of the supplement of Gillies, Mayberry and
von Neumann, Corollary `oq:cor:discrete` (a) and Proposition `oq:prop:order`. The game and the other
definitions are in `KuhnLean.VNOpen.BidsA`.

**The bids are numbered from `0`**: `a : Fin (m + 1) → ℝ` are the `m + 1` bids, `a 0` is the highest
(the paper's `a_1`, and the `a` of the proposition) and `a (Fin.last m)` the lowest (the paper's
`a_m`, and the `b` of the proposition). For `ν : Fin m`, `a ν.succ` is the paper's `a_ν` with
`2 ≤ ν ≤ m`, `a ν.castSucc` is the paper's `a_{ν-1}`, and `z ν.succ` the paper's threshold `z_ν`.
The hands of the game with `S` hands are numbered `0, …, S - 1`.

* `good_strategy`: the strategy with the thresholds `thr a` is good, every good strategy agrees with
  it at almost every hand, no other thresholds in `[0, 1]` give a good strategy, and the thresholds
  are rational if the bids are; `exists_good`, `isGood_iff`.
* `sum_θ_eq`, `two_mul_aθ`: the formulas (3.7.4) and (4.2.4) of Part II of the supplement.
* `prop_order`: Proposition `oq:prop:order`.
* `cor_discrete_a`: Corollary `oq:cor:discrete` (a); `cor_discrete_a_of_transfer`: the same as a
  consequence of the transfer theorem `oq:thm:transfer`.
* `table_ab`: the thresholds and denominators of Table `oq:tab:ab`; `example_321`: the corollary for
  the bids `3, 2, 1`; `thr_two`: for two bids `a > b` the threshold is `(a - b) / a`, the end of the
  zone of bluffing in the book.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.Bids

variable {m : ℕ}

/-! ## The good strategy -/

section existence

variable {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)

include ha h0

/-- The strategy with the thresholds `thr a` is good. -/
theorem good_thr : IsGood a (strat a (thr a)) := by
  have hz : ∀ ν : Fin m, 0 ≤ thr a ν.succ := fun ν => (thr_mem ha h0 ν.succ).1
  refine isGood_of_pointwise (isStrat_strat h0 _) fun x hx p hp p' => ?_
  rw [gain1_strat h0 hz p' hx, gain1_strat h0 hz p hx, cst_thr ha h0 p, cst_thr ha h0 p']
  have hpx : cut (thr a) x p = x := by
    by_contra hne
    apply hp
    unfold strat
    refine ite_eq_right fun h => hne ?_
    rcases h with h | h
    · rw [h, cut_zero]
    · induction p using Fin.cases with
      | zero => rw [cut_zero]
      | succ ν => rw [cut_succ, min_eq_left h.le]
  rw [hpx]
  have := (W_strictMono h0 (thr a)).monotone (cut_le (thr a) x p')
  linarith

/-- **Existence.** For all bids there are thresholds for which the strategy that uses, with the hand
`y`, the highest bid and the bids with thresholds above `y`, with probabilities inversely
proportional to the bids, is good. -/
theorem exists_good : ∃ z : Fin (m + 1) → ℝ, (∀ j, z j ∈ Set.Icc (0 : ℝ) 1) ∧
    IsGood a (strat a z) :=
  ⟨thr a, thr_mem ha h0, good_thr ha h0⟩

lemma thr_mem_Ioo (ν : Fin m) : thr a ν.succ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono := W_strictMono h0 (thr a)
  constructor
  · rw [← hmono.lt_iff_lt, W_zero, W_thr ha h0]
    exact lev_pos ha h0 _
  · have h := lev_lt ha h0 ν
    rw [← W_thr ha h0, ← W_thr ha h0, hmono.lt_iff_lt, thr_zero ha h0] at h
    exact h

/-- The thresholds of a good strategy are unique. -/
theorem thr_unique {z : Fin (m + 1) → ℝ} (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1)
    (hg : IsGood a (strat a z)) (ν : Fin m) : z ν.succ = thr a ν.succ := by
  have hθ : ∀ p, ∑ q with q ≤ p, θ a z q = cum a p :=
    sum_eq_cum h0 (sum_θ h0 z) (two_mul_aθ ha h0 hz hg)
  have hmono := (W_strictMono h0 z).monotone
  have h1 : W a z 1 = lev a 0 := by
    rw [← a_mul_θ_zero h0 z hz, lev_zero, ← hθ, sum_le_zero]
  have h2 : ∀ μ : Fin m, W a z (z μ.succ) = lev a μ.succ := by
    intro μ
    have := two_mul_aθ ha h0 hz hg μ
    rw [hθ] at this
    rw [← a_mul_θ_succ h0 z hz, lev_succ]
    linarith
  have h3 := sum_W_cut h0 z (fun ν => (hz ν).1) (hz ν).1
  rw [← h3]
  unfold thr
  refine sum_congr rfl fun q _ => ?_
  congr 1
  induction q using Fin.cases with
  | zero => rw [cut_zero, h2, min_eq_right (lev_lt ha h0 ν).le]
  | succ μ => rw [cut_succ, hmono.map_min, h2, h2, min_comm]

end existence

section uniqueness

variable {a : Fin (m + 1) → ℝ}

private lemma locallyIntegrable_strat {ρ : ℝ → Fin (m + 1) → ℝ} (hρ : IsStrat ρ)
    (p : Fin (m + 1)) : LocallyIntegrable (fun x => ρ x p) volume := by
  refine (locallyIntegrable_const (1 : ℝ)).mono (hρ.1 p).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs] using hρ.abs_le x p

/-- **Uniqueness.** Every good strategy agrees with the strategy with the thresholds `thr a` at
almost every hand. -/
theorem good_unique (ha : StrictAnti a) (h0 : ∀ i, 0 < a i) {ρ : ℝ → Fin (m + 1) → ℝ}
    (hρ : IsGood a ρ) : ∀ᵐ x ∂μ01, ρ x = strat a (thr a) x := by
  set z := thr a with hzdef
  have hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1 := fun ν => thr_mem ha h0 ν.succ
  have hz' := fun ν => (hz ν).1
  have hgood : IsGood a (strat a z) := good_thr ha h0
  have hE := hρ.isEqC hgood
  have hmono := W_strictMono h0 z
  -- `ρ` does not use a bid above its threshold
  have A1 : ∀ᵐ x ∂μ01, ∀ ν : Fin m, ρ x ν.succ ≠ 0 → x ≤ z ν.succ := by
    filter_upwards [hE.ae1, ae_restrict_mem measurableSet_Ioc] with x hx hxI ν hν
    have hxI' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxI.1.le, hxI.2⟩
    have h := hx ν.succ hν 0
    rw [gain1_strat h0 hz' 0 hxI', gain1_strat h0 hz' ν.succ hxI', cst_thr ha h0 ν.succ, cut_zero,
      cut_succ] at h
    have h1 : W a z x ≤ W a z (min x (z ν.succ)) := by linarith
    exact (hmono.le_iff_le.1 h1).trans (min_le_right _ _)
  -- below the threshold of a bid, this bid is as good against `ρ` as the highest bid
  set t : Fin (m + 1) → ℝ := fun q => ∫ y in (0 : ℝ)..1, ρ y q with ht
  set D : Fin m → ℝ → ℝ := fun ν x =>
    (cst a t ν.succ + 2 * (a ν.succ * ∫ y in (0 : ℝ)..x, ρ y ν.succ)) -
      (cst a t 0 + 2 * (a 0 * ∫ y in (0 : ℝ)..x, ρ y 0)) with hD
  have A2 : ∀ᵐ x ∂μ01, ∀ ν : Fin m, x < z ν.succ → D ν x = 0 := by
    filter_upwards [hE.ae2, ae_restrict_mem measurableSet_Ioc] with x hx hxI ν hν
    have hxI' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxI.1.le, hxI.2⟩
    have h1 := hx ν.succ (strat_ne_zero h0 (Or.inr hν)) 0
    have h2 := hx 0 (strat_ne_zero h0 (Or.inl rfl)) ν.succ
    rw [gain2_eq_neg, gain2_eq_neg, gain1_game hρ.1 _ hxI', gain1_game hρ.1 _ hxI'] at h1 h2
    simp only [hD]
    linarith
  have hcont : ∀ ν, Continuous (D ν) := by
    intro ν
    have hc := fun p => HandGame.continuous_primitive_strat hρ.1 p 0
    exact (continuous_const.add (continuous_const.mul (continuous_const.mul (hc _)))).sub
      (continuous_const.add (continuous_const.mul (continuous_const.mul (hc _))))
  have A3 : ∀ ν : Fin m, ∀ x ∈ Set.Ioo (0 : ℝ) (z ν.succ), D ν x = 0 := by
    intro ν
    have hsub : Set.Ioo (0 : ℝ) (z ν.succ) ⊆ Set.Ioc 0 1 := fun x hx =>
      ⟨hx.1, (hx.2.trans_le (hz ν).2).le⟩
    have h1 : D ν =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (z ν.succ))] fun _ => 0 := by
      have h2 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) (z ν.succ))),
          ∀ ν : Fin m, x < z ν.succ → D ν x = 0 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) A2
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      exact hx ν hxI.2
    exact Measure.eqOn_open_of_ae_eq h1 isOpen_Ioo (hcont ν).continuousOn continuousOn_const
  -- so it has the same density there, in the proportion of the bids
  have A4 : ∀ᵐ x : ℝ, ∀ p, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, ρ y p) (ρ x p) x := by
    rw [ae_all_iff]
    intro p
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral
      (locallyIntegrable_strat hρ.1 p)] with x hx
    exact hx 0
  have A5 : ∀ᵐ x ∂μ01, ∀ ν : Fin m, x < z ν.succ → a ν.succ * ρ x ν.succ = a 0 * ρ x 0 := by
    filter_upwards [ae_restrict_of_ae A4, ae_restrict_mem measurableSet_Ioc] with x hx hxI ν hν
    have h1 : HasDerivAt (D ν) (2 * (a ν.succ * ρ x ν.succ) - 2 * (a 0 * ρ x 0)) x :=
      ((((hx ν.succ).const_mul (a ν.succ)).const_mul 2).const_add _).sub
        ((((hx 0).const_mul (a 0)).const_mul 2).const_add _)
    have h2 : HasDerivAt (D ν) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxI.1 hν] with y hy
      exact A3 ν y hy
    have := h1.unique h2
    linarith
  have A6 : ∀ᵐ x : ℝ, ∀ ν : Fin m, x ≠ z ν.succ := by
    rw [ae_all_iff]
    intro ν
    simp [ae_iff]
  filter_upwards [A1, A5, ae_restrict_of_ae A6] with x h1 h5 h6
  have h7 : ∀ j, ρ x j = if j = 0 ∨ x < z j then a 0 * ρ x 0 / a j else 0 := by
    intro j
    induction j using Fin.cases with
    | zero => simp [mul_div_cancel_left₀ _ (h0 0).ne']
    | succ ν =>
      by_cases hν : x < z ν.succ
      · rw [ite_eq_left (Or.inr hν), eq_div_iff (h0 _).ne', mul_comm]
        exact h5 ν hν
      · rw [ite_eq_right (by simp [Fin.succ_ne_zero, hν])]
        by_contra hne
        exact hν (lt_of_le_of_ne (h1 ν hne) (h6 ν))
  have h8 : a 0 * ρ x 0 = weight a z x := by
    have hs := (hρ.1.2 x).2
    rw [sum_congr rfl fun j _ => h7 j, ← sum_filter] at hs
    simp_rw [div_eq_mul_inv] at hs
    rw [← mul_sum] at hs
    unfold weight
    exact eq_inv_of_mul_eq_one_left hs
  funext j
  rw [h7 j, h8]
  rfl

/-- A strategy is good if and only if it agrees with the strategy with the thresholds `thr a` at
almost every hand. -/
theorem isGood_iff (ha : StrictAnti a) (h0 : ∀ i, 0 < a i) {ρ : ℝ → Fin (m + 1) → ℝ}
    (hρ : IsStrat ρ) : IsGood a ρ ↔ ∀ᵐ x ∂μ01, ρ x = strat a (thr a) x := by
  refine ⟨good_unique ha h0, fun h => ⟨hρ, fun σ hσ => ?_⟩⟩
  have e : (game a).payC ρ σ = (game a).payC (strat a (thr a)) σ := by
    rw [HandGame.payC_eq1 _ hσ, HandGame.payC_eq1 _ hσ, integral01, integral01]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  rw [e]
  exact (good_thr ha h0).2 σ hσ

/-- The total probability of a bid is the same for all good strategies. -/
theorem total_of_good (ha : StrictAnti a) (h0 : ∀ i, 0 < a i) {ρ : ℝ → Fin (m + 1) → ℝ}
    (hρ : IsGood a ρ) (j : Fin (m + 1)) : ∫ y in (0 : ℝ)..1, ρ y j = θ a (thr a) j := by
  unfold θ
  rw [integral01, integral01]
  refine integral_congr_ae ?_
  filter_upwards [good_unique ha h0 hρ] with x hx
  rw [hx]

end uniqueness

section rational

variable {a : Fin (m + 1) → ℝ}

/-- If the bids are rational, so are the thresholds of the good strategy. -/
theorem thr_rational (hq : ∀ i, ∃ q : ℚ, a i = q) (j : Fin (m + 1)) : ∃ q : ℚ, thr a j = q := by
  set K : Subfield ℝ := (Rat.castHom ℝ).fieldRange with hK
  have hmem : ∀ x : ℝ, x ∈ K ↔ ∃ q : ℚ, x = q := fun x => by
    rw [hK, RingHom.mem_fieldRange]
    exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩
  have haK : ∀ i, a i ∈ K := fun i => (hmem _).2 (hq i)
  have h2 : (2 : ℝ) ∈ K := (hmem _).2 ⟨2, by norm_num⟩
  have hcum : ∀ p, cum a p ∈ K := fun p =>
    prod_mem fun lam _ => div_mem (mul_mem h2 (haK _)) (add_mem (haK _) (haK _))
  have hlev : ∀ i, lev a i ∈ K := fun i => by
    induction i using Fin.cases with
    | zero => rw [lev_zero]; exact mul_mem (haK _) (hcum _)
    | succ ν => rw [lev_succ]; exact mul_mem (div_mem (sub_mem (haK _) (haK _)) h2) (hcum _)
  rw [← hmem]
  refine sum_mem fun i _ => div_mem ?_ (haK i)
  rcases min_choice (lev a i) (lev a j) with h | h <;> rw [h]
  · exact hlev i
  · exact hlev j

private lemma exists_denominator {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hq : ∀ j, ∃ q : ℚ, x j = q) : ∃ N : ℕ, 0 < N ∧ ∀ j, ∃ k : ℕ, x j = k / N := by
  choose q hq using hq
  refine ⟨∏ j, (q j).den, prod_pos fun j _ => (q j).den_pos, fun j => ?_⟩
  have hqj : 0 ≤ q j := by
    have := hx j
    rw [hq j] at this
    exact_mod_cast this
  have hnum : ((q j).num.toNat : ℤ) = (q j).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hqj)
  refine ⟨(q j).num.toNat * ∏ i ∈ univ.erase j, (q i).den, ?_⟩
  have e : ∏ i, (q i).den = (q j).den * ∏ i ∈ univ.erase j, (q i).den :=
    (mul_prod_erase univ (fun i => (q i).den) (mem_univ j)).symm
  have hp : (0 : ℝ) < ((∏ i ∈ univ.erase j, (q i).den : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun i _ => (q i).den_pos
  rw [hq j, e]
  push_cast
  push_cast at hp
  rw [mul_div_mul_right _ _ hp.ne']
  have h1 : ((q j).num.toNat : ℝ) = ((q j).num : ℝ) := by exact_mod_cast hnum
  rw [h1]
  exact Rat.cast_def (q j)

/-- If the bids are rational, the thresholds of the good strategy are multiples of `1 / N` for some
`N`, so that Corollary `oq:cor:discrete` (a) applies to them. -/
theorem exists_denominator_thr (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)
    (hq : ∀ i, ∃ q : ℚ, a i = q) : ∃ N : ℕ, 0 < N ∧ ∀ j, ∃ k : ℕ, thr a j = k / N :=
  exists_denominator (fun j => (thr_mem ha h0 j).1) (thr_rational hq)

end rational

/-- **The good strategy of Part II of the supplement.** The thresholds `thr a` lie between `0` and
`1`, and the strategy with these thresholds is good; every good strategy agrees with it at almost
every hand; the thresholds are the only ones in `[0, 1]` for which the strategy is good; and they
are rational if the bids are. -/
theorem good_strategy {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i) :
    (∀ ν : Fin m, thr a ν.succ ∈ Set.Ioo (0 : ℝ) 1) ∧
    IsGood a (strat a (thr a)) ∧
    (∀ ρ, IsGood a ρ → ∀ᵐ x ∂μ01, ρ x = strat a (thr a) x) ∧
    (∀ z : Fin (m + 1) → ℝ, (∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) → IsGood a (strat a z) →
      ∀ ν : Fin m, z ν.succ = thr a ν.succ) ∧
    ((∀ i, ∃ q : ℚ, a i = q) → ∀ ν : Fin m, ∃ q : ℚ, thr a ν.succ = q) :=
  ⟨thr_mem_Ioo ha h0, good_thr ha h0, fun _ hρ => good_unique ha h0 hρ,
    fun _ hz hg => thr_unique ha h0 hz hg, fun hq ν => thr_rational hq ν.succ⟩

/-! ## The order of the thresholds -/

/-- The function `f(δ) = ln (1 + δ/2) - ½ ln (1 + δ)` of the paper's proof, with `1 + δ = v / u`,
lies between `0` and `δ² / (8 (1 + δ))`. The paper uses the weaker upper bound `δ² / 8`. -/
lemma log_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ Real.log ((v + u) / (2 * u)) - (Real.log v - Real.log u) / 2 ∧
      Real.log ((v + u) / (2 * u)) - (Real.log v - Real.log u) / 2 ≤
        (v - u) ^ 2 / (8 * (u * v)) := by
  have hq : 1 + (v - u) ^ 2 / (4 * (u * v)) = ((v + u) / (2 * u)) ^ 2 / (v / u) := by
    field_simp; ring
  have hp : 0 < (v + u) / (2 * u) := by positivity
  have e : Real.log ((v + u) / (2 * u)) - (Real.log v - Real.log u) / 2 =
      Real.log (1 + (v - u) ^ 2 / (4 * (u * v))) / 2 := by
    have h1 : Real.log (1 + (v - u) ^ 2 / (4 * (u * v))) =
        2 * Real.log ((v + u) / (2 * u)) - (Real.log v - Real.log u) := by
      rw [hq, Real.log_div (pow_pos hp 2).ne' (div_pos hv hu).ne', Real.log_pow,
        Real.log_div hv.ne' hu.ne']
      push_cast; ring
    rw [h1]; ring
  have hn : 0 ≤ (v - u) ^ 2 / (4 * (u * v)) := by positivity
  rw [e]
  constructor
  · have := Real.log_nonneg (x := 1 + (v - u) ^ 2 / (4 * (u * v))) (by linarith)
    linarith
  · have := Real.log_le_sub_one_of_pos (x := 1 + (v - u) ^ 2 / (4 * (u * v))) (by linarith)
    have e2 : (v - u) ^ 2 / (8 * (u * v)) = (v - u) ^ 2 / (4 * (u * v)) / 2 := by
      field_simp; ring
    rw [e2]
    linarith

section order

variable {a : Fin (m + 1) → ℝ} (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)

include ha h0

/-- The bounds of the exponents `r` of the paper. -/
lemma exponent_bounds (p : Fin (m + 1)) :
    0 ≤ (Real.log (a (Fin.last m)) - Real.log (a p)) / 2 - Real.log (cum a p) ∧
      (Real.log (a (Fin.last m)) - Real.log (a p)) / 2 - Real.log (cum a p) ≤
        mesh a / (8 * a (Fin.last m) ^ 2) * (a p - a (Fin.last m)) := by
  induction p using Fin.reverseInduction with
  | last => simp [cum_last]
  | cast ν ih =>
    set b := a (Fin.last m) with hb
    set u := a ν.succ with hu
    set v := a ν.castSucc with hv
    have hb0 : 0 < b := h0 _
    have hu0 : 0 < u := h0 _
    have hv0 : 0 < v := h0 _
    have hbu : b ≤ u := ha.antitone (Fin.le_last _)
    have huv : u < v := ha ν.castSucc_lt_succ
    have hm : v - u ≤ mesh a := le_mesh a ν
    obtain ⟨f1, f2⟩ := log_bounds hu0 hv0
    have e : Real.log (cum a ν.castSucc) =
        -Real.log ((v + u) / (2 * u)) + Real.log (cum a ν.succ) := by
      rw [cum_castSucc, Real.log_mul (by positivity) (cum_pos h0 _).ne', ← Real.log_inv, inv_div]
    have f3 : (v - u) ^ 2 / (8 * (u * v)) ≤ mesh a / (8 * b ^ 2) * (v - u) := by
      have h1 : (v - u) ^ 2 ≤ mesh a * (v - u) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hm (sub_pos.2 huv).le
      have h2 : 8 * b ^ 2 ≤ 8 * (u * v) := by nlinarith
      calc (v - u) ^ 2 / (8 * (u * v)) ≤ mesh a * (v - u) / (8 * b ^ 2) :=
            div_le_div₀ ((sq_nonneg _).trans h1) h1 (by positivity) h2
        _ = _ := by ring
    rw [e]
    constructor
    · linarith [ih.1]
    · have e2 : mesh a / (8 * b ^ 2) * (v - b) =
          mesh a / (8 * b ^ 2) * (v - u) + mesh a / (8 * b ^ 2) * (u - b) := by ring
      rw [e2]
      linarith [ih.2]

/-- The products are `(b / a_p) ^ (1/2) e^{-r}` with `0 ≤ r ≤ ε (a - b) / (8 b²)`. -/
lemma cum_eq (p : Fin (m + 1)) : ∃ r, 0 ≤ r ∧
    r ≤ mesh a * (a 0 - a (Fin.last m)) / (8 * a (Fin.last m) ^ 2) ∧
    cum a p = (a (Fin.last m) / a p) ^ (1 / 2 : ℝ) * Real.exp (-r) := by
  obtain ⟨h1, h2⟩ := exponent_bounds ha h0 p
  refine ⟨_, h1, h2.trans ?_, ?_⟩
  · have hb := h0 (Fin.last m)
    have h3 : a p ≤ a 0 := ha.antitone (Fin.zero_le p)
    have h4 : 0 ≤ mesh a / (8 * a (Fin.last m) ^ 2) := by
      refine div_nonneg ?_ (by positivity)
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp [mesh]
      · have : a (⟨0, hm⟩ : Fin m).castSucc - a (⟨0, hm⟩ : Fin m).succ ≤ mesh a := le_mesh a _
        have h5 : 0 < a (⟨0, hm⟩ : Fin m).castSucc - a (⟨0, hm⟩ : Fin m).succ :=
          sub_pos.2 (ha (Fin.castSucc_lt_succ))
        linarith
    calc mesh a / (8 * a (Fin.last m) ^ 2) * (a p - a (Fin.last m)) ≤
          mesh a / (8 * a (Fin.last m) ^ 2) * (a 0 - a (Fin.last m)) :=
          mul_le_mul_of_nonneg_left (by linarith) h4
      _ = _ := by ring
  · have hb := h0 (Fin.last m)
    have hp := h0 p
    rw [Real.rpow_def_of_pos (div_pos hb hp), ← Real.exp_add, Real.log_div hb.ne' hp.ne']
    rw [← Real.exp_log (cum_pos h0 p)]
    congr 1
    rw [Real.log_exp]
    ring

variable {z : Fin (m + 1) → ℝ} (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1)

include hz

omit ha in
/-- The thresholds are ordered as the products of the bids and their total probabilities. -/
lemma order_iff (ν μ : Fin m) :
    z ν.succ > z μ.succ ↔ a ν.succ * θ a z ν.succ > a μ.succ * θ a z μ.succ := by
  rw [a_mul_θ_succ h0 z hz, a_mul_θ_succ h0 z hz]
  exact (W_strictMono h0 z).lt_iff_lt.symm

/-- The formula (3.7.4) of Part II of the supplement: for a good strategy the total probability of
the bids at least as high as `p` is the product of the numbers `2 a_λ / (a_{λ-1} + a_λ)` over the
lower bids. -/
theorem sum_θ_eq (hg : IsGood a (strat a z)) (p : Fin (m + 1)) :
    ∑ q with q ≤ p, θ a z q =
      ∏ lam : Fin m with p ≤ lam.castSucc, 2 * a lam.succ / (a lam.castSucc + a lam.succ) :=
  sum_eq_cum h0 (sum_θ h0 z) (two_mul_aθ ha h0 hz hg) p

/-- The products of the bids and their total probabilities, for a good strategy. -/
theorem aθ_eq (hg : IsGood a (strat a z)) (ν : Fin m) :
    a ν.succ * θ a z ν.succ = 1 / 2 * (a ν.castSucc - a ν.succ) * cum a ν.castSucc := by
  have h := two_mul_aθ ha h0 hz hg ν
  rw [sum_θ_eq ha h0 hz hg] at h
  unfold cum
  linarith

/-- **Proposition `oq:prop:order`.** Let `z ν.succ ∈ [0, 1]` be the thresholds of the good strategy,
`θ` the total probabilities of the bids, `a = a 0` the highest bid, `b = a (Fin.last m)` the lowest
bid and `ε = mesh a`. Then `z_ν > z_μ` if and only if `a_ν θ_ν > a_μ θ_μ`, and
`a_ν θ_ν = ½ (a_{ν-1} - a_ν) (b / a_{ν-1}) ^ (1/2) e^{-r_ν}` with `0 ≤ r_ν ≤ ε (a - b) / (8 b²)`.
Hence `z_ν > z_μ` whenever
`(a_{ν-1} - a_ν) a_{ν-1} ^ (-1/2) > e^{ε (a - b) / (8 b²)} (a_{μ-1} - a_μ) a_{μ-1} ^ (-1/2)`. -/
theorem prop_order (hg : IsGood a (strat a z)) :
    (∀ ν μ : Fin m,
      z ν.succ > z μ.succ ↔ a ν.succ * θ a z ν.succ > a μ.succ * θ a z μ.succ) ∧
    (∀ ν : Fin m, ∃ r : ℝ, 0 ≤ r ∧
      r ≤ mesh a * (a 0 - a (Fin.last m)) / (8 * a (Fin.last m) ^ 2) ∧
      a ν.succ * θ a z ν.succ = 1 / 2 * (a ν.castSucc - a ν.succ) *
        (a (Fin.last m) / a ν.castSucc) ^ (1 / 2 : ℝ) * Real.exp (-r)) ∧
    (∀ ν μ : Fin m,
      (a ν.castSucc - a ν.succ) * a ν.castSucc ^ (-(1 / 2) : ℝ) >
        Real.exp (mesh a * (a 0 - a (Fin.last m)) / (8 * a (Fin.last m) ^ 2)) *
          (a μ.castSucc - a μ.succ) * a μ.castSucc ^ (-(1 / 2) : ℝ) →
      z ν.succ > z μ.succ) := by
  have key : ∀ ν : Fin m, ∃ r : ℝ, 0 ≤ r ∧
      r ≤ mesh a * (a 0 - a (Fin.last m)) / (8 * a (Fin.last m) ^ 2) ∧
      a ν.succ * θ a z ν.succ = 1 / 2 * (a ν.castSucc - a ν.succ) *
        (a (Fin.last m) / a ν.castSucc) ^ (1 / 2 : ℝ) * Real.exp (-r) := by
    intro ν
    obtain ⟨r, hr0, hr1, hr2⟩ := cum_eq ha h0 ν.castSucc
    exact ⟨r, hr0, hr1, by rw [aθ_eq ha h0 hz hg, hr2]; ring⟩
  refine ⟨order_iff h0 hz, key, fun ν μ h => ?_⟩
  rw [order_iff h0 hz]
  obtain ⟨r, hr0, hr1, hr2⟩ := key ν
  obtain ⟨s, hs0, hs1, hs2⟩ := key μ
  set R := mesh a * (a 0 - a (Fin.last m)) / (8 * a (Fin.last m) ^ 2) with hR
  have hb := h0 (Fin.last m)
  have e : ∀ κ : Fin m, (a (Fin.last m) / a κ.castSucc) ^ (1 / 2 : ℝ) =
      a (Fin.last m) ^ (1 / 2 : ℝ) * a κ.castSucc ^ (-(1 / 2) : ℝ) := by
    intro κ
    rw [Real.div_rpow hb.le (h0 _).le, Real.rpow_neg (h0 _).le, div_eq_mul_inv]
  have hB : 0 < a (Fin.last m) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  set B := a (Fin.last m) ^ (1 / 2 : ℝ) with hBdef
  set A := (a ν.castSucc - a ν.succ) * a ν.castSucc ^ (-(1 / 2) : ℝ) with hA
  set C := (a μ.castSucc - a μ.succ) * a μ.castSucc ^ (-(1 / 2) : ℝ) with hC
  have hC0 : 0 < C := mul_pos (sub_pos.2 (ha μ.castSucc_lt_succ)) (Real.rpow_pos_of_pos (h0 _) _)
  have hA0 : 0 < A := mul_pos (sub_pos.2 (ha ν.castSucc_lt_succ)) (Real.rpow_pos_of_pos (h0 _) _)
  have h1 : a ν.succ * θ a z ν.succ = 1 / 2 * B * A * Real.exp (-r) := by
    rw [hr2, e, hA]; ring
  have h2 : a μ.succ * θ a z μ.succ = 1 / 2 * B * C * Real.exp (-s) := by
    rw [hs2, e, hC]; ring
  have h3 : Real.exp R * C < A := by
    have : Real.exp R * (a μ.castSucc - a μ.succ) * a μ.castSucc ^ (-(1 / 2) : ℝ) =
        Real.exp R * C := by rw [hC]; ring
    rw [← this]; exact h
  have h4 : C * Real.exp (-s) ≤ C := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have h5 : C < A * Real.exp (-r) := by
    calc C = Real.exp R * C * Real.exp (-R) := by
          rw [mul_assoc, mul_comm C, ← mul_assoc, ← Real.exp_add]; simp
      _ < A * Real.exp (-R) := mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
      _ ≤ A * Real.exp (-r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA0.le
  rw [h1, h2]
  have h6 : C * Real.exp (-s) < A * Real.exp (-r) := lt_of_le_of_lt h4 h5
  have h7 : 0 < 1 / 2 * B := by positivity
  calc 1 / 2 * B * C * Real.exp (-s) = 1 / 2 * B * (C * Real.exp (-s)) := by ring
    _ < 1 / 2 * B * (A * Real.exp (-r)) := mul_lt_mul_of_pos_left h6 h7
    _ = 1 / 2 * B * A * Real.exp (-r) := by ring

end order

/-! ## Discrete hands -/

section discrete

variable {a z : Fin (m + 1) → ℝ}

/-- With thresholds that are multiples of `1 / N` the behaviour is constant on the intervals
`[k/N, (k+1)/N)`. -/
lemma isStep_strat {N : ℕ} (hN : 0 < N) (hzN : ∀ ν : Fin m, ∃ k : ℕ, z ν.succ = k / N) :
    IsStep N (strat a z) := by
  intro k _ x hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine strat_congr fun ν => ?_
  obtain ⟨c, hc⟩ := hzN ν
  rw [hc]
  constructor
  · intro h
    exact lt_of_le_of_lt hx.1 h
  · intro h
    rw [div_lt_div_iff_of_pos_right hN'] at h
    have h1 : k + 1 ≤ c := by exact_mod_cast h
    refine hx.2.trans_le ?_
    rw [div_le_div_iff_of_pos_right hN']
    exact_mod_cast h1

/-- Multiples of `1 / N` are multiples of `1 / S` if `N` divides `S`. -/
private lemma multiples {N S : ℕ} (hS : 0 < S) (hNS : N ∣ S)
    (hzN : ∀ ν : Fin m, ∃ k : ℕ, z ν.succ = k / N) (ν : Fin m) : ∃ c : ℕ, z ν.succ = c / S := by
  obtain ⟨c, hc⟩ := hzN ν
  obtain ⟨t, rfl⟩ := hNS
  have ht : (0 : ℝ) < t := by
    have : 0 < t := Nat.pos_of_mul_pos_left hS
    exact_mod_cast this
  refine ⟨c * t, ?_⟩
  rw [hc]
  push_cast
  rw [mul_div_mul_right _ _ ht.ne']

/-- If the thresholds are multiples of `1 / S`, the hand `s` may play as the continuous hand `s / S`
or as the continuous hand `(s + 1/2) / S`. -/
lemma sample_strat {S : ℕ} (hS : 0 < S) (hzS : ∀ ν : Fin m, ∃ c : ℕ, z ν.succ = c / S) :
    sample S (strat a z) = fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  funext s
  unfold sample
  refine strat_congr fun ν => ?_
  obtain ⟨c, hc⟩ := hzS ν
  rw [hc, div_lt_div_iff_of_pos_right hS', div_lt_div_iff_of_pos_right hS']
  constructor
  · intro h
    have h1 : s + 1 ≤ c := by exact_mod_cast h
    have h2 : (s : ℝ) + 1 ≤ c := by exact_mod_cast h1
    linarith
  · intro h
    linarith

/-- Corollary `oq:cor:discrete` (a) as a consequence of the transfer theorem `oq:thm:transfer`, as
in the paper. `cor_discrete_a` proves it without this hypothesis. -/
theorem cor_discrete_a_of_transfer (hTr : (game a).TransferStatement) (hg : IsGood a (strat a z))
    {N S : ℕ} (hN : 0 < N) (hS : 0 < S) (hNS : N ∣ S)
    (hzN : ∀ ν : Fin m, ∃ k : ℕ, z ν.succ = k / N) :
    IsGoodW a S fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S) := by
  have hst := isStep_strat (a := a) hN hzN
  have h := (hTr N S hN hS hNS _ _ hst hst ((isGood_iff_isEqC _).1 hg)).1
  rw [sample_strat hS (multiples hS hNS hzN)] at h
  exact (isGoodW_iff_isEqW S _).2 h

/-- If every hand of `[s/S, (s+1)/S)` behaves as the midpoint, the sums over the midpoints are the
integrals. -/
lemma sum_midpoints (h0 : ∀ i, 0 < a i) {S : ℕ} (hS : 0 < S)
    (hmid : ∀ s : ℕ, ∀ x ∈ Set.Ico ((s : ℝ) / S) (((s : ℝ) + 1) / S),
      strat a z x = strat a z (((s : ℝ) + 1 / 2) / S)) (p : Fin (m + 1)) (s : ℕ) :
    ∑ y ∈ range s, strat a z (((y : ℝ) + 1 / 2) / S) p =
      S * ∫ x in (0 : ℝ)..((s : ℝ) / S), strat a z x p := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  induction s with
  | zero => simp
  | succ s ih =>
    have hi := HandGame.intervalIntegrable_strat (isStrat_strat h0 z) p
    rw [sum_range_succ, ih, ← intervalIntegral.integral_add_adjacent_intervals
      (hi 0 ((s : ℝ) / S)) (hi ((s : ℝ) / S) (((s + 1 : ℕ) : ℝ) / S)), mul_add]
    congr 1
    have hle : (s : ℝ) / S ≤ ((s + 1 : ℕ) : ℝ) / S := by
      rw [div_le_div_iff_of_pos_right hS']; push_cast; linarith
    have hne : ∀ᵐ x : ℝ, x ≠ ((s + 1 : ℕ) : ℝ) / S := by simp [ae_iff]
    have e : ∫ x in ((s : ℝ) / S)..(((s + 1 : ℕ) : ℝ) / S), strat a z x p =
        ∫ _x in ((s : ℝ) / S)..(((s + 1 : ℕ) : ℝ) / S), strat a z (((s : ℝ) + 1 / 2) / S) p := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with x hx hxI
      rw [Set.uIoc_of_le hle] at hxI
      have hxS : x ∈ Set.Ico ((s : ℝ) / S) (((s : ℝ) + 1) / S) := by
        refine ⟨hxI.1.le, ?_⟩
        have := lt_of_le_of_ne hxI.2 hx
        push_cast at this
        exact this
      rw [hmid s x hxS]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- **Corollary `oq:cor:discrete` (a).** Let `z ν.succ ∈ [0, 1]` be the thresholds of the good
strategy of the game with hands uniform on `[0, 1]`, and let them be multiples of `1 / N`. If `N`
divides `S`, the strategy with which the hand `s` of the `S` hands `0, …, S - 1` plays as the
continuous hand `(s + 1/2) / S` is good in the game with `S` hands; that is, it forms an equilibrium
with itself. -/
theorem cor_discrete_a (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)
    (hz : ∀ ν : Fin m, z ν.succ ∈ Set.Icc (0 : ℝ) 1) (hg : IsGood a (strat a z))
    {N S : ℕ} (hN : 0 < N) (hS : 0 < S) (hNS : N ∣ S)
    (hzN : ∀ ν : Fin m, ∃ k : ℕ, z ν.succ = k / N) :
    IsGoodW a S (fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S)) ∧
      (game a).IsEqW wR S (fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S))
        (fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S)) := by
  rw [← isGoodW_iff_isEqW, and_self_iff]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hzS := multiples hS hNS hzN
  -- a hand whose midpoint lies below a threshold is an interval below the threshold
  have hlow : ∀ (s : ℕ) (ν : Fin m), ((s : ℝ) + 1 / 2) / S < z ν.succ →
      ((s : ℝ) + 1) / S ≤ z ν.succ := by
    intro s ν h
    obtain ⟨c, hc⟩ := hzS ν
    rw [hc, div_lt_div_iff_of_pos_right hS'] at h
    rw [hc, div_le_div_iff_of_pos_right hS']
    have h1 : (s : ℝ) < c := by linarith
    have h2 : s + 1 ≤ c := by exact_mod_cast h1
    exact_mod_cast h2
  have hmid : ∀ s : ℕ, ∀ x ∈ Set.Ico ((s : ℝ) / S) (((s : ℝ) + 1) / S),
      strat a z x = strat a z (((s : ℝ) + 1 / 2) / S) := by
    intro s x hx
    refine strat_congr fun ν => ⟨fun h => ?_, fun h => hx.2.trans_le (hlow s ν h)⟩
    obtain ⟨c, hc⟩ := hzS ν
    rw [hc] at h ⊢
    have h1 := hx.1.trans_lt h
    rw [div_lt_div_iff_of_pos_right hS'] at h1 ⊢
    have h2 : s + 1 ≤ c := by exact_mod_cast h1
    have h3 : (s : ℝ) + 1 ≤ c := by exact_mod_cast h2
    linarith
  have hsum := sum_midpoints h0 hS hmid
  have hz' := fun ν => (hz ν).1
  have hmono := (W_strictMono h0 z).monotone
  -- the totals of the bids through the weights
  have hT : ∀ p, ∀ s < S, (game a).tot1 wR S
      (fun s : ℕ => strat a z (((s : ℝ) + 1 / 2) / S)) p s = S * cst a (θ a z) 0 +
        S * (W a z (cut z ((s : ℝ) / S) p) + W a z (cut z (((s + 1 : ℕ) : ℝ) / S) p)) := by
    intro p s hs
    rw [tot1_game _ p hs, hsum, hsum, integral_strat h0 z hz' (by positivity),
      integral_strat h0 z hz' (by positivity)]
    have e : cst a (fun q => ∑ y ∈ range S, strat a z (((y : ℝ) + 1 / 2) / S) q) p =
        S * cst a (θ a z) p := by
      simp_rw [hsum, div_self hS'.ne']
      exact cst_mul a (θ a z) S p
    rw [e, cst_eq ha h0 hz hg p]
    have := h0 p
    field_simp
  refine isGoodW_of_pointwise (fun s _ => ⟨strat_nonneg h0 z _, sum_strat h0 z _⟩)
    fun s hs p hp p' => ?_
  rw [hT p' s hs, hT p s hs]
  have hused : p = 0 ∨ ((s : ℝ) + 1 / 2) / S < z p := by
    by_contra h
    exact hp (ite_eq_right h)
  have h1 : cut z ((s : ℝ) / S) p = (s : ℝ) / S ∧
      cut z (((s + 1 : ℕ) : ℝ) / S) p = ((s + 1 : ℕ) : ℝ) / S := by
    induction p using Fin.cases with
    | zero => exact ⟨cut_zero _ _, cut_zero _ _⟩
    | succ ν =>
      rcases hused with h | h
      · exact absurd h (Fin.succ_ne_zero ν)
      · have h2 := hlow s ν h
        have h3 : (s : ℝ) / S ≤ ((s : ℝ) + 1) / S := by
          rw [div_le_div_iff_of_pos_right hS']; linarith
        rw [cut_succ, cut_succ]
        push_cast
        exact ⟨min_eq_left (h3.trans h2), min_eq_left h2⟩
  rw [h1.1, h1.2]
  have h4 := hmono (cut_le z ((s : ℝ) / S) p')
  have h5 := hmono (cut_le z (((s + 1 : ℕ) : ℝ) / S) p')
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hS'.le
  linarith

/-- For rational bids the corollary applies: there is an `N > 0` such that for every multiple
`S > 0` of `N` the good strategy of the continuous game is good with `S` hands. -/
theorem cor_discrete_a_rational (ha : StrictAnti a) (h0 : ∀ i, 0 < a i)
    (hq : ∀ i, ∃ q : ℚ, a i = q) : ∃ N : ℕ, 0 < N ∧ ∀ S : ℕ, 0 < S → N ∣ S →
      IsGoodW a S fun s : ℕ => strat a (thr a) (((s : ℝ) + 1 / 2) / S) := by
  obtain ⟨N, hN, h⟩ := exists_denominator_thr ha h0 hq
  exact ⟨N, hN, fun S hS hNS => (cor_discrete_a ha h0 (fun ν => thr_mem ha h0 ν.succ)
    (good_thr ha h0) hN hS hNS fun ν => h ν.succ).1⟩

end discrete

/-! ## Examples: two bids, and the table of thresholds -/

/-- For two bids `a > b` the threshold of the good strategy is `(a - b) / a`, the end of the zone of
bluffing of the good strategy in the book. -/
theorem thr_two {a b : ℝ} (hb : 0 < b) (hab : b < a) : thr ![a, b] 1 = (a - b) / a := by
  have ha : 0 < a := hb.trans hab
  have c1 : cum ![a, b] 1 = 1 := cum_last _
  have c0 : cum ![a, b] 0 = 2 * b / (a + b) :=
    (cum_castSucc ![a, b] (0 : Fin 1)).trans (by
      change 2 * b / (a + b) * cum ![a, b] 1 = _
      rw [c1, mul_one])
  have l0 : lev ![a, b] 0 = 2 * a * b / (a + b) := by
    change a * cum ![a, b] 0 = _
    rw [c0]; ring
  have l1 : lev ![a, b] 1 = (a - b) * b / (a + b) := by
    change (a - b) / 2 * cum ![a, b] 0 = _
    rw [c0]; ring
  have e : thr ![a, b] 1 = min (lev ![a, b] 0) (lev ![a, b] 1) / a +
      min (lev ![a, b] 1) (lev ![a, b] 1) / b := Fin.sum_univ_two _
  have h : lev ![a, b] 1 ≤ lev ![a, b] 0 := by
    rw [l0, l1]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  rw [e, min_eq_right h, min_self, l1]
  field_simp
  ring

private lemma table_321 : thr ![3, 2, 1] 1 = 22 / 45 ∧ thr ![3, 2, 1] 2 = 26 / 45 := by
  have c2 : cum ![3, 2, 1] 2 = 1 := cum_last _
  have c1 : cum ![3, 2, 1] 1 = 2 / 3 :=
    (cum_castSucc ![3, 2, 1] (1 : Fin 2)).trans (by
      change 2 * (1 : ℝ) / (2 + 1) * cum ![3, 2, 1] 2 = _
      rw [c2]; norm_num)
  have c0 : cum ![3, 2, 1] 0 = 8 / 15 :=
    (cum_castSucc ![3, 2, 1] (0 : Fin 2)).trans (by
      change 2 * (2 : ℝ) / (3 + 2) * cum ![3, 2, 1] 1 = _
      rw [c1]; norm_num)
  have l0 : lev ![3, 2, 1] 0 = 8 / 5 := by
    change (3 : ℝ) * cum ![3, 2, 1] 0 = _
    rw [c0]; norm_num
  have l1 : lev ![3, 2, 1] 1 = 4 / 15 := by
    change ((3 : ℝ) - 2) / 2 * cum ![3, 2, 1] 0 = _
    rw [c0]; norm_num
  have l2 : lev ![3, 2, 1] 2 = 1 / 3 := by
    change ((2 : ℝ) - 1) / 2 * cum ![3, 2, 1] 1 = _
    rw [c1]; norm_num
  have e : ∀ j, thr ![3, 2, 1] j = min (lev ![3, 2, 1] 0) (lev ![3, 2, 1] j) / 3 +
      min (lev ![3, 2, 1] 1) (lev ![3, 2, 1] j) / 2 +
      min (lev ![3, 2, 1] 2) (lev ![3, 2, 1] j) / 1 := fun j => Fin.sum_univ_three _
  rw [e, e, l0, l1, l2]
  norm_num

private lemma table_421 : thr ![4, 2, 1] 1 = 2 / 3 ∧ thr ![4, 2, 1] 2 = 7 / 12 := by
  have c2 : cum ![4, 2, 1] 2 = 1 := cum_last _
  have c1 : cum ![4, 2, 1] 1 = 2 / 3 :=
    (cum_castSucc ![4, 2, 1] (1 : Fin 2)).trans (by
      change 2 * (1 : ℝ) / (2 + 1) * cum ![4, 2, 1] 2 = _
      rw [c2]; norm_num)
  have c0 : cum ![4, 2, 1] 0 = 4 / 9 :=
    (cum_castSucc ![4, 2, 1] (0 : Fin 2)).trans (by
      change 2 * (2 : ℝ) / (4 + 2) * cum ![4, 2, 1] 1 = _
      rw [c1]; norm_num)
  have l0 : lev ![4, 2, 1] 0 = 16 / 9 := by
    change (4 : ℝ) * cum ![4, 2, 1] 0 = _
    rw [c0]; norm_num
  have l1 : lev ![4, 2, 1] 1 = 4 / 9 := by
    change ((4 : ℝ) - 2) / 2 * cum ![4, 2, 1] 0 = _
    rw [c0]; norm_num
  have l2 : lev ![4, 2, 1] 2 = 1 / 3 := by
    change ((2 : ℝ) - 1) / 2 * cum ![4, 2, 1] 1 = _
    rw [c1]; norm_num
  have e : ∀ j, thr ![4, 2, 1] j = min (lev ![4, 2, 1] 0) (lev ![4, 2, 1] j) / 4 +
      min (lev ![4, 2, 1] 1) (lev ![4, 2, 1] j) / 2 +
      min (lev ![4, 2, 1] 2) (lev ![4, 2, 1] j) / 1 := fun j => Fin.sum_univ_three _
  rw [e, e, l0, l1, l2]
  norm_num

private lemma table_5321 : thr ![5, 3, 2, 1] 1 = 17 / 25 ∧ thr ![5, 3, 2, 1] 2 = 122 / 225 ∧
    thr ![5, 3, 2, 1] 3 = 29 / 45 := by
  have c3 : cum ![5, 3, 2, 1] 3 = 1 := cum_last _
  have c2 : cum ![5, 3, 2, 1] 2 = 2 / 3 :=
    (cum_castSucc ![5, 3, 2, 1] (2 : Fin 3)).trans (by
      change 2 * (1 : ℝ) / (2 + 1) * cum ![5, 3, 2, 1] 3 = _
      rw [c3]; norm_num)
  have c1 : cum ![5, 3, 2, 1] 1 = 8 / 15 :=
    (cum_castSucc ![5, 3, 2, 1] (1 : Fin 3)).trans (by
      change 2 * (2 : ℝ) / (3 + 2) * cum ![5, 3, 2, 1] 2 = _
      rw [c2]; norm_num)
  have c0 : cum ![5, 3, 2, 1] 0 = 2 / 5 :=
    (cum_castSucc ![5, 3, 2, 1] (0 : Fin 3)).trans (by
      change 2 * (3 : ℝ) / (5 + 3) * cum ![5, 3, 2, 1] 1 = _
      rw [c1]; norm_num)
  have l0 : lev ![5, 3, 2, 1] 0 = 2 := by
    change (5 : ℝ) * cum ![5, 3, 2, 1] 0 = _
    rw [c0]; norm_num
  have l1 : lev ![5, 3, 2, 1] 1 = 2 / 5 := by
    change ((5 : ℝ) - 3) / 2 * cum ![5, 3, 2, 1] 0 = _
    rw [c0]; norm_num
  have l2 : lev ![5, 3, 2, 1] 2 = 4 / 15 := by
    change ((3 : ℝ) - 2) / 2 * cum ![5, 3, 2, 1] 1 = _
    rw [c1]; norm_num
  have l3 : lev ![5, 3, 2, 1] 3 = 1 / 3 := by
    change ((2 : ℝ) - 1) / 2 * cum ![5, 3, 2, 1] 2 = _
    rw [c2]; norm_num
  have e : ∀ j, thr ![5, 3, 2, 1] j = min (lev ![5, 3, 2, 1] 0) (lev ![5, 3, 2, 1] j) / 5 +
      min (lev ![5, 3, 2, 1] 1) (lev ![5, 3, 2, 1] j) / 3 +
      min (lev ![5, 3, 2, 1] 2) (lev ![5, 3, 2, 1] j) / 2 +
      min (lev ![5, 3, 2, 1] 3) (lev ![5, 3, 2, 1] j) / 1 := fun j => Fin.sum_univ_four _
  rw [e, e, e, l0, l1, l2, l3]
  norm_num

/-- `N` is the least common denominator of the numbers `x` (which are nonnegative). -/
def IsLcd {n : ℕ} (x : Fin n → ℝ) (N : ℕ) : Prop :=
  IsLeast {M : ℕ | 0 < M ∧ ∀ i, ∃ k : ℕ, x i = k / M} N

private lemma isLcd_of {n N p : ℕ} {x : Fin n → ℝ} (hN : 0 < N) (hx : ∀ i, ∃ k : ℕ, x i = k / N)
    (i : Fin n) (hi : x i = p / N) (hp : Nat.Coprime N p) : IsLcd x N := by
  refine ⟨⟨hN, hx⟩, fun M hM => ?_⟩
  obtain ⟨k, hk⟩ := hM.2 i
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.1.ne'
  rw [hi, div_eq_div_iff hN' hM'] at hk
  have h1 : p * M = k * N := by exact_mod_cast hk
  exact Nat.le_of_dvd hM.1 (hp.dvd_of_dvd_mul_left ⟨k, by rw [h1, mul_comm]⟩)

/-- **Table `oq:tab:ab`**: the thresholds `z_2, z_3, …` of the good strategy for the bids `3, 2, 1`,
for the bids `4, 2, 1` and for the bids `5, 3, 2, 1`, and their least common denominators. -/
theorem table_ab :
    (thr ![3, 2, 1] 1 = 22 / 45 ∧ thr ![3, 2, 1] 2 = 26 / 45 ∧
      IsLcd (fun ν : Fin 2 => thr ![3, 2, 1] ν.succ) 45) ∧
    (thr ![4, 2, 1] 1 = 2 / 3 ∧ thr ![4, 2, 1] 2 = 7 / 12 ∧
      IsLcd (fun ν : Fin 2 => thr ![4, 2, 1] ν.succ) 12) ∧
    (thr ![5, 3, 2, 1] 1 = 17 / 25 ∧ thr ![5, 3, 2, 1] 2 = 122 / 225 ∧
      thr ![5, 3, 2, 1] 3 = 29 / 45 ∧
      IsLcd (fun ν : Fin 3 => thr ![5, 3, 2, 1] ν.succ) 225) := by
  obtain ⟨h1, h2⟩ := table_321
  obtain ⟨k1, k2⟩ := table_421
  obtain ⟨l1, l2, l3⟩ := table_5321
  refine ⟨⟨h1, h2, ?_⟩, ⟨k1, k2, ?_⟩, l1, l2, l3, ?_⟩
  · refine isLcd_of (p := 22) (by norm_num) (fun ν => ?_) 0 (h1.trans (by norm_num)) (by norm_num)
    fin_cases ν
    · exact ⟨22, h1.trans (by norm_num)⟩
    · exact ⟨26, h2.trans (by norm_num)⟩
  · refine isLcd_of (p := 7) (by norm_num) (fun ν => ?_) 1 (k2.trans (by norm_num)) (by norm_num)
    fin_cases ν
    · exact ⟨8, k1.trans (by norm_num)⟩
    · exact ⟨7, k2.trans (by norm_num)⟩
  · refine isLcd_of (p := 122) (by norm_num) (fun ν => ?_) 1 (l2.trans (by norm_num)) (by norm_num)
    fin_cases ν
    · exact ⟨153, l1.trans (by norm_num)⟩
    · exact ⟨122, l2.trans (by norm_num)⟩
    · exact ⟨145, l3.trans (by norm_num)⟩

/-- The corollary for the bids `3, 2, 1`, the first row of the table: the hypotheses hold with
`N = 45`. -/
theorem example_321 {S : ℕ} (hS : 0 < S) (h45 : 45 ∣ S) :
    IsGoodW ![3, 2, 1] S fun s : ℕ => strat ![3, 2, 1] ![1, 22 / 45, 26 / 45]
      (((s : ℝ) + 1 / 2) / S) := by
  have ha : StrictAnti (![3, 2, 1] : Fin 3 → ℝ) := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i <;> norm_num
  have h0 : ∀ i, 0 < (![3, 2, 1] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hz : thr ![3, 2, 1] = ![1, 22 / 45, 26 / 45] := by
    funext i
    fin_cases i
    · exact thr_zero ha h0
    · exact table_321.1
    · exact table_321.2
  rw [← hz]
  refine (cor_discrete_a ha h0 (fun ν => thr_mem ha h0 ν.succ) (good_thr ha h0)
    (by norm_num : 0 < 45) hS h45 fun ν => ?_).1
  rw [hz]
  fin_cases ν
  · exact ⟨22, by norm_num⟩
  · exact ⟨26, by norm_num⟩

end VNOpen.Bids
