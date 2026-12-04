import KuhnLean.VNOpen.RaiseThmA

/-!
# Alternating bids with any number of raises: the theorem

Theorem `oq:thm:raise` of the paper (chapter "Alternating bids with any number of raises"): the
order of the cut points, the equilibrium in pure strategies and the value of the game.

* `thm_raise_of`: for stakes `1 = s_0 < s_1 < ⋯ < s_K`, the statement `RaiseStatement` of
  `RaiseDefs.lean`, given the formulas for the gains (`GainFormulas`) and for the strategies of the
  theorem (`WeightFormulas`) of `RaiseGainDefs.lean`.
* `ThmAux.stakes_limit`, `ThmAux.stakes_pot`: limit betting and pot-limit betting are examples of
  such stakes.

The order is proved in `RaiseIdent.lean`. The best replies are compared hand by hand: against the
strategies of the theorem, the plans of a player who faces the first bet (the second player) or the
second bet (the first player, who has made the first one) differ by `callGain` and `betGain`
(`tele1`, `tele2`), so that the best plan gains `bestGain` more than folding, and the plan of the
theorem is best (`RaiseThmA.lean`). The first player's gain with the hand `x` is `topGain x`, which
is `2x - 1 + 2 (β_1 - x)⁺ + ∑_m 2 d_m (x - t_m)⁺`, and its integral is `β_1² + ∑_m d_m V_m² = β_1`.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.Raise

namespace ThmAux

variable {s : ℕ → ℝ} {K : ℕ}

/-! ## The pure strategies are strategies -/

lemma measurable_resp (K : ℕ) (Y C T : ℕ → ℝ) (f ℓ : ℕ) :
    Measurable fun z : ℝ => Raise.resp K Y C T f ℓ z := by
  induction f generalizing ℓ with
  | zero => exact measurable_const
  | succ f ih =>
    unfold Raise.resp
    refine Measurable.ite (MeasurableSet.const _) measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite ((MeasurableSet.const _).inter measurableSet_Iio) measurable_const ?_
    exact Measurable.ite ((MeasurableSet.const _).union measurableSet_Iio) measurable_const (ih _)

lemma isStrat1 (s : ℕ → ℝ) (K : ℕ) : IsStrat (pureS (strat1C s K)) := by
  refine isStrat_pureS' fun p => ?_
  have h : Measurable fun x : ℝ => plan1N K (β s K 1) (y s K) (c s K) (t s K) x := by
    unfold plan1N
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const (measurable_resp ..))
  exact h (t := {q | toPlan1 K q = p}) MeasurableSet.of_discrete

lemma isStrat2 (s : ℕ → ℝ) (K : ℕ) : IsStrat (pureS (strat2C s K)) := by
  refine isStrat_pureS' fun p => ?_
  have h : Measurable fun x : ℝ => plan2N K (y s K) (c s K) (t s K) x := measurable_resp ..
  exact h (t := {q | toPlan2 K q = p}) MeasurableSet.of_discrete

/-! ## The bets and calls of the strategies -/

lemma ite_or_eq {u v w z : ℝ} (h : v ≤ w) (hz : z < 1) :
    (if (u ≤ z ∧ z < v) ∨ w ≤ z then (1 : ℝ) else 0) = ind u v z + ind w 1 z := by
  unfold ind
  by_cases h1 : w ≤ z
  · rw [ite_eq_left (Or.inr h1), ite_eq_right (by rintro ⟨-, h2⟩; linarith), ite_eq_left ⟨h1, hz⟩,
      zero_add]
  · rw [ite_eq_right (c := w ≤ z ∧ z < 1) (by rintro ⟨h2, -⟩; exact h1 h2), add_zero]
    simp only [h1, or_false]

lemma ind_self (u z : ℝ) : ind u u z = 0 := by
  unfold ind; rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith)]

/-- There is no `(K+1)`th bet: the hands that would make it form empty intervals. -/
lemma ind_last (hs : Stakes K s) (z : ℝ) :
    ind (lo s K (K + 1)) (hi s K (K + 1)) z + ind (t s K (K + 1)) 1 z = 0 := by
  have h1 : hi s K (K + 1) = lo s K (K + 1) := by
    have := hi_sub_lo (s := s) (K := K) (K + 1)
    rw [β_last hs] at this
    linarith
  rw [h1, t_last hs, ind_self, ind_self, add_zero]

/-- With which hands the second player makes the `ℓ`th bet. -/
lemma bet2_eq (hs : Stakes K s) (hW : WeightFormulas K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (he : Even ℓ) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    bet2 (pureS (strat2C s K)) ℓ z = ind (lo s K ℓ) (hi s K ℓ) z + ind (t s K ℓ) 1 z := by
  rcases h2.lt_or_eq with h | rfl
  · have h3 := hi_lt_c hs (ℓ := ℓ) (by omega) (by omega)
    have h4 := c_lt_t hs (ℓ := ℓ) (by omega) (by omega)
    have h5 : ℓ ≠ 1 := by omega
    rw [hW.bet2 z hz ℓ h1 (by omega) he, ← ite_or_eq (by linarith) hz.2]
    unfold lo hi
    rw [ite_eq_right h5, ite_eq_right h5]
  · rw [ind_last hs]
    unfold bet2
    refine sum_eq_zero fun q _ => ite_eq_right ?_
    have := q.1.1.isLt
    omega

/-- With which hands the first player makes the `ℓ`th bet. -/
lemma bet1_eq (hs : Stakes K s) (hW : WeightFormulas K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1)
    (ho : Odd ℓ) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    bet1 (pureS (strat1C s K)) ℓ z = ind (lo s K ℓ) (hi s K ℓ) z + ind (t s K ℓ) 1 z := by
  rcases h2.lt_or_eq with h | rfl
  · have h3 := hi_lt_c hs (ℓ := ℓ) (by omega) (by omega)
    have h4 := c_lt_t hs (ℓ := ℓ) (by omega) (by omega)
    rw [← ite_or_eq (by linarith) hz.2]
    by_cases h5 : ℓ = 1
    · subst h5
      rw [hW.bet_first z hz]
      unfold lo hi
      simp only [hz.1, true_and, ite_true]
    · have h6 : 3 ≤ ℓ := by
        rcases ho with ⟨m, rfl⟩
        omega
      rw [hW.bet1 z hz ℓ h6 (by omega) ho]
      unfold lo hi
      rw [ite_eq_right h5, ite_eq_right h5]
  · rw [ind_last hs]
    unfold bet1
    refine sum_eq_zero fun q _ => ite_eq_right ?_
    have := q.1.1.isLt
    omega

/-- With which hands the second player calls the `ℓ`th bet. -/
lemma call2_eq (hW : WeightFormulas K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K)
    (ho : Odd ℓ) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    call2 (pureS (strat2C s K)) ℓ z = ind (c s K ℓ) (t s K (ℓ + 1)) z :=
  hW.call2 z hz ℓ h1 h2 ho

/-- With which hands the first player calls the `ℓ`th bet. -/
lemma call1_eq (hW : WeightFormulas K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K)
    (he : Even ℓ) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    call1 (pureS (strat1C s K)) ℓ z = ind (c s K ℓ) (t s K (ℓ + 1)) z :=
  hW.call1 z hz ℓ h1 h2 he

/-! ## The gains of the plans -/

/-- The gains of the first player's plans after the first bet, against the second player's
strategy. -/
lemma tele1 (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tele s K 2 x fun ℓ b => (game K s).gain1 (pureS (strat2C s K)) (toPlan1 K (ℓ, b)) x where
  call ℓ h1 h2 h3 := by
    have he : Even ℓ := Nat.even_iff.2 (by omega)
    rw [hG.callD1 _ (isStrat2 s K) x hx ℓ h1 h2 he]
    exact integral_call hs (by omega) h2 (fun z hz => bet2_eq hs hW h1 (by omega) he hz) hx
  bet ℓ h1 h2 h3 := by
    have he : Even ℓ := Nat.even_iff.2 (by omega)
    rw [hG.betD1 _ (isStrat2 s K) x hx ℓ h1 h2 he]
    exact integral_bet hs (by omega) h2 (fun z hz => bet2_eq hs hW h1 (by omega) he hz)
      (fun z hz => call2_eq hW (by omega) h2 (Nat.odd_iff.2 (by omega)) hz)
      (fun z hz => bet2_eq hs hW (by omega) (by omega) (Nat.even_iff.2 (by omega)) hz) hx
  last h := hG.last1 _ x (Nat.even_iff.2 (by omega))

/-- The gains of the second player's plans, against the first player's strategy. -/
lemma tele2 (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tele s K 1 z fun ℓ b => -(game K s).gain2 (pureS (strat1C s K)) (toPlan2 K (ℓ, b)) z where
  call ℓ h1 h2 h3 := by
    have ho : Odd ℓ := Nat.odd_iff.2 (by omega)
    have h4 := hG.callD2 _ (isStrat1 s K) z hz ℓ h1 h2 ho
    rw [integral_call hs h1 h2 (fun x hx => bet1_eq hs hW h1 (by omega) ho hx) hz] at h4
    linarith
  bet ℓ h1 h2 h3 := by
    have ho : Odd ℓ := Nat.odd_iff.2 (by omega)
    have h4 := hG.betD2 _ (isStrat1 s K) z hz ℓ h1 h2 ho
    rw [integral_bet hs h1 h2 (fun x hx => bet1_eq hs hW h1 (by omega) ho hx)
      (fun x hx => call1_eq hW (by omega) h2 (Nat.even_iff.2 (by omega)) hx)
      (fun x hx => bet1_eq hs hW (by omega) (by omega) (Nat.odd_iff.2 (by omega)) hx) hz] at h4
    linarith
  last h := congrArg Neg.neg (hG.last2 _ z (Nat.odd_iff.2 (by omega)))

lemma gain_check (hs : Stakes K s) (hG : GainFormulas K s) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game K s).gain1 (pureS (strat2C s K)) (toPlan1 K (0, true)) x = 2 * x - 1 := by
  rw [hG.check _ (isStrat2 s K) x hx, hs.zero, one_mul]

lemma gain_first (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game K s).gain1 (pureS (strat2C s K)) (toPlan1 K (2, false)) x =
      2 * β s K 1 - 1 + betGain s K 0 x := by
  have hK := hs.one_le
  rw [hG.first _ (isStrat2 s K) x hx]
  exact integral_first hs (fun z hz => call2_eq hW le_rfl hK odd_one hz)
    (fun z hz => bet2_eq hs hW le_rfl (by omega) even_two hz) hx

/-- The first player's best gain with the hand `x`:
`2x - 1 + 2 (β_1 - x)⁺ + ∑_m 2 d_m (x - t_m)⁺`. -/
def topGain (s : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  2 * x - 1 + 2 * max 0 (β s K 1 - x) + ∑ m ∈ Icc 1 K, 2 * d s m * max 0 (x - t s K m)

lemma topGain_eq (hs : Stakes K s) (x : ℝ) :
    topGain s K x = 2 * β s K 1 - 1 + bestGain s K 0 x := by
  unfold topGain bestGain
  rw [hs.zero, t_zero, zero_add]
  rcases le_total x (β s K 1) with h | h
  · rw [max_eq_right (show 0 ≤ β s K 1 - x by linarith),
      max_eq_left (show x - β s K 1 ≤ 0 by linarith)]
    ring
  · rw [max_eq_left (show β s K 1 - x ≤ 0 by linarith),
      max_eq_right (show 0 ≤ x - β s K 1 by linarith)]
    ring

lemma toPlan1_self {K : ℕ} (p : Plan1 K) : toPlan1 K (p.1.1.val, p.1.2) = p := by
  unfold toPlan1
  rw [dite_eq_left ⟨p.1.1.isLt, p.2⟩]

lemma toPlan2_self {K : ℕ} (p : Plan2 K) : toPlan2 K (p.1.1.val, p.1.2) = p := by
  unfold toPlan2
  rw [dite_eq_left ⟨p.1.1.isLt, p.2⟩]

/-- No plan of the first player gains more than `topGain`. -/
lemma gain1_le (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (p : Plan1 K) :
    (game K s).gain1 (pureS (strat2C s K)) p x ≤ topGain s K x := by
  rw [← toPlan1_self p]
  by_cases h0 : p.1.1.val = 0
  · rw [h0, p.2.2 h0, gain_check hs hG hx]
    unfold topGain
    have h1 := le_max_left 0 (β s K 1 - x)
    have h2 := tail_nonneg hs (j := 1) le_rfl x
    linarith
  · have h1 := p.2.1
    have h2 := p.1.1.isLt
    rw [Nat.even_iff] at h1
    have h3 := (tele1 hs hG hW hx).le hs (by omega) hx.2 (ℓ := p.1.1.val) (by omega) (by omega)
      (by omega) p.1.2
    have h4 := gain_first hs hG hW hx
    have h5 := betGain_add_le hs (ℓ := 0) hs.one_le hx.2
    rw [topGain_eq hs]
    rw [h4] at h3
    rw [zero_add] at h5
    linarith

/-- The plan of the theorem gains `topGain`. -/
lemma gain1_strat (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (game K s).gain1 (pureS (strat2C s K)) (strat1C s K x) x = topGain s K x := by
  unfold strat1C strat1 plan1N
  split_ifs with h1 h2
  · have h3 := t_lt_c' hs (ℓ := 0) hs.one_le
    rw [gain_first hs hG hW hx, topGain_eq hs,
      bestGain_of_le_t hs (by omega) (by rw [t_zero]; exact h1.le)]
    unfold betGain
    rw [t_zero] at h3
    rw [max_eq_left (by linarith [min_le_left x (t s K (0 + 2))]), mul_zero]
  · rw [gain_check hs hG hx]
    unfold topGain
    rw [max_eq_left (by linarith), tail_eq_zero hs h2.le]
    ring
  · have h3 := (tele1 hs hG hW hx).resp hs (by omega) hx.2 (K + 1) (ℓ := 2) le_rfl
      (by have := hs.one_le; omega) rfl (by omega)
    simp only [Prod.mk.eta] at h3
    rw [h3, gain_first hs hG hW hx, topGain_eq hs]
    have h4 := betGain_add_eq hs (ℓ := 0) hs.one_le hx.2 (not_lt.1 h2)
    rw [zero_add] at h4
    linarith

/-- No plan of the second player is better than that of the theorem. -/
lemma gain2_strat (hs : Stakes K s) (hG : GainFormulas K s) (hW : WeightFormulas K s) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : Plan2 K) :
    (game K s).gain2 (pureS (strat1C s K)) (strat2C s K z) z ≤
      (game K s).gain2 (pureS (strat1C s K)) q z := by
  have hT := tele2 hs hG hW hz
  have h1 := hT.resp hs le_rfl hz.2 (K + 1) (ℓ := 1) le_rfl (by omega) rfl (by omega)
  simp only [Prod.mk.eta] at h1
  have e : strat2C s K z = toPlan2 K (Raise.resp K (y s K) (c s K) (t s K) (K + 1) 1 z) := rfl
  rw [e]
  have h2 := q.2
  have h3 := q.1.1.isLt
  rw [Nat.odd_iff] at h2
  have h4 := hT.le hs le_rfl hz.2 (ℓ := q.1.1.val) (by omega) (by omega) (by omega) q.1.2
  simp only [toPlan2_self] at h4
  linarith

/-! ## The value -/

lemma integral_pos_sub {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∫ x in (0 : ℝ)..1, max 0 (x - u) = (1 - u) ^ 2 / 2 := by
  have hi : ∀ a b, IntervalIntegrable (fun x : ℝ => max 0 (x - u)) volume a b := fun a b =>
    (by fun_prop : Continuous fun x : ℝ => max 0 (x - u)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1)]
  have e1 : ∫ x in (0 : ℝ)..u, max 0 (x - u) = ∫ x in (0 : ℝ)..u, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h0] at hx
    exact max_eq_left (by linarith [hx.2])
  have e2 : ∫ x in u..(1 : ℝ), max 0 (x - u) = ∫ x in u..(1 : ℝ), (x - u) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h1] at hx
    exact max_eq_right (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
  simp

lemma integral_sub_pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∫ x in (0 : ℝ)..1, max 0 (u - x) = u ^ 2 / 2 := by
  have hi : ∀ a b, IntervalIntegrable (fun x : ℝ => max 0 (u - x)) volume a b := fun a b =>
    (by fun_prop : Continuous fun x : ℝ => max 0 (u - x)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u 1)]
  have e1 : ∫ x in (0 : ℝ)..u, max 0 (u - x) = ∫ x in (0 : ℝ)..u, (u - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h0] at hx
    exact max_eq_right (by linarith [hx.2])
  have e2 : ∫ x in u..(1 : ℝ), max 0 (u - x) = ∫ x in u..(1 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le h1] at hx
    exact max_eq_left (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_comp_sub_left (fun x => x), integral_id]
  simp

/-- The integral of the first player's best gain. -/
lemma integral_topGain (hs : Stakes K s) : ∫ x in (0 : ℝ)..1, topGain s K x = β s K 1 := by
  have hc1 : Continuous fun x : ℝ => 2 * x - 1 := by fun_prop
  have hc2 : Continuous fun x : ℝ => 2 * max 0 (β s K 1 - x) := by fun_prop
  have hc12 : Continuous fun x : ℝ => 2 * x - 1 + 2 * max 0 (β s K 1 - x) := by fun_prop
  have hc3 : ∀ m, Continuous fun x : ℝ => 2 * d s m * max 0 (x - t s K m) := fun m => by fun_prop
  have hc4 : Continuous fun x : ℝ => ∑ m ∈ Icc 1 K, 2 * d s m * max 0 (x - t s K m) :=
    continuous_finsetSum _ fun m _ => hc3 m
  have e : ∫ x in (0 : ℝ)..1, topGain s K x = ((∫ x in (0 : ℝ)..1, (2 * x - 1)) +
      ∫ x in (0 : ℝ)..1, 2 * max 0 (β s K 1 - x)) +
      ∫ x in (0 : ℝ)..1, ∑ m ∈ Icc 1 K, 2 * d s m * max 0 (x - t s K m) := by
    unfold topGain
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable 0 1)
      (hc4.intervalIntegrable 0 1), intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1)]
  have e1 : ∫ x in (0 : ℝ)..1, (2 * x - 1) = 0 := by
    have hc5 : Continuous fun x : ℝ => 2 * x := by fun_prop
    have hc6 : Continuous fun _ : ℝ => (1 : ℝ) := by fun_prop
    rw [intervalIntegral.integral_sub (hc5.intervalIntegrable 0 1) (hc6.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_id]
    simp
  have e2 : ∫ x in (0 : ℝ)..1, 2 * max 0 (β s K 1 - x) = β s K 1 ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      integral_sub_pos (β_one_pos hs).le (β_one_lt_one hs).le]
    ring
  have e3 : ∫ x in (0 : ℝ)..1, ∑ m ∈ Icc 1 K, 2 * d s m * max 0 (x - t s K m) =
      ∑ m ∈ Icc 1 K, d s m * V s K m ^ 2 := by
    rw [intervalIntegral.integral_finsetSum fun m _ => (hc3 m).intervalIntegrable 0 1]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    rw [intervalIntegral.integral_const_mul,
      integral_pos_sub (t_pos hs (by omega)).le (t_le_one hs (by omega))]
    unfold t
    ring
  rw [e, e1, e2, e3, zero_add]
  exact value_sum hs

/-! ## Examples of stakes -/

/-- Limit betting with bets of size `B`: `s_ℓ = 1 + ℓ B`. -/
lemma stakes_limit {K : ℕ} (hK : 1 ≤ K) {B : ℝ} (hB : 0 < B) : Stakes K fun ℓ => 1 + ℓ * B :=
  ⟨hK, by simp, fun ℓ _ => by push_cast; linarith⟩

/-- Pot-limit betting: `s_ℓ = 3^ℓ`. -/
lemma stakes_pot {K : ℕ} (hK : 1 ≤ K) : Stakes K fun ℓ => (3 : ℝ) ^ ℓ :=
  ⟨hK, by simp, fun ℓ _ => by
    rw [pow_succ]; have : (0 : ℝ) < 3 ^ ℓ := by positivity
    linarith⟩

end ThmAux

open ThmAux

/-- **Alternating bids with any number of raises** (Theorem `oq:thm:raise`): the order of the cut
points, the equilibrium in pure strategies, its value and the closed form of the value, given the
formulas for the gains and for the hands with which the strategies of the theorem bet and call. -/
theorem thm_raise_of {K : ℕ} {s : ℕ → ℝ} (hs : Stakes K s) (hG : GainFormulas K s)
    (hW : WeightFormulas K s) : RaiseStatement s K := by
  refine ⟨⟨β_one_pos hs, β_one_lt_y hs⟩, fun ℓ => c_lt_t hs, fun ℓ => t_lt_c hs, t_K_lt_one hs,
    ?_, ?_, β_one_eq hs⟩
  · refine HandGame.isEqC_of_pointwise _ (isStrat1 s K) (isStrat2 s K) (fun x hx p hp p' => ?_)
      fun z hz q hq q' => ?_
    · have h : strat1C s K x = p := by
        by_contra h0
        exact hp (by rw [pureS_apply, ite_eq_right h0])
      rw [← h, gain1_strat hs hG hW hx]
      exact gain1_le hs hG hW hx p'
    · have h : strat2C s K z = q := by
        by_contra h0
        exact hq (by rw [pureS_apply, ite_eq_right h0])
      rw [← h]
      exact gain2_strat hs hG hW hz q'
  · rw [HandGame.payC_eq1 _ (isStrat2 s K), ← integral_topGain hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [sum_pureS (strat1C s K) x, gain1_strat hs hG hW hx]

end VNOpen.Raise
