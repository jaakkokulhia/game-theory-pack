import KuhnLean.VNOpen.HandGame

/-!
# From hands uniform on `[0, 1]` to finitely many hands

This file proves Theorem `oq:thm:transfer` of the paper *Solutions to twenty-eight problems on von
Neumann poker*. Let a pair of strategies that are constant on the intervals `[k/N, (k+1)/N)` be an
equilibrium of a game with hands independent and uniform on `[0, 1]`, in which payments depend on
the hands only through which is higher. If `N` divides `S`, the strategies with which the hand `s`
of the game with `S` hands, independent and equally likely, equal hands paying nothing at a
showdown, behaves as the hands in `[s/S, (s+1)/S)` form an equilibrium of that game, with the same
value.

* `HandGame.transfer`: the theorem, for every game of hands (`HandGame`). Payments of the game with
  `S` hands are summed over the `S ^ 2` deals, so "the same value" reads `payW = S ^ 2 * payC`.
* `TransferAux.gain1_step`, `TransferAux.gain1_mid`, `TransferAux.gain2_mid`: against a step
  strategy the gain of a plan is affine on `[s/S, (s+1)/S]`, and the hand `s` of the game with `S`
  hands gains as much with it as the hand `(s + 1/2) / S` of `[0, 1]`.
* `TransferAux.integral_gain1_step`: so the integral of the gain over this interval is the total of
  the hand `s` divided by `S ^ 2`.
* `TransferAux.best_sample`: the plans used are best replies. The inequalities between the gains
  hold almost everywhere on the interval (`IsEqC.ae1`) and are integrated over it.
* `TransferAux.payW_sample`: the payments of any two step strategies, not only at an equilibrium.
* `TransferAux.sample_eq_mid`: the hand `s` behaves as the hand `(s + 1/2) / S` of `[0, 1]`.
* `TransferAux.exists_step_equilibrium`: an example, to show that the hypotheses of the theorem can
  be satisfied with a strategy that is not constant.
-/

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen

namespace TransferAux

/-! ### Step strategies -/

/-- If `N` divides `S`, a strategy that is constant on the intervals `[k/N, (k+1)/N)` is constant on
the intervals `[k/S, (k+1)/S)`. -/
lemma isStep_of_dvd {P : Type*} {N S : ℕ} {ξ : ℝ → P → ℝ} (hS : 0 < S) (hNS : N ∣ S)
    (h : IsStep N ξ) : IsStep S ξ := by
  obtain ⟨c, rfl⟩ := hNS
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hS
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hS
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  intro k hk x hx
  have hj : k / c < N := (Nat.div_lt_iff_lt_mul hc).2 hk
  have h1 : ((k / c : ℕ) : ℝ) * c ≤ k := by exact_mod_cast Nat.div_mul_le_self k c
  have h2 : (k : ℝ) + 1 ≤ (((k / c : ℕ) : ℝ) + 1) * c := by
    have : k + 1 ≤ (k / c + 1) * c := by
      have := Nat.lt_mul_div_succ k hc
      rw [mul_comm] at this
      exact this
    exact_mod_cast this
  have hle : ((k / c : ℕ) : ℝ) / N ≤ (k : ℝ) / (N * c : ℕ) := by
    push_cast
    rw [div_le_div_iff₀ hN' (mul_pos hN' hc')]
    nlinarith
  have hlt : ((k : ℝ) + 1) / (N * c : ℕ) ≤ (((k / c : ℕ) : ℝ) + 1) / N := by
    push_cast
    rw [div_le_div_iff₀ (mul_pos hN' hc') hN']
    nlinarith
  have hkk : (k : ℝ) / (N * c : ℕ) < ((k : ℝ) + 1) / (N * c : ℕ) := by
    push_cast
    exact div_lt_div_of_pos_right (by linarith) (mul_pos hN' hc')
  rw [h _ hj x ⟨hle.trans hx.1, hx.2.trans_le hlt⟩, h _ hj _ ⟨hle, hkk.trans_le hlt⟩]

/-- The integrals of two functions that agree on `[u, v)` are equal. -/
lemma integral_congr_Ico {f g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (h : ∀ x ∈ Set.Ico u v, f x = g x) :
    ∫ x in u..v, f x = ∫ x in u..v, g x := by
  have hne : ∀ᵐ y : ℝ, y ≠ v := by simp [ae_iff]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with y hy hyI
  rw [Set.uIoc_of_le huv] at hyI
  exact h y ⟨hyI.1.le, lt_of_le_of_ne hyI.2 hy⟩

/-- The ends of the intervals are in order. -/
lemma endpoints_le {S : ℕ} (hS : 0 < S) (k : ℕ) : (k : ℝ) / S ≤ ((k : ℝ) + 1) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  exact div_le_div_of_nonneg_right (by linarith) hS'.le

/-- The hands of `[k/S, (k+1)/S]` lie in `[0, 1]`. -/
lemma Icc_subset {S : ℕ} (hS : 0 < S) {k : ℕ} (hk : k < S) :
    Set.Icc ((k : ℝ) / S) (((k : ℝ) + 1) / S) ⊆ Set.Icc 0 1 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine Set.Icc_subset_Icc (by positivity) ?_
  rw [div_le_one hS']
  exact_mod_cast hk

/-- The hand `k` of the game with `S` hands behaves as the hand `(k + 1/2) / S` of `[0, 1]`. -/
lemma sample_eq_mid {P : Type*} {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} (h : IsStep S ξ) {k : ℕ}
    (hk : k < S) : sample S ξ k = ξ (((k : ℝ) + 1 / 2) / S) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  exact (h k hk _ ⟨div_le_div_of_nonneg_right (by linarith) hS'.le,
    div_lt_div_of_pos_right (by linarith) hS'⟩).symm

/-- Integrals of a step strategy inside one of the intervals on which it is constant. -/
lemma integral_step {P : Type*} {S : ℕ} {ξ : ℝ → P → ℝ} (h : IsStep S ξ) {k : ℕ} (hk : k < S)
    (p : P) {u v : ℝ} (hu : (k : ℝ) / S ≤ u) (huv : u ≤ v) (hv : v ≤ ((k : ℝ) + 1) / S) :
    ∫ y in u..v, ξ y p = (v - u) * ξ ((k : ℝ) / S) p := by
  rw [integral_congr_Ico (g := fun _ => ξ ((k : ℝ) / S) p) huv fun y hy => by
    rw [h k hk y ⟨hu.trans hy.1, hy.2.trans_le hv⟩]]
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Integrals of a step strategy from `0` to one of the points `k/S`. -/
lemma integral_step_zero {P : Type*} [Fintype P] {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ}
    (hξ : IsStrat ξ) (h : IsStep S ξ) {k : ℕ} (hk : k ≤ S) (p : P) :
    ∫ y in (0 : ℝ)..((k : ℝ) / S), ξ y p = (∑ i ∈ range k, ξ ((i : ℝ) / S) p) / S := by
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (n := k) (μ := volume)
    (f := fun y => ξ y p) (a := fun i : ℕ => (i : ℝ) / S)
    fun i _ => HandGame.intervalIntegrable_strat hξ p _ _
  simp only [Nat.cast_zero, zero_div] at h2
  rw [← h2, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < S := (mem_range.1 hi).trans_le hk
  push_cast
  rw [integral_step h hi' p le_rfl (endpoints_le hS i) le_rfl]
  ring

/-- Integrals of a step strategy from `0` to a point of `[k/S, (k+1)/S]`. -/
lemma integral_step_to {P : Type*} [Fintype P] {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ}
    (hξ : IsStrat ξ) (h : IsStep S ξ) {k : ℕ} (hk : k < S) (p : P) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / S) (((k : ℝ) + 1) / S)) :
    ∫ y in (0 : ℝ)..x, ξ y p =
      (∑ i ∈ range k, ξ ((i : ℝ) / S) p) / S + (x - (k : ℝ) / S) * ξ ((k : ℝ) / S) p := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) / S)
    (HandGame.intervalIntegrable_strat hξ p _ _) (HandGame.intervalIntegrable_strat hξ p _ _),
    integral_step_zero hS hξ h hk.le p, integral_step h hk p le_rfl hx.1 hx.2]

/-- The integral of a step strategy over all hands. -/
lemma integral_step_one {P : Type*} [Fintype P] {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ}
    (hξ : IsStrat ξ) (h : IsStep S ξ) (p : P) :
    ∫ y in (0 : ℝ)..1, ξ y p = (∑ i ∈ range S, ξ ((i : ℝ) / S) p) / S := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have := integral_step_zero hS hξ h le_rfl p
  rwa [div_self hS'] at this

/-! ### Totals with hands dealt with replacement -/

/-- A sum over the hands against the sign of the comparison with the hand `k`. -/
lemma sum_mul_sg (f : ℕ → ℝ) {k n : ℕ} (hk : k < n) :
    ∑ y ∈ range n, f y * sg k y = 2 * ∑ y ∈ range k, f y + f k - ∑ y ∈ range n, f y := by
  have e : ∀ y ∈ range n, f y * sg k y =
      2 * (if y < k then f y else 0) + (if y = k then f y else 0) - f y := by
    intro y _
    rcases lt_trichotomy y k with h | h | h
    · rw [sg_of_gt h, ite_eq_left h, ite_eq_right h.ne]; ring
    · subst h; simp [sg_self]
    · rw [sg_of_lt h, ite_eq_right h.not_gt, ite_eq_right h.ne']; ring
  have e1 : ∑ y ∈ range n, (if y < k then f y else 0) = ∑ y ∈ range k, f y := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_range]
    omega
  have e2 : ∑ y ∈ range n, (if y = k then f y else 0) = f k := by
    rw [sum_ite_eq' (range n) k f, ite_eq_left (mem_range.2 hk)]
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e2]

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The total of the hand `k` and the plan `p`, when equal hands count and pay nothing at a
showdown. -/
lemma tot1_wR (G : HandGame P Q) (S : ℕ) (η : ℕ → Q → ℝ) (p : P) {k : ℕ} (hk : k < S) :
    G.tot1 wR S η p k = ∑ q, (G.fold p q * ∑ y ∈ range S, η y q +
      G.stake p q * (2 * ∑ y ∈ range k, η y q + η k q - ∑ y ∈ range S, η y q)) := by
  unfold HandGame.tot1 wR
  simp only [one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul_sg (fun y => η y q) hk, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold HandGame.pay
  ring

/-- The totals in the game seen by the second player. -/
lemma swap_tot1 (G : HandGame P Q) (n : ℕ) (ξ : ℕ → P → ℝ) (q : Q) (y : ℕ) :
    G.swap.tot1 wR n ξ q y = -G.tot2 wR n ξ q y := by
  unfold HandGame.tot1 HandGame.tot2 wR
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [HandGame.swap_pay, mul_neg, sum_neg_distrib]

/-! ### The gains on the intervals -/

/-- Against a step strategy, the gain of a plan is affine on `[k/S, (k+1)/S]`, and its value at the
midpoint is the total of the hand `k` of the game with `S` hands divided by `S`. -/
theorem gain1_step (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ} (hη : IsStrat η)
    (h : IsStep S η) (p : P) {k : ℕ} (hk : k < S) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / S) (((k : ℝ) + 1) / S)) :
    G.gain1 η p x = G.tot1 wR S (sample S η) p k / S +
      (2 * ∑ q, G.stake p q * η ((k : ℝ) / S) q) * (x - ((k : ℝ) + 1 / 2) / S) := by
  classical
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [HandGame.gain1_eq G hη p (Icc_subset hS hk hx), tot1_wR G S _ p hk, sum_div, mul_sum, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have e0 := integral_step_to hS hη h hk q hx
  have e1 := integral_step_one hS hη h q
  have e2 : ∫ y in x..(1 : ℝ), η y q = (∫ y in (0 : ℝ)..1, η y q) - ∫ y in (0 : ℝ)..x, η y q := by
    rw [intervalIntegral.integral_interval_sub_left (HandGame.intervalIntegrable_strat hη q _ _)
      (HandGame.intervalIntegrable_strat hη q _ _)]
  rw [e2, e0, e1]
  unfold sample
  field_simp
  ring

/-- Every plan of the first player gains as much with the hand `k` of the game with `S` hands as
with the hand `(k + 1/2) / S` of `[0, 1]`. -/
theorem gain1_mid (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ} (hη : IsStrat η)
    (h : IsStep S η) (p : P) {k : ℕ} (hk : k < S) :
    G.gain1 η p (((k : ℝ) + 1 / 2) / S) = G.tot1 wR S (sample S η) p k / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [gain1_step G hS hη h p hk ⟨div_le_div_of_nonneg_right (by linarith) hS'.le,
    div_le_div_of_nonneg_right (by linarith) hS'.le⟩]
  ring

/-- Every plan of the second player concedes as much with the hand `k` of the game with `S` hands as
with the hand `(k + 1/2) / S` of `[0, 1]`. -/
theorem gain2_mid (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} (hξ : IsStrat ξ)
    (h : IsStep S ξ) (q : Q) {k : ℕ} (hk : k < S) :
    G.gain2 ξ q (((k : ℝ) + 1 / 2) / S) = G.tot2 wR S (sample S ξ) q k / S := by
  classical
  have := gain1_mid G.swap hS hξ h q hk
  rw [HandGame.swap_gain1, swap_tot1, neg_div] at this
  exact neg_inj.1 this

/-- The gains are integrable over `[k/S, (k+1)/S]`. -/
lemma intervalIntegrable_gain1 (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ}
    (hη : IsStrat η) (p : P) {k : ℕ} (hk : k < S) :
    IntervalIntegrable (G.gain1 η p) volume ((k : ℝ) / S) (((k : ℝ) + 1) / S) := by
  classical
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (endpoints_le hS k)]
  exact (HandGame.continuousOn_gain1 G hη p).mono (Icc_subset hS hk)

/-- The integral of the gain over `[k/S, (k+1)/S]`. -/
theorem integral_gain1_step (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {η : ℝ → Q → ℝ}
    (hη : IsStrat η) (h : IsStep S η) (p : P) {k : ℕ} (hk : k < S) :
    ∫ x in ((k : ℝ) / S)..(((k : ℝ) + 1) / S), G.gain1 η p x =
      G.tot1 wR S (sample S η) p k / (S : ℝ) ^ 2 := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [integral_congr_Ico (g := fun x => G.tot1 wR S (sample S η) p k / S +
      (2 * ∑ q, G.stake p q * η ((k : ℝ) / S) q) * (x - ((k : ℝ) + 1 / 2) / S)) (endpoints_le hS k)
    fun x hx => gain1_step G hS hη h p hk ⟨hx.1, hx.2.le⟩]
  rw [intervalIntegral.integral_add (by simp) (by
      exact ((intervalIntegral.intervalIntegrable_id).sub (by simp)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegral.intervalIntegrable_id (by simp), integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- The hands `x` of `[k/S, (k+1)/S]` are among the hands of `[0, 1]` up to a null set. -/
lemma ae_of_ae01 {S : ℕ} (hS : 0 < S) {k : ℕ} (hk : k < S) {A : ℝ → Prop} (h : ∀ᵐ x ∂μ01, A x) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc ((k : ℝ) / S) (((k : ℝ) + 1) / S))), A x := by
  refine ae_mono (Measure.restrict_mono (fun x hx => ?_) le_rfl) h
  have h0 : (0 : ℝ) ≤ (k : ℝ) / S := by positivity
  exact ⟨h0.trans_lt hx.1, (Icc_subset hS hk ⟨hx.1.le, hx.2⟩).2⟩

variable [DecidableEq P] [DecidableEq Q]

/-- If two step strategies form an equilibrium for hands uniform on `[0, 1]`, the first player uses
with each hand of the game with `S` hands only plans that are best with this hand. -/
theorem best_sample (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ}
    (hξ : IsStep S ξ) (hη : IsStep S η) (h : G.IsEqC ξ η) {k : ℕ} (hk : k < S) {p : P}
    (hp : sample S ξ k p ≠ 0) (p' : P) :
    G.tot1 wR S (sample S η) p' k ≤ G.tot1 wR S (sample S η) p k := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hkk := endpoints_le hS k
  have hle : ∫ x in ((k : ℝ) / S)..(((k : ℝ) + 1) / S), G.gain1 η p' x ≤
      ∫ x in ((k : ℝ) / S)..(((k : ℝ) + 1) / S), G.gain1 η p x := by
    rw [intervalIntegral.integral_of_le hkk, intervalIntegral.integral_of_le hkk]
    refine setIntegral_mono_ae_restrict (intervalIntegrable_gain1 G hS h.strat2 p' hk).1
      (intervalIntegrable_gain1 G hS h.strat2 p hk).1 ?_
    have hne : ∀ᵐ x : ℝ, x ≠ ((k : ℝ) + 1) / S := by simp [ae_iff]
    filter_upwards [ae_of_ae01 hS hk h.ae1, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hne] with x hx hxI hxne
    have hxk : ξ x = ξ ((k : ℝ) / S) := hξ k hk x ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hxne⟩
    exact hx p (by rw [hxk]; exact hp) p'
  rw [integral_gain1_step G hS h.strat2 hη p' hk, integral_gain1_step G hS h.strat2 hη p hk] at hle
  exact (div_le_div_iff_of_pos_right (by positivity)).1 hle

/-- The payments of two step strategies, not only at an equilibrium: the total over the `S ^ 2`
deals of `S` hands is `S ^ 2` times the expected payment for hands uniform on `[0, 1]`. -/
theorem payW_sample (G : HandGame P Q) {S : ℕ} (hS : 0 < S) {ξ : ℝ → P → ℝ} {η : ℝ → Q → ℝ}
    (hξs : IsStrat ξ) (hηs : IsStrat η) (hξ : IsStep S ξ) (hη : IsStep S η) :
    G.payW wR S (sample S ξ) (sample S η) = (S : ℝ) ^ 2 * G.payC ξ η := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hfi : IntervalIntegrable (fun x => ∑ p, ξ x p * G.gain1 η p x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrable_finsetSum _ fun p _ => HandGame.integrable_mul_gain1 G hξs hηs p p)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := S) (μ := volume)
    (f := fun x => ∑ p, ξ x p * G.gain1 η p x) (a := fun i : ℕ => (i : ℝ) / S) fun k hk => by
      refine hfi.mono_set ?_
      push_cast
      rw [Set.uIcc_of_le (endpoints_le hS k), Set.uIcc_of_le zero_le_one]
      exact Icc_subset hS hk
  simp only [Nat.cast_zero, zero_div, div_self hS'] at hsum
  rw [HandGame.payC_eq1 G hηs, ← hsum, HandGame.payW_eq1, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  push_cast
  rw [integral_congr_Ico (g := fun x => ∑ p, ξ ((k : ℝ) / S) p * G.gain1 η p x) (endpoints_le hS k)
    fun x hx => by rw [hξ k hk x hx],
    intervalIntegral.integral_finsetSum fun p _ =>
      (intervalIntegrable_gain1 G hS hηs p hk).const_mul _, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_gain1_step G hS hηs hη p hk]
  unfold sample
  field_simp

/-- The hypotheses of `HandGame.transfer` can be satisfied with a strategy that is not constant: if
the first player either gives up, for the payment `0`, or calls for a showdown for `1`, and the
second player has only one plan, the first player gives up with the hands below `1/2`. -/
theorem exists_step_equilibrium : ∃ (G : HandGame Bool Unit) (ξ : ℝ → Bool → ℝ) (η : ℝ → Unit → ℝ),
    IsStep 2 ξ ∧ IsStep 2 η ∧ ¬ IsStep 1 ξ ∧ G.IsEqC ξ η := by
  let G : HandGame Bool Unit := ⟨fun _ _ => 0, fun p _ => if p = true then 1 else 0⟩
  let f : ℝ → Bool := fun x => if 1 / 2 ≤ x then true else false
  let η : ℝ → Unit → ℝ := pureS fun _ => ()
  have f1 : ∀ x : ℝ, 1 / 2 ≤ x → f x = true := fun x hx => ite_eq_left hx
  have f0 : ∀ x : ℝ, x < 1 / 2 → f x = false := fun x hx => ite_eq_right (not_le.2 hx)
  have hξ : IsStrat (pureS f) := by
    refine isStrat_pureS' fun p => ?_
    cases p
    · have e : {x | f x = false} = Set.Iio (1 / 2) := by
        ext x
        rcases le_or_gt (1 / 2) x with h | h
        · simpa [f1 x h] using h
        · simpa [f0 x h] using h
      rw [e]; exact measurableSet_Iio
    · have e : {x | f x = true} = Set.Ici (1 / 2) := by
        ext x
        rcases le_or_gt (1 / 2) x with h | h
        · simpa [f1 x h] using h
        · simpa [f0 x h] using h
      rw [e]; exact measurableSet_Ici
  have hη : IsStrat η := isStrat_pureS' fun p => by simp
  have hη1 : ∀ x q, η x q = 1 := fun x q => by simp [η, pureS_apply]
  have hg : ∀ p, ∀ x ∈ Set.Icc (0 : ℝ) 1, G.gain1 η p x = if p = true then 2 * x - 1 else 0 := by
    intro p x hx
    rw [HandGame.gain1_eq G hη p hx]
    cases p
    · simp [G]
    · simp [G, hη1]; ring
  refine ⟨G, pureS f, η, ?_, ?_, ?_, ?_⟩
  · intro k hk x hx
    have : f x = f ((k : ℝ) / (2 : ℕ)) := by
      interval_cases k
      · have h1 := hx.2
        norm_num at h1
        rw [f0 x (by linarith), f0 _ (by norm_num)]
      · have h1 := hx.1
        norm_num at h1
        rw [f1 x (by linarith), f1 _ (by norm_num)]
    funext p
    rw [pureS_apply, pureS_apply, this]
  · intro k _ x _
    rfl
  · intro h
    have := congrFun (h 0 one_pos (3 / 4) ⟨by norm_num, by norm_num⟩) true
    rw [pureS_apply, pureS_apply, f1 _ (by norm_num), f0 _ (by norm_num)] at this
    norm_num at this
  · refine HandGame.isEqC_of_pointwise G hξ hη (fun x hx p hp p' => ?_) fun _ _ q _ q' => le_rfl
    have hp' : f x = p := by
      by_contra h0
      exact hp (by rw [pureS_apply, ite_eq_right h0])
    rw [hg p x hx, hg p' x hx, ← hp']
    rcases le_or_gt (1 / 2) x with h | h
    · rw [f1 x h]
      cases p' <;> simp; linarith
    · rw [f0 x h]
      cases p' <;> simp; linarith

end TransferAux

namespace HandGame

/-- **Theorem `oq:thm:transfer`.** If a pair of strategies that are constant on the intervals
`[k/N, (k+1)/N)` is an equilibrium for hands independent and uniform on `[0, 1]`, and `N` divides
`S`, then the strategies with which the hand `s` behaves as the hands in `[s/S, (s+1)/S)` are an
equilibrium of the game with `S` hands dealt with replacement, with the same value. -/
theorem transfer {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (G : HandGame P Q) : G.TransferStatement := by
  intro N S _ hS hNS ξ η hξN hηN h
  have hξ := TransferAux.isStep_of_dvd hS hNS hξN
  have hη := TransferAux.isStep_of_dvd hS hNS hηN
  refine ⟨(G.isEqW_iff wR S _ _).2 ⟨fun x _ => h.strat1.2 _, fun y _ => h.strat2.2 _, ?_, ?_⟩,
    TransferAux.payW_sample G hS h.strat1 h.strat2 hξ hη⟩
  · intro k hk p hp p'
    exact TransferAux.best_sample G hS hξ hη h hk hp p'
  · intro k hk q hq q'
    have := TransferAux.best_sample G.swap hS hη hξ h.swap hk hq q'
    rw [TransferAux.swap_tot1, TransferAux.swap_tot1] at this
    linarith

end HandGame

end VNOpen
