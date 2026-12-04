import KuhnLean.VNOpen.RaiseGainDefs

/-!
# Alternating bids with any number of raises: best replies, part A

Lemmas for the theorem on alternating bids with any number of raises (`RaiseThm.lean`).

* `s_mul_c`: `s_{ℓ+1} c_{ℓ+1} = s_ℓ t_ℓ + d_{ℓ+1} t_{ℓ+1}` for `0 ≤ ℓ < K`, with `t_0 = β_1`: the
  consequence of (I), (II) and (III) that compares calling a bet with making the next one.
* `integral_ind_mul`: the integral of `1_{[a,b)}(y) (P sg(x,y) + Q)` over the hands `y`.
* `callGain`, `betGain`: what a player who faces the `ℓ`th bet with the hand `z` gains over folding
  by calling, and by making the next bet and folding to a further one, against the strategies of the
  theorem; `integral_call`, `integral_bet`, `integral_first` compute these from the weights with
  which the other player bets and calls.
* `bestGain`: `2 s_ℓ (z - t_ℓ)⁺ + ∑_{m > ℓ} 2 d_m (z - t_m)⁺`, what the best continuation gains over
  folding.
* `betGain_add_le`, `betGain_add_eq`: `betGain ℓ z + bestGain (ℓ+2) z ≤ bestGain ℓ z`, with equality
  for `z ≥ t_{ℓ+1}`.
* `Tele`, `Tele.le`, `Tele.resp`: a player whose plans differ by these amounts gains at most
  `bestGain` over folding, and gains exactly this with the plan of the theorem.
-/

open MeasureTheory Finset

noncomputable section

namespace VNOpen.Raise.ThmAux

variable {s : ℕ → ℝ} {K : ℕ}

/-! ## The order of the cut points, with `t_0 = β_1` -/

lemma y_succ (ℓ : ℕ) : y s K (ℓ + 1) = c s K ℓ - β s K (ℓ + 1) := by
  unfold y; rw [Nat.add_sub_cancel]

/-- `t_ℓ < t_{ℓ+1}` for `0 ≤ ℓ ≤ K`. -/
lemma t_lt_succ' (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K) : t s K ℓ < t s K (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h0
  · rw [t_zero]; exact β_one_lt_t_one hs
  · exact t_lt_succ hs h0 h

lemma t_mono (hs : Stakes K s) {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ K + 1) : t s K i ≤ t s K j := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (t_lt_succ' hs (by omega)).le

lemma t_le_one (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) : t s K ℓ ≤ 1 := by
  rw [← t_last hs]; exact t_mono hs h le_rfl

lemma t_pos (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) : 0 < t s K ℓ := by
  have h1 := t_mono hs (Nat.zero_le ℓ) h
  rw [t_zero] at h1
  exact (β_one_pos hs).trans_le h1

/-- `t_ℓ < c_{ℓ+1}` for `0 ≤ ℓ < K`. -/
lemma t_lt_c' (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) : t s K ℓ < c s K (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h0
  · rw [t_zero]
    have h1 := β_one_lt_y hs
    have h2 := β_nonneg hs (ℓ := 2) (by omega) (by have := hs.one_le; omega)
    rw [zero_add]; linarith
  · exact t_lt_c hs h0 h

lemma c_pos (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) : 0 < c s K (ℓ + 1) :=
  (t_pos hs (by omega)).trans (t_lt_c' hs h)

lemma c_lt_one (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : c s K ℓ < 1 :=
  (c_lt_t hs h1 h2).trans_le (t_le_one hs (by omega))

/-- `t_{ℓ-1} < y_{ℓ+1}`, the lowest bluff of a player facing the `ℓ`th bet, for `1 ≤ ℓ ≤ K`. -/
lemma t_lt_y' (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    t s K (ℓ - 1) < y s K (ℓ + 1) := by
  rw [y_succ]
  rcases h1.lt_or_eq with h | rfl
  · exact t_lt_y hs h h2
  · rw [Nat.sub_self, t_zero]; exact β_one_lt_y hs

lemma y_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < y s K (ℓ + 1) :=
  (t_pos hs (by omega)).trans (t_lt_y' hs h1 h2)

lemma y_le_c (hs : Stakes K s) {ℓ : ℕ} (h2 : ℓ ≤ K) : y s K (ℓ + 1) ≤ c s K ℓ := by
  rw [y_succ]
  have := β_nonneg hs (ℓ := ℓ + 1) (by omega) (by omega)
  linarith

/-- A consequence of (I), (II) and (III): `s_{ℓ+1} c_{ℓ+1} = s_ℓ t_ℓ + d_{ℓ+1} t_{ℓ+1}` for
`0 ≤ ℓ < K`, that is, `s_{ℓ+1} (z - c_{ℓ+1}) - s_ℓ (z - t_ℓ) = d_{ℓ+1} (z - t_{ℓ+1})` for all `z`. -/
lemma s_mul_c (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) :
    s (ℓ + 1) * c s K (ℓ + 1) = s ℓ * t s K ℓ + d s (ℓ + 1) * t s K (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h0
  · have h1 := ident1 hs
    have h2 := sig_mul_F1 hs
    have h3 : F s K 1 = c s K 1 - β s K 2 := by simp [F]
    have h4 := hs.sig_add_d 1
    rw [h3] at h1 h2
    rw [t_zero, hs.zero, zero_add]
    unfold t
    linear_combination (-1 / 2) * h1 + (1 / 2) * h2 - (1 / 2) * (c s K 1 - β s K 2) * h4
  · have h1 := ident hs (ℓ := ℓ + 1) (by omega) h
    have h2 := M_sub_F hs (ℓ := ℓ + 1) (by omega) h
    have h3 : F s K (ℓ + 1) = β s K ℓ + c s K (ℓ + 1) - t s K ℓ - β s K (ℓ + 2) := by
      unfold F; rw [ite_eq_right (by omega)]; simp
    have h4 := hs.sig_add_d (ℓ + 1)
    have h5 := (hs.sig_pos (ℓ := ℓ + 1) (by omega) h).ne'
    have h6 : s (ℓ + 1) = s ℓ + d s (ℓ + 1) := by unfold d; simp
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [eq_div_iff h5] at h2
    rw [h3] at h1 h2
    unfold t at h1 h2 ⊢
    linear_combination (-1 / 2) * h1 + (-1 / 2) * h2 +
      (1 / 2) * (1 - c s K (ℓ + 1) + β s K (ℓ + 2)) * h4 + h6

/-! ## Integrals over intervals of hands -/

/-- The indicator function of `[a, b)`. -/
def ind (a b y : ℝ) : ℝ := if a ≤ y ∧ y < b then 1 else 0

lemma ind_eq (a b : ℝ) : ind a b = (Set.Ico a b).indicator 1 := by
  funext y
  unfold ind Set.indicator
  simp [Set.mem_Ico]

lemma measurable_ind (a b : ℝ) : Measurable (ind a b) := by
  rw [ind_eq]; exact measurable_one.indicator measurableSet_Ico

lemma abs_ind_le (a b y : ℝ) : |ind a b y| ≤ 1 := by
  unfold ind; split_ifs <;> simp

lemma integral_ind {a b x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, ind a b y = max 0 (min x b - a) := by
  rw [intervalIntegral.integral_of_le hx, ← restrict_Ico_eq_restrict_Ioc, ind_eq,
    integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
    Set.Ico_inter_Ico, Real.volume_real_Ico, max_comm, max_eq_left ha, min_comm]

lemma intervalIntegrable_ind (a b u v : ℝ) : IntervalIntegrable (ind a b) volume u v := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.mono' (integrable_const (1 : ℝ)) (measurable_ind a b).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using abs_ind_le a b x)

lemma intervalIntegrable_ind_mul (a b P Q x u v : ℝ) :
    IntervalIntegrable (fun y => ind a b y * (P * sg x y + Q)) volume u v := by
  have e : (fun y => ind a b y * (P * sg x y + Q)) =
      fun y => P * (ind a b y * sg x y) + Q * ind a b y := by funext y; ring
  rw [e]
  exact ((HandGame.intervalIntegrable_mul_sg (measurable_ind a b) (abs_ind_le a b) x u v).const_mul
    P).add ((intervalIntegrable_ind a b u v).const_mul Q)

/-- The integral over the hands `y` in `[a, b)`, compared with the hand `x`. -/
lemma integral_ind_mul {a b x : ℝ} (P Q : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, ind a b y * (P * sg x y + Q) =
      P * (2 * max 0 (min x b - a) - (b - a)) + Q * (b - a) := by
  have e : (fun y => ind a b y * (P * sg x y + Q)) =
      fun y => P * (ind a b y * sg x y) + Q * ind a b y := by funext y; ring
  rw [e, intervalIntegral.integral_add
    ((HandGame.intervalIntegrable_mul_sg (measurable_ind a b) (abs_ind_le a b) x 0 1).const_mul P)
    ((intervalIntegrable_ind a b 0 1).const_mul Q), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    HandGame.integral_mul_sg' (measurable_ind a b) (abs_ind_le a b) hx]
  have h1 : ∫ y in (0 : ℝ)..1, ind a b y = b - a := by
    rw [integral_ind ha zero_le_one, min_eq_right hb, max_eq_right (by linarith)]
  have h2 : ∫ y in x..(1 : ℝ), ind a b y = (b - a) - max 0 (min x b - a) := by
    rw [← h1, ← integral_ind ha hx.1, eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_ind a b 0 x)
      (intervalIntegrable_ind a b x 1)
  rw [h1, h2, integral_ind ha hx.1]
  ring

/-! ## The gains over folding -/

section gains

variable (s K)

/-- The lowest hand that makes the `ℓ`th bet as a bluff: `0` for `ℓ = 1` and `y_ℓ` for `ℓ ≥ 2`. -/
def lo (ℓ : ℕ) : ℝ := if ℓ = 1 then 0 else y s K ℓ

/-- The upper end of the hands that make the `ℓ`th bet as a bluff: `β_1` for `ℓ = 1` and `c_{ℓ-1}`
for `ℓ ≥ 2`. -/
def hi (ℓ : ℕ) : ℝ := if ℓ = 1 then β s K 1 else c s K (ℓ - 1)

/-- What a player facing the `ℓ`th bet with the hand `z` gains by calling instead of folding:
`2 s_ℓ (z - t_ℓ)⁺` minus `2 s_ℓ` times the measure of the bluffs above `z`. -/
def callGain (ℓ : ℕ) (z : ℝ) : ℝ :=
  2 * s ℓ * max 0 (z - t s K ℓ) - 2 * s ℓ * (β s K ℓ - max 0 (min z (hi s K ℓ) - lo s K ℓ))

/-- What a player facing the `ℓ`th bet with the hand `z` gains by making the next bet and folding to
a further one, instead of folding: `2 s_{ℓ+1} (min(z, t_{ℓ+2}) - c_{ℓ+1})⁺`. -/
def betGain (ℓ : ℕ) (z : ℝ) : ℝ := 2 * s (ℓ + 1) * max 0 (min z (t s K (ℓ + 2)) - c s K (ℓ + 1))

/-- What the best continuation of a player facing the `ℓ`th bet with the hand `z` gains over
folding: `2 s_ℓ (z - t_ℓ)⁺ + ∑_{m > ℓ} 2 d_m (z - t_m)⁺`. -/
def bestGain (ℓ : ℕ) (z : ℝ) : ℝ :=
  2 * s ℓ * max 0 (z - t s K ℓ) + ∑ m ∈ Icc (ℓ + 1) K, 2 * d s m * max 0 (z - t s K m)

variable {s K}

lemma hi_sub_lo (ℓ : ℕ) : hi s K ℓ - lo s K ℓ = β s K ℓ := by
  unfold hi lo
  split_ifs with h
  · rw [h, sub_zero]
  · unfold y; ring

lemma lo_nonneg (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : 0 ≤ lo s K ℓ := by
  unfold lo
  split_ifs with h
  · exact le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    exact (y_pos hs (by omega) (by omega)).le

lemma lo_le_hi (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) :
    lo s K ℓ ≤ hi s K ℓ := by
  have := hi_sub_lo (s := s) (K := K) ℓ
  have := β_nonneg hs h1 h2
  linarith

/-- The bluffs with the `ℓ`th bet lie below `c_ℓ`. -/
lemma hi_lt_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : hi s K ℓ < c s K ℓ := by
  have hc : t s K (ℓ - 1) < c s K (ℓ - 1 + 1) := t_lt_c' hs (by omega)
  rw [Nat.sub_add_cancel h1] at hc
  unfold hi
  split_ifs with h
  · subst h; rwa [Nat.sub_self, t_zero] at hc
  · exact (c_lt_t hs (by omega) (by omega)).trans hc

lemma hi_le_one (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : hi s K ℓ ≤ 1 := by
  rcases h2.lt_or_eq with h | rfl
  · exact ((hi_lt_c hs h1 (by omega)).trans (c_lt_one hs h1 (by omega))).le
  · unfold hi
    rw [ite_eq_right (by have := hs.one_le; omega), Nat.add_sub_cancel]
    exact (c_lt_one hs hs.one_le le_rfl).le

/-- Calling instead of folding: the integral over the hands of the bettor. -/
lemma integral_call (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) {f : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Ico (0 : ℝ) 1, f z = ind (lo s K ℓ) (hi s K ℓ) z + ind (t s K ℓ) 1 z) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1, f z * (s ℓ * sg x z + s (ℓ - 1)) = callGain s K ℓ x := by
  have e : ∫ z in (0 : ℝ)..1, f z * (s ℓ * sg x z + s (ℓ - 1)) =
      ∫ z in (0 : ℝ)..1, (ind (lo s K ℓ) (hi s K ℓ) z * (s ℓ * sg x z + s (ℓ - 1)) +
        ind (t s K ℓ) 1 z * (s ℓ * sg x z + s (ℓ - 1))) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun z hz => ?_
    simp only [hf z ⟨hz.1.le, hz.2⟩]; ring
  rw [e, intervalIntegral.integral_add (intervalIntegrable_ind_mul ..)
    (intervalIntegrable_ind_mul ..), integral_ind_mul _ _ (lo_nonneg hs h1 (by omega))
    (lo_le_hi hs h1 (by omega)) (hi_le_one hs h1 (by omega)) hx,
    integral_ind_mul _ _ (t_pos hs (by omega)).le (t_le_one hs (by omega)) le_rfl hx,
    min_eq_left hx.2, hi_sub_lo]
  have h3 := sig_mul_β hs h1 h2
  have h4 : s ℓ - s (ℓ - 1) = d s ℓ := rfl
  have h5 : s (ℓ - 1) + s ℓ = sig s ℓ := rfl
  unfold callGain
  have h6 : 1 - t s K ℓ = V s K ℓ := by unfold t; ring
  rw [h6]
  linear_combination h3 + β s K ℓ * h5 - V s K ℓ * h4

/-- Making the next bet and folding to a further one, instead of folding: the integral over the
hands of the bettor. -/
lemma integral_bet (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) {f h f' : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Ico (0 : ℝ) 1, f z = ind (lo s K ℓ) (hi s K ℓ) z + ind (t s K ℓ) 1 z)
    (hh : ∀ z ∈ Set.Ico (0 : ℝ) 1, h z = ind (c s K (ℓ + 1)) (t s K (ℓ + 2)) z)
    (hf' : ∀ z ∈ Set.Ico (0 : ℝ) 1, f' z = ind (lo s K (ℓ + 2)) (hi s K (ℓ + 2)) z +
      ind (t s K (ℓ + 2)) 1 z) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1, ((f z - h z - f' z) * (s ℓ + s (ℓ - 1)) +
        h z * (s (ℓ + 1) * sg x z + s (ℓ - 1)) - f' z * (s (ℓ + 1) - s (ℓ - 1))) =
      betGain s K ℓ x := by
  have e : ∫ z in (0 : ℝ)..1, ((f z - h z - f' z) * (s ℓ + s (ℓ - 1)) +
        h z * (s (ℓ + 1) * sg x z + s (ℓ - 1)) - f' z * (s (ℓ + 1) - s (ℓ - 1))) =
      ∫ z in (0 : ℝ)..1, ((ind (lo s K ℓ) (hi s K ℓ) z * (0 * sg x z + (s ℓ + s (ℓ - 1))) +
          ind (t s K ℓ) 1 z * (0 * sg x z + (s ℓ + s (ℓ - 1)))) +
        (ind (c s K (ℓ + 1)) (t s K (ℓ + 2)) z * (s (ℓ + 1) * sg x z + -s ℓ) +
        (ind (lo s K (ℓ + 2)) (hi s K (ℓ + 2)) z * (0 * sg x z + -(s (ℓ + 1) + s ℓ)) +
          ind (t s K (ℓ + 2)) 1 z * (0 * sg x z + -(s (ℓ + 1) + s ℓ))))) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun z hz => ?_
    simp only [hf z ⟨hz.1.le, hz.2⟩, hh z ⟨hz.1.le, hz.2⟩, hf' z ⟨hz.1.le, hz.2⟩]; ring
  have i1 := fun a b P Q => intervalIntegrable_ind_mul a b P Q x 0 1
  rw [e, intervalIntegral.integral_add ((i1 _ _ _ _).add (i1 _ _ _ _))
    ((i1 _ _ _ _).add ((i1 _ _ _ _).add (i1 _ _ _ _))),
    intervalIntegral.integral_add (i1 _ _ _ _) (i1 _ _ _ _),
    intervalIntegral.integral_add (i1 _ _ _ _) ((i1 _ _ _ _).add (i1 _ _ _ _)),
    intervalIntegral.integral_add (i1 _ _ _ _) (i1 _ _ _ _),
    integral_ind_mul _ _ (lo_nonneg hs h1 (by omega))
      (lo_le_hi hs h1 (by omega)) (hi_le_one hs h1 (by omega)) hx,
    integral_ind_mul _ _ (t_pos hs (by omega)).le (t_le_one hs (by omega)) le_rfl hx,
    integral_ind_mul _ _ (c_pos hs h2).le ((c_lt_t hs (by omega) h2).le.trans
      (t_mono hs (by omega) (by omega))) (t_le_one hs (by omega)) hx,
    integral_ind_mul _ _ (lo_nonneg hs (by omega) (by omega))
      (lo_le_hi hs (by omega) (by omega)) (hi_le_one hs (by omega) (by omega)) hx,
    integral_ind_mul _ _ (t_pos hs (by omega)).le (t_le_one hs (by omega)) le_rfl hx,
    hi_sub_lo, hi_sub_lo]
  have h3 := M_sub_F hs (ℓ := ℓ + 1) (by omega) h2
  have h4 := β_add_V hs h1 h2.le
  have h5 : F s K (ℓ + 1) = β s K ℓ + c s K (ℓ + 1) - t s K ℓ - β s K (ℓ + 2) := by
    unfold F; rw [ite_eq_right (by omega)]; simp
  simp only [Nat.add_sub_cancel] at h3
  rw [h5, eq_div_iff (hs.sig_pos (ℓ := ℓ + 1) (by omega) h2).ne'] at h3
  rw [eq_div_iff (hs.sig_pos h1 h2.le).ne'] at h4
  have h6 : s (ℓ - 1) + s ℓ = sig s ℓ := rfl
  have h7 : s ℓ + s (ℓ + 1) = sig s (ℓ + 1) := by unfold sig; simp
  unfold betGain
  rw [← h6] at h4
  rw [← h7] at h3
  unfold t at h3 ⊢
  linear_combination h4 - h3

/-- The first bet, followed by a fold to the second: the integral over the hands of the second
player. -/
lemma integral_first (hs : Stakes K s) {h f' : ℝ → ℝ}
    (hh : ∀ z ∈ Set.Ico (0 : ℝ) 1, h z = ind (c s K 1) (t s K 2) z)
    (hf' : ∀ z ∈ Set.Ico (0 : ℝ) 1, f' z = ind (lo s K 2) (hi s K 2) z +
      ind (t s K 2) 1 z) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1, ((1 - h z - f' z) * s 0 + h z * (s 1 * sg x z) - f' z * s 1) =
      2 * β s K 1 - 1 + betGain s K 0 x := by
  have hK := hs.one_le
  have e : ∫ z in (0 : ℝ)..1, ((1 - h z - f' z) * s 0 + h z * (s 1 * sg x z) - f' z * s 1) =
      ∫ z in (0 : ℝ)..1, (ind 0 1 z * (0 * sg x z + s 0) +
        (ind (c s K 1) (t s K 2) z * (s 1 * sg x z + -s 0) +
        (ind (lo s K 2) (hi s K 2) z * (0 * sg x z + -(s 1 + s 0)) +
          ind (t s K 2) 1 z * (0 * sg x z + -(s 1 + s 0))))) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun z hz => ?_
    have h1 : ind 0 1 z = 1 := by unfold ind; rw [ite_eq_left ⟨hz.1.le, hz.2⟩]
    simp only [hh z ⟨hz.1.le, hz.2⟩, hf' z ⟨hz.1.le, hz.2⟩, h1]; ring
  have i1 := fun a b P Q => intervalIntegrable_ind_mul a b P Q x 0 1
  rw [e, intervalIntegral.integral_add (i1 _ _ _ _) ((i1 _ _ _ _).add ((i1 _ _ _ _).add
      (i1 _ _ _ _))),
    intervalIntegral.integral_add (i1 _ _ _ _) ((i1 _ _ _ _).add (i1 _ _ _ _)),
    intervalIntegral.integral_add (i1 _ _ _ _) (i1 _ _ _ _),
    integral_ind_mul _ _ le_rfl zero_le_one le_rfl hx,
    integral_ind_mul _ _ (c_pos hs (ℓ := 0) hK).le ((c_lt_t hs le_rfl hK).le.trans
      (t_mono hs (by omega) (by omega))) (t_le_one hs (by omega)) hx,
    integral_ind_mul _ _ (lo_nonneg hs (by omega) (by omega))
      (lo_le_hi hs (by omega) (by omega)) (hi_le_one hs (by omega) (by omega)) hx,
    integral_ind_mul _ _ (t_pos hs (by omega)).le (t_le_one hs (by omega)) le_rfl hx,
    hi_sub_lo]
  have h3 := sig_mul_F1 hs
  have h5 : F s K 1 = c s K 1 - β s K 2 := by simp [F]
  have h6 : sig s 1 = s 0 + s 1 := by unfold sig; simp
  have h7 : d s 1 = s 1 - s 0 := by unfold d; simp
  rw [h5, h6, h7] at h3
  unfold betGain
  simp only [zero_add]
  rw [hs.zero] at h3 ⊢
  unfold t
  linear_combination h3

end gains

/-! ## The best continuation -/

lemma sum_Icc_bot (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ m ∈ Icc i j, f m = f i + ∑ m ∈ Icc (i + 1) j, f m := by
  rw [Icc_add_one_left_eq_Ioc, add_sum_Ioc_eq_sum_Icc h]

lemma tail_nonneg (hs : Stakes K s) {j : ℕ} (h : 1 ≤ j) (z : ℝ) :
    0 ≤ ∑ m ∈ Icc j K, 2 * d s m * max 0 (z - t s K m) := by
  refine sum_nonneg fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hm
  have := hs.d_pos (ℓ := m) (by omega) h2
  have := le_max_left 0 (z - t s K m)
  positivity

lemma tail_eq_zero (hs : Stakes K s) {j : ℕ} {z : ℝ} (hz : z ≤ t s K j) :
    ∑ m ∈ Icc j K, 2 * d s m * max 0 (z - t s K m) = 0 := by
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hm
  have := t_mono hs h1 (by omega)
  rw [max_eq_left (by linarith), mul_zero]

/-- Nothing gains more than folding below `t_ℓ`. -/
lemma bestGain_of_le_t (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) {z : ℝ} (hz : z ≤ t s K ℓ) :
    bestGain s K ℓ z = 0 := by
  unfold bestGain
  rcases h.lt_or_eq with h1 | rfl
  · rw [max_eq_left (by linarith), tail_eq_zero hs (hz.trans (t_lt_succ' hs (by omega)).le)]
    ring
  · rw [max_eq_left (by linarith), Icc_eq_empty (by omega), sum_empty]
    ring

lemma bestGain_nonneg (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K + 1) {z : ℝ} (hz : z ≤ 1) :
    0 ≤ bestGain s K ℓ z := by
  rcases h.lt_or_eq with h1 | rfl
  · unfold bestGain
    have h2 := hs.s_pos (ℓ := ℓ) (by omega)
    have h3 := le_max_left 0 (z - t s K ℓ)
    have h4 := tail_nonneg hs (j := ℓ + 1) (by omega) z
    positivity
  · rw [bestGain_of_le_t hs le_rfl (by rw [t_last hs]; exact hz)]

/-- Calling gains at most `bestGain`. -/
lemma callGain_le (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (z : ℝ) :
    callGain s K ℓ z ≤ bestGain s K ℓ z := by
  unfold callGain bestGain
  have h3 := tail_nonneg hs (j := ℓ + 1) (by omega) z
  have h4 : max 0 (min z (hi s K ℓ) - lo s K ℓ) ≤ β s K ℓ := by
    refine max_le (β_nonneg hs h1 (by omega)) ?_
    rw [← hi_sub_lo]
    have := min_le_right z (hi s K ℓ)
    linarith
  have h5 : 0 ≤ 2 * s ℓ * (β s K ℓ - max 0 (min z (hi s K ℓ) - lo s K ℓ)) :=
    mul_nonneg (by have := hs.s_pos h2; linarith) (by linarith)
  linarith

/-- Above the bluffs calling gains `2 s_ℓ (z - t_ℓ)⁺`. -/
lemma callGain_eq (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) {z : ℝ}
    (hz : hi s K ℓ ≤ z) : callGain s K ℓ z = 2 * s ℓ * max 0 (z - t s K ℓ) := by
  unfold callGain
  rw [min_eq_right hz, hi_sub_lo, max_eq_right (β_nonneg hs h1 (by omega))]
  ring

/-- `betGain ℓ z + bestGain (ℓ+2) z = bestGain ℓ z` for `z ≥ t_{ℓ+1}`, where making the next bet is
best. -/
lemma betGain_add_eq (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) {z : ℝ} (hz1 : z ≤ 1)
    (hz : t s K (ℓ + 1) ≤ z) : betGain s K ℓ z + bestGain s K (ℓ + 2) z = bestGain s K ℓ z := by
  have hc : c s K (ℓ + 1) < t s K (ℓ + 1) := c_lt_t hs (by omega) h
  have ht0 : t s K ℓ < t s K (ℓ + 1) := t_lt_succ' hs h.le
  have ht1 : t s K (ℓ + 1) < t s K (ℓ + 2) := t_lt_succ' hs h
  have e1 : max 0 (min z (t s K (ℓ + 2)) - c s K (ℓ + 1)) =
      (z - c s K (ℓ + 1)) - max 0 (z - t s K (ℓ + 2)) := by
    rcases le_total z (t s K (ℓ + 2)) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have e2 := s_mul_c hs h
  have e3 : s (ℓ + 1) = s ℓ + d s (ℓ + 1) := by unfold d; simp
  unfold betGain bestGain
  rw [e1, sum_Icc_bot _ (show ℓ + 1 ≤ K from h), max_eq_right (show 0 ≤ z - t s K ℓ by linarith),
    max_eq_right (show 0 ≤ z - t s K (ℓ + 1) by linarith)]
  rcases Nat.lt_or_ge K (ℓ + 2) with h2 | h2
  · have e4 : K = ℓ + 1 := by omega
    have e5 : max 0 (z - t s K (ℓ + 2)) = 0 := by
      have := t_last hs
      rw [e4] at this ⊢
      rw [this]; exact max_eq_left (by linarith)
    rw [e5, Icc_eq_empty (by omega), Icc_eq_empty (by omega), sum_empty]
    linear_combination (-2) * e2 + 2 * z * e3
  · have e6 : s (ℓ + 2) = s (ℓ + 1) + d s (ℓ + 2) := by unfold d; simp
    rw [sum_Icc_bot (fun m => 2 * d s m * max 0 (z - t s K m)) (show ℓ + 1 + 1 ≤ K from h2)]
    simp only [show ℓ + 1 + 1 = ℓ + 2 from rfl]
    linear_combination (-2) * e2 + 2 * z * e3 + 2 * max 0 (z - t s K (ℓ + 2)) * e6

/-- Making the next bet gains at most `bestGain`. -/
lemma betGain_add_le (hs : Stakes K s) {ℓ : ℕ} (h : ℓ < K) {z : ℝ} (hz1 : z ≤ 1) :
    betGain s K ℓ z + bestGain s K (ℓ + 2) z ≤ bestGain s K ℓ z := by
  rcases le_or_gt (t s K (ℓ + 1)) z with hz | hz
  · exact (betGain_add_eq hs h hz1 hz).le
  have ht1 : t s K (ℓ + 1) < t s K (ℓ + 2) := t_lt_succ' hs h
  rw [bestGain_of_le_t hs (ℓ := ℓ + 2) (by omega) (hz.trans ht1).le, add_zero]
  rcases le_total z (c s K (ℓ + 1)) with hc | hc
  · unfold betGain
    rw [max_eq_left (by linarith [min_le_left z (t s K (ℓ + 2))]), mul_zero]
    exact bestGain_nonneg hs (by omega) hz1
  · unfold betGain bestGain
    rw [min_eq_left (hz.trans ht1).le, max_eq_right (by linarith)]
    have e2 := s_mul_c hs h
    have e3 : s (ℓ + 1) = s ℓ + d s (ℓ + 1) := by unfold d; simp
    have h1 := hs.d_pos (ℓ := ℓ + 1) (by omega) h
    have h2 := tail_nonneg hs (j := ℓ + 1) (by omega) z
    have h3 : 2 * s ℓ * (z - t s K ℓ) ≤ 2 * s ℓ * max 0 (z - t s K ℓ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by have := hs.s_pos h.le; linarith)
    have h4 : d s (ℓ + 1) * (z - t s K (ℓ + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
    have h5 : s (ℓ + 1) * (z - c s K (ℓ + 1)) =
        s ℓ * (z - t s K ℓ) + d s (ℓ + 1) * (z - t s K (ℓ + 1)) := by
      linear_combination (-1) * e2 + z * e3
    linarith

/-! ## The plans of a player with a fixed hand -/

/-- The gains `Γ ℓ b` of the plans `(ℓ, b)` of a player with the hand `z`, for `ℓ = p, p + 2, …`:
they differ by `callGain` and `betGain`. -/
structure Tele (s : ℕ → ℝ) (K p : ℕ) (z : ℝ) (Γ : ℕ → Bool → ℝ) : Prop where
  call : ∀ ℓ, p ≤ ℓ → ℓ ≤ K → ℓ % 2 = p % 2 → Γ ℓ true - Γ ℓ false = callGain s K ℓ z
  bet : ∀ ℓ, p ≤ ℓ → ℓ < K → ℓ % 2 = p % 2 → Γ (ℓ + 2) false - Γ ℓ false = betGain s K ℓ z
  last : (K + 1) % 2 = p % 2 → Γ (K + 1) true = Γ (K + 1) false

/-- No plan gains more than `bestGain` over folding to the bet `p`. -/
lemma Tele.le (hs : Stakes K s) {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : z ≤ 1) {Γ : ℕ → Bool → ℝ}
    (h : Tele s K p z Γ) {ℓ : ℕ} (h1 : p ≤ ℓ) (h2 : ℓ ≤ K + 1) (h3 : ℓ % 2 = p % 2) (b : Bool) :
    Γ ℓ b ≤ Γ p false + bestGain s K p z := by
  have key : ∀ i, p + 2 * i ≤ K + 1 →
      Γ (p + 2 * i) false + bestGain s K (p + 2 * i) z ≤ Γ p false + bestGain s K p z := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      have h4 := ih (by omega)
      have h5 := h.bet (p + 2 * i) (by omega) (by omega) (by omega)
      have h6 := betGain_add_le hs (ℓ := p + 2 * i) (by omega) hz
      rw [show p + 2 * (i + 1) = p + 2 * i + 2 by ring]
      linarith
  obtain ⟨i, rfl⟩ : ∃ i, ℓ = p + 2 * i := ⟨(ℓ - p) / 2, by omega⟩
  have h4 := key i h2
  cases b with
  | false =>
    have := bestGain_nonneg hs h2 hz
    linarith
  | true =>
    rcases h2.lt_or_eq with h5 | h5
    · have h6 := h.call (p + 2 * i) h1 (by omega) h3
      have h7 := callGain_le hs (ℓ := p + 2 * i) (by omega) (by omega) z
      linarith
    · rw [h5] at h3 h4 ⊢
      rw [h.last h3]
      have := bestGain_nonneg hs (ℓ := K + 1) le_rfl hz
      linarith

/-- The plan of the theorem gains `bestGain` over folding. -/
lemma Tele.resp (hs : Stakes K s) {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : z ≤ 1) {Γ : ℕ → Bool → ℝ}
    (h : Tele s K p z Γ) (f : ℕ) {ℓ : ℕ} (h1 : p ≤ ℓ) (h2 : ℓ ≤ K + 1) (h3 : ℓ % 2 = p % 2)
    (h4 : K < ℓ + 2 * f) :
    Γ (Raise.resp K (y s K) (c s K) (t s K) f ℓ z).1
      (Raise.resp K (y s K) (c s K) (t s K) f ℓ z).2 = Γ ℓ false + bestGain s K ℓ z := by
  induction f generalizing ℓ with
  | zero =>
    obtain rfl : ℓ = K + 1 := by omega
    rw [bestGain_of_le_t hs le_rfl (by rw [t_last hs]; exact hz), add_zero]
    rfl
  | succ f ih =>
    unfold Raise.resp
    split_ifs with g1 g2 g3 g4
    · obtain rfl : ℓ = K + 1 := by omega
      rw [bestGain_of_le_t hs le_rfl (by rw [t_last hs]; exact hz), add_zero]
    · -- folding
      have h5 := y_le_c hs (ℓ := ℓ) (by omega)
      have h6 := c_lt_t hs (ℓ := ℓ) (by omega) (by omega)
      rw [bestGain_of_le_t hs h2 (by linarith), add_zero]
    · -- a bluff
      have h6 := c_lt_t hs (ℓ := ℓ) (by omega) (by omega)
      have h7 := t_lt_c' hs g3.1
      have h8 := h.bet ℓ h1 g3.1 h3
      have h9 : betGain s K ℓ z = 0 := by
        unfold betGain
        rw [max_eq_left (by linarith [min_le_left z (t s K (ℓ + 2)), g3.2]), mul_zero]
      rw [bestGain_of_le_t hs h2 (by linarith [g3.2])]
      simp only
      linarith
    · -- a call
      have h5 : c s K ℓ ≤ z := by
        rcases (show ℓ ≤ K by omega).lt_or_eq with g | rfl
        · by_contra hlt
          exact g3 ⟨g, not_le.1 hlt⟩
        · rw [y_last hs] at g2
          exact not_lt.1 g2
      have h6 := h.call ℓ h1 (by omega) h3
      rw [callGain_eq hs (by omega) (by omega) ((hi_lt_c hs (by omega) (by omega)).le.trans h5)]
        at h6
      have h7 : ∑ m ∈ Icc (ℓ + 1) K, 2 * d s m * max 0 (z - t s K m) = 0 := by
        rcases g4 with rfl | g4
        · rw [Icc_eq_empty (by omega), sum_empty]
        · exact tail_eq_zero hs g4.le
      unfold bestGain
      rw [h7]
      simp only
      linarith
    · -- a bet for value
      have g5 : ℓ < K := by
        rcases (show ℓ ≤ K by omega).lt_or_eq with g | g
        · exact g
        · exact absurd (Or.inl g) g4
      have g6 : t s K (ℓ + 1) ≤ z := by
        by_contra hlt
        exact g4 (Or.inr (not_le.1 hlt))
      rw [ih (by omega) (by omega) (by omega) (by omega)]
      have h5 := h.bet ℓ h1 g5 h3
      have h6 := betGain_add_eq hs g5 hz g6
      linarith

end VNOpen.Raise.ThmAux
