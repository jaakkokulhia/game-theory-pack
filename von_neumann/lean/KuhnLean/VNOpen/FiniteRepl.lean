import KuhnLean.VNOpen.RaiseGainDefs

/-!
# Finitely many hands with raises: hands dealt with replacement

The parts with replacement of the theorem on finitely many hands with raises (label `oq:thm:finite`
of the paper *Solutions to twenty-eight problems on von Neumann poker*): when the strategies with
the cut points `A`, `Y`, `C`, `T` in the order `Order` form an equilibrium of the game with `n`
hands dealt with replacement, and the first player's total over the `n²` deals.

* `finite_repl`: the strategies form an equilibrium if and only if the conditions `Cond` and
  `|T_0 - A| ≤ 1/2` hold.
* `finite_total`: the first player's total is `totalR` whenever the conditions `Cond` hold.
* `finite_repl_total`: the first player's total at an equilibrium.

The differences between the totals of neighbouring plans, `FiniteFormulas`, are a hypothesis here;
they are proved from `Order` separately.

**Method.** The hand `k` stands for the continuous hand `z = k + 1/2`. For a player and a hand write
`u (ℓ, e)` for what the plan `(ℓ, e)` of `RaiseDefs` gives to this player (`ReplAux.Vals`). If the
equations of `Cond` hold, then `u (ℓ + 2, false) - u (ℓ, false)` is the nonnegative number
`2 s_{ℓ+1} (min (z, T_{ℓ+2}) - C_{ℓ+1})⁺`, and `u (ℓ, true) - u (ℓ, false)` is `2 s_ℓ (z - T_ℓ)⁺`
less `2 s_ℓ` times the number of bluffs above `z`.

* `ReplAux.best`: the plan used is best among the plans that make every bet below `ℓ`, by induction
  along the recursion `resp`.
* `ReplAux.need_eq`, `ReplAux.need_le`, `ReplAux.need_open`: the conditions are necessary.
* `ReplAux.value_resp`, `ReplAux.value1`: what the plan used gives.
* `ReplAux.telescope`, `ReplAux.sum_dv`: the recursion for the numbers `v_ℓ`, multiplied by
  `d_ℓ v_ℓ`, and the telescoping sum.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

namespace ReplAux

variable {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ}

/-! ### The order of the cut points -/

lemma Y_le_C (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : Y (ℓ + 1) ≤ C ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · exact (ho.Y_lt ℓ h1 h).le
  · exact ho.Y_last.le

lemma T_lt_C (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : T ℓ < C (ℓ + 1) :=
  (ho.T_lt ℓ h1 h2).trans_le (Y_le_C ho (by omega) h2)

lemma T_lt_succ (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    T ℓ < T (ℓ + 1) := by
  rcases h2.lt_or_eq with h | rfl
  · exact (T_lt_C ho h1 h).trans (ho.C_lt (ℓ + 1) (by omega) h)
  · rw [ho.T_last]; exact ho.T_lt_n

lemma T_mono (ho : Order K n A Y C T) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ K + 1) :
    T i ≤ T j := by
  induction j, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (T_lt_succ ho (by omega) (by omega)).le

lemma T_lt_n (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : T ℓ < n :=
  (T_mono ho h1 h2 (by omega)).trans_lt ho.T_lt_n

lemma C_mono (ho : Order K n A Y C T) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ K) :
    C i ≤ C j := by
  induction j, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have e1 := ih (by omega)
    have e2 := ho.C_lt m (by omega) (by omega)
    have e3 := T_lt_C ho (ℓ := m) (by omega) (by omega)
    omega

lemma A_lt_C (hK : 1 ≤ K) (ho : Order K n A Y C T) : A < C 1 :=
  ho.A_lt.trans_le (Y_le_C ho le_rfl hK)

lemma A_lt_T (hK : 1 ≤ K) (ho : Order K n A Y C T) : A < T 1 :=
  (A_lt_C hK ho).trans (ho.C_lt 1 le_rfl hK)

/-- The upper end of the bluffs for the `ℓ`th bet, `A` or `C_{ℓ-1}`, is at most `C_ℓ`. -/
lemma top_le (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    (if ℓ = 1 then A else C (ℓ - 1)) ≤ C ℓ := by
  split_ifs with h
  · subst h; exact (A_lt_C h2 ho).le
  · exact C_mono ho (by omega) (by omega) h2

/-! ### The plans that are used -/

lemma resp_top {f ℓ k : ℕ} (h : K < ℓ) : resp K Y C T f ℓ k = (ℓ, false) := by
  cases f with
  | zero => rfl
  | succ f => unfold resp; rw [ite_eq_left h]

lemma resp_fold {f ℓ k : ℕ} (h : k < Y (ℓ + 1)) : resp K Y C T (f + 1) ℓ k = (ℓ, false) := by
  unfold resp
  split_ifs <;> rfl

lemma resp_bluff {f ℓ k : ℕ} (h1 : ℓ < K) (h2 : Y (ℓ + 1) ≤ k) (h3 : k < C ℓ) :
    resp K Y C T (f + 1) ℓ k = (ℓ + 2, false) := by
  unfold resp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h3⟩]

lemma resp_call (ho : Order K n A Y C T) {f ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : C ℓ ≤ k)
    (h4 : ℓ < K → k < T (ℓ + 1)) : resp K Y C T (f + 1) ℓ k = (ℓ, true) := by
  have e := Y_le_C ho h1 h2
  unfold resp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left]
  rcases h2.lt_or_eq with h | h
  · exact Or.inr (h4 h)
  · exact Or.inl h

lemma resp_high (ho : Order K n A Y C T) {f ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K)
    (h3 : T (ℓ + 1) ≤ k) : resp K Y C T (f + 1) ℓ k = resp K Y C T f (ℓ + 2) k := by
  have e1 := Y_le_C ho h1 h2.le
  have e2 := ho.C_lt ℓ h1 h2.le
  have e3 := T_lt_succ ho h1 h2.le
  conv_lhs => unfold resp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- With a hand from `T_{ℓ+2j-1}` on, the player makes the bets below `ℓ + 2j`. -/
lemma resp_skip (ho : Order K n A Y C T) {k : ℕ} : ∀ j f ℓ, 1 ≤ ℓ → ℓ + 2 * j ≤ K + 1 →
    (1 ≤ j → T (ℓ + 2 * j - 1) ≤ k) →
    resp K Y C T (f + j) ℓ k = resp K Y C T f (ℓ + 2 * j) k := by
  intro j
  induction j with
  | zero => intro f ℓ _ _ _; rfl
  | succ j ih =>
    intro f ℓ h1 h2 h3
    have e := h3 (by omega)
    have e1 : T (ℓ + 1) ≤ k := (T_mono ho (by omega) (by omega) (by omega)).trans e
    rw [show f + (j + 1) = (f + j) + 1 by omega, resp_high ho h1 (by omega) e1,
      ih f (ℓ + 2) (by omega) (by omega)
        (fun _ => by rw [show ℓ + 2 + 2 * j - 1 = ℓ + 2 * (j + 1) - 1 by omega]; exact e),
      show ℓ + 2 + 2 * j = ℓ + 2 * (j + 1) by ring]

/-- With a hand from `T_{ℓ-1}` on, the player who faces the bets of the parity of `ℓ` makes all bets
below the `ℓ`th and decides there as `resp` says. -/
lemma plan_reach (hK : 1 ≤ K) (ho : Order K n A Y C T) {ℓ k : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K)
    (h3 : 2 ≤ ℓ → T (ℓ - 1) ≤ k) : ∃ f,
      (ℓ % 2 = 0 → plan1N K A Y C T k = resp K Y C T (f + 1) ℓ k) ∧
      (ℓ % 2 = 1 → plan2N K Y C T k = resp K Y C T (f + 1) ℓ k) := by
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, ℓ = 2 + 2 * j := ⟨(ℓ - 2) / 2, by omega⟩
    refine ⟨K - j, fun _ => ?_, fun h' => by omega⟩
    have e := h3 (by omega)
    have e1 : T 1 ≤ k := (T_mono ho le_rfl (by omega) (by omega)).trans e
    have e2 := A_lt_T hK ho
    unfold plan1N
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show K + 1 = (K - j + 1) + j by omega,
      resp_skip ho j (K - j + 1) 2 (by omega) (by omega) (fun _ => e)]
  · obtain ⟨j, rfl⟩ : ∃ j, ℓ = 1 + 2 * j := ⟨(ℓ - 1) / 2, by omega⟩
    refine ⟨K - j, fun h' => by omega, fun _ => ?_⟩
    unfold plan2N
    rw [show K + 1 = (K - j + 1) + j by omega,
      resp_skip ho j (K - j + 1) 1 le_rfl (by omega) (fun _ => h3 (by omega))]

/-! ### The payoffs of the plans of one player with one hand -/

/-- The differences in `FiniteFormulas`, for a player with the hand `k` who faces the bets whose
numbers are `π` modulo `2`; `u (ℓ, e)` is what the plan `(ℓ, e)` gives to this player. -/
structure Vals (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) (π k : ℕ) (u : ℕ × Bool → ℝ) :
    Prop where
  call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = π →
    u (ℓ, true) - u (ℓ, false) = callG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  bet : ∀ ℓ, 1 ≤ ℓ → ℓ < K → ℓ % 2 = π →
    u (ℓ + 2, false) - u (ℓ, false) = betG n s A Y C T ℓ ((k : ℝ) + 1 / 2)
  last : (K + 1) % 2 = π → u (K + 1, true) = u (K + 1, false)

/-- What the plan `p` gives to the first player with the hand `k`. -/
def U1 (K n : ℕ) (s : ℕ → ℝ) (Y C T : ℕ → ℕ) (k : ℕ) (p : ℕ × Bool) : ℝ :=
  (game K s).tot1 wR n (pureS (strat2F K Y C T)) (toPlan1 K p) k

/-- What the plan `p` gives to the second player with the hand `k`. -/
def U2 (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) (k : ℕ) (p : ℕ × Bool) : ℝ :=
  -(game K s).tot2 wR n (pureS (strat1F K A Y C T)) (toPlan2 K p) k

lemma vals1 (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n) :
    Vals K n s A Y C T 0 k (U1 K n s Y C T k) where
  call ℓ h1 h2 h3 := hF.callD1 k hk ℓ (by omega) h2 (Nat.even_iff.2 h3)
  bet ℓ h1 h2 h3 := hF.betD1 k hk ℓ (by omega) h2 (Nat.even_iff.2 h3)
  last h := hF.last1 k hk (Nat.even_iff.2 h)

lemma vals2 (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n) :
    Vals K n s A Y C T 1 k (U2 K n s A Y C T k) where
  call ℓ h1 h2 h3 := by
    rw [← hF.callD2 k hk ℓ h1 h2 (Nat.odd_iff.2 h3)]; unfold U2; ring
  bet ℓ h1 h2 h3 := by
    rw [← hF.betD2 k hk ℓ h1 h2 (Nat.odd_iff.2 h3)]; unfold U2; ring
  last h := by unfold U2; rw [hF.last2 k hk (Nat.odd_iff.2 h)]

/-- The hand `k < c` lies below `c` by at least half a hand. -/
lemma z_le {k c : ℕ} (h : k < c) : (k : ℝ) + 1 / 2 ≤ c - 1 / 2 := by
  have : (k : ℝ) + 1 ≤ c := by exact_mod_cast h
  linarith

/-- The hand `k ≥ c` lies above `c` by at least half a hand. -/
lemma le_z {k c : ℕ} (h : c ≤ k) : (c : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 / 2 := by
  have : (c : ℝ) ≤ k := by exact_mod_cast h
  linarith

lemma max_min_zero {k c : ℕ} (h : k < c) (t : ℝ) : max 0 (min ((k : ℝ) + 1 / 2) t - c) = 0 := by
  have e1 := z_le h
  have e2 := min_le_left ((k : ℝ) + 1 / 2) t
  exact max_eq_left (by linarith)

lemma max_min_low {k c t : ℕ} (h1 : c ≤ k) (h2 : k < t) :
    max 0 (min ((k : ℝ) + 1 / 2) t - c) = (k : ℝ) + 1 / 2 - c := by
  have e1 := z_le h2
  have e2 := le_z h1
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

lemma max_min_high {k c t : ℕ} (h1 : c ≤ t) (h2 : t ≤ k) :
    max 0 (min ((k : ℝ) + 1 / 2) t - c) = (t : ℝ) - c := by
  have e1 := le_z h2
  have e2 : (c : ℝ) ≤ t := by exact_mod_cast h1
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma max_zero {k c : ℕ} (h : k < c) : max 0 ((k : ℝ) + 1 / 2 - c) = 0 := by
  have e1 := z_le h
  exact max_eq_left (by linarith)

lemma max_pos {k c : ℕ} (h : c ≤ k) : max 0 ((k : ℝ) + 1 / 2 - c) = (k : ℝ) + 1 / 2 - c := by
  have e1 := le_z h
  exact max_eq_right (by linarith)

lemma bluffsAbove_nonneg (ℓ : ℕ) (z : ℝ) : 0 ≤ bluffsAbove A Y C ℓ z := le_max_left _ _

/-- No bluffs of the `ℓ`th bet lie above a hand from `A` or `C_{ℓ-1}` on. -/
lemma bluffsAbove_zero {ℓ k : ℕ} (h : (if ℓ = 1 then A else C (ℓ - 1)) ≤ k) :
    bluffsAbove A Y C ℓ ((k : ℝ) + 1 / 2) = 0 := by
  have e := le_z h
  unfold bluffsAbove
  refine max_eq_left ((min_le_right _ _).trans ?_)
  split_ifs at e ⊢ <;> linarith

/-! ### The equations -/

/-- The equations of `Cond`. -/
structure Eqs (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  eq1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ
  eq2 : ∀ ℓ, 1 ≤ ℓ → ℓ < K →
    sig s (ℓ + 1) * fF A Y C T (ℓ + 1) =
      (s (ℓ + 1) - s (ℓ - 1)) * (bF A Y C ℓ + vF n T ℓ)

lemma Eqs.of_cond (hc : Cond K n s A Y C T) : Eqs K n s A Y C T where
  eq1 := hc.eq1
  eq2 ℓ h1 h2 := by
    have e := hc.eq2 (ℓ + 1) (by omega) h2
    rwa [show ℓ + 1 - 2 = ℓ - 1 by omega, Nat.add_sub_cancel] at e

lemma callG_eq (he : Eqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (z : ℝ) :
    callG n s A Y C T ℓ z = 2 * s ℓ * max 0 (z - T ℓ) - 2 * s ℓ * bluffsAbove A Y C ℓ z := by
  unfold callG
  rw [he.eq1 ℓ h1 h2]; ring

lemma betG_eq (he : Eqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (z : ℝ) :
    betG n s A Y C T ℓ z = 2 * s (ℓ + 1) * max 0 (min z (T (ℓ + 2)) - C (ℓ + 1)) := by
  unfold betG
  rw [he.eq2 ℓ h1 h2]; ring

lemma d_mul_zeta (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    d s ℓ * zeta n s Y C T ℓ = s ℓ * C ℓ - s (ℓ - 1) * T (ℓ - 1) := by
  have h := (hs.d_pos (ℓ := ℓ) (by omega) h2).ne'
  unfold zeta TR
  rw [ite_eq_right (by omega)]
  field_simp

lemma d_mul_zeta_one (hs : Stakes K s) :
    d s 1 * zeta n s Y C T 1 = s 1 * C 1 - T0 n s Y := by
  have h := (hs.d_pos (ℓ := 1) le_rfl hs.one_le).ne'
  unfold zeta TR
  rw [ite_eq_left (by rfl), Nat.sub_self, hs.zero]
  field_simp

/-! ### What the plans give, at the hands below and above `T_ℓ` -/

section payoffs

variable {π k : ℕ} {u : ℕ × Bool → ℝ}

/-- A call with a hand below `T_ℓ` gives at most as much as a fold. -/
lemma call_le (hs : Stakes K s) (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (hπ : ℓ % 2 = π) (h : k < T ℓ) : u (ℓ, true) ≤ u (ℓ, false) := by
  have e := hu.call ℓ h1 h2 hπ
  rw [callG_eq he h1 h2, max_zero h] at e
  have e1 := mul_nonneg (hs.s_pos h2).le (bluffsAbove_nonneg (A := A) (Y := Y) (C := C) ℓ
    ((k : ℝ) + 1 / 2))
  linarith

/-- A call with a hand from `T_ℓ` on. -/
lemma call_eq (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (hπ : ℓ % 2 = π) (h : T ℓ ≤ k) :
    u (ℓ, true) = u (ℓ, false) + 2 * s ℓ * ((k : ℝ) + 1 / 2 - T ℓ) := by
  have e := hu.call ℓ h1 h2 hπ
  have e1 := ho.C_lt ℓ h1 h2
  rw [callG_eq he h1 h2, max_pos h, bluffsAbove_zero ((top_le ho h1 h2).trans (by omega))] at e
  linarith

/-- A call with a hand between the bluffs and `T_ℓ` gives as much as a fold. -/
lemma call_eq_low (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (hπ : ℓ % 2 = π)
    (h : (if ℓ = 1 then A else C (ℓ - 1)) ≤ k) (h' : k < T ℓ) :
    u (ℓ, true) = u (ℓ, false) := by
  have e := hu.call ℓ h1 h2 hπ
  rw [callG_eq he h1 h2, max_zero h', bluffsAbove_zero h] at e
  linarith

/-- Betting and folding to the next bet gives at least as much as folding. -/
lemma bet_ge (hs : Stakes K s) (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (hπ : ℓ % 2 = π) : u (ℓ, false) ≤ u (ℓ + 2, false) := by
  have e := hu.bet ℓ h1 h2 hπ
  rw [betG_eq he h1 h2] at e
  have e1 := mul_nonneg (hs.s_pos (ℓ := ℓ + 1) h2).le
    (le_max_left 0 (min ((k : ℝ) + 1 / 2) (T (ℓ + 2)) - C (ℓ + 1)))
  linarith

/-- Betting and folding to the next bet gives as much as folding, with a hand below `C_{ℓ+1}`. -/
lemma bet_eq_low (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (hπ : ℓ % 2 = π) (h : k < C (ℓ + 1)) :
    u (ℓ + 2, false) = u (ℓ, false) := by
  have e := hu.bet ℓ h1 h2 hπ
  rw [betG_eq he h1 h2, max_min_zero h] at e
  linarith

/-- Betting and folding to the next bet, with a hand from `C_{ℓ+1}` to `T_{ℓ+2}`. -/
lemma bet_eq_mid (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (hπ : ℓ % 2 = π) (h : C (ℓ + 1) ≤ k) (h' : k < T (ℓ + 2)) :
    u (ℓ + 2, false) = u (ℓ, false) + 2 * s (ℓ + 1) * ((k : ℝ) + 1 / 2 - C (ℓ + 1)) := by
  have e := hu.bet ℓ h1 h2 hπ
  rw [betG_eq he h1 h2, max_min_low h h'] at e
  linarith

/-- Betting and folding to the next bet, with a hand from `T_{ℓ+2}` on. -/
lemma bet_eq_high (ho : Order K n A Y C T) (he : Eqs K n s A Y C T)
    (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K) (hπ : ℓ % 2 = π) (h : T (ℓ + 2) ≤ k) :
    u (ℓ + 2, false) = u (ℓ, false) + 2 * s (ℓ + 1) * ((T (ℓ + 2) : ℝ) - C (ℓ + 1)) := by
  have e := hu.bet ℓ h1 h2 hπ
  have e1 := ho.C_lt (ℓ + 1) (by omega) h2
  have e2 : T (ℓ + 1) < T (ℓ + 2) := T_lt_succ ho (ℓ := ℓ + 1) (by omega) h2
  rw [betG_eq he h1 h2, max_min_high (by omega) h] at e
  linarith

/-- With a hand below `C_{ℓ+1}` every plan that folds to a later bet gives as much as folding to the
`ℓ`th. -/
lemma flat (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hπ : ℓ % 2 = π) (h : ℓ < K → k < C (ℓ + 1)) :
    ∀ j, ℓ + 2 * j ≤ K + 1 → u (ℓ + 2 * j, false) = u (ℓ, false) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [← ih (by omega), show ℓ + 2 * (j + 1) = ℓ + 2 * j + 2 by ring]
    refine bet_eq_low he hu (by omega) (by omega) (by omega) ?_
    exact (h (by omega)).trans_le (C_mono ho (by omega) (by omega) (by omega))

/-- With a hand below `T_ℓ` the plan used at the `ℓ`th bet gives as much as folding. -/
lemma resp_low (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) (hu : Vals K n s A Y C T π k u)
    {ℓ f : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (hπ : ℓ % 2 = π) (h : k < T ℓ) :
    u (resp K Y C T (f + 1) ℓ k) = u (ℓ, false) := by
  by_cases hY : k < Y (ℓ + 1)
  · rw [resp_fold hY]
  push Not at hY
  by_cases hC : k < C ℓ
  · have hK : ℓ < K := by
      by_contra hK
      have : ℓ = K := by omega
      subst this
      have := ho.Y_last
      omega
    rw [resp_bluff hK hY hC]
    exact bet_eq_low he hu h1 hK hπ (hC.trans_le (C_mono ho h1 (by omega) hK))
  · push Not at hC
    rw [resp_call ho h1 h2 hC fun _ => h.trans (T_lt_succ ho h1 h2)]
    exact call_eq_low he hu h1 h2 hπ ((top_le ho h1 h2).trans hC) h

/-- **The plan used is best** among the plans that make every bet below `ℓ`. -/
lemma best (hs : Stakes K s) (ho : Order K n A Y C T) (hc : Cond K n s A Y C T) (hk : k < n)
    (hu : Vals K n s A Y C T π k u) : ∀ f ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 → ℓ % 2 = π → K + 1 ≤ ℓ + 2 * f →
    ∀ j, (ℓ + 2 * j ≤ K + 1 → u (ℓ + 2 * j, false) ≤ u (resp K Y C T f ℓ k)) ∧
      (ℓ + 2 * j ≤ K → u (ℓ + 2 * j, true) ≤ u (resp K Y C T f ℓ k)) := by
  have he := Eqs.of_cond hc
  -- the last bet: there is no decision left
  have htop : ∀ f ℓ, K < ℓ → ℓ ≤ K + 1 →
      ∀ j, (ℓ + 2 * j ≤ K + 1 → u (ℓ + 2 * j, false) ≤ u (resp K Y C T f ℓ k)) ∧
        (ℓ + 2 * j ≤ K → u (ℓ + 2 * j, true) ≤ u (resp K Y C T f ℓ k)) := by
    intro f ℓ h h2 j
    refine ⟨fun hj => ?_, fun hj => by omega⟩
    obtain rfl : j = 0 := by omega
    rw [resp_top h]; exact le_rfl
  intro f
  induction f with
  | zero => intro ℓ h1 h2 hπ hf; exact htop 0 ℓ (by omega) h2
  | succ f ih =>
    intro ℓ h1 h2 hπ hf j
    by_cases hK : K < ℓ
    · exact htop (f + 1) ℓ hK h2 j
    push Not at hK
    by_cases hT : k < T ℓ
    · -- below `T_ℓ` nothing is better than folding
      rw [resp_low ho he hu h1 hK hπ hT]
      have hfl := flat ho he hu h1 hπ fun h => hT.trans (T_lt_C ho h1 h)
      refine ⟨fun hj => (hfl j hj).le, fun hj => ?_⟩
      rw [← hfl j (by omega)]
      exact call_le hs he hu (by omega) hj (by omega)
        (hT.trans_le (T_mono ho h1 (by omega) (by omega)))
    push Not at hT
    by_cases hT1 : ℓ < K ∧ T (ℓ + 1) ≤ k
    · -- from `T_{ℓ+1}` on the player bets
      obtain ⟨hlt, hT1⟩ := hT1
      rw [resp_high ho h1 hlt hT1]
      have h' := ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega)
      have hz := hc.le (ℓ + 1) (by omega) hlt
      have hdz := d_mul_zeta (n := n) (Y := Y) (C := C) (T := T) hs (ℓ := ℓ + 1) (by omega) hlt
      rw [Nat.add_sub_cancel] at hdz
      have hd := hs.d_pos (ℓ := ℓ + 1) (by omega) hlt
      have hde : d s (ℓ + 1) = s (ℓ + 1) - s ℓ := by unfold d; rw [Nat.add_sub_cancel]
      have hzle := (abs_le.1 hz).1
      have hT1z := le_z hT1
      -- betting gains `2 d_{ℓ+1} (z - ζ_{ℓ+1}) ≥ 0` over calling
      have hgain : 0 ≤ d s (ℓ + 1) * ((k : ℝ) + 1 / 2 - zeta n s Y C T (ℓ + 1)) :=
        mul_nonneg hd.le (by linarith)
      have hcall := call_eq ho he hu h1 hK hπ hT
      have h0 := h' 0
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      have hbest : u (ℓ, true) ≤ u (resp K Y C T f (ℓ + 2) k) := by
        by_cases hT2 : k < T (ℓ + 2)
        · have hC1 := ho.C_lt (ℓ + 1) (by omega) hlt
          have hb := bet_eq_mid he hu h1 hlt hπ (by omega) hT2
          have h3 := h0.1 (by omega)
          refine le_trans ?_ h3
          rw [hcall, hb]
          rw [hde] at hgain hdz
          linarith
        · push Not at hT2
          have hlt2 : ℓ + 2 ≤ K := by
            by_contra h
            have : ℓ + 2 = K + 1 := by omega
            rw [this, ho.T_last] at hT2
            omega
          have hb := bet_eq_high ho he hu h1 hlt hπ hT2
          have hc2 := call_eq ho he hu (ℓ := ℓ + 2) (by omega) hlt2 (by omega) hT2
          have h3 := h0.2 hlt2
          refine le_trans ?_ h3
          have hd2 : 0 < s (ℓ + 2) - s (ℓ + 1) := sub_pos.2 (hs.lt (ℓ + 1) (by omega))
          have hT2z := le_z hT2
          have hgain2 : 0 ≤ (s (ℓ + 2) - s (ℓ + 1)) * ((k : ℝ) + 1 / 2 - T (ℓ + 2)) :=
            mul_nonneg hd2.le (by linarith)
          rw [hcall, hc2, hb]
          rw [hde] at hgain hdz
          linarith
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · refine ⟨fun _ => ?_, fun _ => hbest⟩
        exact (bet_ge hs he hu h1 hlt hπ).trans (h0.1 (by omega))
      · have h'' := h' (j - 1)
        rwa [show ℓ + 2 + 2 * (j - 1) = ℓ + 2 * j by omega] at h''
    · -- between `T_ℓ` and `T_{ℓ+1}` the player calls
      have hT1' : ℓ < K → k < T (ℓ + 1) := fun h => by
        by_contra h'
        exact hT1 ⟨h, by omega⟩
      have hCT := ho.C_lt ℓ h1 hK
      rw [resp_call ho h1 hK (by omega) hT1']
      have hcall := call_eq ho he hu h1 hK hπ hT
      have hTz := le_z hT
      have hs0 := hs.s_pos hK
      have hf0 : u (ℓ, false) ≤ u (ℓ, true) := by
        rw [hcall]
        have : 0 ≤ s ℓ * ((k : ℝ) + 1 / 2 - T ℓ) := mul_nonneg hs0.le (by linarith)
        linarith
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨fun _ => hf0, fun _ => le_rfl⟩
      -- betting and folding to the next bet gives at most as much as calling
      have hb1 : ℓ < K → u (ℓ + 2, false) ≤ u (ℓ, true) := by
        intro hlt
        by_cases hC1 : k < C (ℓ + 1)
        · rw [bet_eq_low he hu h1 hlt hπ hC1]; exact hf0
        · push Not at hC1
          have hk1 := hT1' hlt
          have e2 : T (ℓ + 1) < T (ℓ + 2) := T_lt_succ ho (ℓ := ℓ + 1) (by omega) hlt
          rw [bet_eq_mid he hu h1 hlt hπ hC1 (by omega), hcall]
          have hz := hc.le (ℓ + 1) (by omega) hlt
          have hdz := d_mul_zeta (n := n) (Y := Y) (C := C) (T := T) hs (ℓ := ℓ + 1) (by omega) hlt
          rw [Nat.add_sub_cancel] at hdz
          have hd := hs.d_pos (ℓ := ℓ + 1) (by omega) hlt
          have hde : d s (ℓ + 1) = s (ℓ + 1) - s ℓ := by unfold d; rw [Nat.add_sub_cancel]
          have hzle := (abs_le.1 hz).2
          have hkz := z_le hk1
          have hgain : 0 ≤ d s (ℓ + 1) * (zeta n s Y C T (ℓ + 1) - ((k : ℝ) + 1 / 2)) :=
            mul_nonneg hd.le (by linarith)
          rw [hde] at hgain hdz
          linarith
      have hlt : ℓ + 2 * j ≤ K + 1 → ℓ < K := fun h => by omega
      have hfl : ℓ + 2 * j ≤ K + 1 → u (ℓ + 2 * j, false) = u (ℓ + 2, false) := by
        intro h
        have := flat ho he hu (ℓ := ℓ + 2) (by omega) (by omega)
          (fun h' => (hT1' (hlt h)).trans ((T_lt_succ ho (ℓ := ℓ + 1) (by omega) (by omega)).trans
            (T_lt_C ho (ℓ := ℓ + 2) (by omega) h'))) (j - 1) (by omega)
        rwa [show ℓ + 2 + 2 * (j - 1) = ℓ + 2 * j by omega] at this
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hfl h]; exact hb1 (hlt h)
      · refine (call_le hs he hu (by omega) h (by omega) ?_).trans
          ((hfl (by omega)).le.trans (hb1 (hlt (by omega))))
        exact (hT1' (hlt (by omega))).trans_le (T_mono ho (by omega) (by omega) (by omega))

end payoffs

/-! ### The opening -/

/-- What betting and folding to the second bet gives to the first player over the check. -/
lemma open_eq (hs : Stakes K s) (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n) :
    U1 K n s Y C T k (2, false) - U1 K n s Y C T k (0, true) =
      2 * (T0 n s Y - ((k : ℝ) + 1 / 2)) +
        2 * s 1 * max 0 (min ((k : ℝ) + 1 / 2) (T 2) - C 1) := by
  unfold U1
  rw [hF.first k hk, hF.check k hk]
  unfold T0 sig d
  rw [Nat.sub_self, hs.zero]
  ring

/-- With a hand below `C_1`. -/
lemma open_low (hs : Stakes K s) (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n)
    (h : k < C 1) : U1 K n s Y C T k (2, false) =
      U1 K n s Y C T k (0, true) + 2 * (T0 n s Y - ((k : ℝ) + 1 / 2)) := by
  have e := open_eq hs hF hk
  rw [max_min_zero h] at e
  linarith

/-- With a hand from `C_1` to `T_2`. -/
lemma open_mid (hs : Stakes K s) (hF : FiniteFormulas K n s A Y C T) {k : ℕ} (hk : k < n)
    (h : C 1 ≤ k) (h' : k < T 2) : U1 K n s Y C T k (2, false) =
      U1 K n s Y C T k (0, true) + 2 * d s 1 * ((k : ℝ) + 1 / 2 - zeta n s Y C T 1) := by
  have e := open_eq hs hF hk
  have e1 := d_mul_zeta_one (n := n) (Y := Y) (C := C) (T := T) hs
  rw [max_min_low h h'] at e
  have hd : d s 1 = s 1 - 1 := by unfold d; rw [Nat.sub_self, hs.zero]
  rw [hd] at e1 ⊢
  linarith

/-- With a hand from `T_2` on. -/
lemma open_high (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    {k : ℕ} (hk : k < n) (h : T 2 ≤ k) : U1 K n s Y C T k (2, false) =
      U1 K n s Y C T k (0, true) + 2 * (T0 n s Y - ((k : ℝ) + 1 / 2)) +
        2 * s 1 * ((T 2 : ℝ) - C 1) := by
  have e := open_eq hs hF hk
  have hK := hs.one_le
  have e1 := ho.C_lt 1 le_rfl hK
  have e2 : T 1 < T 2 := T_lt_succ ho le_rfl hK
  rw [max_min_high (by omega) h] at e
  linarith

lemma toPlan1_val (p : Plan1 K) : toPlan1 K (p.1.1.val, p.1.2) = p := by
  unfold toPlan1
  rw [dite_eq_left ⟨p.1.1.2, p.2⟩]

lemma toPlan2_val (q : Plan2 K) : toPlan2 K (q.1.1.val, q.1.2) = q := by
  unfold toPlan2
  rw [dite_eq_left ⟨q.1.1.2, q.2⟩]

/-! ### The conditions are sufficient -/

lemma suff1 (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (hc : Cond K n s A Y C T) (h0 : |T0 n s Y - A| ≤ 1 / 2) {k : ℕ} (hk : k < n) (p : Plan1 K) :
    (game K s).tot1 wR n (pureS (strat2F K Y C T)) p k ≤
      (game K s).tot1 wR n (pureS (strat2F K Y C T)) (strat1F K A Y C T k) k := by
  have hK := hs.one_le
  have he := Eqs.of_cond hc
  have hu := vals1 hF hk
  obtain ⟨hT0l, hT0u⟩ := abs_le.1 h0
  have hAT := A_lt_T hK ho
  have hAC := A_lt_C hK ho
  have hCT := ho.C_lt 1 le_rfl hK
  have hT12 : T 1 < T 2 := T_lt_succ ho le_rfl hK
  -- it suffices to compare with the check and the plans `(2 + 2 j, e)`
  suffices h : U1 K n s Y C T k (0, true) ≤ U1 K n s Y C T k (plan1N K A Y C T k) ∧
      ∀ j, (2 + 2 * j ≤ K + 1 →
          U1 K n s Y C T k (2 + 2 * j, false) ≤ U1 K n s Y C T k (plan1N K A Y C T k)) ∧
        (2 + 2 * j ≤ K →
          U1 K n s Y C T k (2 + 2 * j, true) ≤ U1 K n s Y C T k (plan1N K A Y C T k)) by
    rw [← toPlan1_val p]
    change U1 K n s Y C T k _ ≤ U1 K n s Y C T k (plan1N K A Y C T k)
    have hp1 := p.1.1.2
    have hp2 := Nat.even_iff.1 p.2.1
    have hp3 := p.2.2
    generalize p.1.1.val = i at hp1 hp2 hp3 ⊢
    generalize p.1.2 = e at hp3 ⊢
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hp3 rfl]; exact h.1
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + 2 * j := ⟨(i - 2) / 2, by omega⟩
      obtain ⟨hj1, hj2⟩ := h.2 j
      cases e with
      | false => exact hj1 (by omega)
      | true =>
        by_cases hlast : 2 + 2 * j ≤ K
        · exact hj2 hlast
        · have hlast' : 2 + 2 * j = K + 1 := by omega
          have := hu.last (by omega)
          rw [hlast', this, ← hlast']
          exact hj1 (by omega)
  by_cases hT : T 1 ≤ k
  · -- a bet for value
    have hplan : plan1N K A Y C T k = resp K Y C T (K + 1) 2 k := by
      unfold plan1N
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hplan]
    have hb := best hs ho hc hk hu (K + 1) 2 (by omega) (by omega) rfl (by omega)
    refine ⟨?_, hb⟩
    have hz := abs_le.1 (hc.le 1 le_rfl hK)
    have hd := hs.d_pos (ℓ := 1) le_rfl hK
    have hTz := le_z hT
    have hgain : 0 ≤ d s 1 * ((k : ℝ) + 1 / 2 - zeta n s Y C T 1) :=
      mul_nonneg hd.le (by linarith [hz.1])
    have hb0 := hb 0
    simp only [Nat.mul_zero, Nat.add_zero] at hb0
    by_cases hT2 : k < T 2
    · refine le_trans ?_ (hb0.1 (by omega))
      rw [open_mid hs hF hk (by omega) hT2]
      linarith
    · push Not at hT2
      have hK2 : 2 ≤ K := by
        by_contra h
        have h1 : 2 = K + 1 := by omega
        rw [h1, ho.T_last] at hT2
        omega
      refine le_trans ?_ (hb0.2 hK2)
      rw [call_eq ho he hu (by omega) hK2 rfl hT2, open_high hs ho hF hk hT2]
      have e1 := d_mul_zeta_one (n := n) (Y := Y) (C := C) (T := T) hs
      have hd1 : d s 1 = s 1 - 1 := by unfold d; rw [Nat.sub_self, hs.zero]
      have hd2 : 0 < s 2 - s 1 := sub_pos.2 (hs.lt 1 (by omega))
      have hT2z := le_z hT2
      have hgain2 : 0 ≤ (s 2 - s 1) * ((k : ℝ) + 1 / 2 - T 2) := mul_nonneg hd2.le (by linarith)
      rw [hd1] at hgain e1
      linarith
  push Not at hT
  -- below `T_1` the plans that bet give at most as much as betting and folding to the second bet
  have hfl := flat ho he hu (ℓ := 2) (by omega) rfl
    fun h => (hT.trans hT12).trans (T_lt_C ho (by omega) h)
  have hcl : ∀ j, 2 + 2 * j ≤ K →
      U1 K n s Y C T k (2 + 2 * j, true) ≤ U1 K n s Y C T k (2, false) := by
    intro j hj
    rw [← hfl j (by omega)]
    refine call_le hs he hu (by omega) hj (by omega) ?_
    exact (hT.trans hT12).trans_le (T_mono ho (by omega) (by omega) (by omega))
  by_cases hA : k < A
  · have hplan : plan1N K A Y C T k = (2, false) := by
      unfold plan1N
      rw [ite_eq_left hA]
    rw [hplan]
    refine ⟨?_, fun j => ⟨fun hj => (hfl j hj).le, hcl j⟩⟩
    rw [open_low hs hF hk (by omega)]
    have := z_le hA
    linarith
  · have hplan : plan1N K A Y C T k = (0, true) := by
      unfold plan1N
      rw [ite_eq_right hA, ite_eq_left hT]
    rw [hplan]
    have h2 : U1 K n s Y C T k (2, false) ≤ U1 K n s Y C T k (0, true) := by
      by_cases hC : k < C 1
      · rw [open_low hs hF hk hC]
        have := le_z (c := A) (k := k) (by omega)
        linarith
      · rw [open_mid hs hF hk (by omega) (by omega)]
        have hz := abs_le.1 (hc.le 1 le_rfl hK)
        have hd := hs.d_pos (ℓ := 1) le_rfl hK
        have hTz := z_le hT
        have : 0 ≤ d s 1 * (zeta n s Y C T 1 - ((k : ℝ) + 1 / 2)) :=
          mul_nonneg hd.le (by linarith [hz.2])
        linarith
    exact ⟨le_rfl, fun j => ⟨fun hj => (hfl j hj).le.trans h2, fun hj => (hcl j hj).trans h2⟩⟩

lemma suff2 (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (hc : Cond K n s A Y C T) {k : ℕ} (hk : k < n) (q : Plan2 K) :
    (game K s).tot2 wR n (pureS (strat1F K A Y C T)) (strat2F K Y C T k) k ≤
      (game K s).tot2 wR n (pureS (strat1F K A Y C T)) q k := by
  have hu := vals2 hF hk
  have hb := best hs ho hc hk hu (K + 1) 1 le_rfl (by omega) rfl (by omega)
  rw [← toPlan2_val q]
  suffices h : U2 K n s A Y C T k (q.1.1.val, q.1.2) ≤ U2 K n s A Y C T k (plan2N K Y C T k) by
    unfold U2 at h
    exact neg_le_neg_iff.1 h
  have hq1 := q.1.1.2
  have hq2 := Nat.odd_iff.1 q.2
  generalize q.1.1.val = i at hq1 hq2 ⊢
  generalize q.1.2 = e
  obtain ⟨j, rfl⟩ : ∃ j, i = 1 + 2 * j := ⟨(i - 1) / 2, by omega⟩
  obtain ⟨hj1, hj2⟩ := hb j
  cases e with
  | false => exact hj1 (by omega)
  | true =>
    by_cases hlast : 1 + 2 * j ≤ K
    · exact hj2 hlast
    · have hlast' : 1 + 2 * j = K + 1 := by omega
      have := hu.last (by omega)
      rw [hlast', this, ← hlast']
      exact hj1 (by omega)

/-! ### The conditions are necessary -/

lemma callG_const {ℓ k : ℕ} (h : (if ℓ = 1 then A else C (ℓ - 1)) ≤ k) (h' : k < T ℓ) :
    callG n s A Y C T ℓ ((k : ℝ) + 1 / 2) = sig s ℓ * bF A Y C ℓ - d s ℓ * vF n T ℓ := by
  unfold callG
  rw [max_zero h', bluffsAbove_zero h]; ring

lemma betG_const {ℓ k : ℕ} (h : k < C (ℓ + 1)) :
    betG n s A Y C T ℓ ((k : ℝ) + 1 / 2) = sig s (ℓ + 1) * fF A Y C T (ℓ + 1) -
      (s (ℓ + 1) - s (ℓ - 1)) * (bF A Y C ℓ + vF n T ℓ) := by
  unfold betG
  rw [max_min_zero h]; ring

/-- The equations are necessary: the hands from `T_{ℓ-1}` (or `A`) to `T_ℓ` include hands that fold
to the `ℓ`th bet, that bluff and that call. -/
lemma need_eq (ho : Order K n A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K)
    {u : ℕ → ℕ × Bool → ℝ} (hu : ∀ k < n, Vals K n s A Y C T (ℓ % 2) k (u k))
    (hb : ∀ k < n, (2 ≤ ℓ → T (ℓ - 1) ≤ k) →
      ∃ f, ∀ p, u k p ≤ u k (resp K Y C T (f + 1) ℓ k)) :
    sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ ∧
      (ℓ < K → sig s (ℓ + 1) * fF A Y C T (ℓ + 1) =
        (s (ℓ + 1) - s (ℓ - 1)) * (bF A Y C ℓ + vF n T ℓ)) := by
  have hCT := ho.C_lt ℓ h1 h2
  have hTn := T_lt_n ho h1 h2
  have hYC := Y_le_C ho h1 h2
  have htop := top_le ho h1 h2
  -- a hand that folds
  obtain ⟨k0, hk0Y, hk0T, hk0B⟩ : ∃ k0, k0 < Y (ℓ + 1) ∧ (2 ≤ ℓ → T (ℓ - 1) ≤ k0) ∧
      (if ℓ = 1 then A else C (ℓ - 1)) ≤ k0 := by
    rcases h1.eq_or_lt with h | h
    · subst h
      exact ⟨A, ho.A_lt, fun h => by omega, by simp⟩
    · refine ⟨T (ℓ - 1), ?_, fun _ => le_rfl, ?_⟩
      · have e := ho.T_lt (ℓ - 1) (by omega) (by omega)
        rwa [show ℓ - 1 + 2 = ℓ + 1 by omega] at e
      · rw [ite_eq_right (by omega)]
        exact (ho.C_lt (ℓ - 1) (by omega) (by omega)).le
  have hreach : ∀ k, k0 ≤ k → (2 ≤ ℓ → T (ℓ - 1) ≤ k) := by
    intro k hk hl
    by_cases h : T (ℓ - 1) ≤ k0
    · omega
    · exact absurd (hk0T hl) h
  obtain ⟨f0, hf0⟩ := hb k0 (by omega) hk0T
  rw [resp_fold hk0Y] at hf0
  refine ⟨le_antisymm ?_ ?_, fun hlt => le_antisymm ?_ ?_⟩
  · -- the hand `k0` folds rather than calls
    have e := (hu k0 (by omega)).call ℓ h1 h2 rfl
    rw [callG_const hk0B (by omega)] at e
    have := hf0 (ℓ, true)
    linarith
  · -- the hand `T_ℓ - 1` calls rather than folds
    obtain ⟨f, hf⟩ := hb (T ℓ - 1) (by omega) (hreach _ (by omega))
    rw [resp_call ho h1 h2 (by omega) fun _ => by have := T_lt_succ ho h1 h2; omega] at hf
    have e := (hu (T ℓ - 1) (by omega)).call ℓ h1 h2 rfl
    rw [callG_const (by omega) (by omega)] at e
    have := hf (ℓ, false)
    linarith
  · -- the hand `k0` folds rather than bets
    have hCC := C_mono ho h1 (by omega) (show ℓ + 1 ≤ K by omega)
    have e := (hu k0 (by omega)).bet ℓ h1 hlt rfl
    rw [betG_const (by omega)] at e
    have := hf0 (ℓ + 2, false)
    linarith
  · -- the hand `Y_{ℓ+1}` bets rather than folds
    have hCC := C_mono ho h1 (by omega) (show ℓ + 1 ≤ K by omega)
    have hYlt := ho.Y_lt ℓ h1 hlt
    obtain ⟨f, hf⟩ := hb (Y (ℓ + 1)) (by omega) (hreach _ (by omega))
    rw [resp_bluff hlt le_rfl hYlt] at hf
    have e := (hu (Y (ℓ + 1)) (by omega)).bet ℓ h1 hlt rfl
    rw [betG_const (by omega)] at e
    have := hf (ℓ, false)
    linarith

/-- The inequalities for `T_{ℓ+1}` are necessary: the hand `T_{ℓ+1} - 1` calls the `ℓ`th bet and the
hand `T_{ℓ+1}` bets. -/
lemma need_le (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ < K)
    {u : ℕ → ℕ × Bool → ℝ} (hu : ∀ k < n, Vals K n s A Y C T (ℓ % 2) k (u k))
    (hb : ∀ k < n, (2 ≤ ℓ → T (ℓ - 1) ≤ k) →
      ∃ f, ∀ p, u k p ≤ u k (resp K Y C T (f + 1) ℓ k)) :
    |(T (ℓ + 1) : ℝ) - zeta n s Y C T (ℓ + 1)| ≤ 1 / 2 := by
  have hCT := ho.C_lt ℓ h1 h2.le
  have hTC := T_lt_C ho h1 h2
  have hCT1 := ho.C_lt (ℓ + 1) (by omega) h2
  have hTT : T (ℓ + 1) < T (ℓ + 2) := T_lt_succ ho (ℓ := ℓ + 1) (by omega) h2
  have hTn := T_lt_n ho (ℓ := ℓ + 1) (by omega) h2
  have hreach : ∀ k, T ℓ ≤ k → (2 ≤ ℓ → T (ℓ - 1) ≤ k) := fun k hk hl =>
    (T_mono ho (by omega) (by omega) (by omega)).trans hk
  have hdz := d_mul_zeta (n := n) (Y := Y) (C := C) (T := T) hs (ℓ := ℓ + 1) (by omega) h2
  rw [Nat.add_sub_cancel] at hdz
  have hd := hs.d_pos (ℓ := ℓ + 1) (by omega) h2
  have hde : d s (ℓ + 1) = s (ℓ + 1) - s ℓ := by unfold d; rw [Nat.add_sub_cancel]
  -- betting and folding against calling, with a hand from `C_{ℓ+1}` to `T_{ℓ+2}`
  have key : ∀ k < n, C (ℓ + 1) ≤ k → k < T (ℓ + 2) →
      u k (ℓ + 2, false) - u k (ℓ, true) =
        2 * (d s (ℓ + 1) * ((k : ℝ) + 1 / 2 - zeta n s Y C T (ℓ + 1))) := by
    intro k hk hk1 hk2
    rw [bet_eq_mid he (hu k hk) h1 h2 rfl hk1 hk2, call_eq ho he (hu k hk) h1 h2.le rfl (by omega)]
    rw [hde] at hdz ⊢
    linear_combination 2 * hdz
  rw [abs_le]
  constructor
  · -- the hand `T_{ℓ+1}`
    obtain ⟨f, hf⟩ := hb (T (ℓ + 1)) hTn (hreach _ (by omega))
    have hplan : resp K Y C T f (ℓ + 2) (T (ℓ + 1)) = (ℓ + 2, false) := by
      by_cases h : K < ℓ + 2
      · exact resp_top h
      · cases f with
        | zero => rfl
        | succ f => exact resp_fold (ho.T_lt (ℓ + 1) (by omega) (by omega))
    rw [resp_high ho h1 h2 le_rfl, hplan] at hf
    have e := key _ hTn (by omega) hTT
    have e1 := hf (ℓ, true)
    have e2 : 0 ≤ d s (ℓ + 1) * ((T (ℓ + 1) : ℝ) + 1 / 2 - zeta n s Y C T (ℓ + 1)) := by
      linarith
    have := nonneg_of_mul_nonneg_right e2 hd
    linarith
  · -- the hand `T_{ℓ+1} - 1`
    obtain ⟨f, hf⟩ := hb (T (ℓ + 1) - 1) (by omega) (hreach _ (by omega))
    rw [resp_call ho h1 h2.le (by omega) fun _ => by omega] at hf
    have e := key (T (ℓ + 1) - 1) (by omega) (by omega) (by omega)
    have e1 := hf (ℓ + 2, false)
    have e2 : 0 ≤ d s (ℓ + 1) *
        (zeta n s Y C T (ℓ + 1) - (((T (ℓ + 1) - 1 : ℕ) : ℝ) + 1 / 2)) := by
      linarith
    have e3 := nonneg_of_mul_nonneg_right e2 hd
    rw [Nat.cast_sub (by omega)] at e3
    push_cast at e3
    linarith

/-- The inequalities for `A` and `T_1` are necessary. -/
lemma need_open (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (he : Eqs K n s A Y C T)
    (hb : ∀ k < n, ∀ p, U1 K n s Y C T k p ≤ U1 K n s Y C T k (plan1N K A Y C T k)) :
    |(T 1 : ℝ) - zeta n s Y C T 1| ≤ 1 / 2 ∧ |T0 n s Y - A| ≤ 1 / 2 := by
  have hK := hs.one_le
  have hAT := A_lt_T hK ho
  have hAC := A_lt_C hK ho
  have hCT := ho.C_lt 1 le_rfl hK
  have hT12 : T 1 < T 2 := T_lt_succ ho le_rfl hK
  have hTn := T_lt_n ho le_rfl hK
  have hd := hs.d_pos (ℓ := 1) le_rfl hK
  -- there are bluffs for the first bet
  have hA : 1 ≤ A := by
    by_contra h
    have hA0 : A = 0 := by omega
    have e := he.eq1 1 le_rfl hK
    have hv : 0 < vF n T 1 := by
      unfold vF
      have : (T 1 : ℝ) < n := by exact_mod_cast hTn
      linarith
    have hb1 : bF A Y C 1 = 0 := by unfold bF; rw [ite_eq_left rfl, hA0]; simp
    rw [hb1, mul_zero] at e
    have := mul_pos hd hv
    linarith
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor
    · -- the hand `T_1` bets
      have hplan : plan1N K A Y C T (T 1) = (2, false) := by
        unfold plan1N
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases h : K < 2
        · exact resp_top h
        · exact resp_fold (ho.T_lt 1 le_rfl (by omega))
      have e1 := hb (T 1) hTn (0, true)
      rw [hplan, open_mid hs hF hTn (by omega) hT12] at e1
      have e2 : 0 ≤ d s 1 * ((T 1 : ℝ) + 1 / 2 - zeta n s Y C T 1) := by linarith
      have := nonneg_of_mul_nonneg_right e2 hd
      linarith
    · -- the hand `T_1 - 1` checks
      have hplan : plan1N K A Y C T (T 1 - 1) = (0, true) := by
        unfold plan1N
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hk : T 1 - 1 < n := by omega
      have e1 := hb (T 1 - 1) hk (2, false)
      rw [hplan, open_mid hs hF hk (by omega) (by omega)] at e1
      have e2 : 0 ≤ d s 1 * (zeta n s Y C T 1 - (((T 1 - 1 : ℕ) : ℝ) + 1 / 2)) := by linarith
      have e3 := nonneg_of_mul_nonneg_right e2 hd
      rw [Nat.cast_sub (by omega)] at e3
      push_cast at e3
      linarith
  · rw [abs_le]
    constructor
    · -- the hand `A - 1` bets
      have hplan : plan1N K A Y C T (A - 1) = (2, false) := by
        unfold plan1N
        rw [ite_eq_left (by omega)]
      have hk : A - 1 < n := by omega
      have e1 := hb (A - 1) hk (0, true)
      rw [hplan, open_low hs hF hk (by omega), Nat.cast_sub hA] at e1
      push_cast at e1
      linarith
    · -- the hand `A` checks
      have hplan : plan1N K A Y C T A = (0, true) := by
        unfold plan1N
        rw [ite_eq_right (by omega), ite_eq_left hAT]
      have hk : A < n := by omega
      have e1 := hb A hk (2, false)
      rw [hplan, open_low hs hF hk hAC] at e1
      linarith

lemma necessary (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (hb1 : ∀ k < n, ∀ p, U1 K n s Y C T k p ≤ U1 K n s Y C T k (plan1N K A Y C T k))
    (hb2 : ∀ k < n, ∀ p, U2 K n s A Y C T k p ≤ U2 K n s A Y C T k (plan2N K Y C T k)) :
    Cond K n s A Y C T ∧ |T0 n s Y - A| ≤ 1 / 2 := by
  have hK := hs.one_le
  -- the player who faces the `ℓ`th bet
  have hplayer : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ∃ u : ℕ → ℕ × Bool → ℝ,
      (∀ k < n, Vals K n s A Y C T (ℓ % 2) k (u k)) ∧
      ∀ k < n, (2 ≤ ℓ → T (ℓ - 1) ≤ k) →
        ∃ f, ∀ p, u k p ≤ u k (resp K Y C T (f + 1) ℓ k) := by
    intro ℓ h1 h2
    rcases Nat.mod_two_eq_zero_or_one ℓ with h | h
    · refine ⟨U1 K n s Y C T, fun k hk => h ▸ vals1 hF hk, fun k hk hk' => ?_⟩
      obtain ⟨f, hf, -⟩ := plan_reach hK ho h1 h2 hk'
      refine ⟨f, fun p => ?_⟩
      rw [← hf h]; exact hb1 k hk p
    · refine ⟨U2 K n s A Y C T, fun k hk => h ▸ vals2 hF hk, fun k hk hk' => ?_⟩
      obtain ⟨f, -, hf⟩ := plan_reach hK ho h1 h2 hk'
      refine ⟨f, fun p => ?_⟩
      rw [← hf h]; exact hb2 k hk p
  have he : Eqs K n s A Y C T := by
    refine ⟨fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
    · obtain ⟨u, hu, hb⟩ := hplayer ℓ h1 h2
      exact (need_eq ho h1 h2 hu hb).1
    · obtain ⟨u, hu, hb⟩ := hplayer ℓ h1 h2.le
      exact (need_eq ho h1 h2.le hu hb).2 h2
  obtain ⟨hT1, hA⟩ := need_open hs ho hF he hb1
  refine ⟨⟨he.eq1, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩, hA⟩
  · have e := he.eq2 (ℓ - 1) (by omega) (by omega)
    rwa [show ℓ - 1 + 1 = ℓ by omega, show ℓ - 1 - 1 = ℓ - 2 by omega] at e
  · rcases h1.eq_or_lt with h | h
    · subst h; exact hT1
    · obtain ⟨u, hu, hb⟩ := hplayer (ℓ - 1) (by omega) (by omega)
      have e := need_le hs ho he (ℓ := ℓ - 1) (by omega) (by omega) hu hb
      rwa [show ℓ - 1 + 1 = ℓ by omega] at e

/-! ### What the plan used gives to the first player -/

/-- `ζ_m` for odd `m` and `T_m` for even `m`. -/
def theta (n : ℕ) (s : ℕ → ℝ) (Y C T : ℕ → ℕ) (m : ℕ) : ℝ :=
  if m % 2 = 1 then zeta n s Y C T m else T m

/-- The contribution of the `m`th bet: `2 d_m (z - ϑ_m)` with the hands from `T_m` on. -/
def betPart (n : ℕ) (s : ℕ → ℝ) (Y C T : ℕ → ℕ) (k m : ℕ) : ℝ :=
  if T m ≤ k then 2 * d s m * ((k : ℝ) + 1 / 2 - theta n s Y C T m) else 0

lemma sum_Icc_first {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Icc a b, f m = f a + ∑ m ∈ Icc (a + 1) b, f m := by
  rw [← insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp)]

lemma sum_betPart_zero (ho : Order K n A Y C T) {k a : ℕ} (ha : 1 ≤ a) (h : a ≤ K → k < T a) :
    ∑ m ∈ Icc a K, betPart n s Y C T k m = 0 := by
  refine sum_eq_zero fun m hm => ?_
  rw [mem_Icc] at hm
  have e := T_mono ho ha hm.1 (by omega)
  have e1 := h (by omega)
  unfold betPart
  rw [ite_eq_right (by omega)]

/-- **What the plan used gives** to the first player facing the `ℓ`th bet, `ℓ` even. -/
lemma value_resp (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) {k : ℕ}
    (hk : k < n) {u : ℕ × Bool → ℝ} (hu : Vals K n s A Y C T 0 k u) : ∀ f ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 →
    ℓ % 2 = 0 → K + 1 ≤ ℓ + 2 * f →
    u (resp K Y C T f ℓ k) = u (ℓ, false) +
      (if T ℓ ≤ k then 2 * s ℓ * ((k : ℝ) + 1 / 2 - T ℓ) else 0) +
      ∑ m ∈ Icc (ℓ + 1) K, betPart n s Y C T k m := by
  have htop : ∀ f ℓ, K < ℓ → ℓ ≤ K + 1 → u (resp K Y C T f ℓ k) = u (ℓ, false) +
      (if T ℓ ≤ k then 2 * s ℓ * ((k : ℝ) + 1 / 2 - T ℓ) else 0) +
      ∑ m ∈ Icc (ℓ + 1) K, betPart n s Y C T k m := by
    intro f ℓ h1 h2
    have e : ℓ = K + 1 := by omega
    have e1 : k < T ℓ := by rw [e, ho.T_last]; exact hk
    rw [resp_top h1, ite_eq_right (by omega), Icc_eq_empty (by omega)]
    simp
  intro f
  induction f with
  | zero => intro ℓ h1 h2 hπ hf; exact htop 0 ℓ (by omega) h2
  | succ f ih =>
    intro ℓ h1 h2 hπ hf
    by_cases hK : K < ℓ
    · exact htop (f + 1) ℓ hK h2
    push Not at hK
    by_cases hT : k < T ℓ
    · have e := T_lt_succ ho h1 hK
      rw [resp_low ho he hu h1 hK hπ hT, ite_eq_right (by omega),
        sum_betPart_zero ho (by omega) fun _ => hT.trans e]
      ring
    push Not at hT
    rw [ite_eq_left hT]
    by_cases hT1 : ℓ < K ∧ T (ℓ + 1) ≤ k
    · obtain ⟨hlt, hT1⟩ := hT1
      rw [resp_high ho h1 hlt hT1, ih (ℓ + 2) (by omega) (by omega) (by omega) (by omega),
        sum_Icc_first (show ℓ + 1 ≤ K by omega)]
      have hC1 := ho.C_lt (ℓ + 1) (by omega) hlt
      have hdz := d_mul_zeta (n := n) (Y := Y) (C := C) (T := T) hs (ℓ := ℓ + 1) (by omega) hlt
      rw [Nat.add_sub_cancel] at hdz
      have hde : d s (ℓ + 1) = s (ℓ + 1) - s ℓ := by unfold d; rw [Nat.add_sub_cancel]
      have hp1 : betPart n s Y C T k (ℓ + 1) =
          2 * d s (ℓ + 1) * ((k : ℝ) + 1 / 2 - zeta n s Y C T (ℓ + 1)) := by
        unfold betPart theta
        rw [ite_eq_left hT1, ite_eq_left (by omega)]
      rw [hp1]
      by_cases hT2 : k < T (ℓ + 2)
      · have e : T (ℓ + 1) < T (ℓ + 2) := T_lt_succ ho (ℓ := ℓ + 1) (by omega) hlt
        have e3 : ∑ m ∈ Icc (ℓ + 2 + 1) K, betPart n s Y C T k m = 0 := by
          by_cases h : ℓ + 2 ≤ K
          · exact sum_betPart_zero ho (by omega) fun _ => hT2.trans (T_lt_succ ho (by omega) h)
          · rw [Icc_eq_empty (by omega)]; rfl
        have e4 : ∑ m ∈ Icc (ℓ + 1 + 1) K, betPart n s Y C T k m = 0 :=
          sum_betPart_zero ho (by omega) fun _ => hT2
        rw [ite_eq_right (by omega), e3, e4, bet_eq_mid he hu h1 hlt hπ (by omega) hT2]
        rw [hde] at hdz ⊢
        linear_combination 2 * hdz
      · push Not at hT2
        have hlt2 : ℓ + 2 ≤ K := by
          by_contra h
          have : ℓ + 2 = K + 1 := by omega
          rw [this, ho.T_last] at hT2
          omega
        have hd2 : d s (ℓ + 2) = s (ℓ + 2) - s (ℓ + 1) := rfl
        have hp2 : betPart n s Y C T k (ℓ + 2) =
            2 * d s (ℓ + 2) * ((k : ℝ) + 1 / 2 - T (ℓ + 2)) := by
          unfold betPart theta
          rw [ite_eq_left hT2, ite_eq_right (by omega)]
        rw [ite_eq_left hT2, show ℓ + 1 + 1 = ℓ + 2 from rfl,
          sum_Icc_first (show ℓ + 2 ≤ K by omega), hp2, bet_eq_high ho he hu h1 hlt hπ hT2, hd2]
        rw [hde] at hdz ⊢
        linear_combination 2 * hdz
    · have hT1' : ℓ < K → k < T (ℓ + 1) := fun h => by
        by_contra h'
        exact hT1 ⟨h, by omega⟩
      have hCT := ho.C_lt ℓ h1 hK
      rw [resp_call ho h1 hK (by omega) hT1', call_eq ho he hu h1 hK hπ hT,
        sum_betPart_zero ho (by omega) fun h => hT1' (by omega)]
      ring

/-- What the first player's plan gives with the hand `k`. -/
lemma value1 (hs : Stakes K s) (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T)
    (he : Eqs K n s A Y C T) {k : ℕ} (hk : k < n) :
    U1 K n s Y C T k (plan1N K A Y C T k) = 2 * ((k : ℝ) + 1 / 2) - n +
      (if k < A then 2 * (T0 n s Y - ((k : ℝ) + 1 / 2)) else 0) +
      ∑ m ∈ Icc 1 K, betPart n s Y C T k m := by
  have hK := hs.one_le
  have hAT := A_lt_T hK ho
  have hAC := A_lt_C hK ho
  have hCT := ho.C_lt 1 le_rfl hK
  have hcheck : U1 K n s Y C T k (0, true) = 2 * ((k : ℝ) + 1 / 2) - n := hF.check k hk
  by_cases hA : k < A
  · have hplan : plan1N K A Y C T k = (2, false) := by
      unfold plan1N
      rw [ite_eq_left hA]
    rw [hplan, ite_eq_left hA, sum_betPart_zero ho le_rfl fun _ => by omega,
      open_low hs hF hk (by omega), hcheck]
    ring
  rw [ite_eq_right hA]
  by_cases hT : k < T 1
  · have hplan : plan1N K A Y C T k = (0, true) := by
      unfold plan1N
      rw [ite_eq_right hA, ite_eq_left hT]
    rw [hplan, sum_betPart_zero ho le_rfl fun _ => hT, hcheck]
    ring
  push Not at hT
  have hplan : plan1N K A Y C T k = resp K Y C T (K + 1) 2 k := by
    unfold plan1N
    rw [ite_eq_right hA, ite_eq_right (by omega)]
  have hp1 : betPart n s Y C T k 1 = 2 * d s 1 * ((k : ℝ) + 1 / 2 - zeta n s Y C T 1) := by
    unfold betPart theta
    rw [ite_eq_left hT, ite_eq_left rfl]
  rw [hplan, value_resp hs ho he hk (vals1 hF hk) (K + 1) 2 (by omega) (by omega) rfl (by omega),
    sum_Icc_first hK, hp1]
  by_cases hT2 : k < T 2
  · have e3 : ∑ m ∈ Icc (2 + 1) K, betPart n s Y C T k m = 0 := by
      by_cases h : 2 ≤ K
      · exact sum_betPart_zero ho (by omega) fun _ => hT2.trans (T_lt_succ ho (by omega) h)
      · rw [Icc_eq_empty (by omega)]; rfl
    have e4 : ∑ m ∈ Icc (1 + 1) K, betPart n s Y C T k m = 0 :=
      sum_betPart_zero ho (by omega) fun _ => hT2
    rw [ite_eq_right (by omega), e3, e4, open_mid hs hF hk (by omega) hT2, hcheck]
    ring
  · push Not at hT2
    have hK2 : 2 ≤ K := by
      by_contra h
      have h1 : 2 = K + 1 := by omega
      rw [h1, ho.T_last] at hT2
      omega
    have hp2 : betPart n s Y C T k 2 = 2 * d s 2 * ((k : ℝ) + 1 / 2 - T 2) := by
      unfold betPart theta
      rw [ite_eq_left hT2, ite_eq_right (by omega)]
    have e1 := d_mul_zeta_one (n := n) (Y := Y) (C := C) (T := T) hs
    have hd1 : d s 1 = s 1 - 1 := by unfold d; rw [Nat.sub_self, hs.zero]
    have hd2 : d s 2 = s 2 - s 1 := rfl
    rw [ite_eq_left hT2, show 1 + 1 = 2 from rfl, sum_Icc_first hK2, hp2,
      open_high hs ho hF hk hT2, hcheck, hd2]
    rw [hd1] at e1 ⊢
    linear_combination 2 * e1

/-! ### Sums over the hands -/

lemma sum_z (n : ℕ) : ∑ k ∈ range n, (2 * ((k : ℝ) + 1 / 2) - n) = 0 := by
  have e : ∀ m : ℕ, ∑ k ∈ range m, (2 * ((k : ℝ) + 1 / 2)) = (m : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, e, sum_const, card_range, nsmul_eq_mul]
  ring

lemma sum_low {A n : ℕ} (h : A ≤ n) (x : ℝ) :
    ∑ k ∈ range n, (if k < A then 2 * (x - ((k : ℝ) + 1 / 2)) else 0) = A * (2 * x - A) := by
  have e : ∀ m : ℕ, m ≤ A → ∑ k ∈ range m, (if k < A then 2 * (x - ((k : ℝ) + 1 / 2)) else 0) =
      m * (2 * x - m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ, ih (by omega), ite_eq_left (by omega)]
      push_cast; ring
  induction n, h using Nat.le_induction with
  | base => exact e A le_rfl
  | succ m hm ih => rw [sum_range_succ, ih, ite_eq_right (by omega), add_zero]

lemma sum_high {a n : ℕ} (h : a ≤ n) (x : ℝ) :
    ∑ k ∈ range n, (if a ≤ k then 2 * ((k : ℝ) + 1 / 2 - x) else 0) =
      ((n : ℝ) - a) * (n + a - 2 * x) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.1 hk; omega)]
    ring
  | succ m hm ih =>
    rw [sum_range_succ, ih, ite_eq_left hm]
    push_cast; ring

lemma sum_betPart {n : ℕ} {s : ℕ → ℝ} {Y C T : ℕ → ℕ} {m : ℕ} (h : T m ≤ n) :
    ∑ k ∈ range n, betPart n s Y C T k m =
      d s m * vF n T m * (vF n T m + 2 * ((T m : ℝ) - theta n s Y C T m)) := by
  have e : ∀ k, betPart n s Y C T k m =
      d s m * (if T m ≤ k then 2 * ((k : ℝ) + 1 / 2 - theta n s Y C T m) else 0) := by
    intro k
    unfold betPart
    split_ifs <;> ring
  simp_rw [e]
  rw [← mul_sum, sum_high h]
  unfold vF
  ring

/-! ### The recursion and the telescoping sum -/

/-- The products of the telescoping sum: `P_0 = (n - T_0) A` and `P_ℓ = s_ℓ v_ℓ b_{ℓ+1}`. -/
def prodP (n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then ((n : ℝ) - T0 n s Y) * A else s ℓ * vF n T ℓ * ((C ℓ : ℝ) - Y (ℓ + 1))

/-- **The recursion** for the numbers `v_ℓ`, multiplied by `d_ℓ v_ℓ`. -/
lemma telescope (hs : Stakes K s) (he : Eqs K n s A Y C T) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    d s ℓ * vF n T ℓ ^ 2 + d s ℓ * vF n T ℓ * ((T ℓ : ℝ) - zeta n s Y C T ℓ) =
      prodP n s A Y C T (ℓ - 1) - prodP n s A Y C T ℓ := by
  have hsig := (hs.sig_pos h1 h2).ne'
  have hb := he.eq1 ℓ h1 h2
  rcases h1.eq_or_lt with h | h
  · subst h
    have e1 := d_mul_zeta_one (n := n) (Y := Y) (C := C) (T := T) hs
    have hbA : bF A Y C 1 = A := by unfold bF; rw [ite_eq_left rfl]
    rw [hbA] at hb
    have hp0 : prodP n s A Y C T (1 - 1) = ((n : ℝ) - T0 n s Y) * A := rfl
    have hp1 : prodP n s A Y C T 1 = s 1 * vF n T 1 * ((C 1 : ℝ) - Y 2) := rfl
    rw [hp0, hp1]
    have hT0 : 2 * T0 n s Y = sig s 1 * Y 2 - d s 1 * n := by unfold T0; ring
    have hsig1 : sig s 1 = 1 + s 1 := by unfold sig; rw [Nat.sub_self, hs.zero]
    have hd1 : d s 1 = s 1 - 1 := by unfold d; rw [Nat.sub_self, hs.zero]
    have hT : (T 1 : ℝ) = n - vF n T 1 := by unfold vF; ring
    refine mul_left_cancel₀ hsig ?_
    linear_combination (-(sig s 1 * vF n T 1)) * e1 - ((n : ℝ) - T0 n s Y) * hb +
      s 1 * vF n T 1 * hT0 + vF n T 1 * (d s 1 * n + T0 n s Y) * hsig1 +
      vF n T 1 * T0 n s Y * hd1 + sig s 1 * d s 1 * vF n T 1 * hT
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    have e1 : d s (m + 2) * zeta n s Y C T (m + 2) =
        s (m + 2) * C (m + 2) - s (m + 1) * T (m + 1) := d_mul_zeta hs (by omega) h2
    have hb' := he.eq1 (m + 1) (by omega) (by omega)
    have hf : sig s (m + 2) * fF A Y C T (m + 2) =
        (s (m + 2) - s m) * (bF A Y C (m + 1) + vF n T (m + 1)) := he.eq2 (m + 1) (by omega) h2
    have hfF : fF A Y C T (m + 2) = bF A Y C (m + 1) + Y (m + 3) - T (m + 1) := rfl
    have hbF : bF A Y C (m + 2) = (C (m + 1) : ℝ) - Y (m + 2) := by
      unfold bF
      rw [ite_eq_right (by omega)]
      rfl
    have hp0 : prodP n s A Y C T (m + 2 - 1) =
        s (m + 1) * vF n T (m + 1) * ((C (m + 1) : ℝ) - Y (m + 2)) := rfl
    have hp1 : prodP n s A Y C T (m + 2) =
        s (m + 2) * vF n T (m + 2) * ((C (m + 2) : ℝ) - Y (m + 3)) := rfl
    rw [hp0, hp1, ← hbF]
    rw [hfF] at hf
    have hv : vF n T (m + 2) = (n : ℝ) - T (m + 2) := rfl
    have hv' : vF n T (m + 1) = (n : ℝ) - T (m + 1) := rfl
    refine mul_left_cancel₀ hsig ?_
    have h1s : sig s (m + 2) = s (m + 1) + s (m + 2) := rfl
    have h2s : sig s (m + 1) = s m + s (m + 1) := rfl
    have h1d : d s (m + 2) = s (m + 2) - s (m + 1) := rfl
    have h2d : d s (m + 1) = s (m + 1) - s m := rfl
    simp only [h1s, h1d, h2s, h2d, hv, hv'] at e1 hb hb' hf ⊢
    linear_combination (-((s (m + 1) + s (m + 2)) * ((n : ℝ) - T (m + 2)))) * e1 -
      (s (m + 1) * ((n : ℝ) - T (m + 1))) * hb - (s (m + 2) * ((n : ℝ) - T (m + 2))) * hf +
      (s (m + 2) * ((n : ℝ) - T (m + 2))) * hb'

/-- The telescoping sum. -/
lemma sum_dv (hs : Stakes K s) (ho : Order K n A Y C T) (he : Eqs K n s A Y C T) :
    ∑ m ∈ Icc 1 K, (d s m * vF n T m ^ 2 + d s m * vF n T m * ((T m : ℝ) - zeta n s Y C T m)) =
      ((n : ℝ) - T0 n s Y) * A := by
  have e : ∀ L, L ≤ K → ∑ m ∈ Icc 1 L,
      (d s m * vF n T m ^ 2 + d s m * vF n T m * ((T m : ℝ) - zeta n s Y C T m)) =
        prodP n s A Y C T 0 - prodP n s A Y C T L := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hL
      rw [sum_Icc_succ_top (by omega), ih (by omega), telescope hs he (by omega) hL,
        Nat.add_sub_cancel]
      ring
  have hK := hs.one_le
  have hp : prodP n s A Y C T K = 0 := by
    unfold prodP
    rw [ite_eq_right (by omega), ho.Y_last]; ring
  have hp0 : prodP n s A Y C T 0 = ((n : ℝ) - T0 n s Y) * A := rfl
  rw [e K le_rfl, hp, hp0, sub_zero]

/-- The sum of the contribution of the `m`th bet, split for the telescoping sum. -/
lemma split_theta (n : ℕ) (s : ℕ → ℝ) (Y C T : ℕ → ℕ) (m : ℕ) :
    d s m * vF n T m * (vF n T m + 2 * ((T m : ℝ) - theta n s Y C T m)) =
      (d s m * vF n T m ^ 2 + d s m * vF n T m * ((T m : ℝ) - zeta n s Y C T m)) +
        (-1) ^ (m + 1) * d s m * vF n T m * (T m - zeta n s Y C T m) := by
  unfold theta
  split_ifs with h
  · have e : (-1 : ℝ) ^ (m + 1) = 1 := Even.neg_one_pow (Nat.even_iff.2 (by omega))
    rw [e]; ring
  · have e : (-1 : ℝ) ^ (m + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [e]; ring

end ReplAux

/-- **Theorem on finitely many hands, dealt with replacement.** The strategies with the cut points
`A`, `Y`, `C`, `T` in the order `Order` form an equilibrium if and only if the equations and
inequalities `Cond` hold and `|T_0 - A| ≤ 1/2`. -/
theorem finite_repl {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T) :
    (game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) ↔
      Cond K n s A Y C T ∧ |T0 n s Y - A| ≤ 1 / 2 := by
  rw [HandGame.isEqW_pure_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ReplAux.necessary hs ho hF (fun k hk p => h1 k hk (toPlan1 K p))
      fun k hk p => neg_le_neg (h2 k hk (toPlan2 K p))
  · rintro ⟨hc, h0⟩
    exact ⟨fun k hk p => ReplAux.suff1 hs ho hF hc h0 hk p,
      fun k hk q => ReplAux.suff2 hs ho hF hc hk q⟩

/-- **The total with replacement.** If the equations and inequalities `Cond` hold, then the first
player's total over the `n²` deals is `A (n - A + T_0) + ∑_ℓ (-1)^{ℓ+1} d_ℓ v_ℓ (T_ℓ - ζ_ℓ)`. -/
theorem finite_total {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T) :
    TotalStatement K n s A Y C T := by
  intro hc
  have he := ReplAux.Eqs.of_cond hc
  have hK := hs.one_le
  have hAT := ReplAux.A_lt_T hK ho
  have hTn := ReplAux.T_lt_n ho le_rfl hK
  have e1 : ∀ k ∈ range n, (game K s).tot1 wR n (pureS (strat2F K Y C T)) (strat1F K A Y C T k) k =
      (2 * ((k : ℝ) + 1 / 2) - n) +
        (if k < A then 2 * (T0 n s Y - ((k : ℝ) + 1 / 2)) else 0) +
        ∑ m ∈ Icc 1 K, ReplAux.betPart n s Y C T k m :=
    fun k hk => ReplAux.value1 hs ho hF he (mem_range.1 hk)
  have e2 : ∀ m ∈ Icc 1 K, ∑ k ∈ range n, ReplAux.betPart n s Y C T k m =
      (d s m * vF n T m ^ 2 + d s m * vF n T m * ((T m : ℝ) - zeta n s Y C T m)) +
        (-1) ^ (m + 1) * d s m * vF n T m * (T m - zeta n s Y C T m) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [ReplAux.sum_betPart (ReplAux.T_lt_n ho hm.1 hm.2).le, ReplAux.split_theta]
  rw [HandGame.payW_pure1, sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ReplAux.sum_z,
    ReplAux.sum_low (by omega), sum_comm, sum_congr rfl e2, sum_add_distrib,
    ReplAux.sum_dv hs ho he]
  unfold totalR
  ring

/-- **The total with replacement at an equilibrium**: the third part of `FiniteStatement`. -/
theorem finite_repl_total {K n : ℕ} {s : ℕ → ℝ} {A : ℕ} {Y C T : ℕ → ℕ} (hs : Stakes K s)
    (ho : Order K n A Y C T) (hF : FiniteFormulas K n s A Y C T) :
    (game K s).IsEqW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) →
      (game K s).payW wR n (pureS (strat1F K A Y C T)) (pureS (strat2F K Y C T)) =
        totalR K n s A Y C T :=
  fun h => finite_total hs ho hF ((finite_repl hs ho hF).1 h).1

/-- The conditions can be satisfied, also where the cut points are not `n` times those of the
continuous game: the stakes `1, 2, 4` and `35` hands, with `T_0 - A = ζ_1 - T_1 = 1/2`. -/
lemma ReplAux.satisfiable : ∃ (s : ℕ → ℝ) (Y C T : ℕ → ℕ), Stakes 2 s ∧ Order 2 35 3 Y C T ∧
    Cond 2 35 s 3 Y C T ∧ |T0 35 s Y - (3 : ℕ)| ≤ 1 / 2 := by
  refine ⟨fun ℓ => 2 ^ ℓ, fun ℓ => if ℓ = 2 then 14 else 29, fun ℓ => if ℓ = 1 then 15 else 29,
    fun ℓ => if ℓ = 1 then 26 else if ℓ = 2 then 32 else 35, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun ℓ _ => ?_⟩
    have : (0 : ℝ) < 2 ^ ℓ := by positivity
    simp only [pow_succ]
    linarith
  · refine ⟨by simp, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, by simp, fun ℓ h1 h2 => ?_, by simp,
      by simp⟩ <;> interval_cases ℓ <;> simp
  · refine ⟨fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
    · interval_cases ℓ <;> norm_num [sig, d, bF, vF]
    · interval_cases ℓ
      norm_num [sig, bF, vF, fF]
    · interval_cases ℓ <;> norm_num [zeta, TR, T0, sig, d, abs_le]
  · norm_num [T0, sig, d, abs_le]

end VNOpen.Raise
