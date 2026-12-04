import KuhnLean.VNOpen.AllOptB

/-!
# All optimal strategies with raises, part C: supports, gains and best replies

The third part of the proof of the theorem on all optimal strategies (label `oq:thm:allopt`); see
`AllOptA.lean` for the notation.

* `allowed_of_pre`, `pre_of_allowed`: the part `Pre` of the conditions says that almost every hand
  uses allowed plans only.
* `gn1`, `gn2`, `explicit1`, `explicit2`: the two players, from `GainFormulas` and `WeightFormulas`.
* `payC_le1`, `payC_le2`: a strategy that uses best plans with almost every hand is a best reply.
* `best_of_ae`: the consequences `Best` of "the strategy of the theorem on raises is a best reply".
-/

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen.Raise.AllOptAux

variable {K r : ℕ} {s : ℕ → ℝ}

/-! ## Supports and weights -/

section support

variable {Pl : Type*} [Fintype Pl]

lemma sum_ite_zero_iff {w : Pl → ℝ} (h0 : ∀ p, 0 ≤ w p) (R : Pl → Prop) [DecidablePred R] :
    (∑ p, if R p then w p else 0) = 0 ↔ ∀ p, w p ≠ 0 → ¬R p := by
  rw [sum_eq_zero_iff_of_nonneg fun p _ => by split_ifs <;> [exact h0 p; exact le_rfl]]
  constructor
  · intro h p hp hR
    have := h p (mem_univ p)
    rw [ite_eq_left hR] at this
    exact hp this
  · intro h p _
    by_cases hR : R p
    · rw [ite_eq_left hR]
      by_contra hp
      exact h p hp hR
    · rw [ite_eq_right hR]

lemma sum_ite_one_iff {w : Pl → ℝ} (h0 : ∀ p, 0 ≤ w p) (h1 : ∑ p, w p = 1) (R : Pl → Prop)
    [DecidablePred R] : (∑ p, if R p then w p else 0) = 1 ↔ ∀ p, w p ≠ 0 → R p := by
  have h2 : (∑ p, if R p then w p else 0) + (∑ p, if ¬R p then w p else 0) = 1 := by
    rw [← sum_add_distrib, ← h1]
    refine sum_congr rfl fun p _ => ?_
    by_cases hR : R p <;> simp [hR]
  have h3 := sum_ite_zero_iff h0 fun p => ¬R p
  simp only [not_not] at h3
  rw [← h3]
  constructor <;> intro h <;> linarith

/-- The probability of making the `ℓ`th bet, for plans of any kind: `π p` is the bet at which the
plan `p` stops, and whether by a call. -/
def betW (π : Pl → ℕ × Bool) (ζ : ℝ → Pl → ℝ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ p, if ℓ < (π p).1 then ζ x p else 0

/-- The probability of reaching and calling the `ℓ`th bet. -/
def callW (π : Pl → ℕ × Bool) (ζ : ℝ → Pl → ℝ) (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ p, if (π p).1 = ℓ ∧ (π p).2 = true then ζ x p else 0

variable {π : Pl → ℕ × Bool} {ζ : ℝ → Pl → ℝ}

lemma unit01_sum (hζ : IsStrat ζ) (R : Pl → Prop) [DecidablePred R] :
    Unit01 fun x => ∑ p, if R p then ζ x p else 0 := by
  refine ⟨Finset.measurable_sum _ fun p _ => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hR : R p
    · simpa [hR] using hζ.1 p
    · simp [hR]
  · exact sum_nonneg fun p _ => by split_ifs <;> [exact (hζ.2 x).1 p; exact le_rfl]
  · rw [← (hζ.2 x).2]
    exact sum_le_sum fun p _ => by split_ifs <;> [exact le_rfl; exact (hζ.2 x).1 p]

lemma wt (hζ : IsStrat ζ) (hπ : ∀ p, (π p).1 ≤ K + 1) : Wt K (betW π ζ) (callW π ζ) := by
  refine ⟨fun ℓ => unit01_sum hζ _, fun ℓ => unit01_sum hζ _, fun ℓ x => ?_, fun x => ?_⟩
  · unfold betW callW
    rw [← sum_add_distrib, ← (hζ.2 x).2]
    refine sum_le_sum fun p _ => ?_
    have := (hζ.2 x).1 p
    by_cases h1 : (π p).1 = ℓ ∧ (π p).2 = true
    · rw [ite_eq_left h1, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right h1]
      split_ifs <;> linarith
  · unfold betW
    refine sum_eq_zero fun p _ => ?_
    rw [ite_eq_right (by have := hπ p; omega)]

/-- The conditions on single hands say that almost every hand uses allowed plans only. -/
lemma allowed_of_pre (hr : r < 2) (hζ : IsStrat ζ)
    (hp : Pre K (1 - r) s (betW π ζ) (callW π ζ)) :
    ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, ζ x p ≠ 0 → Allowed K r s x (π p).1 (π p).2 := by
  have hbet : ∀ x ℓ, betW π ζ ℓ x = 1 → ∀ p, ζ x p ≠ 0 → ℓ < (π p).1 := fun x ℓ h =>
    (sum_ite_one_iff (hζ.2 x).1 (hζ.2 x).2 _).1 h
  have hcall : ∀ x ℓ, callW π ζ ℓ x = 1 → ∀ p, ζ x p ≠ 0 → (π p).1 = ℓ ∧ (π p).2 = true :=
    fun x ℓ h => (sum_ite_one_iff (hζ.2 x).1 (hζ.2 x).2 _).1 h
  have hno : ∀ x ℓ, callW π ζ ℓ x = 0 → ∀ p, ζ x p ≠ 0 → ¬((π p).1 = ℓ ∧ (π p).2 = true) :=
    fun x ℓ h => (sum_ite_zero_iff (hζ.2 x).1 _).1 h
  have h1 : ∀ᵐ x : ℝ, r = 0 → 0 < x → x < t s K 0 → betW π ζ 1 x = 1 := by
    by_cases h0 : r = 0
    · filter_upwards [hp.low (by omega)] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h h0
  have h2 : ∀ᵐ x : ℝ, ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → t s K (ℓ + 1) < x → x < 1 →
      betW π ζ (ℓ + 1) x = 1 := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : ℓ ≤ K ∧ ℓ % 2 = r
    · rcases Nat.eq_zero_or_pos ℓ with rfl | h0
      · filter_upwards [hp.high (by omega)] with x hx _ _ using hx
      · filter_upwards [hp.bets ℓ h0 hℓ.1 (by omega)] with x hx _ _ using hx
    · exact ae_of_all _ fun x h h' => absurd ⟨h, h'⟩ hℓ
  have h3 : ∀ᵐ x : ℝ, ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → t s K ℓ < x → x < t s K (ℓ + 1) →
      callW π ζ ℓ x = 1 := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : ℓ ≤ K ∧ ℓ % 2 = r
    · rcases Nat.eq_zero_or_pos ℓ with rfl | h0
      · filter_upwards [hp.mid (by omega)] with x hx _ _ using hx
      · filter_upwards [hp.calls ℓ h0 hℓ.1 (by omega)] with x hx _ _ using hx
    · exact ae_of_all _ fun x h h' => absurd ⟨h, h'⟩ hℓ
  have h4 : ∀ᵐ x : ℝ, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → 0 < x → x < t s K (ℓ - 1) →
      callW π ζ ℓ x = 0 := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : 1 ≤ ℓ ∧ ℓ ≤ K ∧ ℓ % 2 = r
    · filter_upwards [hp.no_call ℓ hℓ.1 hℓ.2.1 (by omega)] with x hx _ _ _ using hx
    · exact ae_of_all _ fun x h h' h'' => absurd ⟨h, h', h''⟩ hℓ
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4 hx hx1 p hp0
  refine ⟨fun h0 hx0 => ?_, fun ℓ hℓ hℓr h => ?_, fun ℓ hℓ hℓr h h' => ?_,
    fun ℓ hℓ1 hℓ hℓr h => ?_⟩
  · have := hbet x 1 (e1 h0 hx hx0) p hp0
    omega
  · exact hbet x (ℓ + 1) (e2 ℓ hℓ hℓr h hx1) p hp0
  · exact hcall x ℓ (e3 ℓ hℓ hℓr h h') p hp0
  · exact hno x ℓ (e4 ℓ hℓ1 hℓ hℓr hx h) p hp0

lemma pre_of_allowed (hs : Stakes K s) (hr : r < 2) (hζ : IsStrat ζ) (hπ : ∀ p, (π p).1 % 2 = r)
    (h : ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, ζ x p ≠ 0 → Allowed K r s x (π p).1 (π p).2) :
    Pre K (1 - r) s (betW π ζ) (callW π ζ) := by
  have hbet : ∀ x ℓ, (∀ p, ζ x p ≠ 0 → ℓ < (π p).1) → betW π ζ ℓ x = 1 := fun x ℓ h =>
    (sum_ite_one_iff (hζ.2 x).1 (hζ.2 x).2 _).2 h
  have hcall : ∀ x ℓ, (∀ p, ζ x p ≠ 0 → (π p).1 = ℓ ∧ (π p).2 = true) → callW π ζ ℓ x = 1 :=
    fun x ℓ h => (sum_ite_one_iff (hζ.2 x).1 (hζ.2 x).2 _).2 h
  have hno : ∀ x ℓ, (∀ p, ζ x p ≠ 0 → ¬((π p).1 = ℓ ∧ (π p).2 = true)) → callW π ζ ℓ x = 0 :=
    fun x ℓ h => (sum_ite_zero_iff (hζ.2 x).1 _).2 h
  have h0 := t_pos hs (ℓ := 0) (by omega)
  have hK := hs.one_le
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun ℓ h1 h2 h3 => ?_, fun ℓ h1 h2 h3 => ?_,
    fun ℓ h1 h2 h3 => ?_⟩
  · filter_upwards [h] with x hx ha hb
    refine hbet x 1 fun p hp => ?_
    have := (hx ha (hb.trans (t_lt_one hs (by omega))) p hp).start (by omega) hb
    have := hπ p
    omega
  · filter_upwards [h] with x hx ha hb
    refine hbet x 1 fun p hp => ?_
    exact (hx ((t_pos hs (by omega)).trans ha) hb p hp).bets 0 (by omega) (by omega) ha
  · filter_upwards [h] with x hx ha hb
    refine hcall x 0 fun p hp => ?_
    exact (hx (h0.trans ha) (hb.trans (t_lt_one hs (by omega))) p hp).calls 0 (by omega) (by omega)
      ha hb
  · filter_upwards [h] with x hx ha hb
    refine hbet x (ℓ + 1) fun p hp => ?_
    exact (hx ((t_pos hs (by omega)).trans ha) hb p hp).bets ℓ h2 (by omega) ha
  · filter_upwards [h] with x hx ha hb
    refine hcall x ℓ fun p hp => ?_
    exact (hx ((t_pos hs (by omega)).trans ha) (hb.trans_le (t_le_one hs (by omega))) p hp).calls ℓ
      h2 (by omega) ha hb
  · filter_upwards [h] with x hx ha hb
    refine hno x ℓ fun p hp => ?_
    exact (hx ha (hb.trans_le (t_le_one hs (by omega))) p hp).no_call ℓ h1 h2 (by omega) hb

end support

/-! ## The gains of the two players -/

section gains

variable {f f' f'' : ℝ → ℝ} {x : ℝ}

lemma int_sg (h : Unit01 f) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ z in (0 : ℝ)..1, f z * sg x z = 2 * P f x - P f 1 := by
  rw [HandGame.integral_mul_sg' h.meas h.abs_le ⟨hx, hx1⟩, h.integral_eq, h.integral_eq, P_zero]
  ring

lemma ii_sg (h : Unit01 f) (x : ℝ) : IntervalIntegrable (fun z => f z * sg x z) volume 0 1 :=
  HandGame.intervalIntegrable_mul_sg h.meas h.abs_le x 0 1

lemma int_call (h : Unit01 f) (hx : 0 ≤ x) (hx1 : x ≤ 1) (A B : ℝ) :
    ∫ z in (0 : ℝ)..1, f z * (A * sg x z + B) = A * (2 * P f x - P f 1) + B * P f 1 := by
  have e : ∀ z, f z * (A * sg x z + B) = A * (f z * sg x z) + B * f z := fun z => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((ii_sg h x).const_mul A) ((h.ii 0 1).const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_sg h hx hx1,
    h.integral_eq, P_zero, sub_zero]

lemma int_bet (h : Unit01 f) (h' : Unit01 f') (h'' : Unit01 f'') (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (A B C D : ℝ) :
    ∫ z in (0 : ℝ)..1, ((f z - f' z - f'' z) * A + f' z * (B * sg x z + C) - f'' z * D) =
      A * P f 1 + (C - A) * P f' 1 + B * (2 * P f' x - P f' 1) - (A + D) * P f'' 1 := by
  have e : ∀ z, (f z - f' z - f'' z) * A + f' z * (B * sg x z + C) - f'' z * D =
      (A * f z + (C - A) * f' z) + (B * (f' z * sg x z) + (-(A + D)) * f'' z) := fun z => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_sg h' hx hx1,
    h.integral_eq, h'.integral_eq, h''.integral_eq, P_zero, P_zero, P_zero]
  · ring
  · exact (ii_sg h' x).const_mul B
  · exact (h''.ii 0 1).const_mul _
  · exact (h.ii 0 1).const_mul A
  · exact (h'.ii 0 1).const_mul _
  · exact ((h.ii 0 1).const_mul A).add ((h'.ii 0 1).const_mul _)
  · exact ((ii_sg h' x).const_mul B).add ((h''.ii 0 1).const_mul _)

lemma unit01_one : Unit01 fun _ => (1 : ℝ) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

lemma P_const_one (x : ℝ) : P (fun _ => (1 : ℝ)) x = x := by unfold P; simp

/-- The plans of the players. -/
def π1 (K : ℕ) (p : Plan1 K) : ℕ × Bool := (p.1.1.val, p.1.2)

def π2 (K : ℕ) (q : Plan2 K) : ℕ × Bool := (q.1.1.val, q.1.2)

lemma bet1_eq (ξ : ℝ → Plan1 K → ℝ) : bet1 ξ = betW (π1 K) ξ := rfl

lemma call1_eq (ξ : ℝ → Plan1 K → ℝ) : call1 ξ = callW (π1 K) ξ := rfl

lemma bet2_eq (η : ℝ → Plan2 K → ℝ) : bet2 η = betW (π2 K) η := rfl

lemma call2_eq (η : ℝ → Plan2 K → ℝ) : call2 η = callW (π2 K) η := rfl

lemma legal1 (p : Plan1 K) : Legal K 0 (π1 K p).1 (π1 K p).2 :=
  ⟨by have := p.1.1.isLt; simp only [π1]; omega, Nat.even_iff.1 p.2.1, p.2.2⟩

lemma legal2 (q : Plan2 K) : Legal K 1 (π2 K q).1 (π2 K q).2 :=
  ⟨by have := q.1.1.isLt; simp only [π2]; omega, Nat.odd_iff.1 q.2, fun h => by
    have := Nat.odd_iff.1 q.2
    simp only [π2] at h
    omega⟩

lemma toPlan1_of_legal {j : ℕ} {e : Bool} (h : Legal K 0 j e) :
    π1 K (toPlan1 K (j, e)) = (j, e) := by
  unfold toPlan1 π1
  rw [dite_eq_left ⟨by have := h.1; simp only; omega, Nat.even_iff.2 h.2.1, h.2.2⟩]

lemma toPlan2_of_legal {j : ℕ} {e : Bool} (h : Legal K 1 j e) :
    π2 K (toPlan2 K (j, e)) = (j, e) := by
  unfold toPlan2 π2
  rw [dite_eq_left ⟨by have := h.1; simp only; omega, Nat.odd_iff.2 h.2.1⟩]

lemma toPlan1_π1 (p : Plan1 K) : toPlan1 K (π1 K p) = p := by
  have h := toPlan1_of_legal (legal1 p)
  simp only [Prod.mk.eta] at h
  unfold π1 at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Subtype.ext (Prod.ext (Fin.ext h1) h2)

lemma toPlan2_π2 (q : Plan2 K) : toPlan2 K (π2 K q) = q := by
  have h := toPlan2_of_legal (legal2 q)
  simp only [Prod.mk.eta] at h
  unfold π2 at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Subtype.ext (Prod.ext (Fin.ext h1) h2)

/-- The gains of the first player against `η`; the plan `(0, false)` is given the gain
`2 β_1 - 1`. -/
def G1 (K : ℕ) (s : ℕ → ℝ) (η : ℝ → Plan2 K → ℝ) (j : ℕ) (e : Bool) (x : ℝ) : ℝ :=
  if j = 0 ∧ e = false then 2 * β s K 1 - 1 else (game K s).gain1 η (toPlan1 K (j, e)) x

/-- The gains of the second player against `ξ`. -/
def G2 (K : ℕ) (s : ℕ → ℝ) (ξ : ℝ → Plan1 K → ℝ) (j : ℕ) (e : Bool) (z : ℝ) : ℝ :=
  -(game K s).gain2 ξ (toPlan2 K (j, e)) z

lemma G1_plan (η : ℝ → Plan2 K → ℝ) (p : Plan1 K) (x : ℝ) :
    G1 K s η (π1 K p).1 (π1 K p).2 x = (game K s).gain1 η p x := by
  unfold G1
  rw [ite_eq_right, Prod.mk.eta, toPlan1_π1]
  rintro ⟨h1, h2⟩
  have := (legal1 p).2.2 h1
  rw [h2] at this
  exact Bool.false_ne_true this

lemma G2_plan (ξ : ℝ → Plan1 K → ℝ) (q : Plan2 K) (z : ℝ) :
    G2 K s ξ (π2 K q).1 (π2 K q).2 z = -(game K s).gain2 ξ q z := by
  unfold G2
  rw [Prod.mk.eta, toPlan2_π2]

lemma G1_of_pos (η : ℝ → Plan2 K → ℝ) {j : ℕ} (h : 1 ≤ j) (e : Bool) (x : ℝ) :
    G1 K s η j e x = (game K s).gain1 η (toPlan1 K (j, e)) x := by
  unfold G1
  rw [ite_eq_right (by omega)]

lemma wt1 {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) : Wt K (bet1 ξ) (call1 ξ) :=
  wt (π := π1 K) hξ fun p => (legal1 p).1

lemma wt2 {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) : Wt K (bet2 η) (call2 η) :=
  wt (π := π2 K) hη fun q => (legal2 q).1

lemma gn1 (hs : Stakes K s) (hG : GainFormulas K s) {η : ℝ → Plan2 K → ℝ} (hη : IsStrat η) :
    Gn K 0 s (bet2 η) (call2 η) (G1 K s η) := by
  have hw := wt2 hη
  refine ⟨fun _ x hx hx1 => ?_, fun ℓ h1 h2 h3 x hx hx1 => ?_, fun ℓ h2 h3 x hx hx1 => ?_,
    fun h x => ?_⟩
  · have e1 : G1 K s η 0 true x = (game K s).gain1 η (toPlan1 K (0, true)) x := by simp [G1]
    have e2 : G1 K s η 0 false x = 2 * β s K 1 - 1 := by simp [G1]
    rw [e1, e2, hG.check η hη x ⟨hx, hx1⟩, hs.zero, t_zero]
    ring
  · rw [G1_of_pos η h1, G1_of_pos η h1,
      hG.callD1 η hη x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.even_iff.2 h3), int_call (hw.ub ℓ) hx hx1]
  · rcases Nat.eq_zero_or_pos ℓ with rfl | h1
    · have e2 : G1 K s η 0 false x = 2 * β s K 1 - 1 := by simp [G1]
      have e3 : ∀ z, (1 - call2 η 1 z - bet2 η 2 z) * s 0 + call2 η 1 z * (s 1 * sg x z) -
          bet2 η 2 z * s 1 = ((fun _ => (1 : ℝ)) z - call2 η 1 z - bet2 η 2 z) * s 0 +
            call2 η 1 z * (s 1 * sg x z + 0) - bet2 η 2 z * s 1 := fun z => by ring
      rw [G1_of_pos η (by omega), e2, ite_eq_left rfl, zero_add, hG.first η hη x ⟨hx, hx1⟩]
      simp_rw [e3]
      rw [int_bet unit01_one (hw.uk 1) (hw.ub 2) hx hx1, P_const_one, V_zero, hs.zero]
      simp only [zero_add]
      have e4 := sig_succ s 0
      rw [zero_add, hs.zero] at e4
      rw [e4]
      ring
    · rw [G1_of_pos η (by omega), G1_of_pos η h1,
        hG.betD1 η hη x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.even_iff.2 h3),
        int_bet (hw.ub ℓ) (hw.uk (ℓ + 1)) (hw.ub (ℓ + 2)) hx hx1, ite_eq_right (by omega), sig_succ]
      unfold sig
      ring
  · rw [G1_of_pos η (by omega), G1_of_pos η (by omega)]
    exact hG.last1 η x (Nat.even_iff.2 h)

lemma gn2 (hG : GainFormulas K s) {ξ : ℝ → Plan1 K → ℝ} (hξ : IsStrat ξ) :
    Gn K 1 s (bet1 ξ) (call1 ξ) (G2 K s ξ) := by
  have hw := wt1 hξ
  refine ⟨fun h => by omega, fun ℓ h1 h2 h3 x hx hx1 => ?_, fun ℓ h2 h3 x hx hx1 => ?_,
    fun h x => ?_⟩
  · have e := hG.callD2 ξ hξ x ⟨hx, hx1⟩ ℓ h1 h2 (Nat.odd_iff.2 h3)
    rw [int_call (hw.ub ℓ) hx hx1] at e
    unfold G2
    linarith
  · have e := hG.betD2 ξ hξ x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.odd_iff.2 h3)
    rw [int_bet (hw.ub ℓ) (hw.uk (ℓ + 1)) (hw.ub (ℓ + 2)) hx hx1] at e
    rw [ite_eq_right (by omega), sig_succ]
    unfold G2 sig
    linarith
  · unfold G2
    rw [hG.last2 ξ x (Nat.odd_iff.2 h)]

lemma explicit1 (hW : WeightFormulas K s) :
    Explicit K 1 s (bet1 (pureS (strat1C s K))) (call1 (pureS (strat1C s K))) where
  first _ x hx hx1 := hW.bet_first x ⟨hx, hx1⟩
  check _ x hx hx1 := hW.check x ⟨hx, hx1⟩
  bet ℓ h1 h2 h3 x hx hx1 := hW.bet1 x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.odd_iff.2 h3)
  call ℓ h1 h2 h3 x hx hx1 := hW.call1 x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.even_iff.2 (by omega))

lemma explicit2 (hW : WeightFormulas K s) :
    Explicit K 0 s (bet2 (pureS (strat2C s K))) (call2 (pureS (strat2C s K))) where
  first h := by omega
  check h := by omega
  bet ℓ h1 h2 h3 x hx hx1 := hW.bet2 x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.even_iff.2 h3)
  call ℓ h1 h2 h3 x hx hx1 := hW.call2 x ⟨hx, hx1⟩ ℓ (by omega) h2 (Nat.odd_iff.2 (by omega))

end gains

/-! ## Best replies -/

section replies

/-- A probability vector supported on the maximisers of `f` gives `∑ p f ≥` every other average. -/
lemma avg_le {Pl : Type*} [Fintype Pl] {a b f : Pl → ℝ} (ha : (∀ p, 0 ≤ a p) ∧ ∑ p, a p = 1)
    (hb : (∀ p, 0 ≤ b p) ∧ ∑ p, b p = 1) (h : ∀ p, b p ≠ 0 → ∀ p', f p' ≤ f p) :
    ∑ p, a p * f p ≤ ∑ p, b p * f p := by
  have e : ∑ p, a p * f p = ∑ p, b p * ∑ p', a p' * f p' := by
    rw [← sum_mul, hb.2, one_mul]
  rw [e]
  refine sum_le_sum fun p _ => ?_
  by_cases h0 : b p = 0
  · rw [h0]; simp
  · refine mul_le_mul_of_nonneg_left ?_ (hb.1 p)
    calc ∑ p', a p' * f p' ≤ ∑ p', a p' * f p :=
          sum_le_sum fun p' _ => mul_le_mul_of_nonneg_left (h p h0 p') (ha.1 p')
      _ = f p := by rw [← sum_mul, ha.2, one_mul]

variable {Pl Ql : Type*} [Fintype Pl] [Fintype Ql] (Γ : HandGame Pl Ql)

/-- A strategy of the first player that uses best plans with almost every hand is a best reply. -/
lemma payC_le1 {ξ ξ' : ℝ → Pl → ℝ} {η : ℝ → Ql → ℝ} (hξ : IsStrat ξ) (hξ' : IsStrat ξ')
    (hη : IsStrat η)
    (h : ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ p, ξ x p ≠ 0 → ∀ p', Γ.gain1 η p' x ≤ Γ.gain1 η p x) :
    Γ.payC ξ' η ≤ Γ.payC ξ η := by
  rw [HandGame.payC_eq1 Γ hη, HandGame.payC_eq1 Γ hη, integral01, integral01]
  refine setIntegral_mono_on_ae ?_ ?_ measurableSet_Ioc ?_
  · exact integrable_finsetSum _ fun p _ => HandGame.integrable_mul_gain1 Γ hξ' hη p p
  · exact integrable_finsetSum _ fun p _ => HandGame.integrable_mul_gain1 Γ hξ hη p p
  · have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h, hne] with x hx hx1 hxI
    exact avg_le (hξ'.2 x) (hξ.2 x) fun p hp p' => hx hxI.1 (lt_of_le_of_ne hxI.2 hx1) p hp p'

/-- A strategy of the second player that uses best plans with almost every hand is a best reply. -/
lemma payC_le2 {ξ : ℝ → Pl → ℝ} {η η' : ℝ → Ql → ℝ} (hξ : IsStrat ξ) (hη : IsStrat η)
    (hη' : IsStrat η')
    (h : ∀ᵐ z : ℝ, 0 < z → z < 1 → ∀ q, η z q ≠ 0 → ∀ q', Γ.gain2 ξ q z ≤ Γ.gain2 ξ q' z) :
    Γ.payC ξ η ≤ Γ.payC ξ η' := by
  rw [HandGame.payC_eq2 Γ hξ hη, HandGame.payC_eq2 Γ hξ hη', integral01, integral01]
  refine setIntegral_mono_on_ae ?_ ?_ measurableSet_Ioc ?_
  · exact integrable_finsetSum _ fun q _ => HandGame.integrable_mul_gain2 Γ hξ hη q q
  · exact integrable_finsetSum _ fun q _ => HandGame.integrable_mul_gain2 Γ hξ hη' q q
  · have hne : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h, hne] with z hz hz1 hzI
    have := avg_le (f := fun q => -Γ.gain2 ξ q z) (hη'.2 z) (hη.2 z)
      fun q hq q' => neg_le_neg (hz hzI.1 (lt_of_le_of_ne hzI.2 hz1) q hq q')
    simp only [mul_neg, sum_neg_distrib] at this
    linarith

/-- An inequality between continuous functions that holds almost everywhere in an interval. -/
lemma le_of_ae {f g : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (h : ∀ᵐ x : ℝ, u < x → x < v → f x ≤ g x) {x : ℝ} (hx : u ≤ x) (hx1 : x ≤ v) : f x ≤ g x := by
  have hsub : Set.Icc u v ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hu hv
  have e : Set.EqOn (fun x => max (f x) (g x)) g (Set.Icc u v) := by
    refine Measure.eqOn_Icc_of_ae_eq volume huv.ne ?_ ((hf.sup hg).mono hsub) (hg.mono hsub)
    have hne : ∀ᵐ x : ℝ, x ≠ u := by simp [ae_iff]
    have hne' : ∀ᵐ x : ℝ, x ≠ v := by simp [ae_iff]
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [h, hne, hne'] with x hx h1 h2 hxI
    exact max_eq_right (hx (lt_of_le_of_ne hxI.1 (Ne.symm h1)) (lt_of_le_of_ne hxI.2 h2))
  have := e ⟨hx, hx1⟩
  simp only at this
  rw [← this]
  exact le_max_left _ _

end replies

/-- What it means for the other player's gains that the strategy of the theorem on raises is a best
reply. The player uses the plan `(J x, E x)` with the hand `x`, and `b`, `k` are the weights of this
strategy. -/
lemma best_of_ae {b k : ℕ → ℝ → ℝ} {G : ℕ → Bool → ℝ → ℝ} {J : ℝ → ℕ} {E : ℝ → Bool}
    (hs : Stakes K s) (hr : r < 2) (he : Explicit K (1 - r) s b k)
    (hbJ : ∀ ℓ x, b ℓ x = if ℓ < J x then 1 else 0)
    (hkJ : ∀ ℓ x, k ℓ x = if J x = ℓ ∧ E x = true then 1 else 0)
    (hJ : ∀ x, J x ≤ K + 1 ∧ J x % 2 = r)
    (hcont : ∀ j e, Legal K r j e → ContinuousOn (G j e) (Set.Icc 0 1))
    (hlast : (K + 1) % 2 = r → ∀ x, G (K + 1) true x = G (K + 1) false x)
    (hbest : ∀ᵐ x : ℝ, 0 < x → x < 1 → ∀ j e, Legal K r j e → G j e x ≤ G (J x) (E x) x) :
    Best K r s G := by
  have hK := hs.one_le
  have hb1 : ∀ ℓ x, b ℓ x = 1 → ℓ < J x := fun ℓ x h => by
    rw [hbJ] at h; by_contra h0; rw [ite_eq_right h0] at h; exact zero_ne_one h
  have hb0 : ∀ ℓ x, b ℓ x = 0 → J x ≤ ℓ := fun ℓ x h => by
    rw [hbJ] at h; by_contra h0; rw [ite_eq_left (by omega)] at h; exact one_ne_zero h
  have hk1 : ∀ ℓ x, k ℓ x = 1 → J x = ℓ ∧ E x = true := fun ℓ x h => by
    rw [hkJ] at h; by_contra h0; rw [ite_eq_right h0] at h; exact zero_ne_one h
  have hk0 : ∀ ℓ x, k ℓ x = 0 → J x = ℓ → E x = false := fun ℓ x h hj => by
    rw [hkJ] at h
    by_contra h0
    rw [ite_eq_left ⟨hj, by simpa using h0⟩] at h
    exact one_ne_zero h
  -- the folding hands
  have hfold : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, t s K (ℓ - 1) < x → x < y s K (ℓ + 1) →
      J x = ℓ ∧ E x = false := by
    intro ℓ h1 h2 h3 x hx hx1
    have h4 := y_le_c hs h1 h2
    have h5 := c_lt_t hs h1 h2
    have h6 := t_step hs h2
    have h7 := t_le_one hs (ℓ := ℓ + 1) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    have hge : ℓ ≤ J x := by
      rcases h1.lt_or_eq with h | rfl
      · have : b (ℓ - 1) x = 1 := by
          rcases (show ℓ = 2 ∨ 3 ≤ ℓ by omega) with rfl | h'
          · exact (he.first (by omega) x (by linarith) (by linarith)).trans
              (ite_eq_left (Or.inr hx.le))
          · exact (he.bet (ℓ - 1) (by omega) (by omega) (by omega) x (by linarith)
              (by linarith)).trans (ite_eq_left (Or.inr hx.le))
        have := hb1 _ _ this
        omega
      · have := hJ x
        omega
    have hle : J x ≤ ℓ + 1 := by
      rcases h2.lt_or_eq with h | rfl
      · refine hb0 _ _ ((he.bet (ℓ + 1) (by omega) (by omega) (by omega) x (by linarith)
          (by linarith)).trans (ite_eq_right ?_))
        rintro (h' | h')
        · linarith [h'.1]
        · linarith
      · exact (hJ x).1
    have hj : J x = ℓ := by
      have := hJ x
      omega
    refine ⟨hj, hk0 ℓ x ((he.call ℓ h1 h2 (by omega) x (by linarith) (by linarith)).trans
      (ite_eq_right ?_)) hj⟩
    intro h'
    linarith [h'.1]
  -- the calling hands
  have hcall : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, c s K ℓ < x → x < t s K (ℓ + 1) →
      J x = ℓ ∧ E x = true := by
    intro ℓ h1 h2 h3 x hx hx1
    have h4 := t_lt_c' hs h1 h2
    have h7 := t_le_one hs (ℓ := ℓ + 1) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    exact hk1 ℓ x ((he.call ℓ h1 h2 (by omega) x (by linarith) (by linarith)).trans
      (ite_eq_left ⟨hx.le, hx1⟩))
  have hcall0 : r = 0 → ∀ x, t s K 0 < x → x < t s K 1 → J x = 0 ∧ E x = true := by
    intro h0 x hx hx1
    have h7 := t_le_one hs (ℓ := 1) (by omega)
    have h8 := t_pos hs (ℓ := 0) (by omega)
    refine hk1 0 x ((he.check (by omega) x (by linarith) (by linarith)).trans (ite_eq_left ?_))
    rw [t_zero] at hx
    exact ⟨hx.le, hx1⟩
  -- the plan `(ℓ + 2, E x)` gains as much as the plan `(ℓ + 2, false)`
  have hE : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, 0 ≤ x → x < 1 → x < t s K (ℓ + 1) ∨ ℓ + 1 = K →
      J x = ℓ + 2 → G (J x) (E x) x = G (ℓ + 2) false x := by
    intro ℓ h2 h3 x hx hx1 hx2 hj
    rw [hj]
    rcases (show ℓ + 2 ≤ K ∨ ℓ + 1 = K by omega) with h | h
    · have h9 : x < t s K (ℓ + 1) := hx2.resolve_right (by omega)
      have h4 := t_lt_c' hs (ℓ := ℓ + 2) (by omega) h
      rw [show ℓ + 2 - 1 = ℓ + 1 by omega] at h4
      rw [hk0 (ℓ + 2) x ((he.call (ℓ + 2) (by omega) h (by omega) x hx hx1).trans
        (ite_eq_right fun h' => by linarith [h'.1])) hj]
    · cases E x
      · rfl
      · rw [show ℓ + 2 = K + 1 by omega]
        exact hlast (by omega) x
  have hlegal : ∀ ℓ e, 1 ≤ ℓ → ℓ ≤ K + 1 → ℓ % 2 = r → Legal K r ℓ e :=
    fun ℓ e h1 h2 h3 => ⟨h2, h3, fun h => by omega⟩
  have hlegal' : ∀ ℓ, ℓ ≤ K + 1 → ℓ % 2 = r → Legal K r ℓ true :=
    fun ℓ h2 h3 => ⟨h2, h3, fun _ => rfl⟩
  refine ⟨fun ℓ h1 h2 h3 x hx hx1 => ?_, fun ℓ h1 h2 h3 x hx hx1 => ?_,
    fun ℓ h2 h3 x hx hx1 => ?_, fun ℓ h2 h3 => ?_, fun ℓ h1 h2 h3 => ?_, fun ℓ h1 h2 h3 => ?_,
    fun h0 => ?_⟩
  · -- folding is better than calling
    have h4 := y_le_c hs h1 h2
    have h5 := c_lt_t hs h1 h2
    have h7 := t_le_one hs (ℓ := ℓ) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    refine le_of_ae h8.le (t_lt_y' hs h1 h2) (by linarith)
      (hcont _ _ (hlegal ℓ true h1 (by omega) h3))
      (hcont _ _ (hlegal ℓ false h1 (by omega) h3)) ?_ hx hx1
    filter_upwards [hbest] with z hz ha hb
    obtain ⟨e1, e2⟩ := hfold ℓ h1 h2 h3 z ha hb
    have := hz (by linarith) (by linarith) ℓ true (hlegal ℓ true h1 (by omega) h3)
    rwa [e1, e2] at this
  · -- calling is better than folding
    have h4 := t_lt_c' hs h1 h2
    have h5 := c_lt_t hs h1 h2
    have h6 := t_step hs h2
    have h7 := t_le_one hs (ℓ := ℓ) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    refine le_of_ae (by linarith) h5 h7 (hcont _ _ (hlegal ℓ false h1 (by omega) h3))
      (hcont _ _ (hlegal ℓ true h1 (by omega) h3)) ?_ hx hx1
    filter_upwards [hbest] with z hz ha hb
    obtain ⟨e1, e2⟩ := hcall ℓ h1 h2 h3 z ha (by linarith)
    have := hz (by linarith) (by linarith) ℓ false (hlegal ℓ false h1 (by omega) h3)
    rwa [e1, e2] at this
  · -- calling is better than betting
    have h6 := t_step hs h2.le
    have h7 := t_le_one hs (ℓ := ℓ + 1) (by omega)
    have h8 := t_pos hs (ℓ := ℓ) (by omega)
    refine le_of_ae h8.le h6 h7 (hcont _ _ (hlegal (ℓ + 2) false (by omega) (by omega) (by omega)))
      (hcont _ _ (hlegal' ℓ (by omega) h3)) ?_ hx hx1
    filter_upwards [hbest] with z hz ha hb
    have e : J z = ℓ ∧ E z = true := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h1
      · exact hcall0 (by omega) z ha hb
      · exact hcall ℓ h1 h2.le h3 z ((c_lt_t hs h1 h2.le).trans ha) hb
    have := hz (by linarith) (by linarith) (ℓ + 2) false
      (hlegal (ℓ + 2) false (by omega) (by omega) (by omega))
    rwa [e.1, e.2] at this
  · -- betting is better than calling, above `t_{ℓ+1}`
    have h7 := t_lt_one hs (ℓ := ℓ + 1) (by omega)
    have h8 := t_pos hs (ℓ := ℓ + 1) (by omega)
    rcases (show ℓ + 2 ≤ K ∨ ℓ + 1 = K by omega) with h | h
    · have h9 := t_lt_y' hs (ℓ := ℓ + 2) (by omega) h
      rw [show ℓ + 2 - 1 = ℓ + 1 by omega] at h9
      have h10 := y_le_c hs (ℓ := ℓ + 2) (by omega) h
      have h11 := c_lt_t hs (ℓ := ℓ + 2) (by omega) h
      have h12 := t_le_one hs (ℓ := ℓ + 2) (by omega)
      refine le_of_ae h8.le h9 (by linarith) (hcont _ _ (hlegal' ℓ (by omega) h3))
        (hcont _ _ (hlegal (ℓ + 2) false (by omega) (by omega) (by omega))) ?_ le_rfl h9.le
      filter_upwards [hbest] with z hz ha hb
      obtain ⟨e1, e2⟩ := hfold (ℓ + 2) (by omega) h (by omega) z
        (by rw [show ℓ + 2 - 1 = ℓ + 1 by omega]; exact ha) hb
      have := hz (by linarith) (by linarith) ℓ true (hlegal' ℓ (by omega) h3)
      rwa [e1, e2] at this
    · refine le_of_ae h8.le h7 le_rfl (hcont _ _ (hlegal' ℓ (by omega) h3))
        (hcont _ _ (hlegal (ℓ + 2) false (by omega) (by omega) (by omega))) ?_ le_rfl h7.le
      filter_upwards [hbest] with z hz ha hb
      have hbK : b (ℓ + 1) z = 1 := by
        rcases Nat.eq_zero_or_pos ℓ with rfl | h1
        · exact (he.first (by omega) z (by linarith) hb).trans (ite_eq_left (Or.inr ha.le))
        · exact (he.bet (ℓ + 1) (by omega) (by omega) (by omega) z (by linarith) hb).trans
            (ite_eq_left (Or.inr ha.le))
      have hj : J z = ℓ + 2 := by
        have h1 := hb1 _ _ hbK
        have h2 := hJ z
        omega
      have := hz (by linarith) hb ℓ true (hlegal' ℓ (by omega) h3)
      rwa [hE ℓ h2 h3 z (by linarith) hb (Or.inr h) hj] at this
  · -- folding is better than bluffing
    have h4 := y_le_c hs h1 h2.le
    have h5 := c_lt_t hs h1 h2.le
    have h7 := t_le_one hs (ℓ := ℓ) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    have h9 := t_lt_y' hs h1 h2.le
    refine le_of_ae h8.le h9 (by linarith)
      (hcont _ _ (hlegal (ℓ + 2) false (by omega) (by omega) (by omega)))
      (hcont _ _ (hlegal ℓ false h1 (by omega) h3)) ?_ h9.le le_rfl
    filter_upwards [hbest] with z hz ha hb
    obtain ⟨e1, e2⟩ := hfold ℓ h1 h2.le h3 z ha hb
    have := hz (by linarith) (by linarith) (ℓ + 2) false
      (hlegal (ℓ + 2) false (by omega) (by omega) (by omega))
    rwa [e1, e2] at this
  · -- bluffing is better than folding
    have h4 := y_lt_c hs h1 h2
    have h5 := c_lt_t hs h1 h2.le
    have h6 := t_step hs h2.le
    have h7 := t_le_one hs (ℓ := ℓ + 1) (by omega)
    have h8 := t_pos hs (ℓ := ℓ - 1) (by omega)
    have h9 := t_lt_y' hs h1 h2.le
    refine le_of_ae (by linarith) h4 (by linarith) (hcont _ _ (hlegal ℓ false h1 (by omega) h3))
      (hcont _ _ (hlegal (ℓ + 2) false (by omega) (by omega) (by omega))) ?_ le_rfl h4.le
    filter_upwards [hbest] with z hz ha hb
    have hbK : b (ℓ + 1) z = 1 :=
      (he.bet (ℓ + 1) (by omega) (by omega) (by omega) z (by linarith) (by linarith)).trans
        (ite_eq_left (Or.inl ⟨ha.le, hb⟩))
    have hle : J z ≤ ℓ + 3 := by
      rcases (show ℓ + 3 ≤ K ∨ K ≤ ℓ + 2 by omega) with h | h
      · have h10 := t_lt_y' hs (ℓ := ℓ + 2) (by omega) (by omega)
        have h11 := t_step hs (ℓ := ℓ + 1) (by omega)
        have h12 := t_step hs (ℓ := ℓ + 2) (by omega)
        rw [show ℓ + 2 - 1 = ℓ + 1 by omega] at h10
        refine hb0 _ _ ((he.bet (ℓ + 3) (by omega) h (by omega) z (by linarith)
          (by linarith)).trans (ite_eq_right ?_))
        rintro (h' | h')
        · have := h'.1
          rw [show ℓ + 3 = ℓ + 2 + 1 by ring] at this
          linarith
        · rw [show ℓ + 3 = ℓ + 2 + 1 by ring] at h'
          rw [show ℓ + 1 + 1 = ℓ + 2 by ring] at h11
          linarith
      · have := (hJ z).1
        omega
    have hj : J z = ℓ + 2 := by
      have h1 := hb1 _ _ hbK
      have h2 := hJ z
      omega
    have := hz (by linarith) (by linarith) ℓ false (hlegal ℓ false h1 (by omega) h3)
    rwa [hE ℓ h2 h3 z (by linarith) (by linarith) (Or.inl (by linarith)) hj] at this
  · -- bluffing with the first bet is better than checking
    have h7 := t_lt_one hs (ℓ := 0) (by omega)
    have h8 := t_pos hs (ℓ := 0) (by omega)
    refine le_of_ae le_rfl h8 h7.le (hcont _ _ (hlegal' 0 (by omega) (by omega)))
      (hcont _ _ (hlegal 2 false (by omega) (by omega) (by omega))) ?_ h8.le le_rfl
    filter_upwards [hbest] with z hz ha hb
    have hbK : b 1 z = 1 := by
      refine (he.first (by omega) z ha.le (by linarith)).trans (ite_eq_left (Or.inl ?_))
      rwa [t_zero] at hb
    have hle : J z ≤ 3 := by
      rcases (show 3 ≤ K ∨ K ≤ 2 by omega) with h | h
      · have h10 := t_lt_y' hs (ℓ := 2) (by omega) (by omega)
        have h11 := t_step hs (ℓ := 0) (by omega)
        have h12 := t_mono hs (i := 0) (j := 3) (by omega) (by omega)
        rw [show 2 - 1 = 1 by omega] at h10
        simp only [zero_add] at h11
        refine hb0 _ _ ((he.bet 3 (by omega) h (by omega) z ha.le (by linarith)).trans
          (ite_eq_right ?_))
        rintro (h' | h')
        · have := h'.1
          rw [show 2 + 1 = 3 by omega] at h10
          linarith
        · linarith
      · have := (hJ z).1
        omega
    have hj : J z = 0 + 2 := by
      have h1 := hb1 _ _ hbK
      have h2 := hJ z
      omega
    have := hz ha (by linarith) 0 true (hlegal' 0 (by omega) (by omega))
    rwa [hE 0 (by omega) (by omega) z ha.le (by linarith)
      (Or.inl (by linarith [t_step hs (ℓ := 0) (by omega)])) hj] at this

end VNOpen.Raise.AllOptAux
