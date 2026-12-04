import KuhnLean.VNGeneral.Strip
import KuhnLean.VonNeumann.Closed
import KuhnLean.VonNeumann.SecondPure

/-!
# Lemma `lem:Q`: the quadratic form `Q` and what randomisation is worth to the first player

This file serves Theorem `thm:worth` (a)-(e) (tasks G3 and G4).  Notation of Section 6:
`c = n - 1/2`, `D = (b+1)(b+4)`, `m = p + (b+2)t`, `e = c - m`, `Q(p,t) = bc² - D E(p,t)`,
`σ = bt - (b+2)p`, `ω = (b+2) min(b, 1/2)` and `Δ_b = bD/(4(b+2)²) + 1/4`.

What randomisation is worth to each player, summed over the deals (`n(n-1)` times the paper's
`V(n) - V₁(n)` and `V₂(n) - V(n)`):
* `W1 n b = valueSum n b - V1 n b`;
* `W2 n b = V2sum n b - valueSum n b`,
where `VonNeumann.Closed.valueSum n b = n(n-1)V(n)` is the least value of `U_n` on `[0, n]`, the
value of the game summed over the deals (`VonNeumann.theorem2`), `VonNeumann.V1 n b = n(n-1)V₁(n)`
(`VonNeumann.isGreatest_V1`) and `V2sum n b = n(n-1)V₂(n)` is the least, over the second player's
pure strategies `γ`, of the most that the first player can win against `γ`
(`isLeast_V2sum`, from `VonNeumann.theorem5_pure`).
-/

namespace VNGeneral.StripCommon

open Finset VonNeumann VNGeneral.Strip

section generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `c = n - 1/2`. -/
def cc (n : ℕ) : K := (n : K) - 1 / 2

/-- `D = (b+1)(b+4)`. -/
def DD (b : K) : K := (b + 1) * (b + 4)

/-- `m = p + (b+2)t`. -/
def mm (b : K) (p t : ℕ) : K := p + (b + 2) * t

/-- `e = c - m`. -/
def ee (n : ℕ) (b : K) (p t : ℕ) : K := cc n - mm b p t

/-- `Q(p,t) = bc² - D E(p,t)`. -/
def Q (n : ℕ) (b : K) (p t : ℕ) : K := b * cc n ^ 2 - DD b * Strip.E n b p t

/-- `ω = (b+2) min(b, 1/2)`. -/
def omega (b : K) : K := (b + 2) * min b (1 / 2)

/-- `Δ_b = bD/(4(b+2)²) + 1/4`. -/
def Delta (b : K) : K := b * DD b / (4 * (b + 2) ^ 2) + 1 / 4

variable {n : ℕ} {b : K}

lemma E_of_nonneg {p t : ℕ} (hσ : 0 ≤ sig b p t) :
    Strip.E n b p t = p * (cc n + ee n b p t) := by
  unfold Strip.E ee mm cc; rw [max_eq_right (by linarith)]; ring

/-- **Lemma `lem:Q`(a)**, `σ ≥ 0`: `Q = be² + (b+2)σ(c+e)`. -/
theorem Q_of_nonneg {p t : ℕ} (hσ : 0 ≤ sig b p t) :
    Q n b p t = b * ee n b p t ^ 2 + (b + 2) * sig b p t * (cc n + ee n b p t) := by
  unfold Q; rw [E_of_nonneg hσ]; unfold ee mm sig DD cc; ring

/-- **Lemma `lem:Q`(a)**, `σ = -s ≤ 0`:
`Q = b(e + s/2)² + s(b(b+2)c + D/2 - (5b/4 + 1)s)`. -/
theorem Q_of_nonpos {p t : ℕ} (hσ : sig b p t ≤ 0) :
    Q n b p t = b * (ee n b p t + (-sig b p t) / 2) ^ 2 +
      (-sig b p t) * (b * (b + 2) * cc n + DD b / 2 - (5 * b / 4 + 1) * (-sig b p t)) := by
  unfold Q Strip.E; rw [max_eq_left (by linarith)]; unfold ee mm sig DD cc
  field_simp; ring

/-- The `σ ≥ 0` part of (b), in the variables `σ, c, e`. -/
lemma lower_pos {b c e σ P Qv : K} (hb : 0 < b) (hc : 1 ≤ c) (hσ0 : 0 ≤ σ) (hP : 1 ≤ P)
    (hQ1 : Qv = b * e ^ 2 + (b + 2) * σ * (c + e))
    (hQ2 : Qv = b * c ^ 2 - (b + 1) * (b + 4) * (P * (c + e))) :
    min (b * c ^ 2 / 4) ((b + 2) * min b (1 / 2) * |σ| * (c - 1)) ≤ Qv ∧
    min (b * c ^ 2 / 4) (b * (max (|e| - (b + 2) / 2) 0) ^ 2) ≤ Qv := by
  rw [abs_of_nonneg hσ0]
  have hm : min b (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm0 : 0 ≤ min b (1 / 2) := le_min hb.le (by norm_num)
  have hpos : max (|e| - (b + 2) / 2) 0 ^ 2 ≤ e ^ 2 := by
    rw [← sq_abs e]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (by linarith) (abs_nonneg e)
  rcases lt_or_ge (c + e) 0 with hce | hce
  · have : b * c ^ 2 / 4 ≤ Qv := by
      rw [hQ2]; nlinarith [mul_pos (show (0 : K) < (b + 1) * (b + 4) by positivity)
        (mul_pos (show (0 : K) < P by linarith) (show 0 < -(c + e) by linarith)),
        mul_nonneg hb.le (sq_nonneg c)]
    exact ⟨(min_le_left _ _).trans this, (min_le_left _ _).trans this⟩
  · refine ⟨?_, (min_le_right _ _).trans ?_⟩
    · rcases le_or_gt (-(c / 2)) e with he | he
      · apply (min_le_right _ _).trans
        rw [hQ1]
        have h1 : (b + 2) * min b (1 / 2) * σ * (c - 1) ≤ (b + 2) * (1 / 2) * σ * c := by
          have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (b + 2) * σ by positivity)
          nlinarith [mul_nonneg (show 0 ≤ (b + 2) * σ by positivity) hm0]
        nlinarith [mul_nonneg hb.le (sq_nonneg e), mul_nonneg (show 0 ≤ (b + 2) * σ by positivity)
          (show 0 ≤ c + e - c / 2 by linarith)]
      · apply (min_le_left _ _).trans
        rw [hQ1]
        have : c ^ 2 / 4 ≤ e ^ 2 := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ (b + 2) * σ by positivity) hce, mul_le_mul_of_nonneg_left this hb.le]
    · rw [hQ1]
      nlinarith [mul_nonneg (show 0 ≤ (b + 2) * σ by positivity) hce, mul_le_mul_of_nonneg_left hpos hb.le]

/-- The `σ < 0` part of (b), in the variables `s = -σ, c, e`. -/
lemma lower_neg {b c e s Qv : K} (hb : 0 < b) (hc : 1 ≤ c) (hs0 : 0 ≤ s) (hs : s ≤ b + 2)
    (hQ : Qv = b * (e + s / 2) ^ 2 + s * (b * (b + 2) * c + (b + 1) * (b + 4) / 2 -
      (5 * b / 4 + 1) * s)) :
    min (b * c ^ 2 / 4) ((b + 2) * min b (1 / 2) * |-s| * (c - 1)) ≤ Qv ∧
    min (b * c ^ 2 / 4) (b * (max (|e| - (b + 2) / 2) 0) ^ 2) ≤ Qv := by
  rw [abs_neg, abs_of_nonneg hs0]
  have hm : min b (1 / 2) ≤ b := min_le_left _ _
  have hbr : b * (b + 2) * (c - 1) ≤
      b * (b + 2) * c + (b + 1) * (b + 4) / 2 - (5 * b / 4 + 1) * s := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show (0 : K) ≤ 5 * b / 4 + 1 by positivity)]
  have hbr0 : 0 ≤ b * (b + 2) * (c - 1) := by
    have : 0 ≤ c - 1 := by linarith
    positivity
  have hsq : max (|e| - (b + 2) / 2) 0 ^ 2 ≤ (e + s / 2) ^ 2 := by
    rw [← sq_abs (e + s / 2)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    refine max_le ?_ (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub e (-(s / 2))
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ s / 2), sub_neg_eq_add] at this
    linarith
  refine ⟨(min_le_right _ _).trans ?_, (min_le_right _ _).trans ?_⟩
  · rw [hQ]
    have h1 : (b + 2) * min b (1 / 2) * s * (c - 1) ≤ s * (b * (b + 2) * (c - 1)) := by
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ (b + 2) * s * (c - 1) by
        have : 0 ≤ c - 1 := by linarith
        positivity)
      nlinarith
    nlinarith [mul_nonneg hb.le (sq_nonneg (e + s / 2)), mul_le_mul_of_nonneg_left hbr hs0]
  · rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left hsq hb.le, mul_nonneg hs0 (hbr0.trans hbr)]

/-- **Lemma `lem:Q`(b)**, lower bounds: for `n ≥ 2` and an admissible pair,
`Q ≥ min(bc²/4, ω|σ|(c-1))` and `Q ≥ min(bc²/4, b((|e| - (b+2)/2)⁺)²)`. -/
theorem Q_lower (hb : 0 < b) (hn : 2 ≤ n) {x : ℕ × ℕ} (hx : x ∈ Adm n b) :
    min (b * cc n ^ 2 / 4) (omega b * |sig b x.1 x.2| * (cc n - 1)) ≤ Q n b x.1 x.2 ∧
    min (b * cc n ^ 2 / 4) (b * (max (|ee n b x.1 x.2| - (b + 2) / 2) 0) ^ 2) ≤
      Q n b x.1 x.2 := by
  obtain ⟨h1, -, -, h4, -⟩ := hx
  have hc : (1 : K) ≤ cc n := by
    unfold cc; have : (2 : K) ≤ n := by exact_mod_cast hn
    linarith
  unfold omega
  rcases le_total 0 (sig b x.1 x.2) with hσ | hσ
  · exact lower_pos hb hc hσ (P := (x.1 : K)) (by exact_mod_cast h1) (Q_of_nonneg hσ)
      (by unfold Q DD; rw [E_of_nonneg hσ])
  · have := lower_neg hb hc (e := ee n b x.1 x.2) (s := -sig b x.1 x.2) (by linarith)
      (by linarith) (Q_of_nonpos hσ)
    rwa [neg_neg] at this

/-- **Lemma `lem:Q`(b)**, upper bound: `Q ≤ b(|e| + (b+2)/2)² + (b+1)(b+2)|σ|(c+|e|+1)` (for
`n ≥ 1` and `σ ≥ -(b+2)`; the paper's hypotheses of (b) include these). -/
theorem Q_upper (hb : 0 < b) (hn : 1 ≤ n) {p t : ℕ} (h4 : -(b + 2) ≤ sig b p t) :
    Q n b p t ≤ b * (|ee n b p t| + (b + 2) / 2) ^ 2 +
      (b + 1) * (b + 2) * |sig b p t| * (cc n + |ee n b p t| + 1) := by
  have hc : (0 : K) ≤ cc n := by
    unfold cc; have : (1 : K) ≤ n := by exact_mod_cast hn
    linarith
  set e := ee n b p t
  have he := le_abs_self e
  have he' := neg_abs_le e
  have hsq : e ^ 2 ≤ (|e| + (b + 2) / 2) ^ 2 := by
    rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg e) (by linarith) 2
  rcases le_total 0 (sig b p t) with hσ | hσ
  · rw [Q_of_nonneg hσ, abs_of_nonneg hσ]
    have : (b + 2) * sig b p t * (cc n + e) ≤
        (b + 1) * (b + 2) * sig b p t * (cc n + |e| + 1) := by
      have h0 : 0 ≤ (b + 2) * sig b p t := by positivity
      have : cc n + e ≤ (b + 1) * (cc n + |e| + 1) := by nlinarith [abs_nonneg e]
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hb.le]
  · rw [Q_of_nonpos hσ, abs_of_nonpos hσ]
    set s := -sig b p t
    have hs0 : 0 ≤ s := by simp only [s]; linarith
    have hs : s ≤ b + 2 := by simp only [s]; linarith
    have hsq' : (e + s / 2) ^ 2 ≤ (|e| + (b + 2) / 2) ^ 2 := by
      rw [← sq_abs (e + s / 2)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have := abs_add_le e (s / 2)
      rw [abs_of_nonneg (by linarith : 0 ≤ s / 2)] at this
      linarith
    have hbr : b * (b + 2) * cc n + DD b / 2 - (5 * b / 4 + 1) * s ≤
        (b + 1) * (b + 2) * (cc n + |e| + 1) := by
      unfold DD
      nlinarith [abs_nonneg e, mul_nonneg (show (0 : K) ≤ 5 * b / 4 + 1 by positivity) hs0,
        mul_nonneg (show (0 : K) ≤ b + 2 by positivity) (abs_nonneg e)]
    nlinarith [mul_le_mul_of_nonneg_left hsq' hb.le, mul_le_mul_of_nonneg_left hbr hs0]

/-- **Lemma `lem:Q`(c)**, first part: `Q_n`, the least of `bc²` and the `Q(p,t)` over the
admissible pairs, is `bc² - D·n(n-1)V₁(n)` (by Theorem `thm:strip`). -/
theorem isLeast_Qn (hb : 0 < b) :
    IsLeast (insert (b * cc n ^ 2) ((fun x : ℕ × ℕ => Q n b x.1 x.2) '' Adm n b))
      (b * cc n ^ 2 - DD b * V1 n b) := by
  have hS := strip (n := n) hb
  have hD : 0 < DD b := by unfold DD; positivity
  constructor
  · rcases hS.1 with h | ⟨x, hx, h⟩
    · left; rw [h]; ring
    · right; exact ⟨x, hx, by simp only at h; simp only [Q]; rw [h]⟩
  · rintro _ (rfl | ⟨x, hx, rfl⟩)
    · have := hS.2 (Set.mem_insert _ _)
      nlinarith
    · have := hS.2 (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
      simp only [Q] at this ⊢
      nlinarith

end generic

/-! ### The value, `V₂` and the worth of randomisation (real bets) -/

section real

open VonNeumann.Closed

variable {n : ℕ} {b : ℝ}

/-- `n(n-1)V₂(n)`: the least, over the second player's pure strategies `γ`, of the most that
the first player can win against `γ`. -/
noncomputable def V2sum (n : ℕ) (b : ℝ) : ℝ := sInf (pureValues n b)

theorem isLeast_V2sum (hb : 0 < b) (hn : 1 ≤ n) : IsLeast (pureValues n b) (V2sum n b) := by
  obtain ⟨v, hv, -⟩ := theorem5_pure hb hn
  rwa [V2sum, hv.csInf_eq]

/-- `W₁(n) = n(n-1)(V(n) - V₁(n))`. -/
noncomputable def W1 (n : ℕ) (b : ℝ) : ℝ := valueSum n b - V1 n b

/-- `W₂(n) = n(n-1)(V₂(n) - V(n))`. -/
noncomputable def W2 (n : ℕ) (b : ℝ) : ℝ := V2sum n b - valueSum n b

/-- Proposition 1 of the companion note: `n(n-1)V(n) ≤ bc²/D`. -/
theorem valueSum_le (hb : 0 < b) (hn : 1 ≤ n) : valueSum n b ≤ b * cc n ^ 2 / DD b := by
  have := prop_bound hb hn (isLeast_valueSum hb n)
  have e : b * (2 * (n : ℝ) - 1) ^ 2 / (4 * ((b + 1) * (b + 4))) = b * cc n ^ 2 / DD b := by
    unfold cc DD; field_simp; ring
  linarith

/-- From Theorem 7 of the companion note: `n(n-1)V(n) ≥ bc²/D - Δ_b` for `n > 2 + b/2`
(the proof of Lemma `lem:Q`(c)). -/
theorem valueSum_ge (hb : 0 < b) (hn : 2 + b / 2 < (n : ℝ)) :
    b * cc n ^ 2 / DD b - Delta b ≤ valueSum n b := by
  obtain ⟨M, hM, hv⟩ := valueSum_closed hb hn
  have hD : 0 < DD b := by unfold DD; positivity
  have hb2 : 0 < b + 2 := by linarith
  set w := (b + 2) * cc n / DD b
  have hM1 := hM.2 (Or.inl ⟨round w, rfl⟩)
  have hfr := Int.fract_nonneg (b * (round w : ℝ) / (b + 2))
  have hfr1 := Int.fract_lt_one (b * (round w : ℝ) / (b + 2))
  have hr := abs_sub_round w
  have hsq : (w - round w) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (w - round w)]
  have hx : (n : ℝ) - 1 / 2 - (round w : ℝ) * ((b + 1) * (b + 4)) / (b + 2) =
      DD b / (b + 2) * (w - round w) := by
    simp only [w, cc, DD]; field_simp
  have hMle : M ≤ DD b * Delta b := by
    refine hM1.trans ?_
    unfold hT; rw [hx]
    have : (DD b / (b + 2) * (w - round w)) ^ 2 ≤ (DD b / (b + 2)) ^ 2 / 4 := by
      rw [mul_pow]; nlinarith [sq_nonneg (DD b / (b + 2))]
    have hf : Int.fract (b * (round w : ℝ) / (b + 2)) *
        (1 - Int.fract (b * (round w : ℝ) / (b + 2))) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Int.fract (b * (round w : ℝ) / (b + 2)) - 1 / 2)]
    have e2 : DD b * Delta b = b * ((DD b / (b + 2)) ^ 2 / 4) + DD b * (1 / 4) := by
      unfold Delta; field_simp
    rw [e2]
    have hA := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ (b + 1) * (b + 4) by positivity)
    have hB := mul_le_mul_of_nonneg_left this hb.le
    unfold DD at *; linarith
  rw [hv]
  have : b * cc n ^ 2 / DD b - Delta b = (b * cc n ^ 2 - DD b * Delta b) / DD b := by
    field_simp
  rw [this]; unfold cc at *; unfold DD at *
  exact div_le_div_of_nonneg_right (by linarith) hD.le

/-- **Lemma `lem:Q`(c)**: with `Q_n = bc² - D·n(n-1)V₁(n)` (the least of `bc²` and the
admissible `Q(p,t)`, `isLeast_Qn`), `W₁(n) ≤ Q_n/D` for every `n ≥ 2`, and
`W₁(n) ≥ Q_n/D - Δ_b` for every `n > 2 + b/2`. -/
theorem lemQ_c (hb : 0 < b) (hn : 2 ≤ n) :
    IsLeast (insert (b * cc n ^ 2) ((fun x : ℕ × ℕ => Q n b x.1 x.2) '' Adm n b))
      (b * cc n ^ 2 - DD b * V1 n b) ∧
    W1 n b ≤ (b * cc n ^ 2 - DD b * V1 n b) / DD b ∧
    (2 + b / 2 < (n : ℝ) → (b * cc n ^ 2 - DD b * V1 n b) / DD b - Delta b ≤ W1 n b) := by
  have hD : 0 < DD b := by unfold DD; positivity
  have e : (b * cc n ^ 2 - DD b * V1 n b) / DD b = b * cc n ^ 2 / DD b - V1 n b := by
    field_simp
  refine ⟨isLeast_Qn hb, ?_, fun h => ?_⟩
  · rw [e, W1]; linarith [valueSum_le hb (by omega : 1 ≤ n)]
  · rw [e, W1]; linarith [valueSum_ge hb h]

/-- `W₁(n) ≤ Q(p,t)/D` for every admissible pair (and `W₁(n) ≤ bc²/D`). -/
theorem W1_le_Q (hb : 0 < b) (hn : 2 ≤ n) {x : ℕ × ℕ} (hx : x ∈ Adm n b) :
    W1 n b ≤ Q n b x.1 x.2 / DD b := by
  obtain ⟨h1, h2, -⟩ := lemQ_c hb hn
  have hD : 0 < DD b := by unfold DD; positivity
  exact h2.trans (div_le_div_of_nonneg_right (h1.2 (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)) hD.le)

theorem W1_le_bc2 (hb : 0 < b) (hn : 2 ≤ n) : W1 n b ≤ b * cc n ^ 2 / DD b := by
  obtain ⟨h1, h2, -⟩ := lemQ_c hb hn
  have hD : 0 < DD b := by unfold DD; positivity
  exact h2.trans (div_le_div_of_nonneg_right (h1.2 (Set.mem_insert _ _)) hD.le)

end real

end VNGeneral.StripCommon
