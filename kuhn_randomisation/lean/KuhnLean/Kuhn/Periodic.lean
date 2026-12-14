import KuhnLean.Kuhn.First

/-!
# Theorem 3(b) and (c): periodicity and existence for a rational bet

* `good_shift`: adding to `n` a number `s` that moves `d₁`, `M` and `T` by whole numbers moves a
  canonical strategy that meets the conditions of Theorem 3(a), with positive `k_M`, `M - k_M` and
  `k_H`, to one for `n + s`, and back.
* `good_bounds`: the bounds of the proof of Theorem 3(b) for a canonical strategy that meets the
  conditions.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section shift

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma ipos_of_pos {k : ℕ} (hk : 1 ≤ k) : ipos (K := K) k = 1 := by simp [ipos, hk]

variable {n X Y bL kM bH s dX dY dA dE : ℕ} {a1 a2 : Act} {β φ ψ : K}

/-- **The shift of Theorem 3(b).** If `d₁`, `d₂ - d₁ - 1` and `n - d₂` grow by `dX`,
`s - dX - dY` and `dY`, then adding `dA` bets below `d₁`, `dX` calls and `s - 2 dX - dY` folds
between `d₁` and `d₂`, and `dE` bets above `d₂`, keeps the conditions of Theorem 3(a), provided
`β dE = (2 + β) dA`, `dY = dE + dX` and `2 β dX = 2 (s - 2 dX - dY)`, and the canonical strategy
calls and folds between `d₁` and `d₂` and calls above `d₂`. -/
theorem good_shift (hv : CValid n X Y bL kM bH a1 a2) (p1 : 1 ≤ n - Y - X - 2 - kM)
    (p2 : 1 ≤ kM) (p3 : 1 ≤ Y - bH) (hA : dA ≤ dX) (hY : dY = dE + dX) (hs : 2 * dX + dY ≤ s)
    (hE : β * dE = (2 + β) * dA) (hW : β * (2 * dX) = 2 * ((s - 2 * dX - dY : ℕ) : K)) :
    Good n β X Y φ ψ bL kM bH a1 a2 ↔
      Good (n + s) β (X + dX) (Y + dY) φ ψ (bL + dA) (kM + dX) (bH + dE) a1 a2 := by
  have := hv.hM; have := hv.kM_le; have := hv.bH_le; have := hv.bL_le; have := hv.bL_ge
  have hv' : CValid (n + s) (X + dX) (Y + dY) (bL + dA) (kM + dX) (bH + dE) a1 a2 :=
    ⟨by have := hv.hX; omega, by have := hv.hY; omega, by omega, by omega, by omega, by omega,
      by omega, hv.a2_ne⟩
  have e1 : n + s - (Y + dY) - (X + dX) - 2 - (kM + dX) = (n - Y - X - 2 - kM) + (s - 2 * dX - dY) :=
    by omega
  have e2 : Y + dY - (bH + dE) = (Y - bH) + dX := by omega
  unfold Good Crit CritW
  rw [e1, e2, ipos_of_pos p1, ipos_of_pos p2, ipos_of_pos p3,
    ipos_of_pos (show 1 ≤ n - Y - X - 2 - kM + (s - 2 * dX - dY) by omega),
    ipos_of_pos (show 1 ≤ kM + dX by omega), ipos_of_pos (show 1 ≤ Y - bH + dX by omega)]
  have w1 : β * (((kM + dX : ℕ) : K) + (a2.ind .K : K) + ((Y - bH + dX : ℕ) : K)) -
      2 * (((n - Y - X - 2 - kM + (s - 2 * dX - dY) : ℕ) : K) + (a2.ind .F : K)) =
      β * ((kM : K) + (a2.ind .K : K) + ((Y - bH : ℕ) : K)) -
      2 * (((n - Y - X - 2 - kM : ℕ) : K) + (a2.ind .F : K)) := by
    push_cast; linear_combination hW
  have w2 : β * (((Y - bH + dX : ℕ) : K) - ((kM + dX : ℕ) : K) - (a1.ind .K : K)) =
      β * (((Y - bH : ℕ) : K) - (kM : K) - (a1.ind .K : K)) := by
    push_cast; ring
  have hz : β * ((bH + dE : ℕ) : K) = (2 + β) * ((bL + dA : ℕ) : K) ↔ β * bH = (2 + β) * bL := by
    push_cast
    exact ⟨fun h => by linear_combination h - hE, fun h => by linear_combination h + hE⟩
  rw [w1, w2, hz]
  exact ⟨fun ⟨_, h⟩ => ⟨hv', h⟩, fun ⟨_, h⟩ => ⟨hv, h⟩⟩

end shift

section bounds

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma ind_KF {a : Act} (ha : a ≠ .B) : (a.ind .K : K) + (a.ind .F : K) = 1 := by
  cases a <;> simp_all [Act.ind]

lemma ind_le' (b a : Act) : (b.ind a : K) ≤ 1 := by exact_mod_cast ind_le b a

lemma ind_nonneg' (b a : Act) : (0 : K) ≤ b.ind a := Nat.cast_nonneg _

lemma ipos_le (k : ℕ) : ipos (K := K) k ≤ 1 := by unfold ipos; split_ifs <;> norm_num

variable {n X Y bL kM bH : ℕ} {a1 a2 : Act} {β μ ν la π σ θ : K} {L : ℕ}

/-- `n - 1 - μ - ν = (1 + β) μ`. -/
lemma rest_eq (h : Hyp n β μ ν la π σ θ X Y L) : (n : K) - 1 - μ - ν = (1 + β) * μ := by
  have hβ := h.hβ
  have e1 := h.hlan
  rw [h.hla] at e1
  refine mul_left_cancel₀ (show β * (2 + β) ≠ 0 by positivity) ?_
  linear_combination (-β * (2 + β) / 2) * e1 + (-β * (2 + β) / 2) * h.hμν

/-- **The bounds of the proof of Theorem 3(b).** A canonical strategy that meets the conditions of
Theorem 3(a) does not check and call at `d₁`, has `k_M ≤ k_H`,
`k_M ≥ μ - (2 + 3β)/(2 + 2β)`, `M - k_M ≥ βμ - (2 + β)/(1 + β)` and
`ν - μ - 3 - 3/(1 + β) < b_H ≤ ν - μ + (2 + 3β)/(2 + 2β)`. -/
theorem good_bounds (h : Hyp n β μ ν la π σ θ X Y L)
    {φ ψ : K} (hg : Good n β X Y φ ψ bL kM bH a1 a2) (hφ : φ = μ - X) (hψ : ψ = ν - Y) :
    a1 ≠ .K ∧ kM ≤ Y - bH ∧ μ - (2 + 3 * β) / (2 + 2 * β) ≤ kM ∧
      β * μ - (2 + β) / (1 + β) ≤ ((n - Y - X - 2 - kM : ℕ) : K) ∧
      ν - μ - 3 - 3 / (1 + β) < bH ∧ (bH : K) ≤ ν - μ + (2 + 3 * β) / (2 + 2 * β) := by
  subst hφ hψ
  obtain ⟨hv, -, -, -, c0, c2p, -, -, cφ, cφ0, cψ, cψ0⟩ := hg
  have hβ := h.hβ
  have := hv.kM_le; have := hv.bH_le
  set F : K := ((n - Y - X - 2 - kM : ℕ) : K) with hF
  set H : K := ((Y - bH : ℕ) : K) with hH
  have eF : F = n - Y - X - 2 - kM := by
    rw [hF, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]; push_cast; ring
  have eH : H = Y - bH := Nat.cast_sub (by omega)
  -- `w(d₁) ≥ 0` and `w(d₂) ≥ 0`
  have w1 : 0 ≤ β * ((kM : K) + (a2.ind .K : K) + H) - 2 * (F + (a2.ind .F : K)) := by
    rcases (sub_nonneg.2 h.hX).lt_or_eq with e | e
    · exact (cφ e).ge
    · exact cφ0 e.symm
  have w2 : 0 ≤ β * (H - (kM : K) - (a1.ind .K : K)) := by
    rcases (sub_nonneg.2 h.hY).lt_or_eq with e | e
    · exact (cψ e).ge
    · exact cψ0 e.symm
  have hKF := ind_KF (K := K) hv.a2_ne
  have i1 := ind_le' (K := K) a1 .F; have i2 := ind_le' (K := K) a2 .K
  have i3 := ind_nonneg' (K := K) a2 .F; have i4 := ind_nonneg' (K := K) a2 .K
  have ip := ipos_le (K := K) (Y - bH)
  -- `a₁` does not check and call
  have ha1 : a1 ≠ .K := fun e => by
    have k1 : (a1.ind .K : K) = 1 := by simp [e, Act.ind]
    have k2 : (a1.ind .F : K) = 0 := by simp [e, Act.ind]
    rw [k1, k2] at c0; linarith
  have e0 : (a1.ind .K : K) = 0 := by simp [Act.ind, ha1]
  rw [e0] at c0 c2p w2
  -- `k_M ≤ k_H ≤ k_M + 2`
  have hk1 : (kM : K) ≤ H := by
    have : 0 ≤ H - (kM : K) := by
      by_contra hc; have hc := lt_of_not_ge hc; nlinarith
    linarith
  have hk2 : H ≤ kM + 2 := by
    have : β * (H - kM - 0 - ((a2.ind .K : K) + ipos (Y - bH))) ≤ 0 := by linarith
    have : H - kM - 0 - ((a2.ind .K : K) + ipos (Y - bH)) ≤ 0 := by
      by_contra hc; have hc := lt_of_not_ge hc; nlinarith
    linarith
  -- `n - 1 - μ - ν = (1 + β) μ`
  have hm := rest_eq h
  have hX := h.hX; have hX' := h.hX'; have hY := h.hY; have hY' := h.hY'
  -- the two inequalities from `0 ≤ w(d₁) ≤ 2`
  have hA : 2 * F ≤ β * (2 * kM + 3) := by
    nlinarith [mul_le_mul_of_nonneg_left i2 hβ.le, mul_le_mul_of_nonneg_left hk2 hβ.le]
  have hB : β * kM ≤ F + 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hk1 hβ.le, mul_nonneg hβ.le i4]
  have hM1 : (1 + β) * μ - 1 ≤ F + kM := by linarith
  have hM2 : F + kM < (1 + β) * μ + 1 := by linarith
  have g3 : μ - (2 + 3 * β) / (2 + 2 * β) ≤ kM := by
    have : μ - kM ≤ (2 + 3 * β) / (2 + 2 * β) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨ha1, by rw [hH] at hk1; exact_mod_cast hk1, g3, ?_, ?_, by linarith⟩
  · have : β * μ - F ≤ (2 + β) / (1 + β) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hM1 hβ.le]
    linarith
  · have : (kM : K) - μ < 3 / (1 + β) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith

end bounds

section n2

variable [FloorRing K] {n : ℕ} {β : K}

/-- `n₂(β)` of Theorem 3(b). -/
def n2 (β : K) : K :=
  max (n0 β) (max (1 + (4 + 5 * β) * (2 + β) / (2 * β))
    (max (1 + (3 + 2 * β) * (2 + β) / β ^ 2)
      (max (1 + 3 * (2 + β) ^ 2 / 2) (1 + (4 + 8 * β + 5 * β ^ 2) * (2 + β) / (2 * β ^ 2)))))

omit [IsStrictOrderedRing K] [FloorRing K] in
lemma n0_le_n2 (β : K) : n0 β ≤ n2 β := le_max_left _ _

/-- What `n ≥ n₂(β)` gives: `μ ≥ 1 + (2+3β)/(2+2β)`, `βμ ≥ 1 + (2+β)/(1+β)`,
`ν - μ ≥ 3 + 3/(1+β)` and `β(ν - μ + (2+3β)/(2+2β)) ≤ (2+β)(μ - 1)`. -/
lemma n2_facts (hβ : 0 < β) (hn : n2 β ≤ n) :
    1 + (2 + 3 * β) / (2 + 2 * β) ≤ mu n β ∧ 1 + (2 + β) / (1 + β) ≤ β * mu n β ∧
      3 + 3 / (1 + β) ≤ nu n β - mu n β ∧
      β * (nu n β - mu n β + (2 + 3 * β) / (2 + 2 * β)) ≤ (2 + β) * (mu n β - 1) := by
  have b1 : 1 + (4 + 5 * β) * (2 + β) / (2 * β) ≤ (n : K) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have b2 : 1 + (3 + 2 * β) * (2 + β) / β ^ 2 ≤ (n : K) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have b3 : 1 + 3 * (2 + β) ^ 2 / 2 ≤ (n : K) :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn
  have b4 : 1 + (4 + 8 * β + 5 * β ^ 2) * (2 + β) / (2 * β ^ 2) ≤ (n : K) :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn
  set m : K := (n : K) - 1 with hm
  have f1 : (4 + 5 * β) * (2 + β) ≤ 2 * β * m := by
    have := (div_le_iff₀ (by positivity)).1 (show (4 + 5 * β) * (2 + β) / (2 * β) ≤ m by linarith)
    linarith
  have f2 : (3 + 2 * β) * (2 + β) ≤ β ^ 2 * m := by
    have := (div_le_iff₀ (by positivity)).1 (show (3 + 2 * β) * (2 + β) / β ^ 2 ≤ m by linarith)
    linarith
  have f3 : 3 * (2 + β) ^ 2 ≤ 2 * m := by linarith
  have f4 : (4 + 8 * β + 5 * β ^ 2) * (2 + β) ≤ 2 * β ^ 2 * m := by
    have := (div_le_iff₀ (by positivity)).1
      (show (4 + 8 * β + 5 * β ^ 2) * (2 + β) / (2 * β ^ 2) ≤ m by linarith)
    linarith
  have hp : (0 : K) < 1 + β := by linarith
  have hq : (0 : K) < 2 + β := by linarith
  have e1 : mu n β - (1 + (2 + 3 * β) / (2 + 2 * β)) =
      (2 * β * m - (4 + 5 * β) * (2 + β)) / (2 * ((1 + β) * (2 + β))) := by
    unfold mu; rw [← hm]; field_simp; ring
  have e2 : β * mu n β - (1 + (2 + β) / (1 + β)) =
      (β ^ 2 * m - (3 + 2 * β) * (2 + β)) / ((1 + β) * (2 + β)) := by
    unfold mu; rw [← hm]; field_simp; ring
  have e3 : nu n β - mu n β - (3 + 3 / (1 + β)) =
      (2 * m - 3 * (2 + β) ^ 2) / ((1 + β) * (2 + β)) := by
    unfold mu nu; rw [← hm]; field_simp; ring
  have e4 : (2 + β) * (mu n β - 1) - β * (nu n β - mu n β + (2 + 3 * β) / (2 + 2 * β)) =
      (2 * β ^ 2 * m - (4 + 8 * β + 5 * β ^ 2) * (2 + β)) / (2 * ((1 + β) * (2 + β))) := by
    unfold mu nu; rw [← hm]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ mu n β - (1 + (2 + 3 * β) / (2 + 2 * β)) := by
      rw [e1]; exact div_nonneg (by linarith) (by positivity)
    linarith
  · have : 0 ≤ β * mu n β - (1 + (2 + β) / (1 + β)) := by
      rw [e2]; exact div_nonneg (by linarith) (by positivity)
    linarith
  · have : 0 ≤ nu n β - mu n β - (3 + 3 / (1 + β)) := by
      rw [e3]; exact div_nonneg (by linarith) (by positivity)
    linarith
  · have : 0 ≤ (2 + β) * (mu n β - 1) - β * (nu n β - mu n β + (2 + 3 * β) / (2 + 2 * β)) := by
      rw [e4]; exact div_nonneg (by linarith) (by positivity)
    linarith

/-- The sizes of the groups from `n ≥ n₀(β)`: `⌊μ⌋ ≥ 1`, `⌊ν⌋ ≥ 1` and `⌊μ⌋ + ⌊ν⌋ + 3 ≤ n`. -/
lemma groups (hβ : 0 < β) (hn : n0 β ≤ n) :
    1 ≤ ⌊mu n β⌋₊ ∧ 1 ≤ ⌊nu n β⌋₊ ∧ ⌊mu n β⌋₊ + ⌊nu n β⌋₊ + 3 ≤ n := by
  have h := hyp_of_le hβ hn
  have hXL := h.hXL
  have hX1 : 1 ≤ ⌊mu n β⌋₊ := by
    have : (0 : K) < ⌊mu n β⌋₊ := by linarith [h.hX', h.hμ1]
    exact_mod_cast this
  have hμν : mu n β < nu n β := by
    have := h.hμν; have := h.hμ1
    have : β * mu n β < β * nu n β := by nlinarith
    exact lt_of_mul_lt_mul_left this hβ.le
  have hY1 : 1 ≤ ⌊nu n β⌋₊ := by
    have : (0 : K) < ⌊nu n β⌋₊ := by linarith [h.hY', h.hμ1]
    exact_mod_cast this
  have hYL : ⌊nu n β⌋₊ + 1 ≤ ⌊lam n β⌋₊ := by
    have : (⌊nu n β⌋₊ : K) + 1 < ⌊lam n β⌋₊ + 1 := by
      linarith [h.hY, h.hla, h.hμ1, h.hL']
    have : ((⌊nu n β⌋₊ + 1 : ℕ) : K) < ((⌊lam n β⌋₊ + 1 : ℕ) : K) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  exact ⟨hX1, hY1, by omega⟩

end n2

section periodic

variable [FloorRing K] {n s : ℕ} {β : K}

/-- **Theorem 3(b), general form.** Let `n ≥ n₂(β)` and let `s` be such that `hs`, `(1 - k)s`,
`as` and `(1 - e)s` are whole numbers. Then the conditions of Theorem 3(a) hold for `n` if and only
if they hold for `n + s`. -/
theorem pureCond_shift (hβ : 0 < β) (hn : n2 β ≤ n) {dX dY dA dE : ℕ}
    (hdX : (dX : K) = β * s / ((1 + β) * (2 + β))) (hdY : (dY : K) = s / (1 + β))
    (hdA : (dA : K) = 2 * β * s / ((2 + β) * ((1 + β) * (2 + β))))
    (hdE : (dE : K) = 2 * s / ((1 + β) * (2 + β))) :
    PureCond n β ↔ PureCond (n + s) β := by
  have hn0 : n0 β ≤ n := (n0_le_n2 β).trans hn
  have hn0' : n0 β ≤ (n + s : ℕ) := hn0.trans (by exact_mod_cast Nat.le_add_right n s)
  have hp : (0 : K) < 1 + β := by linarith
  have hq : (0 : K) < 2 + β := by linarith
  -- the relations between the shifts
  have rY : dY = dE + dX := by
    have : (dY : K) = dE + dX := by rw [hdY, hdE, hdX]; field_simp
    exact_mod_cast this
  have rs : 2 * dX + dY ≤ s := by
    have : ((2 * dX + dY : ℕ) : K) ≤ s := by
      push_cast
      rw [hdX, hdY]
      have : 2 * (β * s / ((1 + β) * (2 + β))) + s / (1 + β) =
          s - β ^ 2 * s / ((1 + β) * (2 + β)) := by field_simp; ring
      rw [this]
      have : 0 ≤ β ^ 2 * s / ((1 + β) * (2 + β)) := by positivity
      linarith
    exact_mod_cast this
  have rA : dA ≤ dX := by
    have : (dA : K) ≤ dX := by
      rw [hdA, hdX]
      have : β * s / ((1 + β) * (2 + β)) - 2 * β * s / ((2 + β) * ((1 + β) * (2 + β))) =
          β ^ 2 * s / ((2 + β) * ((1 + β) * (2 + β))) := by field_simp; ring
      have : 0 ≤ β ^ 2 * s / ((2 + β) * ((1 + β) * (2 + β))) := by positivity
      linarith
    exact_mod_cast this
  have rE : β * dE = (2 + β) * dA := by rw [hdE, hdA]; field_simp
  have rW : β * (2 * dX) = 2 * ((s - 2 * dX - dY : ℕ) : K) := by
    rw [Nat.cast_sub (show dY ≤ s - 2 * dX by omega), Nat.cast_sub (show 2 * dX ≤ s by omega)]
    push_cast; rw [hdX, hdY]; field_simp; ring
  -- `μ`, `ν` and their whole parts for `n + s`
  have hμ0 : 0 ≤ mu n β := by have := (hyp_of_le hβ hn0).hμ1; linarith
  have hν0 : 0 ≤ nu n β := by
    unfold nu; have : (1 : K) ≤ n := by have := (groups hβ hn0).2.2; exact_mod_cast (by omega)
    exact div_nonneg (by linarith) hp.le
  have eμ : mu (n + s) β = mu n β + dX := by rw [hdX]; unfold mu; push_cast; field_simp; ring
  have eν : nu (n + s) β = nu n β + dY := by rw [hdY]; unfold nu; push_cast; field_simp; ring
  have eX : ⌊mu (n + s) β⌋₊ = ⌊mu n β⌋₊ + dX := by rw [eμ, Nat.floor_add_natCast hμ0]
  have eY : ⌊nu (n + s) β⌋₊ = ⌊nu n β⌋₊ + dY := by rw [eν, Nat.floor_add_natCast hν0]
  have eφ : mu (n + s) β - ⌊mu (n + s) β⌋₊ = mu n β - ⌊mu n β⌋₊ := by
    rw [eX, eμ]; push_cast; ring
  have eψ : nu (n + s) β - ⌊nu (n + s) β⌋₊ = nu n β - ⌊nu n β⌋₊ := by
    rw [eY, eν]; push_cast; ring
  obtain ⟨N1, N2, N3, N4⟩ := n2_facts hβ hn
  have h := hyp_of_le hβ hn0
  have h' := hyp_of_le hβ hn0'
  unfold PureCond
  rw [eφ, eψ, eX, eY]
  rw [eX, eY] at h'
  set X := ⌊mu n β⌋₊
  set Y := ⌊nu n β⌋₊
  constructor
  · -- forward: the shift keeps the conditions
    rintro ⟨bL, kM, bH, a1, a2, hg⟩
    obtain ⟨-, hk, g1, g2, -, -⟩ := good_bounds h hg rfl rfl
    have p2 : 1 ≤ kM := by
      have : (1 : K) ≤ kM := by linarith
      exact_mod_cast this
    have p1 : 1 ≤ n - Y - X - 2 - kM := by
      have : (1 : K) ≤ ((n - Y - X - 2 - kM : ℕ) : K) := by linarith
      exact_mod_cast this
    exact ⟨_, _, _, _, _, (good_shift hg.1 p1 p2 (by omega) rA rY rs rE rW).1 hg⟩
  · -- backward: the bounds for `n + s` leave room to take the shift off
    rintro ⟨bL', kM', bH', a1, a2, hg⟩
    obtain ⟨-, hk, g1, g2, g3, g4⟩ := good_bounds h' hg (by rw [eμ]; push_cast; ring)
      (by rw [eν]; push_cast; ring)
    rw [eμ] at g1 g2
    rw [eμ, eν] at g3 g4
    have hv' := hg.1
    have := hv'.kM_le; have := hv'.bH_le
    have k1 : dX + 1 ≤ kM' := by
      have : ((dX + 1 : ℕ) : K) ≤ kM' := by push_cast; linarith
      exact_mod_cast this
    have k2 : (s - 2 * dX - dY) + 1 ≤ n + s - (Y + dY) - (X + dX) - 2 - kM' := by
      have e : ((s - 2 * dX - dY : ℕ) : K) = β * dX := by linarith [rW]
      have : ((s - 2 * dX - dY : ℕ) : K) + 1 ≤
          ((n + s - (Y + dY) - (X + dX) - 2 - kM' : ℕ) : K) := by
        rw [e]; linarith
      exact_mod_cast this
    have k3 : dE + 1 ≤ bH' := by
      have : ((dE + 1 : ℕ) : K) ≤ bH' := by
        push_cast
        have : (dE : K) < bH' := by
          have e : (dY : K) - dX = dE := by rw [rY]; push_cast; ring
          linarith
        have : (dE : ℕ) < bH' := by exact_mod_cast this
        exact_mod_cast (show dE + 1 ≤ bH' by omega)
      exact_mod_cast this
    obtain ⟨kM, rfl⟩ : ∃ k, kM' = k + dX := ⟨kM' - dX, by omega⟩
    obtain ⟨bH, rfl⟩ : ∃ b, bH' = b + dE := ⟨bH' - dE, by omega⟩
    have hz := hg.2.2.2.1
    have hbL : dA + 1 ≤ bL' := by
      have : (2 + β) * (bL' : K) = β * ((bH + dE : ℕ) : K) := hz.symm
      push_cast at this
      have hb1 : (1 : K) ≤ bH := by exact_mod_cast (show 1 ≤ bH by omega)
      have : (2 + β) * (dA : K) < (2 + β) * bL' := by
        linarith [mul_le_mul_of_nonneg_left hb1 hβ.le]
      have : (dA : K) < bL' := lt_of_mul_lt_mul_left this hq.le
      have : dA < bL' := by exact_mod_cast this
      omega
    obtain ⟨bL, rfl⟩ : ∃ b, bL' = b + dA := ⟨bL' - dA, by omega⟩
    -- `b_L ≤ μ - 1 < ⌊μ⌋`
    have hbX : bL ≤ X := by
      have e1 : (2 + β) * (bL : K) = β * bH := by
        have := hz; push_cast at this; linear_combination -this + rE
      have e2 : (bH : K) ≤ nu n β - mu n β + (2 + 3 * β) / (2 + 2 * β) := by
        push_cast at g4
        have e : (dY : K) - dX = dE := by rw [rY]; push_cast; ring
        linarith
      have : (2 + β) * (bL : K) ≤ (2 + β) * (mu n β - 1) := by
        rw [e1]; linarith [mul_le_mul_of_nonneg_left e2 hβ.le]
      have : (bL : K) ≤ mu n β - 1 := le_of_mul_le_mul_left this hq
      have : (bL : K) < X := by linarith [h.hX']
      exact_mod_cast this.le
    have hb0 : 1 ≤ bL := by
      have e1 : (2 + β) * (bL : K) = β * bH := by
        have := hz; push_cast at this; linear_combination -this + rE
      have : (0 : K) < bL := by
        have : (0 : K) < (2 + β) * bL := by
          rw [e1]; exact mul_pos hβ (by exact_mod_cast (show 0 < bH by omega))
        exact pos_of_mul_pos_right this hq.le
      exact_mod_cast this
    obtain ⟨g01, g02, g03⟩ := groups hβ hn0
    have hv : CValid n X Y bL kM bH a1 a2 :=
      ⟨g01, g02, g03, by have := ind_le a1 .B; omega, by have := ind_le a1 .B; omega,
        by omega, by omega, hv'.a2_ne⟩
    exact ⟨bL, kM, bH, a1, a2,
      (good_shift hv (by omega) (by omega) (by omega) rA rY rs rE rW).2 hg⟩

/-- **Theorem 3(c), general form.** If `μ`, `ν` and `2μ/(2+β)` are whole numbers, the canonical
strategy that checks and folds at `d₁` and checks and calls at `d₂`, with `b_L = 2μ/(2+β)`,
`k_M = μ - 1` and `b_H = ν - μ`, meets the conditions of Theorem 3(a). -/
theorem pureCond_of_whole (hβ : 0 < β) (hn : n0 β ≤ n) (h1 : mu n β = ⌊mu n β⌋₊)
    (h2 : nu n β = ⌊nu n β⌋₊) {b : ℕ} (h3 : (2 + β) * b = 2 * mu n β) :
    Good n β ⌊mu n β⌋₊ ⌊nu n β⌋₊ (mu n β - ⌊mu n β⌋₊) (nu n β - ⌊nu n β⌋₊) b (⌊mu n β⌋₊ - 1)
      (⌊nu n β⌋₊ - ⌊mu n β⌋₊) .F .K := by
  have h := hyp_of_le hβ hn
  obtain ⟨g1, g2, g3⟩ := groups hβ hn
  have hr := rest_eq h
  have hμν := h.hμν
  rw [h1, h2] at hr hμν
  rw [h1] at h3
  rw [sub_eq_zero.2 h1, sub_eq_zero.2 h2]
  set X := ⌊mu n β⌋₊
  set Y := ⌊nu n β⌋₊
  have hq : (0 : K) < 2 + β := by linarith
  have hX1 : (1 : K) ≤ X := by exact_mod_cast g1
  have hXY : X ≤ Y := by
    have : β * (X : K) ≤ β * Y := by nlinarith
    exact_mod_cast le_of_mul_le_mul_left this hβ
  have hbX : b ≤ X := by
    have : (2 + β) * (b : K) ≤ (2 + β) * X := by nlinarith
    exact_mod_cast le_of_mul_le_mul_left this hq
  have hF : ((n - Y - X - 2 - (X - 1) : ℕ) : K) = β * X := by
    have : (1 : K) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpos : (0 : K) < (n : K) - Y - 2 * X - 1 := by nlinarith
    have : Y + 2 * X + 1 < n := by
      have : ((Y + 2 * X + 1 : ℕ) : K) < n := by push_cast; linarith
      exact_mod_cast this
    rw [show n - Y - X - 2 - (X - 1) = n - (Y + 2 * X + 1) by omega, Nat.cast_sub (by omega)]
    push_cast; linarith
  have hF1 : 1 ≤ n - Y - X - 2 - (X - 1) := by
    have : Y + 2 * X + 1 < n := by
      have : (0 : K) < ((n - Y - X - 2 - (X - 1) : ℕ) : K) := by rw [hF]; positivity
      have : 0 < n - Y - X - 2 - (X - 1) := by exact_mod_cast this
      omega
    omega
  have hv : CValid n X Y b (X - 1) (Y - X) .F .K :=
    ⟨g1, g2, g3, by simp [Act.ind]; exact hbX, by simp [Act.ind], by omega, by omega,
      by decide⟩
  have hH : Y - (Y - X) = X := by omega
  unfold Good
  refine ⟨hv, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · rw [Nat.cast_sub hXY]; linear_combination -h3 - hμν
  · unfold Crit CritW
    rw [hH, hF, ipos_of_pos hF1, ipos_of_pos g1, Nat.cast_sub g1]
    have ip := ipos_le (K := K) (X - 1)
    have ip0 : (0 : K) ≤ ipos (X - 1) := by unfold ipos; split_ifs <;> norm_num
    simp only [Act.ind, sub_self, lt_irrefl, IsEmpty.forall_iff, true_and, forall_const]
    norm_num
    refine ⟨by linarith, by linarith, by linarith, by nlinarith, by linarith, hβ.le⟩

end periodic

end Kuhn

namespace Kuhn

section rational

/-- The thresholds `a, g, e, h, k` of the continuous game. -/
def tA (β : ℚ) : ℚ := 2 * β / ((2 + β) * ((1 + β) * (2 + β)))
def tG (β : ℚ) : ℚ := β / (2 + β)
def tE (β : ℚ) : ℚ := β * (3 + β) / ((1 + β) * (2 + β))
def tH (β : ℚ) : ℚ := β / ((1 + β) * (2 + β))
def tK (β : ℚ) : ℚ := β / (1 + β)

/-- `L(β)`, the least common denominator of the five thresholds. -/
def Lper (β : ℚ) : ℕ :=
  Nat.lcm (tA β).den (Nat.lcm (tG β).den (Nat.lcm (tE β).den (Nat.lcm (tH β).den (tK β).den)))

lemma whole_of_den {q : ℚ} (hq : 0 ≤ q) {m : ℕ} (hd : q.den ∣ m) : ∃ k : ℕ, (k : ℚ) = q * m := by
  have h := (fract_mul_nat_eq_zero q m).2 hd
  rw [← Int.self_sub_floor, sub_eq_zero] at h
  exact ⟨⌊q * m⌋₊, by rw [← floor_cast (by positivity)]; exact h.symm⟩

lemma dvd_Lper (β : ℚ) : (tA β).den ∣ Lper β ∧ (tE β).den ∣ Lper β ∧ (tH β).den ∣ Lper β ∧
    (tK β).den ∣ Lper β := by
  unfold Lper
  refine ⟨Nat.dvd_lcm_left _ _, ?_, ?_, ?_⟩
  · exact (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  · exact ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  · exact ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))

/-- The whole numbers `a m`, `(1 - e) m`, `h m` and `(1 - k) m` for `L(β) ∣ m`. -/
lemma wholes {β : ℚ} (hβ : 0 < β) {m : ℕ} (hm : Lper β ∣ m) :
    ∃ dA dE dX dY : ℕ, (dX : ℚ) = β * m / ((1 + β) * (2 + β)) ∧ (dY : ℚ) = m / (1 + β) ∧
      (dA : ℚ) = 2 * β * m / ((2 + β) * ((1 + β) * (2 + β))) ∧
      (dE : ℚ) = 2 * m / ((1 + β) * (2 + β)) := by
  obtain ⟨d1, d2, d3, d4⟩ := dvd_Lper β
  have hp : (0 : ℚ) < 1 + β := by linarith
  have hq : (0 : ℚ) < 2 + β := by linarith
  obtain ⟨dA, hA⟩ := whole_of_den (q := tA β) (by unfold tA; positivity) (d1.trans hm)
  obtain ⟨eS, hE⟩ := whole_of_den (q := tE β) (by unfold tE; positivity) (d2.trans hm)
  obtain ⟨dX, hX⟩ := whole_of_den (q := tH β) (by unfold tH; positivity) (d3.trans hm)
  obtain ⟨kS, hK⟩ := whole_of_den (q := tK β) (by unfold tK; positivity) (d4.trans hm)
  have hk : kS ≤ m := by
    have : (kS : ℚ) ≤ m := by
      rw [hK]; unfold tK
      have : β / (1 + β) ≤ 1 := by rw [div_le_one hp]; linarith
      have : (0 : ℚ) ≤ m := by positivity
      nlinarith
    exact_mod_cast this
  have he : eS ≤ m := by
    have : (eS : ℚ) ≤ m := by
      rw [hE]; unfold tE
      have : β * (3 + β) / ((1 + β) * (2 + β)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have : (0 : ℚ) ≤ m := by positivity
      nlinarith
    exact_mod_cast this
  refine ⟨dA, m - eS, dX, m - kS, ?_, ?_, ?_, ?_⟩
  · rw [hX]; unfold tH; ring
  · rw [Nat.cast_sub hk, hK]; unfold tK; field_simp; ring
  · rw [hA]; unfold tA; ring
  · rw [Nat.cast_sub he, hE]; unfold tE; field_simp; ring

variable {β : ℚ}

/-- **Theorem 3(b).** For a rational bet and `n, n' ≥ n₂(β)` with `n ≡ n' (mod L(β))`, the first
player has an optimal strategy without randomisation for `n` cards if and only if they have one
for `n'` cards. -/
theorem theorem3b (hβ : 0 < β) {n n' : ℕ} (hn : n2 β ≤ n) (hn' : n2 β ≤ n')
    (hmod : n ≡ n' [MOD Lper β]) :
    (∃ x : First ℚ, IsPure1 n x ∧ OptX n β x) ↔ (∃ x : First ℚ, IsPure1 n' x ∧ OptX n' β x) := by
  rw [theorem3a hβ ((n0_le_n2 β).trans hn), theorem3a hβ ((n0_le_n2 β).trans hn')]
  have key : ∀ a b : ℕ, n2 β ≤ a → a ≤ b → a ≡ b [MOD Lper β] → (PureCond a β ↔ PureCond b β) := by
    intro a b ha hab hm
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hab).1 hm
    obtain ⟨dA, dE, dX, dY, hX, hY, hA, hE⟩ := wholes hβ (dvd_refl (Lper β) |>.mul_right j)
    rw [show b = a + Lper β * j by omega]
    exact pureCond_shift hβ ha hX hY hA hE
  rcases le_total n n' with h | h
  · exact key n n' hn h hmod
  · exact (key n' n hn' h hmod.symm).symm

/-- **Theorem 3(c).** For a rational bet and `n ≥ n₀(β)` with `n ≡ 1 (mod L(β))`, the first player
has an optimal strategy without randomisation. -/
theorem theorem3c (hβ : 0 < β) {n : ℕ} (hn : n0 β ≤ n) (hL : Lper β ∣ n - 1) :
    ∃ x : First ℚ, IsPure1 n x ∧ OptX n β x := by
  have hn1 : 1 ≤ n := by have := (groups hβ hn).2.2; omega
  obtain ⟨dA, dE, dX, dY, hX, hY, hA, hE⟩ := wholes hβ hL
  rw [Nat.cast_sub hn1, Nat.cast_one] at hX hY hA
  have em : mu n β = dX := by rw [hX]; rfl
  have en : nu n β = dY := by rw [hY]; rfl
  refine (theorem3a hβ hn).2 ⟨_, _, _, _, _, pureCond_of_whole hβ hn
    (by rw [em, Nat.floor_natCast]) (by rw [en, Nat.floor_natCast]) (b := dA) ?_⟩
  rw [hA, em, hX]; field_simp

end rational

end Kuhn
