import KuhnLean.VNGeneral.StripCommon

/-!
# Theorem `thm:worth`(c), rational bets: `W₁(n)` is bounded

Notation of `StripCommon` (Section 6 of the paper): `cc n = c = n - 1/2`, `DD b = D = (b+1)(b+4)`,
`mm b p t = m = p + (b+2)t`, `ee n b p t = e = c - m`, `sig b p t = σ = bt - (b+2)p`,
`Q n b p t = bc² - D E(p,t)`, `omega b = ω`, `Delta b = Δ_b`, `Adm n b` the pairs of Theorem
`thm:strip`, and `W1 n b = n(n-1)(V(n) - V₁(n))`.

This file also has two facts used in (d) and (e):
* `neg_Delta_le_W1`: `W₁(n) ≥ -Δ_b` for `n > 2 + b/2`;
* `exists_pair_of_W1_le`: if `W₁(n) ≤ K` and `K₁ = D(K + Δ_b) < bc²/4`, an admissible pair has
  `ω|σ|(c-1) ≤ K₁` and `b((|e| - (b+2)/2)⁺)² ≤ K₁` (the first step of the paper's proof of (d)).

The "only if" half of (c) is in `WorthD.lean` (`worth_c`).
-/

namespace VNGeneral.WorthC

open VonNeumann VNGeneral.Strip VNGeneral.StripCommon

variable {b : ℝ}

lemma DD_pos (hb : 0 < b) : 0 < DD b := by unfold DD; positivity

lemma omega_pos (hb : 0 < b) : 0 < omega b := by unfold omega; positivity

/-- `Q_n ≥ 0`, hence `W₁(n) ≥ -Δ_b` for `n > 2 + b/2`. -/
theorem neg_Delta_le_W1 (hb : 0 < b) {n : ℕ} (hn : 2 + b / 2 < (n : ℝ)) : -Delta b ≤ W1 n b := by
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  obtain ⟨h1, -, h3⟩ := lemQ_c hb hn2
  have hc : (1 : ℝ) ≤ cc n := by unfold cc; linarith
  have hD := DD_pos hb
  have hQ : 0 ≤ b * cc n ^ 2 - DD b * V1 n b := by
    rcases h1.1 with h | ⟨x, hx, h⟩
    · rw [h]; positivity
    · rw [← h]
      refine le_trans ?_ (Q_lower hb hn2 hx).1
      exact le_min (by positivity) (mul_nonneg (mul_nonneg (omega_pos hb).le (abs_nonneg _))
        (by linarith))
  have := h3 hn
  have : 0 ≤ (b * cc n ^ 2 - DD b * V1 n b) / DD b := div_nonneg hQ hD.le
  linarith

/-- If `W₁(n) ≤ K` with `K₁ = D(K + Δ_b) < bc²/4` (and `n > 2 + b/2`), some admissible pair
has `ω|σ|(c-1) ≤ K₁` and `b((|e| - (b+2)/2)⁺)² ≤ K₁` (Lemma `lem:Q`(b), (c)). -/
theorem exists_pair_of_W1_le (hb : 0 < b) {n : ℕ} (hn : 2 + b / 2 < (n : ℝ)) {K : ℝ}
    (hK : W1 n b ≤ K) (hK1 : DD b * (K + Delta b) < b * cc n ^ 2 / 4) :
    ∃ x ∈ Adm n b, omega b * |sig b x.1 x.2| * (cc n - 1) ≤ DD b * (K + Delta b) ∧
      b * (max (|ee n b x.1 x.2| - (b + 2) / 2) 0) ^ 2 ≤ DD b * (K + Delta b) := by
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  obtain ⟨h1, -, h3⟩ := lemQ_c hb hn2
  have hD := DD_pos hb
  have hc : (1 : ℝ) ≤ cc n := by unfold cc; linarith
  set Qn := b * cc n ^ 2 - DD b * V1 n b
  have hQn : Qn ≤ DD b * (K + Delta b) := by
    have := h3 hn
    rw [div_sub' hD.ne', div_le_iff₀ hD] at this
    nlinarith
  have hbc : 0 < b * cc n ^ 2 := by positivity
  rcases h1.1 with h | ⟨x, hx, h⟩
  · exfalso; rw [h] at hQn; linarith
  · refine ⟨x, hx, ?_, ?_⟩
    · have := (Q_lower hb hn2 hx).1
      simp only at h
      rw [h, min_le_iff] at this
      rcases this with h' | h' <;> linarith
    · have := (Q_lower hb hn2 hx).2
      simp only at h
      rw [h, min_le_iff] at this
      rcases this with h' | h' <;> linarith

/-- `σ = 0` for the multiples of a pair with `(b+2)p₁ = bt₁`. -/
lemma sig_mul {p1 t1 : ℕ} (h : (b + 2) * p1 = b * t1) (s : ℕ) : sig b (s * p1) (s * t1) = 0 := by
  unfold sig; push_cast; linear_combination (-(s : ℝ)) * h

/-- `(b+4)(p+t) = 2m - σ`. -/
lemma pt_identity (p t : ℕ) : (b + 4) * ((p : ℝ) + t) = 2 * mm b p t - sig b p t := by
  unfold mm sig; ring

/-- **Theorem `thm:worth`(c)**, rational bets: if `b > 0` is rational, `W₁(n)` is bounded.
(The paper's bound `bL²/(4D)` is obtained here with `L = p₁ + (b+2)t₁` for `p₁ = u`,
`t₁ = u + 2v`, `b = u/v`; the lower bound is `-Δ_b` for `n > 2 + b/2`.) -/
theorem worth_c_rat (hb : 0 < b) (hrat : ¬ Irrational b) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → |W1 n b| ≤ K := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hrat
  have hr0 : 0 < r := by exact_mod_cast hr ▸ hb
  have hnum : 0 < r.num := Rat.num_pos.2 hr0
  set p1 := r.num.toNat
  set t1 := p1 + 2 * r.den
  have hp1 : 1 ≤ p1 := by omega
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hbv : b * r.den = p1 := by
    have : ((r.num.toNat : ℕ) : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [this, hr, Rat.cast_def]; field_simp
  have hpt : (b + 2) * p1 = b * t1 := by
    simp only [t1]; push_cast; linear_combination (-2) * hbv
  have hD := DD_pos hb
  set L : ℝ := p1 + (b + 2) * t1
  have hL : 0 < L := by positivity
  set N0 := ⌊2 + b / 2⌋₊
  set S0 := ∑ k ∈ Finset.range (N0 + 1), |W1 k b|
  refine ⟨b * L ^ 2 / (4 * DD b) + Delta b + S0, fun n hn => ?_⟩
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΔ : 0 ≤ Delta b := by unfold Delta; positivity
  have hBL : 0 ≤ b * L ^ 2 / (4 * DD b) := by positivity
  rcases le_or_gt n N0 with hnN | hnN
  · have : |W1 n b| ≤ S0 :=
      Finset.single_le_sum (f := fun k => |W1 k b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith
  have hn' : 2 + b / 2 < (n : ℝ) := by
    have := Nat.lt_floor_add_one (2 + b / 2)
    have h2 : ((N0 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN
    push_cast at h2; linarith
  have hlow := neg_Delta_le_W1 hb hn'
  have hup : W1 n b ≤ b * L ^ 2 / (4 * DD b) := by
    have hc : (3 / 2 : ℝ) ≤ cc n := by
      unfold cc; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rcases lt_or_ge (cc n) (L / 2) with hcL | hcL
    · refine (W1_le_bc2 hb hn).trans ?_
      rw [div_le_div_iff₀ hD (by positivity)]
      have : cc n ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hcL.le 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ b * DD b)]
    · set s := ⌊cc n / L + 1 / 2⌋₊
      have hs1 : 1 ≤ s := Nat.le_floor (by
        push_cast
        have : 1 / 2 ≤ cc n / L := by rw [le_div_iff₀ hL]; linarith
        linarith)
      have hsl : (s : ℝ) ≤ cc n / L + 1 / 2 := Nat.floor_le (by positivity)
      have hsu : cc n / L + 1 / 2 < s + 1 := Nat.lt_floor_add_one _
      have hcdiv : cc n / L * L = cc n := div_mul_cancel₀ _ hL.ne'
      have hm : mm b (s * p1) (s * t1) = s * L := by unfold mm; simp only [L]; push_cast; ring
      have he1 : |ee n b (s * p1) (s * t1)| ≤ L / 2 := by
        unfold ee; rw [hm, abs_le]; constructor <;> nlinarith
      have hσ := sig_mul hpt s
      have hadm : (s * p1, s * t1) ∈ Adm n b := by
        refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), Nat.one_le_iff_ne_zero.2 (by positivity),
          ?_, by simp only; rw [hσ]; linarith, by simp only; rw [hσ]; linarith⟩
        have hid := pt_identity (b := b) (s * p1) (s * t1)
        rw [hσ, hm] at hid
        have : ((s * p1 + s * t1 : ℕ) : ℝ) ≤ n := by
          have hsL : (s : ℝ) * L ≤ cc n + L / 2 := by nlinarith
          have : (b + 4) * (((s * p1 : ℕ) : ℝ) + ((s * t1 : ℕ) : ℝ)) ≤ (b + 4) * n := by
            rw [hid]; unfold cc at hcL hsL; nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) n)]
          push_cast at this ⊢
          exact le_of_mul_le_mul_left this (by linarith)
        exact_mod_cast this
      refine (W1_le_Q hb hn hadm).trans ?_
      simp only
      rw [Q_of_nonneg (by rw [hσ]), hσ, div_le_div_iff₀ hD (by positivity)]
      have : ee n b (s * p1) (s * t1) ^ 2 ≤ (L / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ b * DD b)]
  rw [abs_le]; constructor <;> linarith

end VNGeneral.WorthC
