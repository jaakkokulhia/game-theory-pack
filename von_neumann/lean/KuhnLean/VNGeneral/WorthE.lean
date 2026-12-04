import KuhnLean.VNGeneral.WorthD

/-!
# Theorem `thm:worth`(e): bounded partial quotients

Let `b > 0` be irrational and let `2/b` have bounded partial quotients.  The hypothesis is used
in the equivalent form `WorthCount.BadlyApprox (2/b)`: `|q(2/b) - r| ≥ c/q` for some `c > 0` and
all whole `q ≥ 1` (`worth_e`).  `worth_e_pq` states the theorem with bounded partial quotients
of `(GenContFract.of (2/b))`, under the classical hypothesis `H_boundedPQ_badlyApprox` that they
make a number badly approximable.

* `W₁(n) ≤ A n^{2/3}` for every `n ≥ 2` (`n^{2/3}` is `Real.rpow`);
* for every large `N`, `W₁(n) ≥ ε n^{2/3}` for at least half of the deck sizes `2 ≤ n ≤ N`
  (stated as `N ≤ 2 #{n ∈ [2, N] : ε n^{2/3} ≤ W₁(n)}`, slightly more than half of the `N - 1`
  deck sizes).
-/

namespace VNGeneral.WorthE

open Finset Filter Topology VonNeumann VNGeneral.Strip VNGeneral.StripCommon VNGeneral.WorthC
  VNGeneral.WorthCount VNGeneral.WorthD

variable {b : ℝ}

lemma cube_rpow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) : x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma one_le_rpow_third {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x ^ ((1 : ℝ) / 3) :=
  Real.one_le_rpow hx (by norm_num)

/-- `X ≤ N^{1/3}` once `X³ ≤ N` (`X ≥ 0`). -/
lemma le_rpow_third {X N : ℝ} (hX : 0 ≤ X) (h : X ^ 3 ≤ N) : X ≤ N ^ ((1 : ℝ) / 3) := by
  have hN : 0 ≤ N := (pow_nonneg hX 3).trans h
  by_contra hcon
  push Not at hcon
  have := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  rw [cube_rpow hN] at this
  linarith

/-- `p + t ≤ n` once `2|e| + |σ| ≤ 2c` (from `(b+4)(p+t) = 2m - σ`). -/
lemma pt_le_of (hb : 0 < b) {n pn tn : ℕ}
    (h : 2 * |ee n b pn tn| + |sig b pn tn| ≤ 2 * cc n) : pn + tn ≤ n := by
  have hid := pt_identity (b := b) pn tn
  have h1 := neg_abs_le (ee n b pn tn)
  have h2 := neg_abs_le (sig b pn tn)
  have hm : mm b pn tn = cc n - ee n b pn tn := by unfold ee; ring
  have hcn : cc n = (n : ℝ) - 1 / 2 := rfl
  have h3 : (b + 4) * ((pn : ℝ) + tn) ≤ 4 * n := by linarith
  have h4 : (4 : ℝ) * n ≤ (b + 4) * n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have := le_of_mul_le_mul_left (h3.trans h4) (by linarith)
  exact_mod_cast this

/-- The final estimate of the upper bound: `Q ≤ (b A₂² + (b+1)(b+2)² C₁ (2 + A₁)) h²`. -/
lemma upper_core (hb : 0 < b) {n pn tn : ℕ} {h C1 A1 : ℝ} (hh : 1 ≤ h) (hn3 : h ^ 3 = n)
    (hσh : |sig b pn tn| * h ≤ (b + 2) * C1) (heA : |ee n b pn tn| ≤ A1 * h) (hA1 : 0 ≤ A1)
    (hadm : (pn, tn) ∈ Adm n b) (hn2 : 2 ≤ n) :
    W1 n b ≤ (b * (A1 + (b + 2) / 2) ^ 2 + (b + 1) * (b + 2) ^ 2 * C1 * (2 + A1)) / DD b * h ^ 2 := by
  have hD := DD_pos hb
  refine (W1_le_Q hb hn2 hadm).trans ?_
  simp only
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD]
  refine (Q_upper hb (by omega) hadm.2.2.2.1).trans ?_
  set e := |ee n b pn tn|
  set σ := |sig b pn tn|
  have he0 : 0 ≤ e := abs_nonneg _
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have hA2 : e + (b + 2) / 2 ≤ (A1 + (b + 2) / 2) * h := by nlinarith
  have hsq : (e + (b + 2) / 2) ^ 2 ≤ ((A1 + (b + 2) / 2) * h) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA2 2
  have hc3 : cc n ≤ h ^ 3 := by unfold cc; rw [hn3]; linarith
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have hh3 : h ≤ h ^ 3 := by
    have := mul_le_mul_of_nonneg_left hh2 (by linarith : (0 : ℝ) ≤ h)
    have e : h * h ^ 2 = h ^ 3 := by ring
    linarith
  have h13 : 1 ≤ h ^ 3 := le_trans hh hh3
  have hcb : cc n + e + 1 ≤ (2 + A1) * h ^ 3 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hcb (by positivity : (0 : ℝ) ≤ (b + 1) * (b + 2) * σ)
  have h2 : (b + 1) * (b + 2) * σ * ((2 + A1) * h ^ 3) =
      (b + 1) * (b + 2) * (2 + A1) * h ^ 2 * (σ * h) := by ring
  have h3 := mul_le_mul_of_nonneg_left hσh
    (by positivity : (0 : ℝ) ≤ (b + 1) * (b + 2) * (2 + A1) * h ^ 2)
  have h4 := mul_le_mul_of_nonneg_left hsq hb.le
  have h5 : b * ((A1 + (b + 2) / 2) * h) ^ 2 = b * (A1 + (b + 2) / 2) ^ 2 * h ^ 2 := by ring
  have h6 : (b + 1) * (b + 2) * (2 + A1) * h ^ 2 * ((b + 2) * C1) =
      (b + 1) * (b + 2) ^ 2 * C1 * (2 + A1) * h ^ 2 := by ring
  nlinarith

/-! ### The upper bound -/

/-- For large `n` (`h = n^{1/3} ≥ h₀`), `W₁(n) ≤ A' h²`. -/
theorem upper_eventually (hb : 0 < b) (hbad : BadlyApprox (b / (b + 2))) :
    ∃ A' h0 : ℝ, 1 ≤ h0 ∧ ∀ n : ℕ, h0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) →
      W1 n b ≤ A' * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  obtain ⟨c0, hc0, hbad⟩ := hbad
  set α := b / (b + 2)
  have hα0 : 0 < α := by positivity
  have hD := DD_pos hb
  have hb2 : 0 < b + 2 := by linarith
  set C1 := 1 / (2 * c0) + 1
  have hC1 : 1 ≤ C1 := by have : 0 < 1 / (2 * c0) := by positivity
                          linarith
  set A1 := 3 * DD b / (b + 2) + C1
  set A2 := A1 + (b + 2) / 2
  set L1 := DD b * (4 + (1 + C1) / α) / (b + 2) + 3 * DD b / (b + 2) + (b + 4) * C1 + 2
  have hL1 : 2 ≤ L1 := by
    have : 0 ≤ DD b * (4 + (1 + C1) / α) / (b + 2) := by positivity
    have : 0 ≤ 3 * DD b / (b + 2) := by positivity
    have : 0 ≤ (b + 4) * C1 := by positivity
    linarith
  set h0 := max ((b + 2) * C1 / b) (L1 + 1)
  refine ⟨(b * A2 ^ 2 + (b + 1) * (b + 2) ^ 2 * C1 * (2 + A1)) / DD b, h0,
    le_trans (by linarith) (le_max_right _ _), fun n hn => ?_⟩
  set h := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hh1 : (b + 2) * C1 / b ≤ h := (le_max_left _ _).trans hn
  have hh2 : L1 + 1 ≤ h := (le_max_right _ _).trans hn
  have hh : 1 ≤ h := by linarith
  have hn3 : h ^ 3 = n := cube_rpow (Nat.cast_nonneg n)
  -- `c ≥ L₁ h`
  have hcL : L1 * h ≤ cc n := by
    unfold cc; rw [← hn3]
    have : L1 + 1 / 2 ≤ h ^ 2 := by nlinarith
    nlinarith
  have hc0' : (0 : ℝ) ≤ cc n := le_trans (by positivity) hcL
  -- the window
  set H := ⌈h⌉₊
  have hH1 : h ≤ H := Nat.le_ceil h
  have hH2 : (H : ℝ) < h + 1 := Nat.ceil_lt_add_one (by linarith)
  have hH0 : 0 < H := by
    have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  set w := (b + 2) * cc n / DD b
  set T0 := ⌊w⌋
  obtain ⟨t, p, ht1, ht2, htp⟩ := exists_near hc0 hbad H hH0 (T0 - H)
  have hT0 : (T0 : ℝ) ≤ w := Int.floor_le w
  have hT0' : w < T0 + 1 := Int.lt_floor_add_one w
  have hwdef : w = (b + 2) * cc n / DD b := rfl
  clear_value T0 w H h
  have htR1 : (T0 : ℝ) - H < t := by exact_mod_cast ht1
  have htR2 : (t : ℝ) ≤ T0 := by
    have : t ≤ T0 := by omega
    exact_mod_cast this
  have htp' : |(t : ℝ) * α - p| ≤ C1 / h := by
    refine htp.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have htw1 : w - h - 2 < t := by linarith
  -- largeness: `w - h - 2 ≥ (1 + C₁)/α + 1`
  have hwbig : (1 + C1) / α + 1 ≤ w - h - 2 := by
    have : DD b * (4 + (1 + C1) / α) / (b + 2) * h ≤ cc n := by
      refine le_trans ?_ hcL
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have : 0 ≤ 3 * DD b / (b + 2) := by positivity
      have : 0 ≤ (b + 4) * C1 := by positivity
      linarith
    have hw : w * (DD b / (b + 2)) = cc n := by rw [hwdef]; field_simp
    have : (4 + (1 + C1) / α) * h ≤ w := by
      have e1 : DD b * (4 + (1 + C1) / α) / (b + 2) * h =
          (4 + (1 + C1) / α) * h * (DD b / (b + 2)) := by ring
      rw [e1, ← hw] at this
      exact le_of_mul_le_mul_right this (by positivity)
    have : 0 ≤ (1 + C1) / α := by positivity
    nlinarith
  have htα : 1 + C1 ≤ (t : ℝ) * α := by
    have : (1 + C1) / α ≤ t := by linarith
    rwa [div_le_iff₀ hα0] at this
  have hC1h : C1 / h ≤ C1 := div_le_self (by linarith) hh
  have hp1 : (1 : ℝ) ≤ p := by
    have := (abs_le.1 htp').2; linarith
  have ht1' : (1 : ℝ) ≤ t := by
    have : 0 ≤ (1 + C1) / α := by positivity
    linarith
  obtain ⟨tn, htn⟩ : ∃ tn : ℕ, (tn : ℝ) = t :=
    ⟨t.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0:ℝ) ≤ t))⟩
  obtain ⟨pn, hpn⟩ : ∃ pn : ℕ, (pn : ℝ) = p :=
    ⟨p.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0:ℝ) ≤ p))⟩
  -- `σ` and `e`
  have hσ : |sig b pn tn| ≤ (b + 2) * C1 / h := by
    rw [sig_eq hb, htn, hpn, abs_mul, abs_of_pos hb2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left htp' hb2.le
  have hσh : |sig b pn tn| * h ≤ (b + 2) * C1 := by
    rwa [le_div_iff₀ (by linarith)] at hσ
  have hσb : |sig b pn tn| ≤ b := by
    refine hσ.trans ?_
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hb] at hh1; linarith
  have hσC : |sig b pn tn| ≤ (b + 2) * C1 := by
    refine hσ.trans ?_; rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos hb2 (by linarith : (0:ℝ) < C1)]
  have hmσ : (b + 2) * mm b pn tn = DD b * tn - sig b pn tn := by unfold mm DD sig; ring
  have hee : ee n b pn tn = DD b / (b + 2) * (w - t) + sig b pn tn / (b + 2) := by
    unfold ee
    have : mm b pn tn = (DD b * tn - sig b pn tn) / (b + 2) := by
      rw [eq_div_iff hb2.ne', mul_comm]; exact hmσ
    rw [this, htn, hwdef]; field_simp; ring
  have hwt0 : 0 ≤ w - t := by linarith
  have hwt1 : w - t ≤ h + 2 := by linarith
  have he : |ee n b pn tn| ≤ DD b * (h + 2) / (b + 2) + C1 := by
    rw [hee]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hwt0, abs_div, abs_of_pos hb2]
    have h1 : DD b / (b + 2) * (w - t) ≤ DD b / (b + 2) * (h + 2) :=
      mul_le_mul_of_nonneg_left hwt1 (by positivity)
    have h2 : |sig b pn tn| / (b + 2) ≤ C1 := by
      rw [div_le_iff₀ hb2]; linarith [hσC]
    have : DD b / (b + 2) * (h + 2) = DD b * (h + 2) / (b + 2) := by ring
    linarith
  have heA : |ee n b pn tn| ≤ A1 * h := by
    refine he.trans ?_
    have : DD b * (h + 2) / (b + 2) ≤ 3 * DD b / (b + 2) * h := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb2]
      have := mul_le_mul_of_nonneg_left (show h + 2 ≤ 3 * h by linarith) hD.le
      linarith
    have h2 : C1 ≤ C1 * h := by
      have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ C1); linarith
    calc DD b * (h + 2) / (b + 2) + C1 ≤ 3 * DD b / (b + 2) * h + C1 * h := by linarith
      _ = A1 * h := by simp only [A1]; ring
  -- admissibility
  have hpt : pn + tn ≤ n := by
    apply pt_le_of hb
    have h1 : 2 * (DD b * (h + 2) / (b + 2)) ≤ 6 * DD b / (b + 2) * h := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb2]
      have := mul_le_mul_of_nonneg_left (show h + 2 ≤ 3 * h by linarith) hD.le
      linarith
    have h2 : (3 * DD b / (b + 2) + (b + 4) * C1) * h ≤ cc n := by
      refine le_trans ?_ hcL
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have : 0 ≤ DD b * (4 + (1 + C1) / α) / (b + 2) := by positivity
      simp only [L1]; linarith
    have h3 : (b + 2) * C1 ≤ (b + 2) * C1 * h := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ (b + 2) * C1); linarith
    have h4 : 2 * C1 ≤ 2 * C1 * h := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * C1); linarith
    have e1 : 2 * ((3 * DD b / (b + 2) + (b + 4) * C1) * h) =
        6 * DD b / (b + 2) * h + (b + 2) * C1 * h + 2 * C1 * h + (b + 4) * C1 * h := by ring
    have : 0 ≤ (b + 4) * C1 * h := by positivity
    linarith
  have hadm : (pn, tn) ∈ Adm n b := by
    refine ⟨by exact_mod_cast (hpn ▸ hp1 : (1 : ℝ) ≤ pn), by exact_mod_cast (htn ▸ ht1' : (1 : ℝ) ≤ tn),
      hpt, ?_, ?_⟩ <;> simp only
    · have := neg_abs_le (sig b pn tn); linarith
    · exact (le_abs_self _).trans hσb
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by
      have : 2 * h ≤ L1 * h := mul_le_mul_of_nonneg_right hL1 (by linarith)
      have : (2 : ℝ) ≤ cc n := by linarith
      unfold cc at this; linarith
    exact_mod_cast this
  have := upper_core hb hh hn3 hσh heA (by simp only [A1]; positivity) hadm hn2
  simp only [A2]; exact this

/-- **Theorem `thm:worth`(e)**, upper bound: `W₁(n) ≤ A n^{2/3}` for every `n ≥ 2`. -/
theorem worth_e_upper (hb : 0 < b) (hbad : BadlyApprox (b / (b + 2))) :
    ∃ A > 0, ∀ n : ℕ, 2 ≤ n → W1 n b ≤ A * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨A', h0, hh0, hA'⟩ := upper_eventually hb hbad
  have hD := DD_pos hb
  refine ⟨max A' (b * h0 ^ 6 / DD b) + 1, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [rpow_two_thirds hn0]
  set h := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hh : 1 ≤ h := one_le_rpow_third (by exact_mod_cast (by omega : 1 ≤ n))
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  rcases le_or_gt h0 h with hle | hlt
  · refine (hA' n hle).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [le_max_left A' (b * h0 ^ 6 / DD b)]
  · have hn3 : h ^ 3 = n := cube_rpow hn0
    have hc : cc n ^ 2 ≤ h0 ^ 6 := by
      have h1 : (0 : ℝ) ≤ cc n := by
        unfold cc; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h2 : cc n ≤ h0 ^ 3 := by
        unfold cc; rw [← hn3]
        have := pow_le_pow_left₀ (by linarith) hlt.le 3
        linarith
      calc cc n ^ 2 ≤ (h0 ^ 3) ^ 2 := pow_le_pow_left₀ h1 h2 2
        _ = h0 ^ 6 := by ring
    refine (W1_le_bc2 hb hn).trans ?_
    have h1 : b * cc n ^ 2 / DD b ≤ b * h0 ^ 6 / DD b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb.le) hD.le
    have h2 : b * h0 ^ 6 / DD b ≤ max A' (b * h0 ^ 6 / DD b) + 1 := by
      linarith [le_max_right A' (b * h0 ^ 6 / DD b)]
    have h3 : 0 ≤ max A' (b * h0 ^ 6 / DD b) + 1 := by
      have : 0 ≤ b * h0 ^ 6 / DD b := by positivity
      linarith [le_max_right A' (b * h0 ^ 6 / DD b)]
    nlinarith

/-! ### The lower bound -/

/-- `x ≤ R` from `b x² ≤ b R²` (`x, R ≥ 0`). -/
lemma le_of_sq_le (hb : 0 < b) {x R : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (h : b * x ^ 2 ≤ b * R ^ 2) :
    x ≤ R := by
  have : x ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left h hb
  exact (pow_le_pow_iff_left₀ hx hR (by norm_num)).1 this

/-- **The count of the lower bound.**  With `X = N^{1/3}`, `ε = κ²` and the listed largeness
conditions, at most `N/8` deck sizes `N/8 ≤ n ≤ N` have `W₁(n) ≤ ε X²`. -/
lemma count_hi (hb : 0 < b) {c0 κ s : ℝ} (hc0 : 0 < c0)
    (hbad : ∀ q : ℕ, 0 < q → ∀ r : ℤ, c0 / q ≤ |(q : ℝ) * (b / (b + 2)) - r|)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hs1 : 1 ≤ s) (hs : 2 * DD b ≤ b * s ^ 2)
    (hκ : κ ≤ omega b * (b + 2) * c0 / (10240 * DD b * s))
    {N : ℕ} {X : ℝ} (hX : X ^ 3 = N) (hX1 : 1 ≤ X)
    (hc1 : Delta b ≤ κ ^ 2 * X ^ 2)
    (hc2 : 128 * DD b * κ ^ 2 / (omega b * (b + 2)) * (1 + 1 / c0) ≤ X)
    (hc3 : b + 3 ≤ κ * s * X)
    (hc4 : omega b * (b + 2) * c0 / (128 * DD b * κ ^ 2) ≤ X)
    (hN24 : 24 ≤ (N : ℝ)) (hNb : 8 * (3 + b / 2) ≤ (N : ℝ)) (hNk : 2048 * DD b * κ ^ 2 / b < N)
    (B : Finset ℕ) (hB : ∀ n ∈ B, (N : ℝ) ≤ 8 * n ∧ n ≤ N ∧ W1 n b ≤ κ ^ 2 * X ^ 2) :
    (B.card : ℝ) ≤ N / 8 := by
  have hD := DD_pos hb
  have hω := omega_pos hb
  have hb2 : 0 < b + 2 := by linarith
  have hΔ : 0 < Delta b := by unfold Delta; positivity
  have hNpos : (0 : ℝ) < N := by linarith
  set K := κ ^ 2 * X ^ 2
  set K1 := DD b * (K + Delta b)
  have hK1 : K1 ≤ 2 * DD b * K := by simp only [K1]; nlinarith
  have hK1pos : 0 < K1 := by positivity
  have hX2 : X ^ 2 ≤ N := by
    rw [← hX]; have := one_le_pow₀ (n := 2) hX1
    nlinarith
  set δ := K1 / (omega b * (b + 2) * (N / 16))
  have hδpos : 0 < δ := by positivity
  set δ0 := 32 * DD b * κ ^ 2 / (omega b * (b + 2) * X)
  have hδδ0 : δ ≤ δ0 := by
    simp only [δ, δ0]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : K1 * (omega b * (b + 2) * X) ≤ 2 * DD b * K * (omega b * (b + 2) * X) :=
      mul_le_mul_of_nonneg_right hK1 (by positivity)
    have e1 : 2 * DD b * K * (omega b * (b + 2) * X) * 16 =
        32 * DD b * κ ^ 2 * (omega b * (b + 2) * (X ^ 3)) := by simp only [K]; ring
    rw [hX] at e1
    nlinarith
  have hδ0 : 4 * δ0 * (1 + 1 / c0) ≤ 1 := by
    simp only [δ0]
    rw [show 4 * (32 * DD b * κ ^ 2 / (omega b * (b + 2) * X)) * (1 + 1 / c0) =
      128 * DD b * κ ^ 2 / (omega b * (b + 2)) * (1 + 1 / c0) / X by field_simp; ring,
      div_le_one (by linarith)]
    exact hc2
  have hc0inv : 0 < 1 / c0 := by positivity
  have hδ14 : δ ≤ 1 / 4 := by nlinarith
  have hδc : 4 * δ ≤ c0 := by
    have : 4 * δ0 / c0 ≤ 1 := by
      have : 4 * δ0 * (1 / c0) ≤ 1 := by nlinarith [show 0 ≤ δ0 by positivity]
      rwa [mul_one_div] at this
    rw [div_le_one hc0] at this; linarith
  -- the separation `G`
  set G := ⌊c0 / (2 * δ)⌋₊
  have hG1 : c0 / (2 * δ) - 1 < G := Nat.sub_one_lt_floor _
  have hG2 : (G : ℝ) ≤ c0 / (2 * δ) := Nat.floor_le (by positivity)
  have h2c : 2 ≤ c0 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hGpos : 0 < G := by
    have : (0 : ℝ) < G := by linarith
    exact_mod_cast this
  have hG4 : c0 / (4 * δ) ≤ G := by
    have : c0 / (4 * δ) = c0 / (2 * δ) / 2 := by field_simp; ring
    linarith
  -- the serving pairs
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = κ * s * X := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (b + 2) / 2 + R := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hbR : 2 * DD b * K ≤ b * R ^ 2 := by
    have := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ κ ^ 2 * X ^ 2)
    have e1 : b * R ^ 2 = b * s ^ 2 * (κ ^ 2 * X ^ 2) := by rw [hRdef]; ring
    rw [e1]; exact this
  have hKdef : K = κ ^ 2 * X ^ 2 := rfl
  have hδdef : δ = K1 / (omega b * (b + 2) * (N / 16)) := rfl
  have hK1def : K1 = DD b * (K + Delta b) := rfl
  clear_value δ0 G K1 K δ
  have hserve : ∀ n ∈ B, ∃ x : ℤ × ℕ, x.2 ≤ N ∧ |(x.2 : ℝ) * (b / (b + 2)) - x.1| ≤ δ ∧
      |(n : ℝ) - (fun (p : ℤ) (t : ℕ) => (p : ℝ) + (b + 2) * t + 1 / 2) x.1 x.2| ≤ E := by
    intro n hn
    obtain ⟨h8, hnN, hW⟩ := hB n hn
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn1 : 2 + b / 2 < (n : ℝ) := by linarith
    have hc : (N : ℝ) / 16 + 1 ≤ cc n := by unfold cc; linarith
    have hKc : K1 < b * cc n ^ 2 / 4 := by
      have h1 : K1 ≤ 2 * DD b * κ ^ 2 * N := by
        have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ 2 * DD b * κ ^ 2)
        rw [hKdef] at hK1; linarith
      have h2 : (N : ℝ) / 16 ≤ cc n := by linarith
      have h3 : ((N : ℝ) / 16) ^ 2 ≤ cc n ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      rw [div_lt_iff₀ hb] at hNk
      have h4 := mul_lt_mul_of_pos_right hNk hNpos
      have h5 := mul_le_mul_of_nonneg_left h3 hb.le
      linarith
    rw [hK1def] at hKc
    obtain ⟨x, hx, hσ, he⟩ := exists_pair_of_W1_le hb hn1 hW hKc
    rw [← hK1def] at hσ he
    refine ⟨((x.1 : ℤ), x.2), ?_, ?_, ?_⟩
    · have := hx.2.2.1; simp only; omega
    · simp only; push_cast
      rw [sig_eq hb, abs_mul, abs_of_pos hb2] at hσ
      set y := |(x.2 : ℝ) * (b / (b + 2)) - x.1|
      rw [hδdef, le_div_iff₀ (by positivity)]
      have h1 : omega b * ((b + 2) * y) * (N / 16) ≤ omega b * ((b + 2) * y) * (cc n - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · simp only; push_cast
      have heq : (n : ℝ) - (x.1 + (b + 2) * x.2 + 1 / 2) = ee n b x.1 x.2 := by
        unfold ee cc mm; ring
      rw [heq]
      have hR : b * (max (|ee n b x.1 x.2| - (b + 2) / 2) 0) ^ 2 ≤ b * R ^ 2 := by
        exact he.trans (hK1.trans hbR)
      have := le_of_sq_le hb (le_max_right _ _) hR0 hR
      have := le_max_left (|ee n b x.1 x.2| - (b + 2) / 2) 0
      rw [hEdef]; linarith
  have h2δ : 2 * δ < 1 := by linarith
  have hsep : ∀ q : ℕ, 0 < q → q < G → ∀ r : ℤ, 2 * δ < |(q : ℝ) * (b / (b + 2)) - r| := by
    intro q hq hqG r
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hqG' : (q : ℝ) + 1 ≤ G := by exact_mod_cast hqG
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).1 hG2
    have : (q : ℝ) * (2 * δ) < c0 := by
      have := mul_le_mul_of_nonneg_right hqG' (by positivity : (0 : ℝ) ≤ 2 * δ)
      linarith
    have h1 : 2 * δ < c0 / q := by rw [lt_div_iff₀ hqR]; linarith
    exact h1.trans_le (hbad q hq r)
  have hcount := card_le_pairs B (b / (b + 2)) δ E
    (fun (p : ℤ) (t : ℕ) => (p : ℝ) + (b + 2) * t + 1 / 2) N G hGpos h2δ hsep hserve
  -- the estimate
  have hcR : (B.card : ℝ) ≤ (2 * E + 1) * (4 * δ * N / c0 + 1) := by
    have h1 : ((⌊2 * E⌋₊ + 1) * (N / G + 1) : ℕ) ≤ (2 * E + 1) * (4 * δ * N / c0 + 1) := by
      push_cast
      have hE : (⌊2 * E⌋₊ : ℝ) ≤ 2 * E := Nat.floor_le (by rw [hEdef]; positivity)
      have hdiv : ((N / G : ℕ) : ℝ) ≤ N / G := Nat.cast_div_le
      have hNG : (N : ℝ) / G ≤ 4 * δ * N / c0 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hGpos) hc0]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).1 hG4
        nlinarith
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    exact (by exact_mod_cast hcount : (B.card : ℝ) ≤ ((⌊2 * E⌋₊ + 1) * (N / G + 1) : ℕ)).trans h1
  set P := 128 * DD b * κ ^ 2 * X ^ 2 / (omega b * (b + 2) * c0)
  have hP : 4 * δ * N / c0 ≤ P := by
    have e1 : 4 * δ * N / c0 = 64 * K1 / (omega b * (b + 2) * c0) := by
      rw [hδdef]; field_simp; ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hKdef] at hK1
    linarith
  have hP1 : 1 ≤ P := by
    simp only [P]
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hc4
    have h1 : X ≤ X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX1 (by linarith : (0 : ℝ) ≤ X)
      have e : X ^ 2 = X * X := sq X
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 128 * DD b * κ ^ 2)
    linarith
  have hE3 : 2 * E + 1 ≤ 3 * (κ * s * X) := by rw [hEdef, hRdef]; linarith
  have hfin : 3 * (κ * s * X) * (2 * P) ≤ N / 8 := by
    have e1 : 3 * (κ * s * X) * (2 * P) =
        768 * DD b * s * κ ^ 3 * X ^ 3 / (omega b * (b + 2) * c0) := by simp only [P]; field_simp; ring
    rw [e1, hX, div_le_iff₀ (by positivity)]
    have hκ3 : κ ^ 3 ≤ κ := by
      have h1 : κ ^ 2 ≤ 1 := by
        have := mul_le_mul hκ1 hκ1 hκ0.le zero_le_one
        have e : κ ^ 2 = κ * κ := sq κ
        linarith
      have := mul_le_mul_of_nonneg_left h1 hκ0.le
      have e : κ ^ 3 = κ * κ ^ 2 := by ring
      linarith
    rw [le_div_iff₀ (by positivity)] at hκ
    have h1 := mul_le_mul_of_nonneg_left hκ3 (by positivity : (0 : ℝ) ≤ 768 * DD b * s * N)
    have h2 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ (N : ℝ) / 8)
    have h3 : 0 ≤ DD b * s * N * κ := by positivity
    have e2 : (N : ℝ) / 8 * (κ * (10240 * DD b * s)) = 1280 * (DD b * s * N * κ) := by ring
    have e3 : 768 * DD b * s * (N : ℝ) * κ = 768 * (DD b * s * N * κ) := by ring
    linarith
  have h4 : 4 * δ * N / c0 + 1 ≤ 2 * P := by linarith
  calc (B.card : ℝ) ≤ (2 * E + 1) * (4 * δ * N / c0 + 1) := hcR
    _ ≤ 3 * (κ * s * X) * (2 * P) :=
        mul_le_mul hE3 h4 (by positivity) (by positivity)
    _ ≤ N / 8 := hfin

/-- **Theorem `thm:worth`(e)**, lower bound: for some `ε > 0` and every large `N`, at least half
of the deck sizes `2 ≤ n ≤ N` have `W₁(n) ≥ ε n^{2/3}`. -/
theorem worth_e_lower (hb : 0 < b) (hbad : BadlyApprox (b / (b + 2))) :
    ∃ ε > 0, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      N ≤ 2 * ((Icc 2 N).filter fun n => ε * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ W1 n b).card := by
  classical
  obtain ⟨c0, hc0, hbad⟩ := hbad
  have hD := DD_pos hb
  have hω := omega_pos hb
  have hb2 : 0 < b + 2 := by linarith
  have hΔ : 0 < Delta b := by unfold Delta; positivity
  set s := 2 * DD b / b + 1
  have hs1 : 1 ≤ s := by have : 0 ≤ 2 * DD b / b := by positivity
                         linarith
  have hs : 2 * DD b ≤ b * s ^ 2 := by
    have h1 : 2 * DD b ≤ b * s := by
      simp only [s]; rw [mul_add, mul_div_cancel₀ _ hb.ne']; linarith
    have h2 : b * s ≤ b * s ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ s)
      have e : s ^ 2 = s * s := sq s
      linarith
    linarith
  set κ := min 1 (omega b * (b + 2) * c0 / (10240 * DD b * s))
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ : κ ≤ omega b * (b + 2) * c0 / (10240 * DD b * s) := min_le_right _ _
  refine ⟨κ ^ 2, by positivity, ?_⟩
  set Xm := max 1 (max (Delta b / κ ^ 2 + 1) (max (128 * DD b * κ ^ 2 / (omega b * (b + 2)) *
    (1 + 1 / c0)) (max ((b + 3) / (κ * s)) (omega b * (b + 2) * c0 / (128 * DD b * κ ^ 2)))))
  set Nr := max 24 (max (8 * (3 + b / 2)) (max (2048 * DD b * κ ^ 2 / b + 1) (Xm ^ 3)))
  refine ⟨⌈Nr⌉₊, fun N hN => ?_⟩
  have hNr : Nr ≤ N := (Nat.ceil_le).1 hN
  have hN24 : (24 : ℝ) ≤ N := (le_max_left _ _).trans hNr
  have hNb : 8 * (3 + b / 2) ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hNr
  have hNk : 2048 * DD b * κ ^ 2 / b < N := by
    have := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNr
    linarith
  have hNX : Xm ^ 3 ≤ (N : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNr
  have hXm1 : 1 ≤ Xm := le_max_left _ _
  set X := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hX : X ^ 3 = N := cube_rpow (Nat.cast_nonneg N)
  have hXXm : Xm ≤ X := le_rpow_third (by linarith) hNX
  have hX1 : 1 ≤ X := by linarith
  have hc1 : Delta b ≤ κ ^ 2 * X ^ 2 := by
    have h1 : Delta b / κ ^ 2 + 1 ≤ X :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hXXm
    have h2 : X ≤ X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hX1 (by linarith : (0 : ℝ) ≤ X)
      have e : X ^ 2 = X * X := sq X
      linarith
    have h3 : Delta b / κ ^ 2 ≤ X ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have hc2 : 128 * DD b * κ ^ 2 / (omega b * (b + 2)) * (1 + 1 / c0) ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hXXm
  have hc3 : b + 3 ≤ κ * s * X := by
    have h1 : (b + 3) / (κ * s) ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hXXm
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hc4 : omega b * (b + 2) * c0 / (128 * DD b * κ ^ 2) ≤ X := ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hXXm
  -- the deck sizes with `W₁(n) < ε n^{2/3}`
  set S := Icc 2 N
  set P : ℕ → Prop := fun n => κ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ W1 n b
  set Bd := S.filter fun n => ¬ P n
  have hsplit := card_filter_add_card_filter_not (s := S) P
  have hS : S.card = N - 1 := by simp only [S, Nat.card_Icc]; omega
  set Bhi := Bd.filter fun n => N ≤ 8 * n
  set Blo := Bd.filter fun n => ¬ N ≤ 8 * n
  have hB := card_filter_add_card_filter_not (s := Bd) (fun n => N ≤ 8 * n)
  have hhi : (Bhi.card : ℝ) ≤ N / 8 := by
    apply count_hi hb hc0 hbad hκ0 hκ1 hs1 hs hκ hX hX1 hc1 hc2 hc3 hc4 hN24 hNb hNk
    intro n hn
    simp only [Bhi, Bd, S, P, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨-, hnN⟩, hW⟩, h8⟩ := hn
    push Not at hW
    refine ⟨by exact_mod_cast h8, hnN, hW.le.trans ?_⟩
    rw [← rpow_two_thirds (Nat.cast_nonneg N)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) (by norm_num)
  have hlo : Blo.card ≤ N / 8 + 1 := by
    have : Blo ⊆ range (N / 8 + 1) := by
      intro n hn
      simp only [Blo, mem_filter] at hn
      rw [mem_range]; omega
    exact (card_le_card this).trans (by simp)
  have hloR : (Blo.card : ℝ) ≤ N / 8 + 1 := by
    have h1 : ((N / 8 : ℕ) : ℝ) ≤ (N : ℝ) / 8 := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 8); simpa using this
    have : (Blo.card : ℝ) ≤ ((N / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at this; linarith
  have hgood : ((S.filter P).card : ℝ) + Bd.card = N - 1 := by
    have : (S.filter P).card + Bd.card = N - 1 := by rw [hsplit, hS]
    have h2 : (((S.filter P).card + Bd.card : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by rw [this]
    have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
    rw [Nat.cast_sub hN1] at h2; push_cast at h2; linarith
  have hBd : (Bd.card : ℝ) = Bhi.card + Blo.card := by exact_mod_cast hB.symm
  have : (N : ℝ) ≤ 2 * (S.filter P).card := by linarith
  exact_mod_cast this

/-- **Theorem `thm:worth`(e)**, with bounded partial quotients of `2/b` in the form
`BadlyApprox (2/b)` (`|q(2/b) - r| ≥ c/q`): there are `A, ε > 0` with `W₁(n) ≤ A n^{2/3}` for every
`n ≥ 2` and, for every large `N`, `W₁(n) ≥ ε n^{2/3}` for at least half of the deck sizes
`2 ≤ n ≤ N`.  (The irrationality of `b` follows from the hypothesis; it is kept as in the paper.) -/
theorem worth_e (hb : 0 < b) (_hirr : Irrational b) (hbad : BadlyApprox (2 / b)) :
    ∃ A > 0, ∃ ε > 0, (∀ n : ℕ, 2 ≤ n → W1 n b ≤ A * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        N ≤ 2 * ((Icc 2 N).filter fun n => ε * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ W1 n b).card := by
  have hα := badlyApprox_alpha hb hbad
  obtain ⟨A, hA, hup⟩ := worth_e_upper hb hα
  obtain ⟨ε, hε, hlow⟩ := worth_e_lower hb hα
  exact ⟨A, hA, ε, hε, hup, hlow⟩

/-- **Theorem `thm:worth`(e)** as stated in the paper, with bounded partial quotients of the
continued fraction of `2/b` (`GenContFract.of (2/b)`), under the classical hypothesis
`H_boundedPQ_badlyApprox` (bounded partial quotients make a number badly approximable). -/
theorem worth_e_pq (H : H_boundedPQ_badlyApprox) (hb : 0 < b) (hirr : Irrational b)
    (hpq : ∃ M : ℝ, ∀ (k : ℕ) (a : ℝ), (GenContFract.of (2 / b)).partDens.get? k = some a → a ≤ M) :
    ∃ A > 0, ∃ ε > 0, (∀ n : ℕ, 2 ≤ n → W1 n b ≤ A * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        N ≤ 2 * ((Icc 2 N).filter fun n => ε * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ W1 n b).card := by
  have h2 : Irrational (2 / b) := by
    rintro ⟨q, hq⟩
    apply hirr
    have hq0 : (q : ℝ) ≠ 0 := by rw [hq]; positivity
    refine ⟨2 / q, ?_⟩
    push_cast
    rw [hq]; field_simp
  exact worth_e hb hirr (H _ h2 hpq)

end VNGeneral.WorthE
