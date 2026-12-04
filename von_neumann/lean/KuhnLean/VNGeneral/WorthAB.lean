import KuhnLean.VNGeneral.StripCommon

/-!
# Theorem `thm:worth` (a) and (b): what randomisation is worth on the deck `1, …, n`

The deck is `1, …, n`, dealt without replacement, and `b > 0` is any real bet.  With
`W₁(n) = n(n-1)(V(n) - V₁(n))` (`StripCommon.W1`) and `W₂(n) = n(n-1)(V₂(n) - V(n))`
(`StripCommon.W2`), `D = (b+1)(b+4)`:

* (a) `worth_a`: `W₂(n) ≤ D/16 + bD/(4(b+2)²) + 1/4` for every `n > 2 + b/2`;
* (b) `worth_b`: there is a constant `A_b`, depending only on `b`, with
  `W₁(n) ≤ b(b+2)n/D + A_b` for every `n ≥ 2`.

For (b) the pairs used differ from those of the paper's proof: instead of choosing `t` first and
`p = ⌊bt/(b+2)⌋`, we choose `p` and `t = ⌈(b+2)p/b⌉`, which gives `0 ≤ σ < b` directly, and take
the largest `p` with `m = p + (b+2)t ≤ c`.
-/

namespace VNGeneral.WorthAB

open Finset VonNeumann VNGeneral.Strip VNGeneral.StripCommon VonNeumann.Closed

variable {n : ℕ} {b : ℝ}

/-- `n(n-1)V₂(n) ≤ bc²/D + D/16` (Theorem 8 of the companion note, for the whole numbers nearest
to `C_n` on either side). -/
theorem V2sum_le (hb : 0 < b) (hn : 2 ≤ n) : V2sum n b ≤ b * cc n ^ 2 / DD b + DD b / 16 := by
  have h8 := theorem8 hb hn
  have hV := (isLeast_pureValues_iff hb (by omega : 1 ≤ n)).1 (isLeast_V2sum hb (by omega))
  rw [hV.unique h8]
  refine (min_le_left _ _).trans ?_
  have hbase : baseTerm n b = b * cc n ^ 2 / DD b := by unfold baseTerm cc DD; ring
  rw [hbase]
  have hD : 0 < DD b := by unfold DD; positivity
  have gle : ∀ C : ℝ, gn n b C ≤ DD b * (C - Cn n b) ^ 2 / 4 := fun C => by
    unfold gn DD
    nlinarith [sq_nonneg (distZ ((n : ℝ) - 1 / 2 - (b + 2) * C / 2)), sq_nonneg (distZ (C / 2)),
      mul_nonneg hb.le (sq_nonneg (distZ (C / 2)))]
  have h0 := Cn_nonneg hb (by omega : 1 ≤ n)
  have hf1 := Nat.floor_le h0
  have hf2 := Nat.lt_floor_add_one (Cn n b)
  have hc1 := Nat.le_ceil (Cn n b)
  have hc2 : (⌈Cn n b⌉₊ : ℝ) ≤ ⌊Cn n b⌋₊ + 1 := by
    exact_mod_cast Nat.ceil_le_floor_add_one (Cn n b)
  suffices mu2 n b ≤ DD b / 16 by linarith
  unfold mu2
  rcases le_total (Cn n b - ⌊Cn n b⌋₊) (1 / 2) with h | h
  · refine (min_le_left _ _).trans ((gle _).trans ?_)
    have : ((⌊Cn n b⌋₊ : ℝ) - Cn n b) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  · refine (min_le_right _ _).trans ((gle _).trans ?_)
    have : ((⌈Cn n b⌉₊ : ℝ) - Cn n b) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith

/-- **Theorem `thm:worth`(a)**: for every real `b > 0` and every `n > 2 + b/2`,
`W₂(n) ≤ D/16 + bD/(4(b+2)²) + 1/4`. -/
theorem worth_a (hb : 0 < b) (hn : 2 + b / 2 < (n : ℝ)) :
    W2 n b ≤ DD b / 16 + b * DD b / (4 * (b + 2) ^ 2) + 1 / 4 := by
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  have h1 := V2sum_le hb hn2
  have h2 := valueSum_ge hb hn
  unfold W2; unfold Delta at h2; linarith

/-! ### Part (b) -/

/-- `t(p) = ⌈(b+2)p/b⌉`. -/
noncomputable def tp (b : ℝ) (p : ℕ) : ℕ := ⌈(b + 2) * p / b⌉₊

lemma tp_bounds (hb : 0 < b) (p : ℕ) :
    (b + 2) * p ≤ b * tp b p ∧ b * tp b p < (b + 2) * p + b := by
  have h1 := Nat.le_ceil ((b + 2) * p / b)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ (b + 2) * p / b by positivity)
  unfold tp
  have e : b * ((b + 2) * p / b) = (b + 2) * p := by field_simp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  · nlinarith [mul_lt_mul_of_pos_left h2 hb]

lemma sig_tp (hb : 0 < b) (p : ℕ) : 0 ≤ sig b p (tp b p) ∧ sig b p (tp b p) < b := by
  have := tp_bounds hb p; unfold sig; constructor <;> linarith

/-- The gap `G = 1 + (b+2)((b+2)/b + 1)`. -/
noncomputable def gap (b : ℝ) : ℝ := 1 + (b + 2) * ((b + 2) / b + 1)

lemma mm_succ_lt (hb : 0 < b) (p : ℕ) : mm b (p + 1) (tp b (p + 1)) < mm b p (tp b p) + gap b := by
  have h1 := tp_bounds hb p
  have h2 := tp_bounds hb (p + 1)
  have hdiff : (tp b (p + 1) : ℝ) < tp b p + ((b + 2) / b + 1) := by
    have e : b * ((b + 2) / b + 1) = b + 2 + b := by field_simp
    push_cast at h2
    nlinarith
  unfold mm gap; push_cast
  nlinarith [mul_lt_mul_of_pos_left hdiff (show (0 : ℝ) < b + 2 by linarith)]

lemma le_mm (hb : 0 < b) (p : ℕ) : (p : ℝ) ≤ mm b p (tp b p) := by
  unfold mm; have : (0 : ℝ) ≤ (b + 2) * tp b p := by positivity
  linarith

/-- **Theorem `thm:worth`(b)**: for every real `b > 0` there is a constant `A_b` with
`W₁(n) ≤ b(b+2)n/D + A_b` for every `n ≥ 2`. -/
theorem worth_b (hb : 0 < b) :
    ∃ A : ℝ, ∀ n : ℕ, 2 ≤ n → W1 n b ≤ b * (b + 2) / DD b * n + A := by
  have hD : 0 < DD b := by unfold DD; positivity
  set G := gap b
  have hG : 0 ≤ G := by unfold G gap; positivity
  set m1 := mm b 1 (tp b 1)
  have hm1 : 0 ≤ m1 := (Nat.cast_nonneg 1).trans (le_mm hb 1)
  refine ⟨(b * G ^ 2 + b * (b + 2) * G) / DD b + b * m1 ^ 2 / DD b, fun n hn => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ cc n := by unfold cc; linarith
  have hcn : (cc n : ℝ) ≤ n := by unfold cc; linarith
  have hA1 : 0 ≤ (b * G ^ 2 + b * (b + 2) * G) / DD b := by positivity
  have hA2 : 0 ≤ b * m1 ^ 2 / DD b := by positivity
  have hlin : 0 ≤ b * (b + 2) / DD b * n := by positivity
  rcases lt_or_ge (cc n) m1 with hsmall | hlarge
  · -- small decks: `W₁(n) ≤ bc²/D ≤ b m(1)²/D`
    have h := W1_le_bc2 hb hn
    have : b * cc n ^ 2 / DD b ≤ b * m1 ^ 2 / DD b := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hsmall.le 2) hb.le
    linarith
  · -- the largest `p` with `m(p) ≤ c`
    have hex : ∃ P : ℕ, (cc n : ℝ) < mm b P (tp b P) := by
      obtain ⟨P, hP⟩ := exists_nat_gt (cc n : ℝ)
      exact ⟨P, hP.trans_le (le_mm hb P)⟩
    classical
    set P := Nat.find hex
    have hPspec : (cc n : ℝ) < mm b P (tp b P) := Nat.find_spec hex
    have hP2 : 2 ≤ P := by
      by_contra h
      interval_cases hP : P
      · have : mm b 0 (tp b 0) = 0 := by simp [mm, tp]
        linarith
      · linarith
    obtain ⟨p, hpP⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
    have hp1 : 1 ≤ p := by omega
    have hmp : mm b p (tp b p) ≤ (cc n : ℝ) := by
      have := Nat.find_min hex (show p < P by omega)
      exact not_lt.1 this
    have hgap := mm_succ_lt hb p
    rw [← hpP] at hgap
    obtain ⟨hσ0, hσb⟩ := sig_tp hb p
    set t := tp b p
    have ht1 : 1 ≤ t := by
      have := (tp_bounds hb p).1
      have hp : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      have : (0 : ℝ) < t := by nlinarith
      exact_mod_cast this
    have hpt : p + t ≤ n := by
      have : (p : ℝ) + t ≤ mm b p t := by
        unfold mm; nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      have : ((p + t : ℕ) : ℝ) < n := by push_cast; unfold cc at hmp; linarith
      exact_mod_cast this.le
    have hadm : (p, t) ∈ Adm n b := ⟨hp1, ht1, hpt, by simp only; linarith, hσb.le⟩
    have hW := W1_le_Q hb hn hadm
    simp only at hW
    rw [Q_of_nonneg hσ0] at hW
    have he0 : 0 ≤ ee n b p t := by unfold ee; linarith
    have heG : ee n b p t ≤ G := by unfold ee; linarith
    have hQ : b * ee n b p t ^ 2 + (b + 2) * sig b p t * (cc n + ee n b p t) ≤
        b * G ^ 2 + b * (b + 2) * G + b * (b + 2) * n := by
      have h1 : b * ee n b p t ^ 2 ≤ b * G ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 heG 2) hb.le
      have h2 : (b + 2) * sig b p t * (cc n + ee n b p t) ≤ (b + 2) * b * (n + G) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hσb.le (by linarith)) (by linarith)
          (by linarith) (by positivity)
      nlinarith
    have : (b * G ^ 2 + b * (b + 2) * G + b * (b + 2) * n) / DD b =
        b * (b + 2) / DD b * n + (b * G ^ 2 + b * (b + 2) * G) / DD b := by
      field_simp; ring
    have := div_le_div_of_nonneg_right hQ hD.le
    linarith

end VNGeneral.WorthAB
