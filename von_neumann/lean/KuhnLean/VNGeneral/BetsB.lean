import KuhnLean.VNGeneral.Bets

/-!
# Several bet sizes, independent hands: Theorem `thm:bets` (b)

Assumptions of part (b): besides `Pr(X = Y) = 0`, neither `G` nor the distribution of
`S = s(X)` has atoms (`NullSingletonClass G` and `∀ t, F (s⁻¹{t}) = 0`).  Then `m = 2s`, `Ũ` is
differentiable, and every minimiser `λ*` of `Ũ` on `[0, b_1 + 2]` is a root of the equation of the
theorem.  We write `v_i(λ) = λ c_i c_{i-1} = λ/((b_i+2)(b_{i-1}+2))` for `1 ≤ i ≤ k` and
`v_{k+1} = 0` (`vv`), and `PS A = Pr(S ∈ A)`.
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon VNGeneral.Bets

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.BetsB

/-- `v_i(λ) = λ c_i c_{i-1}`; `v_{k+1} = 0`. -/
def vv (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (i : ℕ) : ℝ := lam * cc k b i * cc k b (i - 1)

/-- `Pr(S ∈ A)` for `S = s(X)`, `X ~ F`. -/
def PS (F G : Measure ℝ) (A : Set ℝ) : ℝ := F.real (sG G ⁻¹' A)

/-- `Ũ'(λ) = -Pr(S > λ/2) + ∑_i (b_i/(b_i+2)) Pr(v_{i+1} < S < v_i)`. -/
def Dfun (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) : ℝ :=
  -PS F G (Ioi (lam / 2)) +
    ∑ i ∈ Finset.Icc 1 k, b i / (b i + 2) * PS F G (Ioo (vv k b lam (i + 1)) (vv k b lam i))

/-- The integrand of `Ũ` as a function of `s = s(x)` (when `m = 2s`). -/
def hfun (k : ℕ) (b : ℕ → ℝ) (lam s : ℝ) : ℝ :=
  bestOf (max 0 (2 * s - lam)) (fun i => b i * (lam / (b i + 2) - 2 * s)) k

/-- Its derivative in `λ` at a point `s` that is not a kink. -/
def Dpt (k : ℕ) (b : ℕ → ℝ) (lam s : ℝ) : ℝ :=
  -(if lam / 2 < s then 1 else 0) + ∑ i ∈ Finset.Icc 1 k,
    b i / (b i + 2) * (if vv k b lam (i + 1) < s ∧ s < vv k b lam i then 1 else 0)

section algebra

variable {k : ℕ} {b : ℕ → ℝ}

lemma vv_eq (hb : IsBets k b) {lam : ℝ} {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    vv k b lam i = lam / ((b i + 2) * (b (i - 1) + 2)) := by
  rw [Finset.mem_Icc] at hi
  rw [vv, cc_of_le hi.2, cc_of_le (by omega)]
  have := hb.nonneg hi.2; have := hb.nonneg (show i - 1 ≤ k by omega)
  field_simp

lemma vv_succ (lam : ℝ) : vv k b lam (k + 1) = 0 := by
  rw [vv, cc_of_gt (show k < k + 1 by omega)]; ring

lemma vv_anti (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) {i l : ℕ} (hil : i ≤ l) :
    vv k b lam l ≤ vv k b lam i := by
  unfold vv
  have a1 := cc_anti hb hil
  have a2 := cc_anti hb (show i - 1 ≤ l - 1 by omega)
  have h1 := cc_nonneg hb l
  calc lam * cc k b l * cc k b (l - 1) ≤ lam * cc k b i * cc k b (l - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 hlam) (cc_nonneg hb _)
    _ ≤ lam * cc k b i * cc k b (i - 1) :=
        mul_le_mul_of_nonneg_left a2 (mul_nonneg hlam (cc_nonneg hb i))

lemma vv_nonneg (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : 0 ≤ vv k b lam i :=
  mul_nonneg (mul_nonneg hlam (cc_nonneg hb i)) (cc_nonneg hb _)

lemma vv_le_cc (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    vv k b lam i ≤ lam * cc k b i := by
  unfold vv
  have := cc_le_half hb (i - 1)
  have := mul_nonneg hlam (cc_nonneg hb i)
  nlinarith

lemma vv_lt_cc (hb : IsBets k b) {lam : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : i ≤ k) :
    vv k b lam i < lam * cc k b i := by
  unfold vv
  have := cc_le_half hb (i - 1)
  have := mul_pos hlam (cc_pos hb hi)
  nlinarith

lemma lam_cc_le_half (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) :
    lam * cc k b i ≤ lam / 2 := by
  have := cc_le_half hb i; nlinarith

lemma vv_le_half (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : vv k b lam i ≤ lam / 2 :=
  le_trans (vv_le_cc hb hlam i) (lam_cc_le_half hb hlam i)

lemma div_eq_mul_cc {i : ℕ} (hi : i ≤ k) (lam : ℝ) : lam / (b i + 2) = lam * cc k b i := by
  rw [cc_of_le hi, div_eq_mul_inv]

/-- The pieces `p_l = b_l (λ c_l - 2s)` and their differences. -/
lemma piece_step (hb : IsBets k b) (lam s : ℝ) {l : ℕ} (hl : l ∈ Finset.Icc 1 k) :
    b l * (lam * cc k b l - 2 * s) - b (l - 1) * (lam * cc k b (l - 1) - 2 * s) =
      (b l - b (l - 1)) * (2 * vv k b lam l - 2 * s) := by
  rw [Finset.mem_Icc] at hl
  have e1 := b_mul_cc hb hl.2
  have e2 := b_mul_cc hb (show l - 1 ≤ k by omega)
  have e3 := cc_sub_cc hb hl.2
  unfold vv
  linear_combination lam * e1 - lam * e2 + 2 * lam * e3

lemma piece_w (hb : IsBets k b) : ∀ l ∈ Finset.Icc 1 k, 0 ≤ b l - b (l - 1) := fun l hl => by
  rw [Finset.mem_Icc] at hl; linarith [hb.le_of_le (show l - 1 ≤ l by omega) hl.2]

/-- Case `s > λ/2`: the integrand is `2s - λ`. -/
lemma hfun_A (hb : IsBets k b) {lam s : ℝ} (hs : 0 ≤ s) (h : lam / 2 < s) :
    hfun k b lam s = 2 * s - lam := by
  have hpos : 0 < 2 * s - lam := by linarith
  refine bestOf_eq_of (le_of_eq (max_eq_right hpos.le)) (fun i hi => ?_) (Or.inl (max_eq_right hpos.le).symm)
  have hi' := (Finset.mem_Icc.1 hi).2
  rw [div_eq_mul_cc hi']
  have hbi := hb.nonneg hi'
  have hc := cc_le_half hb i
  have hc0 := cc_nonneg hb i
  have : lam * cc k b i - 2 * s ≤ 0 := by
    rcases le_total 0 lam with hl | hl
    · nlinarith
    · nlinarith
  nlinarith

/-- Case `v_1 < s < λ/2`: the integrand is `0`. -/
lemma hfun_B (hb : IsBets k b) {lam s : ℝ} (hlam : 0 < lam) (h1 : vv k b lam 1 < s)
    (h2 : s < lam / 2) : hfun k b lam s = 0 := by
  have hbase : max 0 (2 * s - lam) = 0 := max_eq_left (by linarith)
  have hp := piece_le (p := fun l => b l * (lam * cc k b l - 2 * s)) (w := fun l => b l - b (l - 1))
    (e := fun l => 2 * vv k b lam l - 2 * s) (Nat.zero_le k) (fun l hl => piece_step hb lam s hl)
    (piece_w hb) (fun l hl hli => by have := (Finset.mem_Icc.1 hl).1; omega)
    (fun l hl _ => by
      have := vv_anti hb hlam.le (Finset.mem_Icc.1 hl).1
      show 2 * vv k b lam l - 2 * s ≤ 0
      linarith)
  refine bestOf_eq_of hbase.le (fun i hi => ?_) (Or.inl hbase.symm)
  rw [div_eq_mul_cc (Finset.mem_Icc.1 hi).2]
  have := hp i (Finset.mem_Icc.1 hi).2
  simpa [hb.1] using this

/-- Case `v_{i+1} < s < v_i`: the integrand is `b_i (λ/(b_i+2) - 2s)`. -/
lemma hfun_C (hb : IsBets k b) {lam s : ℝ} (hlam : 0 < lam) {i : ℕ} (hi : i ∈ Finset.Icc 1 k)
    (h1 : vv k b lam (i + 1) < s) (h2 : s < vv k b lam i) :
    hfun k b lam s = b i * (lam / (b i + 2) - 2 * s) := by
  have hi' := Finset.mem_Icc.1 hi
  have hp := piece_le (p := fun l => b l * (lam * cc k b l - 2 * s)) (w := fun l => b l - b (l - 1))
    (e := fun l => 2 * vv k b lam l - 2 * s) hi'.2 (fun l hl => piece_step hb lam s hl)
    (piece_w hb)
    (fun l hl hli => by
      have := vv_anti hb hlam.le hli
      show 0 ≤ 2 * vv k b lam l - 2 * s
      linarith)
    (fun l hl hil => by
      have := vv_anti hb hlam.le (show i + 1 ≤ l by omega)
      show 2 * vv k b lam l - 2 * s ≤ 0
      linarith)
  have hpi0 : 0 ≤ b i * (lam * cc k b i - 2 * s) := by
    have := hp 0 (Nat.zero_le k); simpa [hb.1] using this
  rw [div_eq_mul_cc hi'.2]
  have hbase : max 0 (2 * s - lam) = 0 := by
    have := vv_le_half hb hlam.le i
    exact max_eq_left (by linarith)
  refine bestOf_eq_of (by rw [hbase]; exact hpi0) (fun l hl => ?_) (Or.inr ⟨i, hi, ?_⟩)
  · rw [div_eq_mul_cc (Finset.mem_Icc.1 hl).2]; exact hp l (Finset.mem_Icc.1 hl).2
  · rw [div_eq_mul_cc hi'.2]

/-- The kinks of the integrand at `λ`. -/
def kinks (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) : Finset ℝ :=
  insert (lam / 2) ((Finset.Icc 1 (k + 1)).image (vv k b lam))

lemma cases_of_not_kink (hb : IsBets k b) (hk : 1 ≤ k) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    (hT : s ∉ kinks k b lam) :
    lam / 2 < s ∨ (vv k b lam 1 < s ∧ s < lam / 2) ∨
      ∃ i ∈ Finset.Icc 1 k, vv k b lam (i + 1) < s ∧ s < vv k b lam i := by
  classical
  have hne : ∀ i ∈ Finset.Icc 1 (k + 1), s ≠ vv k b lam i := fun i hi h =>
    hT (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, hi, h.symm⟩))
  have hne2 : s ≠ lam / 2 := fun h => hT (Finset.mem_insert.2 (Or.inl h))
  rcases lt_or_gt_of_ne hne2 with h | h
  · right
    rcases lt_or_gt_of_ne (hne 1 (by simp only [Finset.mem_Icc]; omega)) with h1 | h1
    · right
      have hne' : ((Finset.Icc 1 k).filter (fun i => s < vv k b lam i)).Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hk⟩, h1⟩⟩
      set i := ((Finset.Icc 1 k).filter (fun i => s < vv k b lam i)).max' hne'
      have hi := Finset.max'_mem _ hne'
      rw [Finset.mem_filter] at hi
      refine ⟨i, hi.1, ?_, hi.2⟩
      have hle : vv k b lam (i + 1) ≤ s := by
        by_cases hik : i = k
        · rw [hik, vv_succ]; exact hs
        · by_contra hc
          have hmem : i + 1 ∈ (Finset.Icc 1 k).filter (fun i => s < vv k b lam i) := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by have := (Finset.mem_Icc.1 hi.1).2; omega⟩, not_le.1 hc⟩
          have := Finset.le_max' _ _ hmem
          omega
      exact lt_of_le_of_ne hle (fun e => hne (i + 1)
        (by have := (Finset.mem_Icc.1 hi.1).2; simp; omega) e.symm)
    · left; exact ⟨h1, h⟩
  · left; exact h

lemma Dpt_A (hb : IsBets k b) {lam s : ℝ} (hlam : 0 ≤ lam) (h : lam / 2 < s) :
    Dpt k b lam s = -1 := by
  unfold Dpt
  rw [if_pos h, Finset.sum_eq_zero]
  · ring
  · intro i _
    rw [if_neg]; · ring
    rintro ⟨-, h2⟩
    have := vv_le_half hb hlam i
    linarith

lemma Dpt_B (hb : IsBets k b) {lam s : ℝ} (hlam : 0 ≤ lam) (h1 : vv k b lam 1 < s)
    (h2 : s < lam / 2) : Dpt k b lam s = 0 := by
  unfold Dpt
  rw [if_neg (not_lt.2 h2.le), Finset.sum_eq_zero]
  · ring
  · intro i hi
    rw [if_neg]; · ring
    rintro ⟨-, h3⟩
    have := vv_anti hb hlam (Finset.mem_Icc.1 hi).1
    linarith

lemma Dpt_C (hb : IsBets k b) {lam s : ℝ} (hlam : 0 ≤ lam) {i : ℕ} (hi : i ∈ Finset.Icc 1 k)
    (h1 : vv k b lam (i + 1) < s) (h2 : s < vv k b lam i) : Dpt k b lam s = b i / (b i + 2) := by
  unfold Dpt
  have hs : ¬ lam / 2 < s := by have := vv_le_half hb hlam i; linarith
  rw [if_neg hs, Finset.sum_eq_single_of_mem i hi, if_pos ⟨h1, h2⟩]
  · ring
  · intro l _ hli
    rw [if_neg]; · ring
    rintro ⟨h3, h4⟩
    rcases Nat.lt_or_gt_of_ne hli with h | h
    · have := vv_anti hb hlam (show l + 1 ≤ i by omega); linarith
    · have := vv_anti hb hlam (show i + 1 ≤ l by omega); linarith

lemma tendsto_vv (i : ℕ) (lam0 : ℝ) :
    Tendsto (fun lam => vv k b lam i) (𝓝 lam0) (𝓝 (vv k b lam0 i)) := by
  unfold vv
  exact ((continuous_id.mul continuous_const).mul continuous_const).tendsto lam0

/-- The integrand is differentiable in `λ` at every `s ≥ 0` that is not a kink. -/
lemma hasDerivAt_hfun (hb : IsBets k b) (hk : 1 ≤ k) {lam0 s : ℝ} (hlam0 : 0 ≤ lam0) (hs : 0 ≤ s)
    (hT : s ∉ kinks k b lam0) :
    HasDerivAt (fun lam => hfun k b lam s) (Dpt k b lam0 s) lam0 := by
  have hcase : lam0 / 2 < s ∨ (vv k b lam0 1 < s ∧ s < lam0 / 2) ∨
      ∃ i ∈ Finset.Icc 1 k, vv k b lam0 (i + 1) < s ∧ s < vv k b lam0 i := by
    rcases hlam0.lt_or_eq with h | h
    · exact cases_of_not_kink hb hk h hs hT
    · left
      subst h
      have : s ≠ 0 / 2 := fun e => hT (Finset.mem_insert.2 (Or.inl e))
      simp at this ⊢
      exact lt_of_le_of_ne hs (Ne.symm this)
  have hhalf : Tendsto (fun lam : ℝ => lam / 2) (𝓝 lam0) (𝓝 (lam0 / 2)) :=
    (continuous_id.div_const 2).tendsto lam0
  rcases hcase with hA | ⟨hB1, hB2⟩ | ⟨i, hi, hC1, hC2⟩
  · rw [Dpt_A hb hlam0 hA]
    have hev : ∀ᶠ lam in 𝓝 lam0, hfun k b lam s = 2 * s - lam := by
      filter_upwards [hhalf.eventually_lt_const hA] with lam hlam
      exact hfun_A hb hs hlam
    exact ((hasDerivAt_id lam0).const_sub (2 * s)).congr_of_eventuallyEq hev
  · have hlam0' : 0 < lam0 := by
      have := vv_nonneg hb hlam0 1; linarith
    rw [Dpt_B hb hlam0 hB1 hB2]
    have hev : ∀ᶠ lam in 𝓝 lam0, hfun k b lam s = 0 := by
      filter_upwards [eventually_gt_nhds hlam0', (tendsto_vv 1 lam0).eventually_lt_const hB1,
        hhalf.eventually_const_lt hB2] with lam h1 h2 h3
      exact hfun_B hb h1 h2 h3
    exact (hasDerivAt_const lam0 (0 : ℝ)).congr_of_eventuallyEq hev
  · have hlam0' : 0 < lam0 := by
      have := vv_nonneg hb hlam0 (i + 1)
      have h2 : vv k b lam0 i ≤ lam0 / 2 := vv_le_half hb hlam0 i
      by_contra hc
      have : lam0 = 0 := le_antisymm (not_lt.1 hc) hlam0
      subst this
      simp [vv] at hC1 hC2; linarith
    rw [Dpt_C hb hlam0 hi hC1 hC2]
    have hev : ∀ᶠ lam in 𝓝 lam0, hfun k b lam s = b i * (lam / (b i + 2) - 2 * s) := by
      filter_upwards [eventually_gt_nhds hlam0', (tendsto_vv (i + 1) lam0).eventually_lt_const hC1,
        (tendsto_vv i lam0).eventually_const_lt hC2] with lam h1 h2 h3
      exact hfun_C hb h1 hi h2 h3
    have hd : HasDerivAt (fun lam => b i * (lam / (b i + 2) - 2 * s)) (b i * (1 / (b i + 2))) lam0 :=
      (((hasDerivAt_id lam0).div_const (b i + 2)).sub_const (2 * s)).const_mul (b i)
    rw [mul_one_div] at hd
    exact hd.congr_of_eventuallyEq hev

end algebra

section prob

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {k : ℕ}
  {b : ℕ → ℝ}

lemma measurable_sG : Measurable (sG G) := (antitone_sG (G := G)).measurable

lemma sG_le_one (x : ℝ) : sG G x ≤ 1 := by
  have := sG_add_le (G := G) x; have : 0 ≤ G.real {x} := measureReal_nonneg; linarith

lemma Uint_eq_hfun [NullSingletonClass G] (lam : ℝ) : Uint G k b lam = fun x => hfun k b lam (sG G x) := by
  funext x
  unfold Uint hfun
  rw [mG_eq_of_noAtom (measure_singleton x)]

lemma abs_Uint_sub_le (hb : IsBets k b) (lam mu x : ℝ) :
    |Uint G k b lam x - Uint G k b mu x| ≤ |lam - mu| := by
  refine abs_bestOf_sub_le ?_ k fun i hi => ?_
  · refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le (by simp) ?_)
    rw [show mG G x - lam - (mG G x - mu) = mu - lam by ring, abs_sub_comm]
  · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    have hpos : 0 < b i + 2 := by linarith
    rw [show b i * (lam / (b i + 2) - mG G x) - b i * (mu / (b i + 2) - mG G x) =
      b i / (b i + 2) * (lam - mu) by field_simp; ring, abs_mul,
      abs_of_nonneg (div_nonneg hbi hpos.le)]
    have h4 : b i / (b i + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
    exact le_trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)) (by rw [one_mul])

lemma integral_ite_one {p : ℝ → Prop} [DecidablePred p] (hs : MeasurableSet {x | p x}) :
    ∫ x, (if p x then (1 : ℝ) else 0) ∂F = F.real {x | p x} := by
  rw [← integral_indicator_one hs]
  congr 1; funext x; simp [indicator]

lemma ae_not_kink (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (lam : ℝ) :
    ∀ᵐ x ∂F, sG G x ∉ kinks k b lam := by
  have h : F (sG G ⁻¹' (kinks k b lam : Set ℝ)) = 0 := by
    have e : sG G ⁻¹' (kinks k b lam : Set ℝ) = ⋃ t ∈ kinks k b lam, sG G ⁻¹' {t} := by
      ext x; simp
    rw [e]
    exact le_antisymm (le_trans (measure_biUnion_finset_le _ _)
      (le_of_eq (Finset.sum_eq_zero fun t _ => hS t))) bot_le
  have := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [this] with x hx
  exact fun h' => hx h'

lemma measurable_Dpt (lam : ℝ) : Measurable (Dpt k b lam) := by
  have h1 : Measurable fun s : ℝ => -(if lam / 2 < s then (1 : ℝ) else 0) :=
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const).neg
  have h2 : Measurable fun s : ℝ => ∑ i ∈ Finset.Icc 1 k,
      b i / (b i + 2) * (if vv k b lam (i + 1) < s ∧ s < vv k b lam i then (1 : ℝ) else 0) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (Measurable.ite
      (show MeasurableSet {s : ℝ | vv k b lam (i + 1) < s ∧ s < vv k b lam i} from
        measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const)
  exact h1.add h2

lemma integral_Dpt (lam : ℝ) : ∫ x, Dpt k b lam (sG G x) ∂F = Dfun F G k b lam := by
  classical
  have hm := measurable_sG (G := G)
  unfold Dpt Dfun PS
  have i1 : Integrable (fun x => -(if lam / 2 < sG G x then (1 : ℝ) else 0)) F :=
    (integrable_of_bdd ((Measurable.ite (hm measurableSet_Ioi) measurable_const
      measurable_const)) 1 fun x => by split_ifs <;> norm_num).neg
  have i2 : ∀ i ∈ Finset.Icc 1 k, Integrable (fun x => b i / (b i + 2) *
      (if vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i then (1 : ℝ) else 0)) F := by
    intro i _
    exact (integrable_of_bdd (Measurable.ite (hm (measurableSet_Ioi.inter measurableSet_Iio))
      measurable_const measurable_const) 1 fun x => by split_ifs <;> norm_num).const_mul _
  rw [integral_add i1 (integrable_finsetSum _ i2), integral_neg, integral_finsetSum _ i2,
    integral_ite_one (p := fun x => lam / 2 < sG G x) (hm measurableSet_Ioi)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_ite_one
    (p := fun x => vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i)
    (hm (measurableSet_Ioi.inter measurableSet_Iio))]
  rfl

/-- `Ũ` is differentiable with derivative `Dfun` at every `λ ≥ 0`. -/
theorem hasDerivAt_Ut [NullSingletonClass G] (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k)
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) : HasDerivAt (Ut F G k b) (Dfun F G k b lam0) lam0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := F) (x₀ := lam0)
    (F := fun lam x => Uint G k b lam x) (F' := fun x => Dpt k b lam0 (sG G x))
    (bound := fun _ => 1) (s := univ) univ_mem
    (Eventually.of_forall fun lam => (measurable_Uint lam).aestronglyMeasurable)
    (integrable_Uint hb lam0)
    ((measurable_Dpt lam0).comp (measurable_sG (G := G))).aestronglyMeasurable
    (ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul fun lam _ mu _ => by
      rw [Real.dist_eq, Real.dist_eq]
      simpa using abs_Uint_sub_le hb lam mu x)
    (integrable_const 1)
    (by
      filter_upwards [ae_not_kink (k := k) (b := b) hS lam0] with x hx
      simp only [Uint_eq_hfun]
      exact hasDerivAt_hfun hb hk hlam0 (sG_nonneg x) hx)
  rw [integral_Dpt] at h
  exact h.2

/-! ### Minimisers of `Ũ` are roots -/

lemma deriv_sign_of_isMinOn {f : ℝ → ℝ} {a c x0 d : ℝ} (hmin : IsMinOn f (Set.Icc a c) x0)
    (hx : x0 ∈ Set.Icc a c) (hd : HasDerivAt f d x0) : (x0 < c → 0 ≤ d) ∧ (a < x0 → d ≤ 0) := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  constructor
  · intro hxc
    by_contra hneg
    push_neg at hneg
    have h1 : Tendsto (slope f x0) (𝓝[>] x0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
    have h2 : ∀ᶠ y in 𝓝[>] x0, slope f x0 y < 0 := h1.eventually_lt_const hneg
    have h3 : ∀ᶠ y in 𝓝[>] x0, y ∈ Set.Ioo x0 c := Ioo_mem_nhdsGT hxc
    obtain ⟨y, hy1, hy2⟩ := (h2.and h3).exists
    have hfy : f x0 ≤ f y := hmin ⟨le_trans hx.1 hy2.1.le, hy2.2.le⟩
    rw [slope_def_field] at hy1
    have : 0 < y - x0 := sub_pos.2 hy2.1
    have := (div_neg_iff.1 hy1)
    rcases this with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> linarith
  · intro hax
    by_contra hpos
    push_neg at hpos
    have h1 : Tendsto (slope f x0) (𝓝[<] x0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
    have h2 : ∀ᶠ y in 𝓝[<] x0, 0 < slope f x0 y := h1.eventually_const_lt hpos
    have h3 : ∀ᶠ y in 𝓝[<] x0, y ∈ Set.Ioo a x0 := Ioo_mem_nhdsLT hax
    obtain ⟨y, hy1, hy2⟩ := (h2.and h3).exists
    have hfy : f x0 ≤ f y := hmin ⟨hy2.1.le, le_trans hy2.2.le hx.2⟩
    rw [slope_def_field] at hy1
    have : y - x0 < 0 := sub_neg.2 hy2.2
    have := (div_pos_iff.1 hy1)
    rcases this with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> linarith

lemma PS_Ioi_zero (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) : PS F G (Ioi 0) = 1 := by
  unfold PS
  have hm := measurable_sG (G := G)
  have e : sG G ⁻¹' Ioi 0 = (sG G ⁻¹' {0})ᶜ := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h e; rw [e] at h; exact lt_irrefl 0 h
    · intro h; exact lt_of_le_of_ne (sG_nonneg x) (Ne.symm h)
  rw [e, measureReal_compl (hm (measurableSet_singleton 0))]
  simp [Measure.real, hS 0]

/-- **Theorem `thm:bets` (b), the equation for `λ*`.**  Every minimiser `λ*` of `Ũ` on
`[0, b_1 + 2]` is positive and is a root of
`Pr(S > λ/2) = ∑_i (b_i/(b_i+2)) Pr(v_{i+1}(λ) < S < v_i(λ))`. -/
theorem minimiser_root (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) [NullSingletonClass G]
    (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar) :
    0 < lamStar ∧ PS F G (Ioi (lamStar / 2)) = ∑ i ∈ Finset.Icc 1 k,
      b i / (b i + 2) * PS F G (Ioo (vv k b lamStar (i + 1)) (vv k b lamStar i)) := by
  have hb1 := hb.pos le_rfl hk
  have hd := hasDerivAt_Ut hS hb hk hls.1
  have hsign := deriv_sign_of_isMinOn hmin hls hd
  have hpos : 0 < lamStar := by
    rcases hls.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := hsign.1 (by rw [← h]; linarith)
      rw [← h] at h0
      unfold Dfun at h0
      rw [show (0 : ℝ) / 2 = 0 by norm_num, PS_Ioi_zero hS] at h0
      have : ∑ i ∈ Finset.Icc 1 k, b i / (b i + 2) *
          PS F G (Ioo (vv k b 0 (i + 1)) (vv k b 0 i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [vv, PS]
      linarith
  have hle := hsign.2 hpos
  have hge : 0 ≤ Dfun F G k b lamStar := by
    rcases hls.2.lt_or_eq with h | h
    · exact hsign.1 h
    · unfold Dfun
      have e : PS F G (Ioi (lamStar / 2)) = 0 := by
        unfold PS
        have : sG G ⁻¹' Ioi (lamStar / 2) = ∅ := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
          have := sG_le_one (G := G) x; rw [h]; linarith
        rw [this]; simp
      rw [e]
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 k, b i / (b i + 2) *
          PS F G (Ioo (vv k b lamStar (i + 1)) (vv k b lamStar i)) :=
        Finset.sum_nonneg fun i hi => mul_nonneg (div_nonneg (hb.nonneg (Finset.mem_Icc.1 hi).2)
          (by linarith [hb.nonneg (Finset.mem_Icc.1 hi).2])) measureReal_nonneg
      linarith
  refine ⟨hpos, ?_⟩
  have : Dfun F G k b lamStar = 0 := le_antisymm hle hge
  unfold Dfun at this
  linarith

end prob

/-! ### The equilibrium of part (b) -/

section equilibrium

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {k : ℕ}
  {b : ℕ → ℝ}

/-- The first player's strategy of part (b) at `λ`: the first player bets `b_i` with the hands `x` such that
`v_{i+1} < s(x) < v_i`, checks with `v_1 < s(x) < λ/2`, always bets with `s(x) > λ/2`, and uses
the bet `b_i` on bluffs with total probability `b_i/(b_i+2) · Pr(v_{i+1} < S < v_i)`.  (Hands with
`s(x)` at one of the finitely many boundaries, a null set, are left free.) -/
def IsBetaStar (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (β : ℕ → ℝ → ℝ) : Prop :=
  IsStrat1 k β ∧
  (∀ x, ∀ i ∈ Finset.Icc 1 k, vv k b lam (i + 1) < sG G x → sG G x < vv k b lam i → β i x = 1) ∧
  (∀ x, vv k b lam 1 < sG G x → sG G x < lam / 2 → ∀ i ∈ Finset.Icc 1 k, β i x = 0) ∧
  (∀ x, lam / 2 < sG G x → ∑ i ∈ Finset.Icc 1 k, β i x = 1) ∧
  (∀ i ∈ Finset.Icc 1 k, ∫ x, β i x * (if lam / 2 < sG G x then 1 else 0) ∂F =
    b i / (b i + 2) * PS F G (Ioo (vv k b lam (i + 1)) (vv k b lam i)))

lemma others_zero {β : ℕ → ℝ → ℝ} (hβ : IsStrat1 k β) {x : ℝ} {i : ℕ} (hi : i ∈ Finset.Icc 1 k)
    (h1 : β i x = 1) : ∀ l ∈ Finset.Icc 1 k, l ≠ i → β l x = 0 := by
  classical
  intro l hl hli
  have hsub : ({i, l} : Finset ℕ) ⊆ Finset.Icc 1 k := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => (hβ.2 x).1 m hm)
  rw [Finset.sum_pair (Ne.symm hli), h1] at h
  have := (hβ.2 x).2
  have := (hβ.2 x).1 l hl
  linarith

lemma ioo_disjoint (hb : IsBets k b) {lam s : ℝ} (hlam : 0 ≤ lam) {i l : ℕ} (hli : l ≠ i)
    (h1 : vv k b lam (l + 1) < s) (h2 : s < vv k b lam l) (h3 : vv k b lam (i + 1) < s)
    (h4 : s < vv k b lam i) : False := by
  rcases Nat.lt_or_gt_of_ne hli with h | h
  · have := vv_anti hb hlam (show l + 1 ≤ i by omega); linarith
  · have := vv_anti hb hlam (show i + 1 ≤ l by omega); linarith

/-- Against `γ^λ` (`λ ≤ b_1 + 2`), the bet `b_i` with any hand gains
`max(2s - λ, b_i(λ/(b_i+2) - 2s))`. -/
lemma Delta_gammaLam [NullSingletonClass G] (hb : IsBets k b) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2)) {γ : ℕ → ℝ → ℝ} (hγ : IsGammaLam G k b lam γ)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 k) (x : ℝ) :
    Delta G (b i) (γ i) x = max (2 * sG G x - lam) (b i * (lam / (b i + 2) - 2 * sG G x)) := by
  have hi' := Finset.mem_Icc.1 hi
  have hbi := hb.nonneg hi'.2
  have hb1 : b 1 ≤ b i := hb.le_of_le hi'.1 hi'.2
  have hpos : 0 < b i + 2 := by linarith
  have hC : min 1 (lam / (b i + 2)) = lam / (b i + 2) :=
    min_eq_right (by rw [div_le_one hpos]; linarith [hlam.2])
  have hg := hγ i hi
  rw [hC] at hg
  have hx : G {x} = 0 := measure_singleton x
  have h1 := Delta_topCall (bi := b i) hg hx
  have h2 := Delta_ge hbi hg.1 hg.2.1 hx
  rw [hg.2.2.2] at h2
  have e : (b i + 2) * (lam / (b i + 2)) = lam := by field_simp
  rw [e] at h1 h2
  refine le_antisymm ?_ (max_le h2.1 h2.2)
  rcases h1 with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma integrand_betaStar [NullSingletonClass G] (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2)) (hlam0 : 0 < lam) {γ : ℕ → ℝ → ℝ}
    (hγ : IsGammaLam G k b lam γ) {β : ℕ → ℝ → ℝ} (hβ : IsBetaStar F G k b lam β) {x : ℝ}
    (hx : sG G x ∉ kinks k b lam) :
    ∑ i ∈ Finset.Icc 1 k, β i x * Delta G (b i) (γ i) x = hfun k b lam (sG G x) := by
  obtain ⟨hS1, hval, hchk, hblf, -⟩ := hβ
  have hs0 := sG_nonneg (G := G) x
  rw [Finset.sum_congr rfl (fun i hi => by rw [Delta_gammaLam hb hlam hγ hi x])]
  rcases cases_of_not_kink hb hk hlam0 hs0 hx with hA | ⟨hB1, hB2⟩ | ⟨i, hi, hC1, hC2⟩
  · rw [hfun_A hb hs0 hA]
    have : ∀ l ∈ Finset.Icc 1 k, β l x * max (2 * sG G x - lam)
        (b l * (lam / (b l + 2) - 2 * sG G x)) = β l x * (2 * sG G x - lam) := by
      intro l hl
      congr 1
      refine max_eq_left ?_
      have hl' := (Finset.mem_Icc.1 hl).2
      rw [div_eq_mul_cc hl']
      have := hb.nonneg hl'
      have := lam_cc_le_half hb hlam.1 l
      nlinarith
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hblf x hA, one_mul]
  · rw [hfun_B hb hlam0 hB1 hB2]
    exact Finset.sum_eq_zero fun l hl => by rw [hchk x hB1 hB2 l hl, zero_mul]
  · rw [hfun_C hb hlam0 hi hC1 hC2, Finset.sum_eq_single_of_mem i hi, hval x i hi hC1 hC2,
      one_mul]
    · refine max_eq_right ?_
      have h1 := vv_le_half hb hlam.1 i
      have h2 : 0 ≤ hfun k b lam (sG G x) := le_trans (le_max_left _ _) (base_le_bestOf _ _ _)
      rw [hfun_C hb hlam0 hi hC1 hC2] at h2
      linarith
    · intro l hl hli
      rw [others_zero hS1 hi (hval x i hi hC1 hC2) l hl hli, zero_mul]

/-- Against `γ^λ`, the strategy `β` of part (b) wins `W₀ + Ũ(λ)`. -/
theorem W_betaStar [NullSingletonClass G] (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2)) (hlam0 : 0 < lam)
    {γ : ℕ → ℝ → ℝ} (hγ : IsGammaLam G k b lam γ) {β : ℕ → ℝ → ℝ}
    (hβ : IsBetaStar F G k b lam β) :
    W F G k b β γ = W0 F G + Ut F G k b lam := by
  have hγs : IsStrat2 k γ := fun i hi => ⟨(hγ i hi).1, (hγ i hi).2.1⟩
  rw [W_eq hβ.1 hγs]
  congr 1
  unfold Ut
  refine integral_congr_ae ?_
  filter_upwards [ae_not_kink (k := k) (b := b) hS lam] with x hx
  rw [integrand_betaStar hb hk hlam hlam0 hγ hβ hx, Uint_eq_hfun]

/-! #### The second player's side -/

/-- What calling the bet `bi` with the hand `y` changes, against a bet with the hand `x`. -/
def phi (bi x y : ℝ) : ℝ := (1 + bi) * sgn (x - y) - 1

lemma betDiff_sub (bi g g' x y : ℝ) :
    betDiff bi g' x y - betDiff bi g x y = (g' - g) * phi bi x y := by
  unfold betDiff phi; ring

lemma phi_gt {bi x y : ℝ} (h : y < x) : phi bi x y = bi := by
  unfold phi sgn; rw [if_pos (sub_pos.2 h)]; ring

lemma phi_lt {bi x y : ℝ} (h : x < y) : phi bi x y = -(bi + 2) := by
  unfold phi sgn; rw [if_neg (not_lt.2 (sub_nonpos.2 h.le)), if_pos (sub_neg.2 h)]; ring

lemma phi_bounds {bi : ℝ} (hbi : 0 ≤ bi) (x y : ℝ) : -(bi + 2) ≤ phi bi x y ∧ phi bi x y ≤ bi := by
  rcases lt_trichotomy x y with h | h | h
  · rw [phi_lt h]; constructor <;> linarith
  · subst h; unfold phi sgn; simp; constructor <;> linarith
  · rw [phi_gt h]; constructor <;> linarith

lemma measurable_phi (bi y : ℝ) : Measurable fun x => phi bi x y := by
  unfold phi
  exact (measurable_const.mul (measurable_sgn.comp (measurable_id.sub measurable_const))).sub
    measurable_const

/-- `z_i(y)` against `β`: it is `≤ 0` when every bluff is below `y`, and `≥ 0` when every value
bet with `b_i` is above `y`. -/
lemma z_bounds (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) {β : ℕ → ℝ → ℝ} (hβ : IsBetaStar F G k b lam β) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 k) (y : ℝ) :
    ((∀ x, lam / 2 < sG G x → x < y) → ∫ x, β i x * phi (b i) x y ∂F ≤ 0) ∧
      ((∀ x, sG G x < vv k b lam i → y < x) → 0 ≤ ∫ x, β i x * phi (b i) x y ∂F) := by
  classical
  obtain ⟨hS1, hval, hchk, -, hbl⟩ := hβ
  have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
  have hm := measurable_sG (G := G)
  have hβm := hS1.1 i hi
  have hβ01 : ∀ x, 0 ≤ β i x ∧ β i x ≤ 1 := fun x =>
    ⟨(hS1.2 x).1 i hi, le_trans (Finset.single_le_sum (fun l hl => (hS1.2 x).1 l hl) hi)
      (hS1.2 x).2⟩
  set V : ℝ → ℝ := fun x =>
    if vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i then 1 else 0 with hV
  set Bl : ℝ → ℝ := fun x => if lam / 2 < sG G x then 1 else 0 with hBl
  set R : ℝ → ℝ := fun x => b i * V x - (b i + 2) * (β i x * Bl x) with hR
  have hVm : Measurable V := Measurable.ite (hm (measurableSet_Ioi.inter measurableSet_Iio))
    measurable_const measurable_const
  have hBlm : Measurable Bl := Measurable.ite (hm measurableSet_Ioi) measurable_const
    measurable_const
  have iV : Integrable V F := integrable_of_bdd hVm 1 fun x => by
    simp only [hV]; split_ifs <;> norm_num
  have iBl : Integrable (fun x => β i x * Bl x) F := integrable_of_bdd (hβm.mul hBlm) 1 fun x => by
    simp only [hBl]; split_ifs <;> simp [abs_of_nonneg (hβ01 x).1, (hβ01 x).2]
  have iR : Integrable R F := (iV.const_mul _).sub (iBl.const_mul _)
  have iL : Integrable (fun x => β i x * phi (b i) x y) F :=
    integrable_of_bdd (hβm.mul (measurable_phi _ y)) (b i + 2) fun x => by
      rw [abs_mul, abs_of_nonneg (hβ01 x).1]
      have := phi_bounds hbi x y
      have h' : |phi (b i) x y| ≤ b i + 2 := abs_le.2 ⟨this.1, by linarith⟩
      nlinarith [abs_nonneg (phi (b i) x y), (hβ01 x).2]
  have hRint : ∫ x, R x ∂F = 0 := by
    simp only [hR]
    rw [integral_sub (iV.const_mul _) (iBl.const_mul _), integral_const_mul, integral_const_mul,
      hbl i hi]
    have : ∫ x, V x ∂F = PS F G (Ioo (vv k b lam (i + 1)) (vv k b lam i)) := by
      simp only [hV]
      rw [integral_ite_one (p := fun x => vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i)
        (hm (measurableSet_Ioi.inter measurableSet_Iio))]
      rfl
    rw [this]
    have : b i + 2 ≠ 0 := by linarith
    field_simp; ring
  -- pointwise description off the kinks
  have key : ∀ x, sG G x ∉ kinks k b lam →
      (lam / 2 < sG G x ∧ R x = -(b i + 2) * β i x) ∨
      (vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i ∧ β i x = 1 ∧ R x = b i) ∨
      (β i x = 0 ∧ R x = 0) := by
    intro x hx
    have hs0 := sG_nonneg (G := G) x
    rcases cases_of_not_kink hb hk hlam0 hs0 hx with hA | ⟨hB1, hB2⟩ | ⟨l, hl, hC1, hC2⟩
    · left
      refine ⟨hA, ?_⟩
      have : V x = 0 := by
        simp only [hV]; rw [if_neg]
        rintro ⟨-, h⟩; have := vv_le_half hb hlam0.le i; linarith
      simp only [hR, this, hBl, if_pos hA]; ring
    · right; right
      have h0 := hchk x hB1 hB2 i hi
      refine ⟨h0, ?_⟩
      have : V x = 0 := by
        simp only [hV]; rw [if_neg]
        rintro ⟨-, h⟩; have := vv_anti hb hlam0.le (Finset.mem_Icc.1 hi).1; linarith
      simp only [hR, this, h0]; ring
    · by_cases hli : l = i
      · subst hli
        right; left
        have h1 := hval x l hi hC1 hC2
        refine ⟨hC1, hC2, h1, ?_⟩
        have : Bl x = 0 := by
          simp only [hBl]; rw [if_neg]; have := vv_le_half hb hlam0.le l; linarith
        simp only [hR, hV, if_pos (And.intro hC1 hC2), this]; ring
      · right; right
        have h0 := others_zero hS1 hl (hval x l hl hC1 hC2) i hi (Ne.symm hli)
        refine ⟨h0, ?_⟩
        have : V x = 0 := by
          simp only [hV]; rw [if_neg]
          rintro ⟨h3, h4⟩; exact ioo_disjoint hb hlam0.le hli hC1 hC2 h3 h4
        simp only [hR, this, h0]; ring
  have hae := ae_not_kink (k := k) (b := b) hS lam
  constructor
  · intro hA
    rw [← hRint]
    refine integral_mono_ae iL iR ?_
    filter_upwards [hae] with x hx
    rcases key x hx with ⟨h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, phi_lt (hA x h1)]; ring_nf; rfl
    · rw [h2, h1, one_mul]; exact (phi_bounds hbi x y).2
    · rw [h2, h1, zero_mul]
  · intro hB
    rw [← hRint]
    refine integral_mono_ae iR iL ?_
    filter_upwards [hae] with x hx
    rcases key x hx with ⟨-, h2⟩ | ⟨-, h1, h3, h2⟩ | ⟨h1, h2⟩
    · show R x ≤ β i x * phi (b i) x y
      rw [h2]
      have := (phi_bounds hbi x y).1
      nlinarith [(hβ01 x).1]
    · show R x ≤ β i x * phi (b i) x y
      rw [h2, h3, one_mul, phi_gt (hB x h1)]
    · show R x ≤ β i x * phi (b i) x y
      rw [h2, h1, zero_mul]

lemma W_eq_prod {β γ : ℕ → ℝ → ℝ} (hβ : IsStrat1 k β) (hγ : IsStrat2 k γ) :
    Integrable (fun p : ℝ × ℝ =>
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2) (F.prod G) ∧
    W F G k b β γ = W0 F G + ∫ p, ∑ i ∈ Finset.Icc 1 k,
      β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 ∂(F.prod G) := by
  have hs : Measurable fun p : ℝ × ℝ => sgn (p.1 - p.2) :=
    measurable_sgn.comp (measurable_fst.sub measurable_snd)
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      Measurable fun p : ℝ × ℝ => β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 := fun i hi =>
    ((hβ.1 i hi).comp measurable_fst).mul (measurable_betDiff (hγ i hi).1)
  have hdiff : Measurable fun p : ℝ × ℝ =>
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 :=
    Finset.measurable_sum _ hterm
  have hbound : ∀ p : ℝ × ℝ,
      |∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2| ≤
        ∑ i ∈ Finset.Icc 1 k, (4 + |b i|) := by
    intro p
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    have hβ0 := (hβ.2 p.1).1 i hi
    have hβ1 : β i p.1 ≤ 1 := le_trans (Finset.single_le_sum (fun l hl => (hβ.2 p.1).1 l hl) hi)
      (hβ.2 p.1).2
    rw [abs_of_nonneg hβ0]
    have := abs_betDiff_le (bi := b i) ((hγ i hi).2 p.2).1 ((hγ i hi).2 p.2).2 p.1 p.2
    nlinarith [abs_nonneg (betDiff (b i) (γ i p.2) p.1 p.2)]
  have hint_diff := integrable_of_bdd (μ := F.prod G) hdiff _ hbound
  have hint_s : Integrable (fun p : ℝ × ℝ => sgn (p.1 - p.2)) (F.prod G) :=
    integrable_of_bdd hs 1 fun p => abs_sgn_le _
  have hpay : (fun p : ℝ × ℝ => payoffK k b β γ p.1 p.2) = fun p =>
      sgn (p.1 - p.2) + ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2 := by
    funext p; have := payoffK_eq k b β γ p.1 p.2; linarith
  refine ⟨hint_diff, ?_⟩
  unfold W W0
  rw [hpay, integral_add hint_s hint_diff]

/-- Against the strategy `β` of part (b), `γ^λ*` is a best reply. -/
theorem gammaLam_best [NullSingletonClass G] (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b)
    (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) (b 1 + 2)) (hlam0 : 0 < lam)
    {γ : ℕ → ℝ → ℝ} (hγ : IsGammaLam G k b lam γ) {β : ℕ → ℝ → ℝ}
    (hβ : IsBetaStar F G k b lam β) {γ' : ℕ → ℝ → ℝ} (hγ' : IsStrat2 k γ') :
    W F G k b β γ ≤ W F G k b β γ' := by
  have hγs : IsStrat2 k γ := fun i hi => ⟨(hγ i hi).1, (hγ i hi).2.1⟩
  obtain ⟨i1, e1⟩ := W_eq_prod (F := F) (G := G) (b := b) hβ.1 hγs
  obtain ⟨i2, e2⟩ := W_eq_prod (F := F) (G := G) (b := b) hβ.1 hγ'
  rw [e1, e2]
  refine add_le_add le_rfl ?_
  rw [← sub_nonneg, ← integral_sub i2 i1]
  have hfun_eq : (fun p : ℝ × ℝ => ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ' i p.2) p.1 p.2 -
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * betDiff (b i) (γ i p.2) p.1 p.2) = fun p =>
      ∑ i ∈ Finset.Icc 1 k, β i p.1 * ((γ' i p.2 - γ i p.2) * phi (b i) p.1 p.2) := by
    funext p
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, betDiff_sub]
  have hβ01 : ∀ i ∈ Finset.Icc 1 k, ∀ x, 0 ≤ β i x ∧ β i x ≤ 1 := fun i hi x =>
    ⟨(hβ.1.2 x).1 i hi, le_trans (Finset.single_le_sum (fun l hl => (hβ.1.2 x).1 l hl) hi)
      (hβ.1.2 x).2⟩
  have hT : ∀ i ∈ Finset.Icc 1 k, Integrable (fun p : ℝ × ℝ =>
      β i p.1 * ((γ' i p.2 - γ i p.2) * phi (b i) p.1 p.2)) (F.prod G) := by
    intro i hi
    have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
    refine integrable_of_bdd (((hβ.1.1 i hi).comp measurable_fst).mul
      ((((hγ' i hi).1.comp measurable_snd).sub ((hγs i hi).1.comp measurable_snd)).mul
        ((measurable_const.mul (measurable_sgn.comp (measurable_fst.sub measurable_snd))).sub
          measurable_const))) (b i + 2) fun p => ?_
    rw [abs_mul, abs_mul]
    have h1 : |β i p.1| ≤ 1 := abs_le.2 ⟨by linarith [(hβ01 i hi p.1).1], (hβ01 i hi p.1).2⟩
    have h2 : |γ' i p.2 - γ i p.2| ≤ 1 := abs_le.2 ⟨by linarith [((hγ' i hi).2 p.2).1,
      ((hγs i hi).2 p.2).2], by linarith [((hγ' i hi).2 p.2).2, ((hγs i hi).2 p.2).1]⟩
    have h3 : |phi (b i) p.1 p.2| ≤ b i + 2 := by
      have := phi_bounds hbi p.1 p.2; exact abs_le.2 ⟨this.1, by linarith⟩
    calc |β i p.1| * (|γ' i p.2 - γ i p.2| * |phi (b i) p.1 p.2|) ≤ 1 * (1 * (b i + 2)) := by
          gcongr
      _ = b i + 2 := by ring
  rw [hfun_eq, integral_finsetSum _ hT]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [integral_prod_symm _ (hT i hi)]
  refine integral_nonneg fun y => ?_
  show (0 : ℝ) ≤ _
  have e : (fun x => β i x * ((γ' i y - γ i y) * phi (b i) x y)) =
      fun x => (γ' i y - γ i y) * (β i x * phi (b i) x y) := by funext x; ring
  rw [e, integral_const_mul]
  obtain ⟨zA, zB⟩ := z_bounds hS hb hk hlam0 hβ hi y
  -- the threshold `γ_i` is the top-call strategy with total `λ c_i`
  have hi' := Finset.mem_Icc.1 hi
  have hbi := hb.nonneg hi'.2
  have hpos : 0 < b i + 2 := by linarith
  have hC : min 1 (lam / (b i + 2)) = lam / (b i + 2) :=
    min_eq_right (by rw [div_le_one hpos]; linarith [hlam.2, hb.le_of_le hi'.1 hi'.2])
  have hg := hγ i hi
  rw [hC] at hg
  obtain ⟨hgm, hg01, hthr, hint⟩ := hg
  have hgi := integrable_strat (G := G) hgm hg01
  have hy : G {y} = 0 := measure_singleton y
  have hsplit := integral_split hgi hy
  have hcc : lam / (b i + 2) = lam * cc k b i := div_eq_mul_cc hi'.2 lam
  have hγ'01 := (hγ' i hi).2 y
  rcases (hg01 y).1.lt_or_eq with hgy | hgy
  · -- `γ_i(y) > 0`: every hand above `y` calls, so `s(y) ≤ λ c_i` and every bluff is below `y`
    have hA : ∀ x, lam / 2 < sG G x → x < y := by
      intro x hx
      by_contra hc
      push_neg at hc
      have h1 : sG G x ≤ sG G y := antitone_sG hc
      have hIoi : ∫ t in Ioi y, γ i t ∂G = sG G y := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hthr y t ht hgy), setIntegral_const,
          smul_eq_mul, mul_one]; rfl
      have h2 := (setIntegral_strat_bounds (G := G) hgm hg01 (Iio y) measurableSet_Iio).1
      have h3 := lam_cc_le_half hb hlam.1 i
      linarith
    rcases (hg01 y).2.lt_or_eq with hgy1 | hgy1
    · -- `0 < γ_i(y) < 1`: also every value bet is above `y`, so `z_i(y) = 0`
      have hB : ∀ x, sG G x < vv k b lam i → y < x := by
        intro x hx
        by_contra hc
        push_neg at hc
        have h1 : sG G y ≤ sG G x := antitone_sG hc
        have hzero : ∀ t ∈ Iio y, γ i t = 0 := fun t ht => by
          rcases (hg01 t).1.lt_or_eq with h | h
          · exact absurd (hthr t y ht h) hgy1.ne
          · exact h.symm
        have hIio : ∫ t in Iio y, γ i t ∂G = 0 := by
          rw [setIntegral_congr_fun measurableSet_Iio hzero]; simp
        have h2 := (setIntegral_strat_bounds (G := G) hgm hg01 (Ioi y) measurableSet_Ioi).2
        have h3 := vv_lt_cc hb hlam0 hi'.2
        unfold sG at h1 hx
        linarith
      have := le_antisymm (zA hA) (zB hB)
      rw [this, mul_zero]
    · rw [hgy1]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hγ'01.2]) (zA hA)
  · -- `γ_i(y) = 0`: no hand below `y` calls, so `s(y) ≥ λ c_i` and every value bet is above `y`
    have hB : ∀ x, sG G x < vv k b lam i → y < x := by
      intro x hx
      by_contra hc
      push_neg at hc
      have h1 : sG G y ≤ sG G x := antitone_sG hc
      have hzero : ∀ t ∈ Iio y, γ i t = 0 := fun t ht => by
        rcases (hg01 t).1.lt_or_eq with h | h
        · have := hthr t y ht h; rw [← hgy] at this; norm_num at this
        · exact h.symm
      have hIio : ∫ t in Iio y, γ i t ∂G = 0 := by
        rw [setIntegral_congr_fun measurableSet_Iio hzero]; simp
      have h2 := (setIntegral_strat_bounds (G := G) hgm hg01 (Ioi y) measurableSet_Ioi).2
      have h3 := vv_lt_cc hb hlam0 hi'.2
      unfold sG at h1 hx
      linarith
    rw [← hgy, sub_zero]
    exact mul_nonneg hγ'01.1 (zB hB)

/-- **Theorem `thm:bets` (b), the equilibrium.**  Let the hands be independent with
`Pr(X = Y) = 0`, let neither `G` nor the distribution of `S = s(X)` have atoms, and let `λ*`
minimise `Ũ` on `[0, b_1 + 2]`.  Then `λ* > 0` solves the equation of the theorem, and for every
strategy `β` of the first player as described in the theorem and every `γ^{λ*}` the pair
`(β, γ^{λ*})` is an equilibrium with payoff `W₀ + Ũ(λ*)`. -/
theorem thm_bets_b (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) [NullSingletonClass G]
    (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar) :
    0 < lamStar ∧
    PS F G (Ioi (lamStar / 2)) = ∑ i ∈ Finset.Icc 1 k,
      b i / (b i + 2) * PS F G (Ioo (vv k b lamStar (i + 1)) (vv k b lamStar i)) ∧
    ∀ β γ, IsBetaStar F G k b lamStar β → IsGammaLam G k b lamStar γ →
      W F G k b β γ = W0 F G + Ut F G k b lamStar ∧
      (∀ β', IsStrat1 k β' → W F G k b β' γ ≤ W F G k b β γ) ∧
      (∀ γ', IsStrat2 k γ' → W F G k b β γ ≤ W F G k b β γ') := by
  obtain ⟨hpos, hroot⟩ := minimiser_root hties hS hb hk hls hmin
  refine ⟨hpos, hroot, fun β γ hβ hγ => ?_⟩
  have hW := W_betaStar hS hb hk hls hpos hγ hβ
  refine ⟨hW, fun β' hβ' => ?_, fun γ' hγ' => gammaLam_best hS hb hk hls hpos hγ hβ hγ'⟩
  rw [hW]
  exact W_gammaLam_le hties hb hls hγ hβ'

end equilibrium

end VNGeneral.BetsB
