import KuhnLean.VNGeneral.BetsDeck

/-!
# Several bet sizes, the deck of `n` cards: the hinge form of `Udeck` and its one-sided slopes

Theorem `thm:bets` (c) gives the total value `n(n-1)V` as the least value of

  `Udeck λ = ∑_{j<n} max{0, 2j - λ, max_i b_i (λ/(b_i+2) - 1 - 2j)}`

on `[0, (b_1+2)n]` (`BetsDeck.Udeck`).  For the certificate of the value (`BetsValue.lean`) we need
the one-sided slopes of `Udeck` at a minimiser.  Write `c_i = 1/(b_i+2)` (`cc`) and
`a_i = 2 c_i c_{i-1}` (`aa`), and let `φ_i = b_i (λ c_i - 1 - 2j)` (`phi`, with `φ_0 = 0`, the
check) be what the bet `b_i` for value wins with the card `j` (the card with `j` higher cards)
against `γ^λ`.  Then `φ_i - φ_{i-1} = (b_i - b_{i-1})(a_i λ - (1+2j))` (`phi_step`), and the
summand of the card `j` is the sum of hinges

  `max(2j - λ, 0) + ∑_{i=1}^k (b_i - b_{i-1}) max(a_i λ - (1+2j), 0)`

(`summand_eq`): the bluff hinge and the value hinges, at which the best bet for value changes from
`b_{i-1}` to `b_i`.  As `a_i` does not increase with `i`, the value hinges that are active on the right of
`λ` (`1 + 2j ≤ a_i λ`) are those of the bets `1, …, rR` (`filter_rR`), and those active on the left
(`1 + 2j < a_i λ`) are those of `1, …, rL`; the value part `hingeV` of the summand is `φ_{rR}`, and
also `φ_{rL}` (`hingeV_eq_rR`, `hingeV_eq_rL`).  The right slope of the summand is
`-[λ < 2j] + b_{rR} c_{rR}` and its left slope is `-[λ ≤ 2j] + b_{rL} c_{rL}` (`slR_eq`,
`slL_eq`); `Udeck` is affine on each side of `λ` with the sums of these slopes (`Udeck_rlin`,
`Udeck_llin`), and at a minimiser on `[0, (b_1+2)n]` the left slope is `≤ 0` and the right slope
`≥ 0` (`slopes_of_min`).
-/

namespace VNGeneral.BetsValueHinge

open Finset VNGeneral.BetsCommon VNGeneral.BetsDeck

/-! ### One-sided affinity -/

/-- `f` is affine with slope `a` on a right neighbourhood `[m, m + δ]` of `m`. -/
def RLin (f : ℝ → ℝ) (m a : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → f (m + ε) = f m + ε * a

/-- `f` is affine with slope `a` on a left neighbourhood `[m - δ, m]` of `m`. -/
def LLin (f : ℝ → ℝ) (m a : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → f (m - ε) = f m - ε * a

lemma RLin.add {f g : ℝ → ℝ} {m a c : ℝ} (hf : RLin f m a) (hg : RLin g m c) :
    RLin (fun x => f x + g x) m (a + c) := by
  obtain ⟨δ, hδ, h⟩ := hf
  obtain ⟨δ', hδ', h'⟩ := hg
  exact ⟨min δ δ', lt_min hδ hδ', fun ε hε hεδ => by
    dsimp only
    rw [h ε hε (hεδ.trans (min_le_left _ _)), h' ε hε (hεδ.trans (min_le_right _ _))]; ring⟩

lemma LLin.add {f g : ℝ → ℝ} {m a c : ℝ} (hf : LLin f m a) (hg : LLin g m c) :
    LLin (fun x => f x + g x) m (a + c) := by
  obtain ⟨δ, hδ, h⟩ := hf
  obtain ⟨δ', hδ', h'⟩ := hg
  exact ⟨min δ δ', lt_min hδ hδ', fun ε hε hεδ => by
    dsimp only
    rw [h ε hε (hεδ.trans (min_le_left _ _)), h' ε hε (hεδ.trans (min_le_right _ _))]; ring⟩

lemma RLin.const_mul {f : ℝ → ℝ} {m a : ℝ} (hf : RLin f m a) (c : ℝ) :
    RLin (fun x => c * f x) m (c * a) := by
  obtain ⟨δ, hδ, h⟩ := hf
  exact ⟨δ, hδ, fun ε hε hεδ => by dsimp only; rw [h ε hε hεδ]; ring⟩

lemma LLin.const_mul {f : ℝ → ℝ} {m a : ℝ} (hf : LLin f m a) (c : ℝ) :
    LLin (fun x => c * f x) m (c * a) := by
  obtain ⟨δ, hδ, h⟩ := hf
  exact ⟨δ, hδ, fun ε hε hεδ => by dsimp only; rw [h ε hε hεδ]; ring⟩

lemma RLin.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ} {m : ℝ}
    (h : ∀ i ∈ S, RLin (f i) m (a i)) :
    RLin (fun x => ∑ i ∈ S, f i x) m (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ => by simp⟩
  | insert i S hi ih =>
    have h2 := (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h2

lemma LLin.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ} {m : ℝ}
    (h : ∀ i ∈ S, LLin (f i) m (a i)) :
    LLin (fun x => ∑ i ∈ S, f i x) m (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ => by simp⟩
  | insert i S hi ih =>
    have h2 := (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h2

/-- The bluff hinge `max(p - x, 0)` on the right of `m`. -/
lemma rlin_down (p m : ℝ) : RLin (fun x => max (p - x) 0) m (if m < p then -1 else 0) := by
  by_cases h : m < p
  · refine ⟨p - m, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- The bluff hinge `max(p - x, 0)` on the left of `m`. -/
lemma llin_down (p m : ℝ) : LLin (fun x => max (p - x) 0) m (if m ≤ p then -1 else 0) := by
  by_cases h : m ≤ p
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨m - p, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- A value hinge `max(a x - p, 0)`, `a ≥ 0`, on the right of `m`. -/
lemma rlin_hinge {a : ℝ} (ha : 0 ≤ a) (p m : ℝ) :
    RLin (fun x => max (a * x - p) 0) m (if p ≤ a * m then a else 0) := by
  by_cases h : p ≤ a * m
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    have e : a * (m + ε) - p = (a * m - p) + a * ε := by ring
    have hae : 0 ≤ a * ε := mul_nonneg ha hε.le
    rw [ite_eq_left h, e, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · push Not at h
    refine ⟨(p - a * m) / (a + 1), div_pos (by linarith) (by linarith), fun ε hε hεδ => ?_⟩
    dsimp only
    have h1 : ε * (a + 1) ≤ p - a * m := by rwa [le_div_iff₀ (by linarith)] at hεδ
    have e : a * (m + ε) - p = (a * m - p) + a * ε := by ring
    have e2 : ε * (a + 1) = a * ε + ε := by ring
    rw [ite_eq_right (not_le.2 h), e, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- A value hinge `max(a x - p, 0)`, `a ≥ 0`, on the left of `m`. -/
lemma llin_hinge {a : ℝ} (ha : 0 ≤ a) (p m : ℝ) :
    LLin (fun x => max (a * x - p) 0) m (if p < a * m then a else 0) := by
  by_cases h : p < a * m
  · refine ⟨(a * m - p) / (a + 1), div_pos (by linarith) (by linarith), fun ε hε hεδ => ?_⟩
    dsimp only
    have h1 : ε * (a + 1) ≤ a * m - p := by rwa [le_div_iff₀ (by linarith)] at hεδ
    have e : a * (m - ε) - p = (a * m - p) - a * ε := by ring
    have e2 : ε * (a + 1) = a * ε + ε := by ring
    rw [ite_eq_left h, e, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · push Not at h
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    have e : a * (m - ε) - p = (a * m - p) - a * ε := by ring
    have hae : 0 ≤ a * ε := mul_nonneg ha hε.le
    rw [ite_eq_right (not_lt.2 h), e, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-! ### Initial segments -/

/-- A downward closed subset of `[1, k]` is an initial segment. -/
lemma filter_initial (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s s', 1 ≤ s → s ≤ s' → P s' → P s) :
    (Icc 1 k).filter P = Icc 1 ((Icc 1 k).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : P (k + 1)
    · have e : (Icc 1 (k + 1)).filter P = Icc 1 (k + 1) := by
        ext s
        simp only [mem_filter, mem_Icc]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hP s (k + 1) h'.1 h'.2 h⟩⟩
      rw [e, Nat.card_Icc, Nat.add_sub_cancel]
    · have e : (Icc 1 (k + 1)).filter P = (Icc 1 k).filter P := by
        ext s
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          by_contra h4
          exact h (by rwa [show s = k + 1 by omega] at h3)
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [e]; exact ih

lemma mem_of_initial {k : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ s s', 1 ≤ s → s ≤ s' → P s' → P s) {s : ℕ} (hs : s ∈ Icc 1 k) :
    P s ↔ s ≤ ((Icc 1 k).filter P).card := by
  have e := filter_initial k P hP
  have h1 : s ∈ (Icc 1 k).filter P ↔ s ∈ Icc 1 ((Icc 1 k).filter P).card := by rw [← e]
  simp only [mem_filter, mem_Icc] at h1 hs
  constructor
  · intro h; exact (h1.1 ⟨hs, h⟩).2
  · intro h; exact (h1.2 ⟨hs.1, h⟩).2

/-! ### The pieces and the hinges -/

variable {k : ℕ} {b : ℕ → ℝ}

/-- `a_i = 2 c_i c_{i-1}`: the slope of the `i`-th value hinge per unit of `b_i - b_{i-1}`. -/
noncomputable def aa (k : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ := 2 * cc k b i * cc k b (i - 1)

/-- What the bet `b_i` for value wins with the card `j` against `γ^λ`:
`φ_i = b_i (λ c_i - 1 - 2j)`; `φ_0 = 0` is the check. -/
noncomputable def phi (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j i : ℕ) : ℝ :=
  b i * (lam * cc k b i - 1 - 2 * (j : ℝ))

/-- The value hinges of the card `j`: `∑_{i=1}^k (b_i - b_{i-1}) max(a_i λ - (1+2j), 0)`. -/
noncomputable def hingeV (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * max (aa k b i * lam - (1 + 2 * (j : ℝ))) 0

lemma aa_nonneg (hb : IsBets k b) (i : ℕ) : 0 ≤ aa k b i := by
  unfold aa
  have := cc_nonneg hb i
  have := cc_nonneg hb (i - 1)
  positivity

lemma aa_le_cc (hb : IsBets k b) (i : ℕ) : aa k b i ≤ cc k b i := by
  unfold aa
  have h1 := cc_nonneg hb i
  have h2 := cc_le_half hb (i - 1)
  nlinarith

lemma aa_anti (hb : IsBets k b) {i i' : ℕ} (hii : i ≤ i') : aa k b i' ≤ aa k b i := by
  unfold aa
  have a1 := cc_anti hb hii
  have a2 := cc_anti hb (show i - 1 ≤ i' - 1 by omega)
  have := mul_le_mul a1 a2 (cc_nonneg hb _) (cc_nonneg hb _)
  nlinarith

lemma phi_zero (hb : IsBets k b) (lam : ℝ) (j : ℕ) : phi k b lam j 0 = 0 := by
  simp [phi, hb.1]

/-- `φ_i - φ_{i-1} = (b_i - b_{i-1})(a_i λ - (1+2j))`. -/
lemma phi_step (hb : IsBets k b) {i : ℕ} (hi : i ∈ Icc 1 k) (lam : ℝ) (j : ℕ) :
    phi k b lam j i - phi k b lam j (i - 1) =
      (b i - b (i - 1)) * (aa k b i * lam - (1 + 2 * (j : ℝ))) := by
  rw [mem_Icc] at hi
  have e1 := b_mul_cc hb hi.2
  have e2 := b_mul_cc hb (show i - 1 ≤ k by omega)
  have e3 := cc_sub_cc hb hi.2
  unfold phi aa
  linear_combination lam * e1 - lam * e2 + 2 * lam * e3

lemma sum_phi_step (hb : IsBets k b) (lam : ℝ) (j : ℕ) {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Icc 1 r, (b i - b (i - 1)) * (aa k b i * lam - (1 + 2 * (j : ℝ))) =
      phi k b lam j r := by
  have h : ∀ i ∈ Icc 1 r, (b i - b (i - 1)) * (aa k b i * lam - (1 + 2 * (j : ℝ))) =
      phi k b lam j i - phi k b lam j (i - 1) := fun i hi =>
    (phi_step hb (by simp only [mem_Icc] at hi ⊢; omega) lam j).symm
  rw [sum_congr rfl h, sum_Icc_one_eq]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub (fun i => phi k b lam j i) r, phi_zero hb, sub_zero]

/-- If the value hinges with a non-negative argument are those of `1, …, r` and the others have a
non-positive one, the value hinges add up to `φ_r`. -/
lemma hingeV_eq_aux (hb : IsBets k b) (lam : ℝ) (j r : ℕ) (hrk : r ≤ k)
    (hup : ∀ l ∈ Icc 1 k, l ≤ r → 0 ≤ aa k b l * lam - (1 + 2 * (j : ℝ)))
    (hdown : ∀ l ∈ Icc 1 k, r < l → aa k b l * lam - (1 + 2 * (j : ℝ)) ≤ 0) :
    hingeV k b lam j = phi k b lam j r := by
  have h1 : hingeV k b lam j = ∑ l ∈ Icc 1 k,
      if l ≤ r then (b l - b (l - 1)) * (aa k b l * lam - (1 + 2 * (j : ℝ))) else 0 := by
    unfold hingeV
    refine sum_congr rfl fun l hl => ?_
    split_ifs with h
    · rw [max_eq_left (hup l hl h)]
    · rw [max_eq_right (hdown l hl (not_le.1 h)), mul_zero]
  rw [h1, ← sum_filter]
  have e : (Icc 1 k).filter (fun l => l ≤ r) = Icc 1 r := by
    ext l; simp only [mem_filter, mem_Icc]; omega
  rw [e, sum_phi_step hb lam j hrk]

/-! ### The active value bets on each side -/

/-- The value hinges of the card `j` that are active on the right of `λ` are those of the bets
`1, …, rR`: `rR` is the number of `i ∈ [1, k]` with `1 + 2j ≤ a_i λ`. -/
noncomputable def rR (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℕ :=
  ((Icc 1 k).filter fun i => 1 + 2 * (j : ℝ) ≤ aa k b i * lam).card

/-- The value hinges of the card `j` that are active on the left of `λ`, those with
`1 + 2j < a_i λ`, are those of the bets `1, …, rL`. -/
noncomputable def rL (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℕ :=
  ((Icc 1 k).filter fun i => 1 + 2 * (j : ℝ) < aa k b i * lam).card

lemma downR (hb : IsBets k b) (lam : ℝ) (j : ℕ) : ∀ s s', 1 ≤ s → s ≤ s' →
    1 + 2 * (j : ℝ) ≤ aa k b s' * lam → 1 + 2 * (j : ℝ) ≤ aa k b s * lam := by
  intro s s' _ hss h
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ha := aa_anti hb hss
  have ha0 := aa_nonneg hb s'
  have hlam : 0 ≤ lam := by
    by_contra hl
    push Not at hl
    have : aa k b s' * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hl.le
    linarith
  have := mul_le_mul_of_nonneg_right ha hlam
  linarith

lemma downL (hb : IsBets k b) (lam : ℝ) (j : ℕ) : ∀ s s', 1 ≤ s → s ≤ s' →
    1 + 2 * (j : ℝ) < aa k b s' * lam → 1 + 2 * (j : ℝ) < aa k b s * lam := fun s s' h1 hss h =>
  lt_of_lt_of_le h (by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have := downR hb lam j s s' h1 hss h.le
    have ha := aa_anti hb hss
    have ha0 := aa_nonneg hb s'
    have hlam : 0 ≤ lam := by
      by_contra hl
      push Not at hl
      have : aa k b s' * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hl.le
      linarith
    exact mul_le_mul_of_nonneg_right ha hlam)

lemma rR_le (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : rR k b lam j ≤ k := by
  unfold rR; exact (card_filter_le _ _).trans (by simp)

lemma rL_le (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : rL k b lam j ≤ k := by
  unfold rL; exact (card_filter_le _ _).trans (by simp)

lemma filter_rR (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    (Icc 1 k).filter (fun i => 1 + 2 * (j : ℝ) ≤ aa k b i * lam) = Icc 1 (rR k b lam j) :=
  filter_initial k _ (downR hb lam j)

lemma filter_rL (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    (Icc 1 k).filter (fun i => 1 + 2 * (j : ℝ) < aa k b i * lam) = Icc 1 (rL k b lam j) :=
  filter_initial k _ (downL hb lam j)

lemma mem_rR (hb : IsBets k b) (lam : ℝ) (j : ℕ) {i : ℕ} (hi : i ∈ Icc 1 k) :
    1 + 2 * (j : ℝ) ≤ aa k b i * lam ↔ i ≤ rR k b lam j :=
  mem_of_initial (P := fun i => 1 + 2 * (j : ℝ) ≤ aa k b i * lam) (downR hb lam j) hi

lemma mem_rL (hb : IsBets k b) (lam : ℝ) (j : ℕ) {i : ℕ} (hi : i ∈ Icc 1 k) :
    1 + 2 * (j : ℝ) < aa k b i * lam ↔ i ≤ rL k b lam j :=
  mem_of_initial (P := fun i => 1 + 2 * (j : ℝ) < aa k b i * lam) (downL hb lam j) hi

/-- An active value hinge forces `1 + 2j ≤ λ c_i` and `2(1 + 2j) ≤ λ`. -/
lemma val_bound (hb : IsBets k b) {lam : ℝ} {j i : ℕ} (h : 1 + 2 * (j : ℝ) ≤ aa k b i * lam) :
    1 + 2 * (j : ℝ) ≤ lam * cc k b i ∧ 2 * (1 + 2 * (j : ℝ)) ≤ lam := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ha0 := aa_nonneg hb i
  have ha1 := aa_le_cc hb i
  have hc := cc_le_half hb i
  have hlam : 0 < lam := by
    by_contra hl
    push Not at hl
    have : aa k b i * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hl
    linarith
  have h1 : aa k b i * lam ≤ cc k b i * lam := mul_le_mul_of_nonneg_right ha1 hlam.le
  have h2 : cc k b i * lam ≤ 1 / 2 * lam := mul_le_mul_of_nonneg_right hc hlam.le
  constructor
  · linarith
  · linarith

/-- The bet `i` is the right piece or below it: `1 + 2j ≤ λ c_i`. -/
lemma val_of_le_rR (hb : IsBets k b) {lam : ℝ} {j i : ℕ} (hi : i ∈ Icc 1 k)
    (h : i ≤ rR k b lam j) : 1 + 2 * (j : ℝ) ≤ lam * cc k b i :=
  (val_bound hb ((mem_rR hb lam j hi).2 h)).1

lemma val_of_le_rL (hb : IsBets k b) {lam : ℝ} {j i : ℕ} (hi : i ∈ Icc 1 k)
    (h : i ≤ rL k b lam j) : 1 + 2 * (j : ℝ) ≤ lam * cc k b i :=
  (val_bound hb ((mem_rL hb lam j hi).2 h).le).1

/-- If some value hinge is active on the right, then `2(1 + 2j) ≤ λ`; in particular the card does
not bluff. -/
lemma rR_pos (hb : IsBets k b) {lam : ℝ} {j : ℕ} (h : 1 ≤ rR k b lam j) :
    2 * (1 + 2 * (j : ℝ)) ≤ lam :=
  (val_bound hb ((mem_rR hb lam j (mem_Icc.2 ⟨le_rfl, h.trans (rR_le k b lam j)⟩)).2 h)).2

lemma rL_pos (hb : IsBets k b) {lam : ℝ} {j : ℕ} (h : 1 ≤ rL k b lam j) :
    2 * (1 + 2 * (j : ℝ)) ≤ lam :=
  (val_bound hb ((mem_rL hb lam j (mem_Icc.2 ⟨le_rfl, h.trans (rL_le k b lam j)⟩)).2 h).le).2

/-- The value hinges add up to `φ_{rR}`. -/
lemma hingeV_eq_rR (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    hingeV k b lam j = phi k b lam j (rR k b lam j) :=
  hingeV_eq_aux hb lam j _ (rR_le k b lam j)
    (fun l hl h => by have := (mem_rR hb lam j hl).2 h; linarith)
    (fun l hl h => by
      have h1 : ¬ (1 + 2 * (j : ℝ) ≤ aa k b l * lam) := fun h' => by
        have := (mem_rR hb lam j hl).1 h'; omega
      push Not at h1; linarith)

/-- The value hinges add up to `φ_{rL}`. -/
lemma hingeV_eq_rL (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    hingeV k b lam j = phi k b lam j (rL k b lam j) :=
  hingeV_eq_aux hb lam j _ (rL_le k b lam j)
    (fun l hl h => by have := (mem_rL hb lam j hl).2 h; linarith)
    (fun l hl h => by
      have h1 : ¬ (1 + 2 * (j : ℝ) < aa k b l * lam) := fun h' => by
        have := (mem_rL hb lam j hl).1 h'; omega
      push Not at h1; linarith)

/-! ### The summand as a sum of hinges -/

lemma summand_eq_aux (hb : IsBets k b) (lam : ℝ) (j r : ℕ) (hrk : r ≤ k)
    (hmem : ∀ l ∈ Icc 1 k, 1 + 2 * (j : ℝ) ≤ aa k b l * lam ↔ l ≤ r) :
    bestOf (max 0 (2 * (j : ℝ) - lam)) (fun i => b i * (lam / (b i + 2) - 1 - 2 * (j : ℝ))) k =
      max (2 * (j : ℝ) - lam) 0 + phi k b lam j r := by
  have hf : ∀ i ∈ Icc 1 k, b i * (lam / (b i + 2) - 1 - 2 * (j : ℝ)) = phi k b lam j i := by
    intro i hi
    rw [phi, cc_of_le (mem_Icc.1 hi).2, div_eq_mul_inv]
  have hmax : ∀ l ≤ k, phi k b lam j l ≤ phi k b lam j r :=
    piece_le (p := phi k b lam j) (w := fun l => b l - b (l - 1))
      (e := fun l => aa k b l * lam - (1 + 2 * (j : ℝ))) hrk
      (fun l hl => phi_step hb hl lam j)
      (fun l hl => sub_nonneg.2 (hb.le_of_le (by omega) (mem_Icc.1 hl).2))
      (fun l hl hlr => by
        have := (hmem l hl).2 hlr
        linarith)
      (fun l hl hrl => by
        have h1 : ¬ (1 + 2 * (j : ℝ) ≤ aa k b l * lam) := fun h => by
          have := (hmem l hl).1 h; omega
        push Not at h1
        linarith)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [phi_zero hb, add_zero]
    apply bestOf_eq_of
    · rw [max_comm]
    · intro i hi
      rw [hf i hi]
      have := hmax i (mem_Icc.1 hi).2
      rw [phi_zero hb] at this
      exact le_trans this (le_max_right _ _)
    · left; exact max_comm _ _
  · have h1 := (hmem 1 (mem_Icc.2 ⟨le_rfl, le_trans hpos hrk⟩)).2 hpos
    have hlam := (val_bound hb h1).2
    have hm : max (2 * (j : ℝ) - lam) 0 = 0 := max_eq_right (by linarith)
    rw [hm, zero_add]
    have hp0 : 0 ≤ phi k b lam j r := by
      have := hmax 0 (Nat.zero_le _); rwa [phi_zero hb] at this
    apply bestOf_eq_of
    · exact max_le hp0 (by linarith)
    · intro i hi; rw [hf i hi]; exact hmax i (mem_Icc.1 hi).2
    · right; exact ⟨r, mem_Icc.2 ⟨hpos, hrk⟩, (hf r (mem_Icc.2 ⟨hpos, hrk⟩)).symm⟩

/-- The summand of `Udeck` for the card `j` is the sum of its hinges. -/
lemma summand_eq (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    bestOf (max 0 (2 * (j : ℝ) - lam)) (fun i => b i * (lam / (b i + 2) - 1 - 2 * (j : ℝ))) k =
      max (2 * (j : ℝ) - lam) 0 + hingeV k b lam j := by
  rw [hingeV_eq_rR hb lam j]
  exact summand_eq_aux hb lam j _ (rR_le k b lam j) fun l hl => mem_rR hb lam j hl

lemma Udeck_eq (hb : IsBets k b) (n : ℕ) (lam : ℝ) :
    Udeck n k b lam = ∑ j ∈ range n, (max (2 * (j : ℝ) - lam) 0 + hingeV k b lam j) := by
  unfold Udeck
  exact sum_congr rfl fun j _ => summand_eq hb lam j

lemma Udeck_fun (hb : IsBets k b) (n : ℕ) :
    Udeck n k b = fun x => ∑ j ∈ range n, (max (2 * (j : ℝ) - x) 0 +
      ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * max (aa k b i * x - (1 + 2 * (j : ℝ))) 0) :=
  funext fun x => Udeck_eq hb n x

/-! ### The one-sided slopes -/

/-- The right slope of the summand of the card `j` at `λ`. -/
noncomputable def slR (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℝ :=
  (if lam < 2 * (j : ℝ) then -1 else 0) +
    ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * (if 1 + 2 * (j : ℝ) ≤ aa k b i * lam then aa k b i else 0)

/-- The left slope of the summand of the card `j` at `λ`. -/
noncomputable def slL (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℝ :=
  (if lam ≤ 2 * (j : ℝ) then -1 else 0) +
    ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * (if 1 + 2 * (j : ℝ) < aa k b i * lam then aa k b i else 0)

lemma Udeck_rlin (hb : IsBets k b) (n : ℕ) (lam : ℝ) :
    RLin (Udeck n k b) lam (∑ j ∈ range n, slR k b lam j) := by
  rw [Udeck_fun hb n]
  exact RLin.sum _ fun j _ => (rlin_down _ _).add
    (RLin.sum _ fun i _ => (rlin_hinge (aa_nonneg hb i) _ _).const_mul _)

lemma Udeck_llin (hb : IsBets k b) (n : ℕ) (lam : ℝ) :
    LLin (Udeck n k b) lam (∑ j ∈ range n, slL k b lam j) := by
  rw [Udeck_fun hb n]
  exact LLin.sum _ fun j _ => (llin_down _ _).add
    (LLin.sum _ fun i _ => (llin_hinge (aa_nonneg hb i) _ _).const_mul _)

/-- `∑_{i ≤ r} (b_i - b_{i-1}) a_i = 2(c_0 - c_r) = b_r c_r`: the slope of the bet `b_r` for
value. -/
lemma sum_slope (hb : IsBets k b) {r : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Icc 1 r, (b i - b (i - 1)) * aa k b i = b r * cc k b r := by
  have h : ∀ i ∈ Icc 1 r, (b i - b (i - 1)) * aa k b i = 2 * (cc k b (i - 1) - cc k b i) := by
    intro i hi
    rw [cc_sub_cc hb (show i ≤ k by simp only [mem_Icc] at hi; omega), aa]; ring
  rw [sum_congr rfl h, ← mul_sum, sum_Icc_one_eq]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_sub' (fun i => cc k b i) r, cc_zero hb, b_mul_cc hb hr]
  ring

lemma sum_ite_slope (hb : IsBets k b) (P : ℕ → Prop) [DecidablePred P] {r : ℕ} (hrk : r ≤ k)
    (hP : ∀ l ∈ Icc 1 k, P l ↔ l ≤ r) :
    ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * (if P i then aa k b i else 0) = b r * cc k b r := by
  have h1 : ∑ i ∈ Icc 1 k, (b i - b (i - 1)) * (if P i then aa k b i else 0) =
      ∑ i ∈ Icc 1 k, if i ≤ r then (b i - b (i - 1)) * aa k b i else 0 := by
    refine sum_congr rfl fun i hi => ?_
    by_cases h : i ≤ r
    · rw [ite_eq_left ((hP i hi).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hP i hi).1 h')), ite_eq_right h, mul_zero]
  rw [h1, ← sum_filter]
  have e : (Icc 1 k).filter (fun l => l ≤ r) = Icc 1 r := by
    ext l; simp only [mem_filter, mem_Icc]; omega
  rw [e, sum_slope hb hrk]

/-- The right slope of the card `j`: `-[λ < 2j] + b_{rR} c_{rR}`. -/
lemma slR_eq (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    slR k b lam j = (if lam < 2 * (j : ℝ) then -1 else 0) +
      b (rR k b lam j) * cc k b (rR k b lam j) := by
  unfold slR
  congr 1
  exact sum_ite_slope hb _ (rR_le k b lam j) fun l hl => mem_rR hb lam j hl

/-- The left slope of the card `j`: `-[λ ≤ 2j] + b_{rL} c_{rL}`. -/
lemma slL_eq (hb : IsBets k b) (lam : ℝ) (j : ℕ) :
    slL k b lam j = (if lam ≤ 2 * (j : ℝ) then -1 else 0) +
      b (rL k b lam j) * cc k b (rL k b lam j) := by
  unfold slL
  congr 1
  exact sum_ite_slope hb _ (rL_le k b lam j) fun l hl => mem_rL hb lam j hl

lemma slR_nonneg (hb : IsBets k b) {lam : ℝ} {j : ℕ} (h : 2 * (j : ℝ) ≤ lam) :
    0 ≤ slR k b lam j := by
  unfold slR
  rw [ite_eq_right (not_lt.2 h), zero_add]
  refine sum_nonneg fun i hi => mul_nonneg
    (sub_nonneg.2 (hb.le_of_le (by omega) (mem_Icc.1 hi).2)) ?_
  split_ifs
  · exact aa_nonneg hb i
  · exact le_rfl

lemma slL_zero_nonpos (j : ℕ) : slL k b 0 j ≤ 0 := by
  unfold slL
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [ite_eq_left (by linarith)]
  have : ∑ i ∈ Icc 1 k, (b i - b (i - 1)) *
      (if 1 + 2 * (j : ℝ) < aa k b i * 0 then aa k b i else 0) = 0 :=
    sum_eq_zero fun i _ => by rw [ite_eq_right (not_lt.2 (by rw [mul_zero]; linarith)), mul_zero]
  rw [this]; norm_num

/-- At a minimiser of `Udeck` on `[0, (b_1+2)n]` the left slope is `≤ 0` and the right slope
`≥ 0`. -/
theorem slopes_of_min (hb : IsBets k b) (hk : 1 ≤ k) {n : ℕ} {lam : ℝ}
    (hls : lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n))
    (hmin : IsMinOn (Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lam) :
    ∑ j ∈ range n, slL k b lam j ≤ 0 ∧ 0 ≤ ∑ j ∈ range n, slR k b lam j := by
  have hb1 : 0 ≤ b 1 := hb.nonneg hk
  constructor
  · rcases hls.1.lt_or_eq with h | h
    · obtain ⟨δ, hδ, hl⟩ := Udeck_llin hb n lam
      have hε : 0 < min δ lam := lt_min hδ h
      have h1 := hl (min δ lam) hε (min_le_left _ _)
      have h2 : lam - min δ lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n) :=
        ⟨by linarith [min_le_right δ lam], by linarith [hls.2]⟩
      have h3 : Udeck n k b lam ≤ Udeck n k b (lam - min δ lam) := hmin h2
      by_contra hc
      push Not at hc
      have := mul_pos hε hc
      linarith
    · rw [← h]
      exact sum_nonpos fun j _ => slL_zero_nonpos j
  · rcases hls.2.lt_or_eq with h | h
    · obtain ⟨δ, hδ, hr⟩ := Udeck_rlin hb n lam
      have hε : 0 < min δ ((b 1 + 2) * n - lam) := lt_min hδ (by linarith)
      have h1 := hr _ hε (min_le_left _ _)
      have h2 : lam + min δ ((b 1 + 2) * n - lam) ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n) :=
        ⟨by linarith [hls.1], by linarith [min_le_right δ ((b 1 + 2) * n - lam)]⟩
      have h3 : Udeck n k b lam ≤ Udeck n k b (lam + min δ ((b 1 + 2) * n - lam)) := hmin h2
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg hε hc
      linarith
    · rw [h]
      refine sum_nonneg fun j hj => slR_nonneg hb ?_
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
      nlinarith [mul_nonneg hb1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end VNGeneral.BetsValueHinge
