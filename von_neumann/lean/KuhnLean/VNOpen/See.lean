import KuhnLean.VNOpen.SimDefs

/-!
# Good strategies that bid low and then see

Theorem `oq:thm:see` and Corollary `oq:cor:see` of the chapter "Good strategies that bid low and
then see" of the paper *Solutions to twenty-eight problems on von Neumann poker*: in the game with
simultaneous bids and `S` hands, which strategies that are derived from a good strategy `ρ'` that
never bids low and sees, by moving the probability `x` of a high bid to a low bid that sees, are
good. Here the hands are numbered `0, …, S - 1`: the hand `s` of the paper is the hand `s - 1`
below. The strategy `ρ̄` of the paper is written `ρ'`.

* `IsDerived S ρ' s x ρ`: `ρ` is derived from `ρ'` at the hand `s` with the probability `x`.
* `seeBounds`, `seeX`: the bound `X(ρ')` of the theorem, the least of the numbers in its formula;
  `le_seeX_iff`: the inequality `x ≤ X(ρ')` as the conjunction of the inequalities.
* `exists_lowest_sure`: a good strategy that never bids low and sees bids high with certainty at
  some hand, so that the hand `R` of the theorem exists.
* `thm_see`: Theorem `oq:thm:see`.
* `catHigh`, `catalogue`: the form (6.5) of the catalogue of Part I of the supplement of Gillies,
  Mayberry and von Neumann; `seeU`, `seeY`: the numbers `U` and `Y`.
* `catalogue_hands`: for a good strategy of this form the hand `P + Q + 1` exists, and the hand
  `P + Q + 2` exists if `η > 0`; so nothing need be assumed about this.
* `cor_see`: Corollary `oq:cor:see`.

The proofs use only the criterion (2.4), `isGood_iff`: the facts that the paper quotes from Part I
of the supplement, (5.4), (8.3) with equality and the formula for `u^{P+Q+1}`, are proved here from
it (`SeeAux.step_sure`, `SeeAux.cat_indiff`, `SeeAux.cat_U`).
-/

open Finset

noncomputable section

namespace VNOpen.Sim

/-! ## Definitions -/

/-- `ρ` is derived from `ρ'` at the hand `s` with the probability `x`: `ρ'` bids high with certainty
with the hand `s` and with all higher hands, and `ρ` agrees with `ρ'` except that with the hand `s`
it bids high with probability `1 - x` and bids low and then sees with probability `x`, where
`0 < x ≤ 1`. -/
structure IsDerived (S : ℕ) (ρ' : ℕ → Act → ℝ) (s : ℕ) (x : ℝ) (ρ : ℕ → Act → ℝ) : Prop where
  hand : s < S
  sure : ∀ t, s ≤ t → t < S → ρ' t .high = 1
  pos : 0 < x
  le_one : x ≤ 1
  high : ρ s .high = 1 - x
  see : ρ s .see = x
  pass : ρ s .pass = 0
  agree : ∀ t < S, t ≠ s → ρ t = ρ' t

/-- The numbers whose minimum is the bound `X(ρ')`, where `R` is the lowest hand at which `ρ'` bids
high with certainty: `1`, `S (γ_3^R - γ_1^R) / b`, the numbers `S (γ_2^s - γ_1^s) / (a - b)` for the
hands `s < R` with `ρ'_1^s > 0` and the numbers `S (γ_2^s - γ_3^s) / (a - b)` for the hands `s < R`
with `ρ'_3^s > 0`, with the `γ` of `ρ'`. -/
def seeBounds (a b : ℝ) (S : ℕ) (ρ' : ℕ → Act → ℝ) (R : ℕ) : Finset ℝ :=
  {1, S * (γ a b S ρ' .pass R - γ a b S ρ' .high R) / b} ∪
    ({s ∈ range R | 0 < ρ' s .high}).image
      (fun s => S * (γ a b S ρ' .see s - γ a b S ρ' .high s) / (a - b)) ∪
    ({s ∈ range R | 0 < ρ' s .pass}).image
      (fun s => S * (γ a b S ρ' .see s - γ a b S ρ' .pass s) / (a - b))

lemma seeBounds_nonempty (a b : ℝ) (S : ℕ) (ρ' : ℕ → Act → ℝ) (R : ℕ) :
    (seeBounds a b S ρ' R).Nonempty := ⟨1, by simp [seeBounds]⟩

/-- The bound `X(ρ')` of the theorem; `R` is the lowest hand at which `ρ'` bids high with
certainty. -/
def seeX (a b : ℝ) (S : ℕ) (ρ' : ℕ → Act → ℝ) (R : ℕ) : ℝ :=
  (seeBounds a b S ρ' R).min' (seeBounds_nonempty a b S ρ' R)

variable {a b : ℝ} {S : ℕ} {ρ ρ' : ℕ → Act → ℝ}

/-- The inequality `x ≤ X(ρ')`, written out. -/
theorem le_seeX_iff {R : ℕ} {x : ℝ} : x ≤ seeX a b S ρ' R ↔
    x ≤ 1 ∧ x ≤ S * (γ a b S ρ' .pass R - γ a b S ρ' .high R) / b ∧
      (∀ s < R, 0 < ρ' s .high → x ≤ S * (γ a b S ρ' .see s - γ a b S ρ' .high s) / (a - b)) ∧
      (∀ s < R, 0 < ρ' s .pass → x ≤ S * (γ a b S ρ' .see s - γ a b S ρ' .pass s) / (a - b)) := by
  unfold seeX
  rw [le_min'_iff]
  constructor
  · intro h
    refine ⟨h _ (by simp [seeBounds]), h _ (by simp [seeBounds]), fun s hs h0 => h _ ?_,
      fun s hs h0 => h _ ?_⟩
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨s, by simp [hs, h0], rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨s, by simp [hs, h0], rfl⟩)
  · rintro ⟨h1, h2, h3, h4⟩ y hy
    simp only [seeBounds, mem_union, mem_insert, mem_singleton, mem_image, mem_filter,
      mem_range] at hy
    rcases hy with ((rfl | rfl) | ⟨s, ⟨hs, h0⟩, rfl⟩) | ⟨s, ⟨hs, h0⟩, rfl⟩
    · exact h1
    · exact h2
    · exact h3 s hs h0
    · exact h4 s hs h0

namespace SeeAux

/-! ## The differences of the `γ` -/

/-- `S (γ_2^s - γ_1^s)` for any strategy. -/
lemma D21_gen (ρ : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    (S : ℝ) * (γ a b S ρ .see s - γ a b S ρ .high s) =
      (a - b) * ∑ t ∈ range s, ρ t .see + b * ρ s .pass +
        (2 * b * ∑ t ∈ Ico (s + 1) S, ρ t .pass - (a - b) * ∑ t ∈ Ico (s + 1) S, ρ t .see) := by
  rw [mul_sub, S_γ_see ρ hs, S_γ_high ρ hs]
  have e1 : ∑ t ∈ range s, (-a * ρ t .high - b * ρ t .see - b * ρ t .pass) =
      ∑ t ∈ range s, (-a * ρ t .high - a * ρ t .see - b * ρ t .pass) +
        (a - b) * ∑ t ∈ range s, ρ t .see := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Ico (s + 1) S, (a * ρ t .high + b * ρ t .see + b * ρ t .pass) =
      ∑ t ∈ Ico (s + 1) S, (a * ρ t .high + a * ρ t .see - b * ρ t .pass) +
        (2 * b * ∑ t ∈ Ico (s + 1) S, ρ t .pass - (a - b) * ∑ t ∈ Ico (s + 1) S, ρ t .see) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [e1, e2]; ring

/-- `S (γ_2^s - γ_3^s)` for any strategy. -/
lemma D23_gen (ρ : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    (S : ℝ) * (γ a b S ρ .see s - γ a b S ρ .pass s) =
      (a - b) * ∑ t ∈ Ico (s + 1) S, ρ t .high - (a + b) * ∑ t ∈ range s, ρ t .high -
        b * ρ s .high := by
  rw [mul_sub, S_γ_see ρ hs, S_γ_pass ρ hs]
  have e1 : ∑ t ∈ range s, (-a * ρ t .high - b * ρ t .see - b * ρ t .pass) =
      ∑ t ∈ range s, (b * ρ t .high - b * ρ t .see - b * ρ t .pass) -
        (a + b) * ∑ t ∈ range s, ρ t .high := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Ico (s + 1) S, (a * ρ t .high + b * ρ t .see + b * ρ t .pass) =
      ∑ t ∈ Ico (s + 1) S, (b * ρ t .high + b * ρ t .see + b * ρ t .pass) +
        (a - b) * ∑ t ∈ Ico (s + 1) S, ρ t .high := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [e1, e2]; ring

lemma sum_one (hρ : IsMixed S ρ) {t : ℕ} (ht : t < S) : ρ t .high + ρ t .see + ρ t .pass = 1 := by
  rw [← sum_act]; exact (hρ t ht).2

lemma high_le_one (hρ : IsMixed S ρ) {t : ℕ} (ht : t < S) : ρ t .high ≤ 1 := by
  have h := sum_one hρ ht
  have h2 := (hρ t ht).1 .see
  have h3 := (hρ t ht).1 .pass
  linarith

lemma pass_eq (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {t : ℕ} (ht : t < S) :
    ρ t .pass = 1 - ρ t .high := by
  have h := sum_one hρ ht
  rw [h0 t ht] at h
  linarith

/-- `S (γ_2^s - γ_1^s)` for a strategy that never bids low and sees. -/
lemma D21_eq (h0 : ∀ t < S, ρ t .see = 0) {s : ℕ} (hs : s < S) :
    (S : ℝ) * (γ a b S ρ .see s - γ a b S ρ .high s) =
      b * ρ s .pass + 2 * b * ∑ t ∈ Ico (s + 1) S, ρ t .pass := by
  rw [D21_gen ρ hs, sum_eq_zero (fun t ht => h0 t ((mem_range.1 ht).trans hs)),
    sum_eq_zero (fun t ht => h0 t (mem_Ico.1 ht).2)]
  ring

/-- `S (γ_3^s - γ_1^s)` for a strategy that never bids low and sees. -/
lemma D31_eq (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {s : ℕ} (hs : s < S) :
    (S : ℝ) * (γ a b S ρ .pass s - γ a b S ρ .high s) =
      (a + b) * ∑ t ∈ range s, ρ t .high + b +
        (2 * b * ((S : ℝ) - s - 1) - (a + b) * ∑ t ∈ Ico (s + 1) S, ρ t .high) := by
  have e1 := D21_eq (a := a) (b := b) h0 hs
  have e2 := D23_gen (a := a) (b := b) ρ hs
  have e3 : ∑ t ∈ Ico (s + 1) S, ρ t .pass =
      ((S : ℝ) - s - 1) - ∑ t ∈ Ico (s + 1) S, ρ t .high := by
    rw [sum_congr rfl fun t ht => pass_eq hρ h0 (mem_Ico.1 ht).2, sum_sub_distrib, sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [e3, pass_eq hρ h0 hs] at e1
  linarith

/-- (5.4) of Part I of the supplement: the increments of `S (γ_3^s - γ_1^s)`. -/
lemma D31_succ (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {s : ℕ} (hs : s + 1 < S) :
    (S : ℝ) * (γ a b S ρ .pass (s + 1) - γ a b S ρ .high (s + 1)) =
      S * (γ a b S ρ .pass s - γ a b S ρ .high s) +
        ((a + b) * (ρ s .high + ρ (s + 1) .high) - 2 * b) := by
  rw [D31_eq hρ h0 hs, D31_eq hρ h0 (by omega : s < S), sum_range_succ,
    sum_eq_sum_Ico_succ_bot hs (fun t => ρ t .high)]
  push_cast; ring

/-! ## Good strategies that never bid low and see -/

/-- Every plan used is best: `γ` form of the criterion (2.4). -/
lemma good_le (hS : 0 < S) (h : IsGood a b S ρ) {s : ℕ} (hs : s < S) {i : Act} (hi : ρ s i ≠ 0)
    (j : Act) : (S : ℝ) * γ a b S ρ i s ≤ S * γ a b S ρ j s := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine mul_le_mul_of_nonneg_left ?_ hS'.le
  by_contra hlt
  exact hi (((isGood_iff hS ρ).1 h).2 s hs i j (not_le.1 hlt))

lemma good_of_le (hS : 0 < S) (hρ : IsMixed S ρ)
    (h : ∀ s < S, ∀ i, ρ s i ≠ 0 → ∀ j, (S : ℝ) * γ a b S ρ i s ≤ S * γ a b S ρ j s) :
    IsGood a b S ρ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine (isGood_iff hS ρ).2 ⟨hρ, fun s hs i j hij => ?_⟩
  by_contra hi
  exact absurd (le_of_mul_le_mul_left (h s hs i hi j) hS') (not_le.2 hij)

lemma D21_nonneg (hb : 0 < b) (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {s : ℕ}
    (hs : s < S) : 0 ≤ (S : ℝ) * (γ a b S ρ .see s - γ a b S ρ .high s) := by
  rw [D21_eq h0 hs]
  have h1 := (hρ s hs).1 .pass
  have h2 : 0 ≤ ∑ t ∈ Ico (s + 1) S, ρ t .pass :=
    sum_nonneg fun t ht => (hρ t (mem_Ico.1 ht).2).1 .pass
  positivity

/-- A strategy that never bids low and sees is good if and only if it bids high only where
`γ_3^s - γ_1^s ≥ 0` and bids low only where `γ_3^s - γ_1^s ≤ 0`. -/
theorem isGood_iff_noSee (hb : 0 < b) (hS : 0 < S) (h0 : ∀ t < S, ρ t .see = 0) :
    IsGood a b S ρ ↔ IsMixed S ρ ∧ ∀ s < S,
      (ρ s .high ≠ 0 → 0 ≤ (S : ℝ) * (γ a b S ρ .pass s - γ a b S ρ .high s)) ∧
      (ρ s .pass ≠ 0 → (S : ℝ) * (γ a b S ρ .pass s - γ a b S ρ .high s) ≤ 0) := by
  constructor
  · intro h
    refine ⟨h.1, fun s hs => ⟨fun h1 => ?_, fun h3 => ?_⟩⟩
    · have := good_le hS h hs h1 .pass
      rw [mul_sub]; linarith
    · have := good_le hS h hs h3 .high
      rw [mul_sub]; linarith
  · rintro ⟨hρ, h⟩
    refine good_of_le hS hρ fun s hs i hi j => ?_
    have h21 := D21_nonneg (a := a) hb hρ h0 hs
    rw [mul_sub] at h21
    obtain ⟨h1, h3⟩ := h s hs
    rw [mul_sub] at h1 h3
    cases i
    · have := h1 hi
      cases j <;> linarith
    · exact absurd (h0 s hs) hi
    · have := h3 hi
      cases j <;> linarith

/-- The highest hand bids high with certainty. -/
lemma top_sure (ha : 0 < a) (hb : 0 < b) (hS : 0 < S) (h : IsGood a b S ρ)
    (h0 : ∀ t < S, ρ t .see = 0) : ρ (S - 1) .high = 1 := by
  have hs : S - 1 < S := by omega
  have e := D31_eq (a := a) (b := b) h.1 h0 hs
  have hI : Ico (S - 1 + 1) S = ∅ := by
    rw [Ico_eq_empty_iff]; omega
  have hc : ((S - 1 : ℕ) : ℝ) = S - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hI, sum_empty, hc] at e
  have hsum : 0 ≤ ∑ t ∈ range (S - 1), ρ t .high :=
    sum_nonneg fun t ht => (h.1 t ((mem_range.1 ht).trans hs)).1 .high
  have hpos : 0 < (S : ℝ) * (γ a b S ρ .pass (S - 1) - γ a b S ρ .high (S - 1)) := by
    rw [e]
    have : 0 ≤ (a + b) * ∑ t ∈ range (S - 1), ρ t .high := by positivity
    linarith
  have h3 : ρ (S - 1) .pass = 0 := by
    by_contra hne
    exact absurd (((isGood_iff_noSee hb hS h0).1 h).2 _ hs |>.2 hne) (not_le.2 hpos)
  have := pass_eq h.1 h0 hs
  linarith

/-- Above a hand that bids high with certainty, every hand bids high with certainty. -/
lemma sure_above (hb : 0 < b) (hab : b < a) (h : IsGood a b S ρ) (h0 : ∀ t < S, ρ t .see = 0)
    {R : ℕ} (hR : R < S) (h1 : ρ R .high = 1) :
    ∀ t, R ≤ t → t < S → ρ t .high = 1 ∧
      (S : ℝ) * (γ a b S ρ .pass R - γ a b S ρ .high R) + 2 * a * ((t : ℝ) - R) ≤
        S * (γ a b S ρ .pass t - γ a b S ρ .high t) := by
  have hS : 0 < S := by omega
  have hg := ((isGood_iff_noSee hb hS h0).1 h).2
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; exact ⟨h1, by simp⟩
  | succ t ht ih =>
    intro ht1
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have e := D31_succ (a := a) (b := b) h.1 h0 ht1
    have hR0 : 0 ≤ (S : ℝ) * (γ a b S ρ .pass R - γ a b S ρ .high R) :=
      (hg R hR).1 (by rw [h1]; norm_num)
    have htR : (0 : ℝ) ≤ (t : ℝ) - R := by
      have : (R : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hnn := (h.1 (t + 1) ht1).1 .high
    have hpos : 0 < (S : ℝ) * (γ a b S ρ .pass (t + 1) - γ a b S ρ .high (t + 1)) := by
      rw [e, ih1]
      have h2 : 0 ≤ 2 * a * ((t : ℝ) - R) := mul_nonneg (by linarith) htR
      have h3 : 0 ≤ (a + b) * ρ (t + 1) .high := mul_nonneg (by linarith) hnn
      nlinarith
    have h3 : ρ (t + 1) .pass = 0 := by
      by_contra hne
      exact absurd ((hg _ ht1).2 hne) (not_le.2 hpos)
    have hh : ρ (t + 1) .high = 1 := by
      have := pass_eq h.1 h0 ht1
      linarith
    refine ⟨hh, ?_⟩
    rw [e, ih1, hh]
    push_cast
    linarith

/-! ## Moving a high bid to a low bid that sees -/

/-- The change of the totals when the strategy changes at one hand. -/
lemma tot2_change {s : ℕ} (hs : s < S) (hag : ∀ t < S, t ≠ s → ρ t = ρ' t) (i : Act) (r : ℕ) :
    (game a b).tot2 wR S ρ i r = (game a b).tot2 wR S ρ' i r +
      ∑ p, (ρ s p - ρ' s p) * (game a b).pay p i s r := by
  have : (game a b).tot2 wR S ρ i r - (game a b).tot2 wR S ρ' i r =
      ∑ p, (ρ s p - ρ' s p) * (game a b).pay p i s r := by
    unfold HandGame.tot2 wR
    rw [← sum_sub_distrib, sum_eq_single s]
    · rw [one_mul, one_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    · intro t ht hts
      rw [hag t (mem_range.1 ht) hts, sub_self]
    · intro hn
      exact absurd (mem_range.2 hs) hn
  linarith

lemma derived_zero (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) :
    ρ' s .see = 0 ∧ ρ' s .pass = 0 := by
  have h := sum_one hρ' hd.hand
  rw [hd.sure s le_rfl hd.hand] at h
  have h2 := (hρ' s hd.hand).1 .see
  have h3 := (hρ' s hd.hand).1 .pass
  constructor <;> linarith

/-- A derived strategy is a strategy. -/
lemma derived_mixed (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) :
    IsMixed S ρ := by
  intro t ht
  by_cases hts : t = s
  · subst hts
    have hx := hd.pos
    have hx1 := hd.le_one
    refine ⟨fun p => ?_, ?_⟩
    · cases p
      · rw [hd.high]; linarith
      · rw [hd.see]; linarith
      · rw [hd.pass]
    · rw [sum_act, hd.high, hd.see, hd.pass]; ring
  · rw [hd.agree t ht hts]; exact hρ' t ht

lemma change_tot (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) (i : Act)
    (r : ℕ) : (S : ℝ) * γ a b S ρ i r = S * γ a b S ρ' i r +
      x * ((game a b).pay .see i s r - (game a b).pay .high i s r) := by
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) hd.hand
  obtain ⟨h2, h3⟩ := derived_zero hρ' hd
  rw [S_mul_γ hS, S_mul_γ hS, tot2_change hd.hand hd.agree, sum_act, hd.high, hd.see, hd.pass,
    hd.sure s le_rfl hd.hand, h2, h3]
  ring

/-- `Δ_1 = 0`. -/
lemma change_high (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) (r : ℕ) :
    (S : ℝ) * γ a b S ρ .high r = S * γ a b S ρ' .high r := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game]; ring

/-- `Δ_2` below the hand. -/
lemma change_see_lt (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) {r : ℕ}
    (hr : r < s) : (S : ℝ) * γ a b S ρ .see r = S * γ a b S ρ' .see r - (a - b) * x := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_of_gt hr]; ring

/-- `Δ_2` at the hand. -/
lemma change_see_eq (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) :
    (S : ℝ) * γ a b S ρ .see s = S * γ a b S ρ' .see s := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_self]; ring

/-- `Δ_2` above the hand. -/
lemma change_see_gt (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) {r : ℕ}
    (hr : s < r) : (S : ℝ) * γ a b S ρ .see r = S * γ a b S ρ' .see r + (a - b) * x := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_of_lt hr]; ring

/-- `Δ_3` below the hand. -/
lemma change_pass_lt (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) {r : ℕ}
    (hr : r < s) : (S : ℝ) * γ a b S ρ .pass r = S * γ a b S ρ' .pass r := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_of_gt hr]; ring

/-- `Δ_3` at the hand. -/
lemma change_pass_eq (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) :
    (S : ℝ) * γ a b S ρ .pass s = S * γ a b S ρ' .pass s - b * x := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_self]; ring

/-- `Δ_3` above the hand. -/
lemma change_pass_gt (hρ' : IsMixed S ρ') {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) {r : ℕ}
    (hr : s < r) : (S : ℝ) * γ a b S ρ .pass r = S * γ a b S ρ' .pass r - 2 * b * x := by
  rw [change_tot hρ' hd]
  simp only [HandGame.pay, game, sg_of_lt hr]; ring

end SeeAux

open SeeAux

/-! ## Theorem `oq:thm:see` -/

/-- A good strategy that never bids low and sees bids high with certainty at some hand: the lowest
such hand `R` exists. -/
theorem exists_lowest_sure (hb : 0 < b) (hab : b < a) (hS : 0 < S) (hgood : IsGood a b S ρ')
    (hno : ∀ t < S, ρ' t .see = 0) : ∃ R, IsLeast {t | t < S ∧ ρ' t .high = 1} R := by
  have hne : ∃ t, t < S ∧ ρ' t .high = 1 :=
    ⟨S - 1, by omega, top_sure (hb.trans hab) hb hS hgood hno⟩
  classical
  exact ⟨Nat.find hne, Nat.find_spec hne, fun t ht => Nat.find_min' hne ht⟩

/-- Above the lowest hand that bids high with certainty every hand bids high with certainty, if the
strategy is good and never bids low and sees. -/
theorem SeeAux.high_of_le (hb : 0 < b) (hab : b < a) (hgood : IsGood a b S ρ')
    (hno : ∀ t < S, ρ' t .see = 0) {R : ℕ} (hR : IsLeast {t | t < S ∧ ρ' t .high = 1} R) {t : ℕ}
    (ht : R ≤ t) (htS : t < S) : ρ' t .high = 1 :=
  (sure_above hb hab hgood hno hR.1.1 hR.1.2 t ht htS).1

/-- (5.4) of Part I of the supplement: `S (γ_3^{s+1} - γ_1^{s+1}) - S (γ_3^s - γ_1^s) = 2a` for
`s ≥ R`. -/
theorem SeeAux.step_sure (hb : 0 < b) (hab : b < a) (hgood : IsGood a b S ρ')
    (hno : ∀ t < S, ρ' t .see = 0) {R : ℕ} (hR : IsLeast {t | t < S ∧ ρ' t .high = 1} R) {s : ℕ}
    (hs : R ≤ s) (hs1 : s + 1 < S) :
    (S : ℝ) * (γ a b S ρ' .pass (s + 1) - γ a b S ρ' .high (s + 1)) -
      S * (γ a b S ρ' .pass s - γ a b S ρ' .high s) = 2 * a := by
  rw [D31_succ hgood.1 hno hs1, high_of_le hb hab hgood hno hR hs (by omega),
    high_of_le hb hab hgood hno hR (by omega) hs1]
  ring

/-- **Theorem `oq:thm:see`.** Let `ρ'` be a good strategy that never bids low and sees, and `R` the
lowest hand at which it bids high with certainty. Let `ρ` be derived from `ρ'` at the hand `s` with
the probability `x`. Then `ρ` is good if and only if `s = R` and `x ≤ X(ρ')`. -/
theorem thm_see (hb : 0 < b) (hab : b < a) (hgood : IsGood a b S ρ')
    (hno : ∀ t < S, ρ' t .see = 0) {R : ℕ} (hR : IsLeast {t | t < S ∧ ρ' t .high = 1} R)
    {s : ℕ} {x : ℝ} (hd : IsDerived S ρ' s x ρ) :
    IsGood a b S ρ ↔ s = R ∧ x ≤ seeX a b S ρ' R := by
  have hS : 0 < S := lt_of_le_of_lt (Nat.zero_le _) hd.hand
  have hmix := hgood.1
  have hRs : R ≤ s := hR.2 ⟨hd.hand, hd.sure s le_rfl hd.hand⟩
  obtain ⟨hRS, hR1⟩ := hR.1
  have hx := hd.pos
  have hx1 := hd.le_one
  have hab' : 0 < a - b := by linarith
  have habove := sure_above hb hab hgood hno hRS hR1
  -- `γ_2^R = γ_1^R` for `ρ'`
  have hpass0 : ∀ t, R ≤ t → t < S → ρ' t .pass = 0 := fun t ht htS => by
    rw [pass_eq hmix hno htS, (habove t ht htS).1]; ring
  have h21 : ∀ t, R ≤ t → t < S → (S : ℝ) * γ a b S ρ' .see t = S * γ a b S ρ' .high t := by
    intro t ht htS
    have := D21_eq (a := a) (b := b) hno htS
    rw [hpass0 t ht htS, sum_eq_zero fun r hr => hpass0 r (by
      have := (mem_Ico.1 hr).1; omega) (mem_Ico.1 hr).2, mul_sub] at this
    linarith
  rw [le_seeX_iff]
  constructor
  · intro hg
    have hsR : s = R := by
      by_contra hne
      have hlt : R < s := lt_of_le_of_ne hRs (Ne.symm hne)
      have hu : ρ R .high ≠ 0 := by
        rw [hd.agree R hRS hlt.ne, hR1]; norm_num
      have h := good_le hS hg hRS hu .see
      rw [change_high hmix hd, change_see_lt hmix hd hlt, h21 R le_rfl hRS] at h
      have : 0 < (a - b) * x := mul_pos hab' hx
      linarith
    subst hsR
    refine ⟨rfl, hx1, ?_, fun r hr h1 => ?_, fun r hr h3 => ?_⟩
    · have h := good_le hS hg hRS (i := .see) (by rw [hd.see]; exact hx.ne') .pass
      rw [change_see_eq hmix hd, change_pass_eq hmix hd, h21 s le_rfl hRS] at h
      rw [le_div_iff₀ hb, mul_sub]
      linarith
    · have hrS : r < S := hr.trans hRS
      have h := good_le hS hg hrS (i := .high) (by
        rw [hd.agree r hrS hr.ne]; exact h1.ne') .see
      rw [change_high hmix hd, change_see_lt hmix hd hr] at h
      rw [le_div_iff₀ hab', mul_sub]
      linarith
    · have hrS : r < S := hr.trans hRS
      have h := good_le hS hg hrS (i := .pass) (by
        rw [hd.agree r hrS hr.ne]; exact h3.ne') .see
      rw [change_pass_lt hmix hd hr, change_see_lt hmix hd hr] at h
      rw [le_div_iff₀ hab', mul_sub]
      linarith
  · rintro ⟨rfl, -, hR2, h1, h3⟩
    rw [le_div_iff₀ hb] at hR2
    have hbx : 0 < b * x := mul_pos hb hx
    have hbx1 : b * x ≤ b := by nlinarith
    refine good_of_le hS (derived_mixed hmix hd) fun r hr i hi j => ?_
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · -- below `R`
      rw [hd.agree r hr hrs.ne] at hi
      cases i
      · have hpos : 0 < ρ' r .high := lt_of_le_of_ne ((hmix r hr).1 _) (Ne.symm hi)
        have h := h1 r hrs hpos
        rw [le_div_iff₀ hab', mul_sub] at h
        have hp := good_le hS hgood hr hi .pass
        cases j
        · exact le_rfl
        · rw [change_high hmix hd, change_see_lt hmix hd hrs]; linarith
        · rw [change_high hmix hd, change_pass_lt hmix hd hrs]; exact hp
      · exact absurd (hno r hr) hi
      · have hpos : 0 < ρ' r .pass := lt_of_le_of_ne ((hmix r hr).1 _) (Ne.symm hi)
        have h := h3 r hrs hpos
        rw [le_div_iff₀ hab', mul_sub] at h
        have hp := good_le hS hgood hr hi .high
        cases j
        · rw [change_high hmix hd, change_pass_lt hmix hd hrs]; exact hp
        · rw [change_pass_lt hmix hd hrs, change_see_lt hmix hd hrs]; linarith
        · exact le_rfl
    · -- at `R`
      have e2 := h21 r le_rfl hr
      rw [mul_sub] at hR2
      cases i
      · cases j
        · exact le_rfl
        · rw [change_high hmix hd, change_see_eq hmix hd]; linarith
        · rw [change_high hmix hd, change_pass_eq hmix hd]; linarith
      · cases j
        · rw [change_high hmix hd, change_see_eq hmix hd]; linarith
        · exact le_rfl
        · rw [change_see_eq hmix hd, change_pass_eq hmix hd]; linarith
      · exact absurd hd.pass hi
    · -- above `R`
      have e2 := h21 r hrs.le hr
      obtain ⟨hh, hD⟩ := habove r hrs.le hr
      rw [hd.agree r hr hrs.ne'] at hi
      have hrs' : (1 : ℝ) ≤ (r : ℝ) - s := by
        have : (s : ℝ) + 1 ≤ r := by exact_mod_cast hrs
        linarith
      cases i
      · cases j
        · exact le_rfl
        · rw [change_high hmix hd, change_see_gt hmix hd hrs]
          have : 0 < (a - b) * x := mul_pos hab' hx
          linarith
        · rw [change_high hmix hd, change_pass_gt hmix hd hrs]
          have : 2 * a * 1 ≤ 2 * a * ((r : ℝ) - s) :=
            mul_le_mul_of_nonneg_left hrs' (by linarith)
          rw [mul_sub] at hD hR2
          rw [mul_sub] at hD
          linarith
      · exact absurd (hno r hr) hi
      · exact absurd (hpass0 r hrs.le hr) hi

/-! ## The catalogue -/

/-- The form (6.5) of the catalogue of Part I of the supplement: the probability of a high bid with
the hand `k = 1, 2, …`, **numbered as in the paper**. It is `b/(a+b) (1 + ε)` at the odd hands and
`b/(a+b) (1 - ε)` at the even hands among `1, …, P`, zero at `P + 1, …, P + Q`,
`1 - (a-b)/(a+b) η` at `P + Q + 1`, and `1` above. -/
def catHigh (a b : ℝ) (P Q : ℕ) (ε η : ℝ) (k : ℕ) : ℝ :=
  if k ≤ P then (if Odd k then b / (a + b) * (1 + ε) else b / (a + b) * (1 - ε))
  else if k ≤ P + Q then 0
  else if k = P + Q + 1 then 1 - (a - b) / (a + b) * η
  else 1

/-- The strategy of the catalogue with the parameters `P`, `Q`, `ε`, `η`: it bids high with the
probabilities `catHigh` and otherwise bids low and passes. The hand `s` here is the hand `s + 1` of
the paper. -/
def catalogue (a b : ℝ) (P Q : ℕ) (ε η : ℝ) : ℕ → Act → ℝ :=
  mk (fun s => catHigh a b P Q ε η (s + 1)) (fun _ => 0) (fun s => 1 - catHigh a b P Q ε η (s + 1))

/-- `U = a (P + Q + 1) - (a - b) S - b Q + b ε'`, where `ε' = ε` for odd `P` and `ε' = 0` for even
`P`. -/
def seeU (a b : ℝ) (S P Q : ℕ) (ε : ℝ) : ℝ :=
  a * (P + Q + 1) - (a - b) * S - b * Q + b * (if Odd P then ε else 0)

/-- The number `Y` of the corollary: for `Q ≥ 1` it is `b (2Q - ε) / (a - b)` if `P` is odd and
`b (2Q + ε) / (a - b)` if `P ≥ 2` is even; for `Q = 0` it is `b (a - bε) / ((a + b)(a - b))` if `P`
is odd and `b (a + bε) / ((a + b)(a - b))` if `P ≥ 2` is even; and `Y = 1` if `P = 0`. -/
def seeY (a b : ℝ) (P Q : ℕ) (ε : ℝ) : ℝ :=
  if P = 0 then 1
  else if 1 ≤ Q then
    (if Odd P then b * (2 * Q - ε) / (a - b) else b * (2 * Q + ε) / (a - b))
  else
    (if Odd P then b * (a - b * ε) / ((a + b) * (a - b))
      else b * (a + b * ε) / ((a + b) * (a - b)))

namespace SeeAux

variable {P Q : ℕ} {ε η : ℝ}

lemma cat_high (s : ℕ) : catalogue a b P Q ε η s .high = catHigh a b P Q ε η (s + 1) := rfl

lemma cat_see (s : ℕ) : catalogue a b P Q ε η s .see = 0 := rfl

lemma cat_pass (s : ℕ) : catalogue a b P Q ε η s .pass = 1 - catHigh a b P Q ε η (s + 1) := rfl

lemma catHigh_low {k : ℕ} (hk : k ≤ P) : catHigh a b P Q ε η k =
    if Odd k then b / (a + b) * (1 + ε) else b / (a + b) * (1 - ε) := by
  simp [catHigh, hk]

lemma catHigh_mid {k : ℕ} (hk : P < k) (hk2 : k ≤ P + Q) : catHigh a b P Q ε η k = 0 := by
  simp [catHigh, hk2, not_le.2 hk]

lemma catHigh_at : catHigh a b P Q ε η (P + Q + 1) = 1 - (a - b) / (a + b) * η := by
  have h1 : ¬ P + Q + 1 ≤ P := by omega
  have h2 : ¬ P + Q + 1 ≤ P + Q := by omega
  simp [catHigh, h1, h2]

lemma catHigh_gt {k : ℕ} (hk : P + Q + 1 < k) : catHigh a b P Q ε η k = 1 := by
  have h1 : ¬ k ≤ P := by omega
  have h2 : ¬ k ≤ P + Q := by omega
  have h3 : ¬ k = P + Q + 1 := by omega
  simp [catHigh, h1, h2, h3]

/-- Below the hand `P + Q + 1` (of the paper) the catalogue never bids high with certainty. -/
lemma catHigh_lt_one (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : k ≤ P + Q) : catHigh a b P Q ε η k < 1 := by
  by_cases hP : k ≤ P
  · rw [catHigh_low hP]
    have hd : 0 < a + b := by linarith
    split_ifs
    · rw [div_mul_eq_mul_div, div_lt_one hd]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_one hd]; nlinarith
  · rw [catHigh_mid (by omega) hk]; norm_num

/-- The sum of the probabilities of a high bid over the lowest `k ≤ P` hands. -/
lemma sum_low {k : ℕ} (hk : k ≤ P) : ∑ t ∈ range k, catHigh a b P Q ε η (t + 1) =
    b / (a + b) * (k + if Odd k then ε else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), catHigh_low hk]
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ Odd k := Nat.not_odd_iff_even.2 h
      have h2 : Odd (k + 1) := h.add_one
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      push_cast; ring
    · have h2 : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 h.add_one
      rw [ite_eq_left h, ite_eq_right h2, ite_eq_right h2]
      push_cast; ring

/-- The same for the lowest `k` hands when `P ≤ k ≤ P + Q`. -/
lemma sum_mid {k : ℕ} (hk : P ≤ k) (hk2 : k ≤ P + Q) :
    ∑ t ∈ range k, catHigh a b P Q ε η (t + 1) = b / (a + b) * (P + if Odd P then ε else 0) := by
  rw [← sum_range_add_sum_Ico _ hk, sum_low le_rfl, sum_eq_zero (s := Ico P k), add_zero]
  intro t ht
  have := mem_Ico.1 ht
  exact catHigh_mid (by omega) (by omega)

/-- The sum over the hands from `k` on, `P + Q + 1 ≤ k`. -/
lemma sum_top {k : ℕ} (hk : P + Q + 1 ≤ k) (hkS : k ≤ S) :
    ∑ t ∈ Ico k S, catHigh a b P Q ε η (t + 1) = S - k := by
  rw [sum_congr rfl fun t ht => catHigh_gt (a := a) (b := b) (ε := ε) (η := η)
    (by have := (mem_Ico.1 ht).1; omega : P + Q + 1 < t + 1), sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub hkS]

/-- The sum over the hands from `k` on, `P ≤ k ≤ P + Q`. -/
lemma sum_tail {k : ℕ} (hk : P ≤ k) (hk2 : k ≤ P + Q) (hS : P + Q < S) :
    ∑ t ∈ Ico k S, catHigh a b P Q ε η (t + 1) =
      (S - (P + Q)) - (a - b) / (a + b) * η := by
  rw [← sum_Ico_consecutive _ hk2 hS.le, sum_eq_zero, sum_eq_sum_Ico_succ_bot hS, catHigh_at,
    sum_top le_rfl hS]
  · push_cast; ring
  · intro t ht
    have := mem_Ico.1 ht
    exact catHigh_mid (by omega) (by omega)

/-- `S (γ_2^s - γ_1^s)` does not increase with `s`. -/
lemma D21_anti (hb : 0 < b) (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {s s' : ℕ}
    (hss : s ≤ s') (hs' : s' < S) : (S : ℝ) * (γ a b S ρ .see s' - γ a b S ρ .high s') ≤
      S * (γ a b S ρ .see s - γ a b S ρ .high s) := by
  induction s', hss using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    refine le_trans ?_ (ih (by omega))
    rw [D21_eq h0 hs', D21_eq h0 (by omega : t < S),
      sum_eq_sum_Ico_succ_bot hs' (fun t => ρ t .pass)]
    have h1 := (hρ t (by omega)).1 .pass
    have h2 := (hρ (t + 1) hs').1 .pass
    nlinarith

/-- `S (γ_2^s - γ_3^s)` does not increase with `s`. -/
lemma D23_anti (ha : 0 < a) (hρ : IsMixed S ρ) {s s' : ℕ}
    (hss : s ≤ s') (hs' : s' < S) : (S : ℝ) * (γ a b S ρ .see s' - γ a b S ρ .pass s') ≤
      S * (γ a b S ρ .see s - γ a b S ρ .pass s) := by
  induction s', hss using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    refine le_trans ?_ (ih (by omega))
    rw [D23_gen ρ hs', D23_gen ρ (by omega : t < S), sum_range_succ,
      sum_eq_sum_Ico_succ_bot hs' (fun t => ρ t .high)]
    have h1 := (hρ t (by omega)).1 .high
    have h2 := (hρ (t + 1) hs').1 .high
    nlinarith

/-- `S (γ_2^s - γ_3^s) = S (γ_2^s - γ_1^s) - S (γ_3^s - γ_1^s)`. -/
lemma D23_sub (ρ : ℕ → Act → ℝ) (s : ℕ) : (S : ℝ) * (γ a b S ρ .see s - γ a b S ρ .pass s) =
    S * (γ a b S ρ .see s - γ a b S ρ .high s) -
      S * (γ a b S ρ .pass s - γ a b S ρ .high s) := by ring

/-- For a good strategy of the catalogue the hand `P + Q + 1` of the paper exists, and the hand
`P + Q + 2` exists if `η > 0`. -/
theorem _root_.VNOpen.Sim.catalogue_hands (hb : 0 < b) (hab : b < a) (hS : 0 < S) (hε : -1 ≤ ε)
    (hε1 : ε ≤ 1) (hgood : IsGood a b S (catalogue a b P Q ε η)) :
    P + Q < S ∧ (0 < η → P + Q + 1 < S) := by
  have ht := top_sure (hb.trans hab) hb hS hgood fun t _ => cat_see t
  rw [cat_high] at ht
  have e : S - 1 + 1 = S := by omega
  rw [e] at ht
  have h1 : P + Q < S := by
    by_contra hn
    exact absurd ht (catHigh_lt_one hb hab hε hε1 (by omega)).ne
  refine ⟨h1, fun hη => ?_⟩
  by_contra hn
  have e2 : S = P + Q + 1 := by omega
  rw [e2, catHigh_at] at ht
  have : 0 < (a - b) / (a + b) * η := mul_pos (div_pos (by linarith) (by linarith)) hη
  linarith

/-- The lowest hand that bids high with certainty if `η > 0`: the hand `P + Q + 2` of the paper. -/
lemma cat_lowest_pos (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hS : P + Q + 1 < S) :
    IsLeast {t | t < S ∧ catalogue a b P Q ε η t .high = 1} (P + Q + 1) := by
  refine ⟨⟨hS, ?_⟩, fun t ht => ?_⟩
  · rw [cat_high, catHigh_gt (by omega)]
  · by_contra hlt
    obtain ⟨-, h1⟩ := ht
    rw [cat_high] at h1
    rcases Nat.lt_or_ge t (P + Q) with h | h
    · exact absurd h1 (catHigh_lt_one hb hab hε hε1 (by omega)).ne
    · have e : t = P + Q := by omega
      rw [e, catHigh_at] at h1
      have : 0 < (a - b) / (a + b) * η := mul_pos (div_pos (by linarith) (by linarith)) hη
      linarith

/-- The lowest hand that bids high with certainty if `η = 0`: the hand `P + Q + 1` of the paper. -/
lemma cat_lowest_zero (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hS : P + Q < S) :
    IsLeast {t | t < S ∧ catalogue a b P Q ε 0 t .high = 1} (P + Q) := by
  refine ⟨⟨hS, ?_⟩, fun t ht => ?_⟩
  · rw [cat_high, catHigh_at]; simp
  · by_contra hlt
    obtain ⟨-, h1⟩ := ht
    rw [cat_high] at h1
    exact absurd h1 (catHigh_lt_one hb hab hε hε1 (by omega)).ne

/-- The bound `X` for `η > 0`. -/
lemma cat_X_pos (hb : 0 < b) (hab : b < a) (hη : 0 < η) (hη1 : η < 1) (hS : P + Q + 1 < S)
    (hgood : IsGood a b S (catalogue a b P Q ε η)) :
    seeX a b S (catalogue a b P Q ε η) (P + Q + 1) = b * η / (a + b) := by
  have hd : 0 < a + b := by linarith
  have hab' : 0 < a - b := by linarith
  have hno : ∀ t < S, catalogue a b P Q ε η t .see = 0 := fun t _ => cat_see t
  have hmix := hgood.1
  have hg := ((isGood_iff_noSee hb (by omega) hno).1 hgood).2
  have hm : P + Q < S := by omega
  -- the hand `P + Q + 1` of the paper uses both plans
  set h : ℝ := 1 - (a - b) / (a + b) * η with hh
  have hfr : (a - b) / (a + b) * η = (a - b) * η / (a + b) := by ring
  have hfr0 : 0 < (a - b) / (a + b) * η := mul_pos (div_pos hab' hd) hη
  have hfr1 : (a - b) / (a + b) * η < 1 := by
    rw [hfr, div_lt_one hd]; nlinarith
  have e1 : catalogue a b P Q ε η (P + Q) .high = h := by rw [cat_high, catHigh_at]
  have e3 : catalogue a b P Q ε η (P + Q) .pass = (a - b) / (a + b) * η := by
    rw [cat_pass, catHigh_at]; ring
  have hu : (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass (P + Q) -
      γ a b S (catalogue a b P Q ε η) .high (P + Q)) = 0 := by
    obtain ⟨h1, h3⟩ := hg _ hm
    refine le_antisymm (h3 ?_) (h1 ?_)
    · rw [e3]; exact hfr0.ne'
    · rw [e1, hh]; intro h0; linarith
  have h21 : (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .see (P + Q) -
      γ a b S (catalogue a b P Q ε η) .high (P + Q)) = b * ((a - b) * η / (a + b)) := by
    rw [D21_eq hno hm, e3, sum_eq_zero, hfr]
    · ring
    · intro t ht
      have := (mem_Ico.1 ht).1
      rw [cat_pass, catHigh_gt (by omega)]; ring
  have hq : b * ((a - b) * η / (a + b)) / (a - b) = b * η / (a + b) := by
    field_simp
  have hR : (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass (P + Q + 1) -
      γ a b S (catalogue a b P Q ε η) .high (P + Q + 1)) = 2 * a - (a - b) * η := by
    rw [D31_succ hmix hno hS, hu, e1, cat_high, catHigh_gt (by omega), hh, hfr]
    field_simp; ring
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_seeX_iff]
  constructor
  · rintro ⟨-, -, h3, -⟩
    have := h3 (P + Q) (by omega) (by rw [e1, hh]; linarith)
    rw [h21, hq] at this
    exact this
  · intro hx
    have hle : b * η / (a + b) ≤ 1 := by rw [div_le_one hd]; nlinarith
    refine ⟨hx.trans hle, ?_, fun s hs _ => ?_, fun s hs _ => ?_⟩
    · rw [hR]
      refine (hx.trans hle).trans ?_
      rw [le_div_iff₀ hb]; nlinarith
    · refine hx.trans ?_
      rw [← hq, ← h21]
      exact div_le_div_of_nonneg_right (D21_anti hb hmix hno (by omega) hm) hab'.le
    · refine hx.trans ?_
      have h23 := D23_sub (a := a) (b := b) (S := S) (catalogue a b P Q ε η) (P + Q)
      rw [hu, sub_zero, h21] at h23
      rw [← hq, ← h23]
      exact div_le_div_of_nonneg_right (D23_anti (by linarith) hmix (by omega) hm) hab'.le

/-- `S (γ_3^s - γ_1^s) = U` at the hand `s = P + Q + 1` of the paper. -/
lemma cat_U (hb : 0 < b) (hab : b < a) (hS : P + Q < S)
    (hmix : IsMixed S (catalogue a b P Q ε η)) :
    (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass (P + Q) -
      γ a b S (catalogue a b P Q ε η) .high (P + Q)) = seeU a b S P Q ε := by
  have hd : a + b ≠ 0 := by linarith
  rw [D31_eq hmix (fun t _ => cat_see t) hS]
  simp only [cat_high]
  rw [sum_mid (by omega) le_rfl, sum_top le_rfl hS]
  unfold seeU
  field_simp
  push_cast
  ring

/-- The bound `X` for `η = 0` and `P = 0`. -/
lemma cat_X_zero_P0 (hb : 0 < b) (hab : b < a) (hS : 0 + Q < S)
    (hgood : IsGood a b S (catalogue a b 0 Q ε 0)) :
    seeX a b S (catalogue a b 0 Q ε 0) (0 + Q) =
      min (min 1 (seeU a b S 0 Q ε / b)) (seeY a b 0 Q ε) := by
  have hab' : 0 < a - b := by linarith
  have hY : seeY a b 0 Q ε = 1 := by simp [seeY]
  have hmix := hgood.1
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_seeX_iff, cat_U hb hab hS hmix, hY, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨⟨h1, h2⟩, h1⟩
  · rintro ⟨⟨h1, h2⟩, -⟩
    refine ⟨h1, h2, fun s hs h0 => ?_, fun s hs _ => ?_⟩
    · rw [cat_high, catHigh_mid (by omega) (by omega)] at h0
      exact absurd h0 (lt_irrefl _)
    · have hsS : s < S := by omega
      rw [le_div_iff₀ hab', D23_gen _ hsS]
      simp only [cat_high]
      rw [sum_tail (by omega) (by omega) hS, catHigh_mid (by omega) (by omega),
        sum_mid (by omega) (by omega)]
      have hS1 : (1 : ℝ) ≤ S - Q := by
        have : (Q : ℝ) + 1 ≤ S := by exact_mod_cast (by omega : Q + 1 ≤ S)
        linarith
      have : (a - b) * x ≤ (a - b) * (S - Q) := mul_le_mul_of_nonneg_left (h1.trans hS1) hab'.le
      simp
      linarith

/-- At the hand `P` of the paper a good strategy of the catalogue is indifferent between bidding
high and passing: (8.3) of the supplement with equality. -/
lemma cat_indiff {n : ℕ} (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1)
    (hS : n + 1 + Q < S) (hgood : IsGood a b S (catalogue a b (n + 1) Q ε η))
    (hconv : 0 < catHigh a b (n + 1) Q ε η (n + 1)) :
    (S : ℝ) * (γ a b S (catalogue a b (n + 1) Q ε η) .pass n -
      γ a b S (catalogue a b (n + 1) Q ε η) .high n) = 0 := by
  have hno : ∀ t < S, catalogue a b (n + 1) Q ε η t .see = 0 := fun t _ => cat_see t
  obtain ⟨h1, h3⟩ := ((isGood_iff_noSee hb (by omega) hno).1 hgood).2 n (by omega)
  refine le_antisymm (h3 ?_) (h1 ?_)
  · rw [cat_pass]
    have := catHigh_lt_one (P := n + 1) (Q := Q) (η := η) hb hab hε hε1 (k := n + 1) (by omega)
    linarith
  · rw [cat_high]; exact hconv.ne'

/-- The bound `X` for `η = 0`, `P ≥ 1` and `Q ≥ 1`. -/
lemma cat_X_zero_Q1 {n : ℕ} (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hQ : 1 ≤ Q)
    (hS : n + 1 + Q < S) (hgood : IsGood a b S (catalogue a b (n + 1) Q ε 0))
    (hconv : 0 < catHigh a b (n + 1) Q ε 0 (n + 1)) :
    seeX a b S (catalogue a b (n + 1) Q ε 0) (n + 1 + Q) =
      min (min 1 (seeU a b S (n + 1) Q ε / b)) (seeY a b (n + 1) Q ε) := by
  have hab' : 0 < a - b := by linarith
  have hd : 0 < a + b := by linarith
  have hmix := hgood.1
  have hno : ∀ t < S, catalogue a b (n + 1) Q ε 0 t .see = 0 := fun t _ => cat_see t
  have hu := cat_indiff hb hab hε hε1 hS hgood hconv
  have hnS : n < S := by omega
  -- the indifference at the hand `P`
  rw [D31_eq hmix hno hnS] at hu
  simp only [cat_high] at hu
  rw [sum_low (by omega), sum_tail (by omega) (by omega) hS] at hu
  -- the sum `S (γ_2 - γ_3)` at the hand `P + Q`
  have h23 : (S : ℝ) * (γ a b S (catalogue a b (n + 1) Q ε 0) .see (n + Q) -
      γ a b S (catalogue a b (n + 1) Q ε 0) .pass (n + Q)) = (a - b) * seeY a b (n + 1) Q ε := by
    rw [D23_gen _ (by omega : n + Q < S)]
    simp only [cat_high]
    rw [sum_tail (by omega) (by omega) hS, catHigh_mid (by omega) (by omega),
      sum_mid (by omega) (by omega)]
    unfold seeY
    rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_left hQ]
    have hc : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ _ hd.ne'
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 h)] at hu
      rw [ite_eq_left h.add_one, ite_eq_left h.add_one, mul_div_cancel₀ _ hab'.ne']
      push_cast at hu ⊢
      linear_combination (-1) * hu - (1 + ε) * hc
    · rw [ite_eq_left h] at hu
      rw [ite_eq_right (Nat.not_odd_iff_even.2 h.add_one),
        ite_eq_right (Nat.not_odd_iff_even.2 h.add_one), mul_div_cancel₀ _ hab'.ne']
      push_cast at hu ⊢
      linear_combination (-1) * hu + (ε - 1) * hc
  -- the sum `S (γ_2 - γ_1)` at the hand `P` is larger
  have h21 : (a - b) * seeY a b (n + 1) Q ε ≤
      (S : ℝ) * (γ a b S (catalogue a b (n + 1) Q ε 0) .see n -
        γ a b S (catalogue a b (n + 1) Q ε 0) .high n) := by
    rw [D21_eq hno hnS]
    simp only [cat_pass]
    rw [sum_sub_distrib, sum_tail (by omega) (by omega) hS, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub (by omega), catHigh_low le_rfl]
    unfold seeY
    rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_left hQ]
    have hbd : 0 ≤ 1 - b / (a + b) := by
      rw [sub_nonneg, div_le_one hd]; linarith
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h.add_one, ite_eq_left h.add_one, mul_div_cancel₀ _ hab'.ne']
      push_cast
      have : 0 ≤ b * ((1 + ε) * (1 - b / (a + b))) :=
        mul_nonneg hb.le (mul_nonneg (by linarith) hbd)
      linarith
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 h.add_one),
        ite_eq_right (Nat.not_odd_iff_even.2 h.add_one), mul_div_cancel₀ _ hab'.ne']
      push_cast
      have : 0 ≤ b * ((1 - ε) * (1 - b / (a + b))) :=
        mul_nonneg hb.le (mul_nonneg (by linarith) hbd)
      linarith
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_seeX_iff, cat_U hb hab hS hmix, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have := h4 (n + Q) (by omega) (by
      rw [cat_pass, catHigh_mid (by omega) (by omega)]; norm_num)
    rwa [h23, mul_div_cancel_left₀ _ hab'.ne'] at this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' : (a - b) * x ≤ (a - b) * seeY a b (n + 1) Q ε := mul_le_mul_of_nonneg_left h3 hab'.le
    refine ⟨h1, h2, fun s hs h0 => ?_, fun s hs _ => ?_⟩
    · have hsn : s ≤ n := by
        by_contra hlt
        rw [cat_high, catHigh_mid (by omega) (by omega)] at h0
        exact lt_irrefl _ h0
      rw [le_div_iff₀ hab']
      have := D21_anti (a := a) hb hmix hno hsn hnS
      linarith
    · rw [le_div_iff₀ hab']
      have := D23_anti (b := b) (by linarith : 0 < a) hmix (by omega : s ≤ n + Q) (by omega)
      rw [h23] at this
      linarith

/-- The bound `X` for `η = 0`, `P ≥ 1` and `Q = 0`. -/
lemma cat_X_zero_Q0 {n : ℕ} (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1)
    (hS : n + 1 + 0 < S) (hgood : IsGood a b S (catalogue a b (n + 1) 0 ε 0))
    (hconv : 0 < catHigh a b (n + 1) 0 ε 0 (n + 1)) :
    seeX a b S (catalogue a b (n + 1) 0 ε 0) (n + 1 + 0) =
      min (min 1 (seeU a b S (n + 1) 0 ε / b)) (seeY a b (n + 1) 0 ε) := by
  have hab' : 0 < a - b := by linarith
  have hd : 0 < a + b := by linarith
  have hmix := hgood.1
  have hno : ∀ t < S, catalogue a b (n + 1) 0 ε 0 t .see = 0 := fun t _ => cat_see t
  have hu := cat_indiff hb hab hε hε1 hS hgood hconv
  have hnS : n < S := by omega
  have h21 : (S : ℝ) * (γ a b S (catalogue a b (n + 1) 0 ε 0) .see n -
      γ a b S (catalogue a b (n + 1) 0 ε 0) .high n) = (a - b) * seeY a b (n + 1) 0 ε := by
    rw [D21_eq hno hnS]
    simp only [cat_pass]
    rw [sum_sub_distrib, sum_tail (by omega) (by omega) hS, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub (by omega), catHigh_low le_rfl]
    unfold seeY
    rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by norm_num : ¬ (1 : ℕ) ≤ 0)]
    rcases Nat.even_or_odd n with h | h
    · have e : (a - b) * (b * (a - b * ε) / ((a + b) * (a - b))) =
          b * (1 - b / (a + b) * (1 + ε)) := by
        have := hab'.ne'
        field_simp; ring
      rw [ite_eq_left h.add_one, ite_eq_left h.add_one, e]
      push_cast
      ring
    · have e : (a - b) * (b * (a + b * ε) / ((a + b) * (a - b))) =
          b * (1 - b / (a + b) * (1 - ε)) := by
        have := hab'.ne'
        field_simp; ring
      rw [ite_eq_right (Nat.not_odd_iff_even.2 h.add_one),
        ite_eq_right (Nat.not_odd_iff_even.2 h.add_one), e]
      push_cast
      ring
  have h23 := D23_sub (a := a) (b := b) (S := S) (catalogue a b (n + 1) 0 ε 0) n
  rw [hu, sub_zero, h21] at h23
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_seeX_iff, cat_U hb hab hS hmix, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have := h3 n (by omega) (by rw [cat_high]; exact hconv)
    rwa [h21, mul_div_cancel_left₀ _ hab'.ne'] at this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' : (a - b) * x ≤ (a - b) * seeY a b (n + 1) 0 ε := mul_le_mul_of_nonneg_left h3 hab'.le
    refine ⟨h1, h2, fun s hs h0 => ?_, fun s hs _ => ?_⟩
    · rw [le_div_iff₀ hab']
      have := D21_anti (a := a) hb hmix hno (by omega : s ≤ n) hnS
      linarith
    · rw [le_div_iff₀ hab']
      have := D23_anti (b := b) (by linarith : 0 < a) hmix (by omega : s ≤ n) hnS
      linarith

lemma Y_pos (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) : 0 < seeY a b P Q ε := by
  have hab' : 0 < a - b := by linarith
  have hd : 0 < a + b := by linarith
  unfold seeY
  split_ifs with h1 h2 h3 h3
  · norm_num
  · have : (1 : ℝ) ≤ Q := by exact_mod_cast h2
    exact div_pos (mul_pos hb (by linarith)) hab'
  · have : (1 : ℝ) ≤ Q := by exact_mod_cast h2
    exact div_pos (mul_pos hb (by linarith)) hab'
  · exact div_pos (mul_pos hb (by nlinarith)) (mul_pos hd hab')
  · exact div_pos (mul_pos hb (by nlinarith)) (mul_pos hd hab')

/-- The bound `X` for `η = 0`. -/
lemma cat_X_zero (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hS : P + Q < S)
    (hgood : IsGood a b S (catalogue a b P Q ε 0))
    (hconv : 1 ≤ P → 0 < catHigh a b P Q ε 0 P) :
    seeX a b S (catalogue a b P Q ε 0) (P + Q) =
      min (min 1 (seeU a b S P Q ε / b)) (seeY a b P Q ε) := by
  rcases P with _ | n
  · exact cat_X_zero_P0 hb hab hS hgood
  · have hc := hconv (by omega)
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · exact cat_X_zero_Q0 hb hab hε hε1 hS hgood hc
    · exact cat_X_zero_Q1 hb hab hε hε1 hQ hS hgood hc

end SeeAux

/-! ## Corollary `oq:cor:see` -/

/-- The strategy that agrees with `ρ'` except that with the hand `s` it bids high with probability
`1 - x` and bids low and then sees with probability `x`. -/
def withSee (ρ' : ℕ → Act → ℝ) (s : ℕ) (x : ℝ) : ℕ → Act → ℝ :=
  Function.update ρ' s fun i => match i with | .high => 1 - x | .see => x | .pass => 0

lemma isDerived_withSee {s : ℕ} {x : ℝ} (hs : s < S) (hsure : ∀ t, s ≤ t → t < S → ρ' t .high = 1)
    (hx : 0 < x) (hx1 : x ≤ 1) : IsDerived S ρ' s x (withSee ρ' s x) where
  hand := hs
  sure := hsure
  pos := hx
  le_one := hx1
  high := by simp [withSee]
  see := by simp [withSee]
  pass := by simp [withSee]
  agree := fun t _ hts => by simp [withSee, hts]

/-- A good strategy that bids low and then sees is derived from `ρ'` if and only if `X(ρ') > 0`. -/
theorem exists_derived_iff (hb : 0 < b) (hab : b < a) (hgood : IsGood a b S ρ')
    (hno : ∀ t < S, ρ' t .see = 0) {R : ℕ} (hR : IsLeast {t | t < S ∧ ρ' t .high = 1} R) :
    (∃ s x ρ, IsDerived S ρ' s x ρ ∧ IsGood a b S ρ) ↔ 0 < seeX a b S ρ' R := by
  constructor
  · rintro ⟨s, x, ρ, hd, hg⟩
    exact hd.pos.trans_le ((thm_see hb hab hgood hno hR hd).1 hg).2
  · intro h
    have hd := isDerived_withSee (S := S) (ρ' := ρ') (s := R) hR.1.1
      (fun t ht htS => (sure_above hb hab hgood hno hR.1.1 hR.1.2 t ht htS).1) h
      (le_seeX_iff.1 le_rfl).1
    exact ⟨R, _, _, hd, (thm_see hb hab hgood hno hR hd).2 ⟨rfl, le_rfl⟩⟩

/-- **Corollary `oq:cor:see`.** Let the strategy of the catalogue with the parameters `P`, `Q`, `ε`,
`η`, where `-1 ≤ ε ≤ 1` and `0 ≤ η < 1`, be good, and let the parameters be chosen so that it bids
high with a positive probability at the hand `P` if `P ≥ 1`. If `η > 0`, then `R` is the hand
`P + Q + 2` of the paper (here `P + Q + 1`) and `X = b η / (a + b)`. If `η = 0`, then `R` is the
hand `P + Q + 1` of the paper (here `P + Q`) and `X = min {1, U / b, Y}`. A good strategy that bids
low and then sees is derived from it if and only if `η > 0` or `U > 0`. -/
theorem cor_see (hb : 0 < b) (hab : b < a) (hS : 0 < S) {P Q : ℕ} {ε η : ℝ} (hε : -1 ≤ ε)
    (hε1 : ε ≤ 1) (hη : 0 ≤ η) (hη1 : η < 1) (hgood : IsGood a b S (catalogue a b P Q ε η))
    (hconv : 1 ≤ P → 0 < catHigh a b P Q ε η P) :
    (0 < η → IsLeast {t | t < S ∧ catalogue a b P Q ε η t .high = 1} (P + Q + 1) ∧
      seeX a b S (catalogue a b P Q ε η) (P + Q + 1) = b * η / (a + b)) ∧
    (η = 0 → IsLeast {t | t < S ∧ catalogue a b P Q ε η t .high = 1} (P + Q) ∧
      seeX a b S (catalogue a b P Q ε η) (P + Q) =
        min (min 1 (seeU a b S P Q ε / b)) (seeY a b P Q ε)) ∧
    ((∃ s x ρ, IsDerived S (catalogue a b P Q ε η) s x ρ ∧ IsGood a b S ρ) ↔
      0 < η ∨ 0 < seeU a b S P Q ε) := by
  obtain ⟨hS1, hS2⟩ := catalogue_hands hb hab hS hε hε1 hgood
  have hno : ∀ t < S, catalogue a b P Q ε η t .see = 0 := fun t _ => cat_see t
  rcases hη.eq_or_lt with rfl | hη0
  · have hR := cat_lowest_zero (a := a) hb hab hε hε1 hS1
    have hX := cat_X_zero hb hab hε hε1 hS1 hgood hconv
    refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨hR, hX⟩, ?_⟩
    rw [exists_derived_iff hb hab hgood hno hR, hX, lt_min_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨-, h⟩, -⟩
      right
      by_contra hn
      exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hb.le))
    · rintro (h | h)
      · exact absurd h (lt_irrefl _)
      · exact ⟨⟨one_pos, div_pos h hb⟩, Y_pos hb hab hε hε1⟩
  · have hR := cat_lowest_pos (a := a) hb hab hε hε1 hη0 (hS2 hη0)
    have hX := cat_X_pos hb hab hη0 hη1 (hS2 hη0) hgood
    refine ⟨fun _ => ⟨hR, hX⟩, fun h => absurd h hη0.ne', ?_⟩
    rw [exists_derived_iff hb hab hgood hno hR, hX]
    exact ⟨fun _ => Or.inl hη0, fun _ => div_pos (mul_pos hb hη0) (by linarith)⟩

end VNOpen.Sim
