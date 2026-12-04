import KuhnLean.VNOpen.See

/-!
# Every good strategy of the game with simultaneous bids

The chapter "Good strategies that bid low and then see" quotes from Part I of the supplement of
Gillies, Mayberry and von Neumann what is known about the good strategies of the game, and says that
Theorem `oq:thm:see` and (4.1) to (4.3) of the supplement determine every good strategy. This file
proves the quoted facts from the criterion (2.4), `isGood_iff`, and combines them with Theorem
`oq:thm:see` and Corollary `oq:cor:see` (`KuhnLean.VNOpen.See`). The hands are numbered
`0, …, S - 1`: the hand `s` of the paper is the hand `s - 1` below.

* `good_see`: (4.1) to (4.3) of the supplement; `good_see_iff`: the good strategies that bid low and
  see with positive probability are the strategies derived from a good strategy that never does, at
  its hand `R` and with a probability at most `X`.
* `exists_catalogue`: every good strategy that never bids low and sees has the form (6.5).
* `isGood_catalogue_iff`: which strategies of the form (6.5) are good, as equations and inequalities
  between the parameters; this is the role of (8.3) and (8.4) in the supplement.
* `isGood_iff_catalogue`: every good strategy of the game.
* `cor_see_cases`: all cases of Corollary `oq:cor:see` occur.
-/

open Finset

noncomputable section

namespace VNOpen.Sim

open SeeAux

variable {a b : ℝ} {S : ℕ} {ρ ρ' : ℕ → Act → ℝ}

/-! ## Every good strategy that bids low and sees is derived: (4.1) to (4.3) of the supplement -/

/-- The strategy that bids high with the hand `s` whenever `ρ` bids low and sees there, and
otherwise agrees with `ρ`. -/
def withHigh (ρ : ℕ → Act → ℝ) (s : ℕ) : ℕ → Act → ℝ :=
  Function.update ρ s fun i => match i with
    | .high => ρ s .high + ρ s .see
    | .see => 0
    | .pass => ρ s .pass

/-- (4.1) to (4.3) of Part I of the supplement. If a good strategy bids low and sees with positive
probability with the hand `s`, it does so with no other hand, it never passes with the hand `s`, it
bids high with certainty above `s`, and the strategy that bids high with the hand `s` whenever `ρ`
bids low and sees there is good; `ρ` is derived from that strategy. -/
theorem good_see (hb : 0 < b) (hab : b < a) (hgood : IsGood a b S ρ) {s : ℕ} (hs : s < S)
    (hsee : 0 < ρ s .see) :
    (∀ t < S, t ≠ s → ρ t .see = 0) ∧ ρ s .pass = 0 ∧ (∀ t, s < t → t < S → ρ t .high = 1) ∧
      IsDerived S (withHigh ρ s) s (ρ s .see) ρ ∧ IsGood a b S (withHigh ρ s) := by
  have hS : 0 < S := by omega
  have hmix := hgood.1
  have hab' : 0 < a - b := by linarith
  -- the highest hand that sees
  have hF : ({t ∈ range S | 0 < ρ t .see}).Nonempty := ⟨s, by simp [hs, hsee]⟩
  obtain ⟨m, hmF, hmax⟩ := exists_max_image {t ∈ range S | 0 < ρ t .see} id hF
  simp only [mem_filter, mem_range, id] at hmF hmax
  obtain ⟨hmS, hm0⟩ := hmF
  have habove : ∀ t, m < t → t < S → ρ t .see = 0 := fun t ht htS => by
    by_contra hne
    have := hmax t ⟨htS, lt_of_le_of_ne ((hmix t htS).1 _) (Ne.symm hne)⟩
    omega
  have h21 := D21_gen (a := a) (b := b) ρ hmS
  have hle := good_le hS hgood hmS hm0.ne' .high
  rw [sum_eq_zero (s := Ico (m + 1) S) (f := fun t => ρ t .see)
    (fun t ht => habove t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2), mul_zero, sub_zero, mul_sub] at h21
  have n1 : ∀ t ∈ range m, 0 ≤ ρ t .see := fun t ht => (hmix t ((mem_range.1 ht).trans hmS)).1 _
  have n2 : ∀ t ∈ Ico (m + 1) S, 0 ≤ ρ t .pass := fun t ht => (hmix t (mem_Ico.1 ht).2).1 _
  have n3 := (hmix m hmS).1 .pass
  have p1 : 0 ≤ (a - b) * ∑ t ∈ range m, ρ t .see := mul_nonneg hab'.le (sum_nonneg n1)
  have p2 : 0 ≤ 2 * b * ∑ t ∈ Ico (m + 1) S, ρ t .pass :=
    mul_nonneg (by linarith) (sum_nonneg n2)
  have p3 : 0 ≤ b * ρ m .pass := mul_nonneg hb.le n3
  have z1 : ∑ t ∈ range m, ρ t .see = 0 := by
    have : (a - b) * ∑ t ∈ range m, ρ t .see = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hab'.ne'
  have z2 : ∑ t ∈ Ico (m + 1) S, ρ t .pass = 0 := by
    have : 2 * b * ∑ t ∈ Ico (m + 1) S, ρ t .pass = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have z3 : ρ m .pass = 0 := by
    have : b * ρ m .pass = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  rw [sum_eq_zero_iff_of_nonneg n1] at z1
  rw [sum_eq_zero_iff_of_nonneg n2] at z2
  have hsm : s = m := by
    rcases lt_or_eq_of_le (hmax s ⟨hs, hsee⟩) with h | h
    · exact absurd (z1 s (mem_range.2 h)) hsee.ne'
    · exact h
  subst hsm
  have honly : ∀ t < S, t ≠ s → ρ t .see = 0 := fun t ht hts => by
    rcases lt_or_gt_of_ne hts with h | h
    · exact z1 t (mem_range.2 h)
    · exact habove t h ht
  have hhigh : ∀ t, s < t → t < S → ρ t .high = 1 := fun t ht htS => by
    have := sum_one hmix htS
    rw [honly t htS ht.ne', z2 t (mem_Ico.2 ⟨ht, htS⟩)] at this
    linarith
  have h1 := sum_one hmix hs
  rw [z3] at h1
  have hd : IsDerived S (withHigh ρ s) s (ρ s .see) ρ :=
    { hand := hs
      sure := fun t ht htS => by
        rcases ht.eq_or_lt with rfl | h
        · simp only [withHigh, Function.update_self]; linarith
        · rw [withHigh, Function.update_of_ne h.ne']; exact hhigh t h htS
      pos := hsee
      le_one := by
        have := (hmix s hs).1 .high
        linarith
      high := by linarith
      see := rfl
      pass := z3
      agree := fun t _ hts => by rw [withHigh, Function.update_of_ne hts] }
  have hmix' : IsMixed S (withHigh ρ s) := by
    intro t ht
    by_cases hts : t = s
    · subst hts
      refine ⟨fun p => ?_, ?_⟩
      · simp only [withHigh, Function.update_self]
        cases p
        · exact add_nonneg ((hmix t hs).1 _) ((hmix t hs).1 _)
        · exact le_rfl
        · exact (hmix t hs).1 _
      · rw [sum_act]
        simp only [withHigh, Function.update_self]
        linarith
    · rw [withHigh, Function.update_of_ne hts]; exact hmix t ht
  have hno : ∀ t < S, withHigh ρ s t .see = 0 := fun t ht => by
    by_cases hts : t = s
    · subst hts; simp [withHigh]
    · rw [withHigh, Function.update_of_ne hts]; exact honly t ht hts
  refine ⟨honly, z3, hhigh, hd, (isGood_iff_noSee hb hS hno).2 ⟨hmix', fun r hr => ?_⟩⟩
  have hbx : 0 < b * ρ s .see := mul_pos hb hsee
  have c1 := change_high (a := a) (b := b) hmix' hd r
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · have c3 := change_pass_lt (a := a) (b := b) hmix' hd hrs
    have e : withHigh ρ s r = ρ r := by rw [withHigh, Function.update_of_ne hrs.ne]
    rw [e, mul_sub, ← c1, ← c3]
    exact ⟨fun h => by linarith [good_le hS hgood hr h .pass],
      fun h => by linarith [good_le hS hgood hr h .high]⟩
  · have c3 := change_pass_eq (a := a) (b := b) hmix' hd
    refine ⟨fun _ => ?_, fun h => absurd (by simp [withHigh, z3]) h⟩
    have hsp := good_le hS hgood hr hsee.ne' .pass
    have hz : ∑ t ∈ range r, ρ t .see = 0 := sum_eq_zero z1
    have hz2 : ∑ t ∈ Ico (r + 1) S, ρ t .pass = 0 := sum_eq_zero z2
    rw [hz, hz2, z3] at h21
    rw [mul_sub]
    linarith
  · have c3 := change_pass_gt (a := a) (b := b) hmix' hd hrs
    have e : withHigh ρ s r = ρ r := by rw [withHigh, Function.update_of_ne hrs.ne']
    have hh := hhigh r hrs hr
    rw [e, mul_sub, ← c1]
    refine ⟨fun h => by linarith [good_le hS hgood hr h .pass], fun h => ?_⟩
    exact absurd (z2 r (mem_Ico.2 ⟨hrs, hr⟩)) h

/-- Theorem `oq:thm:see` together with (4.1) to (4.3) of the supplement: the good strategies that
bid low and see with positive probability are exactly the strategies derived from a good strategy
`ρ'` that never bids low and sees, at the lowest hand `R` at which `ρ'` bids high with certainty,
with a probability `x ≤ X(ρ')`. -/
theorem good_see_iff (hb : 0 < b) (hab : b < a) : (IsGood a b S ρ ∧ ∃ s < S, 0 < ρ s .see) ↔
    ∃ ρ' R x, IsGood a b S ρ' ∧ (∀ t < S, ρ' t .see = 0) ∧
      IsLeast {t | t < S ∧ ρ' t .high = 1} R ∧ IsDerived S ρ' R x ρ ∧ x ≤ seeX a b S ρ' R := by
  constructor
  · rintro ⟨hgood, s, hs, hsee⟩
    obtain ⟨honly, -, -, hd, hg⟩ := good_see hb hab hgood hs hsee
    have hno : ∀ t < S, withHigh ρ s t .see = 0 := fun t ht => by
      by_cases hts : t = s
      · subst hts; simp [withHigh]
      · rw [withHigh, Function.update_of_ne hts]; exact honly t ht hts
    obtain ⟨R, hR⟩ := exists_lowest_sure hb hab (by omega) hg hno
    obtain ⟨rfl, hx⟩ := (thm_see hb hab hg hno hR hd).1 hgood
    exact ⟨_, s, _, hg, hno, hR, hd, hx⟩
  · rintro ⟨ρ', R, x, hg, hno, hR, hd, hx⟩
    exact ⟨(thm_see hb hab hg hno hR hd).2 ⟨rfl, hx⟩, R, hd.hand, by rw [hd.see]; exact hd.pos⟩

/-! ## The catalogue is complete -/

namespace SeeAux

/-- A hand `P` that never bids high can be counted among the hands `P + 1, …, P + Q`; then the hand
`P - 1` bids high with positive probability, if there is one. -/
lemma catHigh_shift (hb : 0 < b) (hab : b < a) {n Q : ℕ} {ε η : ℝ}
    (h : catHigh a b (n + 1) Q ε η (n + 1) = 0) :
    (∀ k, catHigh a b (n + 1) Q ε η k = catHigh a b n (Q + 1) ε η k) ∧
      (1 ≤ n → 0 < catHigh a b n (Q + 1) ε η n) := by
  have hd : 0 < a + b := by linarith
  constructor
  · intro k
    rcases lt_trichotomy k (n + 1) with hk | rfl | hk
    · rw [catHigh_low (by omega), catHigh_low (by omega)]
    · rw [h, catHigh_mid (by omega) (by omega)]
    · rcases lt_trichotomy k (n + 1 + Q + 1) with hk2 | rfl | hk2
      · rw [catHigh_mid hk (by omega), catHigh_mid (by omega) (by omega)]
      · rw [catHigh_at]
        have e : n + 1 + Q + 1 = n + (Q + 1) + 1 := by ring
        rw [e, catHigh_at]
      · rw [catHigh_gt hk2, catHigh_gt (by omega)]
  · intro hn
    rw [catHigh_low le_rfl] at h ⊢
    have hbd : b / (a + b) ≠ 0 := (div_pos hb hd).ne'
    rcases Nat.even_or_odd n with hp | hp
    · rw [ite_eq_left hp.add_one] at h
      rw [ite_eq_right (Nat.not_odd_iff_even.2 hp)]
      have : 1 + ε = 0 := (mul_eq_zero.1 h).resolve_left hbd
      have e : (1 : ℝ) - ε = 2 := by linarith
      rw [e]
      exact mul_pos (div_pos hb hd) two_pos
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 hp.add_one)] at h
      rw [ite_eq_left hp]
      have : 1 - ε = 0 := (mul_eq_zero.1 h).resolve_left hbd
      have e : (1 : ℝ) + ε = 2 := by linarith
      rw [e]
      exact mul_pos (div_pos hb hd) two_pos

/-- The alternating probabilities of the lowest hands. -/
lemma eps_exists (hb : 0 < b) (hab : b < a) (hρ : IsMixed S ρ) (h0 : ∀ t < S, ρ t .see = 0) {P : ℕ}
    (hPS : P ≤ S) (hD : ∀ t < P, (S : ℝ) * (γ a b S ρ .pass t - γ a b S ρ .high t) = 0)
    (h1 : P = 1 → ρ 0 .high ≤ 2 * b / (a + b)) :
    ∃ ε : ℝ, -1 ≤ ε ∧ ε ≤ 1 ∧ ∀ t < P, ρ t .high =
      if Odd (t + 1) then b / (a + b) * (1 + ε) else b / (a + b) * (1 - ε) := by
  have hd : 0 < a + b := by linarith
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact ⟨0, by norm_num, by norm_num, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  have hstep : ∀ t, t + 1 < P → ρ t .high + ρ (t + 1) .high = 2 * b / (a + b) := by
    intro t ht
    have e := D31_succ (a := a) (b := b) hρ h0 (by omega : t + 1 < S)
    rw [hD t (by omega), hD (t + 1) ht] at e
    rw [eq_div_iff hd.ne']
    linarith
  have hp0 := (hρ 0 (by omega)).1 .high
  have hp1 : ρ 0 .high ≤ 2 * b / (a + b) := by
    rcases Nat.lt_or_ge 1 P with h | h
    · have := hstep 0 (by omega)
      have h2 := (hρ 1 (by omega)).1 .high
      simp only [zero_add] at this
      linarith
    · exact h1 (by omega)
  have e0 : b / (a + b) * (1 + (ρ 0 .high * (a + b) / b - 1)) = ρ 0 .high := by
    field_simp; ring
  refine ⟨ρ 0 .high * (a + b) / b - 1, ?_, ?_, fun t => ?_⟩
  · have : 0 ≤ ρ 0 .high * (a + b) / b := by positivity
    linarith
  · have : ρ 0 .high * (a + b) / b ≤ 2 := by
      rw [div_le_iff₀ hb]
      rw [le_div_iff₀ hd] at hp1
      linarith
    linarith
  · induction t with
    | zero => intro _; rw [ite_eq_left (by decide), e0]
    | succ t ih =>
      intro ht
      have i := ih (by omega)
      have st := hstep t ht
      have e1 : 2 * b / (a + b) = b / (a + b) * (1 + (ρ 0 .high * (a + b) / b - 1)) +
          b / (a + b) * (1 - (ρ 0 .high * (a + b) / b - 1)) := by ring
      rcases Nat.even_or_odd t with h | h
      · rw [ite_eq_left h.add_one] at i
        rw [ite_eq_right (Nat.not_odd_iff_even.2 h.add_one.add_one)]
        linarith
      · rw [ite_eq_right (Nat.not_odd_iff_even.2 h.add_one)] at i
        rw [ite_eq_left h.add_one.add_one]
        linarith

end SeeAux

/-- The parameters, without the convention about the hand `P`. -/
private lemma catalogue_exists_aux (hb : 0 < b) (hab : b < a) (hS : 0 < S)
    (hgood : IsGood a b S ρ) (hno : ∀ t < S, ρ t .see = 0) :
    ∃ (P Q : ℕ) (ε η : ℝ), -1 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ η ∧ η < 1 ∧
      ∀ t < S, ρ t .high = catHigh a b P Q ε η (t + 1) := by
  classical
  have hd : 0 < a + b := by linarith
  have hab' : 0 < a - b := by linarith
  have hmix := hgood.1
  obtain ⟨R, hR⟩ := exists_lowest_sure hb hab hS hgood hno
  have hRS : R < S := hR.1.1
  have htop : ∀ t, R ≤ t → t < S → ρ t .high = 1 := fun t ht htS =>
    high_of_le hb hab hgood hno hR ht htS
  have hg := ((isGood_iff_noSee hb hS hno).1 hgood).2
  set D : ℕ → ℝ := fun t => (S : ℝ) * (γ a b S ρ .pass t - γ a b S ρ .high t) with hDdef
  have hle : ∀ t < R, D t ≤ 0 := by
    intro t ht
    have htS : t < S := ht.trans hRS
    refine (hg t htS).2 fun h3 => ?_
    have := pass_eq hmix hno htS
    exact absurd (hR.2 ⟨htS, by linarith⟩) (not_le.2 ht)
  have hz : ∀ t < R, ρ t .high ≠ 0 → D t = 0 := fun t ht h =>
    le_antisymm (hle t ht) ((hg t (ht.trans hRS)).1 h)
  have hneg : ∀ t < R, D t < 0 → ρ t .high = 0 := fun t ht h => by
    by_contra hne
    exact absurd (hz t ht hne) h.ne
  have hstep : ∀ t, t + 1 < S → D (t + 1) = D t +
      ((a + b) * (ρ t .high + ρ (t + 1) .high) - 2 * b) := fun t ht => D31_succ hmix hno ht
  have hnn : ∀ t < S, 0 ≤ ρ t .high := fun t ht => (hmix t ht).1 _
  -- the first hand with a negative difference
  have hex : ∃ t, t = R ∨ t < R ∧ D t < 0 := ⟨R, Or.inl rfl⟩
  obtain ⟨P0, hP0, hmin⟩ : ∃ P0, (P0 = R ∨ P0 < R ∧ D P0 < 0) ∧
      ∀ t < P0, ¬ (t = R ∨ t < R ∧ D t < 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hPR : P0 ≤ R := by rcases hP0 with h | h <;> omega
  have hzero : ∀ t < P0, D t = 0 := by
    intro t ht
    have h := hmin t ht
    push Not at h
    exact le_antisymm (hle t (by omega)) (h.2 (by omega))
  have hmid : ∀ t, P0 ≤ t → t + 1 < R → D t < 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro h
      rcases hP0 with h' | h'
      · omega
      · exact h'.2
    | succ t ht ih =>
      intro h
      have h1 := ih (by omega)
      have p0 := hneg t (by omega) h1
      rcases lt_or_eq_of_le (hle (t + 1) (by omega)) with h2 | h2
      · exact h2
      · exfalso
        have s1 := hstep t (by omega)
        have s2 := hstep (t + 1) (by omega)
        have := hle (t + 1 + 1) h
        have n2 := hnn (t + 1 + 1) (by omega)
        rw [p0] at s1
        have : 0 ≤ (a + b) * ρ (t + 1 + 1) .high := mul_nonneg hd.le n2
        nlinarith
  by_cases hA : 0 < R ∧ 2 * b / (a + b) < ρ (R - 1) .high
  · -- the last hand below `R` bids high with a probability above `2b/(a+b)`
    obtain ⟨hR0, hq⟩ := hA
    obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
    have hq0 : 0 < ρ m .high := lt_trans (by positivity) hq
    have hq1 : ρ m .high < 1 := by
      refine lt_of_le_of_ne (high_le_one hmix (by omega)) fun h => ?_
      exact absurd (hR.2 ⟨by omega, h⟩) (by omega)
    have hDm : D m = 0 := hz m (by omega) hq0.ne'
    have hPm : P0 ≤ m ∨ m = 0 ∧ P0 = 1 := by
      by_contra hcon
      have hP1 : P0 = m + 1 := by omega
      have hm : m ≠ 0 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have s1 := hstep k (by omega)
      rw [hDm, hzero k (by omega)] at s1
      rw [div_lt_iff₀ hd] at hq
      have := mul_nonneg hd.le (hnn k (by omega))
      simp only [Nat.add_sub_cancel] at hq
      linarith
    -- `η`
    have hη0 : 0 < (1 - ρ m .high) * (a + b) / (a - b) :=
      div_pos (mul_pos (by linarith) hd) hab'
    have hη1 : (1 - ρ m .high) * (a + b) / (a - b) < 1 := by
      rw [div_lt_one hab']
      simp only [Nat.add_sub_cancel] at hq
      rw [div_lt_iff₀ hd] at hq
      linarith
    have hη : 1 - (a - b) / (a + b) * ((1 - ρ m .high) * (a + b) / (a - b)) = ρ m .high := by
      have := hab'.ne'
      field_simp; ring
    obtain ⟨P, hPm', hP, hP1⟩ : ∃ P, P ≤ m ∧ P ≤ P0 ∧ (P < m → P = P0) := by
      rcases hPm with h | h
      · exact ⟨P0, h, le_rfl, fun _ => rfl⟩
      · exact ⟨0, by omega, by omega, fun h' => by omega⟩
    have hmidP : ∀ t, P ≤ t → t < m → ρ t .high = 0 := fun t ht htm =>
      hneg t (by omega) (hmid t (by rw [← hP1 (by omega)]; exact ht) (by omega))
    obtain ⟨ε, hε, hε1, hlow⟩ := eps_exists hb hab hmix hno (P := P) (by omega)
      (fun t ht => hzero t (by omega)) (by
        intro h1
        have s1 := hstep 0 (by omega)
        rw [hzero 0 (by omega)] at s1
        have := hle 1 (by omega)
        have n1 := mul_nonneg hd.le (hnn 1 (by omega))
        rw [le_div_iff₀ hd]
        simp only [zero_add] at s1
        linarith)
    refine ⟨P, m - P, ε, _, hε, hε1, hη0.le, hη1, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t P with h | h
    · rw [hlow t h, catHigh_low (by omega)]
    · rcases lt_trichotomy t m with h2 | rfl | h2
      · rw [hmidP t h h2, catHigh_mid (by omega) (by omega)]
      · have e : t + 1 = P + (t - P) + 1 := by omega
        rw [e, catHigh_at, hη]
      · rw [htop t (by omega) ht, catHigh_gt (by omega)]
  · -- the last hand below `R` does not
    have hB : ∀ t, t + 1 = R → ρ t .high ≤ 2 * b / (a + b) := by
      intro t ht
      by_contra hcon
      refine hA ⟨by omega, ?_⟩
      have e : R - 1 = t := by omega
      rw [e]; exact not_le.1 hcon
    have hmidP : ∀ t, P0 ≤ t → t < R → ρ t .high = 0 := by
      intro t ht htR
      rcases Nat.lt_or_ge (t + 1) R with h | h
      · exact hneg t htR (hmid t ht h)
      · have e : t + 1 = R := by omega
        rcases lt_or_eq_of_le (hle t htR) with h2 | h2
        · exact hneg t htR h2
        · exfalso
          have hne : t ≠ P0 := by
            rintro rfl
            rcases hP0 with h3 | h3
            · omega
            · exact absurd h2 h3.2.ne
          obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
          have h3 := hmid k (by omega) (by omega)
          have p0 := hneg k (by omega) h3
          have s1 := hstep k (by omega)
          rw [h2, p0] at s1
          have := hB (k + 1) e
          rw [le_div_iff₀ hd] at this
          linarith
    obtain ⟨ε, hε, hε1, hlow⟩ := eps_exists hb hab hmix hno (P := P0) (by omega) hzero (by
      intro h1
      rcases Nat.lt_or_ge 1 R with h | h
      · have s1 := hstep 0 (by omega)
        rw [hzero 0 (by omega)] at s1
        have := hle 1 (by omega)
        have n1 := mul_nonneg hd.le (hnn 1 (by omega))
        rw [le_div_iff₀ hd]
        simp only [zero_add] at s1
        linarith
      · exact hB 0 (by omega))
    refine ⟨P0, R - P0, ε, 0, hε, hε1, le_rfl, one_pos, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t P0 with h | h
    · rw [hlow t h, catHigh_low (by omega)]
    · rcases Nat.lt_or_ge t R with h2 | h2
      · rw [hmidP t h h2, catHigh_mid (by omega) (by omega)]
      · rw [htop t h2 ht]
        rcases h2.eq_or_lt with rfl | h3
        · have e : R + 1 = P0 + (R - P0) + 1 := by omega
          rw [e, catHigh_at]; ring
        · rw [catHigh_gt (by omega)]

/-- **The catalogue is complete** (Sections 5 to 8 of Part I of the supplement): every good strategy
that never bids low and sees is the strategy (6.5) with some parameters `P`, `Q`, `-1 ≤ ε ≤ 1` and
`0 ≤ η < 1`, and these can be chosen so that the hand `P` bids high with positive probability if
`P ≥ 1`. -/
theorem exists_catalogue (hb : 0 < b) (hab : b < a) (hS : 0 < S) (hgood : IsGood a b S ρ)
    (hno : ∀ t < S, ρ t .see = 0) :
    ∃ (P Q : ℕ) (ε η : ℝ), -1 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ η ∧ η < 1 ∧
      (1 ≤ P → 0 < catHigh a b P Q ε η P) ∧ ∀ t < S, ρ t = catalogue a b P Q ε η t := by
  obtain ⟨P, Q, ε, η, h1, h2, h3, h4, h⟩ := catalogue_exists_aux hb hab hS hgood hno
  have key : ∀ (P Q : ℕ), (∀ t < S, ρ t .high = catHigh a b P Q ε η (t + 1)) →
      ∀ t < S, ρ t = catalogue a b P Q ε η t := by
    intro P Q h t ht
    funext i
    cases i
    · rw [cat_high, h t ht]
    · rw [cat_see, hno t ht]
    · rw [cat_pass, ← h t ht, pass_eq hgood.1 hno ht]
  rcases P with _ | n
  · exact ⟨0, Q, ε, η, h1, h2, h3, h4, fun h0 => absurd h0 (by omega), key 0 Q h⟩
  · by_cases hc : catHigh a b (n + 1) Q ε η (n + 1) = 0
    · obtain ⟨e1, e2⟩ := catHigh_shift hb hab hc
      refine ⟨n, Q + 1, ε, η, h1, h2, h3, h4, e2, key n (Q + 1) fun t ht => ?_⟩
      rw [h t ht, e1]
    · refine ⟨n + 1, Q, ε, η, h1, h2, h3, h4, fun _ => ?_, key (n + 1) Q h⟩
      refine lt_of_le_of_ne ?_ (Ne.symm hc)
      have hd : 0 < b / (a + b) := div_pos hb (by linarith)
      rw [catHigh_low le_rfl]
      split_ifs
      · exact mul_nonneg hd.le (by linarith)
      · exact mul_nonneg hd.le (by linarith)

/-! ## Which strategies of the catalogue are good -/

namespace SeeAux

variable {P Q : ℕ} {ε η : ℝ}

lemma catHigh_nonneg (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hη1 : η ≤ 1) (k : ℕ) :
    0 ≤ catHigh a b P Q ε η k := by
  have hd : 0 < a + b := by linarith
  have hbd : 0 < b / (a + b) := div_pos hb hd
  have hr : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) hd.le
  have hr1 : (a - b) / (a + b) ≤ 1 := by rw [div_le_one hd]; linarith
  unfold catHigh
  split_ifs
  · exact mul_nonneg hbd.le (by linarith)
  · exact mul_nonneg hbd.le (by linarith)
  · exact le_rfl
  · nlinarith
  · exact zero_le_one

lemma catHigh_le_one (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (k : ℕ) :
    catHigh a b P Q ε η k ≤ 1 := by
  rcases Nat.lt_or_ge (P + Q) k with h | h
  · rcases Nat.lt_or_ge (P + Q + 1) k with h2 | h2
    · rw [catHigh_gt h2]
    · have e : k = P + Q + 1 := by omega
      have hr : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) (by linarith)
      rw [e, catHigh_at]
      have := mul_nonneg hr hη
      linarith
  · exact (catHigh_lt_one hb hab hε hε1 h).le

/-- The strategies of the catalogue are strategies. -/
theorem _root_.VNOpen.Sim.isMixed_catalogue (hb : 0 < b) (hab : b < a) (hε : -1 ≤ ε) (hε1 : ε ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) : IsMixed S (catalogue a b P Q ε η) := by
  intro t _
  refine ⟨fun p => ?_, ?_⟩
  · cases p
    · exact catHigh_nonneg hb hab hε hε1 hη1 _
    · exact le_rfl
    · rw [cat_pass]
      have := catHigh_le_one (P := P) (Q := Q) hb hab hε hε1 hη (t + 1)
      linarith
  · rw [sum_act, cat_high, cat_see, cat_pass]; ring

lemma odd_even (ε : ℝ) (P : ℕ) : (if Odd P then ε else 0) + (if Odd P then 0 else ε) = ε := by
  split_ifs <;> ring

lemma odd_succ (ε : ℝ) (s : ℕ) : (if Odd s then ε else 0) + (if Odd (s + 1) then ε else 0) = ε := by
  rcases Nat.even_or_odd s with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), ite_eq_left h.add_one]; ring
  · rw [ite_eq_left h, ite_eq_right (Nat.not_odd_iff_even.2 h.add_one)]; ring

/-- `S (γ_3^s - γ_1^s)` at the hands `1, …, P` of the paper. -/
lemma cat_D31_low (hb : 0 < b) (hab : b < a) (hS : P + Q < S)
    (hmix : IsMixed S (catalogue a b P Q ε η)) {s : ℕ} (hs : s < P) :
    (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass s - γ a b S (catalogue a b P Q ε η) .high s) =
      2 * b * S - b * P + b * (if Odd P then 0 else ε) -
        ((a + b) * (S - (P + Q)) - (a - b) * η) := by
  have hd : a + b ≠ 0 := by linarith
  have hc : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ _ hd
  have hq : (a + b) * ((a - b) / (a + b)) = a - b := mul_div_cancel₀ _ hd
  have o1 := odd_even ε P
  have o2 := odd_succ ε s
  rw [D31_eq hmix (fun t _ => cat_see t) (by omega : s < S)]
  simp only [cat_high]
  rw [← sum_Ico_consecutive _ (by omega : s + 1 ≤ P) (by omega : P ≤ S),
    sum_Ico_eq_sub _ (by omega : s + 1 ≤ P), sum_low hs.le, sum_low le_rfl,
    sum_low (by omega : s + 1 ≤ P), sum_tail le_rfl (by omega) hS]
  push_cast
  linear_combination (2 * (s : ℝ) + 1 + (if Odd s then ε else 0) + (if Odd (s + 1) then ε else 0) -
    P - (if Odd P then ε else 0)) * hc + η * hq + b * o2 - b * o1

/-- `S (γ_3^s - γ_1^s)` at the hands `P + 1, …, P + Q` of the paper. -/
lemma cat_D31_mid (hb : 0 < b) (hab : b < a) (hS : P + Q < S)
    (hmix : IsMixed S (catalogue a b P Q ε η)) {s : ℕ} (hs : P ≤ s) (hs2 : s < P + Q) :
    (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass s - γ a b S (catalogue a b P Q ε η) .high s) =
      b * (P + (if Odd P then ε else 0) + 2 * S - 2 * s - 1) -
        ((a + b) * (S - (P + Q)) - (a - b) * η) := by
  have hd : a + b ≠ 0 := by linarith
  have hc : (a + b) * (b / (a + b)) = b := mul_div_cancel₀ _ hd
  have hq : (a + b) * ((a - b) / (a + b)) = a - b := mul_div_cancel₀ _ hd
  rw [D31_eq hmix (fun t _ => cat_see t) (by omega : s < S)]
  simp only [cat_high]
  rw [sum_mid hs hs2.le, sum_tail (by omega) (by omega) hS]
  linear_combination ((P : ℝ) + (if Odd P then ε else 0)) * hc + η * hq

end SeeAux

/-- **The good strategies of the catalogue**; conditions on the parameters that characterise them
are (8.3) and (8.4) of Part I of the supplement. Let `-1 ≤ ε ≤ 1` and `0 ≤ η < 1`, and let the hand
`P` of the paper bid high with positive probability if `P ≥ 1`. The strategy of the catalogue is
good if and only if the hand `P + Q + 1`, and `P + Q + 2` if `η > 0`, exists;
`(a - b) (S - P - Q - η)` equals `b (P + 2Q)` for odd `P` and `b (P + 2Q + ε)` for even `P ≥ 2`, and
is at least `b (2Q - 1)` for `P = 0` and `Q ≥ 1`; and `U ≥ 0`, with equality if `η > 0`. -/
theorem isGood_catalogue_iff (hb : 0 < b) (hab : b < a) (hS : 0 < S) {P Q : ℕ} {ε η : ℝ}
    (hε : -1 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (hη1 : η < 1)
    (hconv : 1 ≤ P → 0 < catHigh a b P Q ε η P) :
    IsGood a b S (catalogue a b P Q ε η) ↔
      P + Q < S ∧ (0 < η → P + Q + 1 < S) ∧
      (1 ≤ P → (a - b) * (S - P - Q - η) = b * (P + 2 * Q + if Odd P then 0 else ε)) ∧
      (P = 0 → 1 ≤ Q → b * (2 * Q - 1) ≤ (a - b) * (S - Q - η)) ∧
      0 ≤ seeU a b S P Q ε ∧ (0 < η → seeU a b S P Q ε = 0) := by
  have hd : 0 < a + b := by linarith
  have hmix : IsMixed S (catalogue a b P Q ε η) := isMixed_catalogue hb hab hε hε1 hη hη1.le
  have hno : ∀ t < S, catalogue a b P Q ε η t .see = 0 := fun t _ => cat_see t
  have hr0 : 0 < (a - b) / (a + b) := div_pos (by linarith) hd
  have hr1 : (a - b) / (a + b) < 1 := by rw [div_lt_one hd]; linarith
  constructor
  · intro hgood
    obtain ⟨hS1, hS2⟩ := catalogue_hands hb hab hS hε hε1 hgood
    have hg := ((isGood_iff_noSee hb hS hno).1 hgood).2
    have hU := cat_U (ε := ε) (η := η) hb hab hS1 hmix
    refine ⟨hS1, hS2, fun hP => ?_, fun hP hQ => ?_, ?_, fun hη0 => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
      have h1 := cat_indiff hb hab hε hε1 hS1 hgood (hconv hP)
      rw [cat_D31_low hb hab hS1 hmix (by omega)] at h1
      push_cast at h1 ⊢
      linear_combination (-1) * h1
    · subst hP
      have h1 := (hg 0 hS).2 (by
        rw [cat_pass, catHigh_mid (by omega) (by omega)]; norm_num)
      rw [cat_D31_mid hb hab hS1 hmix le_rfl (by omega)] at h1
      simp at h1
      linarith
    · rw [← hU]
      refine (hg _ hS1).1 ?_
      rw [cat_high, catHigh_at]
      nlinarith
    · rw [← hU]
      refine le_antisymm ((hg _ hS1).2 ?_) ((hg _ hS1).1 ?_)
      · rw [cat_pass, catHigh_at]
        have := mul_pos hr0 hη0
        intro h; linarith
      · rw [cat_high, catHigh_at]
        nlinarith
  · rintro ⟨hS1, hS2, h1, h2, h3, h4⟩
    have hU := cat_U (ε := ε) (η := η) hb hab hS1 hmix
    refine (isGood_iff_noSee hb hS hno).2 ⟨hmix, fun s hs => ?_⟩
    rcases Nat.lt_or_ge s P with hsP | hsP
    · -- the hands `1, …, P`
      have e : (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass s -
          γ a b S (catalogue a b P Q ε η) .high s) = 0 := by
        rw [cat_D31_low hb hab hS1 hmix hsP]
        linear_combination (-1) * h1 (by omega)
      rw [e]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    rcases Nat.lt_or_ge s (P + Q) with hsQ | hsQ
    · -- the hands `P + 1, …, P + Q`
      refine ⟨fun h => absurd (by rw [cat_high, catHigh_mid (by omega) (by omega)]) h, fun _ => ?_⟩
      rw [cat_D31_mid hb hab hS1 hmix hsP hsQ]
      have hsP' : (P : ℝ) ≤ s := by exact_mod_cast hsP
      rcases Nat.eq_zero_or_pos P with rfl | hP
      · have h := h2 rfl (by omega)
        have : 0 ≤ b * s := mul_nonneg hb.le (Nat.cast_nonneg s)
        simp
        linarith
      · have h := h1 hP
        have o1 := odd_even ε P
        have o2 : (if Odd P then ε else 0) - (if Odd P then 0 else ε) ≤ 1 := by
          split_ifs <;> linarith
        have h5 : b * ((if Odd P then ε else 0) - (if Odd P then 0 else ε) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
        have h6 : b * (P : ℝ) ≤ b * s := mul_le_mul_of_nonneg_left hsP' hb.le
        linarith
    · -- the hands from `P + Q + 1` on
      have hnn : ∀ t, P + Q ≤ t → t < S → 0 ≤ (S : ℝ) * (γ a b S (catalogue a b P Q ε η) .pass t -
          γ a b S (catalogue a b P Q ε η) .high t) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => intro _; rw [hU]; exact h3
        | succ t ht ih =>
          intro htS
          rw [D31_succ hmix hno htS, cat_high (t + 1), catHigh_gt (by omega)]
          have i := ih (by omega)
          have n1 := mul_nonneg hd.le
            (catHigh_nonneg (P := P) (Q := Q) (η := η) hb hab hε hε1 hη1.le (t + 1))
          rw [cat_high]
          linarith
      refine ⟨fun _ => hnn s hsQ hs, fun h => ?_⟩
      rcases hsQ.eq_or_lt with rfl | hlt
      · rw [cat_pass, catHigh_at] at h
        have hη0 : 0 < η := by
          refine lt_of_le_of_ne hη fun h0 => h ?_
          rw [← h0]; ring
        rw [hU, h4 hη0]
      · rw [cat_pass, catHigh_gt (by omega)] at h
        exact absurd (by ring) h

/-! ## Every good strategy of the game -/

namespace SeeAux

/-- Goodness depends only on the hands `0, …, S - 1`. -/
lemma isGood_of_eq (h : ∀ t < S, ρ t = ρ' t) (hg : IsGood a b S ρ) : IsGood a b S ρ' := by
  refine ⟨fun t ht => by rw [← h t ht]; exact hg.1 t ht, fun σ hσ => ?_⟩
  have e : gain a b S ρ' σ = gain a b S ρ σ := by
    unfold gain HandGame.payW
    congr 1
    exact sum_congr rfl fun x hx => by rw [h x (mem_range.1 hx)]
  rw [e]
  exact hg.2 σ hσ

/-- So does being derived. -/
lemma derived_of_eq {ρ'' : ℕ → Act → ℝ} (h : ∀ t < S, ρ' t = ρ'' t) {s : ℕ} {x : ℝ}
    (hd : IsDerived S ρ' s x ρ) : IsDerived S ρ'' s x ρ :=
  { hand := hd.hand
    sure := fun t ht htS => by rw [← h t htS]; exact hd.sure t ht htS
    pos := hd.pos
    le_one := hd.le_one
    high := hd.high
    see := hd.see
    pass := hd.pass
    agree := fun t ht hts => by rw [← h t ht]; exact hd.agree t ht hts }

end SeeAux

/-- **Every good strategy of the game.** A strategy is good if and only if, for some parameters `P`,
`Q`, `-1 ≤ ε ≤ 1` and `0 ≤ η < 1` for which the strategy of the catalogue is good (see
`isGood_catalogue_iff`) and the hand `P` bids high with positive probability if `P ≥ 1`, it is this
strategy of the catalogue, or it is derived from it with a probability `x` as Theorem `oq:thm:see`
and Corollary `oq:cor:see` describe. -/
theorem isGood_iff_catalogue (hb : 0 < b) (hab : b < a) (hS : 0 < S) : IsGood a b S ρ ↔
    ∃ (P Q : ℕ) (ε η : ℝ), -1 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ η ∧ η < 1 ∧
      (1 ≤ P → 0 < catHigh a b P Q ε η P) ∧ IsGood a b S (catalogue a b P Q ε η) ∧
      ((∀ t < S, ρ t = catalogue a b P Q ε η t) ∨
        (0 < η ∧ ∃ x, x ≤ b * η / (a + b) ∧
          IsDerived S (catalogue a b P Q ε η) (P + Q + 1) x ρ) ∨
        (η = 0 ∧ ∃ x, x ≤ min (min 1 (seeU a b S P Q ε / b)) (seeY a b P Q ε) ∧
          IsDerived S (catalogue a b P Q ε η) (P + Q) x ρ)) := by
  constructor
  · intro hgood
    by_cases hno : ∀ t < S, ρ t .see = 0
    · obtain ⟨P, Q, ε, η, h1, h2, h3, h4, h5, h⟩ := exists_catalogue hb hab hS hgood hno
      exact ⟨P, Q, ε, η, h1, h2, h3, h4, h5, isGood_of_eq h hgood, Or.inl h⟩
    · push Not at hno
      obtain ⟨s, hs, hne⟩ := hno
      have hsee : 0 < ρ s .see := lt_of_le_of_ne ((hgood.1 s hs).1 _) (Ne.symm hne)
      obtain ⟨honly, -, -, hd, hg⟩ := good_see hb hab hgood hs hsee
      have hno' : ∀ t < S, withHigh ρ s t .see = 0 := fun t ht => by
        by_cases hts : t = s
        · subst hts; simp [withHigh]
        · rw [withHigh, Function.update_of_ne hts]; exact honly t ht hts
      obtain ⟨P, Q, ε, η, h1, h2, h3, h4, h5, h⟩ := exists_catalogue hb hab hS hg hno'
      have hg' := isGood_of_eq h hg
      have hd' := derived_of_eq h hd
      obtain ⟨c1, c2, -⟩ := cor_see hb hab hS h1 h2 h3 h4 hg' h5
      refine ⟨P, Q, ε, η, h1, h2, h3, h4, h5, hg', Or.inr ?_⟩
      rcases h3.eq_or_lt with h0 | h0
      · obtain ⟨hR, hX⟩ := c2 h0.symm
        obtain ⟨rfl, hx⟩ := (thm_see hb hab hg' (fun t _ => cat_see t) hR hd').1 hgood
        exact Or.inr ⟨h0.symm, _, hX ▸ hx, hd'⟩
      · obtain ⟨hR, hX⟩ := c1 h0
        obtain ⟨rfl, hx⟩ := (thm_see hb hab hg' (fun t _ => cat_see t) hR hd').1 hgood
        exact Or.inl ⟨h0, _, hX ▸ hx, hd'⟩
  · rintro ⟨P, Q, ε, η, h1, h2, h3, h4, h5, hg, h⟩
    obtain ⟨c1, c2, -⟩ := cor_see hb hab hS h1 h2 h3 h4 hg h5
    rcases h with h | ⟨h0, x, hx, hd⟩ | ⟨h0, x, hx, hd⟩
    · exact isGood_of_eq (fun t ht => (h t ht).symm) hg
    · obtain ⟨hR, hX⟩ := c1 h0
      exact (thm_see hb hab hg (fun t _ => cat_see t) hR hd).2 ⟨rfl, hX ▸ hx⟩
    · obtain ⟨hR, hX⟩ := c2 h0
      exact (thm_see hb hab hg (fun t _ => cat_see t) hR hd).2 ⟨rfl, hX ▸ hx⟩

/-! ## Examples -/

/-- All cases of Corollary `oq:cor:see` occur: for each there is a good strategy of the catalogue
from which a good strategy that bids low and sees is derived (`η > 0` or `U > 0`). In the order of
the list: `η > 0` with `P = 0` and with `P ≥ 1`; then, with `η = 0`: `P = 0`; `P` odd, `Q ≥ 1`;
`P ≥ 2` even, `Q ≥ 1`; `P` odd, `Q = 0`; `P ≥ 2` even, `Q = 0`. As `ε = 0` in all of them, the hand
`P` bids high with the positive probability `b / (a + b)`. From the last one, with `η = 0` and
`U = 0`, no good strategy that bids low and sees is derived. -/
theorem cor_see_cases :
    IsGood 2 1 2 (catalogue 2 1 0 0 0 (1 / 2)) ∧
    IsGood 3 1 4 (catalogue 3 1 1 1 0 (1 / 2)) ∧
    (IsGood 2 1 2 (catalogue 2 1 0 1 0 0) ∧ 0 < seeU 2 1 2 0 1 0) ∧
    (IsGood 4 1 3 (catalogue 4 1 1 1 0 0) ∧ 0 < seeU 4 1 3 1 1 0) ∧
    (IsGood 5 1 4 (catalogue 5 1 2 1 0 0) ∧ 0 < seeU 5 1 4 2 1 0) ∧
    (IsGood 2 1 2 (catalogue 2 1 1 0 0 0) ∧ 0 < seeU 2 1 2 1 0 0) ∧
    (IsGood 3 1 3 (catalogue 3 1 2 0 0 0) ∧ 0 < seeU 3 1 3 2 0 0) ∧
    (IsGood 2 1 2 (catalogue 2 1 0 0 0 0) ∧ seeU 2 1 2 0 0 0 = 0) := by
  have h2 : ¬ Odd 2 := by decide
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num [seeU]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [catHigh])]
    norm_num [seeU]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num [seeU]
  · norm_num [seeU]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [catHigh])]
    norm_num [seeU]
  · norm_num [seeU]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [catHigh, h2])]
    norm_num [seeU, h2]
  · norm_num [seeU, h2]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [catHigh])]
    norm_num [seeU]
  · norm_num [seeU]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [catHigh, h2])]
    norm_num [seeU, h2]
  · norm_num [seeU, h2]
  · rw [isGood_catalogue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num [seeU]
  · norm_num [seeU]

end VNOpen.Sim
