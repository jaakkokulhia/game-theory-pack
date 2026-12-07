import KuhnLean.Auctions.MixedDefs

/-!
# Lemma `mx:lem:phi` (Lemma 15 of the discrete auctions paper)

Let `0 ≤ a < S`. The set of numbers `f > a` with `⌊f⌋ (f - a) ≥ S` has a least element `φ(a)`.

`φ(a)` is `MixedDefs.phi S a`, defined by the formula of part (d); everything is proved in any
linearly ordered field `K` with a floor function, in particular for real numbers (`lemma15_real`:
the set of *real* numbers `f > a` with `⌊f⌋ (f - a) ≥ S` has the least element `φ(a)`) and for
rational numbers (used by the recursion).

* `lemma15`: `φ(a)` is the least element of `{f > a | ⌊f⌋ (f - a) ≥ S}`;
* (a) `lemma15_a`: `f > a` equals `φ(a)` iff `(⌈f⌉ - 1)(f - a) ≤ S ≤ ⌊f⌋ (f - a)`;
* (b) `lemma15_b`: if `φ(a)` is not an integer, then `⌊φ(a)⌋ (φ(a) - a) = S`;
* (c) `lemma15_c`: with `S = x + 1`, `φ(a) ≥ S` iff `x (S - a) ≤ S`;
* (d) `lemma15_d`: `φ(a) = max {v, a + S / v}`, `v` the least integer with `v ≥ max {1, ⌊a⌋}` and
  `v (v + 1 - a) > S`.
* `phi_ratCast`: `φ` commutes with the cast `ℚ → K`.

Parts (a) to (c) hold under weaker hypotheses than `0 ≤ a < S`: (a) and (b) need only `S > 0`.
-/

namespace Auctions.MixedPhi

open Auctions.MixedDefs

section General
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

theorem phiV_pos (S : ℕ) (a : K) : (0 : K) < phiV S a := by
  have := one_le_phiV S a
  exact_mod_cast this

theorem floor_le_phiV (S : ℕ) (a : K) : ⌊a⌋ ≤ (phiV S a : ℤ) :=
  le_trans (le_max_right _ _) (phiV_spec S a).1

theorem phiV_lt (S : ℕ) (a : K) : (S : K) < phiV S a * (phiV S a + 1 - a) := (phiV_spec S a).2

/-- `a + S / v < v + 1`. -/
theorem add_div_phiV_lt (S : ℕ) (a : K) : a + S / phiV S a < phiV S a + 1 := by
  have hv := phiV_pos S a
  have h := phiV_lt S a
  have : (S : K) / phiV S a < phiV S a + 1 - a := by
    rw [div_lt_iff₀ hv]; linarith
  linarith

/-- `φ(a) > a`. -/
theorem lt_phi' {S : ℕ} (hS : 0 < S) (a : K) : a < phi S a := lt_phi hS a

/-- `φ(a)` belongs to the set: `⌊φ(a)⌋ (φ(a) - a) ≥ S`. -/
theorem phi_mem {S : ℕ} (hS : 0 < S) (a : K) :
    a < phi S a ∧ (S : K) ≤ (⌊phi S a⌋ : K) * (phi S a - a) := by
  refine ⟨lt_phi hS a, ?_⟩
  set v := phiV S a with hvdef
  have hv := phiV_pos S a
  have hlt := add_div_phiV_lt S a
  rw [← hvdef] at hv hlt
  unfold phi
  rw [← hvdef]
  rcases le_or_gt (v : K) (a + S / v) with h | h
  · rw [max_eq_right h]
    have hfl : ⌊a + (S : K) / v⌋ = (v : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨h, hlt⟩
    rw [hfl]
    push_cast
    field_simp
    linarith
  · rw [max_eq_left h.le]
    rw [Int.floor_natCast]
    push_cast
    have : (S : K) / v < v - a := by linarith
    rw [div_lt_iff₀ hv] at this
    linarith

/-- `φ(a)` is below every element of the set. -/
theorem phi_le {S : ℕ} (hS : 0 < S) {a f : K} (hf : a < f) (hfS : (S : K) ≤ (⌊f⌋ : K) * (f - a)) :
    phi S a ≤ f := by
  have hS' : (0 : K) < S := by exact_mod_cast hS
  have hfa : 0 < f - a := by linarith
  set w := ⌊f⌋ with hw
  have hw1 : 1 ≤ w := by
    by_contra hne
    push Not at hne
    have : (w : K) ≤ 0 := by exact_mod_cast (Int.lt_add_one_iff.mp (by omega : w < 0 + 1))
    nlinarith
  have hwa : ⌊a⌋ ≤ w := Int.floor_mono hf.le
  have hwf : (w : K) ≤ f := Int.floor_le f
  have hfw : f < w + 1 := Int.lt_floor_add_one f
  have hw0 : (0 : K) < w := by exact_mod_cast (by omega : (0 : ℤ) < w)
  have hpred : PhiPred S a w.toNat := by
    have hcast : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg (by omega)
    have hcastK : ((w.toNat : ℕ) : K) = (w : K) := by
      rw [← hcast]; push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hcast]; exact max_le hw1 hwa
    · rw [hcastK]
      nlinarith
  have hvw := phiV_min hpred
  have hcastK : ((w.toNat : ℕ) : K) = (w : K) := by
    have hcast : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg (by omega)
    rw [← hcast]; push_cast; rfl
  have hvwK : (phiV S a : K) ≤ w := by
    rw [← hcastK]; exact_mod_cast hvw
  have hv := phiV_pos S a
  have hlt := add_div_phiV_lt S a
  unfold phi
  refine max_le (hvwK.trans hwf) ?_
  rcases lt_or_eq_of_le hvwK with h | h
  · -- `v < w`, so `v + 1 ≤ w ≤ f`
    have : (phiV S a : ℤ) < w := by exact_mod_cast h
    have : (phiV S a : K) + 1 ≤ w := by exact_mod_cast (by omega : (phiV S a : ℤ) + 1 ≤ w)
    linarith
  · rw [h]
    have : (S : K) / w ≤ f - a := by rw [div_le_iff₀ hw0]; linarith
    linarith

/-- Lemma 15: `φ(a)` is the least `f > a` with `⌊f⌋ (f - a) ≥ S`. -/
theorem lemma15 {S : ℕ} {a : K} (ha : 0 ≤ a) (haS : a < S) :
    IsLeast {f : K | a < f ∧ (S : K) ≤ (⌊f⌋ : K) * (f - a)} (phi S a) := by
  have hS : 0 < S := by
    have : (0 : K) < S := lt_of_le_of_lt ha haS
    exact_mod_cast this
  exact ⟨phi_mem hS a, fun f hf => phi_le hS hf.1 hf.2⟩

/-- Lemma 15(a): a number `f > a` is equal to `φ(a)` iff `(⌈f⌉ - 1)(f - a) ≤ S ≤ ⌊f⌋ (f - a)`. -/
theorem lemma15_a {S : ℕ} (hS : 0 < S) {a f : K} (hf : a < f) :
    f = phi S a ↔ ((⌈f⌉ : K) - 1) * (f - a) ≤ S ∧ (S : K) ≤ (⌊f⌋ : K) * (f - a) := by
  have hS' : (0 : K) < S := by exact_mod_cast hS
  constructor
  · rintro rfl
    refine ⟨?_, (phi_mem hS a).2⟩
    set v := phiV S a with hvdef
    have hv := phiV_pos S a
    have hlt := add_div_phiV_lt S a
    rw [← hvdef] at hv hlt
    unfold phi
    rw [← hvdef]
    rcases le_or_gt (v : K) (a + S / v) with h | h
    · rw [max_eq_right h]
      have hce : ⌈a + (S : K) / v⌉ ≤ (v : ℤ) + 1 := by
        rw [Int.ceil_le]; push_cast; exact hlt.le
      have hceK : ((⌈a + (S : K) / v⌉ : ℤ) : K) ≤ v + 1 := by exact_mod_cast hce
      have hpos : 0 ≤ a + (S : K) / v - a := by
        have : 0 ≤ (S : K) / v := div_nonneg hS'.le hv.le
        linarith
      have hval : (v : K) * (a + S / v - a) = S := by field_simp; ring
      nlinarith
    · rw [max_eq_left h.le, Int.ceil_natCast]
      push_cast
      -- minimality of `v`
      by_cases hv1 : max 1 ⌊a⌋ ≤ ((v - 1 : ℕ) : ℤ)
      · by_contra hne
        push Not at hne
        have hv2 : 1 ≤ v := one_le_phiV S a
        have hpred : PhiPred S a (v - 1) := by
          refine ⟨hv1, ?_⟩
          have : ((v - 1 : ℕ) : K) = (v : K) - 1 := by
            rw [Nat.cast_sub hv2]; push_cast; ring
          rw [this]
          linarith
        have := phiV_min hpred
        omega
      · push Not at hv1
        have hv2 : 1 ≤ v := one_le_phiV S a
        rcases lt_max_iff.mp hv1 with h1 | h1
        · have : v = 1 := by omega
          rw [this]; push_cast; simp only [sub_self, zero_mul]; exact hS'.le
        · -- `v ≤ ⌊a⌋ ≤ a`
          have h2 : (v : ℤ) ≤ ⌊a⌋ := by omega
          have h3 : (v : K) ≤ a := by
            have : ((v : ℤ) : K) ≤ (⌊a⌋ : K) := by exact_mod_cast h2
            push_cast at this
            exact this.trans (Int.floor_le a)
          have h4 : (1 : K) ≤ v := by exact_mod_cast hv2
          nlinarith
  · rintro ⟨h1, h2⟩
    have hle := phi_le hS hf h2
    by_contra hne
    have hlt : phi S a < f := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨hφa, hφS⟩ := phi_mem hS a
    set φ := phi S a with hφ
    have hfl1 : (1 : ℤ) ≤ ⌊φ⌋ := by
      by_contra hne'
      push Not at hne'
      have : (⌊φ⌋ : K) ≤ 0 := by exact_mod_cast (by omega : ⌊φ⌋ ≤ 0)
      nlinarith
    have hflc : ⌊φ⌋ < ⌈f⌉ := by
      have : (⌊φ⌋ : K) < ⌈f⌉ := lt_of_le_of_lt (Int.floor_le φ) (lt_of_lt_of_le hlt (Int.le_ceil f))
      exact_mod_cast this
    have hflcK : (⌊φ⌋ : K) ≤ (⌈f⌉ : K) - 1 := by
      have : ⌊φ⌋ ≤ ⌈f⌉ - 1 := by omega
      exact_mod_cast this
    have hfl1K : (1 : K) ≤ ⌊φ⌋ := by exact_mod_cast hfl1
    nlinarith [mul_le_mul_of_nonneg_right hflcK (show 0 ≤ φ - a by linarith),
      mul_lt_mul_of_pos_left (show φ - a < f - a by linarith)
        (show (0 : K) < (⌈f⌉ : K) - 1 by linarith)]

/-- Lemma 15(b): if `φ(a)` is not an integer, then `⌊φ(a)⌋ (φ(a) - a) = S`. -/
theorem lemma15_b {S : ℕ} (hS : 0 < S) {a : K} (hnot : ∀ n : ℤ, phi S a ≠ n) :
    (⌊phi S a⌋ : K) * (phi S a - a) = S := by
  have hφa := lt_phi hS a
  have h := (lemma15_a hS hφa).mp rfl
  set φ := phi S a with hφ
  have hfl : (⌊φ⌋ : K) < φ := lt_of_le_of_ne (Int.floor_le φ) (Ne.symm (hnot ⌊φ⌋))
  have hce : ⌈φ⌉ = ⌊φ⌋ + 1 := by
    apply le_antisymm
    · rw [Int.ceil_le]; push_cast; exact (Int.lt_floor_add_one φ).le
    · have : (⌊φ⌋ : K) < ⌈φ⌉ := lt_of_lt_of_le hfl (Int.le_ceil φ)
      have : ⌊φ⌋ < ⌈φ⌉ := by exact_mod_cast this
      omega
  rw [hce] at h
  push_cast at h
  linarith [h.1, h.2]

/-- Lemma 15(c): with `S = x + 1` and `0 ≤ a < S`, `φ(a) ≥ S` iff `x (S - a) ≤ S`. -/
theorem lemma15_c (x : ℕ) (a : K) :
    ((x + 1 : ℕ) : K) ≤ phi (x + 1) a ↔ (x : K) * ((x + 1 : ℕ) - a) ≤ (x + 1 : ℕ) := by
  have hS : 0 < x + 1 := Nat.succ_pos x
  have hx0 : (0 : K) ≤ x := Nat.cast_nonneg x
  push_cast
  constructor
  · intro hφ
    by_contra hne
    push Not at hne
    have hxpos : (0 : K) < x := by
      by_contra h0; push Not at h0
      have : (x : K) = 0 := le_antisymm h0 hx0
      rw [this] at hne; linarith
    set g := max (x : K) (a + (x + 1) / x) with hg
    have hga : a < g := by
      have : 0 < ((x : K) + 1) / x := by positivity
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hgS : g < x + 1 := by
      refine max_lt (by linarith) ?_
      have : ((x : K) + 1) / x < x + 1 - a := by rw [div_lt_iff₀ hxpos]; linarith
      linarith
    have hfl : ⌊g⌋ = (x : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨le_max_left _ _, hgS⟩
    have hmem : ((x + 1 : ℕ) : K) ≤ (⌊g⌋ : K) * (g - a) := by
      rw [hfl]; push_cast
      have : ((x : K) + 1) / x ≤ g - a := by have := le_max_right (x : K) (a + (x + 1) / x); linarith
      rw [div_le_iff₀ hxpos] at this
      linarith
    have := phi_le hS hga hmem
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    obtain ⟨hφa, hφS⟩ := phi_mem hS a
    set φ := phi (x + 1) a with hφ
    push_cast at hφS
    have hfl : ⌊φ⌋ ≤ (x : ℤ) := by
      have : (⌊φ⌋ : K) < (x : ℤ) + 1 := by push_cast; exact lt_of_le_of_lt (Int.floor_le φ) hlt
      have : ⌊φ⌋ < (x : ℤ) + 1 := by exact_mod_cast this
      omega
    have hflK : (⌊φ⌋ : K) ≤ x := by exact_mod_cast hfl
    have h1 : (⌊φ⌋ : K) * (φ - a) ≤ x * (φ - a) :=
      mul_le_mul_of_nonneg_right hflK (by linarith)
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · rw [← h0] at h1; linarith
    · have : (x : K) * (φ - a) < x * (x + 1 - a) := mul_lt_mul_of_pos_left (by linarith) h0
      linarith

/-- Lemma 15(d): `φ(a) = max {v, a + S / v}`, where `v` is the least integer with
`v ≥ max {1, ⌊a⌋}` and `v (v + 1 - a) > S` (this is the definition of `phi`). -/
theorem lemma15_d (S : ℕ) (a : K) (v : ℤ) (hv1 : max 1 ⌊a⌋ ≤ v) (hv2 : (S : K) < v * (v + 1 - a))
    (hmin : ∀ w : ℤ, max 1 ⌊a⌋ ≤ w → (S : K) < w * (w + 1 - a) → v ≤ w) :
    phi S a = max (v : K) (a + S / v) := by
  have hv0 : 0 ≤ v := le_trans (by norm_num) (le_trans (le_max_left _ _) hv1)
  have hcast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have hcastK : ((v.toNat : ℕ) : K) = (v : K) := by
    rw [← hcast]; push_cast; rfl
  have hpred : PhiPred S a v.toNat := ⟨by rw [hcast]; exact hv1, by rw [hcastK]; exact hv2⟩
  have h1 := phiV_min hpred
  have h2 : v ≤ (phiV S a : ℤ) := by
    refine hmin _ (phiV_spec S a).1 ?_
    have := (phiV_spec S a).2
    exact_mod_cast this
  have heq : (phiV S a : ℤ) = v := by
    have : (phiV S a : ℤ) ≤ ((v.toNat : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  have heqK : (phiV S a : K) = (v : K) := by
    rw [← heq]; push_cast; rfl
  unfold phi
  rw [heqK]

end General

/-- Lemma 15 for real numbers: for rational or real `0 ≤ a < S`, the set of real numbers `f > a`
with `⌊f⌋ (f - a) ≥ S` has the least element `φ(a)`. -/
theorem lemma15_real {S : ℕ} {a : ℝ} (ha : 0 ≤ a) (haS : a < S) :
    IsLeast {f : ℝ | a < f ∧ (S : ℝ) ≤ (⌊f⌋ : ℝ) * (f - a)} (phi S a) :=
  lemma15 ha haS

section Cast
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

theorem phiPred_ratCast (S : ℕ) (a : ℚ) (w : ℕ) : PhiPred S (a : K) w ↔ PhiPred S a w := by
  unfold PhiPred
  rw [Rat.floor_cast]
  have : (S : K) < w * (w + 1 - (a : K)) ↔ (S : ℚ) < w * (w + 1 - a) := by
    have h : ((w * (w + 1 - a) : ℚ) : K) = (w : K) * (w + 1 - (a : K)) := by push_cast; ring
    rw [← h, ← Rat.cast_natCast (α := K) S, Rat.cast_lt]
  rw [this]

theorem phiV_ratCast (S : ℕ) (a : ℚ) : phiV S (a : K) = phiV S a :=
  le_antisymm (phiV_min ((phiPred_ratCast S a _).mpr (phiV_spec S a)))
    (phiV_min ((phiPred_ratCast S a _).mp (phiV_spec S (a : K))))

/-- `φ` commutes with the cast from `ℚ`: the recursion computed in `ℚ` is the one in `ℝ`. -/
theorem phi_ratCast (S : ℕ) (a : ℚ) : ((phi S a : ℚ) : K) = phi S (a : K) := by
  unfold phi
  rw [phiV_ratCast]
  push_cast
  rfl

end Cast

end Auctions.MixedPhi
