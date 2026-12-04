import KuhnLean.Newman.Finite

/-!
# Newman's poker: the levels of Lemma 7

`full_or_inL`: in an equilibrium in pure strategies at a level `m ≥ 4`, either `s + 2` divides `m`
for every bet `s ≤ b`, or `m` is one of the levels `m ≤ 12`, `3 ∣ m ≤ 30`, `36`, `48`, `60`, `120`.

The paper splits the cases by whether every `R_s` is non-empty; here they are split by whether
every `s + 2` divides `m`, which is what the first case uses.
-/

namespace Newman

open Finset

/-- If `2m > (s+1)(s+2)(s+3)`, an odd number `2k + 1` lies strictly between `2m/((s+2)(s+3))` and
`2m/((s+1)(s+2))`. -/
lemma exists_inR_interval {m s : ℕ} (h : (s + 1) * (s + 2) * (s + 3) < 2 * m) :
    ∃ k, (s + 1) * (s + 2) * (2 * k + 1) < 2 * m ∧ 2 * m < (s + 2) * (s + 3) * (2 * k + 1) := by
  set P := (s + 2) * (s + 3) with hP
  set q := 2 * m / P with hq
  have hP0 : 0 < P := by positivity
  have hq1 : P * q ≤ 2 * m := Nat.mul_div_le _ _
  have hq2 : 2 * m < P * (q + 1) := by
    exact Nat.lt_mul_div_succ (2 * m) hP0
  refine ⟨(q + 1) / 2, ?_, ?_⟩
  · have hk : 2 * ((q + 1) / 2) + 1 ≤ q + 2 := by omega
    have e : (s + 3) * ((s + 1) * (s + 2) * (q + 2)) =
        (s + 1) * (P * q) + 2 * ((s + 1) * (s + 2) * (s + 3)) := by rw [hP]; ring
    have h1 : (s + 3) * ((s + 1) * (s + 2) * (q + 2)) < (s + 3) * (2 * m) := by
      rw [e]
      calc (s + 1) * (P * q) + 2 * ((s + 1) * (s + 2) * (s + 3))
          < (s + 1) * (2 * m) + 2 * (2 * m) := by
            have := Nat.mul_le_mul_left (s + 1) hq1
            omega
        _ = (s + 3) * (2 * m) := by ring
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hk) (Nat.lt_of_mul_lt_mul_left h1)
  · have hk : q + 1 ≤ 2 * ((q + 1) / 2) + 1 := by omega
    exact lt_of_lt_of_le hq2 (Nat.mul_le_mul_left _ hk)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma levels_small :
    ∀ s < 8, ∀ m < 361, (1 ≤ s ∧ 0 < m ∧ 2 * m ≤ (s + 1) * (s + 2) * (s + 3)) →
      (∀ t < s, 1 ≤ t → (t + 2) ∣ m) → inL m = true := by
  decide +kernel

lemma coprime_succ' (a : ℕ) : Nat.Coprime a (a + 1) := by simp

/-- The arithmetic of Lemma 7: if `3, …, s + 1` divide `m > 0` and `2m ≤ (s+1)(s+2)(s+3)`, then
`m` is one of the listed levels. -/
lemma levels {m s : ℕ} (hs : 1 ≤ s) (hdiv : ∀ t, 1 ≤ t → t < s → (t + 2) ∣ m) (hm : 0 < m)
    (hle : 2 * m ≤ (s + 1) * (s + 2) * (s + 3)) : inL m = true := by
  by_cases h8 : s < 8
  · refine levels_small s h8 m ?_ ⟨hs, hm, hle⟩ (fun t ht ht1 => hdiv t ht1 ht)
    have : (s + 1) * (s + 2) * (s + 3) ≤ 8 * 9 * 10 := by
      have : s + 1 ≤ 8 := by omega
      have : s + 2 ≤ 9 := by omega
      have : s + 3 ≤ 10 := by omega
      gcongr
    omega
  exfalso
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have ha : 6 ≤ a := by omega
  have d3 : (a + 3) ∣ m := hdiv (a + 1) (by omega) (by omega)
  have d2 : (a + 2) ∣ m := hdiv a (by omega) (by omega)
  have d1 : (a + 1) ∣ m := by
    have := hdiv (a - 1) (by omega) (by omega); rwa [show a - 1 + 2 = a + 1 by omega] at this
  have d0 : a ∣ m := by
    have := hdiv (a - 2) (by omega) (by omega); rwa [show a - 2 + 2 = a by omega] at this
  have c23 : Nat.Coprime (a + 2) (a + 3) := coprime_succ' (a + 2)
  obtain ⟨q, hq⟩ := c23.mul_dvd_of_dvd_of_dvd d2 d3
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; omega
    · exact h
  -- `a + 1 ∣ 2q` and `a ∣ 6q`
  have e1 : m = (a + 1) * ((a + 4) * q) + 2 * q := by rw [hq]; ring
  have e0 : m = a * ((a + 5) * q) + 6 * q := by rw [hq]; ring
  have h1 : (a + 1) ∣ 2 * q := by
    rw [e1] at d1; exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 d1
  have h0 : a ∣ 6 * q := by
    rw [e0] at d0; exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 d0
  have h1' : (a + 1) ∣ 6 * q := by
    rw [show 6 * q = 3 * (2 * q) by ring]; exact Dvd.dvd.mul_left h1 3
  have h01 : a * (a + 1) ∣ 6 * q := (coprime_succ' a).mul_dvd_of_dvd_of_dvd h0 h1'
  have hle6 : a * (a + 1) ≤ 6 * q := Nat.le_of_dvd (by omega) h01
  have hm6 : (a + 2) * (a + 3) * (a * (a + 1)) ≤ 6 * m := by
    rw [hq]
    calc (a + 2) * (a + 3) * (a * (a + 1)) ≤ (a + 2) * (a + 3) * (6 * q) :=
          Nat.mul_le_mul_left _ hle6
      _ = 6 * ((a + 2) * (a + 3) * q) := by ring
  have hle' : 6 * m ≤ 3 * ((a + 3) * (a + 4) * (a + 5)) := by
    have : (a + 2 + 1) * (a + 2 + 2) * (a + 2 + 3) = (a + 3) * (a + 4) * (a + 5) := by ring
    omega
  have key : (a + 3) * ((a + 2) * a * (a + 1)) ≤ (a + 3) * (3 * (a + 4) * (a + 5)) := by
    have e1 : (a + 3) * ((a + 2) * a * (a + 1)) = (a + 2) * (a + 3) * (a * (a + 1)) := by ring
    have e2 : (a + 3) * (3 * (a + 4) * (a + 5)) = 3 * ((a + 3) * (a + 4) * (a + 5)) := by ring
    rw [e1, e2]; omega
  have key' := Nat.le_of_mul_le_mul_left key (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, a = r + 6 := ⟨a - 6, by omega⟩
  ring_nf at key'
  nlinarith

variable {n b m : ℕ} {opt : ℕ → ℕ}

/-- Lemma 7, in the form used here. -/
theorem full_or_inL (h : EqData n b m opt) (h4 : 4 ≤ m) :
    (∀ s ∈ Icc 1 b, (s + 2) ∣ m) ∨ inL m = true := by
  by_contra hc
  push_neg at hc
  obtain ⟨hex, hL⟩ := hc
  have hex' : ∃ s, s ∈ Icc 1 b ∧ ¬ (s + 2) ∣ m := by
    obtain ⟨s, hs, hd⟩ := hex; exact ⟨s, hs, hd⟩
  classical
  set s := Nat.find hex' with hsdef
  obtain ⟨hs, hnd⟩ := Nat.find_spec hex'
  rw [← hsdef] at hs hnd
  have hs' := mem_Icc.1 hs
  have hdiv : ∀ t, 1 ≤ t → t < s → (t + 2) ∣ m := by
    intro t ht1 hts
    have := Nat.find_min hex' (show t < Nat.find hex' by rw [← hsdef]; exact hts)
    push_neg at this
    exact this (mem_Icc.2 ⟨ht1, by omega⟩)
  have hR : ∀ k, ¬ inR b m s k := fun k hk => hnd (h.dvd_of_inR h4 hs hk)
  have hle : 2 * m ≤ (s + 1) * (s + 2) * (s + 3) := by
    by_contra hlt
    push_neg at hlt
    rcases Nat.lt_or_ge s b with hsb | hsb
    · obtain ⟨k, hk1, hk2⟩ := exists_inR_interval hlt
      exact hR k ⟨hk1, fun _ => hk2⟩
    · have hsb' : s = b := le_antisymm hs'.2 hsb
      refine hR 0 ⟨?_, fun h' => by omega⟩
      have : (s + 1) * (s + 2) * 1 ≤ (s + 1) * (s + 2) * (s + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]; omega
  exact hL (levels hs'.1 hdiv (by omega) hle)

end Newman
