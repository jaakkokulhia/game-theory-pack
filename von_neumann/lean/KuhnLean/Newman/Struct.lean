import KuhnLean.Newman.Reduce

/-!
# Newman's poker: the structure of an equilibrium in pure strategies (Lemma 6)

Throughout, `h : EqData n b m opt` is an equilibrium in pure strategies as in Lemma 5, at the
level `m`, written in `k`-coordinates.

* `three_le` / `four_le`: `m ≥ 3` if `n ≥ 2`, and `m ≥ 4` if `n ≥ 3`;
* `level_le`: for `m ≥ 4`, `m ≤ 2(n - 1)`;
* `bluff_bets`: for `m ≥ 4`, every card with `2k > m` bets, and `⌈m/(s+2)⌉ < k` for every `s`;
* `used_dvd`: for `m ≥ 4`, every bet that is used is a bet of `U`, i.e. `s + 2` divides `m`;
* `dvd_of_inR` (Lemma 6(iv)): if the card `k` lies in `R_s`, then `s + 2` divides `m`.
-/

namespace Newman

open Finset

variable {n b m : ℕ} {opt : ℕ → ℕ}

lemma gainC_lvl {m o k : ℕ} (ho : o ≠ 0) : gainC (lvlC m) o k = gC (cdiv m (o + 2)) o k := by
  simp [gainC, ho, lvlC]

lemma gC_of_le {C s k : ℕ} (h : C ≤ k) : gC C s k = 2 * (k : ℤ) - (s + 2) * C := by
  unfold gC; rw [ite_T h]

lemma gC_of_lt {C s k : ℕ} (h : k < C) : gC C s k = (s : ℤ) * ((C : ℤ) - 1 - 2 * k) := by
  unfold gC; rw [ite_F (by omega)]

lemma one_le_cdiv {m d : ℕ} (hd : 0 < d) (hm : 1 ≤ m) : 1 ≤ cdiv m d := by
  by_contra h
  have := le_mul_cdiv m hd
  rw [show cdiv m d = 0 by omega] at this; omega

lemma cdiv_anti {m d d' : ℕ} (hd : 0 < d) (h : d ≤ d') : cdiv m d' ≤ cdiv m d :=
  (cdiv_le_iff (by omega)).2 ((le_mul_cdiv m hd).trans (Nat.mul_le_mul_right _ h))

lemma three_mul_cdiv3 (m : ℕ) : 3 * cdiv m 3 ≤ m + 2 := by unfold cdiv; omega

lemma cdiv3_ge_two {m : ℕ} (h : 4 ≤ m) : 2 ≤ cdiv m 3 := by unfold cdiv; omega

lemma mul_cdiv_of_dvd {m d : ℕ} (hd : 0 < d) (h : d ∣ m) : d * cdiv m d = m := by
  rw [cdiv_of_dvd hd h]; exact Nat.mul_div_cancel' h

lemma cntK_pos {s k : ℕ} {P : ℕ → Prop} [DecidablePred P] (hk : k < n) (ho : opt k = s)
    (hP : P k) : 1 ≤ cntK n opt s P :=
  card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, ho, hP⟩⟩

lemma exists_of_cntK {s : ℕ} {P : ℕ → Prop} [DecidablePred P] (h : 1 ≤ cntK n opt s P) :
    ∃ k < n, opt k = s ∧ P k := by
  obtain ⟨k, hk⟩ := card_pos.1 (show 0 < cntK n opt s P by omega)
  rw [mem_filter, mem_range] at hk
  exact ⟨k, hk.1, hk.2⟩

lemma cntK_lt_one (s : ℕ) : cntK n opt s (· < 1) ≤ 1 := by
  unfold cntK
  refine (card_le_card fun k hk => ?_).trans (card_singleton 0).le
  rw [mem_filter] at hk; rw [mem_singleton]; omega

lemma cdiv_lt_of_bluff {m k s : ℕ} (hm : 2 ≤ m) (hmk : m < 2 * k) (hs : 1 ≤ s) :
    cdiv m (s + 2) < k := by
  have := cdiv_anti (m := m) (show 0 < 3 by omega) (show 3 ≤ s + 2 by omega)
  have := three_mul_cdiv3 m; omega

lemma lt_mul_cdiv {m d : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ m) : m < d * cdiv m d := by
  rcases (le_mul_cdiv m hd).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (Dvd.intro _ h'.symm) hnd

/-- The card `k` lies in `R_s`: `s` is its strictly best bet for value when every `C_{s'}` is
`m/(s'+2)`. -/
def inR (b m s k : ℕ) : Prop :=
  (s + 1) * (s + 2) * (2 * k + 1) < 2 * m ∧ (s < b → 2 * m < (s + 2) * (s + 3) * (2 * k + 1))

namespace EqData

variable (h : EqData n b m opt)
include h

lemma b_pos : 1 ≤ b := by
  obtain ⟨s, hs, -⟩ := h.2; exact (mem_Icc.1 hs).1.trans (mem_Icc.1 hs).2

lemma best (k : ℕ) (hk : k < n) (o : ℕ) (ho : o ≤ b) :
    gainC (lvlC m) o k ≤ gainC (lvlC m) (opt k) k := h.1.best k hk o ho

lemma gain_nonneg {k : ℕ} (hk : k < n) : 0 ≤ gainC (lvlC m) (opt k) k := by
  have := h.best k hk 0 (Nat.zero_le _); simpa [gainC] using this

lemma opt_ne_zero {k o : ℕ} (hk : k < n) (ho : o ≤ b) (hpos : 0 < gainC (lvlC m) o k) :
    opt k ≠ 0 := by
  intro h0
  have := h.best k hk o ho
  have e : gainC (lvlC m) 0 k = 0 := by simp [gainC]
  rw [h0, e] at this; omega

lemma three_le (hn : 2 ≤ n) : 3 ≤ m := by
  obtain ⟨s0, hs0, hd⟩ := h.2
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exfalso
    subst h0
    have hb := h.b_pos
    have hne : opt 1 ≠ 0 := h.opt_ne_zero (o := 1) (by omega) hb (by
      rw [gainC_lvl one_ne_zero, gC_of_le (by unfold cdiv; simp)]; unfold cdiv; simp)
    have hs : opt 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, h.1.le_b 1 (by omega)⟩
    have hC : lvlC 0 (opt 1) = 0 := by unfold lvlC cdiv; simp
    have hf := h.1.fold _ hs (by omega)
    rw [hC] at hf
    have h1 : 1 ≤ cntK n opt (opt 1) (0 < ·) := cntK_pos (by omega) rfl one_pos
    have h2 : cntK n opt (opt 1) (· < 0) = 0 := by
      unfold cntK; simp
    rw [h2] at hf; nlinarith
  · have := Nat.le_of_dvd hpos hd; have := (mem_Icc.1 hs0).1; omega

lemma four_le (hn : 3 ≤ n) : 4 ≤ m := by
  have h3 := h.three_le (by omega)
  by_contra h4
  have hm : m = 3 := by omega
  subst hm
  have hb := h.b_pos
  have hC : ∀ s, 1 ≤ s → cdiv 3 (s + 2) = 1 := fun s hs =>
    le_antisymm ((cdiv_le_iff (by omega)).2 (by omega)) (one_le_cdiv (by omega) (by omega))
  have hne : opt 2 ≠ 0 := h.opt_ne_zero (o := 1) (by omega) hb (by
    rw [gainC_lvl one_ne_zero, hC 1 le_rfl, gC_of_le (by omega)]; norm_num)
  have hg := h.best 2 (by omega) 1 hb
  rw [gainC_lvl one_ne_zero, gainC_lvl hne, hC 1 le_rfl, hC _ (by omega), gC_of_le (by omega),
    gC_of_le (by omega)] at hg
  have hs1 : opt 2 = 1 := by push_cast at hg; omega
  have hf := h.1.fold 1 (mem_Icc.2 ⟨le_rfl, hb⟩) (by unfold lvlC; rw [hC 1 le_rfl]; omega)
  unfold lvlC at hf; rw [hC 1 le_rfl] at hf
  have h1 : 1 ≤ cntK n opt 1 (1 < ·) := cntK_pos (k := 2) (by omega) hs1 (by omega)
  have h2 := cntK_lt_one (n := n) (opt := opt) 1
  omega

lemma n_pos (hm : 1 ≤ m) : 1 ≤ n := by
  obtain ⟨s0, hs0, -⟩ := h.2
  have := h.1.Cle s0 hs0
  have := one_le_cdiv (d := s0 + 2) (by omega) hm
  unfold lvlC at *; omega

lemma level_le (h4 : 4 ≤ m) : m + 2 ≤ 2 * n := by
  have hn := h.n_pos (by omega)
  have hb := h.b_pos
  have hC1 : 2 ≤ cdiv m (1 + 2) := cdiv3_ge_two h4
  have hC1' : 2 ≤ cdiv m 3 := cdiv3_ge_two h4
  have hg1 : 0 < gainC (lvlC m) 1 0 := by
    rw [gainC_lvl one_ne_zero, gC_of_lt (by omega)]; push_cast; omega
  have hne := h.opt_ne_zero (by omega) hb hg1
  obtain ⟨s, hsdef⟩ : ∃ s, opt 0 = s := ⟨_, rfl⟩
  rw [hsdef] at hne
  have hs : s ∈ Icc 1 b := mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hne, hsdef ▸ h.1.le_b 0 (by omega)⟩
  have hCs1 : 1 ≤ cdiv m (s + 2) := one_le_cdiv (by omega) (by omega)
  have hgs : 0 < gainC (lvlC m) s 0 := hsdef ▸ lt_of_lt_of_le hg1 (h.best 0 (by omega) 1 hb)
  rw [gainC_lvl hne, gC_of_lt (by omega)] at hgs
  have hCs2 : 2 ≤ cdiv m (s + 2) := by
    by_contra hc
    have e : cdiv m (s + 2) = 1 := by omega
    rw [e] at hgs; push_cast at hgs; omega
  have hcall := h.1.call s hs (by unfold lvlC; omega)
  unfold lvlC at hcall
  have h1 : 1 ≤ cntK n opt s (· + 1 < cdiv m (s + 2)) :=
    cntK_pos (k := 0) (by omega) hsdef (by omega)
  have h2 : 1 ≤ cntK n opt s (cdiv m (s + 2) ≤ ·) := by
    by_contra hc
    have e : cntK n opt s (cdiv m (s + 2) ≤ ·) = 0 := by omega
    rw [e] at hcall
    have : 1 ≤ s := (mem_Icc.1 hs).1
    nlinarith
  obtain ⟨k, hk, hks, hCk⟩ := exists_of_cntK h2
  have hgk := h.gain_nonneg hk
  rw [hks, gainC_lvl hne, gC_of_le hCk] at hgk
  have hmC := le_mul_cdiv m (show 0 < s + 2 by omega)
  have : (m : ℤ) ≤ (s + 2) * cdiv m (s + 2) := by exact_mod_cast hmC
  have : (m : ℤ) ≤ 2 * k := by linarith
  have : m ≤ 2 * k := by exact_mod_cast this
  omega

lemma bluff_ne (h4 : 4 ≤ m) {k : ℕ} (hk : k < n) (hmk : m < 2 * k) : opt k ≠ 0 := by
  obtain ⟨s0, hs0, hd⟩ := h.2
  have hs0' := mem_Icc.1 hs0
  refine h.opt_ne_zero hk hs0'.2 ?_
  rw [gainC_lvl (by omega), gC_of_le (cdiv_lt_of_bluff (by omega) hmk hs0'.1).le]
  have e := mul_cdiv_of_dvd (show 0 < s0 + 2 by omega) hd
  have : ((s0 : ℤ) + 2) * (cdiv m (s0 + 2) : ℤ) = m := by exact_mod_cast e
  have : (m : ℤ) < 2 * k := by exact_mod_cast hmk
  linarith

/-- For `m ≥ 4`, only the bets of `U` are used. -/
lemma used_dvd (h4 : 4 ≤ m) {k s : ℕ} (hk : k < n) (hks : opt k = s) (hne : s ≠ 0) :
    (s + 2) ∣ m := by
  by_contra hnd
  obtain ⟨s0, hs0, hd⟩ := h.2
  have hs0' := mem_Icc.1 hs0
  have hb := h.b_pos
  have hs : s ∈ Icc 1 b := mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hne, hks ▸ h.1.le_b k hk⟩
  have hmC : m < (s + 2) * cdiv m (s + 2) := lt_mul_cdiv (by omega) hnd
  have hCs1 : 1 ≤ cdiv m (s + 2) := one_le_cdiv (by omega) (by omega)
  have e0 := mul_cdiv_of_dvd (show 0 < s0 + 2 by omega) hd
  have hX : ∀ k' < n, opt k' = s → k' < cdiv m (s + 2) := by
    intro k' hk' hks'
    by_contra hc; push_neg at hc
    have hg := h.gain_nonneg hk'
    rw [hks', gainC_lvl hne, gC_of_le hc] at hg
    have hmC' : (m : ℤ) < (s + 2) * cdiv m (s + 2) := by exact_mod_cast hmC
    have h2k : m < 2 * k' := by
      have : (m : ℤ) < 2 * k' := by linarith
      exact_mod_cast this
    have hb0 := h.best k' hk' s0 hs0'.2
    rw [hks', gainC_lvl hne, gC_of_le hc, gainC_lvl (by omega),
      gC_of_le (cdiv_lt_of_bluff (by omega) h2k hs0'.1).le] at hb0
    have : ((s0 : ℤ) + 2) * (cdiv m (s0 + 2) : ℤ) = m := by exact_mod_cast e0
    linarith
  have hY : cntK n opt s (cdiv m (s + 2) ≤ ·) = 0 := by
    by_contra hc
    obtain ⟨k', hk', hks', hc'⟩ := exists_of_cntK (show 1 ≤ cntK n opt s (cdiv m (s + 2) ≤ ·) by omega)
    have := hX k' hk' hks'; omega
  have hcall := h.1.call s hs (by unfold lvlC; omega)
  unfold lvlC at hcall
  rw [hY] at hcall
  have hW : cntK n opt s (· + 1 < cdiv m (s + 2)) = 0 := by
    have : 1 ≤ s := (mem_Icc.1 hs).1
    nlinarith
  have hkC := hX k hk hks
  have hk1 : ¬ k + 1 < cdiv m (s + 2) := fun hc => by
    have := cntK_pos (n := n) (opt := opt) (P := (· + 1 < cdiv m (s + 2))) hk hks hc; omega
  have hg := h.gain_nonneg hk
  rw [hks, gainC_lvl hne, gC_of_lt hkC] at hg
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
  have hk0 : k = 0 := by
    have e : (k : ℤ) = cdiv m (s + 2) - 1 := by omega
    rw [e] at hg
    have : ((cdiv m (s + 2) : ℕ) : ℤ) ≤ 1 := by nlinarith
    omega
  subst hk0
  have hC1 : cdiv m (s + 2) = 1 := by omega
  have hb1 := h.best 0 hk 1 hb
  have h32 : 2 ≤ cdiv m (1 + 2) := cdiv3_ge_two h4
  have h32' : 2 ≤ cdiv m 3 := cdiv3_ge_two h4
  rw [hks, gainC_lvl one_ne_zero, gainC_lvl hne, gC_of_lt (by omega), gC_of_lt hkC, hC1] at hb1
  push_cast at hb1; omega

/-- Lemma 6(iv): a card of `R_s` makes `s + 2` divide `m`. -/
lemma dvd_of_inR (h4 : 4 ≤ m) {s k : ℕ} (hs : s ∈ Icc 1 b) (hR : inR b m s k) : (s + 2) ∣ m := by
  by_contra hnd
  have hs' := mem_Icc.1 hs
  have hlev := h.level_le h4
  have h6 : 6 * (2 * k + 1) ≤ (s + 1) * (s + 2) * (2 * k + 1) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have hR1 := hR.1
  have hk : k < n := by omega
  have hmC : m < (s + 2) * cdiv m (s + 2) := lt_mul_cdiv (by omega) hnd
  have hkC : 2 * k + 1 < cdiv m (s + 2) := by
    have h1 : (s + 1) * ((s + 2) * (2 * k + 1)) < (s + 1) * m := by
      calc (s + 1) * ((s + 2) * (2 * k + 1)) = (s + 1) * (s + 2) * (2 * k + 1) := by ring
        _ < 2 * m := hR1
        _ ≤ (s + 1) * m := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_mul_lt_mul_left ((Nat.lt_of_mul_lt_mul_left h1).trans hmC)
  have hgs : 0 < gC (cdiv m (s + 2)) s k := by
    rw [gC_of_lt (by omega)]
    have : (2 * k + 1 : ℤ) < cdiv m (s + 2) := by exact_mod_cast hkC
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs'.1
    nlinarith
  have hbest := h.best k hk s hs'.2
  obtain ⟨o, ho⟩ : ∃ o, opt k = o := ⟨_, rfl⟩
  rw [ho, gainC_lvl (by omega)] at hbest
  have hne : o ≠ 0 := by
    rw [← ho]; exact h.opt_ne_zero hk hs'.2 (by rw [gainC_lvl (by omega)]; exact hgs)
  have hod : (o + 2) ∣ m := h.used_dvd h4 hk ho hne
  have hob : o ≤ b := ho ▸ h.1.le_b k hk
  have hos : o ≠ s := fun e => hnd (e ▸ hod)
  have eo : (o + 2) * cdiv m (o + 2) = m := mul_cdiv_of_dvd (by omega) hod
  rw [gainC_lvl hne] at hbest
  have eoQ : ((o : ℚ) + 2) * (cdiv m (o + 2) : ℚ) = m := by exact_mod_cast eo
  by_cases hko : cdiv m (o + 2) ≤ k
  · rw [gC_of_le hko] at hbest
    have h2k : 2 * k < m := by omega
    have : ((o : ℤ) + 2) * (cdiv m (o + 2) : ℤ) = m := by exact_mod_cast eo
    have : (2 * k : ℤ) < m := by exact_mod_cast h2k
    linarith
  · push_neg at hko
    rw [gC_of_lt hko, gC_of_lt (by omega)] at hbest
    have hbQ : (s : ℚ) * ((cdiv m (s + 2) : ℚ) - 1 - 2 * k) ≤
        o * ((cdiv m (o + 2) : ℚ) - 1 - 2 * k) := by exact_mod_cast hbest
    have hCo : (cdiv m (o + 2) : ℚ) = m / (o + 2) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hmCQ : (m : ℚ) < (s + 2) * cdiv m (s + 2) := by exact_mod_cast hmC
    have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast hs'.1
    have hCs : (m : ℚ) / (s + 2) < cdiv m (s + 2) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have key : (o : ℚ) * (m / (o + 2) - 1 - 2 * k) - s * (m / (s + 2) - 1 - 2 * k) =
        ((o : ℚ) - s) * (2 * m / ((o + 2) * (s + 2)) - (2 * k + 1)) := by
      field_simp; ring
    have hneg : ((o : ℚ) - s) * (2 * m / ((o + 2) * (s + 2)) - (2 * k + 1)) < 0 := by
      rcases Nat.lt_or_gt_of_ne hos with hlt | hgt
      · apply mul_neg_of_neg_of_pos
        · have : (o : ℚ) < s := by exact_mod_cast hlt
          linarith
        · rw [sub_pos, lt_div_iff₀ (by positivity)]
          have h1 : (o + 2) * (s + 2) * (2 * k + 1) ≤ (s + 1) * (s + 2) * (2 * k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          have h2 : (o + 2) * (s + 2) * (2 * k + 1) < 2 * m := lt_of_le_of_lt h1 hR1
          have : (((o + 2) * (s + 2) * (2 * k + 1) : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := by
            exact_mod_cast h2
          push_cast at this; linarith
      · apply mul_neg_of_pos_of_neg
        · have : (s : ℚ) < o := by exact_mod_cast hgt
          linarith
        · rw [sub_neg, div_lt_iff₀ (by positivity)]
          have h1 : (s + 2) * (s + 3) * (2 * k + 1) ≤ (o + 2) * (s + 2) * (2 * k + 1) :=
            Nat.mul_le_mul_right _ (by nlinarith)
          have h2 : 2 * m < (o + 2) * (s + 2) * (2 * k + 1) :=
            lt_of_lt_of_le (hR.2 (by omega)) h1
          have : ((2 * m : ℕ) : ℚ) < (((o + 2) * (s + 2) * (2 * k + 1) : ℕ) : ℚ) := by
            exact_mod_cast h2
          push_cast at this; linarith
    rw [hCo] at hbQ
    have := mul_lt_mul_of_pos_left hCs (show (0 : ℚ) < s by linarith)
    nlinarith

/-- For `m ≥ 4`, the bets that `s + 2` does not divide play no role. -/
lemma restrict (h4 : 4 ≤ m) {b' : ℕ} (hb' : b' ≤ b)
    (hU : ∀ s ∈ Icc 1 b, (s + 2) ∣ m → s ≤ b') : EqData n b' m opt := by
  have sub : ∀ s ∈ Icc 1 b', s ∈ Icc 1 b := fun s hs =>
    mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hb'⟩
  refine ⟨⟨fun k hk => ?_, fun k hk o ho => h.best k hk o (ho.trans hb'),
    fun s hs => h.1.Cle s (sub s hs), fun s hs => h.1.call s (sub s hs),
    fun s hs => h.1.fold s (sub s hs)⟩, ?_⟩
  · by_cases h0 : opt k = 0
    · rw [h0]; exact Nat.zero_le _
    · exact hU _ (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, h.1.le_b k hk⟩)
        (h.used_dvd h4 hk rfl h0)
  · obtain ⟨s0, hs0, hd⟩ := h.2
    exact ⟨s0, mem_Icc.2 ⟨(mem_Icc.1 hs0).1, hU s0 hs0 hd⟩, hd⟩

end EqData

end Newman
