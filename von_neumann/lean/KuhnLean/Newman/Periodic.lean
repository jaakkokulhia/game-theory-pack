import KuhnLean.Newman.Full

/-!
# Newman's poker: the first case of Lemma 7

If `s + 2` divides the level `m` for every bet `s ≤ b` (`b ≥ 2`), the cards below `m/2` are
determined: those of the block `[loL s, eL s)` bet `s` and the others check. Lemma 3 then forces
`(s+2) P_s = s |R_s|` for the number `P_s` of bluffs with the bet `s`, so that
`n = ν + ε` with `ν = m/(2u_b)`, `ε ∈ {0, 1}`, and `N_b ∣ ν` (`periodic`).
-/

namespace Newman

open Finset

variable {n b m : ℕ} {opt : ℕ → ℕ}

lemma cntK_congr' (s : ℕ) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k < n, opt k = s → (P k ↔ Q k)) : cntK n opt s P = cntK n opt s Q := by
  unfold cntK; congr 1; ext k
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hk, h1, h2⟩; exact ⟨hk, h1, (hPQ k hk h1).1 h2⟩
  · rintro ⟨hk, h1, h2⟩; exact ⟨hk, h1, (hPQ k hk h1).2 h2⟩

lemma loL_le_eL (hF : Full b m) (hb : 2 ≤ b) {s : ℕ} (hs : s ∈ Icc 1 b) :
    loL b m s ≤ eL m s := by
  unfold loL
  split_ifs with hsb
  · have hs1 : s + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hsb⟩
    have e1 := eL_mul hF hb hs
    have e2 := eL_mul hF hb hs1
    by_contra hc
    push_neg at hc
    have : (s + 1) * (s + 2) * eL m s < (s + 1 + 1) * (s + 1 + 2) * eL m (s + 1) :=
      calc (s + 1) * (s + 2) * eL m s < (s + 1) * (s + 2) * eL m (s + 1) :=
            Nat.mul_lt_mul_of_pos_left hc (by positivity)
        _ ≤ (s + 1 + 1) * (s + 1 + 2) * eL m (s + 1) :=
            Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · exact Nat.zero_le _

/-- Some `R_s` contains every card below `m/6`. -/
lemma exists_inR (hF : Full b m) (hb : 2 ≤ b) {k : ℕ} (hk : k < eL m 1) :
    ∃ s ∈ Icc 1 b, inR b m s k := by
  set T := (Icc 1 b).filter (fun t => k < eL m t) with hT
  have hne : T.Nonempty := ⟨1, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, hk⟩⟩
  set s := T.max' hne
  have hsT : s ∈ T := max'_mem T hne
  rw [mem_filter] at hsT
  refine ⟨s, hsT.1, (inR_iff hF hb hsT.1).2 ⟨?_, hsT.2⟩⟩
  unfold loL
  split_ifs with hsb
  · by_contra hc
    push_neg at hc
    have : s + 1 ∈ T := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hsb⟩, hc⟩
    have := le_max' T _ this
    omega
  · exact Nat.zero_le _

namespace EqData

variable (h : EqData n b m opt)
include h

lemma opt_of_inR (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {s k : ℕ} (hs : s ∈ Icc 1 b)
    (hR : inR b m s k) : opt k = s := by
  have hlev := h.level_le h4
  have h6 := six_eL hF hb
  have hk : k < n := by
    have := ((inR_iff hF hb hs).1 hR).2
    have := eL_le_six hF hb hs
    omega
  by_contra hne
  have h1 := gainL_lt_of_inR hF hs hR (h.1.le_b k hk) hne
  have h2 : gainL m s k ≤ gainL m (opt k) k := h.best k hk s (mem_Icc.1 hs).2
  linarith

lemma opt_zero (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {k : ℕ} (hk1 : eL m 1 ≤ k)
    (h2k : 2 * k < m) : opt k = 0 := by
  have hlev := h.level_le h4
  have hk : k < n := by omega
  by_contra hne
  have h1 := gainL_neg hF hb (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hne, h.1.le_b k hk⟩) hk1 h2k
  have h2 : 0 ≤ gainL m (opt k) k := h.gain_nonneg hk
  linarith

/-- Below `m/2`, the card `k` bets `s` exactly when it lies in `R_s`. -/
lemma opt_eq_iff (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {s k : ℕ} (hs : s ∈ Icc 1 b)
    (h2k : 2 * k < m) : opt k = s ↔ inR b m s k := by
  refine ⟨fun hks => ?_, h.opt_of_inR h4 hb hF hs⟩
  have hk1 : k < eL m 1 := by
    by_contra hc
    have := h.opt_zero h4 hb hF (by omega) h2k
    have := (mem_Icc.1 hs).1
    omega
  obtain ⟨s', hs', hR'⟩ := exists_inR hF hb hk1
  have := h.opt_of_inR h4 hb hF hs' hR'
  rw [hks] at this; rw [this]; exact hR'

/-- The cards below the threshold of the bet `s` that bet `s` form the block `[loL s, eL s)`. -/
lemma cnt_low (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b)
    {P : ℕ → Prop} [DecidablePred P] (hP1 : ∀ k, P k → k < cdiv m (s + 2))
    (hP2 : ∀ k, k + 1 < cdiv m (s + 2) → P k) :
    cntK n opt s P = eL m s - loL b m s := by
  have hlev := h.level_le h4
  have h6 := six_eL hF hb
  have h3 := three_cdiv_le hF hs
  have he := eL_add_one_le hF hb (by omega) hs
  have he1 := eL_le_six hF hb hs
  unfold cntK
  rw [← Nat.card_Ico]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hk, hks, hPk⟩
    have := hP1 k hPk
    exact (inR_iff hF hb hs).1 ((h.opt_eq_iff h4 hb hF hs (by omega)).1 hks)
  · rintro ⟨hk1, hk2⟩
    refine ⟨by omega, (h.opt_eq_iff h4 hb hF hs (by omega)).2 ((inR_iff hF hb hs).2 ⟨hk1, hk2⟩),
      hP2 k (by omega)⟩

/-- The cards at or above the threshold of the bet `s` that bet `s` are its bluffs. -/
lemma cnt_high (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b)
    {P : ℕ → Prop} [DecidablePred P] (hP1 : ∀ k, P k → cdiv m (s + 2) ≤ k)
    (hP2 : ∀ k, m ≤ 2 * k → P k) :
    cntK n opt s P = cntK n opt s (m ≤ 2 * ·) := by
  have h3 := three_cdiv_le hF hs
  have he := eL_add_one_le hF hb (by omega) hs
  refine cntK_congr' s fun k hk hks => ⟨fun hPk => ?_, hP2 k⟩
  have := hP1 k hPk
  by_contra hc
  push_neg at hc
  have := ((inR_iff hF hb hs).1 ((h.opt_eq_iff h4 hb hF hs hc).1 hks)).2
  omega

/-- Lemma 3 forces `(s+2) P_s = s |R_s|`. -/
lemma bluff_count (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (s + 2) * cntK n opt s (m ≤ 2 * ·) = s * (eL m s - loL b m s) := by
  have hlev := h.level_le h4
  have h3 := three_cdiv_le hF hs
  have hC1 : 1 ≤ cdiv m (s + 2) := one_le_cdiv (by omega) (by omega)
  have hcall : s * cntK n opt s (· + 1 < cdiv m (s + 2)) ≤
      (s + 2) * cntK n opt s (cdiv m (s + 2) ≤ ·) := h.1.call s hs hC1
  have hfold : (s + 2) * cntK n opt s (cdiv m (s + 2) < ·) ≤
      s * cntK n opt s (· < cdiv m (s + 2)) := h.1.fold s hs (show cdiv m (s + 2) < n by omega)
  rw [h.cnt_low h4 hb hF hs (fun k hk => by omega) (fun k hk => by omega),
    h.cnt_high h4 hb hF hs (fun k hk => hk) (fun k hk => by omega)] at hcall
  rw [h.cnt_low h4 hb hF hs (fun k hk => hk) (fun k hk => by omega),
    h.cnt_high h4 hb hF hs (fun k hk => hk.le) (fun k hk => by omega)] at hfold
  omega

/-- The cards at or above `m/2`: all bet except possibly the card `m/2`. -/
lemma total_bluffs (h4 : 4 ≤ m) (hm2 : m % 2 = 0) :
    ∃ ε ≤ 1, ∑ s ∈ Icc 1 b, cntK n opt s (m ≤ 2 * ·) + ε = n - m / 2 := by
  set A := (range n).filter (fun k => m ≤ 2 * k) with hA
  have hAc : A.card = n - m / 2 := by
    have : A = Ico ((m + 1) / 2) n := by ext k; simp [hA]; omega
    rw [this, Nat.card_Ico]; omega
  refine ⟨(A.filter (fun k => opt k = 0)).card, ?_, ?_⟩
  · refine (card_le_card (t := {m / 2}) fun k hk => ?_).trans (card_singleton _).le
    simp only [hA, mem_filter, mem_range] at hk
    rw [mem_singleton]
    by_contra hc
    exact h.bluff_ne h4 hk.1.1 (by omega) hk.2
  · rw [← hAc, ← card_filter_add_card_filter_not (s := A) (p := fun k => opt k ≠ 0)]
    congr 1
    · rw [card_eq_sum_card_fiberwise (f := opt) (t := Icc 1 b)]
      · refine sum_congr rfl fun s hs => ?_
        unfold cntK
        congr 1; ext k
        simp only [hA, mem_filter, mem_range]
        have := (mem_Icc.1 hs).1
        constructor
        · rintro ⟨hk, h3, h2⟩; exact ⟨⟨⟨hk, h2⟩, by omega⟩, h3⟩
        · rintro ⟨⟨⟨hk, h2⟩, -⟩, h3⟩; exact ⟨hk, h3, h2⟩
      · intro k hk
        simp only [hA, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hk
        exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk.2, h.1.le_b k hk.1.1⟩
    · congr 1; ext k; simp

end EqData

lemma sum_blocks (hF : Full b m) (hb : 2 ≤ b) :
    ∑ s ∈ Icc 1 b, (s : ℚ) * ((eL m s : ℚ) - loL b m s) / (s + 2) = m * Kb b / 2 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hI : Ico 1 (b' + 1) = Icc 1 b' := by ext; simp
  rw [sum_Icc_succ_top (by omega), Kb, hI, mul_add, mul_sum, add_div, sum_div]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    have hs' := mem_Icc.1 hs
    have hsI : s ∈ Icc 1 (b' + 1) := mem_Icc.2 ⟨hs'.1, by omega⟩
    have hs1 : s + 1 ∈ Icc 1 (b' + 1) := mem_Icc.2 ⟨by omega, by omega⟩
    unfold loL
    rw [ite_T (by omega), eL_Q hF hb hsI, eL_Q hF hb hs1]
    push_cast
    field_simp
    ring
  · unfold loL
    rw [ite_F (by omega), eL_Q hF hb (mem_Icc.2 ⟨by omega, le_rfl⟩)]
    push_cast
    field_simp
    ring

/-- The first case of Lemma 7: `n = ν + ε` with `ε ≤ 1`, `ν > 0` and `N_b ∣ ν`. -/
theorem EqData.periodic (h : EqData n b m opt) (h4 : 4 ≤ m) (hb : 2 ≤ b) (hF : Full b m) :
    ∃ ν ε, n = ν + ε ∧ ε ≤ 1 ∧ Nb b ∣ ν ∧ 0 < ν := by
  have hlev := h.level_le h4
  have h6 := six_eL hF hb
  obtain ⟨ε, hε, htot⟩ := h.total_bluffs h4 (by omega)
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → ℕ, P = fun s => cntK n opt s (m ≤ 2 * ·) := ⟨_, rfl⟩
  have htot' : ∑ s ∈ Icc 1 b, P s + ε = n - m / 2 := by rw [hPdef]; exact htot
  have hP : ∀ s ∈ Icc 1 b, (s : ℚ) * ((eL m s : ℚ) - loL b m s) / (s + 2) = P s := by
    intro s hs
    have e := h.bluff_count h4 hb hF hs
    have hle := loL_le_eL hF hb hs
    have : ((s + 2) * P s : ℕ) = ((s * (eL m s - loL b m s) : ℕ) : ℚ) := by
      rw [hPdef]; dsimp only; rw [e]
    push_cast [Nat.cast_sub hle] at this
    rw [div_eq_iff (by positivity)]; linarith
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = n - ε := ⟨_, rfl⟩
  have hνsum : (ν : ℚ) = m / 2 + ∑ s ∈ Icc 1 b, (P s : ℚ) := by
    have e1 : ν = m / 2 + ∑ s ∈ Icc 1 b, P s := by omega
    have e2 : ((m / 2 : ℕ) : ℚ) = m / 2 := by
      rw [Nat.cast_div (by omega) (by norm_num)]; norm_num
    rw [e1]; push_cast; rw [e2]
  have hν : (ν : ℚ) * u b = m / 2 := by
    rw [hνsum, ← sum_congr rfl hP, sum_blocks hF hb]
    have := one_add_Kb (show 1 ≤ b by omega)
    have hu := u_mul_uInv b
    rw [← this] at hu
    linear_combination (m / 2 : ℚ) * hu
  have hint := blockNums_int hF hb hν fun s hs => ⟨P s, by rw [hP s hs]; norm_cast⟩
  refine ⟨ν, ε, by omega, hε, (Nb_dvd_iff b ν).2 hint, by omega⟩

end Newman
