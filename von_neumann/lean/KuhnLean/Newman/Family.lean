import KuhnLean.Newman.Periodic

/-!
# Newman's poker: the equilibria of Theorem 5(b)

Let `N_b ∣ ν`, `ν > 0`, and `n = ν` or `n = ν + 1`. At the level `m = 2u_bν` (`famM`):

* the second player calls the bet `s` with her `m/(s+2) = ν(1 - t_s)` highest cards;
* the first player bets `s` with the cards of the block `[loL s, eL s)` (`ν w_s` cards; the blocks
  follow each other upwards for `s = 1, …, b` and together are his `ν(1 - c)` highest cards),
  bluffs with his `ν a` lowest cards, `ν β_s` of them with the bet `s` in any arrangement `bl`,
  and checks with the others.

`family_equilibrium`: these strategies form an equilibrium, and the payoff summed over the deals
is `n(n-1) V_b` with `V_b = a = 1 - u_b`.
-/

namespace Newman

open Finset

variable {n b ν : ℕ}

/-- The level `m = 2u_bν`. -/
noncomputable def famM (b ν : ℕ) : ℕ := ⌊2 * (ν : ℚ) * u b⌋₊

/-- The bet for value of the card `k` at the level `m`: `s` on the block `[loL s, eL s)`,
otherwise `0`. -/
def valBet (b m k : ℕ) : ℕ := ∑ s ∈ Icc 1 b, if loL b m s ≤ k ∧ k < eL m s then s else 0

/-- The first player's strategy of Theorem 5(b), with the bluffs arranged by `bl`: the cards with
`k ≥ n - νa` bluff. -/
noncomputable def famOpt (b ν n : ℕ) (bl : ℕ → ℕ) (k : ℕ) : ℕ :=
  if n - (ν - famM b ν / 2) ≤ k then bl k else valBet b (famM b ν) k

lemma aC_mem (b : ℕ) : aC b ∈ blockNums b := by simp [blockNums]

lemma tC_mem {s : ℕ} (hs : s ∈ Icc 1 b) : tC b s ∈ blockNums b := by
  have hs' := mem_Icc.1 hs
  simp only [blockNums, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨s - 1, by omega, by rw [show s - 1 + 1 = s by omega]⟩))

lemma βC_mem {s : ℕ} (hs : s ∈ Icc 1 b) : βC b s ∈ blockNums b := by
  have hs' := mem_Icc.1 hs
  simp only [blockNums, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨s - 1, by omega, by rw [show s - 1 + 1 = s by omega]⟩

lemma u_pos (b : ℕ) : 0 < u b := by unfold u; exact div_pos one_pos (uInv_pos b)

lemma u_le_one (b : ℕ) : u b ≤ 1 := by
  unfold u; rw [div_le_one (uInv_pos b)]; exact one_le_uInv b

/-- The level `famM b ν` is `2u_bν`, and every `s + 2` divides it. -/
lemma famM_spec (hν : Nb b ∣ ν) (hν0 : 0 < ν) :
    (famM b ν : ℚ) = 2 * ν * u b ∧ Full b (famM b ν) ∧ 0 < famM b ν := by
  have hint := (Nb_dvd_iff b ν).1 hν
  obtain ⟨z, hz⟩ := hint _ (aC_mem b)
  unfold aC at hz
  have hu := u_pos b
  have hνu : (ν : ℚ) * u b = ν - z := by linarith
  have hw : (0 : ℚ) < ν - z := by rw [← hνu]; positivity
  have hw' : 0 < (ν : ℤ) - z := by exact_mod_cast hw
  have hcast : 2 * (ν : ℚ) * u b = ((2 * ((ν : ℤ) - z).toNat : ℕ) : ℚ) := by
    have e : ((((ν : ℤ) - z).toNat : ℕ) : ℚ) = (((ν : ℤ) - z : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hw'.le
    push_cast at e ⊢; rw [e]; linarith
  have hm : famM b ν = 2 * ((ν : ℤ) - z).toNat := by
    unfold famM; rw [hcast, Nat.floor_natCast]
  have hmQ : (famM b ν : ℚ) = 2 * ν * u b := by rw [hcast, hm]
  refine ⟨hmQ, fun s hs => ?_, ?_⟩
  · obtain ⟨zs, hzs⟩ := hint _ (tC_mem hs)
    unfold tC at hzs
    have : (famM b ν : ℚ) = (s + 2) * (ν - zs) := by
      rw [hmQ]; field_simp at hzs ⊢; linarith
    have : (famM b ν : ℤ) = (s + 2) * (ν - zs) := by exact_mod_cast this
    exact Int.natCast_dvd_natCast.1 ⟨_, by push_cast; exact this⟩
  · rw [hm]; omega

/-! ### The bet for value -/

lemma valBet_eq {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) {s k : ℕ} (hs : s ∈ Icc 1 b)
    (hk : loL b m s ≤ k ∧ k < eL m s) : valBet b m k = s := by
  unfold valBet
  rw [sum_eq_single s]
  · rw [ite_T hk]
  · intro s' hs' hne
    rw [ite_F]
    intro hk'
    have h1 := gainL_lt_of_inR hF hs ((inR_iff hF hb hs).2 hk) (mem_Icc.1 hs').2 hne
    have h2 := gainL_lt_of_inR hF hs' ((inR_iff hF hb hs').2 hk') (mem_Icc.1 hs).2 (Ne.symm hne)
    linarith
  · intro h; exact absurd hs h

lemma valBet_zero {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) {k : ℕ} (hk : eL m 1 ≤ k) :
    valBet b m k = 0 := by
  unfold valBet
  refine sum_eq_zero fun s hs => ?_
  rw [ite_F]
  have := eL_le_six hF hb hs
  omega

lemma valBet_eq_iff {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) {s k : ℕ} (hs : s ∈ Icc 1 b) :
    valBet b m k = s ↔ loL b m s ≤ k ∧ k < eL m s := by
  refine ⟨fun h => ?_, valBet_eq hF hb hs⟩
  by_cases hk : k < eL m 1
  · obtain ⟨s', hs', hR⟩ := exists_inR hF hb hk
    have e := valBet_eq hF hb hs' ((inR_iff hF hb hs').1 hR)
    rw [h] at e; subst e
    exact (inR_iff hF hb hs).1 hR
  · rw [valBet_zero hF hb (by omega)] at h
    have := (mem_Icc.1 hs).1; omega

lemma valBet_le {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) (k : ℕ) : valBet b m k ≤ b := by
  by_cases hk : k < eL m 1
  · obtain ⟨s', hs', hR⟩ := exists_inR hF hb hk
    rw [valBet_eq hF hb hs' ((inR_iff hF hb hs').1 hR)]; exact (mem_Icc.1 hs').2
  · rw [valBet_zero hF hb (by omega)]; exact Nat.zero_le _

/-- The gain of the value bets below `m/2`. -/
lemma gain_valBet {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) (k : ℕ) :
    gainL m (valBet b m k) k = ∑ s ∈ Icc 1 b,
      if loL b m s ≤ k ∧ k < eL m s then (s : ℤ) * (cdiv m (s + 2) - 1 - 2 * k) else 0 := by
  by_cases hk : k < eL m 1
  · obtain ⟨s', hs', hR⟩ := exists_inR hF hb hk
    have hblk := (inR_iff hF hb hs').1 hR
    rw [valBet_eq hF hb hs' hblk, sum_eq_single s']
    · rw [ite_T hblk]
      unfold gainL
      rw [ite_F (by have := (mem_Icc.1 hs').1; omega),
        gC_of_lt (by have := (gainL_pos_of_inR hF hs' hR).2; omega)]
    · intro s hs hne
      rw [ite_F]
      intro hk'
      exact hne ((valBet_eq hF hb hs hk').symm.trans (valBet_eq hF hb hs' hblk))
    · intro h; exact absurd hs' h
  · rw [valBet_zero hF hb (by omega)]
    simp only [gainL, ite_true]
    refine (sum_eq_zero fun s hs => ?_).symm
    rw [ite_F]
    have := eL_le_six hF hb hs
    omega

/-! ### Arrangements of the bluffs -/

/-- The bluffs can be arranged with any prescribed numbers of each bet. -/
lemma exists_arrangement (P : ℕ → ℕ) (lo : ℕ) (t : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ k ∈ Ico lo (lo + ∑ s ∈ t, P s), f k ∈ t) ∧
      ∀ s ∈ t, ((Ico lo (lo + ∑ s ∈ t, P s)).filter (f · = s)).card = P s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a t ha ih =>
    obtain ⟨f, hf1, hf2⟩ := ih
    set T := lo + ∑ s ∈ t, P s with hT
    refine ⟨fun k => if k < T then f k else a, ?_, ?_⟩
    · intro k hk
      rw [sum_insert ha] at hk
      simp only [mem_Ico] at hk
      show (if k < T then f k else a) ∈ insert a t
      split_ifs with h
      · exact mem_insert_of_mem (hf1 k (mem_Ico.2 ⟨hk.1, h⟩))
      · exact mem_insert_self a t
    · intro s hs
      rw [sum_insert ha]
      rcases mem_insert.1 hs with rfl | hs'
      · have : (Ico lo (lo + (P s + ∑ s ∈ t, P s))).filter
            (fun k => (if k < T then f k else s) = s) = Ico T (T + P s) := by
          ext k
          simp only [mem_filter, mem_Ico]
          constructor
          · rintro ⟨hk, h⟩
            split_ifs at h with hkT
            · exact absurd (h ▸ hf1 k (mem_Ico.2 ⟨hk.1, hkT⟩)) ha
            · omega
          · rintro hk
            refine ⟨by omega, ?_⟩
            rw [ite_F (by omega)]
        rw [this, Nat.card_Ico]; omega
      · rw [← hf2 s hs']
        congr 1
        ext k
        simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨hk, h⟩
          split_ifs at h with hkT
          · exact ⟨⟨hk.1, hkT⟩, h⟩
          · exact absurd (h ▸ hs') ha
        · rintro ⟨hk, h⟩
          exact ⟨⟨hk.1, by omega⟩, by rw [ite_T hk.2]; exact h⟩

/-! ### The numbers of the strategies -/

/-- With `N_b ∣ ν`, each `ν β_s` is a whole number `P s`, and they add up to `ν a = ν - m/2`. -/
lemma fam_counts (hb : 2 ≤ b) (hν : Nb b ∣ ν) (hν0 : 0 < ν) :
    ∃ P : ℕ → ℕ, (∀ s ∈ Icc 1 b, (P s : ℚ) = ν * βC b s) ∧
      ∑ s ∈ Icc 1 b, P s = ν - famM b ν / 2 := by
  obtain ⟨hmQ, hF, hm0⟩ := famM_spec hν hν0
  set m := famM b ν with hmdef
  have h6 := six_eL hF hb
  have hνu : (ν : ℚ) * u b = m / 2 := by rw [hmQ]; ring
  have hP : ∀ s ∈ Icc 1 b, (s : ℚ) * ((eL m s : ℚ) - loL b m s) / (s + 2) = ν * βC b s := by
    intro s hs
    unfold βC
    have : (ν : ℚ) * ((s : ℚ) * wC b s / (s + 2)) = s * (ν * wC b s) / (s + 2) := by ring
    rw [this, nu_wC hF hb hνu hs]
  have hνsum : (ν : ℚ) = m / 2 + ∑ s ∈ Icc 1 b, (ν : ℚ) * βC b s := by
    rw [← sum_congr rfl hP, sum_blocks hF hb]
    have := one_add_Kb (show 1 ≤ b by omega)
    have hu := u_mul_uInv b
    rw [← this] at hu
    have : (ν : ℚ) = ν * (u b * (1 + Kb b)) := by rw [hu, mul_one]
    rw [this]; linear_combination (1 + Kb b) * hνu
  have hnn : ∀ s ∈ Icc 1 b, 0 ≤ (ν : ℚ) * βC b s := fun s hs => by
    rw [← hP s hs]
    refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    have := loL_le_eL hF hb hs
    rw [sub_nonneg]; exact_mod_cast this
  have hint := (Nb_dvd_iff b ν).1 hν
  have hz : ∀ s ∈ Icc 1 b, ∃ p : ℕ, (p : ℚ) = ν * βC b s := fun s hs => by
    obtain ⟨z, hz⟩ := hint _ (βC_mem hs)
    have hz0 : 0 ≤ z := by
      have : (0 : ℚ) ≤ z := by rw [← hz, mul_comm]; exact hnn s hs
      exact_mod_cast this
    refine ⟨z.toNat, ?_⟩
    have : ((z.toNat : ℕ) : ℚ) = ((z : ℤ) : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz0
    rw [this, ← hz, mul_comm]
  classical
  refine ⟨fun s => if h : s ∈ Icc 1 b then Classical.choose (hz s h) else 0, fun s hs => ?_, ?_⟩
  · simp only [dif_pos hs]; exact Classical.choose_spec (hz s hs)
  · have hM2Q : (((m / 2 : ℕ)) : ℚ) = m / 2 := by
      rw [Nat.cast_div (by omega) (by norm_num)]; norm_num
    have hsum : ((∑ s ∈ Icc 1 b, (if h : s ∈ Icc 1 b then Classical.choose (hz s h) else 0) : ℕ) : ℚ)
        = ∑ s ∈ Icc 1 b, (ν : ℚ) * βC b s := by
      push_cast
      refine sum_congr rfl fun s hs => ?_
      rw [dif_pos hs]; exact Classical.choose_spec (hz s hs)
    have hle : m / 2 ≤ ν := by
      have : ((m / 2 : ℕ) : ℚ) ≤ ν := by
        rw [hM2Q]; linarith [sum_nonneg hnn]
      exact_mod_cast this
    have : ((∑ s ∈ Icc 1 b, (if h : s ∈ Icc 1 b then Classical.choose (hz s h) else 0) : ℕ) : ℚ)
        = ((ν - m / 2 : ℕ) : ℚ) := by
      rw [hsum, Nat.cast_sub hle, hM2Q]; linarith
    exact_mod_cast this

/-- The second player calls the bet `s` with her `ν(1 - t_s)` highest cards. -/
lemma fam_calls (hν : Nb b ∣ ν) (hν0 : 0 < ν) {s : ℕ} (hs : s ∈ Icc 1 b) :
    (lvlC (famM b ν) s : ℚ) = ν * (1 - tC b s) := by
  obtain ⟨hmQ, hF, -⟩ := famM_spec hν hν0
  unfold lvlC tC
  rw [cdiv_Q hF hs, hmQ]; ring

/-- The first player bets for value with his `ν(1 - c)` highest cards. -/
lemma fam_value_cards (hb : 2 ≤ b) (hν : Nb b ∣ ν) (hν0 : 0 < ν) :
    (eL (famM b ν) 1 : ℚ) = ν * (1 - cC b) := by
  obtain ⟨hmQ, hF, -⟩ := famM_spec hν hν0
  rw [eL_Q hF hb (mem_Icc.2 ⟨le_rfl, by omega⟩), hmQ]
  unfold cC; push_cast; ring

/-- The block of the bet `s` has `ν w_s` cards. -/
lemma fam_block (hb : 2 ≤ b) (hν : Nb b ∣ ν) (hν0 : 0 < ν) {s : ℕ} (hs : s ∈ Icc 1 b) :
    ((eL (famM b ν) s - loL b (famM b ν) s : ℕ) : ℚ) = ν * wC b s := by
  obtain ⟨hmQ, hF, -⟩ := famM_spec hν hν0
  rw [Nat.cast_sub (loL_le_eL hF hb hs), nu_wC hF hb (by rw [hmQ]; ring) hs]

/-- The first player bluffs with his `ν a` lowest cards. -/
lemma fam_bluff_cards (hb : 2 ≤ b) (hν : Nb b ∣ ν) (hν0 : 0 < ν) :
    ((ν - famM b ν / 2 : ℕ) : ℚ) = ν * aC b := by
  obtain ⟨P, hP, hsum⟩ := fam_counts hb hν hν0
  obtain ⟨hmQ, hF, hm0⟩ := famM_spec hν hν0
  have h6 := six_eL hF hb
  have hM2Q : (((famM b ν / 2 : ℕ)) : ℚ) = famM b ν / 2 := by
    rw [Nat.cast_div (by omega) (by norm_num)]; norm_num
  have hle : famM b ν / 2 ≤ ν := by
    have hu1 := u_le_one b
    have : ((famM b ν / 2 : ℕ) : ℚ) ≤ ν := by
      rw [hM2Q, hmQ]; have : (0 : ℚ) ≤ ν := by positivity
      nlinarith
    exact_mod_cast this
  rw [Nat.cast_sub hle, hM2Q, hmQ]; unfold aC; ring

/-! ### The equilibrium -/

lemma sum_range_cast (e : ℕ) : ∑ k ∈ range e, (k : ℚ) = e * (e - 1) / 2 := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_Ico_lin (lo e : ℕ) (A : ℚ) (h : lo ≤ e) :
    ∑ k ∈ Ico lo e, (A - 2 * k) = (e - lo : ℕ) * (A - lo - e + 1) := by
  rw [sum_Ico_eq_sum_range]
  rw [sum_sub_distrib, sum_const, card_range, ← mul_sum]
  simp only [Nat.cast_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_cast]
  push_cast [Nat.cast_sub h]
  ring

/-- `J_b`, the coefficient of `m²/4` in the value terms (Lemma 8). -/
def Jb (b : ℕ) : ℚ :=
  ∑ s ∈ Ico 1 b, 8 * (s : ℚ) * (s ^ 2 + 2 * s - 1) / ((s + 1) ^ 2 * (s + 2) ^ 2 * (s + 3) ^ 2) +
    4 * (b : ℚ) ^ 2 / ((b + 1) ^ 2 * (b + 2) ^ 2)

lemma Jb_eq_Kb {b : ℕ} (hb : 1 ≤ b) : Jb b = Kb b := by
  induction b, hb using Nat.le_induction with
  | base => simp [Jb, Kb]; norm_num
  | succ b hb ih =>
    unfold Jb Kb at *
    rw [sum_Ico_succ_top hb, sum_Ico_succ_top hb]
    push_cast at *
    have e1 : 8 * (b : ℚ) * (b ^ 2 + 2 * b - 1) / ((b + 1) ^ 2 * (b + 2) ^ 2 * (b + 3) ^ 2) +
        4 * ((b : ℚ) + 1) ^ 2 / ((b + 1 + 1) ^ 2 * (b + 1 + 2) ^ 2) -
        4 * (b : ℚ) ^ 2 / ((b + 1) ^ 2 * (b + 2) ^ 2) =
        4 / (((b : ℚ) + 2) ^ 2 * ((b : ℚ) + 3) ^ 2) := by
      field_simp; ring
    have e2 : 4 * (b : ℚ) / ((b + 1) * (b + 2) ^ 2 * (b + 3)) +
        2 * ((b : ℚ) + 1) / ((b + 1 + 1) * (b + 1 + 2) ^ 2) -
        2 * (b : ℚ) / ((b + 1) * (b + 2) ^ 2) =
        4 / (((b : ℚ) + 2) ^ 2 * ((b : ℚ) + 3) ^ 2) := by
      field_simp; ring
    linarith

/-- Lemma 8: the value terms add up to `m² K_b / 4`. -/
lemma sum_value_terms {m : ℕ} (hF : Full b m) (hb : 2 ≤ b) :
    ∑ s ∈ Icc 1 b, (s : ℚ) * ((eL m s - loL b m s : ℕ) : ℚ) * (s * eL m s - loL b m s) =
      (m : ℚ) ^ 2 * Kb b / 4 := by
  rw [← Jb_eq_Kb (by omega)]
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hI : Ico 1 (b' + 1) = Icc 1 b' := by ext; simp
  rw [sum_Icc_succ_top (by omega), Jb, hI, mul_add, mul_sum, add_div, sum_div]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    have hs' := mem_Icc.1 hs
    have hsI : s ∈ Icc 1 (b' + 1) := mem_Icc.2 ⟨hs'.1, by omega⟩
    have hs1 : s + 1 ∈ Icc 1 (b' + 1) := mem_Icc.2 ⟨by omega, by omega⟩
    rw [Nat.cast_sub (loL_le_eL hF hb hsI)]
    unfold loL
    rw [ite_T (by omega), eL_Q hF hb hsI, eL_Q hF hb hs1]
    push_cast
    field_simp
    ring
  · have hbI : b' + 1 ∈ Icc 1 (b' + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
    rw [Nat.cast_sub (loL_le_eL hF hb hbI)]
    unfold loL
    rw [ite_F (by omega), eL_Q hF hb hbI]
    push_cast
    field_simp
    ring

lemma sum_flip_range (F : ℕ → ℚ) : ∑ c ∈ Icc 1 n, F (n - c) = ∑ k ∈ range n, F k := by
  apply sum_nbij' (fun c => n - c) (fun k => n - k)
  · intro c hc; rw [mem_Icc] at hc; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
  · intro c hc; rw [mem_Icc] at hc; omega
  · intro k hk; rw [mem_range] at hk; omega
  · intro c _; rfl

/-- Theorem 5(b). -/
theorem family_equilibrium (hb : 2 ≤ b) (hν : Nb b ∣ ν) (hν0 : 0 < ν) (hn : n = ν ∨ n = ν + 1)
    (bl : ℕ → ℕ)
    (hbl1 : ∀ k, n - (ν - famM b ν / 2) ≤ k → k < n → bl k ∈ Icc 1 b)
    (hbl2 : ∀ s ∈ Icc 1 b,
      ((((Ico (n - (ν - famM b ν / 2)) n).filter (bl · = s)).card : ℕ) : ℚ) = ν * βC b s) :
    IsEquilibrium n b (stratK n (famOpt b ν n bl)) (thr n (lvlC (famM b ν))) ∧
      payoff n b (stratK n (famOpt b ν n bl)) (thr n (lvlC (famM b ν))) =
        (n : ℚ) * (n - 1) * aC b := by
  obtain ⟨hmQ, hF, hm0⟩ := famM_spec hν hν0
  set m := famM b ν with hmdef
  set opt := famOpt b ν n bl with hoptdef
  have h6 := six_eL hF hb
  have hm2 : m % 2 = 0 := by omega
  have hνu : (ν : ℚ) * u b = m / 2 := by rw [hmQ]; ring
  -- the numbers of bluffs
  have hP : ∀ s ∈ Icc 1 b, (s : ℚ) * ((eL m s : ℚ) - loL b m s) / (s + 2) = ν * βC b s := by
    intro s hs
    unfold βC
    have : (ν : ℚ) * ((s : ℚ) * wC b s / (s + 2)) = s * (ν * wC b s) / (s + 2) := by ring
    rw [this, nu_wC hF hb hνu hs]
  have hνsum : (ν : ℚ) = m / 2 + ∑ s ∈ Icc 1 b, (ν : ℚ) * βC b s := by
    rw [← sum_congr rfl hP, sum_blocks hF hb]
    have := one_add_Kb (show 1 ≤ b by omega)
    have hu := u_mul_uInv b
    rw [← this] at hu
    have : (ν : ℚ) = ν * (u b * (1 + Kb b)) := by rw [hu, mul_one]
    rw [this]; linear_combination (1 + Kb b) * hνu
  set M2 := m / 2 with hM2
  have hM2Q : ((M2 : ℕ) : ℚ) = m / 2 := by
    rw [hM2, Nat.cast_div (by omega) (by norm_num)]; norm_num
  have hνM : M2 ≤ ν := by
    have : (0 : ℚ) ≤ ∑ s ∈ Icc 1 b, (ν : ℚ) * βC b s := by
      rw [← sum_congr rfl hP]
      refine sum_nonneg fun s hs => div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
      have := loL_le_eL hF hb hs
      rw [sub_nonneg]; exact_mod_cast this
    have : (M2 : ℚ) ≤ ν := by rw [hM2Q]; linarith
    exact_mod_cast this
  set M' := n - (ν - M2) with hM'
  have hM'1 : M2 ≤ M' := by omega
  have hM'2 : M' ≤ M2 + 1 := by omega
  have hoptlo : ∀ k, k < M' → opt k = valBet b m k := fun k hk => by
    simp only [hoptdef, famOpt]; rw [ite_F (by rw [← hmdef, ← hM2]; omega)]
  have hopthi : ∀ k, M' ≤ k → opt k = bl k := fun k hk => by
    simp only [hoptdef, famOpt]; rw [ite_T (by rw [← hmdef, ← hM2]; omega)]
  have hbl1' := hbl1
  have hbl2' := hbl2
  -- the counts of Lemma 3
  have hFib : ∀ s ∈ Icc 1 b,
      (s + 2) * ((Ico M' n).filter (bl · = s)).card = s * (eL m s - loL b m s) := by
    intro s hs
    have h1 := hbl2' s hs
    have h2 := hP s hs
    have hle := loL_le_eL hF hb hs
    have : (((s + 2) * ((Ico M' n).filter (bl · = s)).card : ℕ) : ℚ) =
        ((s * (eL m s - loL b m s) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hle]
      rw [h1, ← h2]; field_simp
    exact_mod_cast this
  have low : ∀ s ∈ Icc 1 b, ∀ (P : ℕ → Prop) [DecidablePred P],
      (∀ k, P k → k < cdiv m (s + 2)) → (∀ k, k + 1 < cdiv m (s + 2) → P k) →
        cntK n opt s P = eL m s - loL b m s := by
    intro s hs P _ hP1 hP2
    have h3 := three_cdiv_le hF hs
    have he := eL_add_one_le hF hb hm0 hs
    unfold cntK
    rw [← Nat.card_Ico]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hk, hks, hPk⟩
      have := hP1 k hPk
      rw [hoptlo k (by omega)] at hks
      exact (valBet_eq_iff hF hb hs).1 hks
    · rintro hk
      refine ⟨by omega, ?_, hP2 k (by omega)⟩
      rw [hoptlo k (by omega)]
      exact (valBet_eq_iff hF hb hs).2 hk
  have high : ∀ s ∈ Icc 1 b, ∀ (P : ℕ → Prop) [DecidablePred P],
      (∀ k, P k → cdiv m (s + 2) ≤ k) → (∀ k, M' ≤ k → P k) →
        cntK n opt s P = ((Ico M' n).filter (bl · = s)).card := by
    intro s hs P _ hP1 hP2
    have h3 := three_cdiv_le hF hs
    have he := eL_add_one_le hF hb hm0 hs
    unfold cntK
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hk, hks, hPk⟩
      have := hP1 k hPk
      by_cases hkM : M' ≤ k
      · rw [hopthi k hkM] at hks; exact ⟨⟨hkM, hk⟩, hks⟩
      · rw [hoptlo k (by omega)] at hks
        have := ((valBet_eq_iff hF hb hs).1 hks).2
        omega
    · rintro ⟨⟨hk1, hk2⟩, hks⟩
      exact ⟨hk2, by rw [hopthi k hk1]; exact hks, hP2 k hk1⟩
  -- Lemma 3 holds
  have hR : ReplyData n b (lvlC m) opt := by
    refine ⟨fun k hk => ?_, fun k hk o ho => ?_, fun s hs => ?_, fun s hs hC1 => ?_,
      fun s hs hCn => ?_⟩
    · by_cases hkM : M' ≤ k
      · rw [hopthi k hkM]; exact (mem_Icc.1 (hbl1' k hkM hk)).2
      · rw [hoptlo k (by omega)]; exact valBet_le hF hb k
    · show gainL m o k ≤ gainL m (opt k) k
      by_cases hkM : M' ≤ k
      · rw [hopthi k hkM]
        have hs := hbl1' k hkM hk
        by_cases h2k : m < 2 * k
        · rw [gainL_bluff (mem_Icc.1 hs).1 (hF _ hs) (by omega) h2k]
          exact gainL_le_bluff (by omega) h2k
        · rw [gainL_half hF hs (by omega)]
          by_cases ho0 : o = 0
          · subst ho0; simp [gainL]
          · rw [gainL_half hF (mem_Icc.2 ⟨by omega, ho⟩) (by omega)]
      · rw [hoptlo k (by omega)]
        by_cases hk1 : k < eL m 1
        · obtain ⟨s', hs', hR'⟩ := exists_inR hF hb hk1
          rw [valBet_eq hF hb hs' ((inR_iff hF hb hs').1 hR')]
          by_cases hos : o = s'
          · rw [hos]
          · exact (gainL_lt_of_inR hF hs' hR' ho hos).le
        · rw [valBet_zero hF hb (by omega)]
          by_cases ho0 : o = 0
          · subst ho0; exact le_rfl
          have hoI : o ∈ Icc 1 b := mem_Icc.2 ⟨by omega, ho⟩
          by_cases h2k : 2 * k < m
          · exact (gainL_neg hF hb hoI (by omega) h2k).le.trans (by simp [gainL])
          · rw [gainL_half hF hoI (by omega)]; simp [gainL]
    · have := three_cdiv_le hF hs
      show cdiv m (s + 2) ≤ n
      omega
    · -- the lowest calling card
      have h3 := three_cdiv_le hF hs
      have he := eL_add_one_le hF hb hm0 hs
      have he1 := eL_le_six hF hb hs
      show s * cntK n opt s (· + 1 < cdiv m (s + 2)) ≤ (s + 2) * cntK n opt s (cdiv m (s + 2) ≤ ·)
      rw [low s hs _ (fun k hk => by omega) (fun k hk => hk),
        high s hs _ (fun k hk => hk) (fun k hk => by omega), hFib s hs]
    · have h3 := three_cdiv_le hF hs
      show (s + 2) * cntK n opt s (cdiv m (s + 2) < ·) ≤ s * cntK n opt s (· < cdiv m (s + 2))
      rw [low s hs _ (fun k hk => hk) (fun k hk => by omega),
        high s hs _ (fun k hk => hk.le) (fun k hk => by omega), hFib s hs]
  refine ⟨equilibrium_of_reply hR, ?_⟩
  -- the value
  have hS : ∀ c ∈ Icc 1 n, opt (n - c) ≤ b := fun c hc =>
    hR.le_b _ (by have := mem_Icc.1 hc; omega)
  unfold stratK
  rw [payoff_pureOf _ hS]
  have e1 : ∀ c ∈ Icc 1 n, D n (thr n (lvlC m)) (opt (n - c)) c =
      (gainL m (opt (n - c)) (n - c) : ℚ) := fun c hc => D_thr_gain hR.Cle (hS c hc) hc
  rw [sum_congr rfl e1, sum_flip_range (fun k => (gainL m (opt k) k : ℚ)),
    ← sum_range_add_sum_Ico _ (show M' ≤ n by omega)]
  -- the bluffs
  have hbl : ∑ k ∈ Ico M' n, (gainL m (opt k) k : ℚ) = ∑ k ∈ Ico M' n, (2 * (k : ℚ) - m) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    rw [hopthi k hk.1]
    have hs := hbl1' k hk.1 hk.2
    by_cases h2k : m < 2 * k
    · rw [gainL_bluff (mem_Icc.1 hs).1 (hF _ hs) (by omega) h2k]; push_cast; ring
    · rw [gainL_half hF hs (by omega)]
      have : (2 * k : ℚ) = m := by exact_mod_cast (show 2 * k = m by omega)
      push_cast; linarith
  have hbl' : ∑ k ∈ Ico M' n, (2 * (k : ℚ) - m) = -((n - M' : ℕ) * ((m : ℚ) - M' - n + 1)) := by
    rw [← sum_Ico_lin M' n (m : ℚ) (by omega), ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by ring
  -- the bets for value
  have hval : ∑ k ∈ range M', (gainL m (opt k) k : ℚ) = (m : ℚ) ^ 2 * Kb b / 4 := by
    rw [← sum_value_terms hF hb]
    have e2 : ∀ k ∈ range M', (gainL m (opt k) k : ℚ) = ∑ s ∈ Icc 1 b,
        if loL b m s ≤ k ∧ k < eL m s then (s : ℚ) * (cdiv m (s + 2) - 1 - 2 * k) else 0 := by
      intro k hk
      rw [mem_range] at hk
      rw [hoptlo k hk, gain_valBet hF hb k]
      push_cast
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl e2, sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [← sum_filter]
    have hfl : (range M').filter (fun k => loL b m s ≤ k ∧ k < eL m s) = Ico (loL b m s) (eL m s) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico]
      have := eL_le_six hF hb hs
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hfl]
    have e3 : ∀ k ∈ Ico (loL b m s) (eL m s), (s : ℚ) * (cdiv m (s + 2) - 1 - 2 * k) =
        s * (((cdiv m (s + 2) : ℚ) - 1) - 2 * k) := fun k _ => by ring
    rw [sum_congr rfl e3, ← mul_sum, sum_Ico_lin _ _ _ (loL_le_eL hF hb hs),
      cdiv_eq_eL hF hb hs]
    push_cast
    ring
  rw [hval, hbl, hbl']
  -- the algebra
  have hu := u_mul_uInv b
  have hK := one_add_Kb (show 1 ≤ b by omega)
  have hnM : n - M' = ν - M2 := by omega
  rw [hnM]
  have hL : ((ν - M2 : ℕ) : ℚ) = ν - m / 2 := by rw [Nat.cast_sub hνM, hM2Q]
  have hM'Q : (M' : ℚ) = n - ν + m / 2 := by
    rw [hM', Nat.cast_sub (by omega), Nat.cast_sub hνM, hM2Q]; ring
  rw [hL, hM'Q]
  unfold aC
  rcases hn with h | h
  · rw [h]
    push_cast
    rw [hmQ]
    linear_combination ((ν : ℚ) ^ 2 * u b ^ 2) * hK + ((ν : ℚ) ^ 2 * u b) * hu
  · rw [h]
    push_cast
    rw [hmQ]
    linear_combination ((ν : ℚ) ^ 2 * u b ^ 2) * hK + ((ν : ℚ) ^ 2 * u b) * hu

end Newman
