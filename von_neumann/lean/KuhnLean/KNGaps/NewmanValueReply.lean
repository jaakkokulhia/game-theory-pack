import KuhnLean.Newman.Pure
import KuhnLean.KNGaps.NewmanValuePeriod

/-!
# Newman's poker: Lemmas `lem:reply`, `lem:full`, `lem:reduce`, `lem:structure`(iii) and
`lem:cases` as stated in the paper, and the value in Theorem `thm:pure`(b)

`KuhnLean/Newman/Reduce.lean`, `Struct.lean`, `Levels.lean` and `Periodic.lean` prove these lemmas
in the forms that the proof of Theorem `thm:pure` uses.  Here they are restated as in the paper:

* `lem_reply` (Lemma `lem:reply`): against a pure strategy `S` of the first player (`opt` in
  `k`-coordinates, `A_s` the cards with `opt k = s`), calling each bet `s` with the `C_s` highest
  cards is a best reply if and only if, for every `s`, `A_s ⊆ {n}` if `C_s = 0`, `A_s ⊆ {1}` if
  `C_s = n`, and otherwise `(s+2)X_s ≤ s(Z_s + W_s)` and `sW_s ≤ (s+2)(X_s + Y_s)`.
  `Newman.equilibrium_of_reply` has the sufficiency together with the first player's best reply,
  and the necessity is inside the proof of `Newman.eqData_of_pure`.
* `lem_reduce` (Lemma `lem:reduce`) in one statement: an equilibrium in pure strategies at a level
  `m = min_s (s+2)C_s ∈ [0, 3n]` with `C_s = ⌈m/(s+2)⌉`, the gains `g_s(k)`, and the first player
  taking an option with the largest gain at every card.
* `eqData_iff`: `Newman.EqData`, the hypothesis of the structure lemmas, is exactly an
  equilibrium as in Lemma `lem:reduce`.
* `EqData_card_le` (Lemma `lem:structure`(iii), for `m ≥ 4`): `n ≤ 1 + ⌊m/2⌋ + ⌈m/3⌉`;
  `lem_structure`: (i)–(iv) together, from `Newman.EqData.bluff_ne`, `used_dvd`, `dvd_of_inR`.
* `lem_cases` (Lemma `lem:cases`, for `m ≥ 4`), with the paper's case split by whether every `R_s`
  is non-empty, including `n ≥ N_b` in the first case and `n ≤ 101` in the second.
* `thm_pure_b_value` (Theorem `thm:pure`(b)): for `n = rN_b` or `rN_b + 1` the value of the game is
  `V_b` (`IsTotalValue`, `Vval n b = aC b`).
* `lem_full` (Lemma `lem:full`): `G_b(m) = a_b m²/(4u_b)` for the sum `G_b(m)` of the value terms
  over all cards, and the endpoints of the intervals that define `n_s(m)` are even.
  `Newman.sum_value_terms` has the same sum over the blocks of the bets.  The proof here uses the
  hinge form of the value terms (`Newman.fold_hinge`): each hinge contributes
  `c_s q_s (m/((s+1)(s+2)))² = (m/((s+1)(s+2)))²`, and `1 + 4∑_s ((s+1)(s+2))⁻² = 1/u_b`.
-/

namespace KNGaps.NewmanValueReply

open Finset Newman KNGaps.NewmanValue KNGaps.NewmanValuePeriod

variable {n b m : ℕ} {opt : ℕ → ℕ}

/-! ### Counting cards -/

lemma cntK_split (opt : ℕ → ℕ) (s : ℕ) (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ k, P k ↔ Q k ∨ R k) (hd : ∀ k, Q k → ¬ R k) :
    cntK n opt s P = cntK n opt s Q + cntK n opt s R := by
  unfold cntK
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 := h k
  have h2 := hd k
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- `#{k < C} = Z + W`: the cards with `k = C - 1` and with `k < C - 1`. -/
lemma cnt_lt_split (C s : ℕ) :
    cntK n opt s (· < C) = cntK n opt s (· + 1 = C) + cntK n opt s (· + 1 < C) :=
  cntK_split opt s _ _ _ (fun k => by omega) (fun k h1 h2 => by omega)

/-- `#{k ≥ C} = X + Y`: the cards with `k > C` and with `k = C`. -/
lemma cnt_ge_split (C s : ℕ) :
    cntK n opt s (C ≤ ·) = cntK n opt s (C < ·) + cntK n opt s (· = C) :=
  cntK_split opt s _ _ _ (fun k => by omega) (fun k h1 h2 => by omega)

/-! ### Lemma `lem:reply` -/

/-- Lemma `lem:reply` in the form of `Newman.ReplyData`: the conditions at the lowest calling card
and at the highest folding card. -/
theorem reply_iff {C : ℕ → ℕ} (hC : ∀ s ∈ Icc 1 b, C s ≤ n) :
    (∀ γ, IsStrat2 n b γ → payoff n b (stratK n opt) (thr n C) ≤ payoff n b (stratK n opt) γ) ↔
      ∀ s ∈ Icc 1 b,
        (1 ≤ C s → s * cntK n opt s (· + 1 < C s) ≤ (s + 2) * cntK n opt s (C s ≤ ·)) ∧
        (C s < n → (s + 2) * cntK n opt s (C s < ·) ≤ s * cntK n opt s (· < C s)) := by
  constructor
  · intro hbr s hs
    refine ⟨fun hC1 => ?_, fun hCs => ?_⟩
    · -- the lowest calling card
      have hCs := hC s hs
      set j := n + 1 - C s with hjdef
      have hj : j ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
      have hdev := payoff_upd (stratK n opt) (thr n C) hs hj 0
      have hle := hbr _ (upd_strat (thr_strat C) s j le_rfl zero_le_one)
      have e : thr n C s j = 1 := by simp only [thr]; rw [ite_T (by omega)]
      rw [e, H_stratK opt hj] at hdev
      have m1 : cntK n opt s (· + 1 < C s) ≤ cntK n opt s (· < n - j) :=
        cntK_mono opt s fun k hk => by omega
      have m2 : cntK n opt s (n - j < ·) ≤ cntK n opt s (C s ≤ ·) :=
        cntK_mono opt s fun k hk => by omega
      have key : (s : ℚ) * cntK n opt s (· < n - j) ≤ (s + 2) * cntK n opt s (n - j < ·) := by
        linarith
      have key' : s * cntK n opt s (· < n - j) ≤ (s + 2) * cntK n opt s (n - j < ·) := by
        exact_mod_cast key
      exact (Nat.mul_le_mul_left s m1).trans (key'.trans (Nat.mul_le_mul_left _ m2))
    · -- the highest folding card
      set j := n - C s with hjdef
      have hj : j ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
      have hdev := payoff_upd (stratK n opt) (thr n C) hs hj 1
      have hle := hbr _ (upd_strat (thr_strat C) s j zero_le_one le_rfl)
      have e : thr n C s j = 0 := by simp only [thr]; rw [ite_F (by omega)]
      rw [e, H_stratK opt hj, show n - j = C s by omega] at hdev
      have key : (s + 2 : ℚ) * cntK n opt s (C s < ·) ≤ s * cntK n opt s (· < C s) := by
        linarith
      exact_mod_cast key
  · intro hcond γ' hγ'
    rw [← sub_nonneg, payoff_sub]
    refine sum_nonneg fun s hs => sum_nonneg fun j hj => ?_
    rw [H_stratK opt hj]
    have hj' := mem_Icc.1 hj
    have hγ1 := hγ' s hs j hj
    by_cases hcall : n - j < C s
    · have e : thr n C s j = 1 := by simp [thr, hcall]
      rw [e]
      have m1 : cntK n opt s (· < n - j) ≤ cntK n opt s (· + 1 < C s) :=
        cntK_mono opt s fun k hk => by omega
      have m2 : cntK n opt s (C s ≤ ·) ≤ cntK n opt s (n - j < ·) :=
        cntK_mono opt s fun k hk => by omega
      have key : s * cntK n opt s (· < n - j) ≤ (s + 2) * cntK n opt s (n - j < ·) :=
        (Nat.mul_le_mul_left s m1).trans (((hcond s hs).1 (by omega)).trans
          (Nat.mul_le_mul_left _ m2))
      have key' : (s : ℚ) * cntK n opt s (· < n - j) ≤ (s + 2) * cntK n opt s (n - j < ·) := by
        exact_mod_cast key
      nlinarith
    · have e : thr n C s j = 0 := by simp [thr, hcall]
      rw [e]
      have m1 : cntK n opt s (· < C s) ≤ cntK n opt s (· < n - j) :=
        cntK_mono opt s fun k hk => by omega
      have m2 : cntK n opt s (n - j < ·) ≤ cntK n opt s (C s < ·) :=
        cntK_mono opt s fun k hk => by omega
      have key : (s + 2) * cntK n opt s (n - j < ·) ≤ s * cntK n opt s (· < n - j) :=
        (Nat.mul_le_mul_left _ m2).trans (((hcond s hs).2 (by omega)).trans
          (Nat.mul_le_mul_left s m1))
      have key' : (s + 2 : ℚ) * cntK n opt s (n - j < ·) ≤ s * cntK n opt s (· < n - j) := by
        exact_mod_cast key
      nlinarith

/-- **Lemma `lem:reply`**.  Let the first player use the pure strategy `opt` (in `k`-coordinates:
`opt k` is the option of the card with `k` higher cards), and let `A_s` be the cards with
`opt k = s` and `X_s`, `Y_s`, `Z_s`, `W_s` the numbers of them with `k > C_s`, `k = C_s`,
`k = C_s - 1` and `k < C_s - 1`.  For `0 ≤ C_s ≤ n`, calling each bet `s` with the `C_s` highest
cards is a best reply if and only if, for every bet `s`: `A_s ⊆ {n}` (only `k = 0`) if `C_s = 0`;
`A_s ⊆ {1}` (only `k = n - 1`) if `C_s = n`; and otherwise `(s+2)X_s ≤ s(Z_s + W_s)` and
`sW_s ≤ (s+2)(X_s + Y_s)`. -/
theorem lem_reply {C : ℕ → ℕ} (hC : ∀ s ∈ Icc 1 b, C s ≤ n) :
    (∀ γ, IsStrat2 n b γ → payoff n b (stratK n opt) (thr n C) ≤ payoff n b (stratK n opt) γ) ↔
      ∀ s ∈ Icc 1 b,
        (C s = 0 → ∀ k < n, opt k = s → k = 0) ∧
        (C s = n → ∀ k < n, opt k = s → k = n - 1) ∧
        (0 < C s → C s < n →
          (s + 2) * cntK n opt s (C s < ·) ≤
              s * (cntK n opt s (· + 1 = C s) + cntK n opt s (· + 1 < C s)) ∧
            s * cntK n opt s (· + 1 < C s) ≤
              (s + 2) * (cntK n opt s (C s < ·) + cntK n opt s (· = C s))) := by
  rw [reply_iff hC]
  refine forall₂_congr fun s hs => ?_
  have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
  have hCs := hC s hs
  have e1 := cnt_lt_split (n := n) (opt := opt) (C s) s
  have e2 := cnt_ge_split (n := n) (opt := opt) (C s) s
  constructor
  · rintro ⟨hcall, hfold⟩
    refine ⟨fun h0 k hk hks => ?_, fun hn k hk hks => ?_, fun h0 h1 => ⟨?_, ?_⟩⟩
    · by_contra hk0
      have hX : 1 ≤ cntK n opt s (C s < ·) := cntK_pos hk hks (by omega)
      have hY : cntK n opt s (· < C s) = 0 := cntK_eq_zero fun k _ _ h => by omega
      have := hfold (by omega)
      rw [hY] at this
      nlinarith
    · by_contra hk1
      have hW : 1 ≤ cntK n opt s (· + 1 < C s) := cntK_pos hk hks (by omega)
      have hX : cntK n opt s (C s ≤ ·) = 0 := cntK_eq_zero fun k hk _ h => by omega
      have := hcall (by omega)
      rw [hX] at this
      nlinarith
    · rw [← e1]; exact hfold h1
    · rw [← e2]; exact hcall h0
  · rintro ⟨h0, hn, hmid⟩
    refine ⟨fun hC1 => ?_, fun hCn => ?_⟩
    · rcases (show C s < n ∨ C s = n by omega) with hlt | heq
      · rw [e2]; exact (hmid (by omega) hlt).2
      · have hW : cntK n opt s (· + 1 < C s) = 0 :=
          cntK_eq_zero fun k hk hks h => by have := hn heq k hk hks; omega
        rw [hW]; simp
    · rcases Nat.eq_zero_or_pos (C s) with hz | hpos
      · have hX : cntK n opt s (C s < ·) = 0 :=
          cntK_eq_zero fun k hk hks h => by have := h0 hz k hk hks; omega
        rw [hX]; simp
      · rw [e1]; exact (hmid hpos hCn).1

/-! ### Lemma `lem:reduce` -/

/-- **Lemma `lem:reduce`**: if the game has an equilibrium in pure strategies (`b ≥ 1`), it has one
`(S, γ)` in which `γ` calls each bet `s` with the `C_s = ⌈m/(s+2)⌉` highest cards, where
`m = min_s (s+2)C_s` is a whole number in `[0, 3n]`.  In it, the card with `k` higher cards gains
`g_s(k) = gC (C s) s k` (`2k - (s+2)C_s` if `k ≥ C_s`, `s(C_s - 1 - 2k)` if `k < C_s`) by betting
`s` instead of checking, and `S` (`opt` in `k`-coordinates) takes an option with the largest gain at
every card (`gainC C 0 k = 0` is the gain of checking). -/
theorem lem_reduce (hb : 1 ≤ b) (h : HasPureEquilibrium n b) :
    ∃ m opt, m ≤ 3 * n ∧ (∀ s ∈ Icc 1 b, m ≤ (s + 2) * lvlC m s) ∧
      (∃ s ∈ Icc 1 b, (s + 2) * lvlC m s = m) ∧
      IsPure1 n b (stratK n opt) ∧ IsPure2 n b (thr n (lvlC m)) ∧
      IsEquilibrium n b (stratK n opt) (thr n (lvlC m)) ∧
      (∀ s ∈ Icc 1 b, ∀ c ∈ Icc 1 n, D n (thr n (lvlC m)) s c = gC (lvlC m s) s (n - c)) ∧
      ∀ k < n, opt k ≤ b ∧ ∀ o ≤ b, gainC (lvlC m) o k ≤ gainC (lvlC m) (opt k) k := by
  obtain ⟨m, opt, hE⟩ := eqData_of_pure hb h
  obtain ⟨s0, hs0, hd⟩ := hE.2
  have hR := hE.1
  have h1 : (1 : ℕ) ∈ Icc 1 b := mem_Icc.2 ⟨le_rfl, hb⟩
  refine ⟨m, opt, ?_, fun s _ => le_mul_cdiv m (by omega),
    ⟨s0, hs0, mul_cdiv_of_dvd (by omega) hd⟩, pureOf_pure _, thr_pure _,
    equilibrium_of_reply hR, fun s hs c hc => D_thr _ (mem_Icc.1 hs).1 (hR.Cle s hs) hc,
    fun k hk => ⟨hR.le_b k hk, hR.best k hk⟩⟩
  have hC1 := hR.Cle 1 h1
  have hm := le_mul_cdiv m (show 0 < 1 + 2 by omega)
  unfold lvlC at hC1
  nlinarith

/-! ### Lemma `lem:structure`(iii) -/

/-- **Lemma `lem:structure`(iii)**: in an equilibrium as in Lemma `lem:reduce` at a level
`m ≥ 4` (the paper: `m ≥ 6`), `n ≤ 1 + ⌊m/2⌋ + ⌈m/3⌉`.  The cards with `k > m/2` all bet, above
every `C_s` (`X_s`), and Lemma `lem:reply` gives `X_s ≤ Z_s + W_s`, the cards below `C_s ≤ ⌈m/3⌉`
that bet `s`. -/
theorem EqData_card_le (h : EqData n b m opt) (h4 : 4 ≤ m) : n ≤ 1 + m / 2 + cdiv m 3 := by
  classical
  set K := (range n).filter (fun k => m < 2 * k) with hK
  have hKcard : n - (m / 2 + 1) ≤ K.card := by
    have hsub : Ico (m / 2 + 1) n ⊆ K := fun k hk => by
      rw [mem_Ico] at hk; rw [hK, mem_filter, mem_range]; omega
    have := card_le_card hsub
    rwa [Nat.card_Ico] at this
  have hmaps : ∀ k ∈ K, opt k ∈ range (b + 1) := fun k hk => by
    rw [hK, mem_filter, mem_range] at hk
    exact mem_range.2 (Nat.lt_succ_of_le (h.1.le_b k hk.1))
  rw [card_eq_sum_card_fiberwise hmaps] at hKcard
  have hX : ∀ s ∈ range (b + 1),
      (K.filter (fun k => opt k = s)).card ≤ cntK n opt s (· < cdiv m 3) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have : K.filter (fun k => opt k = 0) = ∅ := by
        refine filter_eq_empty_iff.2 fun k hk h0 => ?_
        rw [hK, mem_filter, mem_range] at hk
        exact h.bluff_ne h4 hk.1 hk.2 h0
      rw [this, card_empty]; exact Nat.zero_le _
    · have hsI : s ∈ Icc 1 b := mem_Icc.2 ⟨hs0, by have := mem_range.1 hs; omega⟩
      have h1 : (K.filter (fun k => opt k = s)).card ≤ cntK n opt s (lvlC m s < ·) := by
        unfold cntK
        refine card_le_card fun k hk => ?_
        rw [hK, mem_filter, mem_filter, mem_range] at hk
        rw [mem_filter, mem_range]
        exact ⟨hk.1.1, hk.2, cdiv_lt_of_bluff (by omega) hk.1.2 hs0⟩
      have h2 : cntK n opt s (lvlC m s < ·) ≤ cntK n opt s (· < lvlC m s) := by
        rcases lt_or_ge (lvlC m s) n with hlt | hge
        · have hf := h.1.fold s hsI hlt
          exact Nat.le_of_mul_le_mul_left (hf.trans (Nat.mul_le_mul_right _ (by omega)))
            (by omega : 0 < s + 2)
        · rw [cntK_eq_zero fun k hk _ hk' => by omega]; exact Nat.zero_le _
      have h3 : cntK n opt s (· < lvlC m s) ≤ cntK n opt s (· < cdiv m 3) :=
        cntK_mono opt s fun k hk => lt_of_lt_of_le hk (cdiv_anti (by omega) (by omega))
      exact h1.trans (h2.trans h3)
  have hsum : ∑ s ∈ range (b + 1), cntK n opt s (· < cdiv m 3) ≤ cdiv m 3 := by
    have e : ∀ s ∈ range (b + 1), cntK n opt s (· < cdiv m 3) =
        (((range n).filter (· < cdiv m 3)).filter (fun k => opt k = s)).card := by
      intro s _
      unfold cntK
      rw [filter_filter]
      exact congrArg card (filter_congr fun k _ => and_comm)
    rw [sum_congr rfl e]
    have hmaps' : ∀ k ∈ (range n).filter (· < cdiv m 3), opt k ∈ range (b + 1) := fun k hk => by
      rw [mem_filter, mem_range] at hk
      exact mem_range.2 (Nat.lt_succ_of_le (h.1.le_b k hk.1))
    rw [← card_eq_sum_card_fiberwise hmaps']
    exact (card_le_card fun k hk => mem_range.2 (mem_filter.1 hk).2).trans (card_range _).le
  have := (sum_le_sum hX).trans hsum
  omega

/-! ### The equilibria of Lemma `lem:reduce` and Lemma `lem:structure` -/

/-- `Newman.EqData n b m opt`, the hypothesis of `Newman.Struct`, `Levels`, `Periodic` and of the
lemmas below, is exactly an equilibrium as in Lemma `lem:reduce`: the pure strategy `opt` uses the
options `0, …, b`, the second player calls each bet `s` with the `C_s = ⌈m/(s+2)⌉ ≤ n` highest
cards, `m = (s+2)C_s` for some bet `s` (so `m = min_s (s+2)C_s`), and the pair is an
equilibrium. -/
theorem eqData_iff :
    EqData n b m opt ↔ (∀ k < n, opt k ≤ b) ∧ (∀ s ∈ Icc 1 b, lvlC m s ≤ n) ∧
      (∃ s ∈ Icc 1 b, (s + 2) * lvlC m s = m) ∧
      IsEquilibrium n b (stratK n opt) (thr n (lvlC m)) := by
  constructor
  · intro hE
    obtain ⟨s0, hs0, hd⟩ := hE.2
    exact ⟨hE.1.le_b, hE.1.Cle, ⟨s0, hs0, mul_cdiv_of_dvd (by omega) hd⟩,
      equilibrium_of_reply hE.1⟩
  · rintro ⟨hle, hCn, ⟨s0, hs0, hm⟩, heq⟩
    have hS : ∀ c ∈ Icc 1 n, opt (n - c) ≤ b := fun c hc =>
      hle _ (by have := mem_Icc.1 hc; omega)
    obtain ⟨σ', hσ', -, he⟩ := exists_pure_BR (n := n) (b := b) (thr n (lvlC m))
    have h1 : BR n b (thr n (lvlC m)) ≤ payoff n b (stratK n opt) (thr n (lvlC m)) := by
      rw [← he]; exact heq.2.2.1 σ' hσ'
    have hBR := le_antisymm (payoff_le_BR (thr n (lvlC m)) heq.1) h1
    unfold stratK at hBR
    rw [payoff_pureOf _ hS, BR] at hBR
    have hle' : ∀ c ∈ Icc 1 n,
        D n (thr n (lvlC m)) (opt (n - c)) c ≤ Mx n b (thr n (lvlC m)) c := fun c hc =>
      D_le_Mx _ (mem_range.2 (by have := hS c hc; omega)) c
    have heq' := (sum_eq_sum_iff_of_le hle').1 hBR
    have hcf := (reply_iff hCn).1 heq.2.2.2
    refine ⟨⟨hle, fun k hk o ho => ?_, hCn, fun s hs => (hcf s hs).1, fun s hs => (hcf s hs).2⟩,
      s0, hs0, Dvd.intro _ hm⟩
    have hc : n - k ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    have e1 := heq' _ hc
    have e2 := D_le_Mx (n := n) (thr n (lvlC m)) (mem_range.2 (show o < b + 1 by omega)) (n - k)
    rw [← e1, D_thr_gain hCn ho hc, D_thr_gain hCn (hS _ hc) hc,
      show n - (n - k) = k by omega] at e2
    exact_mod_cast e2

/-- **Lemma `lem:structure`**, for an equilibrium as in Lemma `lem:reduce` at a level `m ≥ 4` (the
paper: `m ≥ 6`), with `U` the bets `s` with `(s+2)C_s = m`:
(i) every card with `k > m/2` bets, with a bet of `U`, and has `k > C_s` for every `s`;
(ii) no card bets a bet outside `U` (the paper: with a positive gain);
(iii) `n ≤ 1 + ⌊m/2⌋ + ⌈m/3⌉`;
(iv) if `R_s` is not empty, then `s ∈ U`. -/
theorem lem_structure (h : EqData n b m opt) (h4 : 4 ≤ m) :
    (∀ k < n, m < 2 * k →
      opt k ≠ 0 ∧ (opt k + 2) * lvlC m (opt k) = m ∧ ∀ s ∈ Icc 1 b, lvlC m s < k) ∧
    (∀ k < n, opt k ≠ 0 → (opt k + 2) * lvlC m (opt k) = m) ∧
    n ≤ 1 + m / 2 + cdiv m 3 ∧
    (∀ s ∈ Icc 1 b, (∃ k, inR b m s k) → (s + 2) * lvlC m s = m) :=
  ⟨fun k hk hmk => ⟨h.bluff_ne h4 hk hmk,
      mul_cdiv_of_dvd (by omega) (h.used_dvd h4 hk rfl (h.bluff_ne h4 hk hmk)),
      fun s hs => cdiv_lt_of_bluff (by omega) hmk (mem_Icc.1 hs).1⟩,
    fun k hk hne => mul_cdiv_of_dvd (by omega) (h.used_dvd h4 hk rfl hne),
    EqData_card_le h h4,
    fun s hs ⟨k, hk⟩ => mul_cdiv_of_dvd (by omega) (h.dvd_of_inR h4 hs hk)⟩

/-! ### Lemma `lem:cases` -/

/-- With every `s + 2` dividing `m > 0` (`b ≥ 2`), every `R_s` is non-empty: it contains the
lowest card `loL b m s` of the block of the bet `s`. -/
lemma inR_nonempty_of_full (hb : 2 ≤ b) (hF : Full b m) (hm : 0 < m) :
    ∀ s ∈ Icc 1 b, ∃ k, inR b m s k := by
  intro s hs
  refine ⟨loL b m s, (inR_iff hF hb hs).2 ⟨le_rfl, ?_⟩⟩
  have e1 := eL_mul hF hb hs
  unfold loL
  split_ifs with hsb
  · have hs1 : s + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hsb⟩
    have e2 := eL_mul hF hb hs1
    have hpos : 0 < eL m (s + 1) := by
      rcases Nat.eq_zero_or_pos (eL m (s + 1)) with h0 | h0
      · rw [h0] at e2; omega
      · exact h0
    by_contra hc
    rw [not_lt] at hc
    have := Nat.mul_le_mul_left ((s + 1) * (s + 2)) hc
    nlinarith [Nat.zero_le (s * eL m (s + 1))]
  · rcases Nat.eq_zero_or_pos (eL m s) with h0 | h0
    · rw [h0] at e1; omega
    · exact h0

/-- **Lemma `lem:cases`**: let `b ≥ 2` and an equilibrium as in Lemma `lem:reduce` at a level
`m ≥ 4` (the paper: `m ≥ 6`).  If every `R_s`, `1 ≤ s ≤ b`, is non-empty, then `n ≡ 0` or
`1 (mod N_b)` and `n ≥ N_b`.  Otherwise `m ≤ 12`, or `3 ∣ m ≤ 30`, or `m ∈ {36, 48, 60, 120}`;
and `n ≤ 101`. -/
theorem lem_cases (hb : 2 ≤ b) (h : EqData n b m opt) (h4 : 4 ≤ m) :
    ((∀ s ∈ Icc 1 b, ∃ k, inR b m s k) → (n % Nb b = 0 ∨ n % Nb b = 1) ∧ Nb b ≤ n) ∧
    (¬ (∀ s ∈ Icc 1 b, ∃ k, inR b m s k) →
      (m ≤ 12 ∨ (3 ∣ m ∧ m ≤ 30) ∨ m = 36 ∨ m = 48 ∨ m = 60 ∨ m = 120) ∧ n ≤ 101) := by
  have hN := Nb_ge hb
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · have hF : Full b m := fun s hs => by
      obtain ⟨k, hk⟩ := hR s hs
      exact h.dvd_of_inR h4 hs hk
    obtain ⟨ν, ε, hnν, hε, hdvd, hν0⟩ := h.periodic h4 hb hF
    obtain ⟨r, rfl⟩ := hdvd
    have hNb : 2 ≤ Nb b := by nlinarith
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, mul_zero] at hν0; omega
      · exact h0
    subst hnν
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_add_mod]
      rcases (show ε = 0 ∨ ε = 1 by omega) with rfl | rfl
      · left; exact Nat.zero_mod _
      · right; exact Nat.mod_eq_of_lt (by omega)
    · have := Nat.le_mul_of_pos_right (Nb b) hr
      omega
  · have hnF : ¬ Full b m := fun hF => hR (inR_nonempty_of_full hb hF (by omega))
    have hL : inL m = true := (full_or_inL h h4).resolve_left hnF
    have hm := inL_le hL
    have hcard := EqData_card_le h h4
    refine ⟨?_, ?_⟩
    · unfold inL at hL
      simp at hL
      omega
    · have : cdiv m 3 ≤ 40 := by unfold cdiv; omega
      omega

/-! ### The value in Theorem `thm:pure`(b) -/

/-- An equilibrium gives the total value. -/
lemma isTotalValue_of_equilibrium {σ γ : ℕ → ℕ → ℚ} (h : IsEquilibrium n b σ γ) :
    IsTotalValue n b (payoff n b σ γ) :=
  ⟨⟨σ, h.1, fun γ' hγ' => h.2.2.2 γ' hγ'⟩, γ, h.2.1, fun σ' hσ' => h.2.2.1 σ' hσ'⟩

/-- **Theorem `thm:pure`(b)**, the value: for `b ≥ 2` and `n = rN_b` or `rN_b + 1` with `r ≥ 1`,
the value of the game is `V_b = aC b`, the value of the continuous game
(`KNGaps.NewmanValuePeriod.aC_eq_cont`): `n(n-1)V_b` is the total value, and `V(n,b) = V_b`. -/
theorem thm_pure_b_value (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r)
    (hn : n = r * Nb b ∨ n = r * Nb b + 1) :
    IsTotalValue n b ((n : ℚ) * (n - 1) * aC b) ∧ Vval n b = aC b := by
  have hν : Nb b ∣ r * Nb b := Dvd.intro_left r rfl
  have hν0 : 0 < r * Nb b := Nat.mul_pos (by omega) (Nb_pos b)
  obtain ⟨bl, hbl1, hbl2⟩ := exists_bluff_arrangement hb hν hν0 hn
  obtain ⟨heq, hpay⟩ := family_equilibrium hb hν hν0 hn bl hbl1 hbl2
  have hv := isTotalValue_of_equilibrium heq
  rw [hpay] at hv
  refine ⟨hv, ?_⟩
  have hN := Nb_ge hb
  have hn2 : 2 ≤ n := by
    have := Nat.le_mul_of_pos_left (Nb b) hr
    have : 12 ≤ (b + 1) * (b + 2) := by nlinarith
    omega
  have e := eq_Vval (by omega) hn2 hv
  have hpos : (n : ℚ) * (n - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    nlinarith
  exact (mul_left_cancel₀ hpos e).symm

/-! ### Lemma `lem:full` -/

lemma cH_mul_qH {s : ℕ} (hs : 1 ≤ s) : cH s * qH s = 1 := by
  rw [qH_eq hs]
  unfold cH
  split_ifs with h
  · subst h; norm_num
  · field_simp

/-- `∑_{k<e} (2e - 2k - 1) = e²`. -/
lemma sum_odd (e : ℕ) : ∑ k ∈ range e, (2 * (e : ℚ) - 2 * k - 1) = (e : ℚ) ^ 2 := by
  have h : ∀ k ∈ range e, (2 * (e : ℚ) - 2 * k - 1) = (2 * e - 1) - 2 * (k : ℚ) :=
    fun k _ => by ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, card_range, ← mul_sum, sum_range_cast,
    nsmul_eq_mul]
  ring

/-- The sum over the cards of one hinge `max(m - (2k+1)q, 0)` when `m = 2qe`: `q e²`. -/
lemma sum_hinge {q : ℚ} (hq : 0 < q) {e N : ℕ} (heN : e ≤ N) :
    ∑ k ∈ range N, max (2 * q * e - (2 * k + 1) * q) 0 = q * (e : ℚ) ^ 2 := by
  rw [← sum_range_add_sum_Ico _ heN]
  have h1 : ∑ k ∈ Ico e N, max (2 * q * e - (2 * k + 1) * q) 0 = 0 :=
    sum_eq_zero fun k hk => by
      rw [mem_Ico] at hk
      have : (e : ℚ) ≤ k := by exact_mod_cast hk.1
      exact max_eq_right (by nlinarith)
  have h2 : ∀ k ∈ range e,
      max (2 * q * e - (2 * k + 1) * q) 0 = q * (2 * (e : ℚ) - 2 * k - 1) := by
    intro k hk
    rw [mem_range] at hk
    have : (k : ℚ) + 1 ≤ e := by exact_mod_cast hk
    rw [max_eq_left (by nlinarith)]; ring
  rw [h1, add_zero, sum_congr rfl h2, ← mul_sum, sum_odd]

/-- `1 + 4 ∑_{s=1}^b ((s+1)(s+2))⁻² = 1/u_b`. -/
lemma one_add_sum_sq {b : ℕ} (hb : 1 ≤ b) :
    1 + 4 * ∑ s ∈ Icc 1 b, 1 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ^ 2 = uInv b := by
  induction b, hb using Nat.le_induction with
  | base => simp [uInv]; norm_num
  | succ b hb ih =>
    rw [sum_Icc_succ_top (by omega)]
    unfold uInv at ih ⊢
    rw [sum_Ico_succ_top hb]
    push_cast
    have e : 1 / (((b : ℚ) + 1 + 1) * ((b : ℚ) + 1 + 2)) ^ 2 =
        1 / (((b : ℚ) + 2) ^ 2 * ((b : ℚ) + 3) ^ 2) := by ring
    rw [e]
    linarith

/-- **Lemma `lem:full`**: let `b ≥ 2` and let `s + 2` divide `m` for every `s ≤ b` (`Full b m`).
Then `G_b(m) = a_b m²/(4u_b)`, where `G_b(m)` is the sum over the cards `k ≥ 0` of
`max{0, max_{1≤s≤b} (sm/(s+2) - s(2k+1))}`: here the sum over `k < N` for any `N ≥ m/6`, which
contains every non-zero term.  The endpoints `2m/((s+1)(s+2))` (`1 ≤ s ≤ b`) and
`2m/((s+2)(s+3))` (`s < b`) of the intervals that define `n_s(m)` are even whole numbers (the
remaining endpoint is 0). -/
theorem lem_full (hb : 2 ≤ b) (hF : Full b m) {N : ℕ} (hN : m ≤ 6 * N) :
    ∑ k ∈ range N, (Icc 1 b).fold max 0 (fun s => valT (m : ℚ) s k) =
        aC b * (m : ℚ) ^ 2 / (4 * u b) ∧
      (∀ s ∈ Icc 1 b, ∃ e : ℕ, 2 * (m : ℚ) / ((s + 1) * (s + 2)) = 2 * e) ∧
      (∀ s ∈ Icc 1 b, s < b → ∃ e : ℕ, 2 * (m : ℚ) / ((s + 2) * (s + 3)) = 2 * e) := by
  refine ⟨?_, fun s hs => ⟨eL m s, by rw [eL_Q hF hb hs]; ring⟩, fun s hs hsb => ?_⟩
  · rw [sum_congr rfl fun k _ => (fold_hinge (m : ℚ) k b).1, sum_comm]
    have hblock : ∀ s ∈ Icc 1 b, ∑ k ∈ range N, cH s * max ((m : ℚ) - (2 * k + 1) * qH s) 0 =
        (m : ℚ) ^ 2 * (1 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ^ 2) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
      have hq : 0 < qH s := lt_of_lt_of_le (by norm_num) (qH_ge_three hs1)
      have he := eL_Q hF hb hs
      have hm : (m : ℚ) = 2 * qH s * (eL m s : ℚ) := by
        rw [he, qH_eq hs1]; field_simp
      have heN : eL m s ≤ N := by
        have := eL_le_six hF hb hs
        have := six_eL hF hb
        omega
      rw [← mul_sum]
      conv_lhs => rw [hm]
      rw [sum_hinge hq heN, ← mul_assoc, cH_mul_qH hs1, one_mul, he]
      field_simp
    rw [sum_congr rfl hblock, ← mul_sum]
    have h1 := one_add_sum_sq (show 1 ≤ b by omega)
    generalize ∑ s ∈ Icc 1 b, 1 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ^ 2 = S at h1 ⊢
    have hpos : (0 : ℚ) < 1 + 4 * S := by rw [h1]; exact uInv_pos b
    have hne : (1 : ℚ) + 4 * S ≠ 0 := hpos.ne'
    unfold aC u
    rw [← h1, eq_div_iff (mul_ne_zero four_ne_zero (one_div_ne_zero hne))]
    have ht : 1 / (1 + 4 * S) * (1 + 4 * S) = 1 := one_div_mul_cancel hne
    linear_combination (m : ℚ) ^ 2 * ht
  · have hs1 : s + 1 ∈ Icc 1 b := mem_Icc.2 ⟨by omega, hsb⟩
    refine ⟨eL m (s + 1), ?_⟩
    rw [eL_Q hF hb hs1]
    push_cast
    ring

end KNGaps.NewmanValueReply
