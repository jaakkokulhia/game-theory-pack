import KuhnLean.Newman.Threshold

/-!
# Newman's poker: equilibria in pure strategies as finite conditions (Lemmas 3 and 5)

The first player's pure strategy is written in `k`-coordinates: `opt k` is the option of the card
with `k` higher cards, i.e. of the card `n - k`.

* `equilibrium_of_reply` (Lemma 3, sufficiency): if `opt` takes an option with the largest gain at
  every card against the threshold strategy `thr n C`, and the counting conditions of Lemma 3 hold,
  the two strategies form an equilibrium.
* `eqData_of_pure` (Lemma 5 with Lemma 3, necessity): if the game has an equilibrium in pure
  strategies, it has one of this form with `C s = ⌈m/(s+2)⌉` for a whole number `m` that is a
  multiple of some `s + 2`.
-/

namespace Newman

open Finset

variable {n b : ℕ}

/-- The gain of the option `o` over checking, against the threshold strategy with thresholds `C`,
for the card with `k` higher cards. -/
def gainC (C : ℕ → ℕ) (o k : ℕ) : ℤ := if o = 0 then 0 else gC (C o) o k

/-- The number of cards `k < n` that bet `s` and satisfy `P`. -/
def cntK (n : ℕ) (opt : ℕ → ℕ) (s : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((range n).filter (fun k => opt k = s ∧ P k)).card

lemma cntK_mono (opt : ℕ → ℕ) (s : ℕ) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ k, P k → Q k) : cntK n opt s P ≤ cntK n opt s Q := by
  unfold cntK
  exact card_le_card fun k hk => by
    rw [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1, h k hk.2.2⟩

/-- The conditions of Lemmas 3 and 5: `opt` takes a best option at every card against `thr n C`,
and calling `s` with the `C s` highest cards is a best reply to `opt`. -/
structure ReplyData (n b : ℕ) (C : ℕ → ℕ) (opt : ℕ → ℕ) : Prop where
  le_b : ∀ k < n, opt k ≤ b
  best : ∀ k < n, ∀ o ≤ b, gainC C o k ≤ gainC C (opt k) k
  Cle : ∀ s ∈ Icc 1 b, C s ≤ n
  call : ∀ s ∈ Icc 1 b, 1 ≤ C s →
    s * cntK n opt s (· + 1 < C s) ≤ (s + 2) * cntK n opt s (C s ≤ ·)
  fold : ∀ s ∈ Icc 1 b, C s < n →
    (s + 2) * cntK n opt s (C s < ·) ≤ s * cntK n opt s (· < C s)

/-- The pure strategy of the first player given by `opt` in `k`-coordinates. -/
def stratK (n : ℕ) (opt : ℕ → ℕ) : ℕ → ℕ → ℚ := pureOf (fun c => opt (n - c))

lemma card_flip (P : ℕ → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (h : ∀ c ∈ Icc 1 n, Q c ↔ P (n - c)) :
    ((Icc 1 n).filter Q).card = ((range n).filter P).card := by
  apply card_nbij' (fun c => n - c) (fun k => n - k)
  · intro c hc
    simp only [coe_filter, Set.mem_setOf_eq] at hc ⊢
    have := mem_Icc.1 hc.1
    exact ⟨mem_range.2 (by omega), (h c hc.1).1 hc.2⟩
  · intro k hk
    simp only [coe_filter, Set.mem_setOf_eq] at hk ⊢
    have := mem_range.1 hk.1
    have hc : n - k ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    refine ⟨hc, (h _ hc).2 ?_⟩
    rw [show n - (n - k) = k by omega]; exact hk.2
  · intro c hc
    simp only [coe_filter, Set.mem_setOf_eq] at hc
    have := mem_Icc.1 hc.1; simp only; omega
  · intro k hk
    simp only [coe_filter, Set.mem_setOf_eq] at hk
    have := mem_range.1 hk.1; simp only; omega

lemma D_thr_gain {C : ℕ → ℕ} (hC : ∀ s ∈ Icc 1 b, C s ≤ n) {o c : ℕ} (ho : o ≤ b)
    (hc : c ∈ Icc 1 n) : D n (thr n C) o c = (gainC C o (n - c) : ℚ) := by
  unfold gainC
  by_cases h : o = 0
  · subst h; simp [D_zero]
  · rw [ite_F h, D_thr C (by omega) (hC o (mem_Icc.2 ⟨by omega, ho⟩)) hc]

/-- What the second player gains by calling `s` with the card `j` instead of folding, against
`stratK n opt`, counted from the cards above and below. -/
lemma H_stratK (opt : ℕ → ℕ) {s j : ℕ} (hj : j ∈ Icc 1 n) :
    H n (stratK n opt) s j =
      (s : ℚ) * cntK n opt s (· < n - j) - (s + 2) * cntK n opt s (n - j < ·) := by
  unfold H stratK pureOf
  have hj' := mem_Icc.1 hj
  have e : ∀ c ∈ Icc 1 n,
      (if c = j then 0 else (if s = opt (n - c) then (1 : ℚ) else 0) * ((1 + s) * sgn c j - 1)) =
        (s : ℚ) * (if opt (n - c) = s ∧ j < c then 1 else 0) -
          (s + 2) * (if opt (n - c) = s ∧ c < j then 1 else 0) := by
    intro c hc
    unfold sgn
    by_cases h1 : c = j
    · subst h1; simp
    · by_cases h2 : opt (n - c) = s
      · rw [ite_F h1, ite_T h2.symm]
        rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
        · rw [ite_F (by omega), ite_F (by omega), ite_T ⟨h2, h3⟩]; ring
        · rw [ite_T h3, ite_T ⟨h2, h3⟩, ite_F (by omega)]; ring
      · simp [h1, h2, Ne.symm h2]
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_one, sum_ite_one]
  unfold cntK
  rw [card_flip (fun k => opt k = s ∧ k < n - j), card_flip (fun k => opt k = s ∧ n - j < k)]
  · intro c hc; have := mem_Icc.1 hc; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by omega⟩
  · intro c hc; have := mem_Icc.1 hc; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by omega⟩

/-- Changing the second player's strategy at one bet and card. -/
def upd (γ : ℕ → ℕ → ℚ) (s j : ℕ) (y : ℚ) : ℕ → ℕ → ℚ :=
  fun s' j' => if s' = s ∧ j' = j then y else γ s' j'

lemma payoff_upd (σ γ : ℕ → ℕ → ℚ) {s j : ℕ} (hs : s ∈ Icc 1 b) (hj : j ∈ Icc 1 n) (y : ℚ) :
    payoff n b σ (upd γ s j y) - payoff n b σ γ = (y - γ s j) * H n σ s j := by
  rw [payoff_sub, sum_eq_single s]
  · rw [sum_eq_single j]
    · simp [upd]
    · intro j' _ hj'; simp [upd, hj']
    · intro h; exact absurd hj h
  · intro s' _ hs'; exact sum_eq_zero fun j' _ => by simp [upd, hs']
  · intro h; exact absurd hs h

lemma upd_strat {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) (s j : ℕ) {y : ℚ} (h0 : 0 ≤ y)
    (h1 : y ≤ 1) : IsStrat2 n b (upd γ s j y) := fun s' hs' j' hj' => by
  unfold upd; split_ifs
  · exact ⟨h0, h1⟩
  · exact hγ s' hs' j' hj'

/-- Lemma 3, sufficiency: the conditions give an equilibrium. -/
theorem equilibrium_of_reply {C : ℕ → ℕ} {opt : ℕ → ℕ} (h : ReplyData n b C opt) :
    IsEquilibrium n b (stratK n opt) (thr n C) := by
  have hS : ∀ c ∈ Icc 1 n, opt (n - c) ≤ b := fun c hc =>
    h.le_b _ (by have := mem_Icc.1 hc; omega)
  refine ⟨pureOf_strat hS, thr_strat C, ?_, ?_⟩
  · intro σ' hσ'
    refine (payoff_le_BR _ hσ').trans (le_of_eq ?_)
    unfold stratK
    rw [payoff_pureOf _ hS, BR]
    refine sum_congr rfl fun c hc => ?_
    have hc' := mem_Icc.1 hc
    apply le_antisymm
    · unfold Mx
      refine sup'_le _ _ fun o ho => ?_
      have ho' : o ≤ b := by simp at ho; omega
      rw [D_thr_gain h.Cle ho' hc, D_thr_gain h.Cle (hS c hc) hc]
      exact_mod_cast h.best _ (by omega) o ho'
    · exact D_le_Mx _ (mem_range.2 (by have := hS c hc; omega)) c
  · intro γ' hγ'
    rw [← sub_nonneg, payoff_sub]
    refine sum_nonneg fun s hs => sum_nonneg fun j hj => ?_
    rw [H_stratK opt hj]
    have hj' := mem_Icc.1 hj
    have hγ1 := hγ' s hs j hj
    have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
    by_cases hcall : n - j < C s
    · have e : thr n C s j = 1 := by simp [thr, hcall]
      rw [e]
      have m1 : cntK n opt s (· < n - j) ≤ cntK n opt s (· + 1 < C s) :=
        cntK_mono opt s fun k hk => by omega
      have m2 : cntK n opt s (C s ≤ ·) ≤ cntK n opt s (n - j < ·) :=
        cntK_mono opt s fun k hk => by omega
      have key : s * cntK n opt s (· < n - j) ≤ (s + 2) * cntK n opt s (n - j < ·) :=
        (Nat.mul_le_mul_left s m1).trans ((h.call s hs (by omega)).trans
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
        (Nat.mul_le_mul_left _ m2).trans ((h.fold s hs (by omega)).trans
          (Nat.mul_le_mul_left s m1))
      have key' : (s + 2 : ℚ) * cntK n opt s (n - j < ·) ≤ s * cntK n opt s (· < n - j) := by
        exact_mod_cast key
      nlinarith

theorem pure_of_reply {C : ℕ → ℕ} {opt : ℕ → ℕ} (h : ReplyData n b C opt) :
    HasPureEquilibrium n b :=
  ⟨_, _, pureOf_pure _, thr_pure C, equilibrium_of_reply h⟩

/-! ### Necessity -/

lemma cdiv_le_iff {m d x : ℕ} (hd : 0 < d) : cdiv m d ≤ x ↔ m ≤ d * x := by
  unfold cdiv; rw [Nat.div_le_iff_le_mul_add_pred hd]; omega

lemma le_mul_cdiv (m : ℕ) {d : ℕ} (hd : 0 < d) : m ≤ d * cdiv m d :=
  (cdiv_le_iff hd).1 le_rfl

lemma cdiv_of_dvd {m d : ℕ} (hd : 0 < d) (h : d ∣ m) : cdiv m d = m / d := by
  obtain ⟨q, rfl⟩ := h
  unfold cdiv
  rw [Nat.mul_div_cancel_left q hd, show d * q + d - 1 = (d - 1) + d * q by omega,
    Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega)]; simp

/-- The thresholds `C s = ⌈m/(s+2)⌉` at the level `m`. -/
def lvlC (m : ℕ) : ℕ → ℕ := fun s => cdiv m (s + 2)

/-- The data of an equilibrium in pure strategies as in Lemma 5, at the level `m`. -/
def EqData (n b m : ℕ) (opt : ℕ → ℕ) : Prop :=
  ReplyData n b (lvlC m) opt ∧ ∃ s ∈ Icc 1 b, (s + 2) ∣ m

lemma cnt_le (γ : ℕ → ℕ → ℚ) (s : ℕ) : cnt n γ s ≤ n := by
  unfold cnt; exact (card_filter_le _ _).trans (by simp)

/-- Lemma 5 with Lemma 3, necessity. -/
theorem eqData_of_pure (hb : 1 ≤ b) (h : HasPureEquilibrium n b) : ∃ m opt, EqData n b m opt := by
  obtain ⟨σ, γ, hσp, hγp, hσ, hγ, h1, h2⟩ := h
  obtain ⟨S, hSb, hSeq⟩ := pure_eq_pureOf hσ hσp
  set opt : ℕ → ℕ := fun k => S (n - k) with hopt
  have hσS : ∀ γ', payoff n b σ γ' = payoff n b (stratK n opt) γ' := fun γ' =>
    payoff_congr1 γ' fun c hc o ho => by
      rw [hSeq c hc o ho]; unfold stratK
      simp only [pureOf, hopt]; rw [show n - (n - c) = c by have := mem_Icc.1 hc; omega]
  have hS : ∀ c ∈ Icc 1 n, opt (n - c) ≤ b := fun c hc => by
    simp only [hopt, show n - (n - c) = c by have := mem_Icc.1 hc; omega]; exact hSb c hc
  -- the value
  have hv1 : BR n b γ ≤ payoff n b σ γ := by
    obtain ⟨σ', hσ', -, he⟩ := exists_pure_BR (n := n) (b := b) γ
    rw [← he]; exact h1 σ' hσ'
  set cn := cnt n γ with hcn
  have hBR1 : BR n b (thr n cn) ≤ BR n b γ := by
    refine sum_le_sum fun c hc => sup'_le _ _ fun o ho => ?_
    refine le_trans ?_ (D_le_Mx γ ho c)
    by_cases h0 : o = 0
    · subst h0; simp [D_zero]
    · exact D_thr_le hγp hγ (mem_Icc.2 ⟨by omega, by simp at ho; omega⟩) hc
  have hne : (Icc 1 b).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hb⟩⟩
  set m := (Icc 1 b).inf' hne (fun s => (s + 2) * cn s) with hm
  obtain ⟨s0, hs0, hms0⟩ := exists_mem_eq_inf' hne (fun s => (s + 2) * cn s)
  rw [← hm] at hms0
  have hmle : ∀ s ∈ Icc 1 b, m ≤ (s + 2) * cn s := fun s hs => inf'_le _ hs
  set C := lvlC m with hC
  have hCcn : ∀ s ∈ Icc 1 b, C s ≤ cn s := fun s hs =>
    (cdiv_le_iff (by omega)).2 (hmle s hs)
  have hCn : ∀ s ∈ Icc 1 b, C s ≤ n := fun s hs => (hCcn s hs).trans (cnt_le γ s)
  have hBR2 : BR n b (thr n C) ≤ BR n b (thr n cn) := by
    refine sum_le_sum fun c hc => sup'_le _ _ fun o ho => ?_
    by_cases h0 : o = 0
    · subst h0; rw [D_zero]; exact Mx_nonneg _ c
    have ho' : o ∈ Icc 1 b := mem_Icc.2 ⟨by omega, by simp at ho; omega⟩
    rw [D_thr C (by omega) (hCn o ho') hc]
    set k := n - c
    have hmC : m ≤ (o + 2) * C o := le_mul_cdiv m (by omega)
    by_cases hk : C o ≤ k
    · refine le_trans ?_ (D_le_Mx (o := s0) _ (mem_range.2 (by have := (mem_Icc.1 hs0).2; omega)) c)
      rw [D_thr cn (mem_Icc.1 hs0).1 (cnt_le γ s0) hc]
      have := gC_ge_bluff (cn s0) s0 k
      have e : gC (C o) o k = 2 * (k : ℤ) - (o + 2) * C o := by unfold gC; rw [ite_T hk]
      have hmC' : (m : ℤ) ≤ (o + 2) * C o := by exact_mod_cast hmC
      have hms0' : (m : ℤ) = (s0 + 2) * cn s0 := by exact_mod_cast hms0
      exact_mod_cast (show gC (C o) o k ≤ gC (cn s0) s0 k by rw [e]; linarith)
    · refine le_trans ?_ (D_le_Mx _ ho c)
      rw [D_thr cn (mem_Icc.1 ho').1 (cnt_le γ o) hc]
      have := gC_ge_value (cn o) o k
      have e : gC (C o) o k = (o : ℤ) * ((C o : ℤ) - 1 - 2 * k) := by unfold gC; rw [ite_F hk]
      have hc1 : (C o : ℤ) ≤ cn o := by exact_mod_cast hCcn o ho'
      exact_mod_cast (show gC (C o) o k ≤ gC (cn o) o k by
        rw [e]; nlinarith)
  have hv2 := h2 _ (thr_strat (b := b) (n := n) C)
  have hv3 := payoff_le_BR (thr n C) hσ
  have hBR1' : BR n b (thr n cn) ≤ BR n b γ := hBR1
  have heq : payoff n b σ (thr n C) = BR n b (thr n C) := by linarith
  have hval : payoff n b (stratK n opt) (thr n C) ≤ payoff n b (stratK n opt) γ := by
    rw [← hσS, ← hσS]; linarith
  rw [hσS] at heq
  refine ⟨m, opt, ⟨⟨fun k hk => ?_, ?_, hCn, ?_, ?_⟩, s0, hs0, ?_⟩⟩
  · simp only [hopt]; exact hSb _ (mem_Icc.2 ⟨by omega, by omega⟩)
  · -- each card takes a best option
    unfold stratK at heq
    rw [payoff_pureOf _ hS, BR] at heq
    have hle : ∀ c ∈ Icc 1 n, D n (thr n C) (opt (n - c)) c ≤ Mx n b (thr n C) c := fun c hc =>
      D_le_Mx _ (mem_range.2 (by have := hS c hc; omega)) c
    have heq' := (sum_eq_sum_iff_of_le hle).1 heq
    intro k hk o ho
    have hc : n - k ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    have e1 := heq' _ hc
    have e2 := D_le_Mx (n := n) (thr n C) (mem_range.2 (show o < b + 1 by omega)) (n - k)
    rw [← e1, D_thr_gain hCn ho hc, D_thr_gain hCn (hS _ hc) hc,
      show n - (n - k) = k by omega] at e2
    exact_mod_cast e2
  · -- the lowest calling card
    intro s hs hC1
    rw [← hC] at hC1 ⊢
    have hCs := hCn s hs
    set j := n + 1 - C s with hjdef
    have hj : j ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by have := hCn s hs; omega⟩
    have hdev := payoff_upd (stratK n opt) (thr n C) hs hj 0
    have hle := h2 _ (upd_strat (thr_strat C) s j le_rfl zero_le_one)
    rw [hσS, hσS] at hle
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
    intro s hs hCs
    rw [← hC] at hCs ⊢
    set j := n - C s with hjdef
    have hj : j ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
    have hdev := payoff_upd (stratK n opt) (thr n C) hs hj 1
    have hle := h2 _ (upd_strat (thr_strat C) s j zero_le_one le_rfl)
    rw [hσS, hσS] at hle
    have e : thr n C s j = 0 := by simp only [thr]; rw [ite_F (by omega)]
    rw [e, H_stratK opt hj, show n - j = C s by omega] at hdev
    have key : (s + 2 : ℚ) * cntK n opt s (C s < ·) ≤ s * cntK n opt s (· < C s) := by
      linarith
    exact_mod_cast key
  · rw [hms0]; exact Dvd.intro _ rfl

end Newman
