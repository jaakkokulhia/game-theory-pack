import KuhnLean.VNOpen.AllOptA

/-!
# All optimal strategies with raises, part B: best plans and allowed plans

The second part of the proof of the theorem on all optimal strategies (label `oq:thm:allopt`), for
both players at once; see `AllOptA.lean` for the notation.

* `Allowed`: the plans that the conditions allow with a hand.
* `best_of_allowed`: against a strategy that satisfies the conditions, the allowed plans are best.
* `allowed_of_best`: against the strategy of the theorem on raises, only the allowed plans are best.
* `conds_of_best`: if the part `Pre` of the conditions holds and the strategy of the theorem on
  raises is a best reply, then all the conditions hold.
-/

open MeasureTheory

noncomputable section

set_option linter.unusedSectionVars false

namespace VNOpen.Raise.AllOptAux

variable {K r : ℕ} {s : ℕ → ℝ} {b k : ℕ → ℝ → ℝ} {G : ℕ → Bool → ℝ → ℝ}

/-! ## Plans -/

/-- The plans `(j, e)` of a player who faces the bets with the parity `r`. -/
def Legal (K r j : ℕ) (e : Bool) : Prop := j ≤ K + 1 ∧ j % 2 = r ∧ (j = 0 → e = true)

/-- The plans `(j, e)` that the conditions allow with the hand `x`. -/
structure Allowed (K r : ℕ) (s : ℕ → ℝ) (x : ℝ) (j : ℕ) (e : Bool) : Prop where
  start : r = 0 → x < t s K 0 → j ≠ 0
  bets : ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → t s K (ℓ + 1) < x → ℓ + 1 < j
  calls : ∀ ℓ, ℓ ≤ K → ℓ % 2 = r → t s K ℓ < x → x < t s K (ℓ + 1) → j = ℓ ∧ e = true
  no_call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → x < t s K (ℓ - 1) → ¬(j = ℓ ∧ e = true)

section chains

variable (hs : Stakes K s) (T : Table K r s G)

include hs T

/-- With a hand below `t_j` betting as a bluff is as good as folding, and calling is not better. -/
lemma chain_low {j : ℕ} (hj : j % 2 = r) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ t s K j) (i : ℕ) :
    j + 2 * i ≤ K + 1 →
      G (j + 2 * i) false x = G j false x ∧ G (j + 2 * i) true x ≤ G j false x := by
  have key : j + 2 * i ≤ K + 1 → G (j + 2 * i) false x = G j false x := by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro h
      rw [← ih (by omega), show j + 2 * (i + 1) = j + 2 * i + 2 by ring]
      exact T.bet_le _ (by omega) (by omega) x hx (hx1.trans (t_mono hs (by omega) (by omega)))
  intro h
  refine ⟨key h, ?_⟩
  rw [← key h]
  rcases h.lt_or_eq with h1 | h1
  · exact T.call_le _ (by omega) (by omega) x hx (hx1.trans (t_mono hs (by omega) (by omega)))
  · rw [h1]
    exact (T.last (by omega) x).le

lemma low_false {j j' : ℕ} (hj : j % 2 = r) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ t s K j) (h : j ≤ j')
    (h' : j' ≤ K + 1) (hj' : j' % 2 = r) : G j' false x = G j false x := by
  obtain ⟨i, rfl⟩ : ∃ i, j' = j + 2 * i := ⟨(j' - j) / 2, by omega⟩
  exact (chain_low hs T hj hx hx1 i h').1

lemma low_le {j j' : ℕ} (hj : j % 2 = r) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ t s K j) (h : j ≤ j')
    (h' : j' ≤ K + 1) (hj' : j' % 2 = r) (e : Bool) : G j' e x ≤ G j false x := by
  obtain ⟨i, rfl⟩ : ∃ i, j' = j + 2 * i := ⟨(j' - j) / 2, by omega⟩
  have := chain_low hs T hj hx hx1 i h'
  cases e
  · exact this.1.le
  · exact this.2

/-- With a hand above `t_m` calling a bet before the `m`th one is worse than calling the `m`th. -/
lemma chain_high {m : ℕ} (hm : m ≤ K) (hmr : m % 2 = r) {x : ℝ} (hx : t s K m ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) : ∀ j, j + 2 * (n + 1) = m → G j true x < G m true x := by
  have step : ∀ j, j + 2 ≤ m → j % 2 = r → G j true x < G (j + 2) true x := by
    intro j hj hjr
    have h1 := t_mono hs hj (by omega)
    have e := T.both j (by omega) hjr x (h1.trans hx) hx1
    have h2 := t_step hs (ℓ := j + 1) (by omega)
    have h3 := hs.d_pos (ℓ := j + 1) (by omega) (by omega)
    have h4 := hs.lt j (by omega)
    have h5 := hs.lt (j + 1) (by omega)
    have h6 : 0 < d s (j + 1) * (t s K (j + 2) - t s K (j + 1)) := mul_pos h3 (by linarith)
    have h7 : 0 ≤ (s (j + 2) - s j) * (x - t s K (j + 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  induction n with
  | zero =>
    intro j hj
    have := step j (by omega) (by omega)
    rwa [show j + 2 = m by omega] at this
  | succ n ih =>
    intro j hj
    exact (step j (by omega) (by omega)).trans (ih (j + 2) (by omega))

lemma high_lt {m j : ℕ} (hm : m ≤ K) (hmr : m % 2 = r) {x : ℝ} (hx : t s K m ≤ x) (hx1 : x ≤ 1)
    (hj : j < m) (hjr : j % 2 = r) (e : Bool) : G j e x < G m true x := by
  have h := chain_high hs T hm hmr hx hx1 ((m - j) / 2 - 1) j (by omega)
  cases e
  · have h1 := t_mono hs hj.le (by omega)
    have e := T.call_ge j (by omega) hjr x (h1.trans hx) hx1
    have h2 : 0 ≤ s j * (x - t s K j) := mul_nonneg (hs.s_pos (by omega)).le (by linarith)
    linarith
  · exact h

lemma high_le {m j : ℕ} (hm : m ≤ K) (hmr : m % 2 = r) {x : ℝ} (hx : t s K m ≤ x) (hx1 : x ≤ 1)
    (hj : j ≤ m) (hjr : j % 2 = r) (e : Bool) : G j e x ≤ G m true x := by
  rcases hj.lt_or_eq with h | rfl
  · exact (high_lt hs T hm hmr hx hx1 h hjr e).le
  · cases e
    · have e := T.call_ge j hm hmr x hx hx1
      have h2 : 0 ≤ s j * (x - t s K j) := mul_nonneg (hs.s_pos hm).le (by linarith)
      linarith
    · exact le_rfl

end chains

/-! ## Allowed plans are best -/

/-- **Allowed plans are best** against a strategy that satisfies the conditions. -/
theorem best_of_allowed (hs : Stakes K s) (hr : r < 2) (T : Table K r s G) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (hne : ∀ ℓ ≤ K, x ≠ t s K ℓ) {j : ℕ} {e : Bool} (hl : Legal K r j e)
    (ha : Allowed K r s x j e) {j' : ℕ} {e' : Bool} (hl' : Legal K r j' e') :
    G j' e' x ≤ G j e x := by
  obtain ⟨l1, l2, l3⟩ := hl
  obtain ⟨l1', l2', l3'⟩ := hl'
  rcases locate hs hx1 hne with h | ⟨m, hm, h, h'⟩
  · -- below `t_0`
    have hxr : x ≤ t s K r := h.le.trans (t_mono hs (by omega) (by have := hs.one_le; omega))
    have hrr : r % 2 = r := by omega
    have e1 := low_le hs T hrr hx.le hxr (by omega) l1' l2' e'
    have e2 := low_false hs T hrr hx.le hxr (show r ≤ j by omega) l1 l2
    refine e1.trans ?_
    rw [← e2]
    cases e
    · exact le_rfl
    · rcases Nat.lt_or_ge K j with hj | hj
      · rw [show j = K + 1 by omega]
        exact (T.last (by omega) x).ge
      · exfalso
        have hj0 : j ≠ 0 := by
          rintro rfl
          exact ha.start (by omega) h rfl
        exact ha.no_call j (by omega) hj l2
          (h.trans_le (t_mono hs (by omega) (by omega))) ⟨rfl, rfl⟩
  · by_cases hmr : m % 2 = r
    · -- the hand calls the `m`th bet
      obtain ⟨rfl, rfl⟩ := ha.calls m hm hmr h h'
      rcases Nat.lt_or_ge j j' with hj | hj
      · have e1 := low_le hs T (j := j + 2) (by omega) hx.le
          (h'.le.trans (t_mono hs (by omega) (by omega))) (show j + 2 ≤ j' by omega) l1' l2' e'
        exact e1.trans (T.bet_mid j (by omega) hmr x h.le h'.le)
      · exact high_le hs T hm hmr h.le hx1.le hj l2' e'
    · -- the hand faces the `(m+1)`th bet
      have hmr' : (m + 1) % 2 = r := by omega
      have hmj : m + 1 ≤ j := by
        rcases Nat.eq_zero_or_pos m with rfl | h0
        · omega
        · have := ha.bets (m - 1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel h0])
          omega
      have e2 := low_false hs T hmr' hx.le h'.le hmj l1 l2
      have e3 : G (m + 1) false x ≤ G j e x := by
        rw [← e2]
        cases e
        · exact le_rfl
        · rcases Nat.lt_or_ge K j with hj | hj
          · rw [show j = K + 1 by omega]
            exact (T.last (by omega) x).ge
          · rcases hmj.lt_or_eq with hj1 | rfl
            · exfalso
              exact ha.no_call j (by omega) hj l2
                (h'.trans_le (t_mono hs (by omega) (by omega))) ⟨rfl, rfl⟩
            · exact (T.call_eq (m + 1) (by omega) hj hmr' x (by simpa using h.le) h'.le).ge
      refine le_trans ?_ e3
      rcases Nat.lt_or_ge j' (m + 1) with hj | hj
      · have h0 : 1 ≤ m := by
          by_contra h0
          omega
        have e4 := high_le hs T (m := m - 1) (by omega) (by omega)
          ((t_mono hs (by omega) (by omega)).trans h.le) hx1.le (show j' ≤ m - 1 by omega) l2' e'
        refine e4.trans ?_
        have e5 := T.bet_ge (m - 1) (by omega) (by omega) x
          (by rw [Nat.sub_add_cancel h0]; exact h.le)
          (by rw [show m - 1 + 2 = m + 1 by omega]; exact h'.le)
        rw [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel h0] at e5
        have h6 : 0 ≤ d s m * (x - t s K m) := mul_nonneg (hs.d_pos h0 hm).le (by linarith)
        linarith
      · exact low_le hs T hmr' hx.le h'.le hj l1' l2' e'

/-! ## Best plans are allowed -/

/-- Strict preferences against the strategy of the theorem on raises. -/
structure Strict (K r : ℕ) (s : ℕ → ℝ) (G : ℕ → Bool → ℝ → ℝ) : Prop where
  call0 : r = 0 → ∀ x, 0 ≤ x → x < t s K 0 → G 0 true x < G 0 false x
  call1 : r = 1 → ∀ x, 0 ≤ x → x < t s K 0 → G 1 true x < G 1 false x
  call : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, 0 ≤ x → x < t s K (ℓ - 2) →
    G ℓ true x < G ℓ false x
  bet : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, t s K ℓ < x → x < t s K (ℓ + 1) →
    G (ℓ + 2) false x < G ℓ true x

lemma strict (hs : Stakes K s) (hr : r < 2) (hw : Wt K b k) (he : Explicit K r s b k)
    (hg : Gn K r s b k G) : Strict K r s G := by
  have hc := he.conds hs hr hw
  have T := table hs hr hw hc hg
  -- the difference of the gains of calling and folding at two hands
  have hdiff : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, 0 ≤ x → x ≤ 1 →
      G ℓ true x - G ℓ false x = 2 * s ℓ * (P (b ℓ) x - P (b ℓ) (t s K (ℓ - 1))) := by
    intro ℓ h1 h2 h3 x hx hx1
    have h4 := t_le_one hs (ℓ := ℓ - 1) (by omega)
    have h5 := t_pos hs (ℓ := ℓ - 1) (by omega)
    have e1 := hg.call ℓ h1 h2 h3 x hx hx1
    have e2 := hg.call ℓ h1 h2 h3 _ h5.le h4
    have e3 := T.call_eq ℓ h1 h2 h3 _ le_rfl (t_mono hs (by omega) (by omega))
    linarith
  refine ⟨fun h0 x hx hx1 => ?_, fun h0 x hx hx1 => ?_, fun ℓ h1 h2 h3 x hx hx1 => ?_,
    fun ℓ h2 h3 x hx hx1 => ?_⟩
  · have := hg.call0 h0 x hx (hx1.le.trans (t_le_one hs (by omega)))
    linarith
  · have e := hdiff 1 le_rfl hs.one_le (by omega) x hx (hx1.le.trans (t_le_one hs (by omega)))
    rw [hc.pre.b_low hs hr hw h0 hx hx1.le, Nat.sub_self,
      hc.pre.b_low hs hr hw h0 (hx.trans hx1.le) le_rfl] at e
    have : 0 < s 1 * (t s K 0 - x) := mul_pos (hs.s_pos hs.one_le) (by linarith)
    linarith
  · have e := hdiff ℓ (by omega) h2 h3 x hx (hx1.le.trans (t_le_one hs (by omega)))
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    simp only [show m + 2 - 2 = m from rfl, show m + 2 - 1 = m + 1 from rfl] at *
    have h6 := t_lt_y' hs (ℓ := m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h6
    rw [he.b_low hs hr hw (ℓ := m + 1) (by omega) (by omega) (by omega) hx (hx1.le.trans h6.le),
      he.b_bluffs hs hr hw (ℓ := m + 1) (by omega) (by omega) (by omega)] at e
    have : 0 < s (m + 2) * β s K (m + 2) := mul_pos (hs.s_pos h2) (β_pos hs (by omega) h2)
    rw [show m + 1 + 1 = m + 2 from rfl] at e
    linarith
  · have hx0 : 0 ≤ x := (t_pos hs (by omega)).le.trans hx.le
    have hx2 : x ≤ 1 := hx1.le.trans (t_le_one hs (by omega))
    have e1 := bet_eq hs hr hw hc hg h2 h3 hx0 hx2
    have e2 := T.call_ge ℓ h2.le h3 x hx.le hx2
    have h4 := hs.s_pos h2.le
    have h5 : 0 < s ℓ * (x - t s K ℓ) := mul_pos h4 (by linarith)
    rcases le_total x (c s K (ℓ + 1)) with hcx | hcx
    · rw [he.k_low hs hr hw (by omega) (by omega) (by omega) hx0 hcx] at e1
      linarith
    · rw [he.k_high hs hr hw (by omega) (by omega) (by omega) hcx
        (hx1.le.trans (t_step hs (by omega)).le)] at e1
      have e3 := t_sub_c' hs h2
      have h6 : 0 < (s (ℓ + 1) - s ℓ) * (t s K (ℓ + 1) - x) :=
        mul_pos (by linarith [hs.lt ℓ h2]) (by linarith)
      linarith

/-- **Best plans are allowed** against the strategy of the theorem on raises. -/
theorem allowed_of_best (hs : Stakes K s) (hr : r < 2) (T : Table K r s G) (S : Strict K r s G)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hne : ∀ ℓ ≤ K, x ≠ t s K ℓ) {j : ℕ} {e : Bool}
    (hl : Legal K r j e) (hb : ∀ j' e', Legal K r j' e' → G j' e' x ≤ G j e x) :
    Allowed K r s x j e := by
  obtain ⟨l1, l2, l3⟩ := hl
  have hK := hs.one_le
  rcases locate hs hx1 hne with h | ⟨m, hm, h, h'⟩
  · -- below `t_0`
    have hlt : ∀ ℓ ≤ K + 1, x < t s K ℓ := fun ℓ hℓ => h.trans_le (t_mono hs (by omega) hℓ)
    refine ⟨fun h0 _ hj => ?_, fun ℓ h2 _ h4 => ?_, fun ℓ h2 _ h4 _ => ?_,
      fun ℓ h1 h2 h3 _ h5 => ?_⟩
    · subst hj
      obtain rfl := l3 rfl
      have h5 := S.call0 h0 x hx.le h
      have h6 := T.bet_le 0 (by omega) (by omega) x hx.le h.le
      have h7 := hb 2 false ⟨by omega, by omega, by simp⟩
      simp only [zero_add] at h6
      linarith
    · linarith [hlt (ℓ + 1) (by omega)]
    · linarith [hlt ℓ (by omega)]
    · obtain ⟨rfl, rfl⟩ := h5
      have h7 := hb j false ⟨by omega, by omega, by omega⟩
      rcases h1.lt_or_eq with h8 | rfl
      · linarith [S.call j (by omega) h2 h3 x hx.le (hlt _ (by omega))]
      · linarith [S.call1 (by omega) x hx.le h]
  · by_cases hmr : m % 2 = r
    · -- the only best plan is to call the `m`th bet
      have hlm : G m true x ≤ G j e x := hb m true ⟨by omega, hmr, fun _ => rfl⟩
      have hj : j = m ∧ e = true := by
        rcases lt_trichotomy j m with hj | rfl | hj
        · exact absurd (high_lt hs T hm hmr h.le hx1.le hj l2 e) (not_lt.2 hlm)
        · refine ⟨rfl, ?_⟩
          cases e
          · exfalso
            have e1 := T.call_ge j hm hmr x h.le hx1.le
            have h2 : 0 < s j * (x - t s K j) := mul_pos (hs.s_pos hm) (by linarith)
            linarith
          · rfl
        · exfalso
          have e1 := low_le hs T (j := m + 2) (by omega) hx.le
            (h'.le.trans (t_mono hs (by omega) (by omega))) (show m + 2 ≤ j by omega) l1 l2 e
          have e2 := S.bet m (by omega) hmr x h h'
          linarith
      obtain ⟨rfl, rfl⟩ := hj
      refine ⟨fun _ h0 _ => ?_, fun ℓ h2 h3 h4 => ?_, fun ℓ h2 h3 h4 h5 => ?_,
        fun ℓ h1 h2 h3 h4 h5 => ?_⟩
      · linarith [t_mono hs (Nat.zero_le j) (by omega)]
      · have := lt_of_t_lt hs (by omega) (h4.trans h')
        omega
      · have h6 := lt_of_t_lt hs (by omega) (h4.trans h')
        have h7 := lt_of_t_lt hs (by omega) (h.trans h5)
        exact ⟨by omega, rfl⟩
      · have := lt_of_t_lt hs (by omega) (h.trans h4)
        omega
    · -- the hand faces the `(m+1)`th bet
      have hmr' : (m + 1) % 2 = r := by omega
      have hlm : G (m + 1) false x ≤ G j e x := hb (m + 1) false ⟨by omega, hmr', by omega⟩
      have hmj : m < j := by
        by_contra hj
        have h0 : 1 ≤ m := by omega
        have e4 := high_le hs T (m := m - 1) (by omega) (by omega)
          ((t_mono hs (by omega) (by omega)).trans h.le) hx1.le (show j ≤ m - 1 by omega) l2 e
        have e5 := T.bet_ge (m - 1) (by omega) (by omega) x
          (by rw [Nat.sub_add_cancel h0]; exact h.le)
          (by rw [show m - 1 + 2 = m + 1 by omega]; exact h'.le)
        rw [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel h0] at e5
        have h6 : 0 < d s m * (x - t s K m) := mul_pos (hs.d_pos h0 hm) (by linarith)
        linarith
      refine ⟨fun _ h0 _ => ?_, fun ℓ h2 h3 h4 => ?_, fun ℓ h2 h3 h4 h5 => ?_,
        fun ℓ h1 h2 h3 h4 h5 => ?_⟩
      · linarith [t_mono hs (Nat.zero_le m) (by omega)]
      · have := lt_of_t_lt hs (by omega) (h4.trans h')
        omega
      · have h6 := lt_of_t_lt hs (by omega) (h4.trans h')
        have h7 := lt_of_t_lt hs (by omega) (h.trans h5)
        omega
      · obtain ⟨rfl, rfl⟩ := h5
        have h6 := lt_of_t_lt hs (by omega) (h.trans h4)
        have h7 := hb j false ⟨by omega, by omega, by omega⟩
        have h8 := S.call j (by omega) h2 h3 x hx.le (h'.trans_le (t_mono hs (by omega) (by omega)))
        linarith

/-! ## The conditions from best replies -/

/-- The consequences of "the strategy of the theorem on raises is a best reply" that are used: what
the other player's gains satisfy at the hands with which that strategy folds, calls, bets and
bluffs. -/
structure Best (K r : ℕ) (s : ℕ → ℝ) (G : ℕ → Bool → ℝ → ℝ) : Prop where
  fold_call : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, t s K (ℓ - 1) ≤ x → x ≤ y s K (ℓ + 1) →
    G ℓ true x ≤ G ℓ false x
  call_fold : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ℓ % 2 = r → ∀ x, c s K ℓ ≤ x → x ≤ t s K ℓ →
    G ℓ false x ≤ G ℓ true x
  call_bet : ∀ ℓ, ℓ < K → ℓ % 2 = r → ∀ x, t s K ℓ ≤ x → x ≤ t s K (ℓ + 1) →
    G (ℓ + 2) false x ≤ G ℓ true x
  bet_call : ∀ ℓ, ℓ < K → ℓ % 2 = r →
    G ℓ true (t s K (ℓ + 1)) ≤ G (ℓ + 2) false (t s K (ℓ + 1))
  fold_bluff : ∀ ℓ, 1 ≤ ℓ → ℓ < K → ℓ % 2 = r →
    G (ℓ + 2) false (y s K (ℓ + 1)) ≤ G ℓ false (y s K (ℓ + 1))
  bluff_fold : ∀ ℓ, 1 ≤ ℓ → ℓ < K → ℓ % 2 = r →
    G ℓ false (y s K (ℓ + 1)) ≤ G (ℓ + 2) false (y s K (ℓ + 1))
  bluff_check : r = 0 → G 0 true (t s K 0) ≤ G 2 false (t s K 0)

section best

variable (hs : Stakes K s) (hr : r < 2) (hw : Wt K b k) (hp : Pre K r s b k) (hg : Gn K r s b k G)
  (hb : Best K r s G)

include hs hr hw hp hg hb

/-- The bluffs for the `ℓ`th bet have measure `β_ℓ`. -/
lemma Best.bluffs {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) (h3 : ℓ % 2 = r) :
    P (b ℓ) (t s K (ℓ - 1)) = β s K ℓ := by
  have hty := t_lt_y' hs h1 h2
  have hyc := y_le_c hs h1 h2
  have hct := c_lt_t hs h1 h2
  have ht1 := t_le_one hs (ℓ := ℓ) (by omega)
  have ht0 := t_pos hs (ℓ := ℓ - 1) (by omega)
  have hmid := hp.b_mid hs hr hw h1 h2 h3
  have hy : P (b ℓ) (y s K (ℓ + 1)) = P (b ℓ) (t s K (ℓ - 1)) := by
    have e1 := (hw.ub ℓ).P_mono hty.le
    have e2 := (hw.ub ℓ).P_mono (hyc.trans hct.le)
    linarith
  have e1 := hg.call ℓ h1 h2 h3 (y s K (ℓ + 1)) (by linarith) (by linarith)
  have e2 := hg.call ℓ h1 h2 h3 (t s K ℓ) (by linarith) ht1
  have f1 := hb.fold_call ℓ h1 h2 h3 _ hty.le le_rfl
  have f2 := hb.call_fold ℓ h1 h2 h3 _ hct.le le_rfl
  rw [hp.b_total hs hr hw h1 h2 h3] at e1 e2
  rw [hy] at e1
  rw [hmid] at e2
  have e3 := sig_mul_β hs h1 h2
  have h4 := hs.sig_pos h1 h2
  have e4 : sig s ℓ * P (b ℓ) (t s K (ℓ - 1)) = sig s ℓ * β s K ℓ := by
    rw [e3]
    unfold sig d
    linarith
  exact mul_left_cancel₀ h4.ne' e4

/-- The difference of the gains of two hands. -/
lemma Best.bet_diff {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) {x x' : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hx' : 0 ≤ x') (hx1' : x' ≤ 1) :
    (G (ℓ + 2) false x - G ℓ false x) - (G (ℓ + 2) false x' - G ℓ false x') =
      2 * s (ℓ + 1) * (P (k (ℓ + 1)) x - P (k (ℓ + 1)) x') := by
  rw [hg.bet ℓ h2 h3 x hx hx1, hg.bet ℓ h2 h3 x' hx' hx1']
  ring

/-- With the hand `t_ℓ` betting and folding to the next bet is as good as folding. -/
lemma Best.bet_zero {ℓ : ℕ} (h2 : ℓ < K) (h3 : ℓ % 2 = r) :
    G (ℓ + 2) false (t s K ℓ) = G ℓ false (t s K ℓ) := by
  have ht1 := t_le_one hs (ℓ := ℓ) (by omega)
  have ht0 := t_pos hs (ℓ := ℓ) (by omega)
  rcases Nat.eq_zero_or_pos ℓ with rfl | h1
  · have e1 := hg.call0 (by omega) _ ht0.le ht1
    have e2 := hb.bluff_check (by omega)
    have e3 := hb.call_bet 0 h2 h3 _ le_rfl (t_step hs (by omega)).le
    simp only [zero_add] at e3 ⊢
    linarith
  · have hty := t_lt_y' hs h1 h2.le
    have hyc := y_le_c hs h1 h2.le
    have hct := c_lt_t hs h1 h2.le
    have ht0' := t_pos hs (ℓ := ℓ - 1) (by omega)
    have e1 := Best.bet_diff hs hr hw hp hg hb h2 h3 ht0.le ht1 (x' := y s K (ℓ + 1)) (by linarith)
      (by linarith)
    rw [hp.k_low hs hr hw h2 h3 ht0.le le_rfl,
      hp.k_low hs hr hw h2 h3 (x := y s K (ℓ + 1)) (by linarith) (by linarith)] at e1
    have e2 := hb.fold_bluff ℓ h1 h2 h3
    have e3 := hb.bluff_fold ℓ h1 h2 h3
    linarith

/-- **The conditions from best replies.** -/
theorem conds_of_best : Conds K r s b k where
  low := hp.low
  high := hp.high
  mid := hp.mid
  faced ℓ h1 h2 h3 := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hm : m < K := by omega
    have hmr : m % 2 = r := by omega
    have hsp := hs.s_pos h2
    have htt := t_step hs (ℓ := m) (by omega)
    have ht0 := t_pos hs (ℓ := m) (by omega)
    have ht1 := t_le_one hs (ℓ := m + 1) (by omega)
    -- the gain of the call
    have hcall : ∀ x, t s K m ≤ x → x ≤ 1 → G m true x - G m false x = 2 * s m * (x - t s K m) :=
      fun x hx hx1 => call_high hs hr hw hp hg hm.le hmr
        (fun h => Best.bluffs hs hr hw hp hg hb h hm.le hmr) hx hx1
    have hzero := Best.bet_zero hs hr hw hp hg hb hm hmr
    have hmid := hcall (t s K (m + 1)) htt.le ht1
    have h4 := hb.call_bet m hm hmr _ htt.le le_rfl
    have h5 := hb.bet_call m hm hmr
    have hint : ∀ z, t s K m ≤ z → z ≤ t s K (m + 1) →
        s m * (t s K (m + 1) - z) ≤
          s (m + 1) * (P (k (m + 1)) (t s K (m + 1)) - P (k (m + 1)) z) := by
      intro z hz hz1
      have e1 := Best.bet_diff hs hr hw hp hg hb hm hmr (x := t s K (m + 1)) (x' := z) (by linarith)
        ht1 (by linarith) (by linarith)
      have e2 := hcall z hz (by linarith)
      have e3 := hb.call_bet m hm hmr z hz hz1
      linarith
    refine ⟨hp.bets _ h1 h2 h3, hp.calls _ h1 h2 h3, hp.no_call _ h1 h2 h3, fun z hz hz1 => ?_,
      ?_, ?_⟩
    · simp only [Nat.add_sub_cancel] at hz ⊢
      rw [(hw.uk _).integral_eq]
      have := hint z hz hz1
      rw [div_mul_eq_mul_div, div_le_iff₀ hsp]
      linarith
    · simp only [Nat.add_sub_cancel]
      rw [(hw.uk _).integral_eq]
      have e1 := Best.bet_diff hs hr hw hp hg hb hm hmr (x := t s K (m + 1)) (x' := t s K m)
        (by linarith) ht1 (by linarith) (by linarith)
      rw [div_mul_eq_mul_div, eq_div_iff hsp.ne']
      linarith
    · rcases h2.lt_or_eq with h | h
      · exact Best.bluffs hs hr hw hp hg hb (ℓ := m + 1 + 1) (by omega) (by omega) (by omega)
      · have e0 : b (m + 1 + 1) = fun _ => 0 := by
          funext x; rw [h]; exact hw.last x
        rw [e0, h, β_last hs]
        simp

end best

end VNOpen.Raise.AllOptAux
