import KuhnLean.VNGeneral.Decks

/-!
# Decks with suits: pure equilibria (Lemma `lem:blockers`, Theorem `thm:suits`)

Every rank `1..n` has the same number `m` of cards (the suits), and a strategy may treat the cards
of a rank differently.  A pure strategy of the first player is a set `S` of cards to bet with, one of
the second player a set `K` of cards to call with; as functions they are the
indicators `ind S`, `ind K`.  `cnt m S i` is the number `a_i` of cards of rank `i` in `S`.

`Dq … K i` and `Eq … S j` are the numbers `D_i` and `E_j` of the paper.
-/

namespace VNGeneral.Suits

open Finset VNGeneral.Decks

section generic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The indicator of a set of cards: a pure strategy. -/
def ind (S : Finset Card) : Card → K := fun c => if c ∈ S then 1 else 0

/-- The number of cards of rank `i` in `S`. -/
def cnt (m : ℕ) (S : Finset Card) (i : ℕ) : ℕ :=
  ((range m).filter fun k => (⟨i, k⟩ : Card) ∈ S).card

/-- `D_i = ψ_i - ρ - k_i + b K_<(i) - (b+2) K_>(i)`. -/
def Dq (n m ρ : ℕ) (b : K) (T : Finset Card) (i : ℕ) : K :=
  psi n (fun _ => m) i - ρ - cnt m T i + b * ∑ j ∈ Ico 1 i, (cnt m T j : K) -
    (b + 2) * ∑ j ∈ Ioc i n, (cnt m T j : K)

/-- `E_j = b A_>(j) - (b+2) A_<(j) - a_j`. -/
def Eq (n m : ℕ) (b : K) (S : Finset Card) (j : ℕ) : K :=
  b * ∑ l ∈ Ioc j n, (cnt m S l : K) - (b + 2) * ∑ l ∈ Ico 1 j, (cnt m S l : K) - cnt m S j

/-- An equilibrium of the game with `n` ranks and `m` suits (against all mixed deviations). -/
def IsEquilibrium (n m ρ : ℕ) (b : K) (β γ : Card → K) : Prop :=
  IsStrategy n (fun _ => m) β ∧ IsStrategy n (fun _ => m) γ ∧
    (∀ β', IsStrategy n (fun _ => m) β' →
      payoff n (fun _ => m) ρ b β' γ ≤ payoff n (fun _ => m) ρ b β γ) ∧
    (∀ γ', IsStrategy n (fun _ => m) γ' →
      payoff n (fun _ => m) ρ b β γ ≤ payoff n (fun _ => m) ρ b β γ')

/-- The game has an equilibrium in pure strategies. -/
def HasPureEquilibrium (n m ρ : ℕ) (b : K) : Prop :=
  ∃ S T : Finset Card, IsEquilibrium n m ρ b (ind S) (ind T)

omit [IsStrictOrderedRing K] in
lemma rankSum_ind (m : ℕ) (S : Finset Card) (i : ℕ) :
    rankSum (fun _ => m) (ind S : Card → K) i = cnt m S i := by
  unfold rankSum ind cnt
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

lemma psi_suits {n m i : ℕ} (hi : i ≤ n) :
    psi n (fun _ => m) i = (2 * m * ((n : K) - i) + m : K) := by
  unfold psi M
  rw [sum_const, Nat.card_Ioc, smul_eq_mul]
  push_cast [Nat.cast_sub hi]
  ring

variable {n m ρ : ℕ} {b : K}

/-- **Lemma `lem:blockers`(a)**, first part: against `K`, betting rather than checking with a
card `c` of rank `i` changes the first player's total by `D_i + ρ` if `c ∈ K` and by `D_i` if
not. -/
theorem betGain_ind (T : Finset Card) (c : Card) :
    betGain n (fun _ => m) ρ b (ind T) c = Dq n m ρ b T c.1 + ρ * ind T c := by
  unfold betGain Dq phi below above
  simp only [rankSum_ind]
  ring

/-- **Lemma `lem:blockers`(a)**, second part: against `S`, calling rather than folding with a
card `d` of rank `j` changes the first player's total by `E_j + ρ` if `d ∈ S` and by `E_j` if
not. -/
theorem callGain_ind (S : Finset Card) (d : Card) :
    callGain n (fun _ => m) ρ b (ind S) d = Eq n m b S d.1 + ρ * ind S d := by
  unfold callGain Eq below above
  simp only [rankSum_ind]

/-- A linear form is largest at the indicator of `T`, among all strategies, exactly when its
coefficients are non-negative on `T` and non-positive off `T`. -/
lemma linear_max_iff {n : ℕ} {m : ℕ → ℕ} (g : Card → K) (T : Finset Card) :
    (∀ β', IsStrategy n m β' → ∑ c ∈ deck n m, β' c * g c ≤ ∑ c ∈ deck n m, ind T c * g c) ↔
      ∀ c ∈ deck n m, (c ∈ T → 0 ≤ g c) ∧ (c ∉ T → g c ≤ 0) := by
  classical
  constructor
  · intro h c hc
    have flip : ∀ U : Finset Card, (∀ x ∈ deck n m, x ≠ c → (ind U x : K) = ind T x) →
        ∑ x ∈ deck n m, ind U x * g x - ∑ x ∈ deck n m, ind T x * g x =
          (ind U c - ind T c) * g c := by
      intro U hU
      rw [← sum_sub_distrib]
      rw [sum_eq_single c (fun x hx hxc => by rw [hU x hx hxc]; ring) (fun h => absurd hc h)]
      ring
    have hstrat : ∀ U : Finset Card, IsStrategy n m (ind U : Card → K) := fun U x _ => by
      unfold ind; split_ifs <;> norm_num
    refine ⟨fun hcT => ?_, fun hcT => ?_⟩
    · have e := flip (T.erase c) fun x _ hxc => by simp [ind, mem_erase, hxc]
      have := h _ (hstrat (T.erase c))
      simp only [ind, mem_erase, ne_eq, not_true_eq_false, false_and, ite_false, hcT,
        ite_true] at e this
      linarith
    · have e := flip (insert c T) fun x _ hxc => by simp [ind, mem_insert, hxc]
      have := h _ (hstrat (insert c T))
      simp only [ind, mem_insert, true_or, ite_true, hcT, ite_false] at e this
      linarith
  · intro h β' hβ'
    rw [← sub_nonneg, ← sum_sub_distrib]
    refine sum_nonneg fun c hc => ?_
    obtain ⟨h0, h1⟩ := hβ' c hc
    unfold ind
    split_ifs with hcT
    · have := (h c hc).1 hcT; nlinarith
    · have := (h c hc).2 hcT; nlinarith

/-- **Lemma `lem:blockers`(b)**: `(S, K)` is an equilibrium if and only if (E1) and (E2) hold,
card by card. -/
theorem isEquilibrium_iff (S T : Finset Card) :
    IsEquilibrium n m ρ b (ind S) (ind T) ↔
      (∀ c ∈ deck n (fun _ => m),
        (c ∈ S → c ∈ T → 0 ≤ Dq n m ρ b T c.1 + ρ) ∧
        (c ∈ S → c ∉ T → 0 ≤ Dq n m ρ b T c.1) ∧
        (c ∉ S → c ∈ T → Dq n m ρ b T c.1 + ρ ≤ 0) ∧
        (c ∉ S → c ∉ T → Dq n m ρ b T c.1 ≤ 0)) ∧
      (∀ d ∈ deck n (fun _ => m),
        (d ∈ S → d ∈ T → Eq n m b S d.1 + ρ ≤ 0) ∧
        (d ∉ S → d ∈ T → Eq n m b S d.1 ≤ 0) ∧
        (d ∈ S → d ∉ T → 0 ≤ Eq n m b S d.1 + ρ) ∧
        (d ∉ S → d ∉ T → 0 ≤ Eq n m b S d.1)) := by
  have hstrat : ∀ U : Finset Card, IsStrategy n (fun _ => m) (ind U : Card → K) := fun U x _ => by
    unfold ind; split_ifs <;> norm_num
  have h1 : (∀ β', IsStrategy n (fun _ => m) β' →
      payoff n (fun _ => m) ρ b β' (ind T) ≤ payoff n (fun _ => m) ρ b (ind S) (ind T)) ↔
      ∀ c ∈ deck n (fun _ => m), (c ∈ S → 0 ≤ betGain n (fun _ => m) ρ b (ind T) c) ∧
        (c ∉ S → betGain n (fun _ => m) ρ b (ind T) c ≤ 0) := by
    simp only [payoff_eq_betGain]
    exact linear_max_iff _ S
  have h2 : (∀ γ', IsStrategy n (fun _ => m) γ' →
      payoff n (fun _ => m) ρ b (ind S) (ind T) ≤ payoff n (fun _ => m) ρ b (ind S) γ') ↔
      ∀ d ∈ deck n (fun _ => m), (d ∈ T → 0 ≤ -callGain n (fun _ => m) ρ b (ind S) d) ∧
        (d ∉ T → -callGain n (fun _ => m) ρ b (ind S) d ≤ 0) := by
    rw [← linear_max_iff]
    simp only [payoff_eq_callGain, mul_neg, sum_neg_distrib]
    constructor
    · intro h β' hβ'; have := h β' hβ'; linarith
    · intro h β' hβ'; have := h β' hβ'; linarith
  unfold IsEquilibrium
  rw [h1, h2]
  simp only [hstrat, true_and, betGain_ind, callGain_ind, ind]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun c hc => ?_, fun d hd => ?_⟩
    · obtain ⟨a1, a2⟩ := hA c hc
      refine ⟨fun hs ht => ?_, fun hs ht => ?_, fun hs ht => ?_, fun hs ht => ?_⟩ <;>
        simp_all
    · obtain ⟨a1, a2⟩ := hB d hd
      refine ⟨fun hs ht => ?_, fun hs ht => ?_, fun hs ht => ?_, fun hs ht => ?_⟩ <;>
        simp_all <;> linarith
  · rintro ⟨hA, hB⟩
    refine ⟨fun c hc => ⟨fun hs => ?_, fun hs => ?_⟩, fun d hd => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · by_cases ht : c ∈ T
      · simpa [ht] using (hA c hc).1 hs ht
      · simpa [ht] using (hA c hc).2.1 hs ht
    · by_cases ht : c ∈ T
      · simpa [ht] using (hA c hc).2.2.1 hs ht
      · simpa [ht] using (hA c hc).2.2.2 hs ht
    · by_cases hs : d ∈ S
      · have := (hB d hd).1 hs ht; simp [hs]; linarith
      · have := (hB d hd).2.1 hs ht; simp [hs]; linarith
    · by_cases hs : d ∈ S
      · have := (hB d hd).2.2.1 hs ht; simp [hs]; linarith
      · have := (hB d hd).2.2.2 hs ht; simp [hs]; linarith

omit [IsStrictOrderedRing K] in
/-- **Lemma `lem:blockers`(c)**, first part. -/
theorem Eq_succ (S : Finset Card) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < n) :
    Eq n m b S (j + 1) - Eq n m b S j = -(b + 1) * (cnt m S j + cnt m S (j + 1)) := by
  unfold Eq
  rw [show Ioc j n = insert (j + 1) (Ioc (j + 1) n) by
      ext x; simp only [mem_insert, mem_Ioc]; omega,
    sum_insert (by simp), sum_Ico_succ_top hj1]
  ring

/-- **Lemma `lem:blockers`(c)**, second part. -/
theorem Dq_succ (T : Finset Card) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < n) :
    Dq n m ρ b T (i + 1) - Dq n m ρ b T i = (b + 1) * (cnt m T i + cnt m T (i + 1)) - 2 * m := by
  unfold Dq
  rw [psi_suits hi.le, psi_suits (by omega : i + 1 ≤ n),
    show Ioc i n = insert (i + 1) (Ioc (i + 1) n) by
      ext x; simp only [mem_insert, mem_Ioc]; omega,
    sum_insert (by simp), sum_Ico_succ_top hi1]
  push_cast
  ring

/-! ### The conditions of Theorem `thm:suits` -/

/-- The rank of the card `c_j` in the order of non-decreasing rank: `⌈j/m⌉`. -/
def rankOf (m j : ℕ) : ℕ := (j - 1) / m + 1

/-- `ψ(c_j) = ψ_i` for the rank `i` of `c_j`. -/
def psiC (n m j : ℕ) : K := psi n (fun _ => m) (rankOf m j)

/-- Condition (i): `n ≤ (b+3)/2 + ρ/(2m)`. -/
def CondI (n m ρ : ℕ) (b : K) : Prop := (n : K) ≤ (b + 3) / 2 + ρ / (2 * m)

/-- Condition (ii), with the pairs `(p_s, t_s)` written as the pairs of positive whole numbers
with `(b+2)p = bt` (the paper's remark before the theorem). -/
def CondII (n m ρ : ℕ) (b : K) : Prop :=
  ∃ p t C : ℕ, 1 ≤ p ∧ (b + 2) * p = b * t ∧ p + t < n * m ∧
    (psiC n m (p + 1) : K) - ρ ≤ (b + 2) * C ∧ (b + 2) * C ≤ (psiC n m p : K) - ρ ∧
    (psiC n m (n * m - t + 1) : K) ≤ C ∧ (C : K) ≤ psiC n m (n * m - t)

/-! ### Helpers for the proof of Theorem `thm:suits` -/

/-- (E1), card by card. -/
def E1c (n m ρ : ℕ) (b : K) (S T : Finset Card) : Prop :=
  ∀ c ∈ deck n (fun _ => m),
    (c ∈ S → c ∈ T → 0 ≤ Dq n m ρ b T c.1 + ρ) ∧ (c ∈ S → c ∉ T → 0 ≤ Dq n m ρ b T c.1) ∧
    (c ∉ S → c ∈ T → Dq n m ρ b T c.1 + ρ ≤ 0) ∧ (c ∉ S → c ∉ T → Dq n m ρ b T c.1 ≤ 0)

/-- (E2), card by card. -/
def E2c (n m ρ : ℕ) (b : K) (S T : Finset Card) : Prop :=
  ∀ d ∈ deck n (fun _ => m),
    (d ∈ S → d ∈ T → Eq n m b S d.1 + ρ ≤ 0) ∧ (d ∉ S → d ∈ T → Eq n m b S d.1 ≤ 0) ∧
    (d ∈ S → d ∉ T → 0 ≤ Eq n m b S d.1 + ρ) ∧ (d ∉ S → d ∉ T → 0 ≤ Eq n m b S d.1)

lemma isEquilibrium_iff' (S T : Finset Card) :
    IsEquilibrium n m ρ b (ind S) (ind T) ↔ E1c n m ρ b S T ∧ E2c n m ρ b S T :=
  isEquilibrium_iff S T

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma cnt_le (S : Finset Card) (i : ℕ) : cnt m S i ≤ m :=
  (card_filter_le _ _).trans (card_range m).le

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma exists_mem_of_cnt_pos {S : Finset Card} {i : ℕ} (h : 0 < cnt m S i) :
    ∃ k < m, (⟨i, k⟩ : Card) ∈ S := by
  obtain ⟨k, hk⟩ := card_pos.1 h
  rw [mem_filter, mem_range] at hk
  exact ⟨k, hk⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma exists_not_mem_of_cnt_lt {S : Finset Card} {i : ℕ} (h : cnt m S i < m) :
    ∃ k < m, (⟨i, k⟩ : Card) ∉ S := by
  by_contra hc
  push Not at hc
  have : (range m).filter (fun k => (⟨i, k⟩ : Card) ∈ S) = range m :=
    filter_true_of_mem fun k hk => hc k (mem_range.1 hk)
  unfold cnt at h
  rw [this, card_range] at h
  exact lt_irrefl _ h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma mem_of_cnt_eq {S : Finset Card} {i : ℕ} (h : cnt m S i = m) {k : ℕ} (hk : k < m) :
    (⟨i, k⟩ : Card) ∈ S := by
  by_contra hc
  have : cnt m S i < m := by
    unfold cnt
    calc ((range m).filter fun k => (⟨i, k⟩ : Card) ∈ S).card
        < (range m).card := card_lt_card ⟨filter_subset _ _, fun hsub =>
          hc (mem_filter.1 (hsub (mem_range.2 hk))).2⟩
      _ = m := card_range m
  omega

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma not_mem_of_cnt_zero {S : Finset Card} {i : ℕ} (h : cnt m S i = 0) {k : ℕ} (hk : k < m) :
    (⟨i, k⟩ : Card) ∉ S := by
  intro hc
  have : 0 < cnt m S i := card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, hc⟩⟩
  omega

omit [IsStrictOrderedRing K] in
/-- A sequence that does not increase from one index to the next does not increase. -/
lemma antitone_of_succ (f : ℕ → K) (n : ℕ) (h : ∀ j, 1 ≤ j → j < n → f (j + 1) ≤ f j) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → f j ≤ f i := by
  intro i j hi hij hjn
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (h j (by omega) (by omega)).trans (ih (by omega))

lemma Eq_antitone (hb : 0 ≤ b) (S : Finset Card) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j ≤ n) : Eq n m b S j ≤ Eq n m b S i := by
  refine antitone_of_succ (Eq n m b S) n (fun j h1 h2 => ?_) i j hi hij hjn
  have := Eq_succ (b := b) (m := m) S h1 h2
  have : (0 : K) ≤ (b + 1) * (cnt m S j + cnt m S (j + 1)) := by positivity
  linarith

/-- The total of a strategy, split at the rank `i`. -/
lemma total_cnt_split (T : Finset Card) {i : ℕ} (hi : i ∈ Icc 1 n) :
    (∑ l ∈ Icc 1 n, (cnt m T l : K)) =
      ∑ l ∈ Ico 1 i, (cnt m T l : K) + cnt m T i + ∑ l ∈ Ioc i n, (cnt m T l : K) := by
  have := sum_rank_split n i hi (fun l => (cnt m T l : K)) 1 1 1
  simp only [ite_self, mul_one, one_mul] at this
  rw [this]; ring

lemma sum_Ioc_const (i : ℕ) (hi : i ≤ n) (f : ℕ → K) (c : K) (hf : ∀ l ∈ Ioc i n, f l = c) :
    ∑ l ∈ Ioc i n, f l = (n - i : K) * c := by
  rw [sum_congr rfl hf, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hi]

lemma sum_Ico_zero (i : ℕ) (f : ℕ → K) (hf : ∀ l ∈ Ico 1 i, f l = 0) :
    ∑ l ∈ Ico 1 i, f l = 0 := by
  rw [sum_congr rfl hf, sum_const_zero]

/-- A card of rank `i` against a set `T` with no card of rank `≤ i` gains
`ψ_i - ρ - (b+2) C`. -/
lemma Dq_low (T : Finset Card) {i : ℕ} (hi : i ∈ Icc 1 n)
    (h0 : ∀ l ∈ Icc 1 i, cnt m T l = 0) :
    Dq n m ρ b T i = psi n (fun _ => m) i - ρ - (b + 2) * ∑ l ∈ Icc 1 n, (cnt m T l : K) := by
  rw [total_cnt_split T hi, Dq, sum_Ico_zero i _ fun l hl => by
    rw [h0 l (by rw [mem_Ico] at hl; rw [mem_Icc]; omega)]; simp,
    h0 i (by rw [mem_Icc] at hi ⊢; omega)]
  push_cast; ring

/-- A card of rank `i`, when all cards of the ranks `≥ i` are in `T`, gains
`D_i + ρ = b(C - ψ_i)`. -/
lemma Dq_high (T : Finset Card) {i : ℕ} (hi : i ∈ Icc 1 n)
    (hm : ∀ l ∈ Icc i n, cnt m T l = m) :
    Dq n m ρ b T i + ρ = b * (∑ l ∈ Icc 1 n, (cnt m T l : K) - psi n (fun _ => m) i) := by
  have hi' := mem_Icc.1 hi
  have hA := sum_Ioc_const (K := K) i hi'.2 (fun l => (cnt m T l : K)) m fun l hl => by
    rw [hm l (by rw [mem_Ioc] at hl; rw [mem_Icc]; omega)]
  rw [total_cnt_split T hi, Dq, hA, hm i (by rw [mem_Icc]; omega), psi_suits hi'.2]
  ring

/-! ### Consequences of (E1) and (E2) for the counts -/

section facts

variable {S T : Finset Card} {i : ℕ}

lemma card_mem_deck (hi : i ∈ Icc 1 n) {k : ℕ} (hk : k < m) :
    (⟨i, k⟩ : Card) ∈ deck n (fun _ => m) := mem_deck.2 ⟨hi, hk⟩

lemma F_Dpos (h1 : E1c n m ρ b S T) (hi : i ∈ Icc 1 n) (ha : 0 < cnt m S i) :
    0 ≤ Dq n m ρ b T i + ρ := by
  obtain ⟨k, hk, hS⟩ := exists_mem_of_cnt_pos ha
  have h := h1 _ (card_mem_deck hi hk)
  by_cases hT : (⟨i, k⟩ : Card) ∈ T
  · exact h.1 hS hT
  · have := h.2.1 hS hT; have : (0 : K) ≤ ρ := Nat.cast_nonneg _; dsimp only at *; linarith

lemma F_Dpos0 (h1 : E1c n m ρ b S T) (hi : i ∈ Icc 1 n) (ha : 0 < cnt m S i)
    (hk0 : cnt m T i = 0) : 0 ≤ Dq n m ρ b T i := by
  obtain ⟨k, hk, hS⟩ := exists_mem_of_cnt_pos ha
  exact (h1 _ (card_mem_deck hi hk)).2.1 hS (not_mem_of_cnt_zero hk0 hk)

lemma F_Dneg (h1 : E1c n m ρ b S T) (hi : i ∈ Icc 1 n) (ha : cnt m S i < m) :
    Dq n m ρ b T i ≤ 0 := by
  obtain ⟨k, hk, hS⟩ := exists_not_mem_of_cnt_lt ha
  have h := h1 _ (card_mem_deck hi hk)
  by_cases hT : (⟨i, k⟩ : Card) ∈ T
  · have := h.2.2.1 hS hT; have : (0 : K) ≤ ρ := Nat.cast_nonneg _; dsimp only at *; linarith
  · exact h.2.2.2 hS hT

lemma F_Dneg_full (h1 : E1c n m ρ b S T) (hi : i ∈ Icc 1 n) (ha : cnt m S i < m)
    (hkm : cnt m T i = m) : Dq n m ρ b T i + ρ ≤ 0 := by
  obtain ⟨k, hk, hS⟩ := exists_not_mem_of_cnt_lt ha
  exact (h1 _ (card_mem_deck hi hk)).2.2.1 hS (mem_of_cnt_eq hkm hk)

lemma F_Eneg (h2 : E2c n m ρ b S T) (hi : i ∈ Icc 1 n) (hk : 0 < cnt m T i) :
    Eq n m b S i ≤ 0 := by
  obtain ⟨k, hk, hT⟩ := exists_mem_of_cnt_pos hk
  have h := h2 _ (card_mem_deck hi hk)
  by_cases hS : (⟨i, k⟩ : Card) ∈ S
  · have := h.1 hS hT; have : (0 : K) ≤ ρ := Nat.cast_nonneg _; dsimp only at *; linarith
  · exact h.2.1 hS hT

lemma F_Epos (h2 : E2c n m ρ b S T) (hi : i ∈ Icc 1 n) (hk : cnt m T i < m) :
    0 ≤ Eq n m b S i + ρ := by
  obtain ⟨k, hk, hT⟩ := exists_not_mem_of_cnt_lt hk
  have h := h2 _ (card_mem_deck hi hk)
  by_cases hS : (⟨i, k⟩ : Card) ∈ S
  · exact h.2.2.1 hS hT
  · have := h.2.2.2 hS hT; have : (0 : K) ≤ ρ := Nat.cast_nonneg _; dsimp only at *; linarith

lemma F_Epos0 (h2 : E2c n m ρ b S T) (hi : i ∈ Icc 1 n) (hk : cnt m T i < m)
    (ha0 : cnt m S i = 0) : 0 ≤ Eq n m b S i := by
  obtain ⟨k, hk, hT⟩ := exists_not_mem_of_cnt_lt hk
  exact (h2 _ (card_mem_deck hi hk)).2.2.2 (not_mem_of_cnt_zero ha0 hk) hT

end facts

/-- `D_i = ψ_i - ρ - (b+1) k_i + b C - (2b+2) K_>(i)`. -/
lemma Dq_eq (T : Finset Card) {i : ℕ} (hi : i ∈ Icc 1 n) :
    Dq n m ρ b T i = psi n (fun _ => m) i - ρ - (b + 1) * cnt m T i +
      b * ∑ l ∈ Icc 1 n, (cnt m T l : K) - (2 * b + 2) * ∑ l ∈ Ioc i n, (cnt m T l : K) := by
  rw [total_cnt_split T hi, Dq]; ring

omit [IsStrictOrderedRing K] in
lemma Eq_const {S : Finset Card} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n)
    (h0 : ∀ l ∈ Icc i j, cnt m S l = 0) : Eq n m b S j = Eq n m b S i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have := Eq_succ (b := b) (m := m) S (by omega : 1 ≤ j) (by omega : j < n)
    rw [h0 j (by simp only [mem_Icc]; omega), h0 (j + 1) (by simp only [mem_Icc]; omega)] at this
    rw [← ih (by omega) (fun l hl => h0 l (by simp only [mem_Icc] at hl ⊢; omega))]
    simp only [Nat.cast_zero, add_zero, mul_zero] at this
    linear_combination this

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma rankOf_eq {m q r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ m) : rankOf m (m * q + r) = q + 1 := by
  unfold rankOf
  congr 1
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm]; omega
  · rw [add_mul, one_mul, mul_comm]; omega

/-! ### Theorem `thm:suits`(c): the necessary inequalities around an indifferent gap -/

lemma sum_Ico_le_const (f : ℕ → ℕ) (c a e : ℕ) (hf : ∀ l ∈ Ico a e, f l ≤ c) :
    ∑ l ∈ Ico a e, f l ≤ c * (e - a) := by
  calc ∑ l ∈ Ico a e, f l ≤ ∑ l ∈ Ico a e, c := sum_le_sum hf
    _ = c * (e - a) := by rw [sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]

lemma sum_Ioc_le_const (f : ℕ → ℕ) (c a e : ℕ) (hf : ∀ l ∈ Ioc a e, f l ≤ c) :
    ∑ l ∈ Ioc a e, f l ≤ c * (e - a) := by
  calc ∑ l ∈ Ioc a e, f l ≤ ∑ l ∈ Ioc a e, c := sum_le_sum hf
    _ = c * (e - a) := by rw [sum_const, Nat.card_Ioc, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
/-- **Theorem `thm:suits`(c)**: for any `b > 0`, in an equilibrium in pure strategies in which
the first player bets with exactly `p ≥ 1` cards of ranks below, and exactly `t ≥ 1` cards of
ranks above, a rank `r` at which the first player does not bet and at which the second player is indifferent
(`E_r = 0`), the four inequalities of (ii) hold with `C` the number of cards with which the second player
calls; moreover `(b+2)p = bt` and `p + t < N`. -/
theorem part_c (hb : 0 < b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) {S T : Finset Card}
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T) {r : ℕ} (hr : r ∈ Icc 1 n)
    (har : cnt m S r = 0) (hEr : Eq n m b S r = 0)
    (hp : 1 ≤ ∑ l ∈ Ico 1 r, cnt m S l) (ht : 1 ≤ ∑ l ∈ Ioc r n, cnt m S l) :
    (b + 2) * (∑ l ∈ Ico 1 r, cnt m S l : ℕ) = b * (∑ l ∈ Ioc r n, cnt m S l : ℕ) ∧
    (∑ l ∈ Ico 1 r, cnt m S l) + (∑ l ∈ Ioc r n, cnt m S l) < n * m ∧
    (psiC n m ((∑ l ∈ Ico 1 r, cnt m S l) + 1) : K) - ρ ≤
      (b + 2) * (∑ l ∈ Icc 1 n, cnt m T l : ℕ) ∧
    (b + 2) * (∑ l ∈ Icc 1 n, cnt m T l : ℕ) ≤ (psiC n m (∑ l ∈ Ico 1 r, cnt m S l) : K) - ρ ∧
    (psiC n m (n * m - (∑ l ∈ Ioc r n, cnt m S l) + 1) : K) ≤ (∑ l ∈ Icc 1 n, cnt m T l : ℕ) ∧
    ((∑ l ∈ Icc 1 n, cnt m T l : ℕ) : K) ≤ psiC n m (n * m - (∑ l ∈ Ioc r n, cnt m S l)) := by
  set p := ∑ l ∈ Ico 1 r, cnt m S l with hpdef
  set t := ∑ l ∈ Ioc r n, cnt m S l with htdef
  set C := ∑ l ∈ Icc 1 n, cnt m T l with hCdef
  have hCK : (C : K) = ∑ l ∈ Icc 1 n, (cnt m T l : K) := by rw [hCdef]; push_cast; rfl
  have hr' := mem_Icc.1 hr
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have hpt : (b + 2) * (p : K) = b * t := by
    have := hEr; unfold Eq at this; rw [har] at this
    rw [hpdef, htdef]; push_cast at this ⊢; linarith
  -- the last betting rank `ℓ` below `r` and the first `g` above it
  set Lset := (Ico 1 r).filter (fun l => 0 < cnt m S l) with hLset
  have hLne : Lset.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : p = 0 := sum_eq_zero fun l hl => by
      by_contra hc
      have : l ∈ Lset := mem_filter.2 ⟨hl, Nat.pos_of_ne_zero hc⟩
      rw [h] at this; simp at this
    omega
  set ℓ := Lset.max' hLne with hℓdef
  have hℓmem := mem_filter.1 (Lset.max'_mem hLne)
  have hℓ : 1 ≤ ℓ ∧ ℓ < r := by have := mem_Ico.1 hℓmem.1; omega
  have haℓ : 0 < cnt m S ℓ := hℓmem.2
  have hℓmax : ∀ l, ℓ < l → l < r → cnt m S l = 0 := fun l hl1 hl2 => by
    by_contra hc
    have hl : l ∈ Lset := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hl2⟩, Nat.pos_of_ne_zero hc⟩
    have := Lset.le_max' l hl
    omega
  set Gset := (Ioc r n).filter (fun l => 0 < cnt m S l) with hGset
  have hGne : Gset.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : t = 0 := sum_eq_zero fun l hl => by
      by_contra hc
      have : l ∈ Gset := mem_filter.2 ⟨hl, Nat.pos_of_ne_zero hc⟩
      rw [h] at this; simp at this
    omega
  set g := Gset.min' hGne with hgdef
  have hgmem := mem_filter.1 (Gset.min'_mem hGne)
  have hg : r < g ∧ g ≤ n := mem_Ioc.1 hgmem.1
  have hag : 0 < cnt m S g := hgmem.2
  have hgmin : ∀ l, r < l → l < g → cnt m S l = 0 := fun l hl1 hl2 => by
    by_contra hc
    have hl : l ∈ Gset := mem_filter.2 ⟨mem_Ioc.2 ⟨hl1, by omega⟩, Nat.pos_of_ne_zero hc⟩
    have := Gset.min'_le l hl
    omega
  have hgap : ∀ l, ℓ < l → l < g → cnt m S l = 0 := fun l hl1 hl2 => by
    rcases lt_trichotomy l r with h | h | h
    · exact hℓmax l hl1 h
    · rw [h]; exact har
    · exact hgmin l h hl2
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  -- `E` at `ℓ` and at `g`
  have hEℓ : Eq n m b S ℓ = (b + 1) * cnt m S ℓ := by
    have e1 : Eq n m b S r = Eq n m b S (ℓ + 1) :=
      Eq_const (by omega) (by omega) hr'.2 fun l hl => hgap l (by simp at hl; omega)
        (by simp at hl; omega)
    have e2 := Eq_succ (b := b) (m := m) S hℓ.1 (by omega : ℓ < n)
    rw [hgap (ℓ + 1) (by omega) (by omega)] at e2
    rw [← e1, hEr] at e2
    push_cast at e2; linarith
  have hEg : Eq n m b S g = -(b + 1) * cnt m S g := by
    have e1 : Eq n m b S (g - 1) = Eq n m b S r :=
      Eq_const (by omega) (by omega) (by omega) fun l hl => hgap l (by simp at hl; omega)
        (by simp at hl; omega)
    have e2 := Eq_succ (b := b) (m := m) S (by omega : 1 ≤ g - 1) (by omega : g - 1 < n)
    rw [show g - 1 + 1 = g by omega, hgap (g - 1) (by omega) (by omega), e1, hEr] at e2
    push_cast at e2; linarith
  -- the second player folds with the ranks up to `ℓ` and calls with the ranks from `g` on
  have hk0 : ∀ l ∈ Icc 1 ℓ, cnt m T l = 0 := fun l hl => by
    rw [mem_Icc] at hl
    by_contra hc
    have h3 := F_Eneg h2 (mem1n l hl.1 (by omega)) (Nat.pos_of_ne_zero hc)
    have h4 := Eq_antitone hb.le S (n := n) (m := m) hl.1 hl.2 (by omega)
    have : (0 : K) < (b + 1) * cnt m S ℓ := by
      have : (1 : K) ≤ cnt m S ℓ := by exact_mod_cast haℓ
      nlinarith
    linarith
  have hkm : ∀ l ∈ Icc g n, cnt m T l = m := fun l hl => by
    rw [mem_Icc] at hl
    by_contra hc
    have hlt : cnt m T l < m := lt_of_le_of_ne (cnt_le T l) hc
    have h3 := F_Epos h2 (mem1n l (by omega) hl.2) hlt
    have h4 := Eq_antitone hb.le S (n := n) (m := m) (by omega) hl.1 hl.2
    have : (1 : K) ≤ cnt m S g := by exact_mod_cast hag
    nlinarith
  -- the ranks below `ℓ` are bet with all their cards, and so are those above `g`
  have hDlow : ∀ l ∈ Icc 1 ℓ, Dq n m ρ b T l = psi n (fun _ => m) l - ρ - (b + 2) * C := by
    intro l hl
    rw [mem_Icc] at hl
    rw [hCK]
    exact Dq_low T (mem1n l hl.1 (by omega)) fun l' hl' => hk0 l' (by simp at hl' ⊢; omega)
  have hDℓ : 0 ≤ Dq n m ρ b T ℓ := F_Dpos0 h1 (mem1n ℓ hℓ.1 (by omega)) haℓ (hk0 ℓ (by simp; omega))
  have hpsi : ∀ l, l ≤ n → psi n (fun _ => m) l = (2 * m * ((n : K) - l) + m : K) :=
    fun l hl => psi_suits hl
  have hlowfull : ∀ l ∈ Ico 1 ℓ, cnt m S l = m := fun l hl => by
    rw [mem_Ico] at hl
    by_contra hc
    have h3 := F_Dneg h1 (mem1n l hl.1 (by omega)) (lt_of_le_of_ne (cnt_le S l) hc)
    rw [hDlow l (by simp; omega)] at h3
    rw [hDlow ℓ (by simp; omega)] at hDℓ
    rw [hpsi l (by omega)] at h3
    rw [hpsi ℓ (by omega)] at hDℓ
    have : (l : K) < ℓ := by exact_mod_cast hl.2
    nlinarith
  have hDhigh : ∀ l ∈ Icc g n, Dq n m ρ b T l + ρ = b * (C - psi n (fun _ => m) l) := by
    intro l hl
    rw [mem_Icc] at hl
    rw [hCK]
    exact Dq_high T (mem1n l (by omega) hl.2) fun l' hl' => hkm l' (by simp at hl' ⊢; omega)
  have hDg : 0 ≤ Dq n m ρ b T g + ρ := F_Dpos h1 (mem1n g (by omega) hg.2) hag
  have hhighfull : ∀ l ∈ Ioc g n, cnt m S l = m := fun l hl => by
    rw [mem_Ioc] at hl
    by_contra hc
    have h3 := F_Dneg_full h1 (mem1n l (by omega) hl.2) (lt_of_le_of_ne (cnt_le S l) hc)
      (hkm l (by simp; omega))
    rw [hDhigh l (by simp; omega)] at h3
    rw [hDhigh g (by simp; omega)] at hDg
    rw [hpsi l hl.2] at h3
    rw [hpsi g hg.2] at hDg
    have : (g : K) < l := by exact_mod_cast hl.1
    have : 0 < b * m * ((l : K) - g) := mul_pos (mul_pos hb (by linarith)) (by linarith)
    nlinarith
  -- `p` and `t`
  have hpval : p = m * (ℓ - 1) + cnt m S ℓ := by
    rw [hpdef, ← sum_Ico_consecutive _ hℓ.1 hℓ.2.le, sum_eq_sum_Ico_succ_bot hℓ.2,
      sum_congr rfl hlowfull, sum_const, Nat.card_Ico, smul_eq_mul,
      sum_eq_zero fun l hl => hgap l (by simp at hl; omega) (by simp at hl; omega)]
    ring
  have htval : t = m * (n - g) + cnt m S g := by
    rw [htdef, ← sum_Ioc_consecutive _ (show r ≤ g - 1 by omega) (show g - 1 ≤ n by omega),
      sum_eq_zero fun l hl => hgap l (by simp at hl; omega) (by simp at hl; omega),
      show Ioc (g - 1) n = insert g (Ioc g n) by ext x; simp only [mem_insert, mem_Ioc]; omega,
      sum_insert (by simp), sum_congr rfl hhighfull, sum_const, Nat.card_Ioc, smul_eq_mul]
    ring
  -- the positions of the cards `c_p`, `c_{p+1}`, `c_{N-t}`, `c_{N-t+1}`
  obtain ⟨L, hL⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨G, hG⟩ : ∃ G, g = G + 1 := ⟨g - 1, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R, n = g + R := ⟨n - g, by omega⟩
  have hnm : n * m = m * G + m * R + m := by rw [hR, hG]; ring
  have haℓm := cnt_le (m := m) S ℓ
  have hagm := cnt_le (m := m) S g
  have hp' : p = m * L + cnt m S ℓ := by rw [hpval, hL]; simp
  have ht' : t = m * R + cnt m S g := by rw [htval, hR]; simp
  have rp : rankOf m p = ℓ := by rw [hp', rankOf_eq haℓ haℓm, hL]
  have rN1 : rankOf m (n * m - t + 1) = g := by
    have : n * m - t + 1 = m * G + (m - cnt m S g + 1) := by
      rw [hnm, ht']; generalize m * G = X; generalize m * R = Y; omega
    rw [this, rankOf_eq (by omega) (by omega), hG]
  have hCK' : ((∑ l ∈ Icc 1 n, cnt m T l : ℕ) : K) = C := rfl
  have hpK : ((∑ l ∈ Ico 1 r, cnt m S l : ℕ) : K) = p := rfl
  have htK : ((∑ l ∈ Ioc r n, cnt m S l : ℕ) : K) = t := rfl
  refine ⟨hpt, ?_, ?_, ?_, ?_, ?_⟩
  · -- `p + t < N`
    have h3 : p ≤ m * (r - 1) := sum_Ico_le_const _ m 1 r fun l _ => cnt_le S l
    have h4 : t ≤ m * (n - r) := sum_Ioc_le_const _ m r n fun l _ => cnt_le S l
    have e : m * (r - 1) + m * (n - r) + m = n * m := by
      rw [← mul_add, ← mul_add_one, mul_comm]; congr 1; omega
    omega
  · -- `ψ(c_{p+1}) - ρ ≤ (b+2) C`
    by_cases hlt : cnt m S ℓ < m
    · have rp1 : rankOf m (p + 1) = ℓ := by
        rw [hp', add_assoc, rankOf_eq (by omega) (by omega), hL]
      rw [psiC, rp1]
      have := F_Dneg h1 (mem1n ℓ hℓ.1 (by omega)) hlt
      rw [hDlow ℓ (by simp; omega)] at this
      linarith
    · have heq : cnt m S ℓ = m := le_antisymm haℓm (not_lt.1 hlt)
      have rp1 : rankOf m (p + 1) = ℓ + 1 := by
        rw [hp', heq, show m * L + m + 1 = m * (L + 1) + 1 by ring, rankOf_eq le_rfl hm, hL]
      rw [psiC, rp1]
      have hmem : ℓ + 1 ∈ Icc 1 n := mem1n (ℓ + 1) (by omega) (by omega)
      have h3 := F_Dneg h1 hmem (by rw [hgap (ℓ + 1) (by omega) (by omega)]; omega)
      have hsplit := total_cnt_split (K := K) (m := m) T hmem
      rw [sum_Ico_zero _ _ fun l hl => by
        rw [hk0 l (by simp at hl ⊢; omega)]; simp] at hsplit
      rw [Dq_eq T hmem, hsplit] at h3
      have hk : (0 : K) ≤ cnt m T (ℓ + 1) := Nat.cast_nonneg _
      have := mul_nonneg hb.le hk
      rw [hCK, hsplit]
      linarith
  · -- `(b+2) C ≤ ψ(c_p) - ρ`
    rw [psiC, rp]
    have := hDℓ
    rw [hDlow ℓ (by simp; omega)] at this
    linarith
  · -- `ψ(c_{N-t+1}) ≤ C`
    rw [psiC, rN1]
    have := hDg
    rw [hDhigh g (by simp; omega)] at this
    by_contra hc
    have : b * (C - psi n (fun _ => m) g) < 0 := mul_neg_of_pos_of_neg hb (by linarith)
    linarith
  · -- `C ≤ ψ(c_{N-t})`
    by_cases hlt : cnt m S g < m
    · have rN : rankOf m (n * m - t) = g := by
        have : n * m - t = m * G + (m - cnt m S g) := by
          rw [hnm, ht']; generalize m * G = X; generalize m * R = Y; omega
        rw [this, rankOf_eq (by omega) (by omega), hG]
      rw [psiC, rN]
      have h3 := F_Dneg_full h1 (mem1n g (by omega) hg.2) hlt (hkm g (by simp; omega))
      rw [hDhigh g (by simp; omega)] at h3
      by_contra hc
      have : 0 < b * (C - psi n (fun _ => m) g) := mul_pos hb (by linarith)
      linarith
    · have heq : cnt m S g = m := le_antisymm hagm (not_lt.1 hlt)
      obtain ⟨G', hG'⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
      have rN : rankOf m (n * m - t) = g - 1 := by
        have : n * m - t = m * G' + m := by
          rw [hnm, ht', heq, hG']; generalize m * R = Y; ring_nf; omega
        rw [this, rankOf_eq hm le_rfl]; omega
      rw [psiC, rN]
      have hmem : g - 1 ∈ Icc 1 n := mem1n (g - 1) (by omega) (by omega)
      have ha0 : cnt m S (g - 1) = 0 := hgap (g - 1) (by omega) (by omega)
      by_cases hkg : cnt m T (g - 1) = m
      · have h3 := F_Dneg_full h1 hmem (by omega) hkg
        rw [Dq_high T hmem fun l hl => by
          rcases eq_or_lt_of_le (mem_Icc.1 hl).1 with h | h
          · rw [← h]; exact hkg
          · exact hkm l (by simp at hl ⊢; omega)] at h3
        rw [← hCK] at h3
        by_contra hc
        have : 0 < b * (C - psi n (fun _ => m) (g - 1)) := mul_pos hb (by linarith)
        linarith
      · have hk1 : (cnt m T (g - 1) : K) ≤ m - 1 := by
          have : cnt m T (g - 1) + 1 ≤ m := by have := cnt_le (m := m) T (g - 1); omega
          have : ((cnt m T (g - 1) + 1 : ℕ) : K) ≤ m := by exact_mod_cast this
          push_cast at this; linarith
        have h3 := F_Dneg h1 hmem (by omega)
        rw [Dq_eq T hmem, sum_Ioc_const (g - 1) (by omega) _ (m : K) fun l hl => by
          rw [hkm l (by simp at hl ⊢; omega)], psi_suits (by omega)] at h3
        rw [← hCK] at h3
        rw [psi_suits (by omega)]
        have hk2 := mul_le_mul_of_nonneg_left hk1 (by linarith : (0 : K) ≤ b + 1)
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hb
        linarith

/-! ### Necessity in Theorem `thm:suits`(a) -/

section necessity

variable {S T : Finset Card}

lemma condI_of_le_two (hb : 1 ≤ b) (hm : 1 ≤ m) (hn : n ≤ 2) : CondI n m ρ b := by
  unfold CondI
  have : (n : K) ≤ 2 := by exact_mod_cast hn
  have : (0 : K) ≤ ρ / (2 * m) := div_nonneg (Nat.cast_nonneg _) (by positivity)
  linarith

lemma condI_of_D1 (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : psi n (fun _ => m) 1 - ρ - (b + 2) * m ≤ (0 : K)) : CondI n m ρ b := by
  unfold CondI
  rw [psi_suits hn] at h
  have hm0 : (0 : K) < m := by exact_mod_cast hm
  rw [show (b + 3) / 2 + (ρ : K) / (2 * m) = ((b + 3) * m + ρ) / (2 * m) by field_simp,
    le_div_iff₀ (by positivity)]
  push_cast at h
  nlinarith

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma cnt_pos_of_mem {i k : ℕ} (hk : k < m) (h : (⟨i, k⟩ : Card) ∈ S) : 0 < cnt m S i :=
  card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, h⟩⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma cnt_eq_of_all {i : ℕ} (h : ∀ k < m, (⟨i, k⟩ : Card) ∈ S) : cnt m S i = m := by
  unfold cnt
  rw [filter_true_of_mem fun k hk => h k (mem_range.1 hk), card_range]

lemma sum_Ioc_cnt_le (j : ℕ) (hj : j ≤ n) :
    ∑ l ∈ Ioc j n, (cnt m S l : K) ≤ m * (n - j) := by
  have := sum_Ioc_le_const (fun l => cnt m S l) m j n fun l _ => cnt_le S l
  have : ((∑ l ∈ Ioc j n, cnt m S l : ℕ) : K) ≤ ((m * (n - j) : ℕ) : K) := by exact_mod_cast this
  push_cast [Nat.cast_sub hj] at this
  exact this

lemma cnt_one_le_sum (j : ℕ) (hj : 2 ≤ j) :
    (cnt m S 1 : K) ≤ ∑ l ∈ Ico 1 j, (cnt m S l : K) :=
  single_le_sum (f := fun l => (cnt m S l : K)) (fun _ _ => Nat.cast_nonneg _)
    (mem_Ico.2 ⟨le_rfl, by omega⟩)

lemma k_zero_of_E_pos (h2 : E2c n m ρ b S T) {i : ℕ} (hi : i ∈ Icc 1 n)
    (hE : 0 < Eq n m b S i) : cnt m T i = 0 := by
  by_contra hc
  have := F_Eneg h2 hi (Nat.pos_of_ne_zero hc)
  linarith

lemma k_full_of_E_neg (h2 : E2c n m ρ b S T) {i : ℕ} (hi : i ∈ Icc 1 n)
    (hE : Eq n m b S i + ρ < 0) : cnt m T i = m := by
  by_contra hc
  have := F_Epos h2 hi (lt_of_le_of_ne (cnt_le T i) hc)
  linarith

lemma Eq_last_le (hb : 0 ≤ b) (S : Finset Card) : Eq n m b S n ≤ -(cnt m S n : K) := by
  unfold Eq
  simp only [Ioc_self, sum_empty, mul_zero, zero_sub]
  have : (0 : K) ≤ ∑ l ∈ Ico 1 n, (cnt m S l : K) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  nlinarith

/-- The sum of `k` below `i` vanishes and the sum above is `C - k_i` when the second player does not call below
`i`. -/
lemma total_low (T : Finset Card) {i : ℕ} (hi : i ∈ Icc 1 n)
    (h0 : ∀ l ∈ Ico 1 i, cnt m T l = 0) :
    ∑ l ∈ Icc 1 n, (cnt m T l : K) = cnt m T i + ∑ l ∈ Ioc i n, (cnt m T l : K) := by
  rw [total_cnt_split T hi, sum_Ico_zero _ _ fun l hl => by rw [h0 l hl]; simp]; ring

set_option maxHeartbeats 1000000 in
/-- Case (C): some rank `j` with `a_j ≥ 1` and `-ρ ≤ E_j ≤ 0`. -/
lemma necessity_C (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (hnm : 2 ≤ n * m)
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T) {j : ℕ} (hj : j ∈ Icc 1 n)
    (haj : 0 < cnt m S j) (hE0 : -(ρ : K) ≤ Eq n m b S j) (hE1 : Eq n m b S j ≤ 0) :
    CondI n m ρ b := by
  have hj' := mem_Icc.1 hj
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have haj1 : (1 : K) ≤ cnt m S j := by exact_mod_cast haj
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  -- the second player folds below `j` and calls above `j`
  have hk0 : ∀ l ∈ Ico 1 j, cnt m T l = 0 := fun l hl => by
    rw [mem_Ico] at hl
    refine k_zero_of_E_pos h2 (mem1n l hl.1 (by omega)) ?_
    have e := Eq_succ (b := b) (m := m) S (by omega : 1 ≤ j - 1) (by omega : j - 1 < n)
    rw [show j - 1 + 1 = j by omega] at e
    have h4 := Eq_antitone (n := n) (m := m) (by linarith : (0 : K) ≤ b) S hl.1
      (show l ≤ j - 1 by omega) (by omega)
    have : (0 : K) ≤ cnt m S (j - 1) := Nat.cast_nonneg _
    nlinarith
  have hkm : ∀ l ∈ Ioc j n, cnt m T l = m := fun l hl => by
    rw [mem_Ioc] at hl
    refine k_full_of_E_neg h2 (mem1n l (by omega) hl.2) ?_
    have e := Eq_succ (b := b) (m := m) S hj'.1 (by omega : j < n)
    have h4 := Eq_antitone (n := n) (m := m) (by linarith : (0 : K) ≤ b) S (by omega : 1 ≤ j + 1)
      (show j + 1 ≤ l by omega) hl.2
    have : (0 : K) ≤ cnt m S (j + 1) := Nat.cast_nonneg _
    nlinarith
  by_cases hjn : j < n
  · -- `D_j = m - ρ - k_j - b m (n - j)`
    have hA := sum_Ioc_const (K := K) j hj'.2 (fun l => (cnt m T l : K)) m fun l hl => by
      rw [hkm l hl]
    have hD : Dq n m ρ b T j = m - ρ - cnt m T j - b * m * (n - j) := by
      rw [Dq_eq T hj, total_low T hj hk0, hA, psi_suits hj'.2]; ring
    have hnj : (1 : K) ≤ (n : K) - j := by
      have : ((j + 1 : ℕ) : K) ≤ n := by exact_mod_cast hjn
      push_cast at this; linarith
    obtain ⟨k, hk, hS⟩ := exists_mem_of_cnt_pos haj
    have hc := h1 _ (card_mem_deck hj hk)
    have hbX : 1 ≤ b * ((n : K) - j) := by nlinarith
    have hbm : (m : K) ≤ b * m * ((n : K) - j) := by
      nlinarith [mul_le_mul_of_nonneg_left hbX (by linarith : (0 : K) ≤ m)]
    by_cases hT : (⟨j, k⟩ : Card) ∈ T
    · exfalso
      have h3 := hc.1 hS hT
      have : (1 : K) ≤ cnt m T j := by exact_mod_cast cnt_pos_of_mem hk hT
      dsimp only at h3
      rw [hD] at h3
      linarith
    · have h3 := hc.2.1 hS hT
      dsimp only at h3
      rw [hD] at h3
      have hk0' : (0 : K) ≤ cnt m T j := Nat.cast_nonneg _
      have hρz : (ρ : K) = 0 := by linarith
      have hkz : (cnt m T j : K) = 0 := by linarith
      have hbX1 : b * ((n : K) - j) ≤ 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_lt_mul_of_pos_left hcon (by linarith : (0 : K) < m)]
      have hX : (n : K) - j = 1 := by nlinarith
      have hb1 : b = 1 := by nlinarith
      subst hb1
      have hjn1 : j + 1 = n := by
        have : ((j + 1 : ℕ) : K) = n := by push_cast; linear_combination (-1 : K) * hX
        exact_mod_cast this
      by_contra hcI
      have hn3 : 3 ≤ n := by
        by_contra h'; exact hcI (condI_of_le_two hb hm (by omega))
      -- `a_1 = m`, since `D_1 = 2m(n-2) > 0`
      have hC : ∑ l ∈ Icc 1 n, (cnt m T l : K) = m := by
        rw [total_low T hj hk0, hA, hkz]; rw [show (n : K) - j = 1 from hX]; ring
      have hD1 := Dq_low (ρ := ρ) (b := (1 : K)) T (mem1n 1 le_rfl (by omega)) fun l hl => by
        have : l = 1 := by simp at hl; omega
        subst this; exact hk0 1 (by simp; omega)
      rw [hC, psi_suits (by omega), hρz] at hD1
      have ha1 : cnt m S 1 = m := by
        by_contra hc1
        have := F_Dneg h1 (mem1n 1 le_rfl (by omega)) (lt_of_le_of_ne (cnt_le S 1) hc1)
        rw [hD1] at this
        push_cast at this
        have : (3 : K) ≤ n := by exact_mod_cast hn3
        have := mul_nonneg (by linarith : (0 : K) ≤ m) (by linarith : (0 : K) ≤ (n : K) - 3)
        nlinarith
      -- then `E_j < 0 = -ρ`
      have e1 := sum_Ioc_cnt_le (K := K) (m := m) (S := S) j hj'.2
      have e2 := cnt_one_le_sum (K := K) (m := m) (S := S) j (by omega)
      rw [ha1] at e2
      have : Eq n m (1 : K) S j ≤ 1 * (m * ((n : K) - j)) - (1 + 2) * m - cnt m S j := by
        unfold Eq; linarith
      rw [hX] at this
      linarith
  · -- `j = n`
    have hjn' : j = n := by omega
    subst hjn'
    have hEn := Eq_last_le (n := j) (m := m) (by linarith : (0 : K) ≤ b) S
    have hA0 : ∑ l ∈ Ico 1 j, (cnt m S l : K) = 0 := by
      have h5 : Eq j m b S j = -(b + 2) * ∑ l ∈ Ico 1 j, (cnt m S l : K) - cnt m S j := by
        unfold Eq; simp; ring
      have h6 : (0 : K) ≤ ∑ l ∈ Ico 1 j, (cnt m S l : K) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      rw [h5] at hE0
      refine le_antisymm ?_ h6
      by_contra hA
      have : 0 < (b + 2) * ∑ l ∈ Ico 1 j, (cnt m S l : K) := mul_pos (by linarith) (by linarith)
      linarith
    have hEn1 : Eq j m b S j = -cnt m S j := by unfold Eq; simp [hA0]
    have han : (cnt m S j : K) = 1 := by linarith
    have hρ' : (ρ : K) = 1 := by linarith
    by_contra hcI
    have hn2 : 2 ≤ j := by
      by_contra h'; exact hcI (condI_of_le_two hb hm (by omega))
    have ha1 : cnt m S 1 = 0 := by
      have := cnt_one_le_sum (K := K) (m := m) (S := S) j hn2
      rw [hA0] at this
      have : (cnt m S 1 : K) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hD1eq := fun (hk : ∀ l ∈ Icc 1 1, cnt m T l = 0) =>
      Dq_low (ρ := ρ) (b := b) T (mem1n 1 le_rfl (by omega)) hk
    have hk01 : ∀ l ∈ Icc 1 1, cnt m T l = 0 := fun l hl => by
      have : l = 1 := by simp at hl; omega
      subst this; exact hk0 1 (by simp; omega)
    have hD1 := F_Dneg h1 (mem1n 1 le_rfl (by omega)) (by omega : cnt m S 1 < m)
    rw [hD1eq hk01] at hD1
    -- every card of the top rank calls
    have hall : ∀ k < m, (⟨j, k⟩ : Card) ∈ T := by
      intro k hk
      have hcd := h2 _ (card_mem_deck hj hk)
      have notS : ∀ k' < m, (⟨j, k'⟩ : Card) ∉ S → (⟨j, k'⟩ : Card) ∈ T := by
        intro k' hk' hS'
        by_contra hT'
        have := (h2 _ (card_mem_deck hj hk')).2.2.2 hS' hT'
        dsimp only at this
        linarith
      by_cases hS : (⟨j, k⟩ : Card) ∈ S
      · by_contra hT
        have hD := (h1 _ (card_mem_deck hj hk)).2.1 hS hT
        dsimp only at hD
        by_cases hm2 : 2 ≤ m
        · have hlt : cnt m S j < m := by
            have : cnt m S j = 1 := by exact_mod_cast han
            omega
          obtain ⟨k', hk', hS'⟩ := exists_not_mem_of_cnt_lt hlt
          have := (h1 _ (card_mem_deck hj hk')).2.2.1 hS' (notS k' hk' hS')
          dsimp only at this
          linarith
        · have hm1' : m = 1 := by omega
          subst hm1'
          have hk0' : k = 0 := by omega
          subst hk0'
          have hkn : cnt 1 T j = 0 := by
            unfold cnt
            rw [card_eq_zero, filter_eq_empty_iff]
            intro x hx
            rw [mem_range] at hx
            have : x = 0 := by omega
            subst this; exact hT
          have hC0 : ∑ l ∈ Icc 1 j, (cnt 1 T l : K) = 0 := by
            rw [total_low T hj hk0, hkn]; simp
          rw [hC0, psi_suits (by omega), hρ'] at hD1
          have : (2 : K) ≤ j := by exact_mod_cast hn2
          push_cast at hD1
          nlinarith
      · exact notS k hk hS
    have hkn := cnt_eq_of_all hall
    have hC : ∑ l ∈ Icc 1 j, (cnt m T l : K) = m := by
      rw [total_low T hj hk0, hkn]; simp
    rw [hC] at hD1
    exact hcI (condI_of_D1 hm (by omega) hD1)

set_option maxHeartbeats 1000000 in
/-- Case (B): a rank `j` with `a_j = 0`, `E_j = 0` and no betting card below it; then `S` is
empty and (i) holds. -/
lemma necessity_B (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (hnm : 2 ≤ n * m)
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T) {j : ℕ} (hj : j ∈ Icc 1 n)
    (haj : cnt m S j = 0) (hEj : Eq n m b S j = 0) (hA : ∑ l ∈ Ico 1 j, cnt m S l = 0) :
    CondI n m ρ b := by
  have hj' := mem_Icc.1 hj
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have hn1 : 1 ≤ n := hj'.1.trans hj'.2
  -- `t = 0`, so `S` has no cards
  have ht : ∑ l ∈ Ioc j n, cnt m S l = 0 := by
    have e : Eq n m b S j = b * ((∑ l ∈ Ioc j n, cnt m S l : ℕ) : K) := by
      unfold Eq; rw [haj]; push_cast
      rw [show ∑ l ∈ Ico 1 j, (cnt m S l : K) = ((∑ l ∈ Ico 1 j, cnt m S l : ℕ) : K) by
        push_cast; rfl, hA]; simp
    rw [e] at hEj
    have := (mul_eq_zero.1 hEj).resolve_left (by linarith)
    exact_mod_cast this
  have ha0 : ∀ l ∈ Icc 1 n, cnt m S l = 0 := by
    intro l hl
    rw [mem_Icc] at hl
    rcases lt_trichotomy l j with h | h | h
    · exact (sum_eq_zero_iff.1 hA) l (mem_Ico.2 ⟨hl.1, h⟩)
    · rw [h]; exact haj
    · exact (sum_eq_zero_iff.1 ht) l (mem_Ioc.2 ⟨h, hl.2⟩)
  by_contra hcI
  have hn2 : 2 ≤ n := by
    by_contra h'; exact hcI (condI_of_le_two hb hm (by omega))
  have hnn := mem1n n hn1 le_rfl
  have hDn := F_Dneg h1 hnn (by rw [ha0 n hnn]; omega)
  have hD1 := F_Dneg h1 (mem1n 1 le_rfl (by omega)) (by rw [ha0 1 (mem1n 1 le_rfl (by omega))]; omega)
  by_cases hk : ∀ l ∈ Icc 1 n, cnt m T l = 0
  · -- the second player never calls: then `m = ρ = 1` and `n = 1`
    have hC0 : ∑ l ∈ Icc 1 n, (cnt m T l : K) = 0 := sum_eq_zero fun l hl => by rw [hk l hl]; simp
    rw [Dq_low T hnn fun l hl => hk l (by simp at hl ⊢; omega), hC0, psi_suits le_rfl] at hDn
    rw [Dq_low T (mem1n 1 le_rfl (by omega)) fun l hl => hk l (by simp at hl ⊢; omega), hC0,
      psi_suits (by omega)] at hD1
    have hmρ : (m : K) = 1 := by push_cast at hDn; linarith
    have : (n : K) ≤ 1 := by push_cast at hD1; nlinarith
    have : n ≤ 1 := by exact_mod_cast this
    have : m = 1 := by exact_mod_cast hmρ
    subst this
    omega
  · push Not at hk
    obtain ⟨l0, hl0, hkl0⟩ := hk
    have hCpos : (1 : K) ≤ ∑ l ∈ Icc 1 n, (cnt m T l : K) := by
      have : (1 : K) ≤ cnt m T l0 := by exact_mod_cast Nat.pos_of_ne_zero hkl0
      exact this.trans (single_le_sum (f := fun l => (cnt m T l : K))
        (fun _ _ => Nat.cast_nonneg _) hl0)
    have hDnEq := Dq_eq (m := m) (ρ := ρ) (b := b) T hnn
    simp only [Ioc_self, sum_empty, mul_zero, sub_zero] at hDnEq
    rw [psi_suits le_rfl] at hDnEq
    have hkn_le : (cnt m T n : K) ≤ ∑ l ∈ Icc 1 n, (cnt m T l : K) :=
      single_le_sum (f := fun l => (cnt m T l : K)) (fun _ _ => Nat.cast_nonneg _) hnn
    have hknm : (cnt m T n : K) ≤ m := by exact_mod_cast cnt_le T n
    by_cases hkn : cnt m T n = 0
    · rw [hDnEq, hkn] at hDn
      push_cast at hDn
      nlinarith
    · obtain ⟨k, hk, hT⟩ := exists_mem_of_cnt_pos (Nat.pos_of_ne_zero hkn)
      have h3 := (h1 _ (card_mem_deck hnn hk)).2.2.1
        (not_mem_of_cnt_zero (ha0 n hnn) hk) hT
      dsimp only at h3
      rw [hDnEq] at h3
      push_cast at h3
      have hb0 : (0 : K) ≤ b * (∑ l ∈ Icc 1 n, (cnt m T l : K) - cnt m T n) :=
        mul_nonneg (by linarith) (by linarith)
      have hkm' : (cnt m T n : K) = m := by nlinarith
      have hC : ∑ l ∈ Icc 1 n, (cnt m T l : K) = m := by
        have : b * (∑ l ∈ Icc 1 n, (cnt m T l : K) - cnt m T n) = 0 := by nlinarith
        have := (mul_eq_zero.1 this).resolve_left (by linarith)
        linarith
      -- the second player does not call with the cards of rank 1
      have hk1 : cnt m T 1 = 0 := by
        have hsplit := total_cnt_split (K := K) (m := m) T hnn
        simp only [Ioc_self, sum_empty, add_zero] at hsplit
        have := cnt_one_le_sum (K := K) (m := m) (S := T) n hn2
        have : (cnt m T 1 : K) ≤ 0 := by linarith
        have : (cnt m T 1 : K) = 0 := le_antisymm this (Nat.cast_nonneg _)
        exact_mod_cast this
      rw [Dq_low T (mem1n 1 le_rfl (by omega)) fun l hl => by
        have : l = 1 := by simp at hl; omega
        rw [this]; exact hk1, hC] at hD1
      exact hcI (condI_of_D1 hm hn1 hD1)

set_option maxHeartbeats 1000000 in
/-- Case (D): no rank `j` has `a_j = 0` and `-ρ ≤ E_j < 0`. -/
lemma necessity_D (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1)
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T) {j : ℕ} (hj : j ∈ Icc 1 n)
    (haj : cnt m S j = 0) (hE0 : -(ρ : K) ≤ Eq n m b S j) (hE1 : Eq n m b S j < 0) : False := by
  have hj' := mem_Icc.1 hj
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have hρ' : (ρ : K) = 1 := by
    have : ρ ≠ 0 := by rintro rfl; simp at hE0; linarith
    have : ρ = 1 := by omega
    rw [this]; simp
  -- some card below `j` bets
  have hp : 0 < ∑ l ∈ Ico 1 j, cnt m S l := by
    by_contra hc
    have h0 : ∑ l ∈ Ico 1 j, cnt m S l = 0 := by omega
    have : Eq n m b S j = b * ∑ l ∈ Ioc j n, (cnt m S l : K) := by
      unfold Eq; rw [haj]
      rw [show ∑ l ∈ Ico 1 j, (cnt m S l : K) = ((∑ l ∈ Ico 1 j, cnt m S l : ℕ) : K) by
        push_cast; rfl, h0]; simp
    have : 0 ≤ b * ∑ l ∈ Ioc j n, (cnt m S l : K) :=
      mul_nonneg (by linarith) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    linarith
  set Lset := (Ico 1 j).filter (fun l => 0 < cnt m S l)
  have hLne : Lset.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ l ∈ Ico 1 j, cnt m S l = 0 := sum_eq_zero fun l hl => by
      by_contra hc
      have : l ∈ Lset := mem_filter.2 ⟨hl, Nat.pos_of_ne_zero hc⟩
      rw [h] at this; simp at this
    omega
  set ℓ := Lset.max' hLne
  have hℓmem := mem_filter.1 (Lset.max'_mem hLne)
  have hℓ : 1 ≤ ℓ ∧ ℓ < j := by have := mem_Ico.1 hℓmem.1; omega
  have haℓ : 0 < cnt m S ℓ := hℓmem.2
  have hgap : ∀ l, ℓ < l → l ≤ j → cnt m S l = 0 := fun l hl1 hl2 => by
    rcases eq_or_lt_of_le hl2 with h | h
    · rw [h]; exact haj
    by_contra hc
    have hl : l ∈ Lset := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, h⟩, Nat.pos_of_ne_zero hc⟩
    have := Lset.le_max' l hl
    omega
  have hEconst : ∀ l, ℓ < l → l ≤ j → Eq n m b S l = Eq n m b S j := fun l hl1 hl2 =>
    (Eq_const (by omega) hl2 hj'.2 fun l' hl' => hgap l' (by simp at hl'; omega)
      (by simp at hl'; omega)).symm
  have hEℓ : Eq n m b S ℓ = Eq n m b S j + (b + 1) * cnt m S ℓ := by
    have e := Eq_succ (b := b) (m := m) S hℓ.1 (by omega : ℓ < n)
    rw [hgap (ℓ + 1) (by omega) (by omega), hEconst (ℓ + 1) (by omega) (by omega)] at e
    push_cast at e; linarith
  have haℓ1 : (1 : K) ≤ cnt m S ℓ := by exact_mod_cast haℓ
  have hEℓpos : 0 < Eq n m b S ℓ := by rw [hEℓ]; nlinarith
  have hk0 : ∀ l ∈ Icc 1 ℓ, cnt m T l = 0 := fun l hl => by
    rw [mem_Icc] at hl
    refine k_zero_of_E_pos h2 (mem1n l hl.1 (by omega)) ?_
    have := Eq_antitone (n := n) (m := m) (by linarith : (0 : K) ≤ b) S hl.1 hl.2 (by omega)
    linarith
  have hkm : ∀ l ∈ Ioc ℓ n, cnt m T l = m := fun l hl => by
    rw [mem_Ioc] at hl
    by_contra hc
    have hlt : cnt m T l < m := lt_of_le_of_ne (cnt_le T l) hc
    have hl' := mem1n l (by omega) hl.2
    by_cases hlj : l ≤ j
    · have := F_Epos0 h2 hl' hlt (hgap l hl.1 hlj)
      rw [hEconst l hl.1 hlj] at this
      linarith
    · have hEl := Eq_antitone (n := n) (m := m) (by linarith : (0 : K) ≤ b) S hj'.1
        (show j ≤ l by omega) hl.2
      by_cases hal : cnt m S l = 0
      · have := F_Epos0 h2 hl' hlt hal
        linarith
      · have e := Eq_succ (b := b) (m := m) S (by omega : 1 ≤ l - 1) (by omega : l - 1 < n)
        rw [show l - 1 + 1 = l by omega] at e
        have hEl1 := Eq_antitone (n := n) (m := m) (by linarith : (0 : K) ≤ b) S hj'.1
          (show j ≤ l - 1 by omega) (by omega)
        have : (1 : K) ≤ cnt m S l := by exact_mod_cast Nat.pos_of_ne_zero hal
        have : (0 : K) ≤ cnt m S (l - 1) := Nat.cast_nonneg _
        have := F_Epos h2 hl' hlt
        nlinarith
  -- a betting card of rank `ℓ` loses
  have hℓn := mem1n ℓ hℓ.1 (by omega)
  have hDℓ := F_Dpos0 h1 hℓn haℓ (hk0 ℓ (by simp; omega))
  have hA := sum_Ioc_const (K := K) (n := n) ℓ (by omega) (fun l => (cnt m T l : K)) m
    fun l hl => by exact_mod_cast hkm l hl
  rw [Dq_eq T hℓn, total_low T hℓn fun l hl => hk0 l (by simp at hl ⊢; omega),
    hk0 ℓ (by simp; omega), hA, psi_suits (by omega), hρ'] at hDℓ
  have hnℓ : (1 : K) ≤ (n : K) - ℓ := by
    have : ((ℓ + 1 : ℕ) : K) ≤ n := by exact_mod_cast (show ℓ + 1 ≤ n by omega)
    push_cast at this; linarith
  have : (1 : K) ≤ b * ((n : K) - ℓ) := by nlinarith
  push_cast at hDℓ
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : K) ≤ m)]

/-- Case (A): a rank `j` with `a_j = 0`, `E_j = 0` and a betting card below it; then (ii)
holds, by part (c). -/
lemma necessity_A (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1)
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T) {j : ℕ} (hj : j ∈ Icc 1 n)
    (haj : cnt m S j = 0) (hEj : Eq n m b S j = 0) (hA : 1 ≤ ∑ l ∈ Ico 1 j, cnt m S l) :
    CondII n m ρ b := by
  have ht : 1 ≤ ∑ l ∈ Ioc j n, cnt m S l := by
    by_contra hc
    have h0 : ∑ l ∈ Ioc j n, cnt m S l = 0 := by omega
    have e := hEj
    unfold Eq at e
    rw [haj] at e
    have hp : (1 : K) ≤ ((∑ l ∈ Ico 1 j, cnt m S l : ℕ) : K) := by exact_mod_cast hA
    have h0' : ((∑ l ∈ Ioc j n, cnt m S l : ℕ) : K) = 0 := by exact_mod_cast h0
    push_cast at hp h0'
    rw [h0'] at e
    push_cast at e
    nlinarith
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := part_c (by linarith) hm hρ h1 h2 hj haj hEj hA ht
  exact ⟨_, _, _, hA, e1, e2, e3, e4, e5, e6⟩

set_option maxHeartbeats 1000000 in
/-- Case (E): every rank has `E_j > 0` or `E_j + ρ < 0`. -/
lemma necessity_E (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (hnm : 2 ≤ n * m)
    (h1 : E1c n m ρ b S T) (h2 : E2c n m ρ b S T)
    (hE : ∀ j ∈ Icc 1 n, 0 < Eq n m b S j ∨ Eq n m b S j + ρ < 0) :
    CondI n m ρ b := by
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnm
    · exact h
  by_contra hcI
  have hn3 : 3 ≤ n := by
    by_contra h'; exact hcI (condI_of_le_two hb hm (by omega))
  obtain ⟨ℓ, hℓn, hℓ⟩ := exists_neg_iff (fun j => Eq n m b S j + ρ) n fun j h1 h2 => by
    have := Eq_succ (b := b) (m := m) S h1 h2
    have : (0 : K) ≤ (b + 1) * (cnt m S j + cnt m S (j + 1)) := by
      have : (0 : K) ≤ b + 1 := by linarith
      positivity
    linarith
  have hlow : ∀ l ∈ Icc 1 n, l ≤ ℓ → 0 < Eq n m b S l := fun l hl hlℓ => by
    rcases hE l hl with h | h
    · exact h
    · have := (hℓ l hl).1 h; omega
  have hhigh : ∀ l ∈ Icc 1 n, ℓ < l → Eq n m b S l + ρ < 0 := fun l hl hlℓ => (hℓ l hl).2 hlℓ
  have hk0 : ∀ l ∈ Icc 1 n, l ≤ ℓ → cnt m T l = 0 := fun l hl hlℓ =>
    k_zero_of_E_pos h2 hl (hlow l hl hlℓ)
  have hkm : ∀ l ∈ Icc 1 n, ℓ < l → cnt m T l = m := fun l hl hlℓ =>
    k_full_of_E_neg h2 hl (hhigh l hl hlℓ)
  have hnn := mem1n n hn1 le_rfl
  have hb0 : (0 : K) ≤ b := by linarith
  -- `ℓ = n` is impossible
  have hℓlt : ℓ < n := by
    by_contra h
    have h' : ℓ = n := by omega
    have := hlow n hnn (by omega)
    have := Eq_last_le (m := m) hb0 S (n := n)
    have : (0 : K) ≤ cnt m S n := Nat.cast_nonneg _
    linarith
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ1
  · -- `ℓ = 0`: the second player calls with every card
    have h11 := mem1n 1 le_rfl hn1
    have hall : ∀ l ∈ Icc 1 n, cnt m T l = m := fun l hl => hkm l hl (by rw [mem_Icc] at hl; omega)
    have hC : ∑ l ∈ Icc 1 n, (cnt m T l : K) = n * m := by
      rw [sum_congr rfl fun l hl => by rw [hall l hl], sum_const, Nat.card_Icc, nsmul_eq_mul]
      push_cast; simp
    have hD := Dq_high (ρ := ρ) (b := b) T h11 hall
    rw [hC, psi_suits hn1] at hD
    have ha1 : cnt m S 1 = 0 := by
      by_contra hc
      have := F_Dpos h1 h11 (Nat.pos_of_ne_zero hc)
      have hn : (3 : K) ≤ n := by exact_mod_cast hn3
      push_cast at hD
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : K) ≤ (n : K) - 1 by linarith) (by linarith : (0 : K) ≤ m)]
    have := hhigh 1 h11 (by omega)
    unfold Eq at this
    rw [ha1, Ico_self, sum_empty] at this
    have : (0 : K) ≤ b * ∑ l ∈ Ioc 1 n, (cnt m S l : K) :=
      mul_nonneg hb0 (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    push_cast at *
    linarith
  · have hℓmem := mem1n ℓ hℓ1 hℓlt.le
    have hℓ1mem := mem1n (ℓ + 1) (by omega) (by omega)
    have hA := sum_Ioc_const (K := K) (n := n) ℓ hℓlt.le (fun l => (cnt m T l : K)) m
      fun l hl => by
        exact_mod_cast (hkm l (mem1n l (by simp at hl; omega) (by simp at hl; omega))
          (by simp at hl; omega))
    have hC : ∑ l ∈ Icc 1 n, (cnt m T l : K) = m * ((n : K) - ℓ) := by
      rw [total_low T hℓmem fun l hl => hk0 l (mem1n l (by simp at hl; omega)
          (by simp at hl; omega)) (by simp at hl; omega), hk0 ℓ hℓmem le_rfl, hA]
      push_cast; ring
    have hEℓ := hlow ℓ hℓmem le_rfl
    have hEℓ1 := hhigh (ℓ + 1) hℓ1mem (by omega)
    have hstep := Eq_succ (b := b) (m := m) S hℓ1 hℓlt
    have hsum : 0 < cnt m S ℓ + cnt m S (ℓ + 1) := by
      by_contra hc
      have h0 : cnt m S ℓ = 0 ∧ cnt m S (ℓ + 1) = 0 := by omega
      rw [h0.1, h0.2] at hstep
      push_cast at hstep
      linarith
    have hn1ℓ : (1 : K) ≤ (n : K) - ℓ := by
      have : ((ℓ + 1 : ℕ) : K) ≤ n := by exact_mod_cast (show ℓ + 1 ≤ n by omega)
      push_cast at this; linarith
    have h11 := mem1n 1 le_rfl hn1
    have hDle1 := Dq_low (ρ := ρ) (b := b) T h11 fun l hl =>
      hk0 l (mem1n l (by simp at hl; omega) (by simp at hl; omega)) (by simp at hl; omega)
    rw [hC, psi_suits hn1] at hDle1
    by_cases haℓ : 0 < cnt m S ℓ
    · -- a betting card of rank `ℓ`
      have hD := F_Dpos0 h1 hℓmem haℓ (hk0 ℓ hℓmem le_rfl)
      rw [Dq_eq T hℓmem, hk0 ℓ hℓmem le_rfl, hC, hA, psi_suits hℓlt.le] at hD
      push_cast at hD
      -- `b m (n - ℓ) ≤ m - ρ ≤ m`, so `n - ℓ = 1`
      have hbm : b * m * ((n : K) - ℓ) ≤ m := by nlinarith
      have hnl : (n : K) - ℓ ≤ 1 := by
        have : m * ((n : K) - ℓ) ≤ m * 1 := by
          nlinarith [mul_le_mul_of_nonneg_right hb (show (0 : K) ≤ m * ((n : K) - ℓ) by
            nlinarith)]
        exact le_of_mul_le_mul_left this (by linarith)
      have hnl' : ℓ + 1 = n := by
        have : (n : K) ≤ ℓ + 1 := by linarith
        have : n ≤ ℓ + 1 := by exact_mod_cast this
        omega
      have hnlK : (n : K) - ℓ = 1 := by
        rw [← hnl']; push_cast; ring
      -- rank 1 bets with all cards
      have ha1 : cnt m S 1 = m := by
        by_contra hc
        have := F_Dneg h1 h11 (lt_of_le_of_ne (cnt_le S 1) hc)
        rw [hDle1, hnlK] at this
        have hℓ2 : (2 : K) ≤ ℓ := by
          have : (2 : ℕ) ≤ ℓ := by omega
          exact_mod_cast this
        have hnK : (n : K) = ℓ + 1 := by rw [← hnl']; push_cast; ring
        rw [hnK] at this
        push_cast at this
        nlinarith [mul_le_mul_of_nonneg_left hℓ2 (by linarith : (0 : K) ≤ m)]
      have hE1 : (cnt m S 1 : K) ≤ ∑ l ∈ Ico 1 ℓ, (cnt m S l : K) :=
        cnt_one_le_sum (K := K) (m := m) ℓ (by omega)
      have hAg := sum_Ioc_cnt_le (K := K) (m := m) (S := S) ℓ hℓlt.le
      unfold Eq at hEℓ
      rw [ha1] at hE1
      rw [hnlK] at hAg hbm
      have : (0 : K) ≤ cnt m S ℓ := Nat.cast_nonneg _
      nlinarith
    · -- a betting card of rank `ℓ + 1`
      have haℓ0 : cnt m S ℓ = 0 := by omega
      have haℓ1 : 0 < cnt m S (ℓ + 1) := by omega
      have hD := F_Dpos h1 hℓ1mem haℓ1
      rw [Dq_high T hℓ1mem fun l hl => hkm l (mem1n l (by simp at hl; omega)
        (by simp at hl; omega)) (by simp at hl; omega), hC, psi_suits (by omega)] at hD
      push_cast at hD
      have hnl : (n : K) - ℓ ≤ 1 := by
        by_contra hc
        push Not at hc
        have : 0 < b * (m * ((n : K) - ℓ - 1)) := mul_pos (by linarith) (mul_pos (by linarith)
          (by linarith))
        nlinarith
      have hnl' : ℓ + 1 = n := by
        have : (n : K) ≤ ℓ + 1 := by linarith
        have : n ≤ ℓ + 1 := by exact_mod_cast this
        omega
      have hnlK : (n : K) - ℓ = 1 := by rw [← hnl']; push_cast; ring
      rw [hnlK] at hDle1
      -- rank 1 does not bet with all its cards
      have ha1 : cnt m S 1 < m := by
        by_contra hc
        have ha1 : cnt m S 1 = m := le_antisymm (cnt_le S 1) (not_lt.1 hc)
        have hE1 : (cnt m S 1 : K) ≤ ∑ l ∈ Ico 1 ℓ, (cnt m S l : K) :=
          cnt_one_le_sum (K := K) (m := m) ℓ (by omega)
        have hAg := sum_Ioc_cnt_le (K := K) (m := m) (S := S) ℓ hℓlt.le
        rw [hnlK] at hAg
        unfold Eq at hEℓ
        rw [ha1] at hE1
        have : (0 : K) ≤ cnt m S ℓ := Nat.cast_nonneg _
        nlinarith
      have := F_Dneg h1 h11 ha1
      rw [hDle1] at this
      exact hcI (condI_of_D1 hm hn1 (by rw [psi_suits hn1]; linarith))

/-- **Necessity in Theorem `thm:suits`(a)**: for `b ≥ 1`, `m ≥ 1`, `nm ≥ 2`, an equilibrium in
pure strategies forces (i) or (ii). -/
theorem necessity (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (hnm : 2 ≤ n * m)
    (h : HasPureEquilibrium n m ρ b) : CondI n m ρ b ∨ CondII n m ρ b := by
  obtain ⟨S, T, hST⟩ := h
  obtain ⟨h1, h2⟩ := (isEquilibrium_iff' S T).1 hST
  by_cases hex : ∃ j ∈ Icc 1 n, -(ρ : K) ≤ Eq n m b S j ∧ Eq n m b S j ≤ 0
  · obtain ⟨j, hj, hE0, hE1⟩ := hex
    by_cases haj : cnt m S j = 0
    · rcases eq_or_lt_of_le hE1 with hEj | hEj
      · by_cases hA : ∑ l ∈ Ico 1 j, cnt m S l = 0
        · exact Or.inl (necessity_B hb hm hρ hnm h1 h2 hj haj hEj hA)
        · exact Or.inr (necessity_A hb hm hρ h1 h2 hj haj hEj (by omega))
      · exact (necessity_D hb hm hρ h1 h2 hj haj hE0 hEj).elim
    · exact Or.inl (necessity_C hb hm hρ hnm h1 h2 hj (Nat.pos_of_ne_zero haj) hE0 hE1)
  · push Not at hex
    refine Or.inl (necessity_E hb hm hρ hnm h1 h2 fun j hj => ?_)
    by_cases h0 : -(ρ : K) ≤ Eq n m b S j
    · exact Or.inl (lt_of_not_ge fun h => (not_lt.2 h) (hex j hj h0))
    · right; push Not at h0; linarith

end necessity

end generic

/-! ### The counterexample for a bet below 1 -/

section counterexample

/-- One card of the lowest rank and all cards of the highest. -/
def cxS : Finset Card := {⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩}
/-- All cards of the two higher ranks. -/
def cxT : Finset Card := {⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩}

lemma cx_cntS : cnt 3 cxS 1 = 1 ∧ cnt 3 cxS 2 = 0 ∧ cnt 3 cxS 3 = 3 := by decide +kernel
lemma cx_cntT : cnt 3 cxT 1 = 0 ∧ cnt 3 cxT 2 = 3 ∧ cnt 3 cxT 3 = 3 := by decide +kernel

/-- With `n = 3` ranks, `m = 3` suits, `b = 1/3` and no replacement, betting with one card of the
lowest rank and all cards of the highest, against calling with the two higher ranks, is an
equilibrium in pure strategies, and neither (i) nor (ii) holds (the paper's remark after
Theorem `thm:suits`). -/
theorem counterexample :
    IsEquilibrium 3 3 1 (1 / 3 : ℝ) (ind cxS) (ind cxT) ∧ ¬ CondI 3 3 1 (1 / 3 : ℝ) ∧
      ¬ CondII 3 3 1 (1 / 3 : ℝ) := by
  obtain ⟨s1, s2, s3⟩ := cx_cntS
  obtain ⟨t1, t2, t3⟩ := cx_cntT
  have hD1 : Dq 3 3 1 (1 / 3 : ℝ) cxT 1 = 0 := by
    rw [Dq, psi_suits (by norm_num)]
    simp [sum_Ioc_succ_top, t1, t2, t3] <;> norm_num
  have hD2 : Dq 3 3 1 (1 / 3 : ℝ) cxT 2 = -2 := by
    rw [Dq, psi_suits (by norm_num)]
    simp [sum_Ioc_succ_top, t1, t2, t3] <;> norm_num
  have hD3 : Dq 3 3 1 (1 / 3 : ℝ) cxT 3 = 0 := by
    rw [Dq, psi_suits (by norm_num)]
    simp [sum_Ico_succ_top, t1, t2, t3] <;> norm_num
  have hE1 : Eq 3 3 (1 / 3 : ℝ) cxS 1 = 0 := by
    rw [Eq]; simp [sum_Ioc_succ_top, s1, s2, s3] <;> norm_num
  have hE2 : Eq 3 3 (1 / 3 : ℝ) cxS 2 = -4 / 3 := by
    rw [Eq]; simp [sum_Ioc_succ_top, s1, s2, s3] <;> norm_num
  have hE3 : Eq 3 3 (1 / 3 : ℝ) cxS 3 = -16 / 3 := by
    rw [Eq]; simp [sum_Ico_succ_top, s1, s2, s3] <;> norm_num
  refine ⟨(isEquilibrium_iff cxS cxT).2 ⟨fun c hc => ?_, fun d hd => ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ : ∃ x : Card, x = c := ⟨c, rfl⟩
    rw [mem_deck] at hc
    obtain ⟨hi, hk⟩ := hc
    simp only [mem_Icc] at hi
    dsimp only at hk ⊢
    obtain ⟨hi1, hi2⟩ := hi
    interval_cases i <;> interval_cases k <;> simp only [hD1, hD2, hD3] <;> simp [cxS, cxT]
  · obtain ⟨⟨i, k⟩, rfl⟩ : ∃ x : Card, x = d := ⟨d, rfl⟩
    rw [mem_deck] at hd
    obtain ⟨hi, hk⟩ := hd
    simp only [mem_Icc] at hi
    dsimp only at hk ⊢
    obtain ⟨hi1, hi2⟩ := hi
    interval_cases i <;> interval_cases k <;> simp only [hE1, hE2, hE3] <;> simp [cxS, cxT] <;>
      norm_num
  · unfold CondI; norm_num
  · rintro ⟨p, t, C, hp, hpt, hN, h1, h2, h3, h4⟩
    have ht : t = 7 * p := by
      have : (t : ℝ) = 7 * p := by linarith
      exact_mod_cast this
    subst ht
    have hp1 : p = 1 := by omega
    subst hp1
    have e : ∀ j ∈ ({1, 2, 3} : Finset ℕ), psiC 3 3 j = (15 : ℝ) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;>
        · rw [psiC, psi_suits (by decide)]; norm_num [rankOf]
    norm_num at h1 h2 h3 h4
    rw [e 2 (by simp)] at h1
    rw [e 1 (by simp)] at h2
    rw [e 3 (by simp)] at h3
    rw [e 2 (by simp)] at h4
    linarith

end counterexample

end VNGeneral.Suits
