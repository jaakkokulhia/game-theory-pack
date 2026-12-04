import KuhnLean.VNGeneral.Suits
import KuhnLean.VonNeumann.Theorem1b

/-!
# Decks with suits: sufficiency in Theorem `thm:suits` and the assembled theorem

The cards are ordered `c_1, …, c_N` by rank, the cards of a rank by their index: the card
`⟨i, k⟩` is `c_j` with `j = idx m ⟨i, k⟩ = m (i - 1) + k + 1`.  `pre n m x` is the set
`{c_1, …, c_x}` and `suf n m y` the set `{c_{y+1}, …, c_N}`.
-/

namespace VNGeneral.SuitsSuff

open Finset VNGeneral.Decks VNGeneral.Suits

/-- The position `j` of a card in the order `c_1, …, c_N`. -/
def idx (m : ℕ) (c : Card) : ℕ := m * (c.1 - 1) + c.2 + 1

/-- The cards `c_1, …, c_x`. -/
def pre (n m x : ℕ) : Finset Card := (deck n (fun _ => m)).filter fun c => idx m c ≤ x

/-- The cards `c_{y+1}, …, c_N`. -/
def suf (n m y : ℕ) : Finset Card := (deck n (fun _ => m)).filter fun c => y < idx m c

/-- The strategy of the first player in (b), case (ii): bet with `c_1, …, c_p` and
`c_{N-t+1}, …, c_N`. -/
def betSet (n m p t : ℕ) : Finset Card := pre n m p ∪ suf n m (n * m - t)

/-- The strategy of the second player in (b), case (ii): call with `c_{N-C+1}, …, c_N`. -/
def callSet (n m C : ℕ) : Finset Card := suf n m (n * m - C)

/-- The strategy of the second player in (b), case (i): call with the cards of rank `n`. -/
def topRank (n m : ℕ) : Finset Card := (deck n (fun _ => m)).filter fun c => c.1 = n

section counts

variable {n m : ℕ}

lemma cnt_pre (x : ℕ) {i : ℕ} (hi : i ∈ Icc 1 n) :
    cnt m (pre n m x) i = min m (x - m * (i - 1)) := by
  unfold cnt
  have e : (range m).filter (fun k => (⟨i, k⟩ : Card) ∈ pre n m x) =
      range (min m (x - m * (i - 1))) := by
    ext k
    rw [Finset.mem_filter, pre, Finset.mem_filter, mem_deck, mem_range, mem_range]
    simp only [idx]
    generalize m * (i - 1) = A
    constructor
    · rintro ⟨h1, -, h3⟩; omega
    · intro h; exact ⟨by omega, ⟨hi, by omega⟩, by omega⟩
  rw [e, card_range]

lemma cnt_suf (y : ℕ) {i : ℕ} (hi : i ∈ Icc 1 n) :
    cnt m (suf n m y) i = m - min m (y - m * (i - 1)) := by
  have h := card_filter_add_card_filter_not (s := range m)
    (fun k => (⟨i, k⟩ : Card) ∈ pre n m y)
  rw [card_range] at h
  have e : ((range m).filter fun k => ¬ (⟨i, k⟩ : Card) ∈ pre n m y) =
      (range m).filter fun k => (⟨i, k⟩ : Card) ∈ suf n m y := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter, pre, suf, Finset.mem_filter, Finset.mem_filter,
      mem_deck, mem_range]
    simp only [idx, not_and, not_le]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨hk, ⟨hi, hk⟩, h ⟨hi, hk⟩⟩
    · rintro ⟨hk, -, h⟩; exact ⟨hk, fun _ => h⟩
  rw [e] at h
  have := cnt_pre (m := m) y hi
  unfold cnt at this ⊢
  omega

lemma cnt_topRank {i : ℕ} (hi : i ∈ Icc 1 n) : cnt m (topRank n m) i = if i = n then m else 0 := by
  unfold cnt topRank
  split_ifs with h
  · rw [filter_true_of_mem fun k hk => by
      simp only [mem_filter, mem_deck, h, and_true]; exact ⟨h ▸ hi, mem_range.1 hk⟩, card_range]
  · rw [filter_false_of_mem fun k _ => by simp [h], card_empty]

lemma cnt_union {A B : Finset Card} (h : Disjoint A B) (i : ℕ) :
    cnt m (A ∪ B) i = cnt m A i + cnt m B i := by
  unfold cnt
  have e : (range m).filter (fun k => (⟨i, k⟩ : Card) ∈ A ∪ B) =
      (range m).filter (fun k => (⟨i, k⟩ : Card) ∈ A) ∪
        (range m).filter (fun k => (⟨i, k⟩ : Card) ∈ B) := by
    ext k; simp only [mem_filter, mem_union]; tauto
  rw [e, card_union_of_disjoint (disjoint_filter.2 fun k _ hA hB => disjoint_left.1 h hA hB)]

lemma disjoint_pre_suf {x y : ℕ} (h : x ≤ y) : Disjoint (pre n m x) (suf n m y) :=
  disjoint_left.2 fun c h1 h2 => by
    simp only [pre, suf, mem_filter] at h1 h2
    omega

/-- The number of cards of `pre x` of the ranks below `j`. -/
lemma sum_cnt_pre (x : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    ∑ l ∈ Ico 1 j, cnt m (pre n m x) l = min x (m * (j - 1)) := by
  induction j, hj1 using Nat.le_induction with
  | base => simp
  | succ j hj1 ih =>
    rw [sum_Ico_succ_top hj1, ih (by omega), cnt_pre x (mem_Icc.2 ⟨hj1, by omega⟩)]
    have e : m * (j + 1 - 1) = m * (j - 1) + m := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, mul_add, mul_one]
    rw [e]
    generalize m * (j - 1) = A
    omega

lemma sum_cnt_suf (y : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    ∑ l ∈ Ico 1 j, cnt m (suf n m y) l = m * (j - 1) - min y (m * (j - 1)) := by
  have h : ∑ l ∈ Ico 1 j, cnt m (suf n m y) l + ∑ l ∈ Ico 1 j, cnt m (pre n m y) l =
      m * (j - 1) := by
    have e : ∀ l ∈ Ico 1 j, cnt m (suf n m y) l + cnt m (pre n m y) l = m := fun l hl => by
      have hl' : l ∈ Icc 1 n := mem_Icc.2 ⟨(mem_Ico.1 hl).1, by have := (mem_Ico.1 hl).2; omega⟩
      rw [cnt_suf y hl', cnt_pre y hl']
      exact Nat.sub_add_cancel (min_le_left _ _)
    rw [← sum_add_distrib, sum_congr rfl e, sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  rw [sum_cnt_pre y hj1 hj] at h
  omega

end counts

/-! ### The order of the cards -/

section order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Summing over the cards of a set given by their positions. -/
lemma idx_rankOf {m i k : ℕ} (hi : 1 ≤ i) (hk : k < m) : rankOf m (idx m ⟨i, k⟩) = i := by
  unfold idx rankOf
  dsimp only
  rw [Nat.add_sub_cancel, add_comm (m * (i - 1)) k, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hk]
  omega

/-- Summing over the cards of a set given by their positions. -/
lemma sum_filter_idx {n m : ℕ} (hm : 1 ≤ m) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → K) :
    ∑ c ∈ (deck n (fun _ => m)).filter (fun c => P (idx m c)), f c.1 =
      ∑ j ∈ (Icc 1 (n * m)).filter P, f (rankOf m j) := by
  refine sum_nbij' (fun c => idx m c) (fun j => (⟨rankOf m j, (j - 1) % m⟩ : Card)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩ hc
    rw [Finset.mem_filter, mem_deck, mem_Icc] at hc
    rw [Finset.mem_filter, mem_Icc]
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    simp only at h1 h2 h3 h4
    refine ⟨⟨by simp only [idx]; omega, ?_⟩, h4⟩
    have : m * (i - 1) + m ≤ m * n := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    simp only [idx]; rw [mul_comm n]; omega
  · intro j hj
    rw [Finset.mem_filter, mem_Icc] at hj
    rw [Finset.mem_filter, mem_deck, mem_Icc]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    have hd := Nat.div_add_mod (j - 1) m
    have hlt : (j - 1) / m < n :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    refine ⟨⟨⟨Nat.le_add_left 1 ((j - 1) / m), by show (j - 1) / m + 1 ≤ n; omega⟩,
      Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp only [idx, rankOf]
    rw [Nat.add_sub_cancel]
    convert h3 using 1
    omega
  · rintro ⟨i, k⟩ hc
    rw [Finset.mem_filter, mem_deck, mem_Icc] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    simp only at h1 h2 h3
    rw [idx_rankOf h1 h3]
    dsimp only [idx]
    rw [Nat.add_sub_cancel, add_comm (m * (i - 1)) k, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h3]
  · intro j hj
    rw [Finset.mem_filter, mem_Icc] at hj
    dsimp only [idx, rankOf]
    rw [Nat.add_sub_cancel]
    have := Nat.div_add_mod (j - 1) m
    omega
  · rintro ⟨i, k⟩ hc
    rw [Finset.mem_filter, mem_deck, mem_Icc] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    simp only at h1 h2 h3
    rw [idx_rankOf h1 h3]


/-! ### The counts in case (ii) -/

section blocks

variable {n m p t C L r G r' : ℕ}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma mul_pred_add {m i : ℕ} (hi : 1 ≤ i) : m * (i - 1) + m = m * i := by
  rw [← mul_add_one, Nat.sub_add_cancel hi]

/-- The general count of the set of the first player in case (ii). -/
lemma cnt_betSet (hpt : p ≤ n * m - t) {i : ℕ} (hi : i ∈ Icc 1 n) :
    cnt m (betSet n m p t) i = min m (p - m * (i - 1)) + (m - min m (n * m - t - m * (i - 1))) := by
  rw [betSet, cnt_union (disjoint_pre_suf hpt), cnt_pre p hi, cnt_suf _ hi]

lemma sum_cnt_betSet (hpt : p ≤ n * m - t) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    ∑ l ∈ Ico 1 j, cnt m (betSet n m p t) l =
      min p (m * (j - 1)) + (m * (j - 1) - min (n * m - t) (m * (j - 1))) := by
  rw [betSet, sum_congr rfl fun l _ => cnt_union (m := m) (disjoint_pre_suf hpt) l,
    sum_add_distrib, sum_cnt_pre p hj1 hj, sum_cnt_suf _ hj1 hj]

variable (hm : 1 ≤ m) (hpL : p = m * L + r) (hr1 : 1 ≤ r) (hrm : r ≤ m)
  (hG : n * m - t = m * G + r') (hr' : r' < m) (hLG : L < G) (hGn : G < n)
  (hptN : p + t < n * m) (hC1 : m * (L + 1) ≤ n * m - C) (hC2 : n * m - C ≤ m * G)
  (hCN : C ≤ n * m)

include hpL hr1 hrm hG hLG hptN in
lemma p_le : p ≤ n * m - t := by omega

include hpL hr1 hrm hG hLG hptN hGn in
lemma a_low {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ L) : cnt m (betSet n m p t) i = m := by
  rw [cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (mem_Icc.2 ⟨hi1, by omega⟩)]
  have h1 := mul_pred_add (m := m) hi1
  have h2 : m * i ≤ m * L := Nat.mul_le_mul_left _ hi
  have h3 : m * L ≤ m * G := Nat.mul_le_mul_left _ hLG.le
  generalize m * (i - 1) = A at *
  omega

include hpL hr1 hrm hG hLG hptN in
lemma a_Lp : cnt m (betSet n m p t) (L + 1) = r := by
  have hn : L + 1 ≤ n := by
    by_contra h
    have : m * n ≤ m * L := Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm] at this
    omega
  rw [cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (mem_Icc.2 ⟨by omega, hn⟩), Nat.add_sub_cancel]
  have h3 : m * (L + 1) ≤ m * G := Nat.mul_le_mul_left _ hLG
  rw [mul_add_one] at h3
  omega

include hpL hr1 hrm hG hLG hptN in
lemma a_mid {i : ℕ} (hi1 : L + 2 ≤ i) (hi : i ≤ G) (hGn : G < n) :
    cnt m (betSet n m p t) i = 0 := by
  rw [cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (mem_Icc.2 ⟨by omega, by omega⟩)]
  have h1 := mul_pred_add (m := m) (i := i) (by omega)
  have h2 : m * i ≤ m * G := Nat.mul_le_mul_left _ hi
  have h3 : m * (L + 1) ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add_one] at h3
  generalize m * (i - 1) = A at *
  omega

include hpL hr1 hrm hG hLG hptN in
lemma a_Gp (hGn : G < n) : cnt m (betSet n m p t) (G + 1) = m - r' := by
  rw [cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (mem_Icc.2 ⟨by omega, by omega⟩),
    Nat.add_sub_cancel]
  have h3 : m * (L + 1) ≤ m * G := Nat.mul_le_mul_left _ hLG
  rw [mul_add_one] at h3
  omega

include hpL hr1 hrm hG hLG hptN hr' in
lemma a_high {i : ℕ} (hi1 : G + 2 ≤ i) (hi : i ≤ n) : cnt m (betSet n m p t) i = m := by
  rw [cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (mem_Icc.2 ⟨by omega, hi⟩)]
  have h3 : m * (G + 1) ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : m * (L + 1) ≤ m * G := Nat.mul_le_mul_left _ hLG
  rw [mul_add_one] at h3 h4
  generalize m * (i - 1) = A at *
  omega

include hC1 in
lemma k_low {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ L + 1) (hin : i ≤ n) :
    cnt m (callSet n m C) i = 0 := by
  rw [callSet, cnt_suf _ (mem_Icc.2 ⟨hi1, hin⟩)]
  have h1 := mul_pred_add (m := m) hi1
  have h2 : m * i ≤ m * (L + 1) := Nat.mul_le_mul_left _ hi
  generalize m * (i - 1) = A at *
  omega

include hC2 in
lemma k_high {i : ℕ} (hi1 : G + 1 ≤ i) (hi : i ≤ n) : cnt m (callSet n m C) i = m := by
  rw [callSet, cnt_suf _ (mem_Icc.2 ⟨by omega, hi⟩)]
  have h2 : m * G ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
  generalize m * (i - 1) = A at *
  omega

include hpL hr1 hrm hG hLG hptN in
lemma sumA_Lp : ∑ l ∈ Ico 1 (L + 1), cnt m (betSet n m p t) l = m * L := by
  have hn : L + 1 ≤ n := by
    by_contra h
    have : m * n ≤ m * L := Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm] at this
    omega
  rw [sum_cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (by omega) (by omega), Nat.add_sub_cancel]
  have h3 : m * L ≤ m * G := Nat.mul_le_mul_left _ hLG.le
  omega

include hpL hr1 hrm hG hLG hptN in
lemma sumA_mid {j : ℕ} (hj1 : L + 2 ≤ j) (hj : j ≤ G + 1) (hGn : G < n) :
    ∑ l ∈ Ico 1 j, cnt m (betSet n m p t) l = p := by
  rw [sum_cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (by omega) (by omega)]
  have h3 : m * (L + 1) ≤ m * (j - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : m * (j - 1) ≤ m * G := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add_one] at h3
  generalize m * (j - 1) = A at *
  omega

include hpL hr1 hrm hG hLG hptN in
lemma sumA_total : ∑ l ∈ Ico 1 (n + 1), cnt m (betSet n m p t) l = p + t := by
  rw [sum_cnt_betSet (p_le hpL hr1 hrm hG hLG hptN) (by omega) le_rfl, Nat.add_sub_cancel,
    mul_comm m n]
  omega

include hCN in
lemma sumK_total : ∑ l ∈ Ico 1 (n + 1), cnt m (callSet n m C) l = C := by
  rw [callSet, sum_cnt_suf _ (by omega) le_rfl, Nat.add_sub_cancel, mul_comm m n]
  omega

end blocks

/-- In a set of the cards above a position, a rank that is not wholly called has no calling
card below it. -/
lemma suf_low {n m y i l : ℕ} (hl1 : 1 ≤ l) (hli : l < i) (hin : i ≤ n)
    (hk : cnt m (suf n m y) i < m) : cnt m (suf n m y) l = 0 := by
  rw [cnt_suf _ (mem_Icc.2 ⟨by omega, hin⟩)] at hk
  rw [cnt_suf _ (mem_Icc.2 ⟨hl1, by omega⟩)]
  have h1 := mul_pred_add (m := m) hl1
  have h2 : m * l ≤ m * (i - 1) := Nat.mul_le_mul_left _ (by omega)
  generalize m * (i - 1) = A at *
  generalize m * (l - 1) = B at *
  omega

/-- In a set of the cards above a position, a rank with a calling card has every card above it
calling. -/
lemma suf_high {n m y i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hln : l ≤ n)
    (hk : 0 < cnt m (suf n m y) i) : cnt m (suf n m y) l = m := by
  rw [cnt_suf _ (mem_Icc.2 ⟨hi1, by omega⟩)] at hk
  rw [cnt_suf _ (mem_Icc.2 ⟨by omega, hln⟩)]
  have h1 := mul_pred_add (m := m) hi1
  have h2 : m * i ≤ m * (l - 1) := Nat.mul_le_mul_left _ (by omega)
  generalize m * (i - 1) = A at *
  generalize m * (l - 1) = B at *
  omega

end order


/-! ### Equilibrium conditions rank by rank -/

section ranks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m ρ : ℕ} {b : K}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
lemma cnt_lt_of_not_mem {S : Finset Card} {i k : ℕ} (hk : k < m) (h : (⟨i, k⟩ : Card) ∉ S) :
    cnt m S i < m :=
  lt_of_le_of_ne (cnt_le S i) fun he => h (mem_of_cnt_eq he hk)

/-- (E1) follows from its rank-level form. -/
lemma E1c_of_rank {S T : Finset Card}
    (h : ∀ i ∈ Icc 1 n,
      (0 < cnt m S i → 0 < cnt m T i → 0 ≤ Dq n m ρ b T i + ρ) ∧
      (0 < cnt m S i → cnt m T i < m → 0 ≤ Dq n m ρ b T i) ∧
      (cnt m S i < m → 0 < cnt m T i → Dq n m ρ b T i + ρ ≤ 0) ∧
      (cnt m S i < m → cnt m T i < m → Dq n m ρ b T i ≤ 0)) : E1c n m ρ b S T := by
  rintro ⟨i, k⟩ hc
  rw [mem_deck] at hc
  obtain ⟨hi, hk⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  exact ⟨fun hS hT => h1 (cnt_pos_of_mem hk hS) (cnt_pos_of_mem hk hT),
    fun hS hT => h2 (cnt_pos_of_mem hk hS) (cnt_lt_of_not_mem hk hT),
    fun hS hT => h3 (cnt_lt_of_not_mem hk hS) (cnt_pos_of_mem hk hT),
    fun hS hT => h4 (cnt_lt_of_not_mem hk hS) (cnt_lt_of_not_mem hk hT)⟩

/-- (E2) follows from its rank-level form. -/
lemma E2c_of_rank {S T : Finset Card}
    (h : ∀ j ∈ Icc 1 n,
      (0 < cnt m S j → 0 < cnt m T j → Eq n m b S j + ρ ≤ 0) ∧
      (cnt m S j < m → 0 < cnt m T j → Eq n m b S j ≤ 0) ∧
      (0 < cnt m S j → cnt m T j < m → 0 ≤ Eq n m b S j + ρ) ∧
      (cnt m S j < m → cnt m T j < m → 0 ≤ Eq n m b S j)) : E2c n m ρ b S T := by
  rintro ⟨i, k⟩ hc
  rw [mem_deck] at hc
  obtain ⟨hi, hk⟩ := hc
  obtain ⟨h1, h2, h3, h4⟩ := h i hi
  exact ⟨fun hS hT => h1 (cnt_pos_of_mem hk hS) (cnt_pos_of_mem hk hT),
    fun hS hT => h2 (cnt_lt_of_not_mem hk hS) (cnt_pos_of_mem hk hT),
    fun hS hT => h3 (cnt_pos_of_mem hk hS) (cnt_lt_of_not_mem hk hT),
    fun hS hT => h4 (cnt_lt_of_not_mem hk hS) (cnt_lt_of_not_mem hk hT)⟩

lemma psi_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    psi n (fun _ => m) j ≤ (psi n (fun _ => m) i : K) := by
  rw [psi_suits hj, psi_suits (hij.trans hj)]
  have : (i : K) ≤ j := by exact_mod_cast hij
  have : (0 : K) ≤ m := Nat.cast_nonneg _
  nlinarith

/-- **Theorem `thm:suits`(b), case (i)**: when (i) holds, never betting and calling exactly with
the cards of the highest rank is an equilibrium in pure strategies, and the first player's total
over the deals is `0`.  (This holds for every `b`.) -/
theorem suff_i (hm : 1 ≤ m) (hn : 1 ≤ n) (h : CondI n m ρ b) :
    IsEquilibrium n m ρ b (ind ∅) (ind (topRank n m)) ∧
      payoff n (fun _ => m) ρ b (ind ∅) (ind (topRank n m)) = 0 := by
  have hm0 : (0 : K) < m := by exact_mod_cast hm
  have hS : ∀ i, cnt m (∅ : Finset Card) i = 0 := fun i => by simp [cnt]
  have hE : ∀ j, Eq n m b (∅ : Finset Card) j = 0 := fun j => by simp [VNGeneral.Suits.Eq, hS]
  have hD1 : psi n (fun _ => m) 1 - ρ - (b + 2) * m ≤ (0 : K) := by
    unfold CondI at h
    rw [psi_suits hn]
    rw [show (b + 3) / 2 + (ρ : K) / (2 * m) = ((b + 3) * m + ρ) / (2 * m) by field_simp,
      le_div_iff₀ (by positivity)] at h
    push_cast at h ⊢
    nlinarith
  refine ⟨(isEquilibrium_iff' _ _).2 ⟨E1c_of_rank fun i hi => ?_, E2c_of_rank fun j hj => ?_⟩, ?_⟩
  · have hi' := mem_Icc.1 hi
    rw [hS, cnt_topRank hi]
    refine ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), ?_, ?_⟩
    · intro _ hk
      have hin : i = n := by by_contra hc; rw [if_neg hc] at hk; exact lt_irrefl 0 hk
      subst hin
      unfold Dq
      rw [cnt_topRank hi, if_pos rfl, Ioc_self, sum_empty,
        sum_eq_zero fun l hl => by
          rw [cnt_topRank (mem_Icc.2 ⟨(mem_Ico.1 hl).1, by have := (mem_Ico.1 hl).2; omega⟩),
            if_neg (by have := (mem_Ico.1 hl).2; omega)]; simp,
        psi_suits le_rfl]
      simp
    · intro _ hk
      have hin : i ≠ n := by intro hc; rw [if_pos hc] at hk; exact lt_irrefl m hk
      have hlt : i < n := lt_of_le_of_ne hi'.2 hin
      unfold Dq
      rw [cnt_topRank hi, if_neg hin,
        sum_eq_zero fun l hl => by
          rw [cnt_topRank (mem_Icc.2 ⟨(mem_Ico.1 hl).1, by have := (mem_Ico.1 hl).2; omega⟩),
            if_neg (by have := (mem_Ico.1 hl).2; omega)]; simp,
        sum_eq_single_of_mem n (mem_Ioc.2 ⟨hlt, le_rfl⟩) fun l hl hln => by
          rw [cnt_topRank (mem_Icc.2 ⟨by have := (mem_Ioc.1 hl).1; omega, (mem_Ioc.1 hl).2⟩),
            if_neg hln]; simp,
        cnt_topRank (mem_Icc.2 ⟨hn, le_rfl⟩), if_pos rfl]
      have := psi_anti (K := K) (n := n) (m := m) hi'.1 hi'.2
      simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]
      linarith
  · rw [hS, hE]
    exact ⟨fun h => absurd h (lt_irrefl 0), fun _ _ => le_rfl, fun h => absurd h (lt_irrefl 0),
      fun _ _ => le_rfl⟩
  · rw [payoff_eq_betGain]
    exact sum_eq_zero fun c _ => by simp [ind]

end ranks

/-! ### Case (ii) -/

lemma call_low {n m C i l : ℕ} (hl1 : 1 ≤ l) (hli : l < i) (hin : i ≤ n)
    (hk : cnt m (callSet n m C) i < m) : cnt m (callSet n m C) l = 0 :=
  suf_low hl1 hli hin hk

lemma call_high {n m C i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hln : l ≤ n)
    (hk : 0 < cnt m (callSet n m C) i) : cnt m (callSet n m C) l = m :=
  suf_high hi1 hil hln hk

section caseii

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m ρ : ℕ} {b : K}

lemma Eq_eq_tot (S : Finset Card) {j : ℕ} (hj : j ∈ Icc 1 n) :
    Eq n m b S j = b * (((∑ l ∈ Ico 1 (n + 1), cnt m S l : ℕ) : K) -
      (∑ l ∈ Ico 1 j, cnt m S l : ℕ) - cnt m S j) -
      (b + 2) * (∑ l ∈ Ico 1 j, cnt m S l : ℕ) - cnt m S j := by
  have h := total_cnt_split (K := K) (m := m) S hj
  rw [Finset.Ico_add_one_right_eq_Icc]
  unfold VNGeneral.Suits.Eq
  push_cast
  rw [h]
  ring

lemma total_eq (S : Finset Card) {x : ℕ} (h : ∑ l ∈ Ico 1 (n + 1), cnt m S l = x) :
    ∑ l ∈ Icc 1 n, (cnt m S l : K) = x := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← h]
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
/-- The core of the sufficiency of (ii), with the blocks written out. -/
theorem suff_ii_core (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1)
    {p t C L r G r' : ℕ} (hpL : p = m * L + r) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hG : n * m - t = m * G + r') (hr' : r' < m) (hLG : L < G) (hGn : G < n)
    (hptN : p + t < n * m) (hC1 : m * (L + 1) ≤ n * m - C) (hC2 : n * m - C ≤ m * G)
    (hCN : C ≤ n * m) (hpt : (b + 2) * p = b * t)
    (I1 : (psiC n m (p + 1) : K) - ρ ≤ (b + 2) * C) (I2 : (b + 2) * C ≤ (psiC n m p : K) - ρ)
    (I3 : (psiC n m (n * m - t + 1) : K) ≤ C) (I4 : (C : K) ≤ psiC n m (n * m - t)) :
    E1c n m ρ b (betSet n m p t) (callSet n m C) ∧ E2c n m ρ b (betSet n m p t) (callSet n m C) := by
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have hb0 : (0 : K) ≤ b := by linarith
  have hpsiCp : psiC n m p = (psi n (fun _ => m) (L + 1) : K) := by
    unfold psiC; rw [hpL, rankOf_eq hr1 hrm]
  have hpsiCv : psiC n m (n * m - t + 1) = (psi n (fun _ => m) (G + 1) : K) := by
    unfold psiC; rw [hG, add_assoc, rankOf_eq (by omega) (by omega)]
  -- counts
  have aL : ∀ i, 1 ≤ i → i ≤ L → cnt m (betSet n m p t) i = m := fun i h1 h2 =>
    a_low (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hGn := hGn)
      (hptN := hptN) h1 h2
  have aLp : cnt m (betSet n m p t) (L + 1) = r :=
    a_Lp (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hptN := hptN)
  have aM : ∀ i, L + 2 ≤ i → i ≤ G → cnt m (betSet n m p t) i = 0 := fun i h1 h2 =>
    a_mid (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hptN := hptN) h1 h2 hGn
  have aGp : cnt m (betSet n m p t) (G + 1) = m - r' :=
    a_Gp (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hptN := hptN) hGn
  have aH : ∀ i, G + 2 ≤ i → i ≤ n → cnt m (betSet n m p t) i = m := fun i h1 h2 =>
    a_high (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hr' := hr') (hLG := hLG)
      (hptN := hptN) h1 h2
  have kL : ∀ i, 1 ≤ i → i ≤ L + 1 → i ≤ n → cnt m (callSet n m C) i = 0 := fun i h1 h2 h3 =>
    k_low (hC1 := hC1) h1 h2 h3
  have kH : ∀ i, G + 1 ≤ i → i ≤ n → cnt m (callSet n m C) i = m := fun i h1 h2 =>
    k_high (hC2 := hC2) h1 h2
  have sLp : ∑ l ∈ Ico 1 (L + 1), cnt m (betSet n m p t) l = m * L :=
    sumA_Lp (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hptN := hptN)
  have sM : ∀ j, L + 2 ≤ j → j ≤ G + 1 → ∑ l ∈ Ico 1 j, cnt m (betSet n m p t) l = p :=
    fun j h1 h2 => sumA_mid (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG)
      (hptN := hptN) h1 h2 hGn
  have sT : ∑ l ∈ Ico 1 (n + 1), cnt m (betSet n m p t) l = p + t :=
    sumA_total (hpL := hpL) (hr1 := hr1) (hrm := hrm) (hG := hG) (hLG := hLG) (hptN := hptN)
  have hCtot : ∑ l ∈ Icc 1 n, (cnt m (callSet n m C) l : K) = C :=
    total_eq _ (sumK_total (hCN := hCN))
  have mem1n : ∀ l, 1 ≤ l → l ≤ n → l ∈ Icc 1 n := fun l h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have hpK : (p : K) = m * L + r := by rw [hpL]; push_cast; ring
  have hptK : (p : K) + t = ((p + t : ℕ) : K) := by push_cast; ring
  -- the values of `E`
  have hELp : Eq n m b (betSet n m p t) (L + 1) = (b + 1) * r := by
    rw [Eq_eq_tot _ (mem1n (L + 1) (by omega) (by omega)), sT, sLp, aLp]
    push_cast
    linear_combination (-1 : K) * hpt + (2 * b + 2) * hpK
  have hEM : ∀ j, L + 2 ≤ j → j ≤ G → Eq n m b (betSet n m p t) j = 0 := fun j h1 h2 => by
    rw [Eq_eq_tot _ (mem1n j (by omega) (by omega)), sT, sM j h1 (by omega), aM j h1 h2]
    push_cast
    linear_combination (-1 : K) * hpt
  have hEGp : Eq n m b (betSet n m p t) (G + 1) = -(b + 1) * (m - r') := by
    rw [Eq_eq_tot _ (mem1n (G + 1) (by omega) (by omega)), sT, sM (G + 1) (by omega) le_rfl, aGp]
    push_cast [Nat.cast_sub hr'.le]
    linear_combination (-1 : K) * hpt
  have hr'K : (r' : K) + 1 ≤ m := by exact_mod_cast hr'
  have hrK : (1 : K) ≤ r := by exact_mod_cast hr1
  refine ⟨E1c_of_rank fun i hi => ?_, E2c_of_rank fun j hj => ?_⟩
  · have hi' := mem_Icc.1 hi
    rcases le_or_gt i (L + 1) with h1 | h1
    · -- the ranks up to that of `c_p`: the second player folds
      have hk := kL i hi'.1 h1 hi'.2
      have hD := Dq_low (ρ := ρ) (b := b) (callSet n m C) hi fun l hl => kL l (mem_Icc.1 hl).1
        (by have := (mem_Icc.1 hl).2; omega) (by have := (mem_Icc.1 hl).2; omega)
      rw [hCtot] at hD
      rw [hk]
      refine ⟨fun _ h => absurd h (lt_irrefl 0), fun _ _ => ?_, fun _ h => absurd h (lt_irrefl 0),
        fun ha _ => ?_⟩
      · rw [hD]
        have := psi_anti (K := K) (n := n) (m := m) h1 (by omega)
        rw [hpsiCp] at I2
        linarith
      · have hiL : i = L + 1 := by
          by_contra hc
          rw [aL i hi'.1 (by omega)] at ha
          exact lt_irrefl m ha
        subst hiL
        rw [aLp] at ha
        have : psiC n m (p + 1) = (psi n (fun _ => m) (L + 1) : K) := by
          unfold psiC; rw [hpL, add_assoc, rankOf_eq (by omega) (by omega)]
        rw [this] at I1
        rw [hD]
        linarith
    rcases le_or_gt i G with h2 | h2
    · -- the ranks strictly between the blocks: the first player checks
      have ha := aM i (by omega) h2
      rw [ha]
      refine ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), ?_⟩
      have hpsi1 : (psi n (fun _ => m) i : K) ≤ psiC n m (p + 1) := by
        have h3 := psi_anti (K := K) (n := n) (m := m) (show L + 2 ≤ i by omega) hi'.2
        rcases lt_or_eq_of_le hrm with hr | hr
        · have : psiC n m (p + 1) = (psi n (fun _ => m) (L + 1) : K) := by
            unfold psiC; rw [hpL, add_assoc, rankOf_eq (by omega) (by omega)]
          rw [this]
          have := psi_anti (K := K) (n := n) (m := m) (show L + 1 ≤ L + 2 by omega)
            (show L + 2 ≤ n by omega)
          linarith
        · have : psiC n m (p + 1) = (psi n (fun _ => m) (L + 2) : K) := by
            unfold psiC
            rw [hpL, hr, show m * L + m + 1 = m * (L + 1) + 1 by ring, rankOf_eq le_rfl hm]
          rw [this]; exact h3
      have hpsi2 : psiC n m (n * m - t) ≤ (psi n (fun _ => m) i : K) := by
        have h3 := psi_anti (K := K) (n := n) (m := m) h2 (by omega)
        rcases Nat.eq_zero_or_pos r' with hr0 | hr0
        · have hG1 : 1 ≤ G := by omega
          have : psiC n m (n * m - t) = (psi n (fun _ => m) G : K) := by
            unfold psiC
            rw [hG, hr0, add_zero, show m * G = m * (G - 1) + m by
              rw [mul_pred_add hG1], rankOf_eq hm le_rfl, Nat.sub_add_cancel hG1]
          rw [this]; exact h3
        · have : psiC n m (n * m - t) = (psi n (fun _ => m) (G + 1) : K) := by
            unfold psiC; rw [hG, rankOf_eq hr0 hr'.le]
          rw [this]
          have := psi_anti (K := K) (n := n) (m := m) (show G ≤ G + 1 by omega) (by omega)
          linarith
      rcases Nat.eq_zero_or_pos (cnt m (callSet n m C) i) with hk0 | hk0
      · have hD := Dq_low (ρ := ρ) (b := b) (callSet n m C) hi fun l hl => by
          rcases lt_or_eq_of_le (mem_Icc.1 hl).2 with h | h
          · exact call_low (mem_Icc.1 hl).1 h hi'.2 (by rw [hk0]; omega)
          · rw [h]; exact hk0
        rw [hCtot] at hD
        rw [hk0]
        refine ⟨fun _ h => absurd h (lt_irrefl 0), fun _ _ => ?_⟩
        rw [hD]; linarith
      rcases lt_or_eq_of_le (cnt_le (m := m) (callSet n m C) i) with hkm | hkm
      · -- the second player calls with part of the rank
        have hlow : ∑ l ∈ Ico 1 i, (cnt m (callSet n m C) l : K) = 0 :=
          sum_Ico_zero _ _ fun l hl => by
            rw [call_low (mem_Ico.1 hl).1 (mem_Ico.1 hl).2 hi'.2 hkm]; simp
        have hhigh := sum_Ioc_const (K := K) (n := n) i hi'.2
          (fun l => (cnt m (callSet n m C) l : K)) m fun l hl => by
            rw [call_high hi'.1 (mem_Ioc.1 hl).1 (mem_Ioc.1 hl).2 hk0]
        have hD : Dq n m ρ b (callSet n m C) i + ρ < 0 := by
          unfold Dq
          rw [hlow, hhigh, psi_suits hi'.2]
          have hni : (1 : K) ≤ (n : K) - i := by
            have : ((i + 1 : ℕ) : K) ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
            push_cast at this; linarith
          have hk1 : (1 : K) ≤ cnt m (callSet n m C) i := by exact_mod_cast hk0
          nlinarith [mul_le_mul_of_nonneg_left hni (by positivity : (0 : K) ≤ b * m),
            mul_nonneg (by linarith : (0 : K) ≤ b - 1) (by linarith : (0 : K) ≤ m)]
        exact ⟨fun _ _ => hD.le, fun _ _ => by linarith⟩
      · -- the second player calls with the whole rank
        have hD := Dq_high (ρ := ρ) (b := b) (callSet n m C) hi fun l hl => by
          rcases lt_or_eq_of_le (mem_Icc.1 hl).1 with h | h
          · exact call_high hi'.1 h (mem_Icc.1 hl).2 hk0
          · rw [← h]; exact hkm
        rw [hCtot] at hD
        rw [hkm]
        refine ⟨fun _ _ => ?_, fun _ h => absurd h (lt_irrefl m)⟩
        rw [hD]
        exact mul_nonpos_of_nonneg_of_nonpos hb0 (by linarith)
    · -- the ranks from that of `c_{N-t+1}` on: the second player calls
      have hk := kH i (by omega) hi'.2
      have hD := Dq_high (ρ := ρ) (b := b) (callSet n m C) hi fun l hl =>
        kH l (by have := (mem_Icc.1 hl).1; omega) (mem_Icc.1 hl).2
      rw [hCtot] at hD
      rw [hk]
      refine ⟨fun _ _ => ?_, fun _ h => absurd h (lt_irrefl m), fun ha _ => ?_,
        fun _ h => absurd h (lt_irrefl m)⟩
      · rw [hD]
        have := psi_anti (K := K) (n := n) (m := m) (show G + 1 ≤ i by omega) hi'.2
        rw [hpsiCv] at I3
        exact mul_nonneg hb0 (by linarith)
      · have hiG : i = G + 1 := by
          by_contra hc
          rw [aH i (by omega) hi'.2] at ha
          exact lt_irrefl m ha
        subst hiG
        rw [aGp] at ha
        have : psiC n m (n * m - t) = (psi n (fun _ => m) (G + 1) : K) := by
          unfold psiC; rw [hG, rankOf_eq (by omega) hr'.le]
        rw [this] at I4
        rw [hD]
        exact mul_nonpos_of_nonneg_of_nonpos hb0 (by linarith)
  · have hj' := mem_Icc.1 hj
    rcases le_or_gt j (L + 1) with h1 | h1
    · have hk := kL j hj'.1 h1 hj'.2
      have hE := Eq_antitone (n := n) (m := m) hb0 (betSet n m p t) hj'.1 h1 (by omega)
      rw [hELp] at hE
      have : (0 : K) < (b + 1) * r := by nlinarith
      rw [hk]
      exact ⟨fun _ h => absurd h (lt_irrefl 0), fun _ h => absurd h (lt_irrefl 0),
        fun _ _ => by linarith, fun _ _ => by linarith⟩
    rcases le_or_gt j G with h2 | h2
    · rw [aM j (by omega) h2, hEM j (by omega) h2]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun _ _ => le_rfl, fun h => absurd h (lt_irrefl 0),
        fun _ _ => le_rfl⟩
    · have hk := kH j (by omega) hj'.2
      have hE := Eq_antitone (n := n) (m := m) hb0 (betSet n m p t) (show 1 ≤ G + 1 by omega)
        (show G + 1 ≤ j by omega) hj'.2
      rw [hEGp] at hE
      have hρ1 : (ρ : K) ≤ 1 := by exact_mod_cast hρ
      have : (b + 1) * 1 ≤ (b + 1) * ((m : K) - r') :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hk]
      exact ⟨fun _ _ => by linarith, fun _ _ => by linarith, fun _ h => absurd h (lt_irrefl m),
        fun _ h => absurd h (lt_irrefl m)⟩

set_option maxHeartbeats 1000000 in
/-- The value in case (ii), with the blocks written out. -/
theorem suff_ii_value (hb : 1 ≤ b) (hm : 1 ≤ m)
    {p t C L r G r' : ℕ} (hpL : p = m * L + r) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hG : n * m - t = m * G + r') (hr' : r' < m) (hLG : L < G) (hGn : G < n)
    (hptN : p + t < n * m) (hC1 : m * (L + 1) ≤ n * m - C) (hC2 : n * m - C ≤ m * G)
    (hCN : C ≤ n * m) (hpt : (b + 2) * p = b * t) :
    payoff n (fun _ => m) ρ b (ind (betSet n m p t)) (ind (callSet n m C)) =
      ∑ j ∈ Icc 1 p, (psiC n m j - ρ : K) - b * ∑ j ∈ Ioc (n * m - t) (n * m), (psiC n m j : K) := by
  have hple : p ≤ n * m - t := by omega
  have hCtot : ∑ l ∈ Icc 1 n, (cnt m (callSet n m C) l : K) = C :=
    total_eq _ (sumK_total (hCN := hCN))
  have hsub : betSet n m p t ⊆ deck n (fun _ => m) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [payoff_eq_betGain]
  have e : ∀ c, (ind (betSet n m p t) c : K) * betGain n (fun _ => m) ρ b (ind (callSet n m C)) c =
      if c ∈ betSet n m p t then betGain n (fun _ => m) ρ b (ind (callSet n m C)) c else 0 :=
    fun c => by unfold ind; split_ifs <;> simp
  rw [sum_congr rfl fun c _ => e c, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hsub,
    betSet, sum_union (disjoint_pre_suf hple)]
  have h1 : ∑ c ∈ pre n m p, betGain n (fun _ => m) ρ b (ind (callSet n m C)) c =
      ∑ c ∈ pre n m p, (fun i => (psi n (fun _ => m) i : K) - ρ - (b + 2) * C) c.1 := by
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨i, k⟩ := c
    have hc' := hc
    rw [pre, Finset.mem_filter, mem_deck] at hc'
    obtain ⟨⟨hi, hk⟩, hx⟩ := hc'
    simp only [idx] at hi hk hx
    have hiL : i ≤ L + 1 := by
      have : m * (i - 1) < m * (L + 1) := by rw [mul_add_one]; omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hk0 := k_low (hC1 := hC1) (mem_Icc.1 hi).1 hiL (mem_Icc.1 hi).2
    rw [betGain_ind]
    have hnot := not_mem_of_cnt_zero hk0 hk
    simp only [ind, hnot, ite_false, mul_zero, add_zero]
    rw [Dq_low _ hi fun l hl => k_low (hC1 := hC1) (mem_Icc.1 hl).1
      (by have := (mem_Icc.1 hl).2; omega) (by have := (mem_Icc.1 hl).2; omega), hCtot]
  have h2 : ∑ c ∈ suf n m (n * m - t), betGain n (fun _ => m) ρ b (ind (callSet n m C)) c =
      ∑ c ∈ suf n m (n * m - t), (fun i => b * (C - (psi n (fun _ => m) i : K))) c.1 := by
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨i, k⟩ := c
    have hc' := hc
    rw [suf, Finset.mem_filter, mem_deck] at hc'
    obtain ⟨⟨hi, hk⟩, hx⟩ := hc'
    simp only [idx] at hi hk hx
    have hiG : G + 1 ≤ i := by
      have h3 := mul_pred_add (m := m) (mem_Icc.1 hi).1
      have : m * G < m * i := by omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hkm := k_high (hC2 := hC2) hiG (mem_Icc.1 hi).2
    rw [betGain_ind]
    have hin := mem_of_cnt_eq hkm hk
    simp only [ind, hin, ite_true, mul_one]
    rw [Dq_high _ hi fun l hl => k_high (hC2 := hC2) (by have := (mem_Icc.1 hl).1; omega)
      (mem_Icc.1 hl).2, hCtot]
  rw [h1, h2]
  have f1 := sum_filter_idx (K := K) (n := n) hm (fun x => x ≤ p)
    (fun i => (psi n (fun _ => m) i : K) - ρ - (b + 2) * C)
  have f2 := sum_filter_idx (K := K) (n := n) hm (fun x => n * m - t < x)
    (fun i => b * (C - (psi n (fun _ => m) i : K)))
  have e1 : (Icc 1 (n * m)).filter (fun x => x ≤ p) = Icc 1 p := by
    ext x; simp only [Finset.mem_filter, mem_Icc]; omega
  have e2 : (Icc 1 (n * m)).filter (fun x => n * m - t < x) = Ioc (n * m - t) (n * m) := by
    ext x; simp only [Finset.mem_filter, mem_Icc, mem_Ioc]; omega
  rw [e1] at f1
  rw [e2] at f2
  rw [pre, f1, suf, f2]
  simp only [psiC]
  have eA : ∑ x ∈ Icc 1 p, ((psi n (fun _ => m) (rankOf m x) : K) - ρ - (b + 2) * C) =
      ∑ x ∈ Icc 1 p, (psi n (fun _ => m) (rankOf m x) : K) - p * ρ - p * ((b + 2) * C) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, nsmul_eq_mul]
  have eB : ∑ x ∈ Ioc (n * m - t) (n * m), b * ((C : K) - psi n (fun _ => m) (rankOf m x)) =
      b * (t * C) - b * ∑ x ∈ Ioc (n * m - t) (n * m), (psi n (fun _ => m) (rankOf m x) : K) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, Nat.card_Ioc, show n * m - (n * m - t) = t by omega,
      nsmul_eq_mul, mul_sub]
  have eC : ∑ x ∈ Icc 1 p, ((psi n (fun _ => m) (rankOf m x) : K) - ρ) =
      ∑ x ∈ Icc 1 p, (psi n (fun _ => m) (rankOf m x) : K) - p * ρ := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [eA, eB, eC]
  have hpt' := hpt
  linear_combination (-(C : K)) * hpt'

set_option maxHeartbeats 1000000 in
/-- **Theorem `thm:suits`(b), case (ii)**: for `b ≥ 1`, if `p ≥ 1`, `t`, `C` satisfy
`(b+2)p = bt`, `p + t < N` and the four inequalities of (ii), then betting exactly with
`c_1, …, c_p` and `c_{N-t+1}, …, c_N` and calling exactly with `c_{N-C+1}, …, c_N` is an
equilibrium in pure strategies, and the first player's total over the deals is
`∑_{j ≤ p} (ψ(c_j) - ρ) - b ∑_{j > N-t} ψ(c_j)`. -/
theorem suff_ii (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) {p t C : ℕ} (hp1 : 1 ≤ p)
    (hpt : (b + 2) * p = b * t) (hptN : p + t < n * m)
    (I1 : (psiC n m (p + 1) : K) - ρ ≤ (b + 2) * C) (I2 : (b + 2) * C ≤ (psiC n m p : K) - ρ)
    (I3 : (psiC n m (n * m - t + 1) : K) ≤ C) (I4 : (C : K) ≤ psiC n m (n * m - t)) :
    IsEquilibrium n m ρ b (ind (betSet n m p t)) (ind (callSet n m C)) ∧
      payoff n (fun _ => m) ρ b (ind (betSet n m p t)) (ind (callSet n m C)) =
        ∑ j ∈ Icc 1 p, (psiC n m j - ρ : K) -
          b * ∑ j ∈ Ioc (n * m - t) (n * m), (psiC n m j : K) := by
  have hρ0 : (0 : K) ≤ ρ := Nat.cast_nonneg _
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < m := hm
  -- the blocks
  have hdm := Nat.div_add_mod (p - 1) m
  have hmlt := Nat.mod_lt (p - 1) hm0
  set L := (p - 1) / m with hLdef
  set r := (p - 1) % m + 1 with hrdef
  have hpL : p = m * L + r := by omega
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ m := by omega
  have ht1 : 1 ≤ t := by
    by_contra h
    have h0 : t = 0 := by omega
    rw [h0] at hpt
    have : (1 : K) ≤ p := by exact_mod_cast hp1
    push_cast at hpt
    nlinarith
  set G := (n * m - t) / m with hGdef
  set r' := (n * m - t) % m with hr'def
  have hG : n * m - t = m * G + r' := (Nat.div_add_mod (n * m - t) m).symm
  have hr' : r' < m := Nat.mod_lt _ hm0
  have hGn : G < n := by
    have : m * G < m * n := by rw [mul_comm m n]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hLG' : L ≤ G := by
    by_contra h
    have : m * (G + 1) ≤ m * L := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add_one] at this
    omega
  have hpsi : ∀ i, i ≤ n → (psi n (fun _ => m) i : K) = 2 * m * ((n : K) - i) + m :=
    fun i hi => psi_suits hi
  have hpsiCp : psiC n m p = (psi n (fun _ => m) (L + 1) : K) := by
    unfold psiC; rw [hpL, rankOf_eq hr1 hrm]
  have hpsiCv : psiC n m (n * m - t + 1) = (psi n (fun _ => m) (G + 1) : K) := by
    unfold psiC; rw [hG, add_assoc, rankOf_eq (by omega) (by omega)]
  rw [hpsiCp] at I2
  rw [hpsiCv] at I3
  have hb3 : (3 : K) * C ≤ (b + 2) * C :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  -- the rank of `c_p` is below `n`
  have hLn : L + 1 < n := by
    by_contra h
    have hL : L + 1 = n := by omega
    have hGL : G + 1 = n := by omega
    rw [hL] at I2
    rw [hGL] at I3
    rw [hpsi n le_rfl] at I2 I3
    simp only [sub_self, mul_zero, zero_add] at I2 I3
    linarith
  -- `m (n - G) ≤ C ≤ m (n - L - 1)`
  have hCup : C ≤ m * (n - (L + 1)) := by
    by_contra h
    have h' : m * (n - (L + 1)) + 1 ≤ C := by omega
    have h'' : ((m * (n - (L + 1)) + 1 : ℕ) : K) ≤ C := by exact_mod_cast h'
    push_cast [Nat.cast_sub hLn.le] at h''
    rw [hpsi (L + 1) hLn.le] at I2
    have hX : (1 : K) ≤ (n : K) - (L + 1) := by
      have : ((L + 1 + 1 : ℕ) : K) ≤ n := by exact_mod_cast hLn
      push_cast at this; linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : K) ≤ m)
    push_cast at I2
    nlinarith
  have hClo : m * (n - G) ≤ C := by
    have hK : ((m * (n - G) : ℕ) : K) ≤ C := by
      push_cast [Nat.cast_sub hGn.le]
      rw [hpsi (G + 1) hGn] at I3
      have hX : (0 : K) ≤ (n : K) - (G + 1) := by
        have : ((G + 1 : ℕ) : K) ≤ n := by exact_mod_cast hGn
        push_cast at this; linarith
      have := mul_nonneg (by linarith : (0 : K) ≤ m) hX
      push_cast at I3
      nlinarith
    exact_mod_cast hK
  have hLG : L < G := by
    have : m * (n - G) ≤ m * (n - (L + 1)) := hClo.trans hCup
    have := Nat.le_of_mul_le_mul_left this hm0
    omega
  have hs1 : m * (L + 1) + m * (n - (L + 1)) = n * m := by
    rw [← mul_add, Nat.add_sub_cancel' hLn.le, mul_comm]
  have hs2 : m * G + m * (n - G) = n * m := by
    rw [← mul_add, Nat.add_sub_cancel' hGn.le, mul_comm]
  have hC1 : m * (L + 1) ≤ n * m - C := by omega
  have hC2 : n * m - C ≤ m * G := by omega
  have hCN : C ≤ n * m := by omega
  rw [← hpsiCp] at I2
  rw [← hpsiCv] at I3
  obtain ⟨e1, e2⟩ := suff_ii_core hb hm hρ hpL hr1 hrm hG hr' hLG hGn hptN hC1 hC2 hCN hpt
    I1 I2 I3 I4
  exact ⟨(isEquilibrium_iff' _ _).2 ⟨e1, e2⟩,
    suff_ii_value hb hm hpL hr1 hrm hG hr' hLG hGn hptN hC1 hC2 hCN hpt⟩

/-- **Theorem `thm:suits`(a)**: for `n` ranks and `m` suits with `nm ≥ 2`, dealt without
(`ρ = 1`) or with (`ρ = 0`) replacement, and `b ≥ 1`, the game has an equilibrium in pure
strategies if and only if (i) or (ii) holds. -/
theorem thm_suits (hb : 1 ≤ b) (hm : 1 ≤ m) (hρ : ρ ≤ 1) (hnm : 2 ≤ n * m) :
    HasPureEquilibrium n m ρ b ↔ CondI n m ρ b ∨ CondII n m ρ b := by
  constructor
  · exact necessity hb hm hρ hnm
  · rintro (h | ⟨p, t, C, hp1, hpt, hptN, I1, I2, I3, I4⟩)
    · have hn : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at hnm
        · exact h0
      exact ⟨_, _, (suff_i hm hn h).1⟩
    · exact ⟨_, _, (suff_ii hb hm hρ hp1 hpt hptN I1 I2 I3 I4).1⟩

end caseii

/-- Condition (ii) in the paper's own form, for a rational bet `b = u/v > 0`: there are whole
numbers `s ≥ 1` and `C` such that, with `p = p_s = s p₁` and `t = t_s = s t₁`
(`VonNeumann.ratP₁`, `VonNeumann.ratT₁`), `p + t < N` and the four inequalities hold. -/
theorem condII_iff_rat {n m ρ : ℕ} {b : ℚ} (hb : 0 < b) :
    CondII n m ρ b ↔ ∃ s C : ℕ, 1 ≤ s ∧
      s * VonNeumann.ratP₁ b + s * VonNeumann.ratT₁ b < n * m ∧
      (psiC n m (s * VonNeumann.ratP₁ b + 1) : ℚ) - ρ ≤ (b + 2) * C ∧
      (b + 2) * C ≤ (psiC n m (s * VonNeumann.ratP₁ b) : ℚ) - ρ ∧
      (psiC n m (n * m - s * VonNeumann.ratT₁ b + 1) : ℚ) ≤ C ∧
      (C : ℚ) ≤ psiC n m (n * m - s * VonNeumann.ratT₁ b) := by
  constructor
  · rintro ⟨p, t, C, hp1, hpt, hptN, I1, I2, I3, I4⟩
    obtain ⟨s, hs, rfl, rfl⟩ := VonNeumann.ratSolutions hb hp1 hpt
    exact ⟨s, C, hs, hptN, I1, I2, I3, I4⟩
  · rintro ⟨s, C, hs, hptN, I1, I2, I3, I4⟩
    refine ⟨s * VonNeumann.ratP₁ b, s * VonNeumann.ratT₁ b, C,
      Nat.mul_le_mul hs (VonNeumann.one_le_ratP₁ hb), ?_, hptN, I1, I2, I3, I4⟩
    push_cast
    linear_combination (s : ℚ) * VonNeumann.ratP₁_ratT₁ hb

end VNGeneral.SuitsSuff
