import KuhnLean.VNOpen.RaiseIdent

/-!
# Finitely many hands with raises: numbers of hands divisible by `N`, and one larger

Theorem `oq:thm:without` and Corollary `oq:cor:discrete`(b) of the paper *Solutions to twenty-eight
problems on von Neumann poker*.

Let the cut points `β_1`, `c_ℓ - β_{ℓ+1}`, `c_ℓ`, `t_ℓ` of the theorem on alternating bids with any
number of raises (`RaiseStatement`) be multiples of `1/N`: `Multiples K s N`.

* `thm_without`: on a deck of `n = νN` cards dealt without replacement the strategies with which the
  card `k` plays as the hands in `[k/(νN), (k+1)/(νN))` (`deck1`, `deck2`), and on a deck of
  `n = νN + 1` cards the same strategies with one inserted card (`deckSucc1`, `deckSucc2`), are an
  equilibrium in pure strategies, and the first player's total over the `n (n - 1)` deals is
  `n (n - 1) β_1`.
* `cor_discrete_b`: if `N` divides `S`, the strategies of the theorem on alternating bids applied to
  the hands `(k + 1/2)/S` are an equilibrium in pure strategies of the game with `S` hands dealt
  with replacement, with value `β_1`: the first player's total over the `S²` deals is `S² β_1`.
  `cor_discrete_b_of_transfer` derives the same from the transfer theorem (`TransferStatement`) and
  the theorem on alternating bids, as in the paper.

The first two follow from the theorem on finitely many hands, which is the hypothesis `hF`: the
strategies are those with the whole cut points `A = M β_1`, `Y_{ℓ+1} = M (c_ℓ - β_{ℓ+1})`,
`C_ℓ = M c_ℓ`, `T_ℓ = M t_ℓ`, `M = νN` (`CutsTimes K s M A Y C T`), and on the deck of `M + 1` cards
those with the cut points `A`, `Y_{ℓ+1} + 1`, `C_ℓ + 1`, `T_ℓ + 1` (`ResAux.deck1_eq` and the lemmas
after it). These cut points satisfy the conditions of the theorem on finitely many hands, with
`T_0 = A` and `T_0 = A + 1` respectively, and `ζ_ℓ = T_ℓ`.

The conditions are linear, and this is used in the form of `ResAux.Shift`: cut points that are
increased by `M` times the cut points of the theorem on alternating bids satisfy the same conditions
for `n + M` hands, with the same numbers `T_0 - A` and `T_ℓ - ζ_ℓ` (`Shift.cond_iff`,
`Shift.T0_sub`, `Shift.T_sub_zeta`). The two cases above are the shifts of the cut points
`0, 0, 0, 0` with `n = 0` and `0, 1, 1, 1` with `n = 1`.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

variable {K : ℕ} {s : ℕ → ℝ}

/-! ## Definitions -/

/-- The cut points `β_1`, `c_ℓ - β_{ℓ+1}`, `c_ℓ` and `t_ℓ` (`1 ≤ ℓ ≤ K`) of the theorem on
alternating bids with any number of raises are multiples of `1/N`: `N` times each of them is a
natural number. -/
structure Multiples (K : ℕ) (s : ℕ → ℝ) (N : ℕ) : Prop where
  mul_β : ∃ m : ℕ, (N : ℝ) * β s K 1 = m
  mul_y : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ∃ m : ℕ, (N : ℝ) * (c s K ℓ - β s K (ℓ + 1)) = m
  mul_c : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ∃ m : ℕ, (N : ℝ) * c s K ℓ = m
  mul_t : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → ∃ m : ℕ, (N : ℝ) * t s K ℓ = m

/-- The cut points of the theorem on alternating bids times `M` are the natural numbers `A = M β_1`,
`Y_{ℓ+1} = M (c_ℓ - β_{ℓ+1})`, `C_ℓ = M c_ℓ` and `T_ℓ = M t_ℓ` (`1 ≤ ℓ ≤ K`), and `T_{K+1} = M`, as
`t_{K+1} = 1`. -/
structure CutsTimes (K : ℕ) (s : ℕ → ℝ) (M A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  A_eq : (A : ℝ) = M * β s K 1
  Y_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (Y (ℓ + 1) : ℝ) = M * (c s K ℓ - β s K (ℓ + 1))
  C_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (C ℓ : ℝ) = M * c s K ℓ
  T_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 → (T ℓ : ℝ) = M * t s K ℓ

/-- The first player's strategy on the deck of `M` cards: the card `k` plays as the hand `k/M`,
which plays as all hands in `[k/M, (k+1)/M)` (first part of `thm_without`). -/
def deck1 (s : ℕ → ℝ) (K M : ℕ) (k : ℕ) : Plan1 K := strat1C s K ((k : ℝ) / M)

/-- The second player's strategy on the deck of `M` cards: the card `k` plays as the hand `k/M`,
which plays as all hands in `[k/M, (k+1)/M)` (first part of `thm_without`). -/
def deck2 (s : ℕ → ℝ) (K M : ℕ) (k : ℕ) : Plan2 K := strat2C s K ((k : ℝ) / M)

/-- The first player's strategy on the deck of `M + 1` cards: the cards below `M β_1` play as on the
deck of `M` cards, the card `M β_1` checks, and each card `k` above plays as the card `k - 1` of the
deck of `M` cards. -/
def deckSucc1 (s : ℕ → ℝ) (K M : ℕ) (k : ℕ) : Plan1 K :=
  if (k : ℝ) < M * β s K 1 then deck1 s K M k
  else if (k : ℝ) = M * β s K 1 then toPlan1 K (0, true)
  else deck1 s K M (k - 1)

/-- The second player's strategy on the deck of `M + 1` cards: the cards below `M β_1` play as on
the deck of `M` cards, the card `M β_1` folds to the first bet, and each card `k` above plays as the
card `k - 1` of the deck of `M` cards. -/
def deckSucc2 (s : ℕ → ℝ) (K M : ℕ) (k : ℕ) : Plan2 K :=
  if (k : ℝ) < M * β s K 1 then deck2 s K M k
  else if (k : ℝ) = M * β s K 1 then toPlan2 K (1, false)
  else deck2 s K M (k - 1)

/-! ## Multiples of `1/N` -/

lemma Multiples.mul {N : ℕ} (h : Multiples K s N) (ν : ℕ) : Multiples K s (ν * N) := by
  refine ⟨?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
  · obtain ⟨m, hm⟩ := h.mul_β
    exact ⟨ν * m, by push_cast; rw [← hm]; ring⟩
  · obtain ⟨m, hm⟩ := h.mul_y ℓ h1 h2
    exact ⟨ν * m, by push_cast; rw [← hm]; ring⟩
  · obtain ⟨m, hm⟩ := h.mul_c ℓ h1 h2
    exact ⟨ν * m, by push_cast; rw [← hm]; ring⟩
  · obtain ⟨m, hm⟩ := h.mul_t ℓ h1 h2
    exact ⟨ν * m, by push_cast; rw [← hm]; ring⟩

lemma Multiples.cuts (hs : Stakes K s) {M : ℕ} (h : Multiples K s M) :
    ∃ A Y C T, CutsTimes K s M A Y C T := by
  obtain ⟨A, hA⟩ := h.mul_β
  choose! Y hY using h.mul_y
  choose! C hC using h.mul_c
  choose! T hT using h.mul_t
  refine ⟨A, fun m => Y (m - 1), C, fun ℓ => if ℓ = K + 1 then M else T ℓ, hA.symm,
    fun ℓ h1 h2 => by simpa using (hY ℓ h1 h2).symm, fun ℓ h1 h2 => (hC ℓ h1 h2).symm, ?_⟩
  intro ℓ h1 h2
  by_cases hℓ : ℓ = K + 1
  · simp [hℓ, t_last hs]
  · simp only [hℓ, ite_false]
    exact (hT ℓ h1 (by omega)).symm

lemma CutsTimes.multiples {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    Multiples K s M :=
  ⟨⟨A, h.A_eq.symm⟩, fun ℓ h1 h2 => ⟨_, (h.Y_eq ℓ h1 h2).symm⟩,
    fun ℓ h1 h2 => ⟨_, (h.C_eq ℓ h1 h2).symm⟩,
    fun ℓ h1 h2 => ⟨_, (h.T_eq ℓ h1 (by omega)).symm⟩⟩

/-! ## Comparisons of hands with cut points -/

namespace ResAux

/-- What a player does who faces the `ℓ`th bet depends only on the comparisons of the hand with the
cut points with the numbers that occur. -/
lemma resp_congr {α β : Type*} [LinearOrder α] [LinearOrder β] {K : ℕ} {Y C T : ℕ → α}
    {Y' C' T' : ℕ → β} {z : α} {z' : β}
    (hY : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (z < Y (ℓ + 1) ↔ z' < Y' (ℓ + 1)))
    (hC : ∀ ℓ, 1 ≤ ℓ → ℓ < K → (z < C ℓ ↔ z' < C' ℓ))
    (hT : ∀ ℓ, 1 ≤ ℓ → ℓ < K → (z < T (ℓ + 1) ↔ z' < T' (ℓ + 1)))
    (f ℓ : ℕ) (hℓ : 1 ≤ ℓ) : resp K Y C T f ℓ z = resp K Y' C' T' f ℓ z' := by
  induction f generalizing ℓ with
  | zero => rfl
  | succ f ih =>
    unfold resp
    by_cases h1 : K < ℓ
    · simp [h1]
    have e1 := hY ℓ hℓ (by omega)
    have e2 : (ℓ < K ∧ z < C ℓ) ↔ (ℓ < K ∧ z' < C' ℓ) :=
      and_congr_right fun h => hC ℓ hℓ h
    have e3 : (ℓ = K ∨ z < T (ℓ + 1)) ↔ (ℓ = K ∨ z' < T' (ℓ + 1)) := by
      by_cases h : ℓ = K
      · simp [h]
      · simp only [h, false_or]; exact hT ℓ hℓ (by omega)
    simp only [h1, ite_false, e1, e2, e3, ih (ℓ + 2) (by omega)]

/-- The hands of `[k/M, (k+1)/M)` and the number `k` lie on the same side of a multiple of `1/M`. -/
lemma lt_cut_iff {M k P : ℕ} (hM : 0 < M) {p x : ℝ} (hx : x ∈ Set.Ico ((k : ℝ) / M) ((k + 1) / M))
    (hP : (P : ℝ) = M * p) : x < p ↔ k < P := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : p = P / M := by rw [hP]; field_simp
  constructor
  · intro h
    have h1 : (k : ℝ) / M < P / M := by rw [← hp]; exact lt_of_le_of_lt hx.1 h
    rw [div_lt_div_iff_of_pos_right hM'] at h1
    exact_mod_cast h1
  · intro h
    have h1 : ((k : ℝ) + 1) / M ≤ P / M := by
      rw [div_le_div_iff_of_pos_right hM']
      exact_mod_cast h
    rw [hp]
    exact lt_of_lt_of_le hx.2 h1

end ResAux

/-! ## Adding multiples of the cut points of the theorem -/

namespace ResAux

/-- `s_ℓ (t_ℓ - c_ℓ) = s_{ℓ-1} (V_{ℓ-1} - V_ℓ)` for `1 ≤ ℓ ≤ K`, with `V_0 = 1 - β_1`. -/
lemma s_mul_t_sub_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    s ℓ * (t s K ℓ - c s K ℓ) = s (ℓ - 1) * (V s K (ℓ - 1) - V s K ℓ) := by
  have h3 := t_sub_c hs h1 h2
  have h4 := V_rec hs h1 h2
  have h5 := (hs.d_pos h1 h2).ne'
  have h6 := (hs.sig_pos h1 h2).ne'
  have e2 : s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * V s K (ℓ + 1) =
      s ℓ * β s K (ℓ + 1) / d s ℓ := by unfold β; ring
  rw [e2] at h4
  have h7 : d s ℓ = s ℓ - s (ℓ - 1) := rfl
  have h8 : sig s ℓ = s (ℓ - 1) + s ℓ := rfl
  rw [h3]
  have h9 : s ℓ * β s K (ℓ + 1) = d s ℓ * (s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1) - V s K ℓ) := by
    rw [← h4]; field_simp; ring
  have h10 : s ℓ * ((2 * s ℓ / d s ℓ - 1) * β s K (ℓ + 1)) =
      (2 * s ℓ - d s ℓ) * (s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1) - V s K ℓ) := by
    calc s ℓ * ((2 * s ℓ / d s ℓ - 1) * β s K (ℓ + 1))
        = (2 * s ℓ - d s ℓ) / d s ℓ * (s ℓ * β s K (ℓ + 1)) := by field_simp
      _ = _ := by rw [h9]; field_simp
  have h11 : 2 * s ℓ - d s ℓ = sig s ℓ := by rw [h7, h8]; ring
  rw [mul_add, h10, h11, mul_sub]
  have h12 : sig s ℓ * (s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1)) = s (ℓ - 1) * V s K (ℓ - 1) := by
    field_simp
  rw [h12, h8]; ring

/-- `s_ℓ c_ℓ - s_{ℓ-1} t_{ℓ-1} = d_ℓ t_ℓ` for `1 ≤ ℓ ≤ K`, with `t_0 = β_1`: calling and betting are
equally good at `t_ℓ`. -/
lemma zeta_ident (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    s ℓ * c s K ℓ - s (ℓ - 1) * t s K (ℓ - 1) = d s ℓ * t s K ℓ := by
  have h3 := s_mul_t_sub_c hs h1 h2
  have h7 : d s ℓ = s ℓ - s (ℓ - 1) := rfl
  rw [h7]
  unfold t at h3 ⊢
  linear_combination -h3

/-- The cut points `A'`, `Y'`, `C'`, `T'` are the cut points `A`, `Y`, `C`, `T` increased by `M`
times the cut points `β_1`, `c_ℓ - β_{ℓ+1}`, `c_ℓ` and `t_ℓ` of the theorem, with `t_{K+1} = 1`. -/
structure Shift (K : ℕ) (s : ℕ → ℝ) (M A : ℕ) (Y C T : ℕ → ℕ) (A' : ℕ) (Y' C' T' : ℕ → ℕ) :
    Prop where
  A_eq : (A' : ℝ) = A + M * β s K 1
  Y_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (Y' (ℓ + 1) : ℝ) = Y (ℓ + 1) + M * (c s K ℓ - β s K (ℓ + 1))
  C_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (C' ℓ : ℝ) = C ℓ + M * c s K ℓ
  T_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K + 1 → (T' ℓ : ℝ) = T ℓ + M * t s K ℓ

namespace Shift

variable {M A : ℕ} {Y C T : ℕ → ℕ} {A' : ℕ} {Y' C' T' : ℕ → ℕ} {n : ℕ}

lemma bF_eq (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    bF A' Y' C' ℓ = bF A Y C ℓ + M * β s K ℓ := by
  unfold bF
  by_cases h3 : ℓ = 1
  · subst h3; simp [h.A_eq]
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [h3, ite_false, Nat.add_sub_cancel]
    rw [h.Y_eq m (by omega) (by omega), h.C_eq m (by omega) (by omega)]
    ring

lemma vF_eq (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) :
    vF (n + M) T' ℓ = vF n T ℓ + M * V s K ℓ := by
  unfold vF
  rw [h.T_eq ℓ h1 h2]
  unfold t
  push_cast; ring

lemma fF_eq (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    fF A' Y' C' T' ℓ = fF A Y C T ℓ + M * F s K ℓ := by
  unfold fF F
  rw [h.bF_eq (ℓ := ℓ - 1) (by omega) (by omega), h.Y_eq ℓ (by omega) h2,
    h.T_eq (ℓ - 1) (by omega) (by omega), ite_eq_right (show ℓ ≠ 1 by omega)]
  ring

lemma T0_eq (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') :
    T0 (n + M) s Y' = T0 n s Y + M * β s K 1 := by
  have h1 := sig_mul_F1 hs
  unfold F at h1
  rw [ite_eq_left rfl] at h1
  unfold T0
  rw [h.Y_eq 1 le_rfl hs.one_le]
  push_cast
  linear_combination (M / 2 : ℝ) * h1

lemma TR_eq (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h2 : ℓ ≤ K + 1) :
    TR (n + M) s Y' T' ℓ = TR n s Y T ℓ + M * t s K ℓ := by
  unfold TR
  by_cases h3 : ℓ = 0
  · subst h3; simp only [ite_true]; rw [h.T0_eq hs, t_zero]
  · simp only [h3, ite_false]; exact h.T_eq ℓ (by omega) h2

lemma zeta_eq (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ K) : zeta (n + M) s Y' C' T' ℓ = zeta n s Y C T ℓ + M * t s K ℓ := by
  have h3 := (hs.d_pos h1 h2).ne'
  have h4 := zeta_ident hs h1 h2
  unfold zeta
  rw [h.C_eq ℓ h1 h2, h.TR_eq hs (by omega)]
  field_simp
  linear_combination (M : ℝ) * h4

/-- The shift does not change `T_0 - A`. -/
lemma T0_sub (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') :
    T0 (n + M) s Y' - A' = T0 n s Y - A := by
  rw [h.T0_eq hs, h.A_eq]; ring

/-- The shift does not change `T_ℓ - ζ_ℓ`. -/
lemma T_sub_zeta (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ K) : (T' ℓ : ℝ) - zeta (n + M) s Y' C' T' ℓ = T ℓ - zeta n s Y C T ℓ := by
  rw [h.zeta_eq hs h1 h2, h.T_eq ℓ h1 (by omega)]; ring

/-- The shift does not change the conditions of the theorem on finitely many hands. -/
theorem cond_iff (hs : Stakes K s) (h : Shift K s M A Y C T A' Y' C' T') :
    Cond K (n + M) s A' Y' C' T' ↔ Cond K n s A Y C T := by
  have e1 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (sig s ℓ * bF A' Y' C' ℓ = d s ℓ * vF (n + M) T' ℓ ↔
      sig s ℓ * bF A Y C ℓ = d s ℓ * vF n T ℓ) := by
    intro ℓ h1 h2
    have h3 := sig_mul_β hs h1 h2
    rw [h.bF_eq h1 h2, h.vF_eq h1 (by omega)]
    constructor
    · intro h4; linear_combination h4 - (M : ℝ) * h3
    · intro h4; linear_combination h4 + (M : ℝ) * h3
  have e2 : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ K → (sig s ℓ * fF A' Y' C' T' ℓ =
      (s ℓ - s (ℓ - 2)) * (bF A' Y' C' (ℓ - 1) + vF (n + M) T' (ℓ - 1)) ↔
      sig s ℓ * fF A Y C T ℓ = (s ℓ - s (ℓ - 2)) * (bF A Y C (ℓ - 1) + vF n T (ℓ - 1))) := by
    intro ℓ h1 h2
    have h3 := sig_mul_F hs h1 h2
    rw [h.fF_eq h1 h2, h.bF_eq (ℓ := ℓ - 1) (by omega) (by omega),
      h.vF_eq (ℓ := ℓ - 1) (by omega) (by omega)]
    constructor
    · intro h4; linear_combination h4 - (M : ℝ) * h3
    · intro h4; linear_combination h4 + (M : ℝ) * h3
  have e3 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (|(T' ℓ : ℝ) - zeta (n + M) s Y' C' T' ℓ| ≤ 1 / 2 ↔
      |(T ℓ : ℝ) - zeta n s Y C T ℓ| ≤ 1 / 2) := by
    intro ℓ h1 h2
    rw [h.T_sub_zeta hs h1 h2]
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨fun ℓ h1 h2 => (e1 ℓ h1 h2).1 (a1 ℓ h1 h2), fun ℓ h1 h2 => (e2 ℓ h1 h2).1 (a2 ℓ h1 h2),
      fun ℓ h1 h2 => (e3 ℓ h1 h2).1 (a3 ℓ h1 h2)⟩
  · rintro ⟨a1, a2, a3⟩
    exact ⟨fun ℓ h1 h2 => (e1 ℓ h1 h2).2 (a1 ℓ h1 h2), fun ℓ h1 h2 => (e2 ℓ h1 h2).2 (a2 ℓ h1 h2),
      fun ℓ h1 h2 => (e3 ℓ h1 h2).2 (a3 ℓ h1 h2)⟩

end Shift

/-- The order of the cut points with `≤` in the place of `<`. -/
structure WeakOrder (K n A : ℕ) (Y C T : ℕ → ℕ) : Prop where
  A_le : A ≤ Y 2
  T_le : ∀ ℓ, 1 ≤ ℓ → ℓ < K → T ℓ ≤ Y (ℓ + 2)
  Y_le : ∀ ℓ, 1 ≤ ℓ → ℓ < K → Y (ℓ + 1) ≤ C ℓ
  Y_last : Y (K + 1) = C K
  C_le : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → C ℓ ≤ T ℓ
  T_le_n : T K ≤ n
  T_last : T (K + 1) = n

lemma WeakOrder.of_order {n A : ℕ} {Y C T : ℕ → ℕ} (h : Order K n A Y C T) :
    WeakOrder K n A Y C T :=
  ⟨h.A_lt.le, fun ℓ h1 h2 => (h.T_lt ℓ h1 h2).le, fun ℓ h1 h2 => (h.Y_lt ℓ h1 h2).le, h.Y_last,
    fun ℓ h1 h2 => (h.C_lt ℓ h1 h2).le, h.T_lt_n.le, h.T_last⟩

/-- The shift by a positive multiple of the cut points of the theorem makes the order strict. -/
theorem Shift.order (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} {A' : ℕ} {Y' C' T' : ℕ → ℕ} {n : ℕ}
    (h : Shift K s M A Y C T A' Y' C' T') (hM : 0 < M) (ho : WeakOrder K n A Y C T) :
    Order K (n + M) A' Y' C' T' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK := hs.one_le
  refine ⟨?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, ?_, fun ℓ h1 h2 => ?_, ?_, ?_⟩
  · have h3 := h.Y_eq 1 le_rfl hK
    have h4 : (A : ℝ) ≤ Y 2 := by exact_mod_cast ho.A_le
    have h5 := mul_lt_mul_of_pos_left (β_one_lt_y hs) hM'
    have : (A' : ℝ) < Y' 2 := by
      rw [h.A_eq, show (2 : ℕ) = 1 + 1 from rfl, h3]; linarith
    exact_mod_cast this
  · have h3 := h.Y_eq (ℓ + 1) (by omega) (by omega)
    have h4 : (T ℓ : ℝ) ≤ Y (ℓ + 2) := by exact_mod_cast ho.T_le ℓ h1 h2
    have h5 := mul_lt_mul_of_pos_left (t_lt_y hs (ℓ := ℓ + 1) (by omega) (by omega)) hM'
    simp only [Nat.add_sub_cancel] at h5
    have : (T' ℓ : ℝ) < Y' (ℓ + 2) := by
      rw [h.T_eq ℓ h1 (by omega), show ℓ + 2 = ℓ + 1 + 1 from rfl, h3]
      rw [show ℓ + 2 = ℓ + 1 + 1 from rfl] at h4; linarith
    exact_mod_cast this
  · have h3 := h.Y_eq ℓ h1 (by omega)
    have h4 : (Y (ℓ + 1) : ℝ) ≤ C ℓ := by exact_mod_cast ho.Y_le ℓ h1 h2
    have h5 := mul_pos hM' (β_pos hs (ℓ := ℓ + 1) (by omega) (by omega))
    have : (Y' (ℓ + 1) : ℝ) < C' ℓ := by
      rw [h3, h.C_eq ℓ h1 (by omega)]; linarith
    exact_mod_cast this
  · have h3 := h.Y_eq K hK le_rfl
    have h4 := h.C_eq K hK le_rfl
    rw [β_last hs, sub_zero, ho.Y_last, ← h4] at h3
    exact_mod_cast h3
  · have h4 : (C ℓ : ℝ) ≤ T ℓ := by exact_mod_cast ho.C_le ℓ h1 h2
    have h5 := mul_lt_mul_of_pos_left (c_lt_t hs h1 h2) hM'
    have : (C' ℓ : ℝ) < T' ℓ := by
      rw [h.C_eq ℓ h1 h2, h.T_eq ℓ h1 (by omega)]; linarith
    exact_mod_cast this
  · have h4 : (T K : ℝ) ≤ n := by exact_mod_cast ho.T_le_n
    have h5 := mul_lt_mul_of_pos_left (t_K_lt_one hs) hM'
    have : (T' K : ℝ) < (n + M : ℕ) := by
      rw [h.T_eq K hK (by omega)]; push_cast; linarith
    exact_mod_cast this
  · have h4 := h.T_eq (K + 1) (by omega) le_rfl
    rw [t_last hs, ho.T_last, mul_one] at h4
    exact_mod_cast h4

end ResAux

/-! ## The strategies are strategies with whole cut points -/

namespace ResAux

lemma plan1N_congr {α β : Type*} [LinearOrder α] [LinearOrder β] {K : ℕ} {A : α} {Y C T : ℕ → α}
    {A' : β} {Y' C' T' : ℕ → β} {z : α} {z' : β} (hA : z < A ↔ z' < A') (hT1 : z < T 1 ↔ z' < T' 1)
    (hY : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (z < Y (ℓ + 1) ↔ z' < Y' (ℓ + 1)))
    (hC : ∀ ℓ, 1 ≤ ℓ → ℓ < K → (z < C ℓ ↔ z' < C' ℓ))
    (hT : ∀ ℓ, 1 ≤ ℓ → ℓ < K → (z < T (ℓ + 1) ↔ z' < T' (ℓ + 1))) :
    plan1N K A Y C T z = plan1N K A' Y' C' T' z' := by
  unfold plan1N
  simp only [hA, hT1, resp_congr hY hC hT (K + 1) 2 (by omega)]

/-- The hands of `[k/M, (k+1)/M)` play as the number `k` with the cut points multiplied by `M`. -/
lemma strat1C_eq (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ico ((k : ℝ) / M) ((k + 1) / M)) :
    strat1C s K x = strat1F K A Y C T k := by
  have hK := hs.one_le
  unfold strat1C strat1F strat1
  rw [plan1N_congr (lt_cut_iff hM hx h.A_eq) (lt_cut_iff hM hx (h.T_eq 1 le_rfl (by omega)))
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.Y_eq ℓ h1 h2))
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.C_eq ℓ h1 h2.le))
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.T_eq (ℓ + 1) (by omega) (by omega)))]

lemma strat2C_eq (_hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) {k : ℕ} {x : ℝ} (hx : x ∈ Set.Ico ((k : ℝ) / M) ((k + 1) / M)) :
    strat2C s K x = strat2F K Y C T k := by
  unfold strat2C strat2F strat2 plan2N
  rw [resp_congr
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.Y_eq ℓ h1 h2))
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.C_eq ℓ h1 h2.le))
    (fun ℓ h1 h2 => lt_cut_iff hM hx (h.T_eq (ℓ + 1) (by omega) (by omega))) (K + 1) 1 le_rfl]

lemma left_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (k : ℝ) / M ∈ Set.Ico ((k : ℝ) / M) ((k + 1) / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact ⟨le_rfl, by rw [div_lt_div_iff_of_pos_right hM']; linarith⟩

lemma mid_mem {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ((k : ℝ) + 1 / 2) / M ∈ Set.Ico ((k : ℝ) / M) ((k + 1) / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact ⟨by rw [div_le_div_iff_of_pos_right hM']; linarith,
    by rw [div_lt_div_iff_of_pos_right hM']; linarith⟩

lemma deck1_eq (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) : deck1 s K M = strat1F K A Y C T :=
  funext fun k => strat1C_eq hs hM h (left_mem hM k)

lemma deck2_eq (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) : deck2 s K M = strat2F K Y C T :=
  funext fun k => strat2C_eq hs hM h (left_mem hM k)

lemma CutsTimes_A_lt_T (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) : A < T 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := mul_lt_mul_of_pos_left (β_one_lt_t_one hs) hM'
  rw [← h.A_eq, ← h.T_eq 1 le_rfl (by omega)] at h1
  exact_mod_cast h1

lemma CutsTimes_A_lt_Y (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) : A < Y 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := mul_lt_mul_of_pos_left (β_one_lt_y hs) hM'
  rw [← h.A_eq, ← h.Y_eq 1 le_rfl hs.one_le] at h1
  exact_mod_cast h1

lemma deckSucc1_eq (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) :
    deckSucc1 s K M = strat1F K A (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) := by
  funext k
  have hAT := CutsTimes_A_lt_T hs hM h
  unfold deckSucc1
  rw [← h.A_eq, deck1_eq hs hM h]
  have e1 : ((k : ℝ) < A) ↔ k < A := by exact_mod_cast Iff.rfl
  have e2 : ((k : ℝ) = A) ↔ k = A := by exact_mod_cast Iff.rfl
  simp only [e1, e2]
  rcases lt_trichotomy k A with h1 | h1 | h1
  · rw [ite_eq_left h1]
    unfold strat1F strat1 plan1N
    simp only [h1, ite_true]
  · have h2 : k < T 1 + 1 := by omega
    rw [ite_eq_right (by omega), ite_eq_left h1]
    unfold strat1F strat1 plan1N
    rw [ite_eq_right (show ¬ k < A by omega), ite_eq_left h2]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold strat1F strat1
    rw [plan1N_congr (A' := A) (Y' := fun m => Y m + 1) (C' := fun ℓ => C ℓ + 1)
      (T' := fun ℓ => T ℓ + 1) (z' := k) (by omega) (by omega) (fun ℓ _ _ => by omega)
      (fun ℓ _ _ => by omega) (fun ℓ _ _ => by omega)]

lemma strat2F_low {K : ℕ} (hK : 1 ≤ K) {Y C T : ℕ → ℕ} {k : ℕ} (hk : k < Y 2) :
    strat2F K Y C T k = toPlan2 K (1, false) := by
  unfold strat2F strat2 plan2N resp
  rw [ite_eq_right (show ¬ K < 1 by omega), ite_eq_left hk]

lemma deckSucc2_eq (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) :
    deckSucc2 s K M = strat2F K (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) := by
  funext k
  have hAY := CutsTimes_A_lt_Y hs hM h
  unfold deckSucc2
  rw [← h.A_eq, deck2_eq hs hM h]
  have e1 : ((k : ℝ) < A) ↔ k < A := by exact_mod_cast Iff.rfl
  have e2 : ((k : ℝ) = A) ↔ k = A := by exact_mod_cast Iff.rfl
  simp only [e1, e2]
  rcases lt_trichotomy k A with h1 | h1 | h1
  · rw [ite_eq_left h1, strat2F_low hs.one_le (by omega), strat2F_low hs.one_le (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h1, strat2F_low hs.one_le (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold strat2F strat2 plan2N
    rw [resp_congr (Y' := fun m => Y m + 1) (C' := fun ℓ => C ℓ + 1)
      (T' := fun ℓ => T ℓ + 1) (z' := k) (fun ℓ _ _ => by omega)
      (fun ℓ _ _ => by omega) (fun ℓ _ _ => by omega) (K + 1) 1 le_rfl]

/-! ## The conditions -/

lemma cond_zero (K : ℕ) (s : ℕ → ℝ) : Cond K 0 s 0 0 0 0 := by
  refine ⟨fun ℓ _ _ => by simp [bF, vF], fun ℓ _ _ => by simp [bF, vF, fF], fun ℓ _ _ => ?_⟩
  have : zeta 0 s 0 0 0 ℓ = 0 := by simp [zeta, TR, T0]
  rw [this]; norm_num

lemma T0_zero (s : ℕ → ℝ) : T0 0 s 0 = 0 := by simp [T0]

lemma zeta_zero (s : ℕ → ℝ) (ℓ : ℕ) : zeta 0 s 0 0 0 ℓ = 0 := by simp [zeta, TR, T0]

lemma T0_one (hs : Stakes K s) : T0 1 s 1 = 1 := by
  have h := hs.sig_sub_d 1
  simp only [Nat.sub_self, hs.zero] at h
  simp only [T0, Pi.one_apply, Nat.cast_one]
  linarith

lemma zeta_one (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : zeta 1 s 1 1 1 ℓ = 1 := by
  have h3 := (hs.d_pos h1 h2).ne'
  have h4 : TR 1 s 1 1 (ℓ - 1) = 1 := by
    unfold TR
    split_ifs
    · exact T0_one hs
    · simp
  unfold zeta
  rw [h4]
  simp only [Pi.one_apply, Nat.cast_one, mul_one]
  exact div_self h3

lemma cond_one (hs : Stakes K s) : Cond K 1 s 0 1 1 1 := by
  refine ⟨fun ℓ _ _ => by simp [bF, vF], fun ℓ _ _ => by simp [bF, vF, fF], fun ℓ h1 h2 => ?_⟩
  rw [zeta_one hs h1 h2]; norm_num

lemma shift_zero {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    Shift K s M 0 0 0 0 A Y C T :=
  ⟨by simp [h.A_eq], fun ℓ h1 h2 => by simp [h.Y_eq ℓ h1 h2],
    fun ℓ h1 h2 => by simp [h.C_eq ℓ h1 h2],
    fun ℓ h1 h2 => by simp [h.T_eq ℓ h1 h2]⟩

lemma shift_one {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    Shift K s M 0 1 1 1 A (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) :=
  ⟨by simp [h.A_eq],
    fun ℓ h1 h2 => by push_cast; rw [h.Y_eq ℓ h1 h2]; simp only [Pi.one_apply, Nat.cast_one]; ring,
    fun ℓ h1 h2 => by push_cast; rw [h.C_eq ℓ h1 h2]; simp only [Pi.one_apply, Nat.cast_one]; ring,
    fun ℓ h1 h2 => by push_cast; rw [h.T_eq ℓ h1 h2]; simp only [Pi.one_apply, Nat.cast_one]; ring⟩

lemma weakOrder_zero (K : ℕ) : WeakOrder K 0 0 0 0 0 :=
  ⟨by simp, fun ℓ _ _ => by simp, fun ℓ _ _ => by simp, by simp, fun ℓ _ _ => by simp, by simp,
    by simp⟩

lemma weakOrder_one (K : ℕ) : WeakOrder K 1 0 1 1 1 :=
  ⟨by simp, fun ℓ _ _ => by simp, fun ℓ _ _ => by simp, by simp, fun ℓ _ _ => by simp, by simp,
    by simp⟩

/-- The total when `T_ℓ = ζ_ℓ` for all `ℓ`. -/
lemma totalR_of_eq {n A : ℕ} {Y C T : ℕ → ℕ}
    (h : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → (T ℓ : ℝ) - zeta n s Y C T ℓ = 0) :
    totalR K n s A Y C T = A * (n - A + T0 n s Y) := by
  unfold totalR
  rw [sum_eq_zero, add_zero]
  intro ℓ hℓ
  rw [mem_Icc] at hℓ
  rw [h ℓ hℓ.1 hℓ.2, mul_zero]

end ResAux

/-! ## The theorem on decks and the corollary on hands dealt with replacement -/

namespace ResAux

lemma cuts_order (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) : Order K M A Y C T := by
  simpa using (shift_zero h).order hs hM (weakOrder_zero K)

lemma cuts_cond (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    Cond K M s A Y C T := by
  simpa using ((shift_zero h).cond_iff hs (n := 0)).2 (cond_zero K s)

lemma cuts_T0 (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    T0 M s Y = A := by
  have h1 := (shift_zero h).T0_sub hs (n := 0)
  rw [zero_add, T0_zero] at h1
  simp only [Nat.cast_zero, sub_zero] at h1
  linarith

lemma cuts_zeta (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : (T ℓ : ℝ) - zeta M s Y C T ℓ = 0 := by
  have h3 := (shift_zero h).T_sub_zeta hs (n := 0) h1 h2
  rw [zero_add, zeta_zero] at h3
  simpa using h3

lemma succ_order (hs : Stakes K s) {M : ℕ} (hM : 0 < M) {A : ℕ} {Y C T : ℕ → ℕ}
    (h : CutsTimes K s M A Y C T) :
    Order K (M + 1) A (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) := by
  have := (shift_one h).order hs hM (weakOrder_one K)
  rwa [add_comm] at this

lemma succ_cond (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    Cond K (M + 1) s A (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) := by
  have := ((shift_one h).cond_iff hs (n := 1)).2 (cond_one hs)
  rwa [add_comm] at this

lemma succ_T0 (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) :
    T0 (M + 1) s (fun m => Y m + 1) = A + 1 := by
  have h1 := (shift_one h).T0_sub hs (n := 1)
  rw [T0_one hs, add_comm 1 M] at h1
  simp only [Nat.cast_zero, sub_zero] at h1
  linarith

lemma succ_zeta (hs : Stakes K s) {M A : ℕ} {Y C T : ℕ → ℕ} (h : CutsTimes K s M A Y C T) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    ((T ℓ + 1 : ℕ) : ℝ) -
      zeta (M + 1) s (fun m => Y m + 1) (fun ℓ => C ℓ + 1) (fun ℓ => T ℓ + 1) ℓ = 0 := by
  have h3 := (shift_one h).T_sub_zeta hs (n := 1) h1 h2
  rw [add_comm 1 M, zeta_one hs h1 h2] at h3
  rw [h3]; simp

end ResAux

open ResAux

/-- **Theorem `oq:thm:without`.** Let the cut points of the theorem on alternating bids be multiples
of `1/N`, and let `ν ≥ 1`. The strategies of that theorem are constant on the intervals
`[k/(νN), (k+1)/(νN))`. On the deck of the cards `0, …, n - 1` with `n = νN`, dealt without
replacement, let the card `k` play as the hands in `[k/(νN), (k+1)/(νN))`; for `n = νN + 1` let the
cards below `νN β_1` play so, the card `νN β_1` check for the first player and fold for the second,
and each card `k > νN β_1` play as the card `k - 1` of the deck of `νN` cards. These strategies form
an equilibrium in pure strategies, and the first player's total over the `n (n - 1)` deals is
`n (n - 1) β_1`. -/
theorem thm_without
    (hF : ∀ (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ), Stakes K s → Order K n A Y C T →
      FiniteStatement K n s A Y C T)
    (hs : Stakes K s) {N : ℕ} (hN : 0 < N) (hm : Multiples K s N) {ν : ℕ} (hν : 1 ≤ ν) :
    (∀ k : ℕ, ∀ x ∈ Set.Ico ((k : ℝ) / (ν * N : ℕ)) (((k : ℝ) + 1) / (ν * N : ℕ)),
      strat1C s K x = deck1 s K (ν * N) k ∧ strat2C s K x = deck2 s K (ν * N) k) ∧
    ((game K s).IsEqW wD (ν * N) (pureS (deck1 s K (ν * N))) (pureS (deck2 s K (ν * N))) ∧
      (game K s).payW wD (ν * N) (pureS (deck1 s K (ν * N))) (pureS (deck2 s K (ν * N))) =
        ((ν * N : ℕ) : ℝ) * (((ν * N : ℕ) : ℝ) - 1) * β s K 1) ∧
    ((game K s).IsEqW wD (ν * N + 1) (pureS (deckSucc1 s K (ν * N)))
        (pureS (deckSucc2 s K (ν * N))) ∧
      (game K s).payW wD (ν * N + 1) (pureS (deckSucc1 s K (ν * N)))
          (pureS (deckSucc2 s K (ν * N))) =
        ((ν * N + 1 : ℕ) : ℝ) * (((ν * N + 1 : ℕ) : ℝ) - 1) * β s K 1) := by
  have hM : 0 < ν * N := Nat.mul_pos hν hN
  obtain ⟨A, Y, C, T, h⟩ := (hm.mul ν).cuts hs
  generalize ν * N = M at hM h ⊢
  have hA := h.A_eq
  refine ⟨fun k x hx => ?_, ?_, ?_⟩
  · rw [deck1_eq hs hM h, deck2_eq hs hM h]
    exact ⟨strat1C_eq hs hM h hx, strat2C_eq hs hM h hx⟩
  · rw [deck1_eq hs hM h, deck2_eq hs hM h]
    obtain ⟨-, h2, -, h4⟩ := hF K M s A Y C T hs (cuts_order hs hM h)
    have heq := h2.2 ⟨cuts_cond hs h, (cuts_T0 hs h).ge, by rw [cuts_T0 hs h]; linarith⟩
    refine ⟨heq, ?_⟩
    rw [h4 heq, totalR_of_eq fun ℓ h1 h2 => cuts_zeta hs h h1 h2, cuts_T0 hs h]
    linear_combination ((M : ℝ) - 1) * hA
  · rw [deckSucc1_eq hs hM h, deckSucc2_eq hs hM h]
    obtain ⟨-, h2, -, h4⟩ := hF K (M + 1) s A _ _ _ hs (succ_order hs hM h)
    have heq := h2.2 ⟨succ_cond hs h, by rw [succ_T0 hs h]; linarith, (succ_T0 hs h).le⟩
    refine ⟨heq, ?_⟩
    rw [h4 heq, totalR_of_eq fun ℓ h1 h2 => succ_zeta hs h h1 h2, succ_T0 hs h]
    push_cast
    linear_combination ((M : ℝ) + 1) * hA

/-- **Corollary `oq:cor:discrete`(b).** Let the cut points of the theorem on alternating bids be
multiples of `1/N`. If `N` divides `S`, the strategies of the theorem applied to the hands
`(k + 1/2)/S`, `0 ≤ k < S`, form an equilibrium in pure strategies of the game with `S` hands dealt
with replacement, with value `β_1`: the first player's total over the `S²` deals is `S² β_1`. -/
theorem cor_discrete_b
    (hF : ∀ (K n : ℕ) (s : ℕ → ℝ) (A : ℕ) (Y C T : ℕ → ℕ), Stakes K s → Order K n A Y C T →
      FiniteStatement K n s A Y C T)
    (hs : Stakes K s) {N : ℕ} (hm : Multiples K s N) {S : ℕ} (hS : 0 < S) (hNS : N ∣ S) :
    (game K s).IsEqW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) ∧
      (game K s).payW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) = (S : ℝ) ^ 2 * β s K 1 := by
  obtain ⟨ν, rfl⟩ := hNS
  rw [mul_comm N ν] at hS ⊢
  obtain ⟨A, Y, C, T, h⟩ := (hm.mul ν).cuts hs
  generalize ν * N = M at hS h ⊢
  have hA := h.A_eq
  have e1 : (fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / M)) = strat1F K A Y C T :=
    funext fun k => strat1C_eq hs hS h (mid_mem hS k)
  have e2 : (fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / M)) = strat2F K Y C T :=
    funext fun k => strat2C_eq hs hS h (mid_mem hS k)
  rw [e1, e2]
  obtain ⟨h1, -, h3, -⟩ := hF K M s A Y C T hs (cuts_order hs hS h)
  have heq := h1.2 ⟨cuts_cond hs h, by rw [cuts_T0 hs h]; norm_num⟩
  refine ⟨heq, ?_⟩
  rw [h3 heq, totalR_of_eq fun ℓ h1 h2 => cuts_zeta hs h h1 h2, cuts_T0 hs h]
  linear_combination (M : ℝ) * hA

/-- Corollary `oq:cor:discrete`(b) from the theorem on transfer and the theorem on alternating bids,
as in the paper. -/
theorem cor_discrete_b_of_transfer (hs : Stakes K s) (hTr : (game K s).TransferStatement)
    (hR : RaiseStatement s K) {N : ℕ} (hN : 0 < N) (hm : Multiples K s N) {S : ℕ} (hS : 0 < S)
    (hNS : N ∣ S) :
    (game K s).IsEqW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) ∧
      (game K s).payW wR S (pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S))
        (pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S)) = (S : ℝ) ^ 2 * β s K 1 := by
  obtain ⟨A, Y, C, T, h⟩ := hm.cuts hs
  have hst1 : IsStep N (pureS (strat1C s K)) := by
    intro k _ x hx
    funext p
    simp only [pureS_apply, strat1C_eq hs hN h hx, strat1C_eq hs hN h (left_mem hN k)]
  have hst2 : IsStep N (pureS (strat2C s K)) := by
    intro k _ x hx
    funext p
    simp only [pureS_apply, strat2C_eq hs hN h hx, strat2C_eq hs hN h (left_mem hN k)]
  obtain ⟨-, -, -, -, hE, hV, -⟩ := hR
  have key := hTr N S hN hS hNS _ _ hst1 hst2 hE
  obtain ⟨ν, hν⟩ := hNS
  obtain ⟨A', Y', C', T', h'⟩ := (hm.mul ν).cuts hs
  rw [mul_comm ν N, ← hν] at h'
  have e1 : sample S (pureS (strat1C s K)) =
      pureS fun k : ℕ => strat1C s K (((k : ℝ) + 1 / 2) / S) := by
    funext k p
    simp only [sample, pureS_apply, strat1C_eq hs hS h' (left_mem hS k),
      strat1C_eq hs hS h' (mid_mem hS k)]
  have e2 : sample S (pureS (strat2C s K)) =
      pureS fun k : ℕ => strat2C s K (((k : ℝ) + 1 / 2) / S) := by
    funext k p
    simp only [sample, pureS_apply, strat2C_eq hs hS h' (left_mem hS k),
      strat2C_eq hs hS h' (mid_mem hS k)]
  rw [e1, e2, hV] at key
  exact key

/-- No cut points are multiples of `1`: a common denominator of the cut points is at least `2`. -/
lemma Multiples.one_lt (hs : Stakes K s) {N : ℕ} (hN : 0 < N) (hm : Multiples K s N) : 1 < N := by
  obtain ⟨m, hm⟩ := hm.mul_β
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < m := by rw [← hm]; exact mul_pos hN' (β_one_pos hs)
  have h2 : (m : ℝ) < N := by rw [← hm]; exact mul_lt_of_lt_one_right hN' (β_one_lt_one hs)
  have h3 : 0 < m := by exact_mod_cast h1
  have h4 : m < N := by exact_mod_cast h2
  omega

/-- An example: for the stakes `1, 2` (one bet) the cut points `β_1 = 1/10`, `c_1 - β_2 = c_1 = 2/5`
and `t_1 = 7/10` are multiples of `1/10`. -/
example : Stakes 1 (fun ℓ => (ℓ : ℝ) + 1) ∧ Multiples 1 (fun ℓ => (ℓ : ℝ) + 1) 10 := by
  have hs : Stakes 1 (fun ℓ => (ℓ : ℝ) + 1) := ⟨le_rfl, by simp, fun ℓ _ => by push_cast; linarith⟩
  have hV : V (fun ℓ => (ℓ : ℝ) + 1) 1 1 = 3 / 10 := by
    norm_num [V, V1, g, gf, sig, d]
  have hβ : β (fun ℓ => (ℓ : ℝ) + 1) 1 1 = 1 / 10 := by
    unfold β; rw [hV]; norm_num [sig, d]
  have hβ2 : β (fun ℓ => (ℓ : ℝ) + 1) 1 2 = 0 := β_last hs
  have hc : c (fun ℓ => (ℓ : ℝ) + 1) 1 1 = 2 / 5 := by
    rw [c_one, hβ, hβ2]; norm_num [sig, d]
  have ht : t (fun ℓ => (ℓ : ℝ) + 1) 1 1 = 7 / 10 := by
    unfold t; rw [hV]; norm_num
  refine ⟨hs, ⟨1, by rw [hβ]; norm_num⟩, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_, fun ℓ h1 h2 => ?_⟩
  · obtain rfl : ℓ = 1 := by omega
    exact ⟨4, by rw [hc, hβ2]; norm_num⟩
  · obtain rfl : ℓ = 1 := by omega
    exact ⟨4, by rw [hc]; norm_num⟩
  · obtain rfl : ℓ = 1 := by omega
    exact ⟨7, by rw [ht]; norm_num⟩

end VNOpen.Raise
