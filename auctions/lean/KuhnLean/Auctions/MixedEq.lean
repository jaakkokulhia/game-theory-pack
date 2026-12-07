import KuhnLean.Auctions.MixedSorted
import KuhnLean.Auctions.MixedRec

/-!
# Theorem `mx:thm:eq` (Theorem 16 of the discrete auctions paper)

Suppose that ties are lost by both bidders (`TieRule.N`). For every `x ≥ 0` the auction has exactly
one symmetric equilibrium: the sorted strategy `sigmaStar x = sorted (MixedDefs.Hm x)` with the
numbers `H(k) = MixedDefs.H x k` of the recursion (`mx:eq:rec`).

* `existence`: `sigmaStar x` is a symmetric equilibrium. As in the paper, the proof verifies the
  equilibrium directly: by property (ii) the differences `U(v, k + 1) - U(v, k) = 2 (v c(k) - S)`
  do not increase with `k`, so `U(v, ·)` is concave (`concave_up`, `concave_down`), and every bid
  made by `v` satisfies the two local conditions. It does not use the existence of equilibria of
  finite games.
* `uniqueness_L`: in every symmetric equilibrium, with probabilities in any linearly ordered field
  with a floor (`ℚ` or `ℝ`), the numbers `H(k)` satisfy the recursion; `uniqueness`: the
  equilibrium agrees with `sigmaStar x` on `X × X`.
* `thm16`: `IsSymEq .N x σ ↔ σ = sigmaStar x` on `X × X` (`ℚ`-valued strategies);
  `thm16_existsUnique`: exactly one symmetric equilibrium as a function on `X × X`;
  `thm16_real`: the same among real-valued strategies.
* (i) and (ii): `MixedRec.thm16_i`, `MixedRec.thm16_ii`;
  (iii): `thm16_iii_a`, `thm16_iii_b`; (iv): `thm16_iv`.
* The facts on `T` stated with the recursion: `MixedDefs.T_le` (`T ≤ x`), `MixedDefs.H_T`,
  `MixedDefs.H_lt_of_lt_T` (`T` is the first `k` with `H(k) = S`), `MixedDefs.H_eq_of_le`
  (`H(k) = S` for `T < k ≤ x`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Auctions.MixedEq

open Auctions.MixedModel Auctions.MixedSorted Auctions.MixedPhi

section Generic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem overlap_pos_iff {v : ℕ} {lo hi : K} :
    0 < overlap v lo hi ↔ lo < v + 1 ∧ (v : K) < hi ∧ lo < hi := by
  unfold overlap
  rw [lt_max_iff, sub_pos, lt_min_iff, max_lt_iff, max_lt_iff]
  constructor
  · rintro (h | ⟨⟨_, h2⟩, h3, h4⟩)
    · exact absurd h (lt_irrefl 0)
    · exact ⟨h2, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact Or.inr ⟨⟨by linarith, h1⟩, h2, h3⟩

/-- Strategies that agree on `X × X` have the same symmetric equilibria. -/
theorem isSymEq_congr {r : TieRule} {x : ℕ} {σ σ' : ℕ → ℕ → K}
    (hσ : ∀ v ≤ x, ∀ k ≤ x, σ v k = σ' v k) : IsSymEq r x σ ↔ IsSymEq r x σ' := by
  have hexp : ∀ v b, expPay r x σ v b = expPay r x σ' v b := by
    intro v b
    unfold expPay
    congr 1
    refine sum_congr rfl fun u hu => sum_congr rfl fun b' hb' => ?_
    rw [hσ u (by have := mem_range.mp hu; omega) b' (by have := mem_range.mp hb'; omega)]
  have hstrat : IsStrategy x σ ↔ IsStrategy x σ' := by
    unfold IsStrategy
    refine forall₂_congr fun v hv => ?_
    rw [sum_congr rfl fun b hb => hσ v hv b (by have := mem_range.mp hb; omega)]
    exact and_congr (forall₂_congr fun b hb => by rw [hσ v hv b hb]) Iff.rfl
  unfold IsSymEq
  rw [hstrat]
  refine and_congr Iff.rfl (forall₂_congr fun v hv => forall₂_congr fun b hb => ?_)
  rw [hσ v hv b hb]
  simp only [hexp]

/-- Concavity, upwards: if `c` is nonincreasing and `v c(k) ≤ S`, then no bid above `k` is better
than `k`. -/
theorem concave_up {G cc : ℕ → K} (hcc : Antitone cc) (hG : ∀ j, G (j + 1) = G j + cc j)
    {v S : K} (hv : 0 ≤ v) {k : ℕ} (h2 : v * cc k ≤ S) {b : ℕ} (hkb : k ≤ b) :
    2 * v * G b - 2 * S * b ≤ 2 * v * G k - 2 * S * k := by
  induction b, hkb using Nat.le_induction with
  | base => exact le_rfl
  | succ b hkb ih =>
    have h := hcc hkb
    rw [hG b]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hv]

/-- Concavity, downwards: if `c` is nonincreasing and `v c(k - 1) ≥ S`, then no bid below `k` is
better than `k`. -/
theorem concave_down {G cc : ℕ → K} (hcc : Antitone cc) (hG : ∀ j, G (j + 1) = G j + cc j)
    {v S : K} (hv : 0 ≤ v) {k : ℕ} (h1 : S ≤ v * cc (k - 1)) {b : ℕ} (hbk : b ≤ k) :
    2 * v * G b - 2 * S * b ≤ 2 * v * G k - 2 * S * k := by
  induction hbk using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ b hbk ih =>
    have h := hcc (show b ≤ k - 1 by omega)
    rw [hG b] at ih
    push_cast at ih
    nlinarith [mul_le_mul_of_nonneg_left h hv]

/-- A value that makes the bid `b` with probability 1 makes no other bid. -/
theorem pure_unique {x : ℕ} {σ : ℕ → ℕ → K} (hσ : IsStrategy x σ) {v b b' : ℕ} (hv : v ≤ x)
    (hb : b ≤ x) (h1 : σ v b = 1) (hb' : b' ≤ x) (hpos : 0 < σ v b') : b' = b := by
  by_contra hne
  have hsub : ({b, b'} : Finset ℕ) ⊆ range (x + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
  have := sum_le_sum_of_subset_of_nonneg hsub fun j hj _ =>
    (hσ v hv).1 j (by have := mem_range.mp hj; omega)
  rw [sum_pair (Ne.symm hne), (hσ v hv).2, h1] at this
  linarith

end Generic

/-! ## Existence -/

/-- The sorted strategy with the numbers of the recursion (`mx:eq:rec`):
`σ*(v)(k) = |[v, v + 1) ∩ [H(k - 1), H(k))|`. -/
def sigmaStar (x : ℕ) : ℕ → ℕ → ℚ := sorted (MixedDefs.Hm x)

theorem sortedNumbers_rec (x : ℕ) : SortedNumbers x (MixedDefs.Hm x) where
  zero := MixedDefs.Hm_zero x
  mono := MixedRec.Hm_mono x
  top := by rw [MixedDefs.Hm_succ, MixedDefs.H_self]

theorem sigmaStar_isStrategy (x : ℕ) : IsStrategy x (sigmaStar x) :=
  isStrategy_sorted (sortedNumbers_rec x)

/-- In `σ*`, the expected number of values that bid `k` is `c(k)` of the recursion. -/
theorem c_sigmaStar {x k : ℕ} (hk : k ≤ x) : c x (sigmaStar x) k = MixedDefs.c x k := by
  rw [sigmaStar, c_sorted (sortedNumbers_rec x) hk, MixedDefs.Hm_succ]
  rfl

theorem L_sigmaStar {x k : ℕ} (hk : k ≤ x + 1) : L x (sigmaStar x) k = MixedDefs.Hm x k :=
  L_sorted (sortedNumbers_rec x) hk

/-- Theorem 16, existence: the sorted strategy with the numbers of the recursion is a symmetric
equilibrium, proved through the concavity of `U(v, ·)`. -/
theorem existence (x : ℕ) : IsSymEq .N x (sigmaStar x) := by
  rw [isSymEq_iff_U]
  refine ⟨sigmaStar_isStrategy x, ?_⟩
  intro v hv k hk hpos b' hb'
  rw [U_N, U_N, L_sigmaStar (by omega), L_sigmaStar (by omega)]
  unfold sigmaStar sorted at hpos
  obtain ⟨hlo, hhi, -⟩ := overlap_pos_iff.mp hpos
  rw [MixedDefs.Hm_succ] at hhi
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  have hvx : (v : ℚ) ≤ x := by exact_mod_cast hv
  have hkT : k ≤ MixedDefs.T x := by
    by_contra hlt
    push Not at hlt
    rw [MixedRec.Hm_eq_of_lt hlt] at hlo
    linarith
  have hG : ∀ j, MixedDefs.Hm x (j + 1) = MixedDefs.Hm x j + MixedDefs.c x j := by
    intro j; rw [MixedDefs.Hm_succ]; unfold MixedDefs.c; ring
  have h2 : (v : ℚ) * MixedDefs.c x k ≤ x + 1 := by
    have hc := MixedRec.c_nonneg x k
    rcases lt_or_eq_of_le hkT with hlt | heq
    · have hi := (MixedRec.thm16_i_lt hlt).1
      have hvce : (v : ℚ) ≤ (⌈MixedDefs.H x k⌉ : ℚ) - 1 := by
        have h3 : (v : ℤ) < ⌈MixedDefs.H x k⌉ := by
          rw [Int.lt_ceil]; push_cast; exact hhi
        have h4 : (v : ℤ) ≤ ⌈MixedDefs.H x k⌉ - 1 := by omega
        exact_mod_cast h4
      nlinarith [mul_le_mul_of_nonneg_right hvce hc]
    · rw [heq] at hc ⊢
      have := MixedRec.thm16_i_T x
      nlinarith [mul_le_mul_of_nonneg_right hvx hc]
  rcases le_total k b' with hkb | hbk
  · exact concave_up (MixedRec.c_antitone x) hG hv0 h2 hkb
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have : b' = 0 := by omega
      subst this; rw [hk0]
    · have h1 : (x : ℚ) + 1 ≤ v * MixedDefs.c x (k - 1) := by
        have hk1 : k - 1 < MixedDefs.T x := by omega
        have hi := (MixedRec.thm16_i_lt hk1).2
        have hHk : MixedDefs.H x (k - 1) = MixedDefs.Hm x k := by
          rw [← MixedDefs.Hm_succ]; congr 1; omega
        have hfl : (⌊MixedDefs.H x (k - 1)⌋ : ℚ) ≤ v := by
          have h3 : ⌊MixedDefs.H x (k - 1)⌋ < (v : ℤ) + 1 := by
            rw [Int.floor_lt]; push_cast; rw [hHk]; exact hlo
          have h4 : ⌊MixedDefs.H x (k - 1)⌋ ≤ (v : ℤ) := by omega
          exact_mod_cast h4
        have hc := MixedRec.c_nonneg x (k - 1)
        nlinarith [mul_le_mul_of_nonneg_right hfl hc]
      exact concave_down (MixedRec.c_antitone x) hG hv0 h1 hbk

/-! ## Uniqueness -/

section Uniqueness
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Theorem 16, uniqueness: in every symmetric equilibrium (ties lost), with probabilities in any
linearly ordered field with a floor, the numbers `H(k - 1) = L(k)` are those of the recursion. -/
theorem uniqueness_L {x : ℕ} {σ : ℕ → ℕ → K} (h : IsSymEq .N x σ) :
    ∀ k ≤ x + 1, L x σ k = ((MixedDefs.Hm x k : ℚ) : K) := by
  have hσ := h.1
  set G := L x σ with hGdef
  have hS : (0 : K) < (x : K) + 1 := by positivity
  have hG0 : G 0 = 0 := L_zero
  have hGsucc : ∀ j, G (j + 1) = G j + c x σ j := L_succ
  have hGtop : G (x + 1) = (x : K) + 1 := L_top hσ
  have hGle : ∀ j ≤ x + 1, G j ≤ (x : K) + 1 := fun j hj => L_le hσ hj
  have hGnn : ∀ j ≤ x + 1, 0 ≤ G j := fun j hj => L_nonneg hσ hj
  have hGmono : ∀ i j, i ≤ j → j ≤ x + 1 → G i ≤ G j := fun i j hij hj => L_mono hσ hij hj
  have hmade : ∀ b ≤ x, 0 < c x σ b → ∃ u ≤ x, 0 < σ u b := by
    intro b hb hpos
    by_contra hne
    push Not at hne
    have : c x σ b ≤ 0 := sum_nonpos fun u hu => hne u (by have := mem_range.mp hu; omega)
    linarith
  have hcpos_of_made : ∀ u ≤ x, ∀ b ≤ x, 0 < σ u b → 0 < c x σ b := by
    intro u hu b hb hpos
    exact lt_of_lt_of_le hpos (single_le_sum (f := fun w => σ w b)
      (fun w hw => (hσ w (by have := mem_range.mp hw; omega)).1 b hb) (mem_range.mpr (by omega)))
  -- a bid `b ≥ 1` that is made has `c(b - 1) > 0`
  have step1 : ∀ b ≤ x, 1 ≤ b → 0 < c x σ b → 0 < c x σ (b - 1) := by
    intro b hb hb1 hpos
    obtain ⟨u, hu, hub⟩ := hmade b hb hpos
    have hopt := U_le h hu hb hub (show b - 1 ≤ x by omega)
    have hd := diff_N (x := x) (σ := σ) u (b - 1)
    rw [show b - 1 + 1 = b by omega] at hd
    have hc := c_nonneg hσ (show b - 1 ≤ x by omega)
    by_contra hne
    push Not at hne
    have h0 : c x σ (b - 1) = 0 := le_antisymm hne hc
    rw [h0] at hd
    linarith
  -- `Tσ`: the first `k` with `H(k) = S`
  have hex : ∃ k, G (k + 1) = (x : K) + 1 := ⟨x, hGtop⟩
  set Tσ := Nat.find hex with hTσ
  have hT_spec : G (Tσ + 1) = (x : K) + 1 := Nat.find_spec hex
  have hT_le : Tσ ≤ x := Nat.find_min' hex hGtop
  have hT_min : ∀ k < Tσ, G (k + 1) < (x : K) + 1 := fun k hk =>
    lt_of_le_of_ne (hGle _ (by omega)) (Nat.find_min hex hk)
  have hGT_lt : G Tσ < (x : K) + 1 := by
    rcases Nat.eq_zero_or_pos Tσ with h0 | h0
    · rw [h0, hG0]; exact hS
    · have := hT_min (Tσ - 1) (by omega)
      rwa [show Tσ - 1 + 1 = Tσ by omega] at this
  have hcT : c x σ Tσ = (x : K) + 1 - G Tσ := by rw [← hT_spec, hGsucc]; ring
  have hcTpos : 0 < c x σ Tσ := by rw [hcT]; linarith
  have hGabove : ∀ j, Tσ + 1 ≤ j → j ≤ x + 1 → G j = (x : K) + 1 := fun j hj hjx =>
    le_antisymm (hGle j hjx) (hT_spec ▸ hGmono _ _ hj hjx)
  -- every bid up to `Tσ` has `c > 0`
  have step2 : ∀ k ≤ Tσ, 0 < c x σ k := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact hcTpos
    | of_succ k hk ih =>
      have := step1 (k + 1) (by omega) (by omega) ih
      simpa using this
  -- `H(k) = φ(H(k - 1))` for `k < Tσ`
  have step3 : ∀ k < Tσ, G (k + 1) = MixedDefs.phi (x + 1) (G k) := by
    intro k hk
    have hck := step2 k hk.le
    have hck1 := step2 (k + 1) hk
    have haf : G k < G (k + 1) := by rw [hGsucc]; linarith
    have hf2 : G (k + 1) < G (k + 1 + 1) := by rw [hGsucc (k + 1)]; linarith
    have hG2S : G (k + 1 + 1) ≤ (x : K) + 1 := hGle _ (by omega)
    have ha0 : 0 ≤ G k := hGnn k (by omega)
    have hfS : G (k + 1) < (x : K) + 1 := by linarith
    have hf0 : 0 < G (k + 1) := by linarith
    -- the value `⌈f⌉ - 1` makes the bid `k`
    have hce1 : (1 : ℤ) ≤ ⌈G (k + 1)⌉ := by
      have : (0 : ℤ) < ⌈G (k + 1)⌉ := by rw [Int.lt_ceil]; push_cast; exact hf0
      omega
    have hceS : ⌈G (k + 1)⌉ ≤ (x : ℤ) + 1 := by
      rw [Int.ceil_le]; push_cast; linarith
    have hv1Z : (((⌈G (k + 1)⌉ - 1).toNat : ℕ) : ℤ) = ⌈G (k + 1)⌉ - 1 :=
      Int.toNat_of_nonneg (by omega)
    have hv1Q : (((⌈G (k + 1)⌉ - 1).toNat : ℕ) : K) = (⌈G (k + 1)⌉ : K) - 1 := by
      have : ((((⌈G (k + 1)⌉ - 1).toNat : ℕ) : ℤ) : K) = ((⌈G (k + 1)⌉ - 1 : ℤ) : K) := by
        rw [hv1Z]
      push_cast at this
      exact this
    have hv1x : (⌈G (k + 1)⌉ - 1).toNat ≤ x := by omega
    have hmake1 : 0 < σ ((⌈G (k + 1)⌉ - 1).toNat) k := by
      rw [eq_sorted h hv1x (by omega)]
      unfold sorted
      rw [overlap_pos_iff, hv1Q]
      refine ⟨?_, ?_, haf⟩
      · linarith [Int.le_ceil (G (k + 1))]
      · linarith [Int.ceil_lt_add_one (G (k + 1))]
    -- the value `⌊f⌋` makes the bid `k + 1`
    have hfl0 : (0 : ℤ) ≤ ⌊G (k + 1)⌋ := Int.floor_nonneg.mpr hf0.le
    have hflx : ⌊G (k + 1)⌋ ≤ (x : ℤ) := by
      have : ⌊G (k + 1)⌋ < (x : ℤ) + 1 := by rw [Int.floor_lt]; push_cast; exact hfS
      omega
    have hv2Z : ((⌊G (k + 1)⌋.toNat : ℕ) : ℤ) = ⌊G (k + 1)⌋ := Int.toNat_of_nonneg hfl0
    have hv2Q : ((⌊G (k + 1)⌋.toNat : ℕ) : K) = (⌊G (k + 1)⌋ : K) := by
      have : (((⌊G (k + 1)⌋.toNat : ℕ) : ℤ) : K) = ((⌊G (k + 1)⌋ : ℤ) : K) := by rw [hv2Z]
      push_cast at this
      exact this
    have hv2x : ⌊G (k + 1)⌋.toNat ≤ x := by omega
    have hmake2 : 0 < σ (⌊G (k + 1)⌋.toNat) (k + 1) := by
      rw [eq_sorted h hv2x (by omega)]
      unfold sorted
      rw [overlap_pos_iff, hv2Q]
      refine ⟨?_, ?_, hf2⟩
      · exact Int.lt_floor_add_one _
      · linarith [Int.floor_le (G (k + 1))]
    -- neither gains from the bid of the other
    have hopt1 := U_le h hv1x (by omega : k ≤ x) hmake1 (show k + 1 ≤ x by omega)
    have hopt2 := U_le h hv2x (by omega : k + 1 ≤ x) hmake2 (show k ≤ x by omega)
    have hd1 := diff_N (x := x) (σ := σ) ((⌈G (k + 1)⌉ - 1).toNat) k
    have hd2 := diff_N (x := x) (σ := σ) (⌊G (k + 1)⌋.toNat) k
    have hck_eq : c x σ k = G (k + 1) - G k := by rw [hGsucc]; ring
    rw [hv1Q, hck_eq] at hd1
    rw [hv2Q, hck_eq] at hd2
    have hA : ((⌈G (k + 1)⌉ : K) - 1) * (G (k + 1) - G k) ≤ ((x + 1 : ℕ) : K) := by
      push_cast; linarith
    have hB : ((x + 1 : ℕ) : K) ≤ (⌊G (k + 1)⌋ : K) * (G (k + 1) - G k) := by
      push_cast; linarith
    exact (lemma15_a (K := K) (S := x + 1) (Nat.succ_pos x) haf).mpr ⟨hA, hB⟩
  -- `φ(H(Tσ - 1)) ≥ S`
  have step4 : (x : K) + 1 ≤ MixedDefs.phi (x + 1) (G Tσ) := by
    have hxT : 0 < σ x Tσ := by
      obtain ⟨u, hu, hu'⟩ := hmade Tσ hT_le hcTpos
      rcases lt_or_eq_of_le hu with hux | hux
      · have hsum := (hσ x le_rfl).2
        obtain ⟨b, hb, hxb⟩ : ∃ b ≤ x, 0 < σ x b := by
          by_contra hne
          push Not at hne
          have : ∑ b ∈ range (x + 1), σ x b ≤ 0 :=
            sum_nonpos fun b hb => hne b (by have := mem_range.mp hb; omega)
          linarith
        have h1 := lemma14_c h hux le_rfl hT_le hb hu' hxb
        have h2 : b ≤ Tσ := by
          by_contra hlt
          push Not at hlt
          have e1 := hGabove b (by omega) (by omega)
          have e2 := hGabove (b + 1) (by omega) (by omega)
          have hcb : c x σ b = 0 := by have := hGsucc b; linarith
          have := hcpos_of_made x le_rfl b hb hxb
          linarith
        rw [← le_antisymm h2 h1]
        exact hxb
      · rw [← hux]; exact hu'
    have hxc : (x : K) * c x σ Tσ ≤ (x : K) + 1 := by
      rcases lt_or_eq_of_le hT_le with hlt | heq
      · have hopt := U_le h le_rfl hT_le hxT (show Tσ + 1 ≤ x by omega)
        have hd := diff_N (x := x) (σ := σ) x Tσ
        linarith
      · have hcx : c x σ Tσ = σ x Tσ := by
          unfold c
          rw [sum_range_succ, sum_eq_zero, zero_add]
          intro u hu
          have hu' := mem_range.mp hu
          rcases lt_or_eq_of_le ((hσ u (by omega)).1 Tσ hT_le) with hlt | heq'
          · have := lemma14_b h (by omega) hT_le hlt
            omega
          · exact heq'.symm
        have hle1 : σ x Tσ ≤ 1 := by
          have := (hσ x le_rfl).2
          rw [← this]
          exact single_le_sum (fun b hb => (hσ x le_rfl).1 b (by have := mem_range.mp hb; omega))
            (mem_range.mpr (by omega))
        rw [hcx]
        have hx0 : (0 : K) ≤ x := Nat.cast_nonneg x
        have h0 : 0 ≤ σ x Tσ := le_of_lt hxT
        nlinarith
    have hc := (lemma15_c (K := K) x (G Tσ)).mpr (by push_cast; rw [hcT] at hxc; linarith)
    push_cast at hc
    exact hc
  -- the recursion
  have hrec : ∀ k ≤ x, G (k + 1) = min ((x : K) + 1) (MixedDefs.phi (x + 1) (G k)) := by
    intro k hk
    rcases lt_trichotomy k Tσ with hlt | heq | hgt
    · have e := step3 k hlt
      have hlt' := hT_min k hlt
      rw [e] at hlt' ⊢
      exact (min_eq_right hlt'.le).symm
    · rw [heq, hT_spec]
      exact (min_eq_left step4).symm
    · rw [hGabove k (by omega) (by omega), hGabove (k + 1) (by omega) (by omega)]
      have := MixedDefs.lt_phi (K := K) (S := x + 1) (Nat.succ_pos x) ((x : K) + 1)
      exact (min_eq_left this.le).symm
  intro k hk
  induction k with
  | zero => rw [hG0, MixedDefs.Hm_zero, Rat.cast_zero]
  | succ k ih =>
    rw [hrec k (by omega), ih (by omega), MixedDefs.Hm_succ, MixedDefs.H_def, ← phi_ratCast]
    push_cast
    rfl

end Uniqueness

/-- Theorem 16, uniqueness: every symmetric equilibrium agrees with `σ*` on `X × X`. -/
theorem uniqueness {x : ℕ} {σ : ℕ → ℕ → ℚ} (h : IsSymEq .N x σ) {v k : ℕ} (hv : v ≤ x)
    (hk : k ≤ x) : σ v k = sigmaStar x v k := by
  rw [eq_sorted h hv hk, sigmaStar]
  unfold sorted
  rw [uniqueness_L h k (by omega), uniqueness_L h (k + 1) (by omega), Rat.cast_id, Rat.cast_id]

/-- Theorem 16: when ties are lost, a strategy (with rational probabilities) is a symmetric
equilibrium iff it agrees on `X × X` with the sorted strategy `σ*` with the numbers of the
recursion (`mx:eq:rec`). -/
theorem thm16 (x : ℕ) (σ : ℕ → ℕ → ℚ) :
    IsSymEq .N x σ ↔ ∀ v ≤ x, ∀ k ≤ x, σ v k = sigmaStar x v k := by
  constructor
  · intro h v hv k hk
    exact uniqueness h hv hk
  · intro h
    exact (isSymEq_congr h).mpr (existence x)

/-- A function on `X × X`, extended by `0` to `ℕ × ℕ`. -/
def extend (x : ℕ) (τ : Fin (x + 1) → Fin (x + 1) → ℚ) : ℕ → ℕ → ℚ :=
  fun v b => if h : v < x + 1 ∧ b < x + 1 then τ ⟨v, h.1⟩ ⟨b, h.2⟩ else 0

/-- Theorem 16: for every `x ≥ 0` the auction with ties lost has exactly one symmetric equilibrium
(a strategy being a function `X → X → ℚ`). -/
theorem thm16_existsUnique (x : ℕ) :
    ∃! τ : Fin (x + 1) → Fin (x + 1) → ℚ, IsSymEq .N x (extend x τ) := by
  refine ⟨fun v b => sigmaStar x v b, ?_, ?_⟩
  · refine (thm16 x _).mpr ?_
    intro v hv k hk
    simp [extend, show v < x + 1 by omega, show k < x + 1 by omega]
  · intro τ hτ
    funext v b
    have := (thm16 x _).mp hτ v (by omega) b (by omega)
    simpa [extend, v.isLt, b.isLt] using this

/-- Theorem 16 for real-valued strategies: a real-valued strategy is a symmetric equilibrium only if
it agrees on `X × X` with `σ*`. -/
theorem uniqueness_real {x : ℕ} {σ : ℕ → ℕ → ℝ} (h : IsSymEq .N x σ) {v k : ℕ} (hv : v ≤ x)
    (hk : k ≤ x) : σ v k = (sigmaStar x v k : ℝ) := by
  rw [eq_sorted h hv hk, sigmaStar]
  unfold sorted overlap
  rw [uniqueness_L h k (by omega), uniqueness_L h (k + 1) (by omega)]
  push_cast
  rfl

/-! ## Properties (iii) and (iv) -/

/-- Theorem 16(iii), first part: every value makes one bid or two consecutive bids. -/
theorem thm16_iii_a {x v : ℕ} (hv : v ≤ x) :
    ∃ k ≤ x, 0 < sigmaStar x v k ∧ ∀ b ≤ x, 0 < sigmaStar x v b → b = k ∨ b = k + 1 := by
  have hvx : (v : ℚ) ≤ x := by exact_mod_cast hv
  have hex : ∃ k, (v : ℚ) < MixedDefs.H x k := ⟨x, by rw [MixedDefs.H_self]; linarith⟩
  have hk0_spec : (v : ℚ) < MixedDefs.H x (Nat.find hex) := Nat.find_spec hex
  have hk0_le : Nat.find hex ≤ x := Nat.find_min' hex (by rw [MixedDefs.H_self]; linarith)
  have hlow : MixedDefs.Hm x (Nat.find hex) ≤ v := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, MixedDefs.Hm_zero]; exact Nat.cast_nonneg v
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      have e := MixedDefs.Hm_succ x (Nat.find hex - 1)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at e
      rw [e]
      exact this
  refine ⟨Nat.find hex, hk0_le, ?_, ?_⟩
  · unfold sigmaStar sorted
    rw [overlap_pos_iff, MixedDefs.Hm_succ]
    exact ⟨by linarith, hk0_spec, by linarith⟩
  · intro b hb hpos
    unfold sigmaStar sorted at hpos
    rw [overlap_pos_iff, MixedDefs.Hm_succ] at hpos
    obtain ⟨h1, h2, -⟩ := hpos
    have hkb : Nat.find hex ≤ b := Nat.find_min' hex h2
    by_contra hne
    push Not at hne
    have hH1 : (v : ℚ) + 1 ≤ MixedDefs.H x (Nat.find hex + 1) := by
      rcases lt_or_ge (Nat.find hex + 1) (MixedDefs.T x) with hlt | hge
      · have := MixedRec.one_lt_c hlt
        rw [MixedRec.H_eq_Hm_add_c, MixedDefs.Hm_succ]
        linarith
      · rw [MixedDefs.H_eq_of_le hge]; linarith
    have hmono : MixedDefs.H x (Nat.find hex + 1) ≤ MixedDefs.Hm x b := by
      rw [← MixedDefs.Hm_succ]; exact MixedRec.Hm_monotone x (by omega)
    linarith

/-- Theorem 16(iii), second part: a value `v` that makes the bids `k` and `k + 1` satisfies
`v c(k) = S`. -/
theorem thm16_iii_b {x v k : ℕ} (hv : v ≤ x) (hk : k + 1 ≤ x) (h1 : 0 < sigmaStar x v k)
    (h2 : 0 < sigmaStar x v (k + 1)) : (v : ℚ) * MixedDefs.c x k = x + 1 := by
  have e := existence x
  have u1 := U_le e hv (by omega) h1 hk
  have u2 := U_le e hv hk h2 (show k ≤ x by omega)
  have hd := diff_N (x := x) (σ := sigmaStar x) v k
  rw [c_sigmaStar (by omega)] at hd
  linarith

/-- A strategy in which every value makes one bid (with probability 1). -/
def IsPure (x : ℕ) (σ : ℕ → ℕ → ℚ) : Prop := ∀ v ≤ x, ∃ b ≤ x, σ v b = 1

/-- Theorem 16(iv): the equilibrium is in pure strategies iff `x ≤ 2`. -/
theorem thm16_iv (x : ℕ) : IsPure x (sigmaStar x) ↔ x ≤ 2 := by
  constructor
  · intro hpure
    by_contra hx
    push Not at hx
    have hT1 := MixedRec.one_le_T (x := x) (by omega)
    have hTx := MixedDefs.T_le x
    -- every `H(k)`, `k < T`, is an integer
    have hint : ∀ k < MixedDefs.T x, ((⌊MixedDefs.H x k⌋ : ℤ) : ℚ) = MixedDefs.H x k := by
      intro k hk
      by_contra hne
      have hlt : (⌊MixedDefs.H x k⌋ : ℚ) < MixedDefs.H x k := lt_of_le_of_ne (Int.floor_le _) hne
      have hfl1 := MixedRec.floor_H_pos hk
      have hHS := MixedDefs.H_lt_of_lt_T hk
      have hflx : ⌊MixedDefs.H x k⌋ ≤ (x : ℤ) := by
        have : ⌊MixedDefs.H x k⌋ < (x : ℤ) + 1 := by rw [Int.floor_lt]; push_cast; exact hHS
        omega
      have hvZ : ((⌊MixedDefs.H x k⌋.toNat : ℕ) : ℤ) = ⌊MixedDefs.H x k⌋ :=
        Int.toNat_of_nonneg (by omega)
      have hvQ : ((⌊MixedDefs.H x k⌋.toNat : ℕ) : ℚ) = (⌊MixedDefs.H x k⌋ : ℚ) := by
        have : (((⌊MixedDefs.H x k⌋.toNat : ℕ) : ℤ) : ℚ) = ((⌊MixedDefs.H x k⌋ : ℤ) : ℚ) := by
          rw [hvZ]
        push_cast at this
        exact this
      have hvx : ⌊MixedDefs.H x k⌋.toNat ≤ x := by omega
      have hk1 : k + 1 ≤ x := by omega
      have hm1 : 0 < sigmaStar x (⌊MixedDefs.H x k⌋.toNat) k := by
        unfold sigmaStar sorted
        rw [overlap_pos_iff, MixedDefs.Hm_succ, hvQ]
        have := MixedRec.one_lt_c hk
        have e := MixedRec.H_eq_Hm_add_c x k
        refine ⟨?_, hlt, by linarith⟩
        linarith [Int.lt_floor_add_one (MixedDefs.H x k)]
      have hm2 : 0 < sigmaStar x (⌊MixedDefs.H x k⌋.toNat) (k + 1) := by
        unfold sigmaStar sorted
        simp only [MixedDefs.Hm_succ]
        rw [overlap_pos_iff, hvQ]
        have := MixedRec.H_lt_H_succ hk
        refine ⟨Int.lt_floor_add_one _, by linarith, this⟩
      obtain ⟨b, hb, hb1⟩ := hpure _ hvx
      have e1 := pure_unique (sigmaStar_isStrategy x) hvx hb hb1 (by omega : k ≤ x) hm1
      have e2 := pure_unique (sigmaStar_isStrategy x) hvx hb hb1 hk1 hm2
      omega
    -- `c(T) = 1`, so `H(T - 1) = x`
    have hTm1 : MixedDefs.T x - 1 < MixedDefs.T x := by omega
    have hn1 := hint _ hTm1
    have hHm_T : MixedDefs.Hm x (MixedDefs.T x) = MixedDefs.H x (MixedDefs.T x - 1) := by
      have := MixedDefs.Hm_succ x (MixedDefs.T x - 1)
      rwa [show MixedDefs.T x - 1 + 1 = MixedDefs.T x by omega] at this
    have hiT := MixedRec.thm16_i_T x
    have hcTpos := MixedRec.c_T_pos x
    rw [MixedRec.c_T, hHm_T, ← hn1] at hiT hcTpos
    have hiTZ : (x : ℤ) * ((x : ℤ) + 1 - ⌊MixedDefs.H x (MixedDefs.T x - 1)⌋) ≤ x + 1 := by
      exact_mod_cast hiT
    have hcTposZ : 0 < (x : ℤ) + 1 - ⌊MixedDefs.H x (MixedDefs.T x - 1)⌋ := by
      exact_mod_cast hcTpos
    have hn1x : ⌊MixedDefs.H x (MixedDefs.T x - 1)⌋ = x := by
      rcases (show (x : ℤ) + 1 - ⌊MixedDefs.H x (MixedDefs.T x - 1)⌋ = 1 ∨
          2 ≤ (x : ℤ) + 1 - ⌊MixedDefs.H x (MixedDefs.T x - 1)⌋ by omega) with h | h
      · omega
      · nlinarith
    have hHx : MixedDefs.H x (MixedDefs.T x - 1) = x := by
      rw [← hn1, hn1x]; push_cast; rfl
    -- property (i) for `T - 1`
    have hi := MixedRec.thm16_i_lt hTm1
    have hc1 : MixedDefs.c x (MixedDefs.T x - 1) = x - MixedDefs.Hm x (MixedDefs.T x - 1) := by
      unfold MixedDefs.c; rw [hHx]
    rw [hc1, hHx, Int.ceil_natCast, Int.floor_natCast] at hi
    -- `H(T - 2)` is an integer
    obtain ⟨n2, hn2⟩ : ∃ n2 : ℤ, MixedDefs.Hm x (MixedDefs.T x - 1) = n2 := by
      rcases Nat.eq_zero_or_pos (MixedDefs.T x - 1) with h0 | h0
      · exact ⟨0, by rw [h0, MixedDefs.Hm_zero]; simp⟩
      · refine ⟨⌊MixedDefs.H x (MixedDefs.T x - 1 - 1)⌋, ?_⟩
        have := MixedDefs.Hm_succ x (MixedDefs.T x - 1 - 1)
        rw [show MixedDefs.T x - 1 - 1 + 1 = MixedDefs.T x - 1 by omega] at this
        rw [this, hint (MixedDefs.T x - 1 - 1) (by omega)]
    rw [hn2] at hi
    obtain ⟨hA, hB⟩ := hi
    push_cast at hA hB
    have hAZ : ((x : ℤ) - 1) * ((x : ℤ) - n2) ≤ x + 1 := by exact_mod_cast hA
    have hBZ : (x : ℤ) + 1 ≤ x * ((x : ℤ) - n2) := by exact_mod_cast hB
    have hm2 : 2 ≤ (x : ℤ) - n2 := by
      by_contra hne
      push Not at hne
      nlinarith
    have hx3 : (x : ℤ) ≤ 3 := by nlinarith
    have hx3' : (x : ℤ) = 3 := by omega
    rw [hx3'] at hAZ hm2
    have hn2_1 : n2 = 1 := by linarith
    -- but `H(T - 2) ≥ H(0) = c(0) > 1`, or `H(T - 2) = H(-1) = 0`
    rcases Nat.eq_zero_or_pos (MixedDefs.T x - 1) with h0 | h0
    · rw [h0, MixedDefs.Hm_zero, hn2_1] at hn2
      norm_num at hn2
    · have hge : MixedDefs.H x 0 ≤ MixedDefs.Hm x (MixedDefs.T x - 1) := by
        have := MixedDefs.Hm_succ x (MixedDefs.T x - 1 - 1)
        rw [show MixedDefs.T x - 1 - 1 + 1 = MixedDefs.T x - 1 by omega] at this
        rw [this]
        exact MixedRec.H_monotone x (Nat.zero_le _)
      have hc0 := MixedRec.one_lt_c (x := x) (k := 0) (by omega)
      have h00 : MixedDefs.H x 0 = MixedDefs.c x 0 := by
        unfold MixedDefs.c; rw [MixedDefs.Hm_zero]; ring
      rw [hn2, hn2_1] at hge
      push_cast at hge
      linarith
  · intro hx
    interval_cases x
    · intro v hv
      refine ⟨0, le_rfl, ?_⟩
      have hv0 : v = 0 := by omega
      subst hv0
      have h1 : MixedDefs.Hm 0 1 = 1 := by
        have := MixedDefs.H_self 0
        norm_num at this
        exact this
      unfold sigmaStar sorted overlap
      rw [MixedDefs.Hm_zero, zero_add, h1]
      norm_num
    · have hT : MixedDefs.T 1 = 0 := (MixedRec.T_eq_zero_iff 1).mpr le_rfl
      have hH0 : MixedDefs.Hm 1 1 = 2 := by
        have := MixedDefs.H_T 1
        rw [hT] at this
        rw [show MixedDefs.Hm 1 1 = MixedDefs.H 1 0 from rfl, this]
        norm_num
      intro v hv
      refine ⟨0, Nat.zero_le _, ?_⟩
      unfold sigmaStar sorted overlap
      rw [MixedDefs.Hm_zero, zero_add, hH0]
      interval_cases v <;> norm_num
    · have hphi0 : MixedDefs.phi (2 + 1) (0 : ℚ) = 2 := by
        symm
        refine (lemma15_a (K := ℚ) (S := 2 + 1) (by norm_num) (by norm_num : (0 : ℚ) < 2)).mpr
          ⟨?_, ?_⟩ <;> norm_num
      have hH0 : MixedDefs.Hm 2 1 = 2 := by
        rw [show MixedDefs.Hm 2 1 = MixedDefs.H 2 0 from rfl, MixedDefs.H_def, MixedDefs.Hm_zero,
          hphi0]
        norm_num
      have hphi2 : ((2 : ℕ) : ℚ) + 1 ≤ MixedDefs.phi (2 + 1) (2 : ℚ) := by
        have := (lemma15_c (K := ℚ) 2 2).mpr (by norm_num)
        rwa [Nat.cast_add_one] at this
      have hH1 : MixedDefs.Hm 2 2 = 3 := by
        rw [show MixedDefs.Hm 2 2 = MixedDefs.H 2 1 from rfl, MixedDefs.H_def,
          show MixedDefs.Hm 2 1 = 2 from hH0, min_eq_left hphi2]
        norm_num
      intro v hv
      interval_cases v
      · refine ⟨0, by norm_num, ?_⟩
        unfold sigmaStar sorted overlap
        rw [MixedDefs.Hm_zero, zero_add, hH0]
        norm_num
      · refine ⟨0, by norm_num, ?_⟩
        unfold sigmaStar sorted overlap
        rw [MixedDefs.Hm_zero, zero_add, hH0]
        norm_num
      · refine ⟨1, by norm_num, ?_⟩
        unfold sigmaStar sorted overlap
        rw [hH0, show (1 + 1 : ℕ) = 2 from rfl, hH1]
        norm_num

/-- Theorem 16 collected: for every `x` the strategies that are symmetric equilibria (ties lost)
are exactly those that agree with `σ*` on `X × X`; `T ≤ x` is the first `k` with `H(k) = S` and
`H(k) = S` for `k ≥ T`; and properties (i) to (iv) hold. -/
theorem thm16_all (x : ℕ) :
    (∀ σ : ℕ → ℕ → ℚ, IsSymEq .N x σ ↔ ∀ v ≤ x, ∀ k ≤ x, σ v k = sigmaStar x v k) ∧
    (MixedDefs.T x ≤ x ∧ MixedDefs.H x (MixedDefs.T x) = x + 1 ∧
      (∀ k < MixedDefs.T x, MixedDefs.H x k < x + 1) ∧
      ∀ k, MixedDefs.T x ≤ k → MixedDefs.H x k = x + 1) ∧
    -- (i)
    ((∀ k < MixedDefs.T x, ((⌈MixedDefs.H x k⌉ : ℚ) - 1) * MixedDefs.c x k ≤ x + 1 ∧
        (x : ℚ) + 1 ≤ (⌊MixedDefs.H x k⌋ : ℚ) * MixedDefs.c x k) ∧
      (x : ℚ) * MixedDefs.c x (MixedDefs.T x) ≤ x + 1) ∧
    -- (ii)
    ((∀ k < MixedDefs.T x, MixedDefs.c x (k + 1) ≤ MixedDefs.c x k) ∧
      0 < MixedDefs.c x (MixedDefs.T x) ∧ ∀ k < MixedDefs.T x, 1 < MixedDefs.c x k) ∧
    -- (iii)
    (∀ v ≤ x, ∃ k ≤ x, 0 < sigmaStar x v k ∧
        ∀ b ≤ x, 0 < sigmaStar x v b → b = k ∨ b = k + 1) ∧
    (∀ v ≤ x, ∀ k, k + 1 ≤ x → 0 < sigmaStar x v k → 0 < sigmaStar x v (k + 1) →
        (v : ℚ) * MixedDefs.c x k = x + 1) ∧
    -- (iv)
    (IsPure x (sigmaStar x) ↔ x ≤ 2) :=
  ⟨thm16 x, ⟨MixedDefs.T_le x, MixedDefs.H_T x, fun _ hk => MixedDefs.H_lt_of_lt_T hk,
      fun _ hk => MixedDefs.H_eq_of_le hk⟩,
    MixedRec.thm16_i x, MixedRec.thm16_ii x, fun _ hv => thm16_iii_a hv,
    fun _ hv _ hk h1 h2 => thm16_iii_b hv hk h1 h2, thm16_iv x⟩

end Auctions.MixedEq
