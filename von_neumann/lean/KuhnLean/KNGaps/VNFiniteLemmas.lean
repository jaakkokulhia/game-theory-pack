import KuhnLean.VonNeumann.OptimalPure
import KuhnLean.VonNeumann.Theorem3

/-!
# Finite von Neumann poker: Lemmas 1 to 4 and 6, and Theorem 3 modulo `L`, as stated

The note is `poker_notes/1_von_neumann_poker/main.tex`. The development in
`KuhnLean/VonNeumann/` proves these lemmas in the forms its proofs use: Lemma 1(a), (b) summed
over all cards (`payoff_eq_betGain`, `payoff_eq_callGain`), Lemmas 2 to 4 through the conditions
(E1), (E2) (`necessary`, `sufficient_main`, `block_gammaC_isEquilibrium`), and the slopes of
Lemma 6 only at whole numbers (`Un_ge_left`, `Un_eq_left`, ...). This file states them as the note
does:

* `lemma1a`, `lemma1b`, `lemma1c` (`lem:comparisons`): `Δ(c)` and `z(d)` card by card, their
  increments, and `z(d+1) - z(d) ≤ 0` for every strategy `β`;
* `lemma2` (`lem:shape`): the first player's pure strategy in an equilibrium is a two-block one;
* `lemma3`, `lemma3_converse` (`lem:degenerate`): parts (i) to (v), for every two-block
  representation of `S`, and the converse;
* `lemma4a`, `lemma4b`, `lemma4c` (`lem:main`);
* `lemma6_value`, `lemma6_right`, `lemma6_left` (`lem:U`): the value against `γ_C`, and the
  one-sided slopes of `U_n` at every `C`, as exact linear behaviour on a one-sided neighbourhood;
* `theorem3_mod` (`thm:second`): for `n, n' > 2 + b/2` with `n ≡ n' (mod L)` the second player
  has an optimal pure strategy at `n` exactly when at `n'`;
* `lemma1`, `lemma3_full`, `lemma4`, `lemma6`, `theorem3_full`: each of Lemmas 1, 3, 4 and 6 and
  of Theorem 3 as one statement.
-/

namespace KNGaps.VNFiniteLemmas

open Finset VonNeumann

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section lemma1

variable {n : ℕ} {b : K}

omit [IsStrictOrderedRing K] in
/-- **Lemma 1(a)**, card by card: against `γ`, betting rather than checking with card `c` changes
the first player's winnings, summed over the second player's cards `d ≠ c`, by
`Δ(c) = 2(n-c) + bγ⁻(c) - (b+2)γ⁺(c)`. -/
theorem lemma1a (γ : ℕ → K) {c : ℕ} (hc : c ∈ Icc 1 n) :
    ∑ d ∈ Icc 1 n, (if c = d then 0 else dealPayoff b c d 1 (γ d) - dealPayoff b c d 0 (γ d)) =
      betGain n b γ c := by
  have h1 : ∀ d ∈ Icc 1 n, (if c = d then (0 : K) else
      dealPayoff b c d 1 (γ d) - dealPayoff b c d 0 (γ d)) =
      if c = d then 0 else if d < c then b * γ d else 2 - (b + 2) * γ d := by
    intro d _
    unfold dealPayoff showdown
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_split n c hc]
  rw [mem_Icc] at hc
  unfold betGain lo hi
  simp only [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  push_cast [Nat.cast_sub hc.2]
  ring

omit [IsStrictOrderedRing K] in
/-- **Lemma 1(b)**, card by card: against `β`, calling rather than folding with card `d` changes
the first player's winnings, summed over the first player's cards `c ≠ d`, by
`z(d) = bβ⁺(d) - (b+2)β⁻(d)`. -/
theorem lemma1b (β : ℕ → K) {d : ℕ} (hd : d ∈ Icc 1 n) :
    ∑ c ∈ Icc 1 n, (if c = d then 0 else dealPayoff b c d (β c) 1 - dealPayoff b c d (β c) 0) =
      callGain n b β d := by
  have h1 : ∀ c ∈ Icc 1 n, (if c = d then (0 : K) else
      dealPayoff b c d (β c) 1 - dealPayoff b c d (β c) 0) =
      if c = d then 0 else if d < c then b * β c else -((b + 2) * β c) := by
    intro c _
    unfold dealPayoff showdown
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_split' n d hd]
  unfold callGain hi lo
  rw [sum_neg_distrib, ← mul_sum, ← mul_sum]
  ring

/-- **Lemma 1(c)**: `Δ(c+1) - Δ(c) = bγ(c) + (b+2)γ(c+1) - 2` and
`z(c+1) - z(c) = -(b+2)β(c) - bβ(c+1)`, which is `≤ 0` for every strategy `β` (`b > 0`). -/
theorem lemma1c (β γ : ℕ → K) {c : ℕ} (hc : 1 ≤ c) (hc' : c + 1 ≤ n) :
    betGain n b γ (c + 1) - betGain n b γ c = b * γ c + (b + 2) * γ (c + 1) - 2 ∧
    callGain n b β (c + 1) - callGain n b β c = -(b + 2) * β c - b * β (c + 1) ∧
    (0 < b → IsStrategy n β → callGain n b β (c + 1) - callGain n b β c ≤ 0) := by
  have h1 := betGain_succ (n := n) (b := b) γ hc hc'
  have h2 := callGain_succ (n := n) (b := b) β hc hc'
  refine ⟨by rw [h1]; ring, by rw [h2]; ring, fun hb hβ => ?_⟩
  have := (hβ c (mem_Icc.2 ⟨hc, by omega⟩)).1
  have := (hβ (c + 1) (mem_Icc.2 ⟨by omega, hc'⟩)).1
  rw [h2]; nlinarith

end lemma1

section lemmas234

variable {n : ℕ} {b : K}

/-- **Lemma 2**: if `(S, γ)` is an equilibrium, with `S` pure and `γ` any strategy, then
`S = {1, …, p} ∪ {n-t+1, …, n}` for some `p, t ≥ 0` with `p + t ≤ n`. -/
theorem lemma2 (hb : 0 < b) (hn : 2 ≤ n) {β γ : ℕ → K} (hβ : IsPure n β)
    (h : IsEquilibrium n b β γ) :
    ∃ p t : ℕ, p + t ≤ n ∧ ∀ x ∈ Icc 1 n, β x = block n p t x := by
  obtain ⟨h1, h2⟩ := (isEquilibrium_iff_mixed hβ h.2.1).1 h
  obtain ⟨p, t, hpt, hblk, -⟩ := necessary hb hn hβ h.2.1 h1 h2
  exact ⟨p, t, hpt, hblk⟩

/-- A two-block representation with `p + t < n` is unique. -/
lemma block_unique {p t p' t' : ℕ} (h : p + t < n) (h' : p' + t' < n)
    (he : ∀ x ∈ Icc 1 n, block (K := K) n p t x = block n p' t' x) : p = p' ∧ t = t' := by
  have key : ∀ x, 1 ≤ x → x ≤ n → ((x ≤ p ∨ n - t < x) ↔ (x ≤ p' ∨ n - t' < x)) := by
    intro x h1 h2
    have e := he x (mem_Icc.2 ⟨h1, h2⟩)
    unfold block at e
    by_cases ha : x ≤ p ∨ n - t < x <;> by_cases hb : x ≤ p' ∨ n - t' < x
    · exact iff_of_true ha hb
    · rw [ite_eq_left ha, ite_eq_right hb] at e; exact absurd e one_ne_zero
    · rw [ite_eq_right ha, ite_eq_left hb] at e; exact absurd e zero_ne_one
    · exact iff_of_false ha hb
  have k1 := key (p + 1) (by omega) (by omega)
  have k2 := key (p' + 1) (by omega) (by omega)
  have k3 := key (n - t) (by omega) (by omega)
  have k4 := key (n - t') (by omega) (by omega)
  omega

/-- If a two-block strategy checks with some card, then `p + t < n`. -/
lemma lt_of_check {p t : ℕ} {β : ℕ → K} (hblk : ∀ x ∈ Icc 1 n, β x = block n p t x)
    (hc : ∃ c ∈ Icc 1 n, β c = 0) : p + t < n := by
  obtain ⟨c, hc, h0⟩ := hc
  rw [hblk c hc] at h0
  unfold block at h0
  rw [mem_Icc] at hc
  by_cases h : c ≤ p ∨ n - t < c
  · rw [ite_eq_left h] at h0; exact absurd h0 one_ne_zero
  · push Not at h; omega

/-- **Lemma 3**, parts (i) to (v): let `(S, γ)` be an equilibrium with `S` pure, and let
`S = {1, …, p} ∪ {n-t+1, …, n}` with `p + t ≤ n` (any such representation). Then
(i) if `S` is empty (`p = t = 0`), `n ≤ 2 + b/2`; (ii) `S` is not the whole deck (`p + t < n`);
(iii) if `p = 0 < t`, then `t = 1` and `n ≤ 2 + b/2`; (iv) if `t = 0`, then `p = 0`;
(v) if `p, t ≥ 1`, then `(b+2)p = bt`. -/
theorem lemma3 (hb : 0 < b) (hn : 2 ≤ n) {β γ : ℕ → K} (hβ : IsPure n β)
    (h : IsEquilibrium n b β γ) {p t : ℕ} (hblk : ∀ x ∈ Icc 1 n, β x = block n p t x) :
    (p = 0 → t = 0 → (n : K) ≤ 2 + b / 2) ∧
    p + t < n ∧
    (p = 0 → 0 < t → t = 1 ∧ (n : K) ≤ 2 + b / 2) ∧
    (t = 0 → p = 0) ∧
    (1 ≤ p → 1 ≤ t → (b + 2) * p = b * t) := by
  obtain ⟨h1, h2⟩ := (isEquilibrium_iff_mixed hβ h.2.1).1 h
  have hchk := exists_check hb hn hβ h.2.1 h1 h2
  have hlt := lt_of_check hblk hchk
  obtain ⟨p₀, t₀, -, hblk₀, hcase⟩ := necessary hb hn hβ h.2.1 h1 h2
  have hlt₀ := lt_of_check hblk₀ hchk
  obtain ⟨rfl, rfl⟩ := block_unique (K := K) hlt hlt₀ fun x hx =>
    (hblk x hx).symm.trans (hblk₀ x hx)
  refine ⟨fun hp0 ht0 => ?_, hlt, fun hp0 ht0 => ?_, fun ht0 => ?_, fun hp1 ht1 => ?_⟩
  · rcases hcase with ⟨-, -, hs⟩ | ⟨hp, -⟩
    · exact hs
    · omega
  · rcases hcase with ⟨-, ht, hs⟩ | ⟨hp, -⟩
    · exact ⟨by omega, hs⟩
    · omega
  · rcases hcase with ⟨hp, -⟩ | ⟨hp, hpt', -⟩
    · exact hp
    · exfalso
      subst ht0
      have : (1 : K) ≤ p := by exact_mod_cast hp
      push_cast at hpt'
      nlinarith
  · rcases hcase with ⟨hp, -⟩ | ⟨-, hpt', -⟩
    · omega
    · exact hpt'

omit [IsStrictOrderedRing K] in
/-- An equilibrium stays one when the second player's strategy is changed off the cards. -/
lemma isEquilibrium_congr_right {β γ γ' : ℕ → K} (h : IsEquilibrium n b β γ)
    (he : ∀ x ∈ Icc 1 n, γ x = γ' x) : IsEquilibrium n b β γ' := by
  obtain ⟨hβ, hγ, h1, h2⟩ := h
  have e : ∀ β', payoff n b β' γ = payoff n b β' γ' := fun β' => payoff_congr_right he
  refine ⟨hβ, fun x hx => by rw [← he x hx]; exact hγ x hx, fun β' hβ' => ?_,
    fun γ'' hγ'' => ?_⟩
  · rw [← e, ← e]; exact h1 β' hβ'
  · rw [← e]; exact h2 γ'' hγ''

/-- **Lemma 3**, converse: if `n ≤ 2 + b/2` and `γ` calls only with card `n`, then `(∅, γ)` and
`({n}, γ)` are equilibria in pure strategies (`block n 0 0` bets with no card, `block n 0 1`
only with card `n`). -/
theorem lemma3_converse (hb : 0 < b) (hn : 2 ≤ n) (hsmall : (n : K) ≤ 2 + b / 2) {γ : ℕ → K}
    (hγ : ∀ x ∈ Icc 1 n, γ x = if x = n then 1 else 0) :
    IsPure n (block (K := K) n 0 0) ∧ IsPure n (block (K := K) n 0 1) ∧ IsPure n γ ∧
      IsEquilibrium n b (block n 0 0) γ ∧ IsEquilibrium n b (block n 0 1) γ := by
  have hnq : (2 : K) ≤ n := by exact_mod_cast hn
  have hth : ∀ x ∈ Icc 1 n, threshold (K := K) (n - 1) x = γ x := by
    intro x hx
    rw [hγ x hx]
    have := mem_Icc.1 hx
    unfold threshold
    split_ifs <;> first | rfl | (exfalso; omega)
  -- the argument of `theorem1c_small`
  have heq : ∀ t, t ≤ 1 → IsEquilibrium n b (block n 0 t) (threshold (K := K) (n - 1)) := by
    intro t ht
    refine (isEquilibrium_iff block_isPure (threshold_isPure _)).2 ⟨fun c hc => ?_, fun d hd => ?_⟩
    · rw [mem_Icc] at hc
      have hΔ : betGain n b (threshold (K := K) (n - 1)) c ≤ 0 ∧
          (c = n → betGain n b (threshold (K := K) (n - 1)) c = 0) := by
        rcases Nat.lt_or_ge c n with hcn | hcn
        · rw [betGain_threshold_low (by omega) hc.1 (by omega)]
          have : (c : K) + 1 ≤ n := by exact_mod_cast hcn
          refine ⟨?_, fun h => absurd h (by omega)⟩
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
          rw [show (n : K) - (n - 1) = 1 by ring]
          have : (1 : K) ≤ c := by exact_mod_cast hc.1
          linarith
        · rw [betGain_threshold_high hc.2 (by omega), show c = n by omega]
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
          exact ⟨by ring_nf; rfl, fun _ => by ring⟩
      refine ⟨fun h => ?_, fun _ => hΔ.1⟩
      unfold block at h
      split_ifs at h with h'
      · rcases h' with h' | h'
        · omega
        · rw [hΔ.2 (by omega)]
      · norm_num at h
    · rw [mem_Icc] at hd
      rcases Nat.lt_or_ge d n with hdn | hdn
      · rw [callGain_block_mid (by omega) (by omega) (by omega)]
        refine ⟨fun _ => ?_, fun h => ?_⟩
        · unfold threshold; rw [ite_eq_right (by omega)]
        · push_cast at h; nlinarith [(Nat.cast_nonneg t : (0 : K) ≤ t)]
      · rw [show d = n by omega]
        rcases Nat.eq_zero_or_pos t with rfl | ht1
        · rw [callGain_block_mid (n := n) (p := 0) (t := 0) (d := n) (by omega) (by omega)
            (by omega)]
          simp
        · obtain rfl : t = 1 := by omega
          have := callGain_block_top (n := n) (p := 0) (t := 1) (b := b) (by omega) le_rfl
          rw [show n - 1 + 1 = n by omega] at this
          rw [this]
          simp
  refine ⟨block_isPure, block_isPure, fun x hx => ?_,
    isEquilibrium_congr_right (heq 0 (by omega)) hth,
    isEquilibrium_congr_right (heq 1 le_rfl) hth⟩
  rw [hγ x hx]; split_ifs <;> simp

/-- **Lemma 4(a)**: let `p, t ≥ 1` with `(b+2)p = bt` and `n ≥ p + t + 1`. A strategy `γ`
satisfies (E2) against `S = {1, …, p} ∪ {n-t+1, …, n}` if and only if `γ = 0` on `{1, …, p}`
and `γ = 1` on `{n-t+1, …, n}`. -/
theorem lemma4a (hb : 0 < b) {p t : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) (hpt : (b + 2) * p = b * t)
    (hn : p + t + 1 ≤ n) (γ : ℕ → K) :
    E2 n b (block n p t) γ ↔
      (∀ d ∈ Icc 1 p, γ d = 0) ∧ ∀ d ∈ Icc (n - t + 1) n, γ d = 1 := by
  have hpt' : p + t ≤ n := by omega
  have zlow : ∀ d, 1 ≤ d → d ≤ p → 0 < callGain n b (block n p t) d := by
    intro d hd hdp
    have h1 := callGain_block_p (b := b) hpt' hp
    have h2 := callGain_anti hb (block_isPure (n := n) (p := p) (t := t)) hd hdp (by omega)
    have : callGain n b (block n p t) p = b + 2 := by rw [h1]; linarith
    linarith
  have ztop : ∀ d, n - t + 1 ≤ d → d ≤ n → callGain n b (block n p t) d < 0 := by
    intro d hd hdn
    have h1 := callGain_block_top (b := b) hpt' ht
    have h2 := callGain_anti hb (block_isPure (n := n) (p := p) (t := t)) (by omega) hd hdn
    have : callGain n b (block n p t) (n - t + 1) = -b := by rw [h1]; linarith
    linarith
  have zmid : ∀ d, p + 1 ≤ d → d ≤ n - t → callGain n b (block n p t) d = 0 := by
    intro d hd hd'
    rw [callGain_block_mid hpt' hd hd']; linarith
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · rw [mem_Icc] at hd
      exact (h d (mem_Icc.2 ⟨hd.1, by omega⟩)).1 (zlow d hd.1 hd.2)
    · rw [mem_Icc] at hd
      exact (h d (mem_Icc.2 ⟨by omega, hd.2⟩)).2 (ztop d hd.1 hd.2)
  · rintro ⟨h0, h1⟩ d hd
    rw [mem_Icc] at hd
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases le_or_gt d p with h | h
      · exact h0 d (mem_Icc.2 ⟨hd.1, h⟩)
      · rcases le_or_gt d (n - t) with h' | h'
        · rw [zmid d h h'] at hz; exact absurd hz (lt_irrefl 0)
        · exact absurd hz (not_lt.2 (ztop d (by omega) hd.2).le)
    · rcases le_or_gt d (n - t) with h' | h'
      · rcases le_or_gt d p with h | h
        · exact absurd hz (not_lt.2 (zlow d hd.1 h).le)
        · rw [zmid d h h'] at hz; exact absurd hz (lt_irrefl 0)
      · exact h1 d (mem_Icc.2 ⟨by omega, hd.2⟩)

/-- **Lemma 4(b)**: in the setting of Lemma 4, if `(S, γ)` is an equilibrium, then
`C = ∑ γ(d)` lies in `I₁ ∩ I₂ = [2(n-p-1)/(b+2), 2(n-p)/(b+2)] ∩ [2t-1, 2t+1]`; if moreover `γ` is
pure, `C` is a whole number. Of the setting, only `p ≥ 1` and `n ≥ p + t + 1` are used; `t ≥ 1`
and `(b+2)p = bt` are not needed. -/
theorem lemma4b (hb : 0 < b) {p t : ℕ} (hp : 1 ≤ p) (hn : p + t + 1 ≤ n)
    {γ : ℕ → K} (h : IsEquilibrium n b (block n p t) γ) :
    (2 * ((n : K) - p - 1) ≤ (b + 2) * ∑ x ∈ Icc 1 n, γ x ∧
      (b + 2) * ∑ x ∈ Icc 1 n, γ x ≤ 2 * ((n : K) - p) ∧
      2 * (t : K) - 1 ≤ ∑ x ∈ Icc 1 n, γ x ∧ ∑ x ∈ Icc 1 n, γ x ≤ 2 * t + 1) ∧
    (IsPure n γ → ∃ C : ℕ, ∑ x ∈ Icc 1 n, γ x = C) := by
  have hn2 : 2 ≤ n := by omega
  have hβ : IsPure n (block (K := K) n p t) := block_isPure
  obtain ⟨h1, h2⟩ := (isEquilibrium_iff_mixed hβ h.2.1).1 h
  have hchk := exists_check hb hn2 hβ h.2.1 h1 h2
  obtain ⟨p₀, t₀, -, hblk₀, hcase⟩ := necessary hb hn2 hβ h.2.1 h1 h2
  have hlt₀ := lt_of_check hblk₀ hchk
  obtain ⟨rfl, rfl⟩ := block_unique (K := K) (by omega) hlt₀ hblk₀
  refine ⟨?_, fun hγ => total_nat hγ⟩
  rcases hcase with ⟨hp0, -⟩ | ⟨-, -, c1, c2, c3, c4⟩
  · omega
  · exact ⟨c1, c2, c3, c4⟩

/-- **Lemma 4(c)**: in the setting of Lemma 4 (`p ≥ 1`, `(b+2)p = bt`), for every
`C ∈ I₁ ∩ I₂` there is a `γ` with `∑ γ(d) = C` such that `(S, γ)` is an equilibrium, and `γ` can
be taken pure if `C` is a whole number. -/
theorem lemma4c (hb : 0 < b) {p t : ℕ} (hp : 1 ≤ p) (hpt : (b + 2) * p = b * t) {C : K}
    (hC1 : 2 * ((n : K) - p - 1) ≤ (b + 2) * C) (hC2 : (b + 2) * C ≤ 2 * ((n : K) - p))
    (hC3 : 2 * (t : K) - 1 ≤ C) (hC4 : C ≤ 2 * t + 1) :
    (∃ γ, ∑ x ∈ Icc 1 n, γ x = C ∧ IsEquilibrium n b (block n p t) γ) ∧
      ∀ m : ℕ, C = m →
        ∃ γ, IsPure n γ ∧ ∑ x ∈ Icc 1 n, γ x = C ∧ IsEquilibrium n b (block n p t) γ := by
  have hpq : (1 : K) ≤ p := by exact_mod_cast hp
  have ht : (1 : K) ≤ t := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hb]
  have hC0 : 0 ≤ C := by linarith
  have hbC := mul_nonneg hb.le hC0
  have hCn : C ≤ n := by nlinarith
  have hn : 1 ≤ n := by
    have : (1 : K) ≤ n := by nlinarith
    exact_mod_cast this
  refine ⟨?_, fun m hm => ?_⟩
  · obtain ⟨k, θ, hk, h0, h1, rfl⟩ := exists_split hn hC0 hCn
    exact ⟨gammaC n k θ, total_gammaC hk,
      (block_gammaC_isEquilibrium hb hp hpt hk h0 h1 hC1 hC2 hC3 hC4).1⟩
  · have hm1 : 1 ≤ m := by
      have : (1 : K) ≤ m := by rw [← hm]; linarith
      exact_mod_cast this
    have hmn : m - 1 < n := by
      have : (m : K) ≤ n := by rw [← hm]; exact hCn
      have : m ≤ n := by exact_mod_cast this
      omega
    have e : C = ((m - 1 : ℕ) : K) + 1 := by rw [hm, Nat.cast_sub hm1]; ring
    rw [e] at hC1 hC2 hC3 hC4
    refine ⟨gammaC n (m - 1) 1, gammaC_isPure (Or.inr rfl), by rw [total_gammaC hmn, e], ?_⟩
    exact (block_gammaC_isEquilibrium hb hp hpt hmn zero_le_one le_rfl hC1 hC2 hC3 hC4).1

end lemmas234

section lemma6

variable {n : ℕ} {b : K}

/-- `T(C)`: the number of whole `j ≥ 0` with `2j + 1 ≤ C` (counted below `n`; for `C ≤ n` these
are all of them, `mem_slopeT`). -/
def slopeT (n : ℕ) (C : K) : ℕ := ((range n).filter fun j : ℕ => 2 * (j : K) + 1 ≤ C).card

/-- The same with `2j + 1 < C`. -/
def slopeTl (n : ℕ) (C : K) : ℕ := ((range n).filter fun j : ℕ => 2 * (j : K) + 1 < C).card

/-- `A(C)`: the number of whole `1 ≤ i ≤ n-1` with `2i > (b+2)C`. -/
def slopeA (n : ℕ) (b C : K) : ℕ :=
  ((Icc 1 (n - 1)).filter fun i : ℕ => (b + 2) * C < 2 * (i : K)).card

/-- The same with `2i ≥ (b+2)C`. -/
def slopeAl (n : ℕ) (b C : K) : ℕ :=
  ((Icc 1 (n - 1)).filter fun i : ℕ => (b + 2) * C ≤ 2 * (i : K)).card

lemma mem_slopeT {C : K} (hC : C ≤ n) (j : ℕ) :
    j ∈ (range n).filter (fun j : ℕ => 2 * (j : K) + 1 ≤ C) ↔ 2 * (j : K) + 1 ≤ C := by
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have : (0 : K) ≤ j := Nat.cast_nonneg j
  have : (j : K) < n := by linarith
  exact_mod_cast this

lemma mem_slopeTl {C : K} (hC : C ≤ n) (j : ℕ) :
    j ∈ (range n).filter (fun j : ℕ => 2 * (j : K) + 1 < C) ↔ 2 * (j : K) + 1 < C := by
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have : (0 : K) ≤ j := Nat.cast_nonneg j
  have : (j : K) < n := by linarith
  exact_mod_cast this

/-- Finitely many properties, each holding on some `[0, ε]`, hold together on some `[0, ε]`. -/
lemma exists_eps {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → K → Prop)
    (hP : ∀ i ∈ s, ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε → P i h) :
    ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε → ∀ i ∈ s, P i h := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ i hi => by simp at hi⟩
  | @insert a s ha ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := hP a (mem_insert_self a s)
    obtain ⟨ε₂, hε₂, h₂⟩ := ih fun i hi => hP i (mem_insert_of_mem hi)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun h h0 hh i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact h₁ h h0 (hh.trans (min_le_left _ _))
    · exact h₂ h h0 (hh.trans (min_le_right _ _)) i hi

lemma iterm_right (hb : 0 < b) (C : K) (i : ℕ) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    max (2 * (i : K) - (b + 2) * (C + h)) 0 =
      max (2 * (i : K) - (b + 2) * C) 0 -
        (if (b + 2) * C < 2 * (i : K) then (b + 2) * h else 0) := by
  by_cases hi : (b + 2) * C < 2 * (i : K)
  · refine ⟨(2 * i - (b + 2) * C) / (b + 2), div_pos (by linarith) (by linarith),
      fun h h0 hh => ?_⟩
    rw [le_div_iff₀ (by linarith)] at hh
    rw [ite_eq_left hi, max_eq_left (by nlinarith), max_eq_left (by linarith)]
    ring
  · push Not at hi
    refine ⟨1, one_pos, fun h h0 _ => ?_⟩
    rw [ite_eq_right (not_lt.2 hi), max_eq_right (by nlinarith), max_eq_right (by linarith)]
    ring

lemma jterm_right (C : K) (j : ℕ) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    max (C + h - 1 - 2 * (j : K)) 0 =
      max (C - 1 - 2 * (j : K)) 0 + (if 2 * (j : K) + 1 ≤ C then h else 0) := by
  by_cases hj : 2 * (j : K) + 1 ≤ C
  · refine ⟨1, one_pos, fun h h0 _ => ?_⟩
    rw [ite_eq_left hj, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · push Not at hj
    refine ⟨2 * j + 1 - C, by linarith, fun h h0 hh => ?_⟩
    rw [ite_eq_right (not_le.2 hj), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

lemma iterm_left (hb : 0 < b) (C : K) (i : ℕ) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    max (2 * (i : K) - (b + 2) * (C - h)) 0 =
      max (2 * (i : K) - (b + 2) * C) 0 +
        (if (b + 2) * C ≤ 2 * (i : K) then (b + 2) * h else 0) := by
  by_cases hi : (b + 2) * C ≤ 2 * (i : K)
  · refine ⟨1, one_pos, fun h h0 _ => ?_⟩
    rw [ite_eq_left hi, max_eq_left (by nlinarith), max_eq_left (by linarith)]
    ring
  · push Not at hi
    refine ⟨((b + 2) * C - 2 * i) / (b + 2), div_pos (by linarith) (by linarith),
      fun h h0 hh => ?_⟩
    rw [le_div_iff₀ (by linarith)] at hh
    rw [ite_eq_right (not_le.2 hi), max_eq_right (by nlinarith), max_eq_right (by linarith)]
    ring

lemma jterm_left (C : K) (j : ℕ) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    max (C - h - 1 - 2 * (j : K)) 0 =
      max (C - 1 - 2 * (j : K)) 0 - (if 2 * (j : K) + 1 < C then h else 0) := by
  by_cases hj : 2 * (j : K) + 1 < C
  · refine ⟨C - 1 - 2 * j, by linarith, fun h h0 hh => ?_⟩
    rw [ite_eq_left hj, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · push Not at hj
    refine ⟨1, one_pos, fun h h0 _ => ?_⟩
    rw [ite_eq_right (not_lt.2 hj), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- **Lemma 6**, first statement: for `0 ≤ C ≤ n`, writing `C = k + θ` with `k < n` and
`0 ≤ θ ≤ 1` (so that `γ_C` calls with the `k` highest cards and with the next one with
probability `θ`), the most the first player can win against `γ_C` is `U_n(C)`. -/
theorem lemma6_value (hb : 0 < b) (hn : 1 ≤ n) {C : K} (h0 : 0 ≤ C) (hC : C ≤ n) :
    ∃ k : ℕ, ∃ θ : K, k < n ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ C = k + θ ∧
      ∑ x ∈ Icc 1 n, gammaC n k θ x = C ∧ bestReply n b (gammaC n k θ) = Un n b C := by
  obtain ⟨k, θ, hk, h0', h1, rfl⟩ := exists_split hn h0 hC
  exact ⟨k, θ, hk, h0', h1, rfl, total_gammaC hk, bestReply_gammaC hb hk h0' h1⟩

/-- **Lemma 6**, right-hand slope: for every `C`, `U_n` is linear on some `[C, C + ε]` with slope
`bT(C) - (b+2)A(C)`. -/
theorem lemma6_right (hb : 0 < b) (C : K) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    Un n b (C + h) = Un n b C + h * (b * slopeT n C - (b + 2) * slopeA n b C) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_eps (Icc 1 (n - 1)) _ fun i _ => iterm_right hb C i
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_eps (range n) _ fun j _ => jterm_right C j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun h h0 hh => ?_⟩
  have e₁ : ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * (C + h)) 0 =
      ∑ i ∈ Icc 1 (n - 1), (max (2 * (i : K) - (b + 2) * C) 0 -
        (if (b + 2) * C < 2 * (i : K) then (b + 2) * h else 0)) :=
    sum_congr rfl fun i hi => h₁ h h0 (hh.trans (min_le_left _ _)) i hi
  have e₂ : ∑ j ∈ range n, max (C + h - 1 - 2 * (j : K)) 0 =
      ∑ j ∈ range n, (max (C - 1 - 2 * (j : K)) 0 +
        (if 2 * (j : K) + 1 ≤ C then h else 0)) :=
    sum_congr rfl fun j hj => h₂ h h0 (hh.trans (min_le_right _ _)) j hj
  unfold Un
  rw [e₁, e₂, sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  unfold slopeT slopeA
  ring

/-- **Lemma 6**, left-hand slope: for every `C`, `U_n` is linear on some `[C - ε, C]` with slope
`bT'(C) - (b+2)A'(C)`, where `T'` counts `2j + 1 < C` and `A'` counts `2i ≥ (b+2)C`. -/
theorem lemma6_left (hb : 0 < b) (C : K) : ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
    Un n b (C - h) = Un n b C - h * (b * slopeTl n C - (b + 2) * slopeAl n b C) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_eps (Icc 1 (n - 1)) _ fun i _ => iterm_left hb C i
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_eps (range n) _ fun j _ => jterm_left C j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun h h0 hh => ?_⟩
  have e₁ : ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * (C - h)) 0 =
      ∑ i ∈ Icc 1 (n - 1), (max (2 * (i : K) - (b + 2) * C) 0 +
        (if (b + 2) * C ≤ 2 * (i : K) then (b + 2) * h else 0)) :=
    sum_congr rfl fun i hi => h₁ h h0 (hh.trans (min_le_left _ _)) i hi
  have e₂ : ∑ j ∈ range n, max (C - h - 1 - 2 * (j : K)) 0 =
      ∑ j ∈ range n, (max (C - 1 - 2 * (j : K)) 0 -
        (if 2 * (j : K) + 1 < C then h else 0)) :=
    sum_congr rfl fun j hj => h₂ h h0 (hh.trans (min_le_right _ _)) j hj
  unfold Un
  rw [e₁, e₂, sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  unfold slopeTl slopeAl
  ring

end lemma6

section theorem3

variable [FloorRing K]

/-- **Theorem 3**, last sentence, in the form "depends only on `n` modulo `L`": for a whole bet
`b ≥ 1` and `n, n' > 2 + b/2` with `n ≡ n' (mod L)`, the second player has an optimal pure
strategy at `n` if and only if at `n'`. -/
theorem theorem3_mod {B : ℕ} (hB : 1 ≤ B) {n n' : ℕ} (hn : 2 + (B : K) / 2 < n)
    (hn' : 2 + (B : K) / 2 < n') (h : n ≡ n' [MOD kappaPeriod B]) :
    HasOptimalPure2 n (B : K) ↔ HasOptimalPure2 n' (B : K) := by
  have step : ∀ m : ℕ, 2 + (B : K) / 2 < m → ∀ j : ℕ,
      (HasOptimalPure2 (m + j * kappaPeriod B) (B : K) ↔ HasOptimalPure2 m (B : K)) := by
    intro m hm j
    induction j with
    | zero => simp
    | succ j ih =>
      have hB2 : (0 : K) ≤ (B : K) / 2 := by positivity
      have hm2 : 2 ≤ m + j * kappaPeriod B := by
        have : (2 : K) < m := by linarith
        have : 2 < m := by exact_mod_cast this
        omega
      have hs : 2 + (B : K) / 2 < ((m + j * kappaPeriod B : ℕ) : K) := by
        have : (m : K) ≤ ((m + j * kappaPeriod B : ℕ) : K) := by
          exact_mod_cast Nat.le_add_right _ _
        linarith
      rw [show m + (j + 1) * kappaPeriod B = m + j * kappaPeriod B + kappaPeriod B by ring,
        theorem3_periodic hB hm2 hs, ih]
  rcases le_total n n' with hle | hle
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 h
    have e : n' = n + j * kappaPeriod B := by rw [mul_comm]; omega
    rw [e, step n hn j]
  · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 h.symm
    have e : n = n' + j * kappaPeriod B := by rw [mul_comm]; omega
    rw [e, step n' hn' j]

/-- **Theorem 3** (`thm:second`), as one statement, in the upper-value form of the development
(`IsOptimal2 n b γ`: `γ` is a strategy that holds the first player's best reply to the least
possible amount, which over `ℝ` is the value, Theorem 2). For every bet `b > 0` and every
`n ≥ 2`, the second player has an optimal strategy without randomisation if and only if there is
no whole number `k ≥ 1` with
`⌊(b+2)k/2⌋ + 1 + b⌈k/2⌉/(b+2) < n < ⌈(b+2)(k+1)/2⌉ + b⌈k/2⌉/(b+2)`; the second player then has
an optimal strategy that calls with the `C` highest cards for some whole number `C`; every
`n ≤ 2 + b/2` has this property (for every bet, not only whole ones). For a whole-number bet
`b ≥ 1` and `n, n' > 2 + b/2` with `n ≡ n' (mod L)`, `n` has it if and only if `n'` has it. -/
theorem theorem3_full :
    (∀ b : K, 0 < b → ∀ n : ℕ, 2 ≤ n →
      (HasOptimalPure2 n b ↔ ¬ ∃ k : ℕ, 1 ≤ k ∧
        (⌊(b + 2) * k / 2⌋₊ : K) + 1 + b * ⌈(k : K) / 2⌉₊ / (b + 2) < n ∧
        (n : K) < ⌈(b + 2) * ((k : K) + 1) / 2⌉₊ + b * ⌈(k : K) / 2⌉₊ / (b + 2)) ∧
      (HasOptimalPure2 n b → ∃ C : ℕ, C ≤ n ∧ ∃ k : ℕ, ∃ θ : K, (θ = 0 ∨ θ = 1) ∧ k < n ∧
        (k : K) + θ = C ∧ IsPure n (gammaC n k θ) ∧ IsOptimal2 n b (gammaC n k θ)) ∧
      ((n : K) ≤ 2 + b / 2 → HasOptimalPure2 n b)) ∧
    (∀ B : ℕ, 1 ≤ B → ∀ n n' : ℕ, 2 + (B : K) / 2 < n → 2 + (B : K) / 2 < n' →
      n ≡ n' [MOD kappaPeriod B] → (HasOptimalPure2 n (B : K) ↔ HasOptimalPure2 n' (B : K))) := by
  refine ⟨fun b hb n hn => ⟨theorem3 hb hn, fun h => ?_, theorem3_small hb hn⟩,
    fun B hB n n' hn hn' h => theorem3_mod hB hn hn' h⟩
  obtain ⟨C, hC, hmin⟩ := (theorem3_min hb hn).1 h
  exact ⟨C, hC, gammaC_whole_isOptimal2 hb hn hC hmin⟩

end theorem3

section combined

/-- **Lemma 1** (`lem:comparisons`), as one statement, card by card: (a) against `γ`, betting
rather than checking with card `c` changes the first player's winnings, summed over the second
player's cards, by `Δ(c) = 2(n-c) + bγ⁻(c) - (b+2)γ⁺(c)` (`betGain`); (b) against `β`, calling
rather than folding with card `d` changes them, summed over the first player's cards, by
`z(d) = bβ⁺(d) - (b+2)β⁻(d)` (`callGain`); (c) `Δ(c+1) - Δ(c) = bγ(c) + (b+2)γ(c+1) - 2` and
`z(c+1) - z(c) = -(b+2)β(c) - bβ(c+1)`, which is `≤ 0` for every strategy `β` when `b > 0`. -/
theorem lemma1 {n : ℕ} {b : K} (β γ : ℕ → K) :
    (∀ c ∈ Icc 1 n,
      ∑ d ∈ Icc 1 n, (if c = d then 0 else dealPayoff b c d 1 (γ d) - dealPayoff b c d 0 (γ d)) =
        betGain n b γ c) ∧
    (∀ d ∈ Icc 1 n,
      ∑ c ∈ Icc 1 n, (if c = d then 0 else dealPayoff b c d (β c) 1 - dealPayoff b c d (β c) 0) =
        callGain n b β d) ∧
    (∀ c : ℕ, 1 ≤ c → c + 1 ≤ n →
      betGain n b γ (c + 1) - betGain n b γ c = b * γ c + (b + 2) * γ (c + 1) - 2 ∧
      callGain n b β (c + 1) - callGain n b β c = -(b + 2) * β c - b * β (c + 1) ∧
      (0 < b → IsStrategy n β → callGain n b β (c + 1) - callGain n b β c ≤ 0)) :=
  ⟨fun _ hc => lemma1a γ hc, fun _ hd => lemma1b β hd, fun _ hc hc' => lemma1c β γ hc hc'⟩

/-- **Lemma 3** (`lem:degenerate`), as one statement: for every equilibrium `(S, γ)` with `S`
pure and every representation `S = {1, …, p} ∪ {n-t+1, …, n}`: (i) if `S` is empty,
`n ≤ 2 + b/2`; (ii) `S` is not the whole deck (`p + t < n`); (iii) if `p = 0 < t`, then `t = 1`
and `n ≤ 2 + b/2`; (iv) if `t = 0`, then `p = 0`; (v) if `p, t ≥ 1`, then `(b+2)p = bt`.
Conversely, if `n ≤ 2 + b/2` and `γ` calls only with card `n`, then `(∅, γ)` and `({n}, γ)` are
equilibria in pure strategies. -/
theorem lemma3_full {n : ℕ} {b : K} (hb : 0 < b) (hn : 2 ≤ n) :
    (∀ β γ : ℕ → K, IsPure n β → IsEquilibrium n b β γ → ∀ p t : ℕ,
      (∀ x ∈ Icc 1 n, β x = block n p t x) →
      (p = 0 → t = 0 → (n : K) ≤ 2 + b / 2) ∧
      p + t < n ∧
      (p = 0 → 0 < t → t = 1 ∧ (n : K) ≤ 2 + b / 2) ∧
      (t = 0 → p = 0) ∧
      (1 ≤ p → 1 ≤ t → (b + 2) * p = b * t)) ∧
    ((n : K) ≤ 2 + b / 2 → ∀ γ : ℕ → K, (∀ x ∈ Icc 1 n, γ x = if x = n then 1 else 0) →
      IsPure n (block (K := K) n 0 0) ∧ IsPure n (block (K := K) n 0 1) ∧ IsPure n γ ∧
        IsEquilibrium n b (block n 0 0) γ ∧ IsEquilibrium n b (block n 0 1) γ) :=
  ⟨fun _ _ hβ h _ _ hblk => lemma3 hb hn hβ h hblk, fun hs _ hγ => lemma3_converse hb hn hs hγ⟩

/-- **Lemma 4** (`lem:main`), as one statement: let `p, t ≥ 1` with `(b+2)p = bt`,
`n ≥ p + t + 1` and `S = {1, …, p} ∪ {n-t+1, …, n}` (`block n p t`). (a) `γ` satisfies (E2)
against `S` if and only if `γ = 0` on `{1, …, p}` and `γ = 1` on `{n-t+1, …, n}`; (b) if
`(S, γ)` is an equilibrium, `C = ∑ γ(d)` lies in
`I₁ ∩ I₂ = [2(n-p-1)/(b+2), 2(n-p)/(b+2)] ∩ [2t-1, 2t+1]`, and is a whole number if `γ` is pure;
(c) for every `C ∈ I₁ ∩ I₂` there is a `γ` with `∑ γ(d) = C` such that `(S, γ)` is an
equilibrium, and `γ` can be taken pure if `C` is a whole number. -/
theorem lemma4 {n : ℕ} {b : K} (hb : 0 < b) {p t : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t)
    (hpt : (b + 2) * p = b * t) (hn : p + t + 1 ≤ n) :
    (∀ γ : ℕ → K, E2 n b (block n p t) γ ↔
      (∀ d ∈ Icc 1 p, γ d = 0) ∧ ∀ d ∈ Icc (n - t + 1) n, γ d = 1) ∧
    (∀ γ : ℕ → K, IsEquilibrium n b (block n p t) γ →
      (2 * ((n : K) - p - 1) ≤ (b + 2) * ∑ x ∈ Icc 1 n, γ x ∧
        (b + 2) * ∑ x ∈ Icc 1 n, γ x ≤ 2 * ((n : K) - p) ∧
        2 * (t : K) - 1 ≤ ∑ x ∈ Icc 1 n, γ x ∧ ∑ x ∈ Icc 1 n, γ x ≤ 2 * t + 1) ∧
      (IsPure n γ → ∃ C : ℕ, ∑ x ∈ Icc 1 n, γ x = C)) ∧
    (∀ C : K, 2 * ((n : K) - p - 1) ≤ (b + 2) * C → (b + 2) * C ≤ 2 * ((n : K) - p) →
      2 * (t : K) - 1 ≤ C → C ≤ 2 * t + 1 →
      (∃ γ, ∑ x ∈ Icc 1 n, γ x = C ∧ IsEquilibrium n b (block n p t) γ) ∧
        ∀ m : ℕ, C = m →
          ∃ γ, IsPure n γ ∧ ∑ x ∈ Icc 1 n, γ x = C ∧ IsEquilibrium n b (block n p t) γ) :=
  ⟨fun γ => lemma4a hb hp ht hpt hn γ, fun _ h => lemma4b hb hp hn h,
    fun _ h1 h2 h3 h4 => lemma4c hb hp hpt h1 h2 h3 h4⟩

/-- **Lemma 6** (`lem:U`), as one statement: for `0 ≤ C ≤ n`, the most that the first player
can win against `γ_C` (`C = k + θ`), summed over the deals, is `U_n(C)`; at every `C`, `U_n` is
linear on some `[C, C + ε]` with slope `bT(C) - (b+2)A(C)` and on some `[C - ε, C]` with slope
`bT'(C) - (b+2)A'(C)`, where `T` counts the `j` with `2j + 1 ≤ C`, `T'` those with `2j + 1 < C`,
`A` the `1 ≤ i ≤ n-1` with `2i > (b+2)C` and `A'` those with `2i ≥ (b+2)C`; `T` and `T'` count
the `j < n`, and for `C ≤ n` these are all whole `j ≥ 0` with the property (last part). -/
theorem lemma6 {n : ℕ} {b : K} (hb : 0 < b) (hn : 1 ≤ n) :
    (∀ C : K, 0 ≤ C → C ≤ n → ∃ k : ℕ, ∃ θ : K, k < n ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ C = k + θ ∧
      ∑ x ∈ Icc 1 n, gammaC n k θ x = C ∧ bestReply n b (gammaC n k θ) = Un n b C) ∧
    (∀ C : K, ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
      Un n b (C + h) = Un n b C + h * (b * slopeT n C - (b + 2) * slopeA n b C)) ∧
    (∀ C : K, ∃ ε > 0, ∀ h, 0 ≤ h → h ≤ ε →
      Un n b (C - h) = Un n b C - h * (b * slopeTl n C - (b + 2) * slopeAl n b C)) ∧
    (∀ C : K, C ≤ n → ∀ j : ℕ,
      (j ∈ (range n).filter (fun j : ℕ => 2 * (j : K) + 1 ≤ C) ↔ 2 * (j : K) + 1 ≤ C) ∧
      (j ∈ (range n).filter (fun j : ℕ => 2 * (j : K) + 1 < C) ↔ 2 * (j : K) + 1 < C)) :=
  ⟨fun _ h0 hC => lemma6_value hb hn h0 hC, fun C => lemma6_right hb C,
    fun C => lemma6_left hb C, fun _ hC j => ⟨mem_slopeT hC j, mem_slopeTl hC j⟩⟩

end combined

end KNGaps.VNFiniteLemmas
