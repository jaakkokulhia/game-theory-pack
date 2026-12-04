import KuhnLean.VonNeumann.Value
import KuhnLean.VonNeumann.Theorem1b
import KuhnLean.VonNeumann.IrrationalBet

/-!
# Theorem 1(a), 1(c) and Corollary 1: optimal play without randomisation for the first player

A strategy of the first player is *optimal* (`IsOptimal`) if it guarantees the upper value of
Theorem 2, the least value of `bestReply` over the second player's strategies.  This needs no
minimax theorem; over `ℝ` the upper value is the value (`theorem2`).  A strategy is optimal if
and only if it belongs to an equilibrium (`isOptimal_iff`).
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {b : K}

/-! ### Equilibria with a pure strategy of the first player -/

/-- `f` with its value at `d` replaced by `v`. -/
def setAt (f : ℕ → K) (d : ℕ) (v : K) : ℕ → K := fun x => if x = d then v else f x

omit [IsStrictOrderedRing K] in
lemma setAt_isStrategy {f : ℕ → K} (hf : IsStrategy n f) (d : ℕ) {v : K} (h0 : 0 ≤ v)
    (h1 : v ≤ 1) : IsStrategy n (setAt f d v) := by
  intro x hx; unfold setAt; split_ifs
  · exact ⟨h0, h1⟩
  · exact hf x hx

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_setAt {d : ℕ} (hd : d ∈ Icc 1 n) (f g : ℕ → K) (v : K) :
    ∑ x ∈ Icc 1 n, (setAt f d v x - f x) * g x = (v - f d) * g d := by
  rw [sum_eq_single d]
  · simp only [setAt, ↓reduceIte]
  · intro x _ hx; simp [setAt, hx]
  · intro h; exact absurd hd h

/-- A pure `S` and any `γ` form an equilibrium if and only if (E1) and (E2) hold. -/
theorem isEquilibrium_iff_mixed {β γ : ℕ → K} (hβ : IsPure n β) (hγ : IsStrategy n γ) :
    IsEquilibrium n b β γ ↔ E1 n b β γ ∧ E2 n b β γ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    refine ⟨fun c hc => ?_, fun d hd => ?_⟩
    · have key := h1 _ (hβ.flip c).isStrategy
      have e := payoff_sub_beta n b β (flip β c) γ
      rw [sum_flip hc] at e
      constructor
      · intro h; rw [h] at e; linarith
      · intro h; rw [h] at e; linarith
    · have hd' := hγ d hd
      constructor
      · intro hz
        have key := h2 _ (setAt_isStrategy hγ d le_rfl zero_le_one)
        have e := payoff_sub_gamma n b β γ (setAt γ d 0)
        rw [sum_setAt hd] at e
        exact le_antisymm (by nlinarith) hd'.1
      · intro hz
        have key := h2 _ (setAt_isStrategy hγ d zero_le_one le_rfl)
        have e := payoff_sub_gamma n b β γ (setAt γ d 1)
        rw [sum_setAt hd] at e
        exact le_antisymm hd'.2 (by nlinarith)
  · rintro ⟨h1, h2⟩
    refine ⟨hβ.isStrategy, hγ, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
    · rw [← sub_nonneg, payoff_sub_beta]
      refine sum_nonneg fun c hc => ?_
      have := hβ' c hc
      rcases hβ c hc with h | h
      · rw [h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ((h1 c hc).2 h)
      · rw [h]; exact mul_nonneg (by linarith) ((h1 c hc).1 h)
    · rw [← sub_nonneg, payoff_sub_gamma]
      refine sum_nonneg fun d hd => ?_
      have := hγ' d hd
      have := hγ d hd
      rcases lt_trichotomy (callGain n b β d) 0 with hz | hz | hz
      · rw [(h2 d hd).2 hz]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hz.le
      · rw [hz, mul_zero]
      · rw [(h2 d hd).1 hz]; exact mul_nonneg (by linarith) hz.le

/-! ### Optimal strategies -/

/-- The first player's strategy `β` is optimal: it guarantees the upper value, the least value
of `bestReply` over the second player's strategies. -/
def IsOptimal (n : ℕ) (b : K) (β : ℕ → K) : Prop :=
  IsStrategy n β ∧ ∃ v, IsLeast (bestReplyValues n b) v ∧ ∀ γ, IsStrategy n γ → v ≤ payoff n b β γ

/-- The first player has an optimal strategy without randomisation. -/
def HasOptimalPure (n : ℕ) (b : K) : Prop := ∃ β, IsPure n β ∧ IsOptimal n b β

/-- A strategy of the first player is optimal if and only if it belongs to an equilibrium. -/
theorem isOptimal_iff {β : ℕ → K} : IsOptimal n b β ↔ ∃ γ, IsEquilibrium n b β γ := by
  constructor
  · rintro ⟨hβ, v, ⟨⟨γ, hγ, hγv⟩, -⟩, hv⟩
    have heq : payoff n b β γ = v :=
      le_antisymm ((payoff_le_bestReply hβ γ).trans hγv.le) (hv γ hγ)
    refine ⟨γ, hβ, hγ, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
    · rw [heq, ← hγv]; exact payoff_le_bestReply hβ' γ
    · rw [heq]; exact hv γ' hγ'
  · rintro ⟨γ, h⟩
    exact ⟨h.1, _, h.payoff_eq.2, fun γ' hγ' => h.2.2.2 γ' hγ'⟩

omit [IsStrictOrderedRing K] in
lemma IsOptimal.congr {β β' : ℕ → K} (h : IsOptimal n b β) (hβ' : IsStrategy n β')
    (he : ∀ c ∈ Icc 1 n, β c = β' c) : IsOptimal n b β' := by
  obtain ⟨-, v, hv, hg⟩ := h
  exact ⟨hβ', v, hv, fun γ hγ => by rw [← payoff_congr_left he]; exact hg γ hγ⟩

/-! ### Lemma 4(c) with a mixed reply -/

section block

variable {p t k : ℕ} {θ : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Ioc_two_mul (m t : ℕ) : ∑ c ∈ Ioc m (m + t), 2 * (c : K) = t * (2 * m + t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [← add_assoc, sum_Ioc_succ_top (by omega), ih]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Ioc_zero_affine (p : ℕ) (X : K) :
    ∑ c ∈ Ioc 0 p, (2 * ((n : K) - c) - X) = p * (2 * n - p - 1) - p * X := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_Ioc_succ_top (by omega), ih]; push_cast; ring

/-- The payoff of the two-block strategy against `γ_C` when `p < n - k ≤ n - t`, summed over
the deals: `p(2n-1-p) - bt²`. -/
lemma payoff_block_gammaC (hpt : (b + 2) * p = b * t) (hk : k < n) (hpk : p < n - k)
    (htk : n - k ≤ n - t) (htn : t ≤ n) :
    payoff n b (block n p t) (gammaC n k θ) = p * (2 * n - 1 - p) - b * t ^ 2 := by
  set C : K := k + θ with hCdef
  rw [payoff_eq_sum]
  have hF : ∀ c ∈ Icc 1 n, block n p t c * betGain n b (gammaC n k θ) c =
      if c ≤ p then 2 * ((n : K) - c) - (b + 2) * C else
        if n - t < c then b * (C - 1 - 2 * ((n : K) - c)) else 0 := fun c hc => by
    rw [mem_Icc] at hc
    unfold block
    by_cases h1 : c ≤ p
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, one_mul, betGain_gammaC_lt hk (by omega)]
    · by_cases h2 : n - t < c
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, one_mul,
          betGain_gammaC_gt hk (by omega) hc.2]
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, zero_mul]
  rw [sum_congr rfl hF, show Icc 1 n = Ioc 0 n by ext x; simp only [mem_Icc, mem_Ioc]; omega,
    ← sum_Ioc_consecutive _ (show 0 ≤ n - t by omega) (show n - t ≤ n by omega),
    ← sum_Ioc_consecutive _ (show 0 ≤ p by omega) (show p ≤ n - t by omega)]
  have e1 : ∑ c ∈ Ioc 0 p, (if c ≤ p then 2 * ((n : K) - c) - (b + 2) * C else
      if n - t < c then b * (C - 1 - 2 * ((n : K) - c)) else 0) =
      p * (2 * n - p - 1) - p * ((b + 2) * C) := by
    rw [← sum_Ioc_zero_affine]
    exact sum_congr rfl fun c hc => by rw [ite_eq_left (mem_Ioc.1 hc).2]
  have e2 : ∑ c ∈ Ioc p (n - t), (if c ≤ p then 2 * ((n : K) - c) - (b + 2) * C else
      if n - t < c then b * (C - 1 - 2 * ((n : K) - c)) else 0) = 0 :=
    sum_eq_zero fun c hc => by
      rw [mem_Ioc] at hc; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have e3 : ∑ c ∈ Ioc (n - t) n, (if c ≤ p then 2 * ((n : K) - c) - (b + 2) * C else
      if n - t < c then b * (C - 1 - 2 * ((n : K) - c)) else 0) =
      b * (t * (C - 1 - 2 * n) + t * (2 * ((n - t : ℕ) : K) + t + 1)) := by
    have e0 : ∑ c ∈ Ioc (n - t) n, (if c ≤ p then 2 * ((n : K) - c) - (b + 2) * C else
        if n - t < c then b * (C - 1 - 2 * ((n : K) - c)) else 0) =
        ∑ c ∈ Ioc (n - t) n, b * (C - 1 - 2 * ((n : K) - c)) :=
      sum_congr rfl fun c hc => by
        rw [mem_Ioc] at hc; rw [ite_eq_right (by omega), ite_eq_left hc.1]
    rw [e0]
    have : ∑ c ∈ Ioc (n - t) n, b * (C - 1 - 2 * ((n : K) - c)) =
        b * ∑ c ∈ Ioc (n - t) n, ((C - 1 - 2 * n) + 2 * (c : K)) := by
      rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
    have htw := sum_Ioc_two_mul (K := K) (n - t) t
    rw [Nat.sub_add_cancel htn] at htw
    rw [this, sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, htw, Nat.sub_sub_self htn]
  rw [e1, e2, e3, Nat.cast_sub htn]
  linear_combination (-C) * hpt

/-- Lemma 4(c) for a real `C = k + θ ∈ I₁ ∩ I₂`: `(S, γ_C)` is an equilibrium. -/
theorem block_gammaC_isEquilibrium (hb : 0 < b) (hp : 1 ≤ p) (hpt : (b + 2) * p = b * t)
    (hk : k < n) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hC1 : 2 * ((n : K) - p - 1) ≤ (b + 2) * (k + θ))
    (hC2 : (b + 2) * (k + θ) ≤ 2 * ((n : K) - p))
    (hC3 : 2 * (t : K) - 1 ≤ k + θ) (hC4 : (k : K) + θ ≤ 2 * t + 1) :
    IsEquilibrium n b (block n p t) (gammaC n k θ) ∧ p < n - k ∧ n - k ≤ n - t ∧ t ≤ n := by
  have hpq : (1 : K) ≤ p := by exact_mod_cast hp
  have htp : (p : K) < t := by
    by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_left h hb.le]
  have ht2 : 2 ≤ t := by
    have : p < t := by exact_mod_cast htp
    omega
  have ht2q : (2 : K) ≤ t := by exact_mod_cast ht2
  have hkq : (0 : K) ≤ k := Nat.cast_nonneg k
  have hCnp : (k : K) + θ < n - p := by nlinarith
  have hkp : k + p < n := by
    have : ((k + p : ℕ) : K) < n := by push_cast; linarith
    exact_mod_cast this
  have hkt : t ≤ k := by
    have : (t : K) ≤ k := by linarith
    exact_mod_cast this
  have hptn : p + t ≤ n := by omega
  refine ⟨(isEquilibrium_iff_mixed block_isPure (gammaC_isStrategy h0 h1)).2 ⟨?_, ?_⟩,
    by omega, by omega, by omega⟩
  · intro c hc
    rw [mem_Icc] at hc
    unfold block
    split_ifs with h
    · refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
      rcases h with h | h
      · rw [betGain_gammaC_lt hk (by omega)]
        have : (c : K) ≤ p := by exact_mod_cast h
        linarith
      · rw [betGain_gammaC_gt hk (by omega) hc.2]
        have : ((n + 1 : ℕ) : K) ≤ ((c + t : ℕ) : K) := by exact_mod_cast (by omega)
        push_cast at this
        exact mul_nonneg hb.le (by linarith)
    · refine ⟨fun h => absurd h (by norm_num), fun _ => ?_⟩
      push Not at h
      rcases lt_trichotomy c (n - k) with h' | h' | h'
      · rw [betGain_gammaC_lt hk h']
        have : (p : K) + 1 ≤ c := by exact_mod_cast h.1
        linarith
      · rw [h', betGain_gammaC_self hk]
        exact neg_nonpos.2 (mul_nonneg hb.le hkq)
      · rw [betGain_gammaC_gt hk h' hc.2]
        have : ((c + t : ℕ) : K) ≤ (n : K) := by exact_mod_cast (by omega)
        push_cast at this
        exact mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
  · intro d hd
    rw [mem_Icc] at hd
    have zp := callGain_block_p (b := b) hptn hp
    have zt := callGain_block_top (b := b) hptn (by omega : 1 ≤ t)
    rcases Nat.lt_or_ge p d with hpd | hpd
    · rcases Nat.lt_or_ge (n - t) d with htd | htd
      · have : callGain n b (block n p t) d < 0 := by
          have := callGain_anti hb (block_isPure (p := p) (t := t)) (n := n)
            (d := n - t + 1) (e := d)
            (by omega : 1 ≤ n - t + 1)
            (by omega : n - t + 1 ≤ d) hd.2
          have zt' : callGain n b (block n p t) (n - t + 1) = -b := by
            rw [zt]; linear_combination -hpt
          linarith
        exact ⟨fun h => absurd h (not_lt.2 this.le),
          fun _ => gammaC_gt (k := k) (θ := θ) (by omega)⟩
      · rw [callGain_block_mid hptn hpd htd]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
    · have : 0 < callGain n b (block n p t) d := by
        have := callGain_anti hb (block_isPure (p := p) (t := t)) (n := n) (d := d) (e := p)
          hd.1 hpd
          (by omega)
        have zp' : callGain n b (block n p t) p = b + 2 := by rw [zp]; linear_combination -hpt
        linarith
      exact ⟨fun _ => gammaC_lt (k := k) (θ := θ) (by omega), fun h => absurd h (not_lt.2 this.le)⟩

/-- If `n` lies in the window `[Λ - (b+2)/2, Λ + (b+2)/2 + 1]` with `Λ = p + (b+2)t`, some
`γ_C` forms an equilibrium with the two-block strategy, and the value is `p(2n-1-p) - bt²`. -/
theorem exists_block_equilibrium (hb : 0 < b) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hpt : (b + 2) * p = b * t)
    (hw1 : (p : K) + (b + 2) * t - (b + 2) / 2 ≤ n)
    (hw2 : (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1) :
    ∃ γ, IsEquilibrium n b (block n p t) γ ∧
      payoff n b (block n p t) γ = p * (2 * n - 1 - p) - b * t ^ 2 := by
  have hb2 : 0 < b + 2 := by linarith
  have hpq : (1 : K) ≤ p := by exact_mod_cast hp
  have ht : (1 : K) ≤ t := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h.le hb.le]
  set C := max (2 * ((n : K) - p - 1) / (b + 2)) (2 * t - 1) with hCdef
  have hq : (b + 2) * (2 * ((n : K) - p - 1) / (b + 2)) = 2 * ((n : K) - p - 1) :=
    mul_div_cancel₀ _ hb2.ne'
  have hC1 : 2 * ((n : K) - p - 1) ≤ (b + 2) * C := by
    rw [← hq]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hb2.le
  have hC3 : 2 * (t : K) - 1 ≤ C := le_max_right _ _
  have hC2 : (b + 2) * C ≤ 2 * ((n : K) - p) := by
    rcases le_total (2 * ((n : K) - p - 1) / (b + 2)) (2 * t - 1) with h | h
    · rw [hCdef, max_eq_right h]; nlinarith
    · rw [hCdef, max_eq_left h, hq]; linarith
  have hC4 : C ≤ 2 * t + 1 := by
    refine max_le ?_ (by linarith)
    rw [div_le_iff₀ hb2]; nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hCn : C ≤ n := by nlinarith
  obtain ⟨k, θ, hk, h0, h1, hCk⟩ := exists_split (by omega : 1 ≤ n) hC0 hCn
  rw [hCk] at hC1 hC2 hC3 hC4
  obtain ⟨h, hpk, htk, htn⟩ := block_gammaC_isEquilibrium hb hp hpt hk h0 h1 hC1 hC2 hC3 hC4
  exact ⟨_, h, payoff_block_gammaC hpt hk hpk htk htn⟩

end block

/-! ### Theorem 1(a) for a bet in any ordered field -/

/-- The window inequalities from `C ∈ I₁ ∩ I₂`. -/
lemma window_of_mem {p t : ℕ} {C : K} (hb : 0 < b)
    (h1 : 2 * ((n : K) - p - 1) ≤ (b + 2) * C) (h2 : (b + 2) * C ≤ 2 * ((n : K) - p))
    (h3 : 2 * (t : K) - 1 ≤ C) (h4 : C ≤ 2 * t + 1) :
    (p : K) + (b + 2) * t - (b + 2) / 2 ≤ n ∧ (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1 := by
  have hb2 : (0 : K) ≤ b + 2 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 hb2]
  · nlinarith [mul_le_mul_of_nonneg_left h4 hb2]

/-- What an optimal pure strategy of the first player forces (Lemmas 2 to 4). -/
lemma optimal_shape (hb : 0 < b) (hn : 2 ≤ n) {β : ℕ → K} (hβ : IsPure n β)
    (h : IsOptimal n b β) :
    ∃ p t : ℕ, (∀ x ∈ Icc 1 n, β x = block n p t x) ∧
      ((p = 0 ∧ t ≤ 1 ∧ (n : K) ≤ 2 + b / 2) ∨
        (1 ≤ p ∧ (b + 2) * p = b * t ∧ (p : K) + (b + 2) * t - (b + 2) / 2 ≤ n ∧
          (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1)) := by
  obtain ⟨γ, he⟩ := isOptimal_iff.1 h
  obtain ⟨h1, h2⟩ := (isEquilibrium_iff_mixed hβ he.2.1).1 he
  obtain ⟨p, t, -, hblk, hs | ⟨hp, hpt, c1, c2, c3, c4⟩⟩ := necessary hb hn hβ he.2.1 h1 h2
  · exact ⟨p, t, hblk, Or.inl hs⟩
  · exact ⟨p, t, hblk, Or.inr ⟨hp, hpt, window_of_mem hb c1 c2 c3 c4⟩⟩

/-- **Theorem 1(a)** before the number theory, for a bet `b > 0` in any ordered field: the first
player has an optimal strategy without randomisation if and only if `n ≤ 2 + b/2`, or there are
whole numbers `p ≥ 1`, `t` with `(b+2)p = bt` and
`p + (b+2)t - (b+2)/2 ≤ n ≤ p + (b+2)t + (b+2)/2 + 1`. -/
theorem hasOptimalPure_iff (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure n b ↔ (n : K) ≤ 2 + b / 2 ∨ ∃ p t : ℕ, 1 ≤ p ∧ (b + 2) * p = b * t ∧
      (p : K) + (b + 2) * t - (b + 2) / 2 ≤ n ∧ (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1 := by
  constructor
  · rintro ⟨β, hβ, h⟩
    obtain ⟨p, t, -, hs | ⟨hp, hpt, hw⟩⟩ := optimal_shape hb hn hβ h
    · exact Or.inl hs.2.2
    · exact Or.inr ⟨p, t, hp, hpt, hw⟩
  · rintro (h | ⟨p, t, hp, hpt, hw1, hw2⟩)
    · obtain ⟨β, γ, hβ, -, he⟩ := sufficient_small (b := b) h
      exact ⟨β, hβ, isOptimal_iff.2 ⟨γ, he⟩⟩
    · obtain ⟨γ, he, -⟩ := exists_block_equilibrium hb hn hp hpt hw1 hw2
      exact ⟨_, block_isPure, isOptimal_iff.2 ⟨γ, he⟩⟩

/-! ### Theorem 1(c) -/

/-- Two solutions of `(b+2)p = bt` with `p ≥ 1` whose windows both contain `n` are equal. -/
lemma window_unique (hb : 0 < b) {p t p' t' : ℕ} (hpt : (b + 2) * p = b * t)
    (hpt' : (b + 2) * p' = b * t') (hlt : p < p')
    (hw2 : (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1)
    (hw1' : (p' : K) + (b + 2) * t' - (b + 2) / 2 ≤ n) : False := by
  have h1 : (p : K) + 1 ≤ p' := by exact_mod_cast hlt
  have h2 : (t : K) + 1 < t' := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hb.le]
  have h3 : (t : K) + 2 ≤ t' := by
    have : t + 1 < t' := by exact_mod_cast h2
    exact_mod_cast (show t + 2 ≤ t' by omega)
  nlinarith

/-- **Theorem 1(c)**, main case, for a bet in any ordered field: if `p ≥ 1`, `(b+2)p = bt` and
`n` lies in the window of `(p, t)`, then the two-block strategy `{1, …, p} ∪ {n-t+1, …, n}` is the
first player's only optimal pure strategy, and the least value of `bestReply` (the value, summed
over the deals) is `p(2n-1-p) - bt²`. -/
theorem theorem1c (hb : 0 < b) (hn : 2 ≤ n) {p t : ℕ} (hp : 1 ≤ p) (hpt : (b + 2) * p = b * t)
    (hw1 : (p : K) + (b + 2) * t - (b + 2) / 2 ≤ n)
    (hw2 : (n : K) ≤ p + (b + 2) * t + (b + 2) / 2 + 1) :
    (∀ β, IsPure n β → (IsOptimal n b β ↔ ∀ x ∈ Icc 1 n, β x = block n p t x)) ∧
      IsLeast (bestReplyValues n b) (p * (2 * n - 1 - p) - b * t ^ 2) := by
  obtain ⟨γ, he, hval⟩ := exists_block_equilibrium hb hn hp hpt hw1 hw2
  have hopt : IsOptimal n b (block n p t) := isOptimal_iff.2 ⟨γ, he⟩
  refine ⟨fun β hβ => ⟨fun h => ?_, fun h => hopt.congr hβ.isStrategy fun c hc => (h c hc).symm⟩,
    hval ▸ he.payoff_eq.2⟩
  obtain ⟨p', t', hblk, hs | ⟨hp', hpt', hw1', hw2'⟩⟩ := optimal_shape hb hn hβ h
  · exfalso
    have hpq : (1 : K) ≤ p := by exact_mod_cast hp
    have ht : (2 : K) ≤ t := by
      have htp : (p : K) < t := by
        by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_left h hb.le]
      have : p < t := by exact_mod_cast htp
      exact_mod_cast (show 2 ≤ t by omega)
    nlinarith [hs.2.2]
  · rcases lt_trichotomy p p' with hl | rfl | hl
    · exact (window_unique hb hpt hpt' hl hw2 hw1').elim
    · have : (t : K) = t' := by
        have := hpt.symm.trans hpt'
        exact mul_left_cancel₀ hb.ne' this
      have : t = t' := by exact_mod_cast this
      subst this; exact hblk
    · exact (window_unique hb hpt' hpt hl hw2' hw1).elim

/-- **Theorem 1(c)**, small decks: for `n ≤ 2 + b/2`, never betting and betting only with card `n`
are the first player's optimal pure strategies, and the value is `0`. -/
theorem theorem1c_small (hb : 0 < b) (hn : 2 ≤ n) (hsmall : (n : K) ≤ 2 + b / 2) :
    (∀ β, IsPure n β → (IsOptimal n b β ↔ (∀ x ∈ Icc 1 n, β x = block n 0 0 x) ∨
      ∀ x ∈ Icc 1 n, β x = block n 0 1 x)) ∧ IsLeast (bestReplyValues n b) 0 := by
  have hnq : (2 : K) ≤ n := by exact_mod_cast hn
  -- `(S, γ)` is an equilibrium for `S = {1..0} ∪ {n-t+1..n}`, `t ≤ 1`, `γ` calling only with `n`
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
  have hval : payoff n b (block n 0 0) (threshold (K := K) (n - 1)) = 0 := by
    rw [payoff_eq_sum]
    exact sum_eq_zero fun c hc => by
      rw [mem_Icc] at hc; unfold block; rw [ite_eq_right (by omega), zero_mul]
  refine ⟨fun β hβ => ⟨fun h => ?_, fun h => ?_⟩, hval ▸ (heq 0 (by omega)).payoff_eq.2⟩
  · obtain ⟨p, t, hblk, ⟨rfl, ht, -⟩ | ⟨hp, hpt, hw1, -⟩⟩ := optimal_shape hb hn hβ h
    · rcases Nat.lt_or_ge t 1 with h0 | h1
      · obtain rfl : t = 0 := by omega
        exact Or.inl hblk
      · obtain rfl : t = 1 := by omega
        exact Or.inr hblk
    · exfalso
      have hpq : (1 : K) ≤ p := by exact_mod_cast hp
      have htp : (p : K) < t := by
        by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_left h hb.le]
      have : p < t := by exact_mod_cast htp
      have ht : (2 : K) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      nlinarith
  · rcases h with h | h
    · exact (isOptimal_iff.2 ⟨_, heq 0 (by omega)⟩).congr hβ.isStrategy fun c hc => (h c hc).symm
    · exact (isOptimal_iff.2 ⟨_, heq 1 le_rfl⟩).congr hβ.isStrategy fun c hc => (h c hc).symm

/-! ### Corollary 1 -/

/-- **Corollary 1** for a bet in any ordered field: if `p ≥ 1`, `(b+2)p = bt` and
`n = p + (b+2)t` or `n = p + (b+2)t + 1`, the game has an equilibrium in pure strategies and the
least value of `bestReply` is `b n(n-1)/((b+1)(b+4))`: the value is `b/((b+1)(b+4))`, that of the
continuous game. -/
theorem corollary1_gen (hb : 0 < b) (hn : 2 ≤ n) {p t : ℕ} (hp : 1 ≤ p)
    (hpt : (b + 2) * p = b * t)
    (hnL : (n : K) = p + (b + 2) * t ∨ (n : K) = p + (b + 2) * t + 1) :
    HasPureEquilibrium n b ∧
      IsLeast (bestReplyValues n b) (b * n * (n - 1) / ((b + 1) * (b + 4))) := by
  have hb2 : 0 < b + 2 := by linarith
  have hQ : (b + 1) * (b + 4) ≠ 0 := by positivity
  have htq : (0 : K) ≤ t := Nat.cast_nonneg t
  have key : (p : K) * (2 * n - 1 - p) - b * t ^ 2 = b * n * (n - 1) / ((b + 1) * (b + 4)) := by
    rw [eq_div_iff hQ]
    rcases hnL with h | h <;> rw [h]
    · linear_combination ((b + 2) * p + (2 * b ^ 2 + 9 * b + 8) * t - (b + 2)) * hpt
    · linear_combination ((b + 2) * p + (2 * b ^ 2 + 9 * b + 8) * t + (b + 2)) * hpt
  constructor
  · refine (hasPureEquilibrium_iff hb hn).2 (Or.inr ⟨p, t, 2 * t, hp, hpt, ?_⟩)
    push_cast
    rcases hnL with h | h <;> rw [h] <;>
      refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩
  · rw [← key]
    refine (theorem1c hb hn hp hpt ?_ ?_).2 <;> rcases hnL with h | h <;> rw [h] <;> linarith

/-! ### Rational and irrational bets -/

section rational

variable {b : ℚ}

lemma ratWindow (s : ℕ) :
    ((s * ratP₁ b : ℕ) : ℚ) + (b + 2) * ((s * ratT₁ b : ℕ) : ℚ) = ratPeriod b * s := by
  rw [ratPeriod]; push_cast; ring

lemma ratEq (hb : 0 < b) (s : ℕ) :
    (b + 2) * ((s * ratP₁ b : ℕ) : ℚ) = b * ((s * ratT₁ b : ℕ) : ℚ) := by
  push_cast; linear_combination (s : ℚ) * ratP₁_ratT₁ hb

/-- **Theorem 1(a)** for a rational bet `b = u/v > 0`: the first player has an optimal strategy
without randomisation if and only if `Ls - (b+2)/2 ≤ n ≤ Ls + (b+2)/2 + 1` for some whole
`s ≥ 0`, where `L = p₁ + (b+2)t₁` as in `theorem1b_rat`. -/
theorem theorem1a_rat (b : ℚ) (n : ℕ) (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure n b ↔ ∃ s : ℕ, ratPeriod b * s - (b + 2) / 2 ≤ n ∧
      (n : ℚ) ≤ ratPeriod b * s + (b + 2) / 2 + 1 := by
  rw [hasOptimalPure_iff hb hn]
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  constructor
  · rintro (h | ⟨p, t, hp, hpt, hw1, hw2⟩)
    · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨s, -, rfl, rfl⟩ := ratSolutions hb hp hpt
      rw [ratWindow] at hw1 hw2
      exact ⟨s, hw1, hw2⟩
  · rintro ⟨s, hw1, hw2⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · left; push_cast at hw2; linarith
    · right
      refine ⟨s * ratP₁ b, s * ratT₁ b, Nat.mul_pos hs (one_le_ratP₁ hb), ratEq hb s, ?_, ?_⟩
      · rw [ratWindow]; exact hw1
      · rw [ratWindow]; exact hw2

/-- **Theorem 1(a)** for a whole-number bet `b ≥ 1`, with `L = (b+1)(b+4)/gcd(b,2)`. -/
theorem theorem1a (b n : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    HasOptimalPure n (b : ℚ) ↔ ∃ s : ℕ, period b * s - ((b : ℚ) + 2) / 2 ≤ n ∧
      (n : ℚ) ≤ period b * s + ((b : ℚ) + 2) / 2 + 1 := by
  rw [theorem1a_rat (b : ℚ) n (by exact_mod_cast hb) hn, ratPeriod_natCast b hb]

/-- **Theorem 1(c)** for a rational bet: if `n` lies in the window of `s ≥ 1`, the strategy that
bets with the cards `1, …, p` and `n-t+1, …, n` (`p = s p₁`, `t = s t₁`) is the first player's
only optimal pure strategy, and `n(n-1)V(n) = p(2n-1-p) - bt²`. -/
theorem theorem1c_rat (b : ℚ) (n : ℕ) (hb : 0 < b) (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s)
    (hw1 : ratPeriod b * s - (b + 2) / 2 ≤ n) (hw2 : (n : ℚ) ≤ ratPeriod b * s + (b + 2) / 2 + 1) :
    (∀ β, IsPure n β → (IsOptimal n b β ↔
        ∀ x ∈ Icc 1 n, β x = block n (s * ratP₁ b) (s * ratT₁ b) x)) ∧
      IsLeast (bestReplyValues n b) (((s * ratP₁ b : ℕ) : ℚ) * (2 * n - 1 - (s * ratP₁ b : ℕ)) -
        b * ((s * ratT₁ b : ℕ) : ℚ) ^ 2) :=
  theorem1c hb hn (Nat.mul_pos hs (one_le_ratP₁ hb)) (ratEq hb s) (by rw [ratWindow]; exact hw1)
    (by rw [ratWindow]; exact hw2)

/-- **Corollary 1** for a rational bet: if `Ls` is a whole number (`s ≥ 1`), the games with
`n = Ls` and `n = Ls + 1` cards have equilibria in pure strategies, and
`n(n-1)V(n) = b n(n-1)/((b+1)(b+4))`, so that `V(n)` is the value of the continuous game. -/
theorem corollary1_rat (b : ℚ) (n : ℕ) (hb : 0 < b) (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s)
    (hnL : (n : ℚ) = ratPeriod b * s ∨ (n : ℚ) = ratPeriod b * s + 1) :
    HasPureEquilibrium n b ∧
      IsLeast (bestReplyValues n b) (b * n * (n - 1) / ((b + 1) * (b + 4))) :=
  corollary1_gen hb hn (Nat.mul_pos hs (one_le_ratP₁ hb)) (ratEq hb s)
    (by rw [ratWindow]; exact hnL)

end rational

/-- **Theorem 1(a)** for an irrational real bet: the first player has an optimal strategy without
randomisation if and only if `n ≤ 2 + b/2`. -/
theorem theorem1a_irrational (b : ℝ) (n : ℕ) (hirr : Irrational b) (hb : 0 < b) (hn : 2 ≤ n) :
    HasOptimalPure n b ↔ (n : ℝ) ≤ 2 + b / 2 := by
  rw [hasOptimalPure_iff hb hn]
  exact or_iff_left fun ⟨p, t, hp, hpt, _⟩ => not_irrational_of_eq hp hpt hirr

end VonNeumann
