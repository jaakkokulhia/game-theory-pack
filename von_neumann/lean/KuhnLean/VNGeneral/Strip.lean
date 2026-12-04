import KuhnLean.VonNeumann.FirstGuarantee

/-!
# Theorem `thm:strip`: the first player's best pure guarantee on the deck `1, …, n`

The deck is `1, …, n`, dealt without replacement, and the bet `b > 0` is any element of an ordered
field (for example any real number).  We reuse the game of `KuhnLean/VonNeumann`:

* `VonNeumann.V1 n b = n(n-1)V₁(n)` is the most that the first player can guarantee with a pure
  strategy (`VonNeumann.isGreatest_V1`), summed over the deals;
* `VonNeumann.block n p t` is the pure strategy betting exactly with `1, …, p` and
  `n-t+1, …, n`, and `VonNeumann.guarantee n b β` the least payoff of a pure `β`
  (`VonNeumann.isLeast_guarantee`); `g(p,t)` of the paper is `guarantee n b (block n p t)`;
* Lemma 8 of the companion note is `VonNeumann.exists_block_eq_V1`, Lemma 9 is
  `VonNeumann.guarantee_block_of_nonneg` / `..._of_nonpos`.

With `σ = bt - (b+2)p` and `E(p,t) = p(2n-1-p) - (b+2)pt - σ⁻(n-p-t)`, Theorem `thm:strip` says
that `V1 n b` is the greatest element of `{0} ∪ {E(p,t) : (p,t) admissible}`, where `(p,t)` is
admissible if `p, t ≥ 1`, `p + t ≤ n` and `-(b+2) ≤ σ ≤ b` (`strip`), and that the two-block
strategy of an admissible pair guarantees exactly `E(p,t)` (`guarantee_block_eq_E`).
-/

namespace VNGeneral.Strip

open Finset VonNeumann

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `σ = bt - (b+2)p`. -/
def sig (b : K) (p t : ℕ) : K := b * t - (b + 2) * p

/-- `E(p,t) = p(2n-1-p) - (b+2)pt - σ⁻(n-p-t)` with `σ⁻ = max(-σ, 0)`. -/
def E (n : ℕ) (b : K) (p t : ℕ) : K :=
  p * (2 * n - 1 - p) - (b + 2) * p * t - max (-sig b p t) 0 * ((n : K) - p - t)

/-- The pairs of the inner maximum: whole `p, t ≥ 1` with `p + t ≤ n` and `-(b+2) ≤ σ ≤ b`. -/
def Adm (n : ℕ) (b : K) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 + x.2 ≤ n ∧ -(b + 2) ≤ sig b x.1 x.2 ∧ sig b x.1 x.2 ≤ b}

/-- `g(p,t)`: what the two-block strategy `(p,t)` guarantees, summed over the deals. -/
abbrev g (n : ℕ) (b : K) (p t : ℕ) : K := guarantee n b (block n p t)

variable {n : ℕ} {b : K}

lemma nat_mul_pred_nonneg (u : ℕ) : (0 : K) ≤ (u : K) * ((u : K) - 1) := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have : (1 : K) ≤ u := by exact_mod_cast hu
    nlinarith

/-- `g(p,t) = E(p,t)` whenever `-(b+2) ≤ σ ≤ b` (and `p + t ≤ n`). -/
theorem guarantee_block_eq_E (hb : 0 < b) {p t : ℕ} (hpt : p + t ≤ n)
    (h1 : -(b + 2) ≤ sig b p t) (h2 : sig b p t ≤ b) : g n b p t = E n b p t := by
  unfold g E
  rcases le_total 0 (sig b p t) with hσ | hσ
  · rw [guarantee_block_of_nonneg hb hpt hσ]
    rw [max_eq_right (by linarith), zero_mul, sub_zero]
    have h0 := minQuad_le_zero (b + 1) (b * t - (b + 2) * p + 1) t
    obtain ⟨u, -, hu⟩ := exists_minQuad (b + 1) (b * t - (b + 2) * p + 1) t
    have hu0 : (0 : K) ≤ u := Nat.cast_nonneg u
    have := nat_mul_pred_nonneg (K := K) u
    have : 0 ≤ minQuad (b + 1) (b * t - (b + 2) * p + 1) t := by
      rw [hu]; unfold sig at h2
      nlinarith [mul_nonneg hu0 (show 0 ≤ b - (b * t - (b + 2) * p) by linarith)]
    linarith
  · rw [guarantee_block_of_nonpos hb hpt hσ]
    rw [max_eq_left (by linarith)]
    have h0 := minQuad_le_zero (b + 1) (-(b * t - (b + 2) * p + 1)) p
    obtain ⟨v, -, hv⟩ := exists_minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p
    have hv0 : (0 : K) ≤ v := Nat.cast_nonneg v
    have := nat_mul_pred_nonneg (K := K) v
    have : 0 ≤ minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p := by
      rw [hv]; unfold sig at h1
      nlinarith [mul_nonneg hv0 (show 0 ≤ b + 2 + (b * t - (b + 2) * p) by linarith)]
    have : minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p = 0 := le_antisymm h0 this
    rw [this]; unfold sig; ring

/-- `(eq:allcall)`: against the reply that calls with every card, `g(p,t) ≤ b(t-p)(n-p-t)`. -/
theorem g_le_allcall {p t : ℕ} (hpt : p + t ≤ n) :
    g n b p t ≤ b * ((t : K) - p) * ((n : K) - p - t) := by
  have h := guarantee_le_E (b := b) hpt (le_refl n)
  have e1 := E_high (b := b) hpt (le_refl p)
  rw [Nat.sub_add_cancel (by omega : p ≤ n)] at e1
  rw [e1, E_mid (k := n - p) (by omega) (by omega), Nat.cast_sub (by omega : p ≤ n)] at h
  unfold g; linarith [show p * (2 * (n : K) - 1 - p) - b * t ^ 2 + (b * t - (b + 2) * p) * (n - p) +
    (b + 1) * (p : K) ^ 2 + (b * t - (b + 2) * p + 1) * p = b * ((t : K) - p) * ((n : K) - p - t)
    by ring]

/-- With no low block the guarantee is not positive. -/
theorem g_zero_left (hb : 0 < b) {t : ℕ} (ht : t ≤ n) : g n b 0 t ≤ 0 := by
  unfold g
  rw [guarantee_block_of_nonneg hb (by omega) (by simp; positivity)]
  have := minQuad_le_zero (b + 1) (b * t - (b + 2) * ((0 : ℕ) : K) + 1) t
  simp only [Nat.cast_zero] at this ⊢; linarith

/-- Never betting guarantees `0`. -/
theorem g_zero_zero (hb : 0 < b) : g n b 0 0 = 0 := by
  have h := guarantee_block_eq_E (n := n) hb (p := 0) (t := 0) (by omega)
    (by simp [sig]; linarith) (by simp [sig]; linarith)
  rw [h]; simp [E, sig]

/-- *Too many bets for value*: if `σ > b`, dropping the lowest card of the high block does not
lower the guarantee. -/
theorem g_step_t (hb : 0 < b) {p t : ℕ} (hpt : p + (t + 1) ≤ n) (hσ : b < sig b p (t + 1)) :
    g n b p (t + 1) ≤ g n b p t := by
  unfold sig at hσ; push_cast at hσ
  have hσ' : 0 ≤ b * t - (b + 2) * p := by linarith
  unfold g
  rw [guarantee_block_of_nonneg hb (by omega) hσ',
    guarantee_block_of_nonneg hb hpt (by push_cast; linarith)]
  obtain ⟨u, hu, hq⟩ := exists_minQuad (b + 1) (b * t - (b + 2) * p + 1) t
  have h := minQuad_le (b + 1) (b * ((t + 1 : ℕ) : K) - (b + 2) * p + 1) (show u ≤ t + 1 by omega)
  rw [hq]; push_cast at h ⊢
  have hu0 : (0 : K) ≤ u := Nat.cast_nonneg u
  have hp0 : (0 : K) ≤ p := Nat.cast_nonneg p
  nlinarith [mul_nonneg hb.le hu0]

/-- *Too many bluffs*: if `σ < -(b+2)` and `t > p`, dropping the highest card of the low block
raises the guarantee, by at least `b(n-p-v) > 0`. -/
theorem g_step_p (hb : 0 < b) {p t : ℕ} (hpt : (p + 1) + t ≤ n) (htp : p + 1 < t)
    (hσ : sig b (p + 1) t < -(b + 2)) : g n b (p + 1) t < g n b p t := by
  unfold sig at hσ; push_cast at hσ
  have hσ' : b * t - (b + 2) * p ≤ 0 := by linarith
  unfold g
  rw [guarantee_block_of_nonpos hb (by omega) hσ',
    guarantee_block_of_nonpos hb hpt (by push_cast; linarith)]
  obtain ⟨v, hv, hq⟩ := exists_minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p
  have h := minQuad_le (b + 1) (-(b * t - (b + 2) * ((p + 1 : ℕ) : K) + 1))
    (show v + 1 ≤ p + 1 by omega)
  rw [hq]; push_cast at h ⊢
  have hnv : (v : K) + p + 2 ≤ n := by exact_mod_cast (show v + p + 2 ≤ n by omega)
  nlinarith [mul_pos hb (show (0 : K) < n - (p + 1) - v by linarith)]

/-- The descent: a pair with a positive guarantee is dominated by an admissible pair. -/
theorem exists_adm_ge (hb : 0 < b) :
    ∀ N p t, p + t = N → p + t ≤ n → 0 < g n b p t →
      ∃ x ∈ Adm n b, g n b p t ≤ g n b x.1 x.2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p t hN hpt hg
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd (g_zero_left hb (by omega)) (not_le.2 hg)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have := g_le_allcall (b := b) hpt
      have : b * (((0 : ℕ) : K) - p) * ((n : K) - p - (0 : ℕ)) ≤ 0 := by
        have : (p : K) ≤ n := by exact_mod_cast (show p ≤ n by omega)
        have : (0 : K) ≤ p := Nat.cast_nonneg p
        push_cast; nlinarith [mul_nonneg hb.le (mul_nonneg this (show (0 : K) ≤ n - p by linarith))]
      linarith
    by_cases h2 : sig b p t ≤ b
    · by_cases h1 : -(b + 2) ≤ sig b p t
      · exact ⟨(p, t), ⟨hp, ht, hpt, h1, h2⟩, le_rfl⟩
      · push Not at h1
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        by_cases htp : p' + 1 < t
        · have hlt := g_step_p hb hpt htp h1
          obtain ⟨x, hx, hle⟩ := ih (p' + t) (by omega) p' t rfl (by omega) (by linarith)
          exact ⟨x, hx, by linarith⟩
        · push Not at htp
          have := g_le_allcall (b := b) hpt
          have : b * ((t : K) - (p' + 1 : ℕ)) * ((n : K) - (p' + 1 : ℕ) - t) ≤ 0 := by
            have h3 : (t : K) ≤ (p' + 1 : ℕ) := by exact_mod_cast htp
            have h4 : ((p' + 1 : ℕ) : K) + t ≤ n := by exact_mod_cast hpt
            nlinarith [mul_nonneg hb.le (mul_nonneg (show (0 : K) ≤ (p' + 1 : ℕ) - t by linarith)
              (show (0 : K) ≤ n - (p' + 1 : ℕ) - t by linarith))]
          linarith
    · push Not at h2
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hle := g_step_t hb hpt h2
      obtain ⟨x, hx, hle'⟩ := ih (p + t') (by omega) p t' rfl (by omega) (by linarith)
      exact ⟨x, hx, by linarith⟩

/-- `n(n-1)V₁(n)` is the largest guarantee of a two-block strategy (Lemma 8 of the companion
note, restated). -/
theorem V1_isGreatest_blocks (hb : 0 < b) :
    IsGreatest {v | ∃ p t, p + t ≤ n ∧ g n b p t = v} (V1 n b) := by
  obtain ⟨p, t, hpt, h⟩ := exists_block_eq_V1 (n := n) hb
  exact ⟨⟨p, t, hpt, h⟩, by rintro _ ⟨p, t, -, rfl⟩; exact guarantee_le_V1 block_isPure⟩

/-- **Theorem `thm:strip`**, value: for every bet `b > 0` and every `n`,
`n(n-1)V₁(n) = max(0, max{E(p,t) : p, t ≥ 1, p + t ≤ n, -(b+2) ≤ σ ≤ b})`, stated as: `V1 n b` is
the greatest element of `{0} ∪ E(Adm)`. -/
theorem strip (hb : 0 < b) :
    IsGreatest (insert 0 ((fun x : ℕ × ℕ => E n b x.1 x.2) '' Adm n b)) (V1 n b) := by
  have hG := V1_isGreatest_blocks (n := n) hb
  constructor
  · obtain ⟨p, t, hpt, hv⟩ := hG.1
    rcases le_or_gt (g n b p t) 0 with h0 | h0
    · left
      apply le_antisymm (hv ▸ h0)
      rw [← g_zero_zero (n := n) hb]; exact hG.2 ⟨0, 0, by omega, rfl⟩
    · right
      obtain ⟨x, ⟨h1, h2, h3, h4, h5⟩, hle⟩ := exists_adm_ge hb _ p t rfl hpt h0
      refine ⟨x, ⟨h1, h2, h3, h4, h5⟩, ?_⟩
      show E n b x.1 x.2 = V1 n b
      rw [← guarantee_block_eq_E hb h3 h4 h5]
      exact le_antisymm (hG.2 ⟨_, _, h3, rfl⟩) (hv ▸ hle)
  · rintro _ (rfl | ⟨x, ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
    · rw [← g_zero_zero (n := n) hb]; exact hG.2 ⟨0, 0, by omega, rfl⟩
    · dsimp only
      rw [← guarantee_block_eq_E hb h3 h4 h5]; exact hG.2 ⟨_, _, h3, rfl⟩

/-- **Theorem `thm:strip`**, strategies: for an admissible pair the two-block strategy is pure and
guarantees exactly `E(p,t)` against every strategy of the second player; if `E(p,t) = V1 n b`
it is a best strategy without randomisation; and never betting guarantees `0`, which is best
when the maximum is not positive. -/
theorem strip_strategies (hb : 0 < b) :
    (∀ x ∈ Adm n b, IsPure n (block (K := K) n x.1 x.2) ∧
      IsLeast (payoffs n b (block n x.1 x.2)) (E n b x.1 x.2)) ∧
    (∀ x ∈ Adm n b, E n b x.1 x.2 = V1 n b →
      IsLeast (payoffs n b (block n x.1 x.2)) (V1 n b)) ∧
    IsLeast (payoffs n b (block (K := K) n 0 0)) 0 ∧
    (V1 n b ≤ 0 → IsLeast (payoffs n b (block (K := K) n 0 0)) (V1 n b)) := by
  have key : ∀ x ∈ Adm n b, IsLeast (payoffs n b (block n x.1 x.2)) (E n b x.1 x.2) := by
    rintro x ⟨-, -, h3, h4, h5⟩
    rw [← guarantee_block_eq_E hb h3 h4 h5]; exact isLeast_guarantee hb block_isPure
  have h0 : IsLeast (payoffs n b (block (K := K) n 0 0)) 0 := by
    have := isLeast_guarantee (n := n) hb (block_isPure (K := K) (p := 0) (t := 0))
    have e : guarantee n b (block (K := K) n 0 0) = 0 := g_zero_zero hb
    rwa [e] at this
  refine ⟨fun x hx => ⟨block_isPure, key x hx⟩, fun x hx he => he ▸ key x hx, h0, fun hle => ?_⟩
  have : V1 n b = 0 := le_antisymm hle ((strip (n := n) hb).2 (Set.mem_insert _ _))
  rwa [this]

end VNGeneral.Strip
