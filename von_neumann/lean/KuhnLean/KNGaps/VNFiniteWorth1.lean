import KuhnLean.VonNeumann.FirstGuarantee
import KuhnLean.VonNeumann.KappaBridge

/-!
# Finite von Neumann poker, Theorem 6 (`thm:worth1`): the first player's worth of randomisation

The note is `poker_notes/1_von_neumann_poker/main.tex`. Theorem 6 says:

> For every real `b > 0` and every `n ≥ 2`, the first player has a strategy without randomisation
> that guarantees `V₁(n)` and bets with the cards `1, …, p` and `n-t+1, …, n` and with no
> others, for some whole numbers `p, t ≥ 0`; Lemma 9 gives the guarantee of each such strategy.
> Let `b` be a whole number and `c = n - 1/2`. Then, for every `n ≥ 2`,
> `n(n-1)V₁(n) ≥ (b/D)(c² - dist(c, Lℤ)²)`, with equality if
> `(b+2)(2n-1) ≥ bL²/2 + (b+2)²/(2b)`. For these `n` randomisation is worth
> `n(n-1)(V(n) - V₁(n)) = κ_b(r) - b/(4D) + (b/D) dist(c, Lℤ)² ≤ b(L²-1)/(4D)` to the first
> player, where `r = n mod L`, and this is the same for `r` and `1 - r`.

`KuhnLean/VonNeumann/FirstGuarantee.lean` proves every part except the symmetry `r ↔ 1 - r`, with
`dist(c, Lℤ)` written through a nearest multiple `s₀ L` and `κ_b(r)` written as
`n(n-1)V(n) - bn(n-1)/D`. Here:

* `e0 n b = dist(n - 1/2, Lℤ)`, with `isLeast_e0` showing that it is the least distance;
* `worthFormula b r = κ_b(r) - b/(4D) + (b/D) dist(r - 1/2, Lℤ)²`, the right-hand side of the
  theorem as a function of the remainder `r`, which depends only on `r mod L`
  (`worthFormula_mod`) and is the same for `r` and `1 - r` (`worthFormula_symm`, from
  Theorem 4(c), `Kappa.theorem4c`);
* `worth1_eq`, `worth1_symm`: the worth itself, `n(n-1)(V(n) - V₁(n))`, under the condition of
  equality, and its symmetry for two deck sizes `n, n'` with `n + n' ≡ 1 (mod L)`;
* `theorem6`: the theorem as one statement.

`n(n-1)V(n)` is `Closed.valueSum n b`, the least value of `U_n` on `[0, n]`; by Theorem 2
(`VonNeumann.theorem2`) it is what every equilibrium pays the first player (`payoff_eq_valueSum`).
`n(n-1)V₁(n)` is `VonNeumann.V1 n b`, the greatest guarantee of a pure strategy
(`VonNeumann.isGreatest_V1`). `κ_b(r)` is `Kappa.kappa b r` (Theorem 2 and Theorem 4 of the note;
it equals `Closed.kappaB b r` by `KappaBridge.kappa_eq_kappaB`).
-/

namespace KNGaps.VNFiniteWorth1

open VonNeumann Finset

/-! ### The distance from `c = n - 1/2` to `Lℤ` -/

/-- The whole number `s₀ = round(c/L)`, so that `s₀ L` is a multiple of `L` nearest to
`c = n - 1/2`. -/
noncomputable def sNear (n b : ℕ) : ℤ := round (((n : ℝ) - 1 / 2) / kappaPeriod b)

/-- `e₀ = dist(c, Lℤ)` with `c = n - 1/2` and `L = (b+1)(b+4)/gcd(b, 2)` (`isLeast_e0`). -/
noncomputable def e0 (n b : ℕ) : ℝ := |(n : ℝ) - 1 / 2 - (sNear n b : ℝ) * (kappaPeriod b : ℝ)|

lemma period_pos (b : ℕ) : (0 : ℝ) < kappaPeriod b := by
  exact_mod_cast Kappa.kappaPeriod_pos b

lemma abs_mul_period (b : ℕ) (x : ℝ) (s : ℤ) :
    |x - (s : ℝ) * kappaPeriod b| = kappaPeriod b * |x / kappaPeriod b - s| := by
  have hL := period_pos b
  rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
  congr 1
  field_simp

/-- `s₀ L` is within `L/2` of `c`. -/
lemma e0_le_half (n b : ℕ) :
    |(n : ℝ) - 1 / 2 - (sNear n b : ℝ) * kappaPeriod b| ≤ kappaPeriod b / 2 := by
  rw [abs_mul_period]
  have := abs_sub_round (((n : ℝ) - 1 / 2) / kappaPeriod b)
  have hL := period_pos b
  unfold sNear
  nlinarith

/-- `e₀` is `dist(c, Lℤ)`: the least of the numbers `|c - sL|`, `s ∈ ℤ`. -/
theorem isLeast_e0 (n b : ℕ) :
    IsLeast {x : ℝ | ∃ s : ℤ, x = |(n : ℝ) - 1 / 2 - s * kappaPeriod b|} (e0 n b) := by
  refine ⟨⟨sNear n b, rfl⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  unfold e0
  rw [abs_mul_period, abs_mul_period]
  exact mul_le_mul_of_nonneg_left (round_le _ s) (period_pos b).le

lemma e0_le (n b : ℕ) : e0 n b ≤ kappaPeriod b / 2 := e0_le_half n b

/-- The set `{|c - sL| : s ∈ ℤ}` does not change when `c` is replaced by `±c + kL`. -/
lemma dist_set_eq {c c' : ℝ} {L : ℝ} (h : (∃ k : ℤ, c' = c + k * L) ∨ ∃ k : ℤ, c' = k * L - c) :
    {x : ℝ | ∃ s : ℤ, x = |c' - s * L|} = {x : ℝ | ∃ s : ℤ, x = |c - s * L|} := by
  ext x
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · rintro ⟨s, rfl⟩; exact ⟨s - k, by push_cast; ring_nf⟩
    · rintro ⟨s, rfl⟩; exact ⟨s + k, by push_cast; ring_nf⟩
  · constructor
    · rintro ⟨s, rfl⟩
      exact ⟨k - s, by rw [← abs_neg]; push_cast; ring_nf⟩
    · rintro ⟨s, rfl⟩
      exact ⟨k - s, by rw [← abs_neg]; push_cast; ring_nf⟩

/-- `e₀` depends only on `n mod L`. -/
lemma e0_mod (n b : ℕ) : e0 (n % kappaPeriod b) b = e0 n b := by
  have h := dist_set_eq (c := ((n % kappaPeriod b : ℕ) : ℝ) - 1 / 2) (c' := (n : ℝ) - 1 / 2)
    (L := (kappaPeriod b : ℝ)) (Or.inl ⟨((n / kappaPeriod b : ℕ) : ℤ), by
      rw [Int.cast_natCast]
      have e' : ((n % kappaPeriod b : ℕ) : ℝ) + (kappaPeriod b : ℝ) * ((n / kappaPeriod b : ℕ) : ℝ) =
          (n : ℝ) := by exact_mod_cast Nat.mod_add_div n (kappaPeriod b)
      linarith⟩)
  have h1 := isLeast_e0 n b
  rw [h] at h1
  exact (isLeast_e0 (n % kappaPeriod b) b).unique h1

/-- `e₀` is the same at `n` and `n'` when `n + n' ≡ 1 (mod L)`: `n' - 1/2 ≡ -(n - 1/2)`. -/
lemma e0_symm {b n n' : ℕ} (h : (n + n') % kappaPeriod b = 1 % kappaPeriod b) :
    e0 n b = e0 n' b := by
  have hL := Kappa.kappaPeriod_ge_two b
  have h1 : (n + n') % kappaPeriod b = 1 := by rw [h, Nat.mod_eq_of_lt (by omega)]
  have e := Nat.mod_add_div (n + n') (kappaPeriod b)
  rw [h1] at e
  have hs := dist_set_eq (c := (n : ℝ) - 1 / 2) (c' := (n' : ℝ) - 1 / 2)
    (L := (kappaPeriod b : ℝ)) (Or.inr ⟨(((n + n') / kappaPeriod b : ℕ) : ℤ), by
      rw [Int.cast_natCast]
      have e' : (1 : ℝ) + (kappaPeriod b : ℝ) * (((n + n') / kappaPeriod b : ℕ) : ℝ) =
          ((n + n' : ℕ) : ℝ) := by exact_mod_cast e
      push_cast at e'
      linarith⟩)
  have h2 := isLeast_e0 n' b
  rw [hs] at h2
  exact (isLeast_e0 n b).unique h2

/-! ### The formula of Theorem 6 as a function of `r = n mod L` -/

/-- `κ_b(r) - b/(4D) + (b/D) dist(r - 1/2, Lℤ)²` with `D = (b+1)(b+4)`: the worth of
randomisation to the first player at the deck sizes `n ≡ r (mod L)` of Theorem 6. -/
noncomputable def worthFormula (b r : ℕ) : ℝ :=
  Kappa.kappa b r - (b : ℝ) / (4 * ((b + 1) * (b + 4))) +
    (b : ℝ) / ((b + 1) * (b + 4)) * e0 r b ^ 2

/-- The formula depends only on `r mod L`. -/
theorem worthFormula_mod (b r : ℕ) : worthFormula b (r % kappaPeriod b) = worthFormula b r := by
  unfold worthFormula; rw [Kappa.kappa_mod, e0_mod]

/-- **Theorem 6, the symmetry** (`thm:worth1`, last clause): the formula is the same for `r` and
`1 - r`, the indices taken modulo `L`. -/
theorem worthFormula_symm {b : ℕ} (hb : 1 ≤ b) {r r' : ℕ}
    (h : (r + r') % kappaPeriod b = 1 % kappaPeriod b) : worthFormula b r = worthFormula b r' := by
  unfold worthFormula; rw [Kappa.theorem4c hb h, e0_symm h]

/-- The formula is at most `b(L² - 1)/(4D)` for every `r`. -/
theorem worthFormula_le {b : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    worthFormula b r ≤ (b : ℝ) * ((kappaPeriod b : ℝ) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : (0 : ℝ) < ((b : ℝ) + 1) * (b + 4) := by positivity
  set n := r % kappaPeriod b + kappaPeriod b
  have hn : 1 ≤ n := by have := Kappa.kappaPeriod_pos b; omega
  have hk : Kappa.kappa (K := ℝ) b n = Kappa.kappa b r := by
    unfold n; rw [← Kappa.kappa_mod (b := b) (r := r % kappaPeriod b + kappaPeriod b),
      Nat.add_mod_right, Nat.mod_mod, Kappa.kappa_mod]
  -- `κ_b ≤ 0`
  have hk0 : Kappa.kappa (K := ℝ) b r ≤ 0 := by
    obtain ⟨C, hC, hU⟩ := Un_le_mainTerm (K := ℝ) (b := b) hn
    have h1 := (Kappa.isLeast_minU (K := ℝ) hb' hn).2 ⟨C, hC, rfl⟩
    have h2 := Kappa.minU_eq_kappa (K := ℝ) hb hn
    rw [← hk]; linarith
  have he := e0_le r b
  have he0 : 0 ≤ e0 r b := abs_nonneg _
  have hsq : e0 r b ^ 2 ≤ (kappaPeriod b : ℝ) ^ 2 / 4 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ b / ((b + 1) * (b + 4)) by positivity)
  have e2 : (b : ℝ) / ((b + 1) * (b + 4)) * ((kappaPeriod b : ℝ) ^ 2 / 4) -
      b / (4 * ((b + 1) * (b + 4))) =
      b * ((kappaPeriod b : ℝ) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))) := by
    field_simp
  unfold worthFormula
  linarith

/-! ### The value and the first player's best pure guarantee -/

/-- By Theorem 2, every equilibrium pays the first player `Closed.valueSum n b = n(n-1)V(n)`, the
least value of `U_n` on `[0, n]`. -/
theorem payoff_eq_valueSum {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) {β γ : ℕ → ℝ}
    (h : IsEquilibrium n b β γ) : payoff n b β γ = Closed.valueSum n b := by
  obtain ⟨C₀, -, hmin, -, hval, -⟩ := theorem2 hb hn
  rw [hval β γ h]
  exact hmin.unique (Closed.isLeast_valueSum hb n)

/-- `Λ_n = (b/D)(c² - dist(c, Lℤ)²)` with `c = n - 1/2`. -/
noncomputable def lamN (n b : ℕ) : ℝ :=
  (b : ℝ) / ((b + 1) * (b + 4)) * (((n : ℝ) - 1 / 2) ^ 2 - e0 n b ^ 2)

lemma lamN_eq (n b : ℕ) : lamN n b = lam n b (sNear n b) := by
  unfold lamN lam e0; rw [sq_abs]

/-- The condition for equality in Theorem 6: `(b+2)(2n-1) ≥ bL²/2 + (b+2)²/(2b)`. -/
def EqCond (n b : ℕ) : Prop :=
  (b : ℝ) * (kappaPeriod b : ℝ) ^ 2 / 2 + ((b : ℝ) + 2) ^ 2 / (2 * b) ≤ ((b : ℝ) + 2) * (2 * n - 1)

/-- Theorem 6, lower bound: `n(n-1)V₁(n) ≥ Λ_n` for every `n ≥ 1`. -/
theorem lamN_le_V1 {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) : lamN n b ≤ V1 n (b : ℝ) := by
  rw [lamN_eq]; exact theorem6_lower hb hn _

/-- Theorem 6, equality: `n(n-1)V₁(n) = Λ_n` under the condition. -/
theorem V1_eq_lamN {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) (hc : EqCond n b) :
    V1 n (b : ℝ) = lamN n b := by
  rw [lamN_eq]; exact theorem6_eq hb hn (e0_le_half n b) hc

/-- `n(n-1)V(n) - bn(n-1)/D = κ_b(n mod L)` (Theorem 2), in the form used here. -/
lemma valueSum_sub_mainTerm {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Closed.valueSum n (b : ℝ) - mainTerm n (b : ℝ) = Kappa.kappa b (n % kappaPeriod b) := by
  rw [Closed.valueSum_eq_kappa hb n, KappaBridge.kappa_eq_kappaB hb]; ring

/-- **Theorem 6, the worth**: under the condition of equality, randomisation is worth
`n(n-1)(V(n) - V₁(n)) = κ_b(r) - b/(4D) + (b/D) dist(c, Lℤ)²` to the first player, with
`r = n mod L`, and this is at most `b(L² - 1)/(4D)`. -/
theorem worth1_eq {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) (hc : EqCond n b) :
    Closed.valueSum n (b : ℝ) - V1 n (b : ℝ) = worthFormula b (n % kappaPeriod b) ∧
      Closed.valueSum n (b : ℝ) - V1 n (b : ℝ) ≤
        (b : ℝ) * ((kappaPeriod b : ℝ) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h := theorem6_worth (K := ℝ) hb hn (e0_le_half n b) hc (Closed.isLeast_valueSum hb' n)
  refine ⟨?_, h.2⟩
  rw [h.1, valueSum_sub_mainTerm hb, worthFormula, e0_mod, e0, sq_abs]

/-- **Theorem 6, the symmetry, for the worth itself**: if `n + n' ≡ 1 (mod L)` and both deck
sizes satisfy the condition of equality, randomisation is worth the same to the first player
with `n` and with `n'` cards. -/
theorem worth1_symm {b : ℕ} (hb : 1 ≤ b) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hc : EqCond n b) (hc' : EqCond n' b) (h : (n + n') % kappaPeriod b = 1 % kappaPeriod b) :
    Closed.valueSum n (b : ℝ) - V1 n (b : ℝ) = Closed.valueSum n' (b : ℝ) - V1 n' (b : ℝ) := by
  rw [(worth1_eq hb hn hc).1, (worth1_eq hb hn' hc').1, worthFormula_mod, worthFormula_mod]
  exact worthFormula_symm hb h

/-- The same, with the value read off any equilibria of the two games (Theorem 2). -/
theorem worth1_symm_eq {b : ℕ} (hb : 1 ≤ b) {n n' : ℕ} (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hc : EqCond n b) (hc' : EqCond n' b) (h : (n + n') % kappaPeriod b = 1 % kappaPeriod b)
    {β γ β' γ' : ℕ → ℝ} (he : IsEquilibrium n (b : ℝ) β γ)
    (he' : IsEquilibrium n' (b : ℝ) β' γ') :
    payoff n (b : ℝ) β γ - V1 n (b : ℝ) = payoff n' (b : ℝ) β' γ' - V1 n' (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [payoff_eq_valueSum hb' hn he, payoff_eq_valueSum hb' hn' he']
  exact worth1_symm hb (by omega) (by omega) hc hc' h

/-! ### Theorem 6 as one statement -/

/-- **Theorem 6** (`thm:worth1`), as stated in the note.

* For every real `b > 0` and every `n ≥ 2`: some two-block strategy `(p, t)` (bet with the cards
  `1, …, p` and `n-t+1, …, n`) guarantees `n(n-1)V₁(n)` (it is the least payoff of that strategy
  against the second player's strategies, and `V1` is the greatest such guarantee of a pure
  strategy, `isGreatest_V1`), and the guarantee of every two-block strategy is the formula
  `blockGuarantee` of Lemma 9.
* For a whole-number bet `b ≥ 1` and every `n ≥ 2`: `n(n-1)V₁(n) ≥ Λ_n`, with equality under the
  condition `(b+2)(2n-1) ≥ bL²/2 + (b+2)²/(2b)`; for these `n` randomisation is worth
  `n(n-1)(V(n) - V₁(n)) = κ_b(r) - b/(4D) + (b/D) dist(c, Lℤ)² ≤ b(L²-1)/(4D)`, `r = n mod L`,
  where `n(n-1)V(n)` is what every equilibrium pays the first player.
* This worth is the same for `r` and `1 - r`. -/
theorem theorem6 :
    (∀ b : ℝ, 0 < b → ∀ n : ℕ, 2 ≤ n →
      (∃ p t : ℕ, p + t ≤ n ∧ IsLeast (payoffs n b (block n p t)) (V1 n b)) ∧
      IsGreatest {v | ∃ β, IsPure n β ∧ IsLeast (payoffs n b β) v} (V1 n b) ∧
      ∀ p t : ℕ, p + t ≤ n → IsLeast (payoffs n b (block n p t)) (blockGuarantee n b p t)) ∧
    (∀ b : ℕ, 1 ≤ b → ∀ n : ℕ, 2 ≤ n →
      lamN n b ≤ V1 n (b : ℝ) ∧
      (EqCond n b →
        V1 n (b : ℝ) = lamN n b ∧
        (∀ β γ : ℕ → ℝ, IsEquilibrium n (b : ℝ) β γ →
          payoff n (b : ℝ) β γ - V1 n (b : ℝ) = worthFormula b (n % kappaPeriod b)) ∧
        worthFormula b (n % kappaPeriod b) ≤
          (b : ℝ) * ((kappaPeriod b : ℝ) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))))) ∧
    (∀ b : ℕ, 1 ≤ b → ∀ r r' : ℕ, (r + r') % kappaPeriod b = 1 % kappaPeriod b →
      worthFormula b r = worthFormula b r') := by
  refine ⟨fun b hb n _ => ⟨?_, isGreatest_V1 hb, fun p t hpt => ?_⟩,
    fun b hb n hn => ⟨lamN_le_V1 hb (by omega), fun hc => ⟨V1_eq_lamN hb (by omega) hc,
      fun β γ he => ?_, ?_⟩⟩, fun b hb r r' h => worthFormula_symm hb h⟩
  · obtain ⟨p, t, hpt, h, -⟩ := theorem6_blocks (n := n) hb
    exact ⟨p, t, hpt, h⟩
  · rw [← guarantee_block_eq hb hpt]; exact isLeast_guarantee hb block_isPure
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [payoff_eq_valueSum hb' hn he]
    exact (worth1_eq hb (by omega) hc).1
  · rw [← (worth1_eq hb (by omega) hc).1]; exact (worth1_eq hb (by omega) hc).2

end KNGaps.VNFiniteWorth1
