import KuhnLean.VonNeumann.FirstBridge
import KuhnLean.VonNeumann.KappaBridge
import KuhnLean.VonNeumann.Theorem1b

/-!
# Finite von Neumann poker: Lemmas 10 and 11, `κ_b(0) = κ_b(1) = 0`, Theorem 9(b), (c)

The note is `poker_notes/1_von_neumann_poker/main.tex`. This file adds, on top of
`KuhnLean/VonNeumann/`, the statements that are there only in part:

* `lemma10` (`lem:line`): for `P = P_n + (τ/D)w` on `ℓ_n` and a lattice point `z`,
  `D(q(P - z) - q(P - P_n)) = b(c - m)² + σ² - 2τσ`, for every `τ` (the development has `τ = 0`,
  `Kappa.qf_Pn_sub`);
* `lemma11`, `lemma11_iff_p`, `lemma11_hence` (`lem:sigmapos`): the strategy `(p, t_p)`, its
  guarantee `(b/D)x_p(2c - x_p - η_p)`, the bound for every `(p, t)` with `σ > 0`, and the
  criterion against `Λ_n` (rational bets);
* `kappa_zero_one`, `theorem2_kappa` (`thm:value`): `κ_b(0) = κ_b(1) = 0` and
  `n(n-1)V(n) = bn(n-1)/D + κ_b(n mod L)` as the payoff of every equilibrium;
* `theorem9b_V1`, `theorem9c_whole`, `theorem9c_rat` (`thm:first1` (b), (c)): part (b) for `V₁`
  itself, and part (c) without the closed form of Theorem 7 as a hypothesis;
* `theorem2_full`, `lemma11_full`, `theorem9`: each of Theorem 2, Lemma 11 and Theorem 9 as one
  statement.
-/

namespace KNGaps.VNFiniteLine

open Finset VonNeumann

section line

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The point `P = P_n + (τ/D) w` of `ℓ_n`, with `w = (-(b+2), 1)`. -/
def linePt (n : ℕ) (b τ : K) : K × K :=
  ((Kappa.Pn n b).1 - τ / Kappa.Dq b * (b + 2), (Kappa.Pn n b).2 + τ / Kappa.Dq b)

lemma linePt_mem {b : K} (hb : 0 ≤ b) (n : ℕ) (τ : K) : linePt n b τ ∈ Kappa.lineSet n b := by
  have hD := (Kappa.Dq_pos hb).ne'
  change (linePt n b τ).1 + (b + 2) * (linePt n b τ).2 = (n : K) - 1 / 2
  unfold linePt Kappa.Pn
  field_simp
  unfold Kappa.Dq
  ring

/-- **Lemma 10**: for the point `P = P_n + (τ/D) w` of `ℓ_n` and every lattice point
`z = (p, t)`, with `c = n - 1/2`, `m = p + (b+2)t` and `σ = bt - (b+2)p`,
`D (q(P - z) - q(P - P_n)) = b(c - m)² + σ² - 2τσ`. -/
theorem lemma10 {b : K} (hb : 0 ≤ b) (n : ℕ) (τ : K) (p t : ℤ) :
    linePt n b τ ∈ Kappa.lineSet n b ∧
      Kappa.Dq b * (Kappa.qf b ((linePt n b τ).1 - p) ((linePt n b τ).2 - t) -
          Kappa.qf b ((linePt n b τ).1 - (Kappa.Pn n b).1) ((linePt n b τ).2 - (Kappa.Pn n b).2)) =
        b * ((n : K) - 1 / 2 - (p + (b + 2) * t)) ^ 2 + (b * t - (b + 2) * p) ^ 2 -
          2 * τ * (b * t - (b + 2) * p) := by
  refine ⟨linePt_mem hb n τ, ?_⟩
  have hD := (Kappa.Dq_pos hb).ne'
  unfold linePt Kappa.qf Kappa.Pn
  field_simp
  unfold Kappa.Dq
  ring

end line

section sigmapos

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- `t_p = ⌊(b+2)p/b⌋ + 1`. -/
noncomputable def tP (b : K) (p : ℕ) : ℕ := ⌊(b + 2) * p / b⌋₊ + 1

/-- `σ_p = b t_p - (b+2)p`. -/
noncomputable def sigP (b : K) (p : ℕ) : K := b * tP b p - (b + 2) * p

/-- `x_p = pD/b`. -/
def xP (b : K) (p : ℕ) : K := p * ((b + 1) * (b + 4)) / b

/-- `η_p = (b+2)σ_p/b`. -/
noncomputable def etaP (b : K) (p : ℕ) : K := (b + 2) * sigP b p / b

lemma sigP_bounds {b : K} (hb : 0 < b) (p : ℕ) : 0 < sigP b p ∧ sigP b p ≤ b := by
  have hx : 0 ≤ (b + 2) * p / b := by positivity
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((b + 2) * p / b)
  have e : (b + 2) * p = b * ((b + 2) * p / b) := by field_simp
  unfold sigP tP
  push_cast
  constructor
  · linarith [mul_pos hb (sub_pos.2 h2)]
  · linarith [mul_nonneg hb.le (sub_nonneg.2 h1)]

lemma tP_le {b : K} (hb : 0 < b) {p t : ℕ} (hσ : 0 < b * t - (b + 2) * p) : tP b p ≤ t := by
  unfold tP
  have hx : 0 ≤ (b + 2) * p / b := by positivity
  have : (b + 2) * p / b < t := by rw [div_lt_iff₀ hb]; linarith
  have := (Nat.floor_lt hx).2 this
  omega

lemma guarantee_formula {b : K} (hb : 0 < b) (n p : ℕ) :
    (p : K) * (2 * n - 1 - p) - (b + 2) * p * tP b p =
      b / ((b + 1) * (b + 4)) * xP b p * (2 * ((n : K) - 1 / 2) - xP b p - etaP b p) := by
  have hb0 := hb.ne'
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  unfold xP etaP sigP
  field_simp
  ring

/-- **Lemma 11**: let `t_p = ⌊(b+2)p/b⌋ + 1`, `σ_p = bt_p - (b+2)p`, `x_p = pD/b` and
`η_p = (b+2)σ_p/b`. Then `σ_p ∈ (0, b]`; if `p + t_p ≤ n`, the two-block strategy `(p, t_p)`
guarantees `(b/D)x_p(2c - x_p - η_p)` (`c = n - 1/2`); and every two-block strategy `(p, t)`
with `σ > 0` guarantees at most this. (`guarantee n b β` is the least payoff of `β` against all
strategies of the second player, `isLeast_guarantee`.) The note assumes `p ≥ 1`; this is not
needed. -/
theorem lemma11 {b : K} (hb : 0 < b) {n : ℕ} (p : ℕ) :
    (0 < sigP b p ∧ sigP b p ≤ b) ∧
    (p + tP b p ≤ n → guarantee n b (block n p (tP b p)) =
      b / ((b + 1) * (b + 4)) * xP b p * (2 * ((n : K) - 1 / 2) - xP b p - etaP b p)) ∧
    (∀ t : ℕ, p + t ≤ n → 0 < b * t - (b + 2) * p →
      guarantee n b (block n p t) ≤
        b / ((b + 1) * (b + 4)) * xP b p * (2 * ((n : K) - 1 / 2) - xP b p - etaP b p)) := by
  refine ⟨sigP_bounds hb p, fun hpt => ?_, fun t hpt hσ => ?_⟩
  · rw [guarantee_block_eq hb hpt, FirstBridge.blockGuarantee_eq,
      FirstPure.guarantee_eq_of_sigma_le hb.le (sigP_bounds hb p).1.le (sigP_bounds hb p).2,
      guarantee_formula hb]
  · rw [guarantee_block_eq hb hpt, FirstBridge.blockGuarantee_eq, ← guarantee_formula hb]
    have h1 := FirstPure.guarantee_le_of_sigma_nonneg (n := n) hσ.le
    have h2 : (tP b p : K) ≤ t := by exact_mod_cast tP_le hb hσ
    have h3 : (0 : K) ≤ p := Nat.cast_nonneg p
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : K) ≤ b + 2) h3) (sub_nonneg.2 h2)]

end sigmapos

section rational

open FirstPure

lemma lambdaRat_nonneg {b : ℚ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ lambdaRat n b := by
  have h1 := ratE0_le_c hb hn
  have h0 : 0 ≤ ratE0 n b := abs_nonneg _
  unfold lambdaRat
  apply div_nonneg _ (by positivity)
  apply mul_nonneg hb.le
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 (h0.trans h1))]

/-- `Λ_n < (b/D)x(2c - x - η)` if and only if `(c - x)² + ηx < e₀²`. -/
lemma lambdaRat_lt_iff {b : ℚ} (hb : 0 < b) (n : ℕ) (x η : ℚ) :
    lambdaRat n b < b / ((b + 1) * (b + 4)) * x * (2 * ((n : ℚ) - 1 / 2) - x - η) ↔
      ((2 * n - 1) / 2 - x) ^ 2 + η * x < ratE0 n b ^ 2 := by
  have hpos : 0 < b / ((b + 1) * (b + 4)) := by positivity
  have hD : (b + 1) * (b + 4) ≠ 0 := by positivity
  have e : b / ((b + 1) * (b + 4)) * x * (2 * ((n : ℚ) - 1 / 2) - x - η) - lambdaRat n b =
      b / ((b + 1) * (b + 4)) * (ratE0 n b ^ 2 - (((2 * n - 1) / 2 - x) ^ 2 + η * x)) := by
    unfold lambdaRat; field_simp; ring
  constructor
  · intro h
    have : 0 < b / ((b + 1) * (b + 4)) * (ratE0 n b ^ 2 - (((2 * n - 1) / 2 - x) ^ 2 + η * x)) := by
      rw [← e]; linarith
    have := (mul_pos_iff_of_pos_left hpos).1 this
    linarith
  · intro h
    have : 0 < b / ((b + 1) * (b + 4)) * (ratE0 n b ^ 2 - (((2 * n - 1) / 2 - x) ^ 2 + η * x)) :=
      mul_pos hpos (by linarith)
    rw [← e] at this
    linarith

/-- **Lemma 11**, last sentence, for one `p` (rational bet `b > 0`): some two-block strategy
`(p, t)` with `σ > 0` guarantees more than `Λ_n` if and only if `p + t_p ≤ n` and
`(c - x_p)² + η_p x_p < e₀²`. -/
theorem lemma11_iff_p {b : ℚ} (hb : 0 < b) {n : ℕ} (p : ℕ) :
    (∃ t : ℕ, p + t ≤ n ∧ 0 < b * t - (b + 2) * p ∧ lambdaRat n b < guarantee n b (block n p t)) ↔
      p + tP b p ≤ n ∧ ((2 * n - 1) / 2 - xP b p) ^ 2 + etaP b p * xP b p < ratE0 n b ^ 2 := by
  constructor
  · rintro ⟨t, hpt, hσ, hlt⟩
    have htp := tP_le hb hσ
    refine ⟨by omega, ?_⟩
    have hle := (lemma11 hb p).2.2 t hpt hσ
    exact (lambdaRat_lt_iff hb n _ _).1 (lt_of_lt_of_le hlt hle)
  · rintro ⟨hpt, h⟩
    refine ⟨tP b p, hpt, (sigP_bounds hb p).1, ?_⟩
    rw [(lemma11 hb p).2.1 hpt]
    exact (lambdaRat_lt_iff hb n _ _).2 h

/-- **Lemma 11**, last sentence (rational bet `b > 0`, `n ≥ 1`): a two-block strategy with
`σ > 0` guarantees more than `Λ_n` if and only if `(c - x_p)² + η_p x_p < e₀²` for some `p ≥ 1`
with `p + t_p ≤ n`. -/
theorem lemma11_hence {b : ℚ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    (∃ p t : ℕ, p + t ≤ n ∧ 0 < b * t - (b + 2) * p ∧
        lambdaRat n b < guarantee n b (block n p t)) ↔
      ∃ p : ℕ, 1 ≤ p ∧ p + tP b p ≤ n ∧
        ((2 * n - 1) / 2 - xP b p) ^ 2 + etaP b p * xP b p < ratE0 n b ^ 2 := by
  constructor
  · rintro ⟨p, t, hpt, hσ, hlt⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exfalso
      have h1 := guarantee_le_of_sigma_nonneg (n := n) hσ.le
      rw [guarantee_block_eq hb hpt, FirstBridge.blockGuarantee_eq] at hlt
      have hΛ := lambdaRat_nonneg hb hn
      push_cast at h1
      linarith
    · exact ⟨p, hp, (lemma11_iff_p hb p).1 ⟨t, hpt, hσ, hlt⟩⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨t, ht⟩ := (lemma11_iff_p hb p).2 h
    exact ⟨p, t, ht⟩

end rational

section kappa

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- **Theorem 2**, last statement: `κ_b(0) = κ_b(1) = 0` for every whole bet `b ≥ 1`. -/
theorem kappa_zero_one {b : ℕ} (hb : 1 ≤ b) :
    Kappa.kappa (K := K) b 0 = 0 ∧ Kappa.kappa (K := K) b 1 = 0 := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hL := Kappa.kappaPeriod_ge_two b
  obtain ⟨h0, h1⟩ := corollary1 (K := K) hb 1
  rw [one_mul] at h0 h1
  constructor
  · unfold Kappa.kappa
    rw [Nat.zero_mod, zero_add, (Kappa.isLeast_minU hb' (by omega)).unique h0, sub_self]
  · unfold Kappa.kappa
    rw [show 1 % kappaPeriod b + kappaPeriod b = kappaPeriod b + 1 by
      rw [Nat.mod_eq_of_lt (by omega)]; omega,
      (Kappa.isLeast_minU hb' (by omega)).unique h1, sub_self]

end kappa

/-- **Theorem 2**, second part, with the value as the payoff of the equilibria: for a whole bet
`b ≥ 1` and every `n ≥ 2` (the note: every `n > 2 + b/2`), the game has an equilibrium, every
equilibrium pays the first player `b n(n-1)/((b+1)(b+4)) + κ_b(n mod L)` summed over the deals,
and `κ_b(0) = κ_b(1) = 0`. -/
theorem theorem2_kappa {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    (∃ β γ, IsEquilibrium n (b : ℝ) β γ) ∧
    (∀ β γ, IsEquilibrium n (b : ℝ) β γ →
      payoff n (b : ℝ) β γ = mainTerm n (b : ℝ) + Kappa.kappa b (n % kappaPeriod b)) ∧
    Kappa.kappa (K := ℝ) b 0 = 0 ∧ Kappa.kappa (K := ℝ) b 1 = 0 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨C₀, -, hmin, hex, hval, -⟩ := theorem2 hb' hn
  refine ⟨hex, fun β γ h => ?_, kappa_zero_one hb⟩
  rw [hval β γ h, hmin.unique (Kappa.isLeast_minU hb' (by omega)),
    Kappa.minU_eq_kappa hb (by omega), Kappa.kappa_mod]

section theorem9

open FirstPure

/-- **Theorem 9(b)** for `V₁` itself: for a rational bet `b = u/v > 0` (lowest terms),
`n(n-1)V₁(n) ≥ Λ_n` for every `n ≥ 1`, with equality for
`n ≥ max(v(L² + (b+2)(b+4))/(4(b+2)), bvL²/(4(b+2)) + (b+2)/(4bv) + 1/2)`. Here `V1 n b` is the
greatest guarantee of a pure strategy (`isGreatest_V1`). -/
theorem theorem9b_V1 {b : ℚ} (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    lambdaRat n b ≤ V1 n b ∧
      ((b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n ∧
        b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n →
        V1 n b = lambdaRat n b) := by
  rw [FirstBridge.V1_eq_bestTwoBlock hb]
  exact theorem9b hb hn

/-- **Theorem 9(c)**, whole bet `b ≥ 1`, for every `n ≥ n*(b)`: with `M_n` the least of the
numbers `h_t` and `v_p`, the least value of `U_n` on `[0, n]` (`n(n-1)V(n)`, Theorem 2) is
`(bc² - M_n)/D`, and randomisation is worth `n(n-1)(V - V₁) = (be₀² - M_n)/D` to the first
player, where `e₀ = dist(c, Lℤ) = twiceE0/2`. -/
theorem theorem9c_whole {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (hn : nStar b ≤ n) :
    ∃ M : ℚ, IsLeast (Closed.closedSet n (b : ℚ)) M ∧
      IsLeast (Un n (b : ℚ) '' Set.Icc 0 n)
        ((b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) ∧
      (b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) - V1 n (b : ℚ) =
        (b * ((twiceE0 n b : ℚ) / 2) ^ 2 - M) / ((b + 1) * (b + 4)) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hn1 : 1 ≤ n := le_trans (by have := two_le_nStar b; omega) hn
  have hμ := Kappa.theorem4a (K := ℚ) hb hn1 (r := n) rfl
  have hM := Kappa.isLeast_Mn hb' hn1 hμ
  set M := -Kappa.Dq (b : ℚ) * (Kappa.kappa b n - (b : ℚ) / (4 * Kappa.Dq (b : ℚ))) with hMdef
  have hk := Kappa.kappa_eq_Mn (K := ℚ) hb hn1 (r := n) rfl hM
  have hmin := Kappa.isLeast_minU hb' hn1
  rw [Kappa.minU_eq_kappa hb hn1, hk] at hmin
  have hD : (0 : ℚ) < (b + 1) * (b + 4) := by positivity
  have e1 : mainTerm n (b : ℚ) + ((b : ℚ) / 4 - M) / Kappa.Dq (b : ℚ) =
      (b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) := by
    unfold mainTerm Kappa.Dq; field_simp; ring
  rw [e1] at hmin
  refine ⟨M, by rw [← KappaBridge.closedSet_eq]; exact hM, hmin, ?_⟩
  rw [(FirstBridge.theorem9a hb).1 n hn, lambdaN_eq hn1]
  field_simp
  ring

/-- **Theorem 9(c)**, rational bet `b > 0`, for every `n` beyond both bounds of Theorem 9(b)
(they imply `n > 2 + b/2`): the least value of `U_n` on `[0, n]` is `(bc² - M_n)/D`, and
randomisation is worth `n(n-1)(V - V₁) = (be₀² - M_n)/D` to the first player. -/
theorem theorem9c_rat {b : ℚ} (hb : 0 < b) {n : ℕ}
    (h1 : (b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n)
    (h2 : b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n) :
    ∃ M : ℚ, IsLeast (Closed.closedSet n b) M ∧
      IsLeast (Un n b '' Set.Icc 0 n) ((b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) ∧
      (b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) - V1 n b =
        (b * ratE0 n b ^ 2 - M) / ((b + 1) * (b + 4)) := by
  have hL : b + 3 ≤ ratPeriod b := by
    have hp' : (1 : ℚ) ≤ ratP₁ b := by exact_mod_cast VonNeumann.one_le_ratP₁ hb
    have ht' : (1 : ℚ) ≤ ratT₁ b := by exact_mod_cast VonNeumann.one_le_ratT₁ hb
    unfold ratPeriod; nlinarith
  have hden : (1 : ℚ) ≤ b.den := by exact_mod_cast b.den_pos
  have hsmall : 2 + b / 2 < (n : ℚ) := by
    have hb2 : 0 < 4 * (b + 2) := by positivity
    rw [div_le_iff₀ hb2] at h1
    have hX : (b + 3) ^ 2 + (b + 2) * (b + 4) ≤ ratPeriod b ^ 2 + (b + 2) * (b + 4) := by
      nlinarith
    have hX0 : 0 ≤ ratPeriod b ^ 2 + (b + 2) * (b + 4) := by positivity
    have := le_mul_of_one_le_left hX0 hden
    nlinarith
  have hn : 1 ≤ n := by
    have : (1 : ℚ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨M, hM, hmin⟩ := Closed.closed_formula hb hsmall
  refine ⟨M, hM, hmin, ?_⟩
  rw [(theorem9b_V1 hb hn).2 ⟨h1, h2⟩]
  unfold lambdaRat
  field_simp
  ring

end theorem9

section combined

open FirstPure

/-- **Theorem 2** (`thm:value`), as one statement, over `ℝ`. For every real `b > 0` and every
`n ≥ 2`: `U_n` has a least value on `[0, n]`, attained at a break point `C₀` (`0`, `n`, or a point
where the slope of `U_n` changes, `IsBreak`); the game has an equilibrium, and every equilibrium
pays the first player `U_n(C₀)` summed over the deals, so that `n(n-1)V(n) = min U_n`; and at
every minimiser `C = k + θ` the strategy `γ_C` is an optimal strategy of the second player (it is
part of an equilibrium). For a whole-number bet `b ≥ 1` and every `n ≥ 2` (the note:
`n > 2 + b/2`), every equilibrium pays `bn(n-1)/((b+1)(b+4)) + κ_b(n mod L)`, and
`κ_b(0) = κ_b(1) = 0`. -/
theorem theorem2_full :
    (∀ b : ℝ, 0 < b → ∀ n : ℕ, 2 ≤ n →
      ∃ C₀ : ℝ, IsBreak n b C₀ ∧ IsLeast (Un n b '' Set.Icc 0 n) (Un n b C₀) ∧
        (∃ β γ, IsEquilibrium n b β γ) ∧
        (∀ β γ, IsEquilibrium n b β γ → payoff n b β γ = Un n b C₀) ∧
        ∀ k : ℕ, ∀ θ : ℝ, k < n → 0 ≤ θ → θ ≤ 1 → Un n b (k + θ) = Un n b C₀ →
          ∃ β, IsEquilibrium n b β (gammaC n k θ)) ∧
    (∀ b : ℕ, 1 ≤ b →
      (∀ n : ℕ, 2 ≤ n → ∀ β γ : ℕ → ℝ, IsEquilibrium n (b : ℝ) β γ →
        payoff n (b : ℝ) β γ = mainTerm n (b : ℝ) + Kappa.kappa b (n % kappaPeriod b)) ∧
      Kappa.kappa (K := ℝ) b 0 = 0 ∧ Kappa.kappa (K := ℝ) b 1 = 0) :=
  ⟨fun _ hb _ hn => theorem2 hb hn,
    fun _ hb => ⟨fun _ hn => (theorem2_kappa hb hn).2.1, kappa_zero_one hb⟩⟩

/-- **Lemma 11** (`lem:sigmapos`), as one statement. For every real `b > 0` and every `p` (the
note: `p ≥ 1`, which is not needed), with `t_p = ⌊(b+2)p/b⌋ + 1`, `σ_p = bt_p - (b+2)p`,
`x_p = pD/b` and `η_p = (b+2)σ_p/b`: `σ_p ∈ (0, b]`; if `p + t_p ≤ n`, the two-block strategy
`(p, t_p)` guarantees `(b/D)x_p(2c - x_p - η_p)`; and every two-block strategy `(p, t)` with
`σ > 0` guarantees at most this. Hence, for a rational bet `b > 0` (for which `L`, `Λ_n` and
`e₀ = dist(c, Lℤ)` are defined) and `n ≥ 1`, such a strategy guarantees more than `Λ_n` if and
only if `(c - x_p)² + η_p x_p < e₀²` for some `p ≥ 1` with `p + t_p ≤ n`. -/
theorem lemma11_full :
    (∀ b : ℝ, 0 < b → ∀ n p : ℕ,
      (0 < sigP b p ∧ sigP b p ≤ b) ∧
      (p + tP b p ≤ n → guarantee n b (block n p (tP b p)) =
        b / ((b + 1) * (b + 4)) * xP b p * (2 * ((n : ℝ) - 1 / 2) - xP b p - etaP b p)) ∧
      (∀ t : ℕ, p + t ≤ n → 0 < b * t - (b + 2) * p →
        guarantee n b (block n p t) ≤
          b / ((b + 1) * (b + 4)) * xP b p * (2 * ((n : ℝ) - 1 / 2) - xP b p - etaP b p))) ∧
    (∀ b : ℚ, 0 < b → ∀ n : ℕ, 1 ≤ n →
      ((∃ p t : ℕ, p + t ≤ n ∧ 0 < b * t - (b + 2) * p ∧
          lambdaRat n b < guarantee n b (block n p t)) ↔
        ∃ p : ℕ, 1 ≤ p ∧ p + tP b p ≤ n ∧
          ((2 * n - 1) / 2 - xP b p) ^ 2 + etaP b p * xP b p < ratE0 n b ^ 2)) :=
  ⟨fun _ hb _ p => lemma11 hb p, fun _ hb _ hn => lemma11_hence hb hn⟩

/-- **Theorem 9** (`thm:first1`), as one statement. (a) For a whole-number bet `b ≥ 1`,
`n(n-1)V₁(n) = Λ_n` for every `n ≥ n*(b)`, and not for `n = n*(b) - 1` when `n*(b) > 2`; here
`n*(1) = n*(2) = 2`, `n*(3) = 99`, `n*(4) = 14`, `4n*(b) = b³ + 4b² - 4` for even `b ≥ 6`, and for
odd `b ≥ 5`, `n*(b) = (⌊b(b+3)/4⌋ - 3/2)(b+1)(b+4) + 2`, that is
`(b+1)(b+4)(b² + 3b - 6)/4 + 2` if `b ≡ 1` and `(b+1)(b+4)(b² + 3b - 8)/4 + 2` if `b ≡ 3`
(mod 4). (b) For a rational bet `b = u/v > 0` in lowest terms, `n(n-1)V₁(n) ≥ Λ_n` for every
`n ≥ 1`, with equality for every
`n ≥ max(v(L² + (b+2)(b+4))/(4(b+2)), bvL²/(4(b+2)) + (b+2)/(4bv) + 1/2)`. (c) For these `n`
(`n ≥ n*(b)` for a whole-number bet, beyond both bounds of (b) for a rational one), with `M_n`
the least of the numbers `h_t` and `v_p`, `n(n-1)V(n)` (the least value of `U_n` on `[0, n]`,
Theorem 2) is `(bc² - M_n)/D`, and randomisation is worth `n(n-1)(V - V₁) = (be₀² - M_n)/D` to
the first player. Here `V1 n b = n(n-1)V₁(n)` is the greatest guarantee of a pure strategy
(`isGreatest_V1`); `Λ_n` is `lambdaN n b` for a whole-number and `lambdaRat n b` for a rational
bet, and `e₀` is `twiceE0 n b / 2` and `ratE0 n b` respectively. -/
theorem theorem9 :
    (∀ b : ℕ, 1 ≤ b →
      (∀ n, nStar b ≤ n → V1 n (b : ℚ) = lambdaN n b) ∧
      (2 < nStar b → lambdaN (nStar b - 1) b < V1 (nStar b - 1) (b : ℚ))) ∧
    (nStar 1 = 2 ∧ nStar 2 = 2 ∧ nStar 3 = 99 ∧ nStar 4 = 14) ∧
    (∀ b : ℕ, 6 ≤ b → Even b → 4 * (nStar b : ℤ) = b ^ 3 + 4 * b ^ 2 - 4) ∧
    (∀ b : ℕ, 5 ≤ b → Odd b →
      2 * (nStar b : ℤ) = (2 * (b * (b + 3) / 4 : ℕ) - 3) * ((b + 1) * (b + 4)) + 4 ∧
      (b % 4 = 1 → 4 * (nStar b : ℤ) = (b + 1) * (b + 4) * (b ^ 2 + 3 * b - 6) + 8) ∧
      (b % 4 = 3 → 4 * (nStar b : ℤ) = (b + 1) * (b + 4) * (b ^ 2 + 3 * b - 8) + 8)) ∧
    (∀ b : ℚ, 0 < b → ∀ n : ℕ, 1 ≤ n →
      lambdaRat n b ≤ V1 n b ∧
      ((b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n ∧
        b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n →
        V1 n b = lambdaRat n b)) ∧
    (∀ b : ℕ, 1 ≤ b → ∀ n : ℕ, nStar b ≤ n →
      ∃ M : ℚ, IsLeast (Closed.closedSet n (b : ℚ)) M ∧
        IsLeast (Un n (b : ℚ) '' Set.Icc 0 n)
          ((b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) ∧
        (b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) - V1 n (b : ℚ) =
          (b * ((twiceE0 n b : ℚ) / 2) ^ 2 - M) / ((b + 1) * (b + 4))) ∧
    (∀ b : ℚ, 0 < b → ∀ n : ℕ,
      (b.den : ℚ) * (ratPeriod b ^ 2 + (b + 2) * (b + 4)) / (4 * (b + 2)) ≤ n →
      b * b.den * ratPeriod b ^ 2 / (4 * (b + 2)) + (b + 2) / (4 * b * b.den) + 1 / 2 ≤ n →
      ∃ M : ℚ, IsLeast (Closed.closedSet n b) M ∧
        IsLeast (Un n b '' Set.Icc 0 n) ((b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4))) ∧
        (b * ((n : ℚ) - 1 / 2) ^ 2 - M) / ((b + 1) * (b + 4)) - V1 n b =
          (b * ratE0 n b ^ 2 - M) / ((b + 1) * (b + 4))) :=
  ⟨fun _ hb => FirstBridge.theorem9a hb, nStar_small, fun _ hb he => nStar_even_formula hb he,
    fun _ hb ho => nStar_odd_formula hb ho, fun _ hb _ hn => theorem9b_V1 hb hn,
    fun _ hb _ hn => theorem9c_whole hb hn, fun _ hb _ h1 h2 => theorem9c_rat hb h1 h2⟩

end combined

end KNGaps.VNFiniteLine
