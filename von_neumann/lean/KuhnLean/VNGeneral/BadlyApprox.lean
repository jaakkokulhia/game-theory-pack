import KuhnLean.VNGeneral.WorthE

/-!
# Bounded partial quotients make a number badly approximable

This file proves the classical hypothesis `WorthCount.H_boundedPQ_badlyApprox` (Hardy and Wright,
Theorems 164 and 171): an irrational real `ξ` whose continued fraction `GenContFract.of ξ` has
bounded partial denominators `aₖ ≤ M` is badly approximable, `|qξ - r| ≥ c/q` for some `c > 0`.

Proof (with Mathlib's continued fraction API):
* the continuants `Aₙ, Bₙ` of `GenContFract.of ξ` are integers (`contsAux_int`), and coprime by the
  determinant formula (`isCoprime_conts`);
* by the exact error formula `GenContFract.sub_convs_eq`,
  `|ξ - Aₙ/Bₙ| = 1/(Bₙ(ξₙ₊₁ Bₙ + Bₙ₋₁))` with `ξₙ₊₁ < aₙ₊₁ + 1 ≤ M + 1` and `Bₙ₋₁ ≤ Bₙ`, so
  `|ξ - Aₙ/Bₙ| ≥ 1/((M+2) Bₙ²)` (`abs_sub_convs_ge`);
* if `|qξ - r| < c/q` with `c = 1/(2(M+2))`, then `|ξ - r/q| < 1/(2 q²)` and Legendre's theorem
  (`Real.exists_convs_eq_rat`) makes `r/q` a convergent `Aₙ/Bₙ`; coprimality gives `Bₙ ≤ q`,
  and the lower bound gives a contradiction.

`worth_e_pq_uncond` is `WorthE.worth_e_pq` with this hypothesis discharged.
-/

namespace VNGeneral.BadlyApprox

open GenContFract VNGeneral.WorthCount VNGeneral.WorthE VNGeneral.StripCommon Finset

/-- The continuants of `GenContFract.of ξ` are integers. -/
lemma contsAux_int (ξ : ℝ) (n : ℕ) :
    (∃ a b : ℤ, (GenContFract.of ξ).contsAux n = ⟨(a : ℝ), (b : ℝ)⟩) ∧
      (∃ a b : ℤ, (GenContFract.of ξ).contsAux (n + 1) = ⟨(a : ℝ), (b : ℝ)⟩) := by
  induction n with
  | zero =>
    refine ⟨⟨1, 0, by simp [zeroth_contAux_eq_one_zero]⟩, ⟨⌊ξ⌋, 1, ?_⟩⟩
    rw [first_contAux_eq_h_one, of_h_eq_floor]; simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨a0, b0, h0⟩, ⟨a1, b1, h1⟩⟩ := ih
    rcases hs : (GenContFract.of ξ).s.get? n with _ | gp
    · refine ⟨a1, b1, ?_⟩
      rw [← h1]
      exact contsAux_stable_step_of_terminated hs
    · obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
      refine ⟨z * a1 + a0, z * b1 + b0, ?_⟩
      rw [contsAux_recurrence hs h0 h1, ha, hz]
      simp

lemma not_terminatedAt {ξ : ℝ} (hirr : Irrational ξ) (n : ℕ) :
    ¬(GenContFract.of ξ).TerminatedAt n := by
  intro h
  obtain ⟨q, hq⟩ := (terminates_iff_rat ξ).1 ⟨n, h⟩
  exact hirr ⟨q, hq.symm⟩

lemma dens_eq (ξ : ℝ) (n : ℕ) :
    (GenContFract.of ξ).dens n = ((GenContFract.of ξ).contsAux (n + 1)).b := by
  rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]

lemma one_le_dens {ξ : ℝ} (hirr : Irrational ξ) (n : ℕ) : 1 ≤ (GenContFract.of ξ).dens n := by
  have h := succ_nth_fib_le_of_nth_den (K := ℝ) (v := ξ) (n := n)
    (Or.inr (not_terminatedAt hirr _))
  have : (1 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.2 n.succ_pos
  linarith

/-- The lower bound `|ξ - Aₙ/Bₙ| ≥ 1/((M+2) Bₙ²)` when the partial denominators are at most `M`. -/
lemma abs_sub_convs_ge {ξ : ℝ} (hirr : Irrational ξ) {M : ℝ}
    (hM : ∀ (k : ℕ) (a : ℝ), (GenContFract.of ξ).partDens.get? k = some a → a ≤ M) (n : ℕ) :
    1 / ((M + 2) * (GenContFract.of ξ).dens n ^ 2) ≤ |ξ - (GenContFract.of ξ).convs n| := by
  obtain ⟨gp, s_nth_eq⟩ : ∃ gp, (GenContFract.of ξ).s.get? n = some gp :=
    Option.ne_none_iff_exists'.1 (not_terminatedAt hirr n)
  obtain ⟨ifp_succ_n, succ_nth_stream_eq, ifp_succ_n_b_eq_gp_b⟩ :
      ∃ ifp_succ_n, IntFractPair.stream ξ (n + 1) = some ifp_succ_n ∧
        (ifp_succ_n.b : ℝ) = gp.b :=
    IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some s_nth_eq
  obtain ⟨ifp_n, stream_nth_eq, fr_ne, of_eq⟩ :=
    IntFractPair.succ_nth_stream_eq_some_iff.1 succ_nth_stream_eq
  have hsub := sub_convs_eq stream_nth_eq
  simp only [fr_ne, ite_false] at hsub
  set B := ((GenContFract.of ξ).contsAux (n + 1)).b with hB
  set pB := ((GenContFract.of ξ).contsAux n).b with hpB
  have hBd : (GenContFract.of ξ).dens n = B := dens_eq ξ n
  rw [hBd]
  have hB1 : 1 ≤ B := hBd ▸ one_le_dens hirr n
  have hpB0 : 0 ≤ pB := by
    rcases n with _ | m
    · simp [hpB, zeroth_contAux_eq_one_zero]
    · rw [hpB, ← dens_eq]; linarith [one_le_dens hirr m]
  have hpBB : pB ≤ B := by
    rcases n with _ | m
    · simp [hpB, zeroth_contAux_eq_one_zero]; linarith
    · rw [hpB, hB, ← dens_eq, ← dens_eq]; exact of_den_mono
  have hfr0 : 0 < ifp_n.fr :=
    lt_of_le_of_ne (IntFractPair.nth_stream_fr_nonneg stream_nth_eq) (Ne.symm fr_ne)
  have hgpM : gp.b ≤ M := hM n gp.b (partDen_eq_s_b s_nth_eq)
  have hfloor : (ifp_succ_n.b : ℝ) = ⌊ifp_n.fr⁻¹⌋ := by rw [← of_eq]; rfl
  have hinv : ifp_n.fr⁻¹ < M + 1 := by
    have := Int.lt_floor_add_one (ifp_n.fr⁻¹)
    rw [← hfloor, ifp_succ_n_b_eq_gp_b] at this
    linarith
  have hinv0 : 0 < ifp_n.fr⁻¹ := inv_pos.2 hfr0
  have hden_pos : 0 < B * (ifp_n.fr⁻¹ * B + pB) := by positivity
  have habs : |ξ - (GenContFract.of ξ).convs n| = 1 / (B * (ifp_n.fr⁻¹ * B + pB)) := by
    rw [hsub, abs_div, abs_neg_one_pow, abs_of_pos hden_pos]
  rw [habs]
  apply one_div_le_one_div_of_le hden_pos
  have : ifp_n.fr⁻¹ * B ≤ (M + 1) * B := by nlinarith
  nlinarith

/-- The continuants `Aₙ, Bₙ` are coprime (determinant formula). -/
lemma isCoprime_conts {ξ : ℝ} (hirr : Irrational ξ) (n : ℕ) {a b : ℤ}
    (h : (GenContFract.of ξ).contsAux (n + 1) = ⟨(a : ℝ), (b : ℝ)⟩) : IsCoprime a b := by
  obtain ⟨a', b', h'⟩ := (contsAux_int ξ (n + 1)).2
  have hdet := (SimpContFract.of ξ).determinant (n := n) (not_terminatedAt hirr n)
  change (GenContFract.of ξ).nums n * (GenContFract.of ξ).dens (n + 1) -
      (GenContFract.of ξ).dens n * (GenContFract.of ξ).nums (n + 1) = (-1) ^ (n + 1) at hdet
  rw [num_eq_conts_a, den_eq_conts_b, num_eq_conts_a, den_eq_conts_b,
    nth_cont_eq_succ_nth_contAux, nth_cont_eq_succ_nth_contAux, h, h'] at hdet
  simp only at hdet
  have hz : a * b' - b * a' = (-1) ^ (n + 1) := by exact_mod_cast hdet
  refine ⟨(-1) ^ (n + 1) * b', -((-1) ^ (n + 1) * a'), ?_⟩
  have h1 : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((-1 : ℤ) ^ (n + 1)) * hz + h1

/-- **Bounded partial quotients make an irrational number badly approximable** (Hardy and
Wright, Theorems 164 and 171): the hypothesis `WorthCount.H_boundedPQ_badlyApprox`, proved. -/
theorem boundedPQ_badlyApprox : H_boundedPQ_badlyApprox := by
  intro ξ hirr ⟨M, hM⟩
  set M' := max M 0
  have hM' : ∀ (k : ℕ) (a : ℝ), (GenContFract.of ξ).partDens.get? k = some a → a ≤ M' :=
    fun k a h => (hM k a h).trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  refine ⟨1 / (2 * (M' + 2)), by positivity, ?_⟩
  intro q hq r
  by_contra hlt
  push Not at hlt
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℚ := (r : ℚ) / (q : ℚ) with hx
  have hxR : ((x : ℚ) : ℝ) = (r : ℝ) / q := by rw [hx]; push_cast; rfl
  -- `|ξ - r/q| < c/q²`
  have hdist : |ξ - (x : ℝ)| < 1 / (2 * (M' + 2)) / (q : ℝ) ^ 2 := by
    rw [hxR]
    have : ξ - (r : ℝ) / q = ((q : ℝ) * ξ - r) / q := by field_simp
    rw [this, abs_div, abs_of_pos hq0, div_lt_iff₀ hq0]
    calc |(q : ℝ) * ξ - r| < 1 / (2 * (M' + 2)) / q := hlt
      _ = 1 / (2 * (M' + 2)) / (q : ℝ) ^ 2 * q := by field_simp
  -- `x.den ≤ q`
  have hden_le : (x.den : ℝ) ≤ q := by
    have hd : ((x.den : ℤ)) ∣ (q : ℤ) := by
      have := Rat.den_dvd r (q : ℤ)
      rwa [Rat.divInt_eq_div, Int.cast_natCast, ← hx] at this
    have := Int.le_of_dvd (by exact_mod_cast hq) hd
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have hleg : |ξ - (x : ℝ)| < 1 / (2 * (x.den : ℝ) ^ 2) := by
    refine hdist.trans_le ?_
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    have : (x.den : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by gcongr
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat hleg
  obtain ⟨A, B, hAB⟩ := (contsAux_int ξ n).2
  have hcop := isCoprime_conts hirr n hAB
  have hBd : (GenContFract.of ξ).dens n = B := by rw [dens_eq, hAB]
  have hconv : (GenContFract.of ξ).convs n = (A : ℝ) / B := by
    rw [conv_eq_conts_a_div_conts_b, nth_cont_eq_succ_nth_contAux, hAB]
  have hB1 : (1 : ℝ) ≤ B := hBd ▸ one_le_dens hirr n
  -- `A/B = r/q`, so `B ∣ q`
  have hBq : (B : ℝ) ≤ q := by
    have hAq : (A : ℝ) * q = r * B := by
      have h := hn.symm.trans hconv
      rw [hxR] at h
      field_simp at h
      linarith
    have hAqZ : A * (q : ℤ) = r * B := by exact_mod_cast hAq
    have hdvd : B ∣ (q : ℤ) * A := ⟨r, by rw [mul_comm]; linarith⟩
    have := Int.le_of_dvd (by exact_mod_cast hq) (hcop.symm.dvd_of_dvd_mul_right hdvd)
    exact_mod_cast this
  have hlow := abs_sub_convs_ge hirr hM' n
  rw [hBd, hn] at hlow
  have : 1 / ((M' + 2) * (q : ℝ) ^ 2) ≤ 1 / ((M' + 2) * (B : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (B : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by gcongr
    nlinarith
  have hc : 1 / (2 * (M' + 2)) / (q : ℝ) ^ 2 < 1 / ((M' + 2) * (q : ℝ) ^ 2) := by
    rw [div_div, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith [sq_nonneg (q : ℝ), hq0]
  linarith

/-- **Theorem `thm:worth`(e)** with bounded partial quotients of `GenContFract.of (2/b)`, with
no hypothesis beyond the paper's: `WorthE.worth_e_pq` with `H_boundedPQ_badlyApprox` proved. -/
theorem worth_e_pq_uncond {b : ℝ} (hb : 0 < b) (hirr : Irrational b)
    (hpq : ∃ M : ℝ, ∀ (k : ℕ) (a : ℝ), (GenContFract.of (2 / b)).partDens.get? k = some a → a ≤ M) :
    ∃ A > 0, ∃ ε > 0, (∀ n : ℕ, 2 ≤ n → W1 n b ≤ A * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        N ≤ 2 * ((Icc 2 N).filter fun n => ε * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ W1 n b).card :=
  worth_e_pq boundedPQ_badlyApprox hb hirr hpq

end VNGeneral.BadlyApprox
