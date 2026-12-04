import KuhnLean.VNGeneral.BetsA
import KuhnLean.VNGeneral.BetsBPure
import KuhnLean.VNGeneral.BetsValue

/-!
# Theorem `thm:bets` (several bet sizes) in one statement

`thm_bets_full` is the conjunction of the three parts of Theorem `thm:bets`, each closed under its
quantifiers:

* (a), independent hands without ties: `Bets.exists_min_Ut`, `BetsA.thm_bets_a_uncond` and
  `BetsA.thm_bets_a_value_uncond`;
* (b), hands without atoms: `BetsB.thm_bets_b` (which contains `BetsB.minimiser_root`),
  `BetsBPure.thm_bets_b_value`; for `F = G`: `BetsBEqual.thm_bets_b_equal`,
  `BetsBPure.thm_bets_b_equal_value`; the statements on `K`: `BetsCommon.sixth_sub_Ksum`,
  `Ksum_lt_sixth`, `Ksum_eq_KofList`, `KofList_lt_ins`, `KofList_tendsto`;
* (c), the deck of `n` cards: `BetsDeck.exists_min_Udeck`, the value with no hypothesis beyond the
  paper's, `BetsValue.deck_value_uncond`; for rational bets the number `N` exists
  (`exists_least_wholeAt`, proved here); the equilibria in pure strategies for the multiples of
  `N`, `BetsDeck.deck_pure_multiple`, with an arrangement of the bluffs,
  `BetsDeck.exists_arrangement`.

Table `tab:bets` (the values of `K`, `V` and `N` for some sets of bets) is not part of the theorem;
its rows are `BetsDeckExamples.table_rows`.
-/

namespace VNGeneral.BetsValueFull

open MeasureTheory VNGeneral.BetsCommon

/-! ### The number `N` exists for rational bets -/

/-- The rational numbers in `ℝ`, as a subfield. -/
noncomputable def ratField : Subfield ℝ := (Rat.castHom ℝ).fieldRange

lemma mem_ratField {x : ℝ} : x ∈ ratField ↔ ∃ q : ℚ, (q : ℝ) = x := by
  unfold ratField
  rw [RingHom.mem_fieldRange]
  simp

/-- `N x` is whole if `x = q ≥ 0` is rational and the denominator of `q` divides `N`. -/
lemma isWhole_of_rat {x : ℝ} {q : ℚ} (hq : (q : ℝ) = x) (hx : 0 ≤ x) {N : ℕ} (hd : q.den ∣ N) :
    BetsDeck.IsWhole (N * x) := by
  obtain ⟨m, rfl⟩ := hd
  have hq0 : 0 ≤ q := by exact_mod_cast hq ▸ hx
  have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq0
  refine ⟨m * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have h2 : ((q.num : ℤ) : ℝ) = ((q.den : ℕ) : ℝ) * x := by
    rw [← hq]
    have := Rat.mul_den_eq_num q
    have h3 : ((q.num : ℤ) : ℚ) = (q.den : ℚ) * q := by rw [← this]; ring
    exact_mod_cast h3
  push_cast
  rw [h1, h2]
  ring

section rational

variable {k : ℕ} {b : ℕ → ℝ}

lemma mem_b (hb : IsBets k b) (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) {i : ℕ}
    (hi : i ≤ k) : b i ∈ ratField := by
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h, hb.1]; exact zero_mem _
  · exact mem_ratField.2 (hrat i (Finset.mem_Icc.2 ⟨h, hi⟩))

lemma mem_cc (hb : IsBets k b) (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) (i : ℕ) :
    cc k b i ∈ ratField := by
  unfold cc
  split_ifs with h
  · exact inv_mem (add_mem (mem_b hb hrat h) (ofNat_mem _ 2))
  · exact zero_mem _

lemma mem_Ksum (hb : IsBets k b) (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) :
    Ksum k b ∈ ratField := by
  unfold Ksum
  refine sum_mem fun i hi => ?_
  have hi' := (Finset.mem_Icc.1 hi).2
  have h1 := mem_b hb hrat hi'
  have h0 := mem_b hb hrat (show i - 1 ≤ k by omega)
  exact div_mem (mul_mem (ofNat_mem _ 4) (sub_mem h1 h0))
    (mul_mem (pow_mem (add_mem h1 (ofNat_mem _ 2)) 2) (pow_mem (add_mem h0 (ofNat_mem _ 2)) 2))

lemma mem_lamOf (hb : IsBets k b) (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) :
    BetsDeck.lamOf k b 1 ∈ ratField := by
  rw [BetsDeck.lamOf, Nat.cast_one, mul_one, BetsDeck.uu]
  exact mul_mem (ofNat_mem _ 2) (div_mem (one_mem _) (add_mem (one_mem _) (mem_Ksum hb hrat)))

lemma lamOf_eq (ν : ℕ) : BetsDeck.lamOf k b ν = ν * BetsDeck.lamOf k b 1 := by
  unfold BetsDeck.lamOf; push_cast; ring

lemma Cv_eq (ν i : ℕ) : BetsDeck.Cv k b ν i = ν * BetsDeck.Cv k b 1 i := by
  unfold BetsDeck.Cv; rw [lamOf_eq ν]; ring

lemma Vv_eq (ν i : ℕ) : BetsDeck.Vv k b ν i = ν * BetsDeck.Vv k b 1 i := by
  unfold BetsDeck.Vv; rw [lamOf_eq ν]; ring

lemma Tv_eq (ν i : ℕ) : BetsDeck.Tv k b ν i = ν * BetsDeck.Tv k b 1 i := by
  unfold BetsDeck.Tv; rw [Vv_eq ν i, Vv_eq ν (i + 1)]; ring

lemma lamOf_one_nonneg (hb : IsBets k b) : 0 ≤ BetsDeck.lamOf k b 1 := by
  unfold BetsDeck.lamOf
  have := BetsDeck.uu_pos hb
  positivity

lemma Vv_anti (hb : IsBets k b) (i : ℕ) :
    BetsDeck.Vv k b 1 (i + 1) ≤ BetsDeck.Vv k b 1 i := by
  unfold BetsDeck.Vv
  rw [Nat.add_sub_cancel]
  have hl := lamOf_one_nonneg hb
  have hc := cc_nonneg hb i
  have h := cc_anti hb (show i - 1 ≤ i + 1 by omega)
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hl hc)
  linarith

lemma Tv_nonneg (hb : IsBets k b) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    0 ≤ BetsDeck.Tv k b 1 i := by
  unfold BetsDeck.Tv
  have h1 := hb.nonneg (Finset.mem_Icc.1 hi).2
  have h2 := cc_nonneg hb i
  have h3 := Vv_anti hb i
  have h4 : 0 ≤ BetsDeck.Vv k b 1 i - BetsDeck.Vv k b 1 (i + 1) := by linarith
  positivity

/-- For rational bets some `N ≥ 1` satisfies the integrality condition of Theorem `thm:bets` (c). -/
theorem exists_wholeAt (hb : IsBets k b) (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) :
    ∃ N : ℕ, 1 ≤ N ∧ BetsDeck.WholeAt k b N := by
  have hlam := mem_lamOf hb hrat
  have hu : ∃ q : ℚ, (q : ℝ) = BetsDeck.uu k b := by
    refine mem_ratField.1 ?_
    rw [BetsDeck.uu]
    exact div_mem (one_mem _) (add_mem (one_mem _) (mem_Ksum hb hrat))
  have hC : ∀ i, ∃ q : ℚ, (q : ℝ) = BetsDeck.Cv k b 1 i := fun i =>
    mem_ratField.1 (mul_mem hlam (mem_cc hb hrat i))
  have hV : ∀ i, ∃ q : ℚ, (q : ℝ) = BetsDeck.Vv k b 1 i := fun i =>
    mem_ratField.1 (mul_mem (mul_mem hlam (mem_cc hb hrat i)) (mem_cc hb hrat (i - 1)))
  have hT : ∀ i, ∃ q : ℚ, i ∈ Finset.Icc 1 k → (q : ℝ) = BetsDeck.Tv k b 1 i := fun i => by
    by_cases hi : i ∈ Finset.Icc 1 k
    · have hm : BetsDeck.Tv k b 1 i ∈ ratField := by
        unfold BetsDeck.Tv
        refine mul_mem (mul_mem (mem_b hb hrat (Finset.mem_Icc.1 hi).2) (mem_cc hb hrat i))
          (sub_mem ?_ ?_)
        · exact mul_mem (mul_mem hlam (mem_cc hb hrat i)) (mem_cc hb hrat (i - 1))
        · exact mul_mem (mul_mem hlam (mem_cc hb hrat (i + 1))) (mem_cc hb hrat (i + 1 - 1))
      obtain ⟨q, hq⟩ := mem_ratField.1 hm
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨qu, hqu⟩ := hu
  choose qC hqC using hC
  choose qV hqV using hV
  choose qT hqT using hT
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      N = qu.den * ∏ i ∈ Finset.Icc 1 k, (qC i).den * (qV i).den * (qT i).den := ⟨_, rfl⟩
  have hpos : 0 < N := by
    rw [hN]
    exact Nat.mul_pos qu.den_pos (Finset.prod_pos fun i _ =>
      Nat.mul_pos (Nat.mul_pos (qC i).den_pos (qV i).den_pos) (qT i).den_pos)
  have hdvd : ∀ i ∈ Finset.Icc 1 k, (qC i).den ∣ N ∧ (qV i).den ∣ N ∧ (qT i).den ∣ N := by
    intro i hi
    have h := Finset.dvd_prod_of_mem (fun i => (qC i).den * (qV i).den * (qT i).den) hi
    have h' : (qC i).den * (qV i).den * (qT i).den ∣ N := by
      rw [hN]; exact dvd_mul_of_dvd_right h _
    exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h',
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h', dvd_trans (dvd_mul_left _ _) h'⟩
  refine ⟨N, hpos, isWhole_of_rat hqu (BetsDeck.uu_pos hb).le (by rw [hN]; exact dvd_mul_right _ _),
    fun i hi => ?_⟩
  obtain ⟨d1, d2, d3⟩ := hdvd i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [Cv_eq]
    exact isWhole_of_rat (hqC i)
      (mul_nonneg (lamOf_one_nonneg hb) (cc_nonneg hb i)) d1
  · rw [Vv_eq]
    exact isWhole_of_rat (hqV i)
      (mul_nonneg (mul_nonneg (lamOf_one_nonneg hb) (cc_nonneg hb i)) (cc_nonneg hb (i - 1))) d2
  · rw [Tv_eq]
    exact isWhole_of_rat (hqT i hi) (Tv_nonneg hb hi) d3

/-- For rational bets the least `N ≥ 1` with the integrality condition of Theorem `thm:bets` (c)
exists. -/
theorem exists_least_wholeAt (hb : IsBets k b)
    (hrat : ∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) :
    ∃ N : ℕ, 1 ≤ N ∧ BetsDeck.WholeAt k b N ∧
      ∀ M : ℕ, 1 ≤ M → BetsDeck.WholeAt k b M → N ≤ M := by
  classical
  have h := exists_wholeAt hb hrat
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun M hM1 hM => Nat.find_min' h ⟨hM1, hM⟩⟩

end rational

/-! ### A remark on the hypotheses of part (b) -/

/-- If `G` has no atoms, then `Pr(X = Y) = 0` for independent hands: in part (b) the hypothesis
`Pr(X = Y) = 0`, carried over from part (a), follows from the others. -/
lemma ties_of_atomless (F G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G] :
    (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  rw [Measure.prod_apply hD]
  have : ∀ x : ℝ, G (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact eq_comm
    rw [e]; exact measure_singleton x
  simp only [this, lintegral_zero]

/-! ### Theorem `thm:bets` -/

/-- **Theorem `thm:bets` (several bet sizes), all parts.**  The bets are `0 = b_0 < b_1 < ⋯ < b_k`
(`IsBets k b`, `k ≥ 1`), `c_i = 1/(b_i+2)` and
`K = ∑_{i=1}^k 4 (b_i - b_{i-1}) / ((b_i+2)² (b_{i-1}+2)²)`.

(a) For independent hands with the distributions `F`, `G` and `Pr(X = Y) = 0`, `Ũ` has a minimiser
on `[0, b_1 + 2]`, and for every minimiser `λ*`: `Ũ` is convex; `V = W₀ + Ũ(λ*)` is the value
(some strategy of the first player guarantees `V`, every `γ^{λ*}` concedes at most `V`, no strategy
of the first player guarantees more and no strategy of the second player concedes less); and
`γ^{λ*}` exists and is optimal.

(b) If moreover neither `G` nor the distribution of `S = s(X)` has atoms, then every minimiser
`λ*` is positive and solves the equation of the theorem, every strategy of the first player as
described in the theorem forms an equilibrium with every `γ^{λ*}` with the payoff `W₀ + Ũ(λ*)`,
and such a pair of pure strategies exists.  If `F = G` has no atoms, then `Pr(X = Y) = 0`, `S` has
no atoms, `W₀ = 0`, every minimiser is `λ* = 2/(1+K)`, and the value `K/(1+K)` is attained by an
equilibrium in pure strategies.  Further `1/6 - K = (4/3)(c_k³ + ∑_i (c_{i-1} - c_i)³)`,
`K < 1/6`, `K` is `KofList [b_1, …, b_k]`, `K` increases when a bet is added, and `K → 1/6`,
`K/(1+K) → 1/7` when the largest bet tends to infinity and the largest gap between consecutive
bets (with `b_0 = 0`) tends to `0`.

(c) For the deck of the cards `1, …, n` dealt without replacement, `Udeck` has a minimiser on
`[0, (b_1+2)n]`, and for every minimiser `λ*`: the first player's strategy `betaOpt` guarantees
`Udeck λ*` summed over the `n(n-1)` deals, the second player's strategy `γ^{λ*}` concedes at most
`Udeck λ*`, the two form an equilibrium, and a number `V` is the value per deal if and only if
`n(n-1)V = Udeck λ*`.  For rational bets the least `N ≥ 1` with the integrality condition exists;
and for every `N` with the integrality condition (in particular the least), every multiple `ν` of
`N` and `n ∈ {ν, ν+1}`, an arrangement of the bluffs as in the theorem exists, and for every such
arrangement the strategies of the theorem form an equilibrium in pure strategies with the total
`K/(1+K) · n(n-1)`. -/
theorem thm_bets_full :
    -- (a)
    (∀ (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] (k : ℕ) (b : ℕ → ℝ),
      (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 → IsBets k b → 1 ≤ k →
      (∃ lam ∈ Set.Icc (0 : ℝ) (b 1 + 2), IsMinOn (Bets.Ut F G k b) (Set.Icc 0 (b 1 + 2)) lam) ∧
      ∀ lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2),
        IsMinOn (Bets.Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar →
        (ConvexOn ℝ (Set.Icc 0 (b 1 + 2)) (Bets.Ut F G k b) ∧
          (∃ β, Bets.IsStrat1 k β ∧ ∀ γ, Bets.IsStrat2 k γ →
            Bets.W0 F G + Bets.Ut F G k b lamStar ≤ Bets.W F G k b β γ) ∧
          (∃ γ, Bets.IsGammaLam G k b lamStar γ) ∧
          (∀ γ, Bets.IsGammaLam G k b lamStar γ → Bets.IsStrat2 k γ ∧
            ∀ β, Bets.IsStrat1 k β →
              Bets.W F G k b β γ ≤ Bets.W0 F G + Bets.Ut F G k b lamStar) ∧
          (∀ v, (∃ β, Bets.IsStrat1 k β ∧ ∀ γ, Bets.IsStrat2 k γ → v ≤ Bets.W F G k b β γ) →
            v ≤ Bets.W0 F G + Bets.Ut F G k b lamStar) ∧
          (∀ v, (∃ γ, Bets.IsStrat2 k γ ∧ ∀ β, Bets.IsStrat1 k β → Bets.W F G k b β γ ≤ v) →
            Bets.W0 F G + Bets.Ut F G k b lamStar ≤ v)) ∧
        ((∃ β, Bets.IsStrat1 k β ∧ ∀ γ, Bets.IsStrat2 k γ →
            Bets.W0 F G + Bets.Ut F G k b lamStar ≤ Bets.W F G k b β γ) ∧
          (∃ γ, Bets.IsStrat2 k γ ∧ ∀ β, Bets.IsStrat1 k β →
            Bets.W F G k b β γ ≤ Bets.W0 F G + Bets.Ut F G k b lamStar) ∧
          ∀ γ, Bets.IsGammaLam G k b lamStar γ → ∀ β, Bets.IsStrat1 k β →
            Bets.W F G k b β γ ≤ Bets.W0 F G + Bets.Ut F G k b lamStar)) ∧
    -- (b)
    (∀ (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] [NullSingletonClass G]
      (k : ℕ) (b : ℕ → ℝ),
      (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 → (∀ t, F (Bets.sG G ⁻¹' {t}) = 0) → IsBets k b →
      1 ≤ k → ∀ lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2),
        IsMinOn (Bets.Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar →
        (0 < lamStar ∧
          BetsB.PS F G (Set.Ioi (lamStar / 2)) = ∑ i ∈ Finset.Icc 1 k,
            b i / (b i + 2) * BetsB.PS F G
              (Set.Ioo (BetsB.vv k b lamStar (i + 1)) (BetsB.vv k b lamStar i)) ∧
          ∀ β γ, BetsB.IsBetaStar F G k b lamStar β → Bets.IsGammaLam G k b lamStar γ →
            Bets.W F G k b β γ = Bets.W0 F G + Bets.Ut F G k b lamStar ∧
            (∀ β', Bets.IsStrat1 k β' → Bets.W F G k b β' γ ≤ Bets.W F G k b β γ) ∧
            (∀ γ', Bets.IsStrat2 k γ' → Bets.W F G k b β γ ≤ Bets.W F G k b β γ')) ∧
        ∃ β γ, BetsB.IsBetaStar F G k b lamStar β ∧ Bets.IsPure k β ∧
          Bets.IsGammaLam G k b lamStar γ ∧ Bets.IsPure k γ ∧ Bets.IsStrat1 k β ∧
          Bets.IsStrat2 k γ ∧ Bets.W F G k b β γ = Bets.W0 F G + Bets.Ut F G k b lamStar ∧
          (∀ β', Bets.IsStrat1 k β' →
            Bets.W F G k b β' γ ≤ Bets.W0 F G + Bets.Ut F G k b lamStar) ∧
          (∀ γ', Bets.IsStrat2 k γ' →
            Bets.W0 F G + Bets.Ut F G k b lamStar ≤ Bets.W F G k b β γ')) ∧
    (∀ (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G] (k : ℕ) (b : ℕ → ℝ),
      IsBets k b → 1 ≤ k →
      (∀ lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2),
        IsMinOn (Bets.Ut G G k b) (Set.Icc 0 (b 1 + 2)) lamStar →
        (G.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧ (∀ t, G (Bets.sG G ⁻¹' {t}) = 0) ∧
        Bets.W0 G G = 0 ∧ lamStar = 2 / (1 + Ksum k b) ∧
        Bets.W0 G G + Bets.Ut G G k b lamStar = Ksum k b / (1 + Ksum k b)) ∧
      ∃ β γ, Bets.IsStrat1 k β ∧ Bets.IsPure k β ∧
        Bets.IsGammaLam G k b (2 / (1 + Ksum k b)) γ ∧ Bets.IsPure k γ ∧ Bets.IsStrat2 k γ ∧
        Bets.W G G k b β γ = Ksum k b / (1 + Ksum k b) ∧
        (∀ β', Bets.IsStrat1 k β' → Bets.W G G k b β' γ ≤ Ksum k b / (1 + Ksum k b)) ∧
        (∀ γ', Bets.IsStrat2 k γ' → Ksum k b / (1 + Ksum k b) ≤ Bets.W G G k b β γ')) ∧
    (∀ (k : ℕ) (b : ℕ → ℝ), IsBets k b →
      1 / 6 - Ksum k b =
          4 / 3 * (cc k b k ^ 3 + ∑ i ∈ Finset.Icc 1 k, (cc k b (i - 1) - cc k b i) ^ 3) ∧
        Ksum k b < 1 / 6 ∧ Ksum k b = KofList ((List.range k).map fun i => b (i + 1))) ∧
    (∀ (l : List ℝ) (x : ℝ), IsIncr 0 l → 0 < x → x ∉ l →
      KofList l < KofList (ins x l) ∧ IsIncr 0 (ins x l)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M δ : ℝ, 0 < δ ∧
      ∀ l : List ℝ, IsIncr 0 l → GapsLe δ 0 l → M ≤ lastOf 0 l →
        (1 / 6 - ε < KofList l ∧ KofList l < 1 / 6) ∧
        (1 / 7 - ε < KofList l / (1 + KofList l) ∧ KofList l / (1 + KofList l) < 1 / 7)) ∧
    -- (c)
    (∀ (n k : ℕ) (b : ℕ → ℝ), IsBets k b → 1 ≤ k →
      (∃ lam ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n),
        IsMinOn (BetsDeck.Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lam) ∧
      ∀ lamStar ∈ Set.Icc (0 : ℝ) ((b 1 + 2) * n),
        IsMinOn (BetsDeck.Udeck n k b) (Set.Icc 0 ((b 1 + 2) * n)) lamStar →
        BetsDeck.IsStrat1 n k (BetsValue.betaOpt n k b lamStar) ∧
        (∀ γ, BetsDeck.IsStrat2 n k γ → BetsDeck.Udeck n k b lamStar ≤
          BetsDeck.payoff n k b (BetsValue.betaOpt n k b lamStar) γ) ∧
        BetsDeck.IsStrat2 n k (BetsDeck.gammaLam b lamStar) ∧
        (∀ β, BetsDeck.IsStrat1 n k β →
          BetsDeck.payoff n k b β (BetsDeck.gammaLam b lamStar) ≤ BetsDeck.Udeck n k b lamStar) ∧
        BetsDeck.IsEquilibrium n k b (BetsValue.betaOpt n k b lamStar)
          (BetsDeck.gammaLam b lamStar) ∧
        BetsDeck.payoff n k b (BetsValue.betaOpt n k b lamStar) (BetsDeck.gammaLam b lamStar) =
          BetsDeck.Udeck n k b lamStar ∧
        ∀ V : ℝ, ((∃ β, BetsDeck.IsStrat1 n k β ∧ ∀ γ, BetsDeck.IsStrat2 n k γ →
              n * (n - 1) * V ≤ BetsDeck.payoff n k b β γ) ∧
            (∃ γ, BetsDeck.IsStrat2 n k γ ∧ ∀ β, BetsDeck.IsStrat1 n k β →
              BetsDeck.payoff n k b β γ ≤ n * (n - 1) * V)) ↔
          n * (n - 1) * V = BetsDeck.Udeck n k b lamStar) ∧
    (∀ (k : ℕ) (b : ℕ → ℝ), IsBets k b → (∀ i ∈ Finset.Icc 1 k, ∃ q : ℚ, (q : ℝ) = b i) →
      ∃ N : ℕ, 1 ≤ N ∧ BetsDeck.WholeAt k b N ∧
        ∀ M : ℕ, 1 ≤ M → BetsDeck.WholeAt k b M → N ≤ M) ∧
    (∀ (n k : ℕ) (b : ℕ → ℝ) (N ν : ℕ), IsBets k b → 1 ≤ k → BetsDeck.WholeAt k b N → N ∣ ν →
      (n = ν ∨ n = ν + 1) →
      (∃ σ : ℕ → ℕ,
        (∀ j : ℕ, j ∈ Finset.range n → (n : ℝ) - ν * (1 - BetsDeck.uu k b) ≤ (j : ℝ) →
          σ j ∈ Finset.Icc 1 k) ∧
        ∀ i ∈ Finset.Icc 1 k,
          ((((Finset.range n).filter (fun j : ℕ =>
            (n : ℝ) - ν * (1 - BetsDeck.uu k b) ≤ (j : ℝ) ∧ σ j = i)).card : ℕ) : ℝ) =
            BetsDeck.Tv k b ν i) ∧
      ∀ σ : ℕ → ℕ,
        (∀ j : ℕ, j ∈ Finset.range n → (n : ℝ) - ν * (1 - BetsDeck.uu k b) ≤ (j : ℝ) →
          σ j ∈ Finset.Icc 1 k) →
        (∀ i ∈ Finset.Icc 1 k,
          ((((Finset.range n).filter (fun j : ℕ =>
            (n : ℝ) - ν * (1 - BetsDeck.uu k b) ≤ (j : ℝ) ∧ σ j = i)).card : ℕ) : ℝ) =
            BetsDeck.Tv k b ν i) →
        BetsDeck.IsEquilibrium n k b (BetsDeck.betEq n k b ν σ) (BetsDeck.callEq k b ν) ∧
        BetsDeck.IsPure n k (BetsDeck.betEq n k b ν σ) ∧
        BetsDeck.IsPure n k (BetsDeck.callEq k b ν) ∧
        BetsDeck.payoff n k b (BetsDeck.betEq n k b ν σ) (BetsDeck.callEq k b ν) =
          Ksum k b / (1 + Ksum k b) * (n * ((n : ℝ) - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F G _ _ k b hties hb hk
    exact ⟨Bets.exists_min_Ut hb hk, fun lamStar hls hmin =>
      ⟨BetsA.thm_bets_a_uncond hties hb hk hls hmin,
        BetsA.thm_bets_a_value_uncond hties hb hk hls hmin⟩⟩
  · intro F G _ _ _ k b hties hS hb hk lamStar hls hmin
    exact ⟨BetsB.thm_bets_b hties hS hb hk hls hmin,
      BetsBPure.thm_bets_b_value hties hS hb hk hls hmin⟩
  · intro G _ _ k b hb hk
    exact ⟨fun lamStar hls hmin => BetsBEqual.thm_bets_b_equal hb hk hls hmin,
      BetsBPure.thm_bets_b_equal_value hb hk⟩
  · intro k b hb
    exact ⟨sixth_sub_Ksum hb, Ksum_lt_sixth hb, Ksum_eq_KofList hb.1⟩
  · intro l x h hx hxl
    exact KofList_lt_ins h hx hxl
  · exact KofList_tendsto
  · intro n k b hb hk
    exact ⟨BetsDeck.exists_min_Udeck n k b hb hk, fun lamStar hls hmin =>
      BetsValue.deck_value_uncond hb hk hls hmin⟩
  · intro k b hb hrat
    exact exists_least_wholeAt hb hrat
  · intro n k b N ν hb hk hN hν hn
    refine ⟨?_, fun σ hσ hcount => BetsDeck.deck_pure_multiple hb hk hN hν hn σ hσ hcount⟩
    obtain ⟨m, rfl⟩ := hν
    have hW := BetsDeck.wholeAt_mul hN m
    rw [mul_comm] at hW
    exact BetsDeck.exists_arrangement hb hk hn hW

end VNGeneral.BetsValueFull
