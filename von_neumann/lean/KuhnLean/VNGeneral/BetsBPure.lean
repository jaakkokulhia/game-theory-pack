import KuhnLean.VNGeneral.BetsBEqual

/-!
# Theorem `thm:bets` (b): pure optimal strategies and the value

Under the hypotheses of part (b) the strategies of the theorem exist as pure strategies:
`γ^λ` calls exactly with the hands above a level (`exists_pure_gammaLam`), and the first player's
bluffs with the bet `b_i` are the hands whose rank `ρ(x) = Pr(S > s(x))` lies in the `i`-th of
consecutive intervals of lengths `b_i/(b_i+2) · Pr(v_{i+1} < S < v_i)` (`exists_pure_betaStar`).
Hence the game has a value, `W₀ + Ũ(λ*)`, attained by a pure equilibrium (`thm_bets_b_value`),
and for `F = G` the value is `K/(1+K)` (`thm_bets_b_equal_value`).
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon VNGeneral.Bets VNGeneral.BetsB VNGeneral.BetsPit VNGeneral.BetsBEqual

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.BetsBPure

variable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] {k : ℕ}
  {b : ℕ → ℝ}

/-! ### A pure `γ^λ` -/

theorem exists_pure_topCall [NullSingletonClass G] {C : ℝ} (h0 : 0 ≤ C) (h1 : C ≤ 1) :
    ∃ g, IsTopCall G g C ∧ ∀ y, g y = 0 ∨ g y = 1 := by
  classical
  rcases eq_or_lt_of_le h1 with hC1 | hC1
  · refine ⟨fun _ => 1, ⟨measurable_const, fun _ => by norm_num, fun _ _ _ _ => rfl, ?_⟩,
      fun _ => Or.inr rfl⟩
    simp [hC1]
  rcases eq_or_lt_of_le h0 with hC0 | hC0
  · refine ⟨fun _ => 0, ⟨measurable_const, fun _ => by norm_num,
      fun _ _ _ h => absurd h (lt_irrefl 0), ?_⟩, fun _ => Or.inl rfl⟩
    simp [← hC0]
  obtain ⟨q, hq, -⟩ := level (G := G) hC0 hC1
  refine ⟨fun y => if q < y then 1 else 0, ⟨?_, ?_, ?_, ?_⟩, fun y => ?_⟩
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · intro y; dsimp only; split_ifs <;> norm_num
  · intro y y' hyy' hy
    simp only at hy ⊢
    by_cases h : q < y
    · rw [if_pos (lt_trans h hyy')]
    · rw [if_neg h] at hy; exact absurd hy (lt_irrefl 0)
  · have e : (fun y => if q < y then (1 : ℝ) else 0) = (Ioi q).indicator 1 := by
      funext y; simp [indicator, mem_Ioi]
    rw [e, integral_indicator_one measurableSet_Ioi]; exact hq
  · dsimp only; split_ifs <;> simp

/-- With `G` without atoms, `γ^λ` can be chosen pure: the second player calls `b_i` exactly with the hands
above a level. -/
theorem exists_pure_gammaLam [NullSingletonClass G] (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ γ, IsGammaLam G k b lam γ ∧ IsPure k γ := by
  have h : ∀ i, ∃ g, i ∈ Finset.Icc 1 k →
      IsTopCall G g (min 1 (lam / (b i + 2))) ∧ ∀ y, g y = 0 ∨ g y = 1 := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 k
    · have hbi := hb.nonneg (Finset.mem_Icc.1 hi).2
      obtain ⟨g, hg⟩ := exists_pure_topCall (G := G) (C := min 1 (lam / (b i + 2)))
        (le_min zero_le_one (div_nonneg hlam (by linarith))) (min_le_left _ _)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose γ hγ using h
  exact ⟨γ, fun i hi => (hγ i hi).1, fun i hi => (hγ i hi).2⟩

/-! ### A pure `β` -/

lemma sum_le_one_of_unique {s : Finset ℕ} {f : ℕ → ℝ} (h01 : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i = 1 → f j = 1 → i = j) : ∑ i ∈ s, f i ≤ 1 := by
  classical
  by_cases hex : ∃ i ∈ s, f i = 1
  · obtain ⟨i, hi, hfi⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      rcases h01 j hj with h | h
      · exact h
      · exact absurd (huniq j hj i hi h hfi) hji, hfi]
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by
      rcases h01 i hi with h | h
      · exact h
      · exact absurd h (hex i hi)]
    norm_num

/-- The cumulative bluffing probabilities `T_i = ∑_{l ≤ i} b_l/(b_l+2) Pr(v_{l+1} < S < v_l)`. -/
def Tc (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 i, b l / (b l + 2) * PS F G (Ioo (vv k b lam (l + 1)) (vv k b lam l))

lemma Tc_term_nonneg (hb : IsBets k b) {lam : ℝ} {l : ℕ} (hl : l ≤ k) :
    0 ≤ b l / (b l + 2) * PS F G (Ioo (vv k b lam (l + 1)) (vv k b lam l)) := by
  have := hb.nonneg hl
  exact mul_nonneg (div_nonneg this (by linarith)) measureReal_nonneg

lemma Tc_mono (hb : IsBets k b) {lam : ℝ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    Tc F G k b lam i ≤ Tc F G k b lam j := by
  unfold Tc
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hij)
    fun l hl _ => Tc_term_nonneg hb (le_trans (Finset.mem_Icc.1 hl).2 hj)

lemma Tc_nonneg (hb : IsBets k b) {lam : ℝ} {i : ℕ} (hi : i ≤ k) : 0 ≤ Tc F G k b lam i :=
  Finset.sum_nonneg fun l hl => Tc_term_nonneg hb (le_trans (Finset.mem_Icc.1 hl).2 hi)

lemma Tc_zero {lam : ℝ} : Tc F G k b lam 0 = 0 := by simp [Tc]

lemma Tc_succ {lam : ℝ} (i : ℕ) : Tc F G k b lam (i + 1) = Tc F G k b lam i +
    b (i + 1) / (b (i + 1) + 2) * PS F G (Ioo (vv k b lam (i + 1 + 1)) (vv k b lam (i + 1))) := by
  unfold Tc
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- The rank `ρ(x) = Pr(S > s(x))` of a hand, `S = s(X)`. -/
def rho (F G : Measure ℝ) (x : ℝ) : ℝ := sG (F.map (sG G)) (sG G x)

/-- Whether the rank lies in the `i`-th interval `(T_{i-1}, T_i]` (`[0, T_1]` for `i = 1`). -/
def InR (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (i : ℕ) (x : ℝ) : Prop :=
  (i = 1 ∨ Tc F G k b lam (i - 1) < rho F G x) ∧ rho F G x ≤ Tc F G k b lam i

/-- The pure strategy: value bets by `s(x)`, bluffs by the rank. -/
def betaP (F G : Measure ℝ) (k : ℕ) (b : ℕ → ℝ) (lam : ℝ) (i : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i then 1
    else if lam / 2 < sG G x ∧ InR F G k b lam i x then 1 else 0

lemma real_map {A : Set ℝ} (hA : MeasurableSet A) :
    (F.map (sG G)).real A = F.real (sG G ⁻¹' A) := by
  unfold Measure.real; rw [Measure.map_apply measurable_sG hA]

section rank

variable (hS : ∀ t, F (sG G ⁻¹' {t}) = 0)
include hS

lemma nsc_map : NullSingletonClass (F.map (sG G)) :=
  ⟨fun t => by rw [Measure.map_apply measurable_sG (measurableSet_singleton t)]; exact hS t⟩

lemma measurable_rho : Measurable (rho F G) := by
  exact (measurable_sG (G := F.map (sG G))).comp measurable_sG

lemma real_rho_Iic {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : F.real (rho F G ⁻¹' Iic u) = u := by
  haveI := nsc_map hS
  have h := pit (G := F.map (sG G)) hu
  rw [real_map (measurable_sG measurableSet_Iic)] at h
  exact h

lemma rho_atomless (u : ℝ) : F (rho F G ⁻¹' {u}) = 0 := by
  haveI := nsc_map hS
  have h := atomless (G := F.map (sG G)) u
  rw [Measure.map_apply measurable_sG (measurable_sG (measurableSet_singleton u))] at h
  exact h

end rank

lemma PS_eq_sG_map {t : ℝ} : PS F G (Ioi t) = sG (F.map (sG G)) t := by
  show F.real (sG G ⁻¹' Ioi t) = (F.map (sG G)).real (Ioi t)
  rw [real_map measurableSet_Ioi]

lemma rho_ge {lam : ℝ} {x : ℝ} (h : sG G x ≤ lam / 2) : PS F G (Ioi (lam / 2)) ≤ rho F G x := by
  rw [PS_eq_sG_map]; exact antitone_sG h

lemma rho_le {lam : ℝ} {x : ℝ} (h : lam / 2 ≤ sG G x) : rho F G x ≤ PS F G (Ioi (lam / 2)) := by
  rw [PS_eq_sG_map]; exact antitone_sG h

lemma InR_unique (hb : IsBets k b) {lam : ℝ} {x : ℝ} {i j : ℕ} (hi : i ∈ Finset.Icc 1 k)
    (hj : j ∈ Finset.Icc 1 k) (h1 : InR F G k b lam i x) (h2 : InR F G k b lam j x) : i = j := by
  by_contra hne
  have hi' := Finset.mem_Icc.1 hi
  have hj' := Finset.mem_Icc.1 hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases h2.1 with h3 | h3
    · omega
    · have := Tc_mono (F := F) (G := G) (lam := lam) hb (show i ≤ j - 1 by omega)
        (show j - 1 ≤ k by omega)
      linarith [h1.2]
  · rcases h1.1 with h3 | h3
    · omega
    · have := Tc_mono (F := F) (G := G) (lam := lam) hb (show j ≤ i - 1 by omega)
        (show i - 1 ≤ k by omega)
      linarith [h2.2]

lemma betaP_01 {lam : ℝ} (i : ℕ) (x : ℝ) : betaP F G k b lam i x = 0 ∨ betaP F G k b lam i x = 1 := by
  unfold betaP; split_ifs <;> simp

lemma betaP_cases {lam : ℝ} {x : ℝ} {m : ℕ} (h : betaP F G k b lam m x = 1) :
    (vv k b lam (m + 1) < sG G x ∧ sG G x < vv k b lam m) ∨
      (lam / 2 < sG G x ∧ InR F G k b lam m x) := by
  classical
  unfold betaP at h
  split_ifs at h with c1 c2
  · exact Or.inl c1
  · exact Or.inr c2
  · norm_num at h

lemma betaP_unique (hb : IsBets k b) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 k) (hj : j ∈ Finset.Icc 1 k) (h1 : betaP F G k b lam i x = 1)
    (h2 : betaP F G k b lam j x = 1) : i = j := by
  rcases betaP_cases h1 with a1 | a2 <;> rcases betaP_cases h2 with a3 | a4
  · by_contra hne; exact ioo_disjoint hb hlam hne a1.1 a1.2 a3.1 a3.2
  · have := vv_le_half hb hlam i; linarith [a1.2, a4.1]
  · have := vv_le_half hb hlam j; linarith [a2.1, a3.2]
  · exact InR_unique hb hi hj a2.2 a4.2

theorem exists_pure_betaStar (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hroot : PS F G (Ioi (lam / 2)) = ∑ i ∈ Finset.Icc 1 k,
      b i / (b i + 2) * PS F G (Ioo (vv k b lam (i + 1)) (vv k b lam i))) :
    ∃ β, IsBetaStar F G k b lam β ∧ IsPure k β := by
  classical
  have hm := measurable_sG (G := G)
  have hρ := measurable_rho (F := F) (G := G) hS
  have hTk : Tc F G k b lam k = PS F G (Ioi (lam / 2)) := by rw [hroot]; rfl
  have hP1 : PS F G (Ioi (lam / 2)) ≤ 1 := by
    unfold PS; exact measureReal_le_one
  have hTle : ∀ i, i ≤ k → Tc F G k b lam i ≤ PS F G (Ioi (lam / 2)) := fun i hi =>
    hTk ▸ Tc_mono hb hi le_rfl
  have hmeasR : ∀ i, MeasurableSet {x | InR F G k b lam i x} := by
    intro i
    have e : {x | InR F G k b lam i x} = ({x : ℝ | i = 1} ∪ {x | Tc F G k b lam (i - 1) < rho F G x})
        ∩ {x | rho F G x ≤ Tc F G k b lam i} := rfl
    rw [e]
    exact ((MeasurableSet.const (i = 1)).union (measurableSet_lt measurable_const hρ)).inter
      (measurableSet_le hρ measurable_const)
  have hmeasV : ∀ i, MeasurableSet {x | vv k b lam (i + 1) < sG G x ∧ sG G x < vv k b lam i} :=
    fun i => hm (measurableSet_Ioi.inter measurableSet_Iio)
  have hmeasB : ∀ i, MeasurableSet {x | lam / 2 < sG G x ∧ InR F G k b lam i x} :=
    fun i => (hm measurableSet_Ioi).inter (hmeasR i)
  have hβm : ∀ i, Measurable (betaP F G k b lam i) := fun i => by
    unfold betaP
    exact Measurable.ite (hmeasV i) measurable_const
      (Measurable.ite (hmeasB i) measurable_const measurable_const)
  have hstrat : IsStrat1 k (betaP F G k b lam) := by
    refine ⟨fun i _ => hβm i, fun x => ⟨fun i _ => ?_, ?_⟩⟩
    · rcases betaP_01 (F := F) (G := G) (k := k) (b := b) (lam := lam) i x with h | h <;>
        rw [h] <;> norm_num
    · exact sum_le_one_of_unique (fun i _ => betaP_01 i x)
        fun i hi j hj h1 h2 => betaP_unique hb hlam0.le hi hj h1 h2
  refine ⟨betaP F G k b lam, ⟨hstrat, ?_, ?_, ?_, ?_⟩, fun i _ x => betaP_01 i x⟩
  · intro x i _ h1 h2
    unfold betaP; rw [if_pos ⟨h1, h2⟩]
  · intro x h1 h2 i hi
    unfold betaP
    rw [if_neg, if_neg]
    · rintro ⟨h, -⟩; linarith
    · rintro ⟨-, h⟩
      have := vv_anti hb hlam0.le (Finset.mem_Icc.1 hi).1; linarith
  · intro x hx
    have hne : ((Finset.Icc 1 k).filter (fun i => rho F G x ≤ Tc F G k b lam i)).Nonempty :=
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk, le_rfl⟩, hTk ▸ rho_le hx.le⟩⟩
    set i0 := ((Finset.Icc 1 k).filter (fun i => rho F G x ≤ Tc F G k b lam i)).min' hne
    have hi0 := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hi0
    have hR : InR F G k b lam i0 x := by
      refine ⟨?_, hi0.2⟩
      by_cases h1 : i0 = 1
      · exact Or.inl h1
      · right
        by_contra hc
        push_neg at hc
        have hmem : i0 - 1 ∈ (Finset.Icc 1 k).filter (fun i => rho F G x ≤ Tc F G k b lam i) := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          have := Finset.mem_Icc.1 hi0.1
          exact ⟨⟨by omega, by omega⟩, hc⟩
        have := Finset.min'_le _ _ hmem
        have := (Finset.mem_Icc.1 hi0.1).1
        omega
    have hb0 : betaP F G k b lam i0 x = 1 := by
      unfold betaP
      rw [if_neg, if_pos ⟨hx, hR⟩]
      rintro ⟨-, h⟩; have := vv_le_half hb hlam0.le i0; linarith
    rw [Finset.sum_eq_single_of_mem i0 hi0.1 fun j hj hji => by
      rcases betaP_01 (F := F) (G := G) (k := k) (b := b) (lam := lam) j x with h | h
      · exact h
      · exact absurd (betaP_unique hb hlam0.le hj hi0.1 h hb0) hji, hb0]
  · intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have e : (fun x => betaP F G k b lam i x * (if lam / 2 < sG G x then (1 : ℝ) else 0)) =
        {x | lam / 2 < sG G x ∧ InR F G k b lam i x}.indicator 1 := by
      funext x
      unfold betaP
      by_cases h : lam / 2 < sG G x
      · rw [if_neg (by rintro ⟨-, h'⟩; have := vv_le_half hb hlam0.le i; linarith)]
        by_cases h2 : InR F G k b lam i x
        · simp [indicator, h, h2]
        · simp [indicator, h, h2]
      · simp [indicator, h]
    rw [e, integral_indicator_one (hmeasB i)]
    -- the bluff set has the measure of the rank interval
    have hsub1 : {x | lam / 2 < sG G x ∧ InR F G k b lam i x} ⊆ {x | InR F G k b lam i x} :=
      fun x hx => hx.2
    have hsub2 : {x | InR F G k b lam i x} ⊆
        {x | lam / 2 < sG G x ∧ InR F G k b lam i x} ∪ rho F G ⁻¹' {PS F G (Ioi (lam / 2))} := by
      intro x hx
      by_cases h : lam / 2 < sG G x
      · exact Or.inl ⟨h, hx⟩
      · right
        have a1 := rho_ge (F := F) (not_lt.1 h)
        have a2 := hTle i hi'.2
        simp only [mem_preimage, mem_singleton_iff]
        linarith [hx.2]
    have hnull : F.real (rho F G ⁻¹' {PS F G (Ioi (lam / 2))}) = 0 := by
      simp [Measure.real, rho_atomless hS]
    have m1 := measureReal_mono (μ := F) hsub1
    have m2 := le_trans (measureReal_mono (μ := F) hsub2) (measureReal_union_le _ _)
    rw [hnull, add_zero] at m2
    have hval : F.real {x | InR F G k b lam i x} =
        b i / (b i + 2) * PS F G (Ioo (vv k b lam (i + 1)) (vv k b lam i)) := by
      have hT1 : 0 ≤ Tc F G k b lam i := Tc_nonneg hb hi'.2
      have hT2 : Tc F G k b lam i ≤ 1 := le_trans (hTle i hi'.2) hP1
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hstep := Tc_succ (F := F) (G := G) (k := k) (b := b) (lam := lam) j
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        have e2 : {x | InR F G k b lam (0 + 1) x} = rho F G ⁻¹' Iic (Tc F G k b lam (0 + 1)) := by
          ext x; simp [InR]
        rw [e2, real_rho_Iic hS ⟨hT1, hT2⟩, hstep, Tc_zero, zero_add]
      · have hTj0 : 0 ≤ Tc F G k b lam j := Tc_nonneg hb (by omega)
        have hTj1 : Tc F G k b lam j ≤ Tc F G k b lam (j + 1) := Tc_mono hb (by omega) hi'.2
        have e2 : {x | InR F G k b lam (j + 1) x} =
            rho F G ⁻¹' Iic (Tc F G k b lam (j + 1)) \ rho F G ⁻¹' Iic (Tc F G k b lam j) := by
          ext x
          simp only [InR, mem_setOf_eq, mem_diff, mem_preimage, mem_Iic, not_le,
            Nat.add_sub_cancel]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · omega
            · exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨Or.inr h1, h2⟩
        rw [e2, measureReal_sdiff (preimage_mono (Iic_subset_Iic.2 hTj1))
          (hρ measurableSet_Iic), real_rho_Iic hS ⟨hT1, hT2⟩,
          real_rho_Iic hS ⟨hTj0, by linarith⟩, hstep]
        ring
    linarith

/-! ### The value in case (b) -/

/-- **Theorem `thm:bets` (b), complete.**  Under the hypotheses of part (b), for every minimiser
`λ*` of `Ũ` there are pure strategies `β` (as in the theorem) and `γ^{λ*}` forming an equilibrium;
so the game has the value `W₀ + Ũ(λ*)`, and neither player needs to randomise. -/
theorem thm_bets_b_value (hties : (F.prod G) {p : ℝ × ℝ | p.1 = p.2} = 0) [NullSingletonClass G]
    (hS : ∀ t, F (sG G ⁻¹' {t}) = 0) (hb : IsBets k b) (hk : 1 ≤ k) {lamStar : ℝ}
    (hls : lamStar ∈ Set.Icc (0 : ℝ) (b 1 + 2))
    (hmin : IsMinOn (Ut F G k b) (Set.Icc 0 (b 1 + 2)) lamStar) :
    ∃ β γ, IsBetaStar F G k b lamStar β ∧ IsPure k β ∧ IsGammaLam G k b lamStar γ ∧
      IsPure k γ ∧ IsStrat1 k β ∧ IsStrat2 k γ ∧
      W F G k b β γ = W0 F G + Ut F G k b lamStar ∧
      (∀ β', IsStrat1 k β' → W F G k b β' γ ≤ W0 F G + Ut F G k b lamStar) ∧
      (∀ γ', IsStrat2 k γ' → W0 F G + Ut F G k b lamStar ≤ W F G k b β γ') := by
  obtain ⟨hpos, hroot, heq⟩ := thm_bets_b hties hS hb hk hls hmin
  obtain ⟨β, hβ, hβp⟩ := exists_pure_betaStar hS hb hk hpos hroot
  obtain ⟨γ, hγ, hγp⟩ := exists_pure_gammaLam (G := G) hb hls.1
  obtain ⟨hW, h1, h2⟩ := heq β γ hβ hγ
  refine ⟨β, γ, hβ, hβp, hγ, hγp, hβ.1, fun i hi => ⟨(hγ i hi).1, (hγ i hi).2.1⟩, hW,
    fun β' hβ' => hW ▸ h1 β' hβ', fun γ' hγ' => hW ▸ h2 γ' hγ'⟩

/-- **Theorem `thm:bets` (b), `F = G`.**  If both hands have the distribution `G` without atoms,
the game has a pure equilibrium and its value is `V = K/(1+K)`, with `λ* = 2/(1+K)`. -/
theorem thm_bets_b_equal_value [NullSingletonClass G] (hb : IsBets k b) (hk : 1 ≤ k) :
    ∃ β γ, IsStrat1 k β ∧ IsPure k β ∧ IsGammaLam G k b (2 / (1 + Ksum k b)) γ ∧ IsPure k γ ∧
      IsStrat2 k γ ∧ W G G k b β γ = Ksum k b / (1 + Ksum k b) ∧
      (∀ β', IsStrat1 k β' → W G G k b β' γ ≤ Ksum k b / (1 + Ksum k b)) ∧
      (∀ γ', IsStrat2 k γ' → Ksum k b / (1 + Ksum k b) ≤ W G G k b β γ') := by
  obtain ⟨lam, hlam, hmin⟩ := exists_min_Ut (F := G) (G := G) hb hk
  obtain ⟨hties, hS, -, hl, hv⟩ := thm_bets_b_equal hb hk hlam hmin
  obtain ⟨β, γ, -, hβp, hγ, hγp, hβs, hγs, hW, h1, h2⟩ :=
    thm_bets_b_value hties hS hb hk hlam hmin
  rw [hv] at hW h1 h2
  rw [hl] at hγ
  exact ⟨β, γ, hβs, hβp, hγ, hγp, hγs, hW, h1, h2⟩

end VNGeneral.BetsBPure
