import KuhnLean.VNGeneral.BetsB

/-!
# The probability integral transform for `s(x) = G((x, ∞))`

For a probability measure `G` on `ℝ` without atoms, `s(Y)` with `Y ~ G` is uniform on `[0, 1]`:
`G(s ≤ t) = t` for `0 ≤ t ≤ 1` (`pit`).  Consequences used for `F = G` in Theorem `thm:bets` (b)
and for the pure strategies of part (b): `s(Y)` has no atoms, `G(s > t) = 1 - t` and
`G(a < s < c) = c - a`.  Also a level `q` with `G((q, ∞)) = t` exists for `0 < t < 1`.
-/

open MeasureTheory Set Filter Topology
open VNGeneral.BetsCommon VNGeneral.Bets VNGeneral.BetsB

noncomputable section

set_option linter.unusedSectionVars false

namespace VNGeneral.BetsPit

variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G]

lemma real_Ici_eq_Ioi (q : ℝ) : G.real (Ici q) = G.real (Ioi q) := by
  rw [real_Ici_eq]; simp [Measure.real]

/-- A level: for `0 < t < 1` there is `q` with `s(q) = t` and `s(x) > t` for `x < q`. -/
theorem level {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ q, sG G q = t ∧ ∀ x, x < q → t < sG G x := by
  classical
  set c : ENNReal := ENNReal.ofReal t with hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.2 ht0
  have hc1 : c < G univ := by rw [measure_univ, hc]; exact ENNReal.ofReal_lt_one.2 ht1
  set S : Set ℝ := {u | G (Ioi u) ≤ c} with hS
  have hup : ∀ u u', u ≤ u' → u ∈ S → u' ∈ S := fun u u' h hu =>
    le_trans (measure_mono (Ioi_subset_Ioi h)) hu
  have htop : Tendsto (fun u : ℝ => G (Ioi u)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := G) (s := fun u : ℝ => Ioi u)
      (fun u => measurableSet_Ioi.nullMeasurableSet) (fun u u' h => Ioi_subset_Ioi h)
      ⟨0, measure_ne_top _ _⟩
    have e : (⋂ u : ℝ, Ioi u) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨x, le_rfl⟩
    rw [e, measure_empty] at h
    exact h
  obtain ⟨t1, ht1'⟩ := (htop.eventually (gt_mem_nhds hc0)).exists
  have hSne : S.Nonempty := ⟨t1, ht1'.le⟩
  obtain ⟨t0, ht0'⟩ := ((tendsto_measure_Ici_atBot G).eventually (lt_mem_nhds hc1)).exists
  have hlow : ∀ u ∈ S, t0 ≤ u := by
    intro u hu
    by_contra h
    have : G (Ici t0) ≤ G (Ioi u) := measure_mono fun y hy => lt_of_lt_of_le (not_le.1 h) hy
    exact absurd (le_trans this hu) (not_le.2 ht0')
  have hbdd : BddBelow S := ⟨t0, fun u hu => hlow u hu⟩
  set q := sInf S with hq
  have hIoi : G (Ioi q) ≤ c := by
    have hmono : Monotone fun n : ℕ => Ioi (q + 1 / ((n : ℝ) + 1)) := by
      intro n n' h
      apply Ioi_subset_Ioi
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
      linarith
    have hlim := tendsto_measure_iUnion_atTop (μ := G) hmono
    have e : (⋃ n : ℕ, Ioi (q + 1 / ((n : ℝ) + 1))) = Ioi q := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨n, hn⟩; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
    rw [e] at hlim
    refine le_of_tendsto' hlim fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < q + 1 / ((n : ℝ) + 1) by
      linarith)
    exact hup a _ hlt.le ha
  have hnot : ∀ x, x < q → c < G (Ioi x) := by
    intro x hx
    have : x ∉ S := fun h => by have := csInf_le hbdd h; linarith
    simpa [hS] using this
  have hIci : c ≤ G (Ici q) := by
    have hanti : Antitone fun n : ℕ => Ioi (q - 1 / ((n : ℝ) + 1)) := by
      intro n n' h
      apply Ioi_subset_Ioi
      have : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
      linarith
    have hlim := tendsto_measure_iInter_atTop (μ := G)
      (fun n => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have e : (⋂ n : ℕ, Ioi (q - 1 / ((n : ℝ) + 1))) = Ici q := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_Ici]
      constructor
      · intro h
        by_contra hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
        have := h n; linarith
      · intro hx n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [e] at hlim
    refine ge_of_tendsto' hlim fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (hnot _ (by linarith)).le
  have hr1 : G.real (Ioi q) ≤ t := ENNReal.toReal_le_of_le_ofReal ht0.le hIoi
  have hr2 : t ≤ G.real (Ici q) := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hIci
  rw [real_Ici_eq_Ioi] at hr2
  refine ⟨q, le_antisymm hr1 hr2, fun x hx => ?_⟩
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht0.le (measure_ne_top _ _)).1 (hnot x hx)

lemma measurableSet_pre {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (sG G ⁻¹' A) :=
  measurable_sG hA

/-- **Probability integral transform.**  `G(s ≤ t) = t` for `0 ≤ t ≤ 1`. -/
theorem pit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.real (sG G ⁻¹' Iic t) = t := by
  have hmid : ∀ u, 0 < u → u < 1 → G.real (sG G ⁻¹' Iic u) = u := by
    intro u hu0 hu1
    obtain ⟨q, hq, hlt⟩ := level (G := G) hu0 hu1
    have h1 : Ioi q ⊆ sG G ⁻¹' Iic u := fun x hx => by
      simp only [mem_preimage, mem_Iic]; rw [← hq]; exact antitone_sG (le_of_lt hx)
    have h2 : sG G ⁻¹' Iic u ⊆ Ici q := fun x hx => by
      simp only [mem_preimage, mem_Iic] at hx
      by_contra h
      have := hlt x (not_le.1 h); linarith
    have a1 := measureReal_mono (μ := G) h1
    have a2 := measureReal_mono (μ := G) h2
    rw [real_Ici_eq_Ioi] at a2
    have : G.real (Ioi q) = u := hq
    linarith
  rcases ht with ⟨ht0, ht1⟩
  rcases ht1.lt_or_eq with ht1 | ht1
  · rcases ht0.lt_or_eq with ht0 | ht0
    · exact hmid t ht0 ht1
    · subst ht0
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hc
      push_neg at hc
      set e := min (G.real (sG G ⁻¹' Iic 0) / 2) (1 / 2) with he
      have he0 : 0 < e := lt_min (by linarith) (by norm_num)
      have he1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hsub : sG G ⁻¹' Iic 0 ⊆ sG G ⁻¹' Iic e := preimage_mono (Iic_subset_Iic.2 he0.le)
      have := measureReal_mono (μ := G) hsub
      rw [hmid e he0 he1] at this
      have : e ≤ G.real (sG G ⁻¹' Iic 0) / 2 := min_le_left _ _
      linarith
  · subst ht1
    have : sG G ⁻¹' Iic 1 = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact sG_le_one x
    rw [this, probReal_univ]

/-- `s(Y)` has no atoms. -/
theorem atomless (t : ℝ) : G (sG G ⁻¹' {t}) = 0 := by
  have hm : MeasurableSet (sG G ⁻¹' {t}) := measurableSet_pre (measurableSet_singleton t)
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  by_cases h : t ∈ Ioc (0 : ℝ) 1
  · refine le_of_forall_pos_le_add fun e he => ?_
    rw [zero_add]
    by_cases het : e ≤ t
    · have hsub : sG G ⁻¹' {t} ⊆ sG G ⁻¹' Iic t \ sG G ⁻¹' Iic (t - e) := by
        intro x hx
        simp only [mem_preimage, mem_singleton_iff] at hx
        simp only [mem_diff, mem_preimage, mem_Iic, hx, not_le]
        exact ⟨le_rfl, by linarith⟩
      have := measureReal_mono (μ := G) hsub
      rw [measureReal_sdiff (preimage_mono (Iic_subset_Iic.2 (by linarith)))
        (measurableSet_pre measurableSet_Iic), pit ⟨h.1.le, h.2⟩,
        pit ⟨by linarith, by linarith [h.2]⟩] at this
      linarith
    · have := measureReal_mono (μ := G) (preimage_mono (f := sG G) (singleton_subset_iff.2
        (mem_Iic.2 (le_refl t))))
      rw [pit ⟨h.1.le, h.2⟩] at this
      linarith
  · rw [mem_Ioc, not_and_or, not_lt, not_le] at h
    rcases h with h | h
    · rcases h.lt_or_eq with h | h
      · have : sG G ⁻¹' {t} = ∅ := by
          ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          intro e; have := sG_nonneg (G := G) x; linarith
        rw [this]; simp
      · subst h
        have := measureReal_mono (μ := G) (preimage_mono (f := sG G) (singleton_subset_iff.2
          (mem_Iic.2 (le_refl (0 : ℝ)))))
        rw [pit ⟨le_rfl, zero_le_one⟩] at this
        exact this
    · have : sG G ⁻¹' {t} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro e; have := sG_le_one (G := G) x; linarith
      rw [this]; simp

theorem real_Ioi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.real (sG G ⁻¹' Ioi t) = 1 - t := by
  rw [← compl_Iic, preimage_compl, measureReal_compl (measurableSet_pre measurableSet_Iic),
    probReal_univ, pit ht]

theorem real_Iio {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.real (sG G ⁻¹' Iio t) = t := by
  have e : sG G ⁻¹' Iic t = sG G ⁻¹' Iio t ∪ sG G ⁻¹' {t} := by
    rw [← preimage_union, Iio_union_right]
  have := pit (G := G) ht
  rw [e, measureReal_union (by
      rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩
      simp only [mem_preimage, mem_Iio, mem_singleton_iff] at h1 h2; linarith)
    (measurableSet_pre (measurableSet_singleton t))] at this
  have h0 : G.real (sG G ⁻¹' {t}) = 0 := by simp [Measure.real, atomless t]
  linarith

theorem real_Ioo {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    G.real (sG G ⁻¹' Ioo a c) = c - a := by
  rcases hac.lt_or_eq with hlt | heq
  · have e : sG G ⁻¹' Iio c = sG G ⁻¹' Iic a ∪ sG G ⁻¹' Ioo a c := by
      rw [← preimage_union]
      congr 1
      ext x; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
      constructor
      · intro h; by_cases h' : x ≤ a
        · exact Or.inl h'
        · exact Or.inr ⟨not_le.1 h', h⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    have := real_Iio (G := G) ⟨by linarith, hc⟩
    rw [e, measureReal_union (by
        rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩
        simp only [mem_preimage, mem_Iic, mem_Ioo] at h1 h2; linarith)
      (measurableSet_pre measurableSet_Ioo), pit ⟨ha, by linarith⟩] at this
    linarith
  · subst heq; simp

end VNGeneral.BetsPit
