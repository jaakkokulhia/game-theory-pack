import KuhnLean.VNGeneral.FgmNeg

/-!
# A sample enclosure for Theorem `thm:fgm`: `θ = -1`, `b = 1`

By exact rational evaluation of the cubics `p` and `q` and of `ζ`-bounds at two levels
`d_lo = 0.5490825 < d* < d_hi = 0.5490826`:
`d* = 0.5490…`, `a₀ = 0.1080…`, `a = 0.1827…`, `κ = 0.7417…` (digits truncated).
-/

namespace VNGeneral.FgmNegSample

open MeasureTheory Set VNGeneral.FgmDefs VNGeneral.FgmNegReply VNGeneral.FgmNegCubic
  VNGeneral.FgmNegZeta VNGeneral.FgmNeg

noncomputable section

/-- Enclosing the numbers of part (a) by signs of `p` and `q` at six points. -/
lemma enclose {θ b d a₀ a κ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} (S : RootSpec θ b d a₀ a κ) (h1 : 0 < t₁)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h4 : t₄ < d) (h5 : d < t₅) (h56 : t₅ < t₆)
    (h6 : t₆ ≤ 1) (s₁ : pfun θ b d t₁ < 0) (s₂ : 0 < pfun θ b d t₂) (s₃ : 0 < pfun θ b d t₃)
    (s₄ : pfun θ b d t₄ < 0) (s₅ : qfun θ b d t₅ < 0) (s₆ : 0 < qfun θ b d t₆) :
    t₁ ≤ a₀ ∧ a₀ < t₂ ∧ t₃ < a ∧ a ≤ t₄ ∧ t₅ ≤ κ ∧ κ < t₆ := by
  obtain ⟨_, _, _, _, hiff, _, _, hκiff⟩ := S
  have ev : ∀ t, t < d → Δd θ b d t = pfun θ b d t := fun t ht => by simp [Δd, ht]
  have ev' : ∀ t, d < t → Δd θ b d t = qfun θ b d t := fun t ht => by
    simp [Δd, not_lt.mpr ht.le]
  have i2 := (hiff t₂ (by linarith) (by linarith)).mp (by rw [ev t₂ (by linarith)]; exact s₂)
  have i3 := (hiff t₃ (by linarith) (by linarith)).mp (by rw [ev t₃ (by linarith)]; exact s₃)
  have n1 : ¬ (a₀ < t₁ ∧ t₁ < a) := fun h => by
    have := (hiff t₁ h1 (by linarith)).mpr h; rw [ev t₁ (by linarith)] at this; linarith
  have n4 : ¬ (a₀ < t₄ ∧ t₄ < a) := fun h => by
    have := (hiff t₄ (by linarith) h4).mpr h; rw [ev t₄ h4] at this; linarith
  have n5 : ¬ κ < t₅ := fun h => by
    have := (hκiff t₅ h5 (by linarith)).mpr h; rw [ev' t₅ h5] at this; linarith
  have i6 := (hκiff t₆ (by linarith) h6).mp (by rw [ev' t₆ (by linarith)]; exact s₆)
  refine ⟨?_, i2.1, i3.2, ?_, not_lt.mp n5, i6⟩
  · by_contra h; push Not at h; exact n1 ⟨h, by linarith [i2.2]⟩
  · by_contra h; push Not at h; exact n4 ⟨by linarith [i2.1], h⟩

lemma ell_bounds {θ b d a₀ a κ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} (hθ1 : |θ| ≤ 1) (hb : 0 ≤ b)
    (hd : d ∈ Icc (0:ℝ) 1) (h1 : 0 < t₁) (h6 : t₆ ≤ 1) (h4 : t₄ ≤ 1) (h5 : 0 ≤ t₅)
    (E : t₁ ≤ a₀ ∧ a₀ < t₂ ∧ t₃ < a ∧ a ≤ t₄ ∧ t₅ ≤ κ ∧ κ < t₆) (h23 : t₂ < t₃) :
    b * P θ d t₆ 1 - (b + 2) * P θ d t₁ t₄ ≤ ell θ b a₀ a κ d ∧
      ell θ b a₀ a κ d ≤ b * P θ d t₅ 1 - (b + 2) * P θ d t₂ t₃ := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E
  have n1 := P_nonneg hθ1 hd h1.le e1 (by linarith)
  have n2 := P_nonneg hθ1 hd (by linarith) e4 (by linarith)
  have n3 := P_nonneg hθ1 hd (by linarith) e6.le h6
  have n4 := P_nonneg hθ1 hd (by linarith) e5 (by linarith)
  have n5 := P_nonneg hθ1 hd (by linarith) e2.le (by linarith)
  have n6 := P_nonneg hθ1 hd (by linarith) e3.le (by linarith)
  have q1 := P_add θ d κ t₆ 1
  have q2 := P_add θ d t₁ a₀ a
  have q3 := P_add θ d t₁ a t₄
  have q4 := P_add θ d t₅ κ 1
  have q5 := P_add θ d a₀ t₂ a
  have q6 := P_add θ d t₂ t₃ a
  unfold ell
  constructor <;> nlinarith

/-- **Sample enclosure** (`θ = -1`, `b = 1`): `0.5490 ≤ d* < 0.5491`, `0.1080 ≤ a₀ < 0.1081`,
`0.1827 ≤ a < 0.1828`, `0.7417 ≤ κ < 0.7418`. -/
theorem fgm_sample :
    (5490 / 10000 ≤ dstar (-1) 1 ∧ dstar (-1) 1 < 5491 / 10000) ∧
    (1080 / 10000 ≤ a₀s (-1) 1 ∧ a₀s (-1) 1 < 1081 / 10000) ∧
    (1827 / 10000 ≤ as (-1) 1 ∧ as (-1) 1 < 1828 / 10000) ∧
    (7417 / 10000 ≤ κs (-1) 1 ∧ κs (-1) 1 < 7418 / 10000) := by
  have hθ : (-1:ℝ) ≤ -1 := le_rfl
  have hθ0 : (-1:ℝ) < 0 := by norm_num
  have hb : (0:ℝ) < 1 := one_pos
  have hθ1 : |(-1:ℝ)| ≤ 1 := by norm_num
  set dlo : ℝ := 219633 / 400000 with hdlo
  set dhi : ℝ := 2745413 / 5000000 with hdhi
  have Slo := rt_spec hθ hθ0 hb (by norm_num : (0:ℝ) < dlo) (by norm_num)
  have Shi := rt_spec hθ hθ0 hb (by norm_num : (0:ℝ) < dhi) (by norm_num)
  have Elo := enclose Slo (t₁ := 1080956291 / 10000000000) (t₂ := 270239073 / 2500000000)
    (t₃ := 456764479 / 2500000000) (t₄ := 1827057917 / 10000000000)
    (t₅ := 11868507 / 16000000) (t₆ := 1854454219 / 2500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [pfun, A, C]) (by norm_num [pfun, A, C]) (by norm_num [pfun, A, C])
    (by norm_num [pfun, A, C]) (by norm_num [qfun, A, C]) (by norm_num [qfun, A, C])
  have Ehi := enclose Shi (t₁ := 1080946459 / 10000000000) (t₂ := 54047323 / 500000000)
    (t₃ := 913534159 / 5000000000) (t₄ := 1827068319 / 10000000000)
    (t₅ := 7417817403 / 10000000000) (t₆ := 1854454351 / 2500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [pfun, A, C]) (by norm_num [pfun, A, C]) (by norm_num [pfun, A, C])
    (by norm_num [pfun, A, C]) (by norm_num [qfun, A, C]) (by norm_num [qfun, A, C])
  have Blo := ell_bounds hθ1 hb.le (by norm_num : dlo ∈ Icc (0:ℝ) 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) Elo (by norm_num)
  have Bhi := ell_bounds hθ1 hb.le (by norm_num : dhi ∈ Icc (0:ℝ) 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) Ehi (by norm_num)
  have zlo : 0 < ζ (-1) 1 dlo := by
    rw [ζ_eq_ell]
    refine lt_of_lt_of_le ?_ Blo.1
    norm_num [P, g]
  have zhi : ζ (-1) 1 dhi < 0 := by
    rw [ζ_eq_ell]
    refine lt_of_le_of_lt Bhi.2 ?_
    norm_num [P, g]
  obtain ⟨hd, hzd⟩ := dstar_spec hθ hθ0 hb
  have hanti := ζ_strictAntiOn hθ hθ0 hb
  have hlo : dlo < dstar (-1) 1 := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with e | e
    · rw [e] at hzd; linarith
    · have := hanti hd ⟨by norm_num, by norm_num⟩ e; linarith
  have hhi : dstar (-1) 1 < dhi := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with e | e
    · rw [← e] at hzd; linarith
    · have := hanti ⟨by norm_num, by norm_num⟩ hd e; linarith
  obtain ⟨Sst, hltst, _, _⟩ := star_facts hθ hθ0 hb
  have M1 := spec_mono hθ1 hb (by norm_num) hlo hd.2 Slo Sst
  have M2 := spec_mono hθ1 hb hd.1 hhi (by norm_num) Sst Shi
  have hltlo : a₀f (-1) 1 dlo < af (-1) 1 dlo := by linarith [Elo.2.1, Elo.2.2.1]
  obtain ⟨M1a, M1b⟩ := M1.1 hltlo
  obtain ⟨M2a, M2b⟩ := M2.1 hltst
  obtain ⟨_, l2, l3, _, l5, _⟩ := Elo
  obtain ⟨h1, _, _, h4, _, h6⟩ := Ehi
  have hlo' : (219633:ℝ) / 400000 < dstar (-1) 1 := hlo
  have hhi' : dstar (-1) 1 < (2745413:ℝ) / 5000000 := hhi
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : a₀f (-1) 1 dhi ≤ a₀s (-1) 1 := M2a
    linarith
  · have : a₀s (-1) 1 ≤ a₀f (-1) 1 dlo := M1a
    linarith
  · have : af (-1) 1 dlo ≤ as (-1) 1 := M1b
    linarith
  · have : as (-1) 1 ≤ af (-1) 1 dhi := M2b
    linarith
  · have : κf (-1) 1 dlo ≤ κs (-1) 1 := M1.2
    linarith
  · have : κs (-1) 1 ≤ κf (-1) 1 dhi := M2.2
    linarith

end

end VNGeneral.FgmNegSample
