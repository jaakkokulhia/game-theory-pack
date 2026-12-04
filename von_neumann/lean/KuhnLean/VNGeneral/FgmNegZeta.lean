import KuhnLean.VNGeneral.FgmNegCubic

/-!
# Theorem `thm:fgm`(b): the second player's indifference function `ζ`

With `a₀(d)`, `a(d)`, `κ(d)` the numbers of part (a) (chosen once and for all),
`ζ(d) = b(1-κ)(1-θ(1-2d)κ) - (b+2)(a-a₀)(1+θ(1-2d)(1-a-a₀))` is continuous and strictly
decreasing on `(0,1)`, positive near `0` and negative near `1`, and has exactly one zero `d*`.
-/

namespace VNGeneral.FgmNegZeta

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmNegReply
  VNGeneral.FgmNegCubic

noncomputable section

/-! ### Choice of the numbers of part (a) -/

lemma exists_spec {θ b d : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) (hd0 : 0 < d)
    (hd1 : d < 1) : ∃ t : ℝ × ℝ × ℝ, RootSpec θ b d t.1 t.2.1 t.2.2 := by
  obtain ⟨a₀, a, κ, hs, -⟩ := fgm_a hθ hθ0 hb hd0 hd1
  exact ⟨(a₀, a, κ), hs⟩

open Classical in
/-- The numbers `(a₀, a, κ)` of part (a) for the level `d`. -/
def rt (θ b d : ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ t : ℝ × ℝ × ℝ, RootSpec θ b d t.1 t.2.1 t.2.2 then h.choose else (0, 0, 0)

def a₀f (θ b d : ℝ) : ℝ := (rt θ b d).1
def af (θ b d : ℝ) : ℝ := (rt θ b d).2.1
def κf (θ b d : ℝ) : ℝ := (rt θ b d).2.2

lemma rt_spec {θ b d : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) (hd0 : 0 < d)
    (hd1 : d < 1) : RootSpec θ b d (a₀f θ b d) (af θ b d) (κf θ b d) := by
  have h := exists_spec hθ hθ0 hb hd0 hd1
  unfold a₀f af κf rt
  simp only [h, dite_true]
  exact h.choose_spec

/-- The function `ζ` of Theorem `thm:fgm`(b). -/
def ζ (θ b d : ℝ) : ℝ :=
  b * (1 - κf θ b d) * (1 - θ * (1 - 2 * d) * κf θ b d) -
    (b + 2) * (af θ b d - a₀f θ b d) * (1 + θ * (1 - 2 * d) * (1 - af θ b d - a₀f θ b d))

lemma ζ_eq_ell (θ b d : ℝ) : ζ θ b d = ell θ b (a₀f θ b d) (af θ b d) (κf θ b d) d := by
  unfold ζ ell P g; ring

/-! ### Elementary bounds -/

lemma abs_mul3_le {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u * v * w| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have := mul_le_mul hu hv (abs_nonneg _) zero_le_one
  have := mul_le_mul (le_trans this (by norm_num)) hw (abs_nonneg _) zero_le_one
  linarith

lemma one_add_mul3_nonneg {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    0 ≤ 1 + u * v * w := by
  linarith [neg_abs_le (u * v * w), abs_mul3_le hu hv hw]

lemma mul3_le_one {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    u * v * w ≤ 1 := le_trans (le_abs_self _) (abs_mul3_le hu hv hw)

lemma abs_one_sub_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |1 - 2 * x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

lemma C_anti {θ d d' x : ℝ} (hθ1 : |θ| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd0 : 0 ≤ d)
    (hdd : d ≤ d') (hd1 : d' ≤ 1) : C θ d' x ≤ C θ d x := by
  have e : C θ d' x - C θ d x = -(d' - d) * (1 + θ * (1 - 2 * x) * (1 - d - d')) := by
    unfold C; ring
  have : 0 ≤ 1 + θ * (1 - 2 * x) * (1 - d - d') :=
    one_add_mul3_nonneg hθ1 (abs_one_sub_two_mul_le hx0 hx1)
      (by rw [abs_le]; constructor <;> linarith)
  nlinarith

lemma pfun_mono {θ b d d' x : ℝ} (hθ1 : |θ| ≤ 1) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hd0 : 0 ≤ d) (hdd : d ≤ d') (hd1 : d' ≤ 1) : pfun θ b d x ≤ pfun θ b d' x := by
  have := C_anti hθ1 hx0 hx1 hd0 hdd hd1
  unfold pfun; nlinarith

lemma qfun_anti {θ b d d' x : ℝ} (hθ1 : |θ| ≤ 1) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hd0 : 0 ≤ d) (hdd : d ≤ d') (hd1 : d' ≤ 1) : qfun θ b d' x ≤ qfun θ b d x := by
  have := C_anti hθ1 hx0 hx1 hd0 hdd hd1
  unfold qfun; nlinarith

/-- `I(d) ⊆ I(d')` and `κ(d) ≤ κ(d')` for `d < d'`. -/
lemma spec_mono {θ b d d' a₀ a κ a₀' a' κ' : ℝ} (hθ1 : |θ| ≤ 1) (hb : 0 < b) (hd0 : 0 < d)
    (hdd : d < d') (hd1 : d' < 1) (S : RootSpec θ b d a₀ a κ) (S' : RootSpec θ b d' a₀' a' κ') :
    (a₀ < a → a₀' ≤ a₀ ∧ a ≤ a') ∧ κ ≤ κ' := by
  obtain ⟨h0, h01, had, _, hiff, hκd, hκ1, hκiff⟩ := S
  obtain ⟨h0', h01', had', _, hiff', hκd', hκ1', hκiff'⟩ := S'
  have hsub : ∀ x, a₀ < x → x < a → a₀' < x ∧ x < a' := by
    intro x hx1 hx2
    have hx0 : 0 < x := by linarith
    have hxd : x < d := by linarith
    have hpos := (hiff x hx0 hxd).mpr ⟨hx1, hx2⟩
    simp only [Δd, hxd, ↓reduceIte] at hpos
    have hxd' : x < d' := by linarith
    refine (hiff' x hx0 hxd').mp ?_
    simp only [Δd, hxd', ↓reduceIte]
    linarith [pfun_mono (b := b) hθ1 hb hx0.le (by linarith) hd0.le hdd.le hd1.le]
  refine ⟨fun hlt => ⟨?_, ?_⟩, ?_⟩
  · by_contra h
    push Not at h
    have hm : a₀ < min a a₀' := lt_min hlt h
    have := hsub ((a₀ + min a a₀') / 2) (by linarith) (by linarith [min_le_left a a₀'])
    linarith [min_le_right a a₀']
  · by_contra h
    push Not at h
    have hm : max a₀ a' < a := max_lt hlt h
    have := hsub ((max a₀ a' + a) / 2) (by linarith [le_max_left a₀ a']) (by linarith)
    linarith [le_max_right a₀ a']
  · by_contra h
    push Not at h
    set x := (κ' + κ) / 2 with hx
    have hdκ' : d' < κ' := lt_of_le_of_lt (le_max_left _ _) hκd'
    have hdκ : d < κ := lt_of_le_of_lt (le_max_left _ _) hκd
    have h1 := (hκiff' x (by linarith) (by linarith)).mpr (by linarith)
    have h2 : ¬ (0 < Δd θ b d x) := fun hc => by
      have := (hκiff x (by linarith) (by linarith)).mp hc; linarith
    have hnx : ¬ x < d := by linarith
    have hnx' : ¬ x < d' := by linarith
    simp only [Δd, hnx, hnx', ↓reduceIte] at h1 h2
    have := qfun_anti (b := b) hθ1 hb (x := x) (by linarith) (by linarith) hd0.le hdd.le hd1.le
    linarith

/-! ### Monotonicity -/

lemma P_kappa_strict {θ y y' κ : ℝ} (hθ0 : θ < 0) (hyy : y < y') (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    P θ y' κ 1 < P θ y κ 1 := by
  have e : P θ y' κ 1 - P θ y κ 1 = 2 * θ * g κ * (y' - y) := by unfold P g; ring
  have hg : 0 < g κ := by unfold g; nlinarith
  have : 2 * θ * g κ * (y' - y) < 0 := by
    have := mul_pos hg (by linarith : (0:ℝ) < y' - y)
    nlinarith
  linarith

lemma P_interval_mono_y {θ y y' u v : ℝ} (hθ0 : θ < 0) (hyy : y ≤ y') (huv : u ≤ v)
    (hsum : u + v ≤ 1) : P θ y u v ≤ P θ y' u v := by
  have e : P θ y' u v - P θ y u v = -2 * θ * (y' - y) * ((v - u) * (1 - u - v)) := by
    unfold P g; ring
  have : 0 ≤ (v - u) * (1 - u - v) := mul_nonneg (by linarith) (by linarith)
  have : 0 ≤ -2 * θ * (y' - y) := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ -2 * θ) (by linarith : (0:ℝ) ≤ y' - y)
    linarith
  nlinarith

/-- `ζ` is strictly decreasing on `(0,1)`. -/
theorem ζ_strictAntiOn {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    StrictAntiOn (ζ θ b) (Ioo 0 1) := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  intro d hd d' hd' hdd
  have S := rt_spec hθ hθ0 hb hd.1 hd.2
  have S' := rt_spec hθ hθ0 hb hd'.1 hd'.2
  obtain ⟨hI, hκ⟩ := spec_mono hθ1 hb hd.1 hdd hd'.2 S S'
  rw [ζ_eq_ell, ζ_eq_ell]
  set a₀ := a₀f θ b d; set a := af θ b d; set κ := κf θ b d
  set a₀' := a₀f θ b d'; set a' := af θ b d'; set κ' := κf θ b d'
  obtain ⟨h0, h01, had, hsum, -, hκd, hκ1, -⟩ := S
  obtain ⟨h0', h01', had', hsum', -, hκd', hκ1', -⟩ := S'
  have hdy : d' ∈ Icc (0:ℝ) 1 := ⟨hd'.1.le, hd'.2.le⟩
  have hdy0 : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le, hd.2.le⟩
  have hκ0 : 0 < κ := lt_of_le_of_lt (le_max_left _ _) hκd |>.trans' hd.1
  -- the first term decreases strictly
  have F1 : P θ d' κ' 1 ≤ P θ d' κ 1 := by
    have := P_nonneg hθ1 hdy hκ0.le hκ hκ1'.le
    have e := P_add θ d' κ κ' 1
    linarith
  have F2 := P_kappa_strict (y := d) (y' := d') hθ0 hdd hκ0 hκ1
  -- the second term increases
  have F3 := P_interval_mono_y (y := d) (y' := d') hθ0 hdd.le h01' hsum'
  have F4 : P θ d a₀ a ≤ P θ d a₀' a' := by
    rcases eq_or_lt_of_le h01 with h | h
    · rw [h, P_self]; exact P_nonneg hθ1 hdy0 h0' h01' (by linarith)
    · obtain ⟨ha₀, ha⟩ := hI h
      have e1 := P_add θ d a₀' a₀ a'
      have e2 := P_add θ d a₀ a a'
      have := P_nonneg hθ1 hdy0 h0' ha₀ (by linarith)
      have := P_nonneg hθ1 hdy0 (by linarith) ha (by linarith)
      linarith
  unfold ell
  have := mul_lt_mul_of_pos_left (lt_of_le_of_lt F1 F2) hb
  have := mul_le_mul_of_nonneg_left (le_trans F4 F3) (by linarith : (0:ℝ) ≤ b + 2)
  linarith

/-! ### Signs near the ends -/

lemma A_ge_one {θ x : ℝ} (hθ0 : θ < 0) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : 1 ≤ A θ x := by
  have e : A θ x - 1 = (1 - 2 * x) * (1 - 2 * θ * (x * (1 - x))) := by unfold A; ring
  have : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have : 0 ≤ 1 - 2 * θ * (x * (1 - x)) := by nlinarith
  nlinarith

/-- `ζ` is positive near `0`. -/
theorem ζ_pos_near_zero {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    ∃ δ > 0, ∀ d ∈ Ioo 0 δ, 0 < ζ θ b d := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have Sh := rt_spec hθ hθ0 hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  set K := κf θ b (1/2) with hK
  have hK1 : K < 1 := Sh.2.2.2.2.2.2.1
  set δ := min (1/2) (b * (1 - K) ^ 2 / (2 * (b + 2))) with hδ
  have hpos : 0 < b * (1 - K) ^ 2 / (2 * (b + 2)) := by
    apply div_pos (mul_pos hb (by nlinarith)) (by linarith)
  refine ⟨δ, lt_min (by norm_num) hpos, fun d hd => ?_⟩
  have hd2 : d < 1/2 := lt_of_lt_of_le hd.2 (min_le_left _ _)
  have hdδ : d < b * (1 - K) ^ 2 / (2 * (b + 2)) := lt_of_lt_of_le hd.2 (min_le_right _ _)
  have S := rt_spec hθ hθ0 hb hd.1 (by linarith)
  have hκK : κf θ b d ≤ K := (spec_mono hθ1 hb hd.1 hd2 (by norm_num) S Sh).2
  rw [ζ_eq_ell]
  obtain ⟨h0, h01, had, hsum, -, hκd, hκ1, -⟩ := S
  set a₀ := a₀f θ b d; set a := af θ b d; set κ := κf θ b d
  have hκ0 : 0 < κ := lt_of_le_of_lt (le_max_left _ _) hκd |>.trans' hd.1
  have hdy : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le, by linarith⟩
  have h12 : |1 - 2 * d| ≤ 1 := abs_one_sub_two_mul_le hdy.1 hdy.2
  -- `Pr(X>κ | d) ≥ (1-K)²`
  have T1 : (1 - K) ^ 2 ≤ P θ d κ 1 := by
    have e : P θ d κ 1 = (1 - κ) * (1 - θ * (1 - 2 * d) * κ) := by unfold P g; ring
    have : θ * (1 - 2 * d) ≤ 1 := by
      have := mul3_le_one hθ1 h12 (by norm_num : |(1:ℝ)| ≤ 1); linarith
    have : 1 - κ ≤ 1 - θ * (1 - 2 * d) * κ := by nlinarith
    rw [e]; nlinarith
  -- `Pr(a₀<X<a | d) ≤ 2d`
  have T2 : P θ d a₀ a ≤ 2 * d := by
    have e : P θ d a₀ a = (a - a₀) * (1 + θ * (1 - 2 * d) * (1 - a - a₀)) := by
      unfold P g; ring
    have : θ * (1 - 2 * d) * (1 - a - a₀) ≤ 1 :=
      mul3_le_one hθ1 h12 (by rw [abs_le]; constructor <;> linarith)
    rw [e]; nlinarith
  unfold ell
  have hd' : (b + 2) * (2 * d) < b * (1 - K) ^ 2 := by
    rw [lt_div_iff₀ (by linarith)] at hdδ; linarith
  nlinarith

/-- `ζ` is negative near `1`. -/
theorem ζ_neg_near_one {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    ∃ δ > 0, ∀ d ∈ Ioo (1 - δ) 1, ζ θ b d < 0 := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine ⟨1 / (2 * (b + 2)), by positivity, fun d hd => ?_⟩
  have hsmall : 2 * (b + 2) * (1 - d) < 1 := by
    have := hd.1
    rw [sub_lt_comm, lt_div_iff₀ (by linarith)] at this
    linarith
  have hd34 : 3 / 4 < d := by nlinarith
  have hd0 : 0 < d := by linarith
  have S := rt_spec hθ hθ0 hb hd0 hd.2
  rw [ζ_eq_ell]
  obtain ⟨h0, h01, had, hsum, hiff, hκd, hκ1, -⟩ := S
  set a₀ := a₀f θ b d; set a := af θ b d; set κ := κf θ b d
  have hdy : d ∈ Icc (0:ℝ) 1 := ⟨hd0.le, hd.2.le⟩
  have h12 : |1 - 2 * d| ≤ 1 := abs_one_sub_two_mul_le hdy.1 hdy.2
  -- every hand in `(0, 1/2)` bets
  have hbet : ∀ x, 0 < x → x < 1/2 → a₀ < x ∧ x < a := by
    intro x hx0 hx
    have hxd : x < d := by linarith
    refine (hiff x hx0 hxd).mp ?_
    simp only [Δd, hxd, ↓reduceIte, pfun]
    have hA := A_ge_one hθ0 hx0.le hx.le
    have hC : C θ d x ≤ 2 * (1 - d) := by
      unfold C
      have : -1 ≤ θ * (1 - 2 * x) * d := by
        have := abs_mul3_le hθ1 (abs_one_sub_two_mul_le hx0.le (by linarith))
          (by rw [abs_le]; constructor <;> linarith [hd.2] : |d| ≤ 1)
        linarith [neg_abs_le (θ * (1 - 2 * x) * d)]
      have h1d : 0 ≤ 1 - d := by linarith [hd.2]
      have := mul_le_mul_of_nonneg_left (by linarith : 1 - θ * (1 - 2 * x) * d ≤ 2) h1d
      linarith
    nlinarith
  have ha₀ : a₀ = 0 := by
    by_contra h
    have hpos : 0 < a₀ := lt_of_le_of_ne h0 (Ne.symm h)
    have := hbet (min a₀ (1/4)) (lt_min hpos (by norm_num)) (by
      linarith [min_le_right a₀ (1/4)])
    linarith [min_le_left a₀ (1/4)]
  have ha : 1 / 2 ≤ a := by
    by_contra h
    push Not at h
    have := hbet ((a + 1/2) / 2) (by linarith) (by linarith)
    linarith
  -- `Pr(a₀<X<a | d) ≥ 1/4`
  have T1 : 1 / 4 ≤ P θ d a₀ a := by
    rw [ha₀]
    have e := P_add θ d 0 (1/2) a
    have := P_nonneg hθ1 hdy (by norm_num : (0:ℝ) ≤ 1/2) ha (by linarith)
    have : P θ d 0 (1/2) = 1 / 2 + θ * (1 - 2 * d) / 4 := by unfold P g; ring
    have : -1 ≤ θ * (1 - 2 * d) := by
      have := abs_mul3_le hθ1 h12 (by norm_num : |(1:ℝ)| ≤ 1)
      linarith [neg_abs_le (θ * (1 - 2 * d) * 1)]
    linarith
  -- `Pr(X>κ | d) ≤ 2(1-d)`
  have T2 : P θ d κ 1 ≤ 2 * (1 - d) := by
    have hdκ : d < κ := lt_of_le_of_lt (le_max_left _ _) hκd
    have e := P_add θ d d κ 1
    have := P_nonneg hθ1 hdy hd0.le hdκ.le hκ1.le
    have : P θ d d 1 = (1 - d) * (1 - θ * (1 - 2 * d) * d) := by unfold P g; ring
    have : -1 ≤ θ * (1 - 2 * d) * d := by
      have := abs_mul3_le hθ1 h12 (by rw [abs_le]; constructor <;> linarith : |d| ≤ 1)
      linarith [neg_abs_le (θ * (1 - 2 * d) * d)]
    nlinarith
  unfold ell
  have h1 : b * P θ d κ 1 ≤ b * (2 * (1 - d)) := mul_le_mul_of_nonneg_left T2 hb.le
  have h2 : (b + 2) * (1 / 4) ≤ (b + 2) * P θ d a₀ a :=
    mul_le_mul_of_nonneg_left T1 (by linarith)
  have h3 : 8 * b * (1 - d) < b + 2 := by nlinarith
  nlinarith

/-! ### Continuity, through an integral representation -/

/-- The integrand `1[Δ_d(x) > 0] · callGain(x,d) · h(x,d)`. -/
def Fz (θ b d x : ℝ) : ℝ := (if 0 < Δd θ b d x then (1:ℝ) else 0) * (callGain b x d * h θ x d)

lemma ae_ne_μ (c : ℝ) : ∀ᵐ x ∂μ, x ≠ c := by
  unfold μ
  refine ae_restrict_of_ae ?_
  have := (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp (measure_singleton c)
  filter_upwards [this] with x hx
  simpa using hx

lemma ae_mem_μ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := by
  unfold μ; exact ae_restrict_mem measurableSet_Icc

/-- `ζ(d)` equals the integral of `Fz`, for `0 < d < 1`; so it does not depend on the choice of
the numbers of part (a). -/
lemma ell_eq_integral {θ b d a₀ a κ : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (S : RootSpec θ b d a₀ a κ) : ell θ b a₀ a κ d = ∫ x, Fz θ b d x ∂μ := by
  obtain ⟨h0, h01, had, _, hiff, hκd, hκ1, hκiff⟩ := S
  have hdκ : d < κ := lt_of_le_of_lt (le_max_left _ _) hκd
  have hz : z θ b (betS a₀ a κ) d = ell θ b a₀ a κ d := by
    rw [z_betS θ b h0 h01 (by linarith) hκ1.le ⟨hd0.le, hd1.le⟩, min_eq_right had.le,
      max_eq_right h01, max_eq_left hdκ.le, P_self, ell]
    ring
  rw [← hz, z]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_μ, ae_ne_μ 0, ae_ne_μ d] with x hx hx0 hxd
  unfold Fz
  congr 1
  have hx0' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  unfold betS
  rcases lt_or_gt_of_ne hxd with hlt | hgt
  · have hκx : ¬ κ < x := by linarith
    by_cases hc : a₀ < x ∧ x < a
    · simp [hc, (hiff x hx0' hlt).mpr hc]
    · have : ¬ 0 < Δd θ b d x := fun h => hc ((hiff x hx0' hlt).mp h)
      simp [hc, hκx, this]
  · have hn : ¬ (a₀ < x ∧ x < a) := fun h => by linarith [h.2]
    by_cases hc : κ < x
    · simp [hc, (hκiff x hgt hx.2).mpr hc]
    · have : ¬ 0 < Δd θ b d x := fun h => hc ((hκiff x hgt hx.2).mp h)
      simp [hn, hc, this]

lemma cub_zeros_finite {c₃ c₂ c₁ c₀ : ℝ} (hc : c₃ ≠ 0) :
    {x : ℝ | cub c₃ c₂ c₁ c₀ x = 0}.Finite := by
  classical
  set p : Polynomial ℝ := Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2
    + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ with hp
  have hcoeff : p.coeff 3 = c₃ := by simp [hp]
  have hp0 : p ≠ 0 := fun h => hc (by rw [← hcoeff, h, Polynomial.coeff_zero])
  refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
    Polynomial.IsRoot.def]
  simpa [hp, cub] using hx

lemma ind_mul_continuousAt {f k : ℝ → ℝ} {d₀ : ℝ} (hf : ContinuousAt f d₀) (hf0 : f d₀ ≠ 0)
    (hk : ContinuousAt k d₀) :
    ContinuousAt (fun d => (if 0 < f d then (1:ℝ) else 0) * k d) d₀ := by
  rcases lt_or_gt_of_ne hf0 with hneg | hpos
  · have hev : ∀ᶠ d in 𝓝 d₀, f d < 0 := hf.eventually_lt continuousAt_const hneg
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hev] with d hd
    simp [not_lt.mpr hd.le]
  · have hev : ∀ᶠ d in 𝓝 d₀, 0 < f d := continuousAt_const.eventually_lt hf hpos
    refine hk.congr ?_
    filter_upwards [hev] with d hd
    simp [hd]

lemma measurable_Δd (θ b d : ℝ) : Measurable (fun x => Δd θ b d x) := by
  unfold Δd
  refine Measurable.ite measurableSet_Iio ?_ ?_
  · exact (by unfold pfun A C; fun_prop : Continuous fun x => pfun θ b d x).measurable
  · exact (by unfold qfun A C; fun_prop : Continuous fun x => qfun θ b d x).measurable

lemma continuousAt_integral_Fz {θ b d₀ : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b)
    (hd₀ : d₀ ∈ Ioo (0:ℝ) 1) : ContinuousAt (fun d => ∫ x, Fz θ b d x ∂μ) d₀ := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine continuousAt_of_dominated (bound := fun _ => 2 * (b + 2)) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun d => ?_
    refine Measurable.aestronglyMeasurable ?_
    unfold Fz callGain
    refine (Measurable.ite (measurableSet_lt measurable_const (measurable_Δd θ b d))
      measurable_const measurable_const).mul ?_
    refine (((measurable_sgn_left d).const_mul _).sub_const _).mul ?_
    exact (by unfold h; fun_prop : Continuous fun x => h θ x d).measurable
  · filter_upwards [Ioo_mem_nhds hd₀.1 hd₀.2] with d hd
    filter_upwards [ae_mem_μ] with x hx
    unfold Fz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hi : |(if 0 < Δd θ b d x then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hc : |callGain b x d| ≤ b + 2 := by
      unfold callGain sgn
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hh : |h θ x d| ≤ 2 := by
      have h0 := h_nonneg hθ1 hx ⟨hd.1.le, hd.2.le⟩
      rw [abs_of_nonneg h0]
      unfold h
      have := mul3_le_one hθ1 (abs_one_sub_two_mul_le hx.1 hx.2)
        (abs_one_sub_two_mul_le hd.1.le hd.2.le)
      linarith
    have := mul_le_mul hc hh (abs_nonneg _) (by linarith)
    have := mul_le_mul hi this (by positivity) zero_le_one
    linarith
  · -- continuity in `d` off a finite set of hands
    have hpz := cub_zeros_finite (c₂ := 6 * θ)
      (c₁ := -2 * (1 + θ) - (b + 2) * (1 - d₀) * (2 * θ * d₀))
      (c₀ := 2 - (b + 2) * (1 - d₀) * (1 - θ * d₀)) (by linarith : (-4 * θ) ≠ 0)
    have hqz := cub_zeros_finite (c₂ := 6 * b * θ)
      (c₁ := b * (-2 * (1 + θ)) - b * (1 - d₀) * (2 * θ * d₀))
      (c₀ := b * (2 - (1 - d₀) * (1 - θ * d₀))) (by nlinarith : (-4 * b * θ) ≠ 0)
    have hE := ((hpz.union hqz).union (finite_singleton d₀)).measure_zero (volume : Measure ℝ)
    have hae := (measure_eq_zero_iff_ae_notMem (μ := (volume : Measure ℝ))).mp hE
    unfold μ
    refine ae_restrict_of_ae ?_
    filter_upwards [hae] with x hx
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, not_or] at hx
    obtain ⟨⟨hpx, hqx⟩, hxd⟩ := hx
    rw [← pfun_eq_cub] at hpx
    rw [← neg_qfun_eq_cub, neg_eq_zero] at hqx
    have hk : ∀ c : ℝ, ContinuousAt (fun d => c * h θ x d) d₀ := fun c =>
      (by unfold h; fun_prop : Continuous fun d => c * h θ x d).continuousAt
    rcases lt_or_gt_of_ne hxd with hlt | hgt
    · have := ind_mul_continuousAt (f := fun d => pfun θ b d x)
        (by unfold pfun A C; fun_prop : Continuous fun d => pfun θ b d x).continuousAt hpx
        (hk (-(b + 2)))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with d hd
      have hxd' : x < d := hd
      have hns : ¬ d < x := by linarith
      simp only [Fz, Δd, hxd', ↓reduceIte, callGain, sgn, hns]
      ring
    · have := ind_mul_continuousAt (f := fun d => qfun θ b d x)
        (by unfold qfun A C; fun_prop : Continuous fun d => qfun θ b d x).continuousAt hqx
        (hk b)
      refine this.congr ?_
      filter_upwards [Iio_mem_nhds hgt] with d hd
      have hdx : d < x := hd
      have hns : ¬ x < d := by linarith
      simp only [Fz, Δd, hns, ↓reduceIte, callGain, sgn, hdx]
      ring

/-- `ζ` is continuous on `(0,1)`. -/
theorem ζ_continuousOn {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    ContinuousOn (ζ θ b) (Ioo 0 1) := by
  intro d₀ hd₀
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_integral_Fz hθ hθ0 hb hd₀).congr ?_
  filter_upwards [Ioo_mem_nhds hd₀.1 hd₀.2] with d hd
  rw [ζ_eq_ell, ell_eq_integral hd.1 hd.2 (rt_spec hθ hθ0 hb hd.1 hd.2)]

/-- `ζ` has exactly one zero in `(0,1)`. -/
theorem ζ_existsUnique_zero {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    ∃! d, d ∈ Ioo (0:ℝ) 1 ∧ ζ θ b d = 0 := by
  obtain ⟨δ₀, hδ₀, hpos⟩ := ζ_pos_near_zero hθ hθ0 hb
  obtain ⟨δ₁, hδ₁, hneg⟩ := ζ_neg_near_one hθ hθ0 hb
  set d₁ := min δ₀ (1/2) / 2 with e₁
  set d₂ := 1 - min δ₁ (1/2) / 2 with e₂
  have hm₀ : 0 < min δ₀ (1/2) := lt_min hδ₀ (by norm_num)
  have hm₁ : 0 < min δ₁ (1/2) := lt_min hδ₁ (by norm_num)
  have hd₁ : d₁ ∈ Ioo (0:ℝ) 1 := ⟨by rw [e₁]; positivity, by linarith [e₁, e₂, min_le_right δ₀ (1/2)]⟩
  have hd₂ : d₂ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [e₁, e₂, min_le_right δ₁ (1/2)], by linarith [e₂]⟩
  have hz₁ : 0 < ζ θ b d₁ := hpos d₁ ⟨hd₁.1, by linarith [e₁, e₂, min_le_left δ₀ (1/2)]⟩
  have hz₂ : ζ θ b d₂ < 0 := hneg d₂ ⟨by linarith [e₁, e₂, min_le_left δ₁ (1/2)], hd₂.2⟩
  have hanti := ζ_strictAntiOn hθ hθ0 hb
  have h12 : d₁ ≤ d₂ := by
    by_contra h
    push Not at h
    have := hanti hd₂ hd₁ h
    linarith
  have hsub : Icc d₁ d₂ ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1, hd₁.1], by linarith [hx.2, hd₂.2]⟩
  obtain ⟨d, hd, hzd⟩ := intermediate_value_Icc' h12 ((ζ_continuousOn hθ hθ0 hb).mono hsub)
    (show (0:ℝ) ∈ Icc (ζ θ b d₂) (ζ θ b d₁) from ⟨hz₂.le, hz₁.le⟩)
  refine ⟨d, ⟨hsub hd, hzd⟩, fun d' hd' => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hd'.1 (hsub hd) hlt; linarith [hd'.2]
  · have := hanti (hsub hd) hd'.1 hgt; linarith [hd'.2]

/-- **Theorem `thm:fgm`(b).** -/
theorem fgm_b {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    ContinuousOn (ζ θ b) (Ioo 0 1) ∧ StrictAntiOn (ζ θ b) (Ioo 0 1) ∧
    (∃ δ > 0, ∀ d ∈ Ioo 0 δ, 0 < ζ θ b d) ∧ (∃ δ > 0, ∀ d ∈ Ioo (1 - δ) 1, ζ θ b d < 0) ∧
    ∃! d, d ∈ Ioo (0:ℝ) 1 ∧ ζ θ b d = 0 :=
  ⟨ζ_continuousOn hθ hθ0 hb, ζ_strictAntiOn hθ hθ0 hb, ζ_pos_near_zero hθ hθ0 hb,
    ζ_neg_near_one hθ hθ0 hb, ζ_existsUnique_zero hθ hθ0 hb⟩

end

end VNGeneral.FgmNegZeta
