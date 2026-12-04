import KuhnLean.VNGeneral.FgmNeg

/-!
# Theorem `thm:fgm`(d): when the first player bets with the lowest hands

(d) In the equilibrium of part (c) the first player bets with the lowest hands (`a₀ = 0`) iff
`(b+2)(1-d*)(1-θd*) ≤ 2`; otherwise the first player checks with the hands below `a₀ > 0`. For every `b > 0`
the former holds for all `θ < 0` close enough to `0`.
-/

namespace VNGeneral.FgmNegD

open MeasureTheory Set Filter Topology VNGeneral.FgmDefs VNGeneral.FgmNegReply
  VNGeneral.FgmNegCubic VNGeneral.FgmNegZeta VNGeneral.FgmNeg

noncomputable section

/-- If `(u,v) ⊆ (u',v')` inside `(0,d)` and `0 ≤ u < v ≤ d`, then `u' ≤ u` and `v ≤ v'`. -/
lemma sub_endpoints {u v u' v' d : ℝ} (hu : 0 ≤ u) (hv : v ≤ d) (huv : u < v)
    (hsub : ∀ x, 0 < x → x < d → u < x → x < v → u' < x ∧ x < v') : u' ≤ u ∧ v ≤ v' := by
  constructor
  · by_contra h
    push Not at h
    have hm : u < min v u' := lt_min huv h
    have := hsub ((u + min v u') / 2) (by linarith) (by linarith [min_le_left v u'])
      (by linarith) (by linarith [min_le_left v u'])
    linarith [min_le_right v u']
  · by_contra h
    push Not at h
    have hm : max u v' < v := max_lt huv h
    have := hsub ((max u v' + v) / 2) (by linarith [le_max_left u v']) (by linarith)
      (by linarith [le_max_left u v']) (by linarith)
    linarith [le_max_right u v']

/-- The interval of part (a) is determined by `d` when it is not empty. -/
lemma spec_interval_unique {θ b d a₀ a κ a₀' a' κ' : ℝ} (S : RootSpec θ b d a₀ a κ)
    (S' : RootSpec θ b d a₀' a' κ') (hlt : a₀ < a) : a₀' = a₀ ∧ a' = a := by
  obtain ⟨h0, _, had, _, hiff, _⟩ := S
  obtain ⟨h0', _, had', _, hiff', _⟩ := S'
  have h1 := sub_endpoints h0 had.le hlt fun x hx hxd h1 h2 =>
    (hiff' x hx hxd).mp ((hiff x hx hxd).mpr ⟨h1, h2⟩)
  have hlt' : a₀' < a' := by linarith
  have h2 := sub_endpoints h0' had'.le hlt' fun x hx hxd h1 h2 =>
    (hiff x hx hxd).mp ((hiff' x hx hxd).mpr ⟨h1, h2⟩)
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h2.2 h1.2⟩

/-- **Theorem `thm:fgm`(d), first statement.** In the equilibrium, the first player bets with
the lowest hands (`a₀ = 0`) iff `(b+2)(1-d*)(1-θd*) ≤ 2`; otherwise `a₀ > 0` and the first player checks with
every hand below `a₀`. -/
theorem fgm_d_lowest {θ b : ℝ} (hθ : -1 ≤ θ) (hθ0 : θ < 0) (hb : 0 < b) :
    (a₀s θ b = 0 ↔ (b + 2) * (1 - dstar θ b) * (1 - θ * dstar θ b) ≤ 2) ∧
    (2 < (b + 2) * (1 - dstar θ b) * (1 - θ * dstar θ b) →
      0 < a₀s θ b ∧ ∀ x, x < a₀s θ b → βstar θ b x = 0) := by
  obtain ⟨S, hlt, hdκ, _⟩ := star_facts hθ hθ0 hb
  obtain ⟨hd, _⟩ := dstar_spec hθ hθ0 hb
  obtain ⟨a₀', a', κ', S', _, _, hcrit⟩ := fgm_a hθ hθ0 hb hd.1 hd.2
  obtain ⟨e0, e1⟩ := spec_interval_unique S S' hlt
  have key : a₀s θ b = 0 ↔ (b + 2) * (1 - dstar θ b) * (1 - θ * dstar θ b) ≤ 2 := by
    rw [← e0]; exact hcrit (by rw [e0, e1]; exact hlt)
  refine ⟨key, fun h2 => ⟨?_, fun x hx => ?_⟩⟩
  · rcases eq_or_lt_of_le S.1 with h | h
    · exact absurd (key.mp h.symm) (not_le.mpr h2)
    · exact h
  · unfold βstar betS
    have : ¬ (a₀s θ b < x ∧ x < as θ b) := fun h => by linarith [h.1]
    have : ¬ κs θ b < x := by linarith [S.2.1, S.2.2.1]
    simp [*]

/-! ### The second statement of (d) -/

lemma A_dev {θ x : ℝ} (_hθ : -1 ≤ θ) (hθ0 : θ < 0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    A θ x ≤ 2 * (1 - x) + 2 * (-θ) := by
  have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have : |(1 - x) * (1 - 2 * x) * x| ≤ 1 :=
    abs_mul3_le (by rw [abs_le]; constructor <;> linarith) (abs_one_sub_two_mul_le hx0 hx1)
      (by rw [abs_le]; constructor <;> linarith)
  have h := le_abs_self ((1 - x) * (1 - 2 * x) * x)
  have : A θ x = 2 * (1 - x) + 2 * (-θ) * ((1 - x) * (1 - 2 * x) * x) := by unfold A; ring
  rw [this]; nlinarith

lemma C_dev {θ d x : ℝ} (_hθ : -1 ≤ θ) (hθ0 : θ < 0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : (1 - d) - (-θ) ≤ C θ d x := by
  have : |(1 - d) * (1 - 2 * x) * d| ≤ 1 :=
    abs_mul3_le (by rw [abs_le]; constructor <;> linarith) (abs_one_sub_two_mul_le hx0 hx1)
      (by rw [abs_le]; constructor <;> linarith)
  have h := neg_abs_le ((1 - d) * (1 - 2 * x) * d)
  have : C θ d x = (1 - d) + (-θ) * ((1 - d) * (1 - 2 * x) * d) := by unfold C; ring
  rw [this]; nlinarith

set_option maxHeartbeats 1600000 in
/-- **Theorem `thm:fgm`(d), second statement.** For every `b > 0` there is `ε > 0` such that
for `-ε < θ < 0` (and `θ ≥ -1`) the first player bets with the lowest hands in the equilibrium:
`(b+2)(1-d*)(1-θd*) < 2` and `a₀ = 0`. -/
theorem fgm_d_near_zero {b : ℝ} (hb : 0 < b) :
    ∃ ε > 0, ∀ θ, -1 ≤ θ → θ < 0 → -ε < θ →
      (b + 2) * (1 - dstar θ b) * (1 - θ * dstar θ b) < 2 ∧ a₀s θ b = 0 := by
  set c := b + 2 with hc
  have hc2 : 2 < c := by linarith
  have hc0 : 0 < c := by linarith
  set u := 1 / c + c / (b + c ^ 2) with hu
  have hbc : 0 < b + c ^ 2 := by positivity
  have hu1 : c / (b + c ^ 2) < 1 / c := by
    rw [div_lt_div_iff₀ hbc hc0]; nlinarith
  have hu0 : 0 < u := by positivity
  have hcu : c * u < 2 := by
    have : c * (1 / c) = 1 := by field_simp
    have : c * (c / (b + c ^ 2)) < c * (1 / c) := mul_lt_mul_of_pos_left hu1 hc0
    rw [hu]; nlinarith
  have hu_lt : u < 1 := by
    have : c * u < c := by linarith
    nlinarith
  set d₁ := 1 - u with hd₁
  set alin := 1 - c * u / 2 with halin
  set klin := 1 - u / 2 with hklin
  set Z₀ := b * u / 2 - c * alin with hZ₀
  have hZ₀pos : 0 < Z₀ := by
    have e1 : u * (b + c ^ 2) = c + (b + c ^ 2) / c := by
      rw [hu]; field_simp; ring
    have e2 : (b + c ^ 2) / c = c + b / c := by field_simp; ring
    have : Z₀ = b / (2 * c) := by
      have : Z₀ = (u * (b + c ^ 2)) / 2 - c := by rw [hZ₀, halin]; ring
      rw [this, e1, e2]; field_simp; ring
    rw [this]; positivity
  have halin0 : 0 < alin := by rw [halin]; linarith
  have hZ₀le : Z₀ ≤ b * u / 2 := by
    have := mul_pos hc0 halin0; linarith
  set δ := Z₀ / (4 * (b + c)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδu : δ < u / 8 := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    nlinarith
  set ε₁ := (2 - c * u) / (c * u) with hε₁
  have hε₁0 : 0 < ε₁ := div_pos (by linarith) (by positivity)
  set ε := min (min ε₁ (2 * δ / 3)) (min (2 * δ / (2 + c)) δ) with hε
  have hε0 : 0 < ε := lt_min (lt_min hε₁0 (by positivity)) (lt_min (by positivity) hδ0)
  refine ⟨ε, hε0, fun θ hθ hθ0 hθε => ?_⟩
  set s := -θ with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsε₁ : s < ε₁ := by
    have := min_le_left (min ε₁ (2 * δ / 3)) (min (2 * δ / (2 + c)) δ)
    have := min_le_left ε₁ (2 * δ / 3); linarith
  have hsδ3 : s < 2 * δ / 3 := by
    have := min_le_left (min ε₁ (2 * δ / 3)) (min (2 * δ / (2 + c)) δ)
    have := min_le_right ε₁ (2 * δ / 3); linarith
  have hsδc : s < 2 * δ / (2 + c) := by
    have := min_le_right (min ε₁ (2 * δ / 3)) (min (2 * δ / (2 + c)) δ)
    have := min_le_left (2 * δ / (2 + c)) δ; linarith
  have hsδ : s < δ := by
    have := min_le_right (min ε₁ (2 * δ / 3)) (min (2 * δ / (2 + c)) δ)
    have := min_le_right (2 * δ / (2 + c)) δ; linarith
  have hd₁0 : 0 < d₁ := by rw [hd₁]; linarith
  have hd₁1 : d₁ < 1 := by rw [hd₁]; linarith
  -- the numbers of part (a) at `d₁`
  have S := rt_spec hθ hθ0 hb hd₁0 hd₁1
  obtain ⟨h0, h01, had, hsum, hiff, hκd, hκ1, hκiff⟩ := S
  set a₀ := a₀f θ b d₁ with ha₀def
  set a := af θ b d₁ with hadef
  set κ := κf θ b d₁ with hκdef
  have hζd₁ : ζ θ b d₁ = ell θ b a₀ a κ d₁ := by rw [ζ_eq_ell]
  clear_value a₀ a κ ε s ε₁ δ Z₀ klin alin d₁ u c
  -- `κ < klin + δ`
  have hκ : κ < klin + δ := by
    set t := klin + δ with ht
    have hdt : d₁ < t := by rw [ht, hklin, hd₁]; linarith
    have ht1 : t ≤ 1 := by rw [ht, hklin]; linarith
    refine (hκiff t hdt ht1).mp ?_
    have hnt : ¬ t < d₁ := not_lt.mpr hdt.le
    simp only [Δd, hnt, ↓reduceIte, qfun]
    have hA := A_dev hθ hθ0 (by linarith : (0:ℝ) ≤ t) ht1
    have hC := C_dev hθ hθ0 (x := t) (by linarith) ht1 hd₁0.le hd₁1.le
    have : 0 < C θ d₁ t - A θ t := by
      have e : 2 * t - 1 - d₁ = 2 * δ := by rw [ht, hklin, hd₁]; ring
      rw [← hs] at hA hC; linarith
    positivity
  -- `a ≤ alin + δ`
  have ha : a₀ < a → a ≤ alin + δ := by
    intro hlt
    by_contra hcon
    push Not at hcon
    set x := (max a₀ (alin + δ) + a) / 2 with hx
    have hm : max a₀ (alin + δ) < a := max_lt hlt hcon
    have hx1 : a₀ < x := by linarith [le_max_left a₀ (alin + δ)]
    have hx2 : x < a := by linarith
    have hx3 : alin + δ < x := by linarith [le_max_right a₀ (alin + δ)]
    have hxpos : 0 < x := by linarith
    have hxd : x < d₁ := by linarith
    have hp := (hiff x hxpos hxd).mpr ⟨hx1, hx2⟩
    simp only [Δd, hxd, ↓reduceIte, pfun] at hp
    have hA := A_dev hθ hθ0 hxpos.le (by linarith : x ≤ 1)
    have hC := C_dev hθ hθ0 (x := x) hxpos.le (by linarith) hd₁0.le hd₁1.le
    rw [← hs] at hA hC
    have e : 2 * (1 - (alin + δ)) - c * (1 - d₁) = -2 * δ := by
      rw [halin, hd₁]; ring
    have : (b + 2) * C θ d₁ x ≥ (b + 2) * ((1 - d₁) - s) := mul_le_mul_of_nonneg_left hC (by linarith)
    have : (2 + c) * s < 2 * δ := by
      rw [lt_div_iff₀ (by linarith)] at hsδc; linarith
    nlinarith
  -- `ζ(d₁) > 0`
  have hζ : 0 < ζ θ b d₁ := by
    rw [hζd₁]
    unfold ell
    have hy : |1 - 2 * d₁| ≤ 1 := abs_one_sub_two_mul_le hd₁0.le hd₁1.le
    have e1 : P θ d₁ κ 1 = (1 - κ) * (1 + s * ((1 - 2 * d₁) * κ)) := by
      unfold P g; rw [hs]; ring
    have e2 : P θ d₁ a₀ a = (a - a₀) * (1 - s * ((1 - 2 * d₁) * (1 - a - a₀))) := by
      unfold P g; rw [hs]; ring
    have hκ0 : 0 < κ := lt_of_le_of_lt (le_max_left _ _) hκd |>.trans' hd₁0
    have b1 : -1 ≤ (1 - 2 * d₁) * κ := by
      have := abs_mul3_le hy (by rw [abs_le]; constructor <;> linarith : |κ| ≤ 1)
        (by norm_num : |(1:ℝ)| ≤ 1)
      linarith [neg_abs_le ((1 - 2 * d₁) * κ * 1)]
    have b2 : -1 ≤ (1 - 2 * d₁) * (1 - a - a₀) := by
      have := abs_mul3_le hy (by rw [abs_le]; constructor <;> linarith : |1 - a - a₀| ≤ 1)
        (by norm_num : |(1:ℝ)| ≤ 1)
      linarith [neg_abs_le ((1 - 2 * d₁) * (1 - a - a₀) * 1)]
    have T1 : (u / 2 - δ) * (1 - s) ≤ P θ d₁ κ 1 := by
      rw [e1]
      have h1κ : u / 2 - δ ≤ 1 - κ := by rw [hklin] at hκ; linarith
      have := mul_le_mul_of_nonneg_left b1 hs0.le
      have : 1 - s ≤ 1 + s * ((1 - 2 * d₁) * κ) := by linarith
      exact mul_le_mul h1κ this (by linarith) (by linarith)
    have T2 : P θ d₁ a₀ a ≤ (alin + δ) * (1 + s) := by
      rcases eq_or_lt_of_le h01 with heq | hlt
      · rw [heq, P_self]; exact mul_nonneg (by linarith) (by linarith)
      have ha' := ha hlt
      rw [e2]
      have := mul_le_mul_of_nonneg_left b2 hs0.le
      have : 1 - s * ((1 - 2 * d₁) * (1 - a - a₀)) ≤ 1 + s := by linarith
      have : 0 ≤ 1 - s * ((1 - 2 * d₁) * (1 - a - a₀)) := by
        have := abs_mul3_le hy (by rw [abs_le]; constructor <;> linarith : |1 - a - a₀| ≤ 1)
          (by norm_num : |(1:ℝ)| ≤ 1)
        have hX : (1 - 2 * d₁) * (1 - a - a₀) ≤ 1 := by
          linarith [le_abs_self ((1 - 2 * d₁) * (1 - a - a₀) * 1)]
        have := mul_le_mul_of_nonneg_left hX hs0.le
        linarith
      exact mul_le_mul (by linarith) (by linarith) this (by linarith)
    have hb1 := mul_le_mul_of_nonneg_left T1 hb.le
    have hb2 := mul_le_mul_of_nonneg_left T2 (by linarith : (0:ℝ) ≤ b + 2)
    have hδZ : 4 * (b + c) * δ = Z₀ := by rw [hδ]; field_simp
    have hcu' : u < c * u := by nlinarith
    have hal1 : alin + δ ≤ 1 := by rw [halin]; linarith
    have hu2 : 0 ≤ u / 2 - δ := by linarith
    -- `ζ(d₁) ≥ Z₀ - (b+c)δ - (b+c)s > 0`
    have k1 : b * u / 2 - b * δ - b * s ≤ b * ((u / 2 - δ) * (1 - s)) := by
      have : s * (u / 2 - δ) ≤ s := by nlinarith
      have : u / 2 - δ - s ≤ (u / 2 - δ) * (1 - s) := by nlinarith
      have := mul_le_mul_of_nonneg_left this hb.le
      linarith
    have k2 : (b + 2) * ((alin + δ) * (1 + s)) ≤ c * alin + c * δ + c * s := by
      have : s * (alin + δ) ≤ s := by nlinarith
      have : (alin + δ) * (1 + s) ≤ alin + δ + s := by nlinarith
      have := mul_le_mul_of_nonneg_left this hc0.le
      rw [← hc]; linarith
    have : (b + c) * s < (b + c) * δ := mul_lt_mul_of_pos_left hsδ (by linarith)
    rw [hZ₀] at hδZ
    linarith
  -- hence `d₁ < d*`
  obtain ⟨hd, hzd⟩ := dstar_spec hθ hθ0 hb
  have hd₁d : d₁ < dstar θ b := by
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hcon with heq | hlt
    · rw [heq] at hzd; linarith
    · have := ζ_strictAntiOn hθ hθ0 hb hd ⟨hd₁0, hd₁1⟩ hlt; linarith
  -- and `(b+2)(1-d*)(1-θd*) ≤ (b+2)(1-d₁)(1-θd₁) < 2`
  have hφ : (1 - dstar θ b) * (1 - θ * dstar θ b) ≤ (1 - d₁) * (1 - θ * d₁) := by
    have e : (1 - d₁) * (1 - θ * d₁) - (1 - dstar θ b) * (1 - θ * dstar θ b) =
        (dstar θ b - d₁) * (1 + θ * (1 - dstar θ b - d₁)) := by ring
    have : 0 ≤ 1 + θ * (1 - dstar θ b - d₁) := by
      have := abs_mul3_le (by rw [abs_le]; constructor <;> linarith : |θ| ≤ 1)
        (by rw [abs_le]; constructor <;> linarith [hd.1, hd.2] : |1 - dstar θ b - d₁| ≤ 1)
        (by norm_num : |(1:ℝ)| ≤ 1)
      linarith [neg_abs_le (θ * (1 - dstar θ b - d₁) * 1)]
    nlinarith
  have hlt2 : (b + 2) * (1 - dstar θ b) * (1 - θ * dstar θ b) < 2 := by
    have h1 : (1 - d₁) * (1 - θ * d₁) ≤ u * (1 + s) := by
      have : 1 - d₁ = u := by rw [hd₁]; ring
      rw [this]
      have : 1 - θ * d₁ ≤ 1 + s := by rw [hs]; nlinarith
      exact mul_le_mul_of_nonneg_left this hu0.le
    have h2 : c * u * (1 + s) < 2 := by
      have : c * u * s < 2 - c * u := by
        have := mul_lt_mul_of_pos_left hsε₁ (by positivity : 0 < c * u)
        rw [hε₁, mul_div_cancel₀ _ (by positivity : c * u ≠ 0)] at this
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left (le_trans hφ h1) (by linarith : (0:ℝ) ≤ b + 2)
    rw [hc] at h2
    nlinarith
  rw [hc]
  exact ⟨hlt2, (fgm_d_lowest hθ hθ0 hb).1.mpr hlt2.le⟩

end

end VNGeneral.FgmNegD
