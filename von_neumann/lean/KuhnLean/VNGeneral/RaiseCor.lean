import KuhnLean.VNGeneral.Raise

/-!
# Generalised von Neumann poker with a raise: Corollary `cor:raise` and the worked examples

Corollary `cor:raise` (a), (b) of "Von Neumann Poker with Arbitrary Hands, Decks, Bets and
Dependence" and the examples after it (`B = 2, R = 6` and `B = 1, R = 2`), on top of
Theorem `thm:raise` (`VNGeneral.Raise.thm_raise`, `VNGeneral.Raise.thm_raise_total`).
-/

namespace VNGeneral.RaiseCor

open VNGeneral.Raise

/-! ## Part (a) -/

/-- **Corollary `cor:raise` (a)**, over `ℝ`. If `ν > 0` and `νa, …, νf` are whole numbers, then
the game with `n = ν` cards has an equilibrium in pure strategies with the cut points
`νa, …, νf`, and the game with `n = ν + 1` cards one with the cut points `νa` and
`νb + 1, …, νf + 1`. In both the total is `a n (n - 1)`, that is, the value per deal is `a`. -/
theorem cor_raise_a {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (ν : ℕ) (hν : 0 < ν)
    (A Bc C D E F : ℕ) (hA : (A : ℝ) = ν * ffgA B R) (hBc : (Bc : ℝ) = ν * ffgB B R)
    (hC : (C : ℝ) = ν * ffgC B R) (hD : (D : ℝ) = ν * ffgD B R) (hE : (E : ℝ) = ν * ffgE B R)
    (hF : (F : ℝ) = ν * ffgF B R) :
    (Ordered ν A Bc C D E F ∧ IsEquilibrium ν B R (s1 A Bc C) (s2 D E F) ∧
      W ν B R (pure1 (s1 A Bc C)) (pure2 (s2 D E F)) = ffgA B R * (ν * ((ν : ℝ) - 1))) ∧
    (Ordered (ν + 1) A (Bc + 1) (C + 1) (D + 1) (E + 1) (F + 1) ∧
      IsEquilibrium (ν + 1) B R (s1 A (Bc + 1) (C + 1)) (s2 (D + 1) (E + 1) (F + 1)) ∧
      W (ν + 1) B R (pure1 (s1 A (Bc + 1) (C + 1))) (pure2 (s2 (D + 1) (E + 1) (F + 1))) =
        ffgA B R * (((ν : ℝ) + 1) * ν)) := by
  obtain ⟨⟨o0, o1, o2, o3, o4, o5, o6⟩, e1, e2, e3, e4, e5, e6⟩ := ffg_claims hB hR
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  have lt : ∀ {x y : ℕ} {u w : ℝ}, (x : ℝ) = ν * u → (y : ℝ) = ν * w → u < w → x < y := by
    intro x y u w hx hy huw
    have : (x : ℝ) < y := by rw [hx, hy]; exact mul_lt_mul_of_pos_left huw hνr
    exact_mod_cast this
  have q1 := lt hA hD o1
  have q2 := lt hD hE o2
  have q3 := lt hE hBc o3
  have q4 := lt hBc hC o4
  have q5 := lt hC hF o5
  have q6 : F < ν := lt hF (show ((ν : ℕ) : ℝ) = ν * 1 by ring) o6
  have ha0 : ffgA B R ≠ 0 := o0.ne'
  have ord1 : Ordered ν A Bc C D E F := ⟨q1, q2, q3, q4, q5, q6⟩
  have ord2 : Ordered (ν + 1) A (Bc + 1) (C + 1) (D + 1) (E + 1) (F + 1) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- the equations and inequalities, `n = ν`
  have eqs1 : RaiseEqs ν A Bc C D E F B R := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hA, hBc, hC, hD, hE, hF] <;>
      [linear_combination (ν : ℝ) * e1; linear_combination (ν : ℝ) * e2;
        linear_combination (ν : ℝ) * e3]
  have m1 : 2 * (F : ℝ) - C - ν = 0 := by rw [hF, hC]; linear_combination (ν : ℝ) * e4
  have m2 : (2 + B) * (D : ℝ) - B * ν - 2 * A = 0 := by
    rw [hD, hA]; linear_combination (ν : ℝ) * e5
  have m3 : B * (2 * (Bc : ℝ) - ν - D) - 2 * (1 + B) * ((E : ℝ) - D) = 0 := by
    rw [hBc, hD, hE]; linear_combination (ν : ℝ) * e6
  have ins1 : RaiseIneqs ν A Bc C D E F B := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [m1]; norm_num
    · rw [m2]
    · rw [m2]; norm_num
    · rw [m3]; simp [hB.le]
  -- the equations and inequalities, `n = ν + 1`
  have eqs2 : RaiseEqs (ν + 1) A (Bc + 1) (C + 1) (D + 1) (E + 1) (F + 1) B R := by
    obtain ⟨f1, f2, f3⟩ := eqs1
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> [linear_combination f1; linear_combination f2;
      linear_combination f3]
  have ins2 : RaiseIneqs (ν + 1) A (Bc + 1) (C + 1) (D + 1) (E + 1) (F + 1) B := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> push_cast
    · rw [show 2 * ((F : ℝ) + 1) - (C + 1) - (ν + 1) = 2 * (F : ℝ) - C - ν by ring, m1]; norm_num
    · linarith
    · linarith
    · rw [show B * (2 * ((Bc : ℝ) + 1) - (ν + 1) - (D + 1)) - 2 * (1 + B) * ((E + 1) - (D + 1)) =
        B * (2 * (Bc : ℝ) - ν - D) - 2 * (1 + B) * ((E : ℝ) - D) by ring, m3]
      simp [hB.le]
  have hn1 : 2 ≤ ν := by omega
  have hn2 : 2 ≤ ν + 1 := by omega
  refine ⟨⟨ord1, (thm_raise hB hR hn1 ord1).2 ⟨eqs1, ins1⟩, ?_⟩,
    ⟨ord2, (thm_raise hB hR hn2 ord2).2 ⟨eqs2, ins2⟩, ?_⟩⟩
  · rw [total_eq hB hR ord1 eqs1, m1, hA]
    field_simp
    ring
  · rw [total_eq hB hR ord2 eqs2]
    push_cast
    rw [show 2 * ((F : ℝ) + 1) - (C + 1) - (ν + 1) = 2 * (F : ℝ) - C - ν by ring, m1, hA]
    field_simp
    ring

/-- The least common denominator `N` of `a, …, f` for rational `B` and `R`. -/
def Nlcd (B R : ℚ) : ℕ :=
  (ffgA B R).den.lcm ((ffgB B R).den.lcm ((ffgC B R).den.lcm
    ((ffgD B R).den.lcm ((ffgE B R).den.lcm (ffgF B R).den))))

lemma exists_nat_of_den_dvd (q : ℚ) (hq : 0 ≤ q) (ν : ℕ) (h : q.den ∣ ν) :
    ∃ m : ℕ, (m : ℝ) = ν * (q : ℝ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  have h2 : q * q.den = q.num := Rat.mul_den_eq_num q
  have h3 : ((k * q.num.toNat : ℕ) : ℚ) = ((q.den * k : ℕ) : ℚ) * q := by
    have : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      rw [← h1]; exact (Int.cast_natCast _).symm
    push_cast
    rw [this, ← h2]
    ring
  exact_mod_cast h3

lemma cast_ffg (B R : ℚ) :
    ((ffgA B R : ℚ) : ℝ) = ffgA (B : ℝ) R ∧ ((ffgB B R : ℚ) : ℝ) = ffgB (B : ℝ) R ∧
    ((ffgC B R : ℚ) : ℝ) = ffgC (B : ℝ) R ∧ ((ffgD B R : ℚ) : ℝ) = ffgD (B : ℝ) R ∧
    ((ffgE B R : ℚ) : ℝ) = ffgE (B : ℝ) R ∧ ((ffgF B R : ℚ) : ℝ) = ffgF (B : ℝ) R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ffgA, ffgB, ffgC, ffgD, ffgE, ffgF, Θ, P]

/-- **Corollary `cor:raise` (a)** for rational `B, R > 0`: for every positive multiple `ν` of the
least common denominator `N` of `a, …, f`, the numbers `νa, …, νf` are whole numbers, and the
conclusions of `cor_raise_a` hold. -/
theorem cor_raise_a_rat (B R : ℚ) (hB : 0 < B) (hR : 0 < R) (ν : ℕ) (hν : 0 < ν)
    (hN : Nlcd B R ∣ ν) :
    ∃ A Bc C D E F : ℕ,
      (A : ℝ) = ν * ffgA (B : ℝ) R ∧ (Bc : ℝ) = ν * ffgB (B : ℝ) R ∧
      (C : ℝ) = ν * ffgC (B : ℝ) R ∧ (D : ℝ) = ν * ffgD (B : ℝ) R ∧
      (E : ℝ) = ν * ffgE (B : ℝ) R ∧ (F : ℝ) = ν * ffgF (B : ℝ) R ∧
      (IsEquilibrium ν B R (s1 A Bc C) (s2 D E F) ∧
        W ν B R (pure1 (s1 A Bc C)) (pure2 (s2 D E F)) = ffgA (B : ℝ) R * (ν * ((ν : ℝ) - 1))) ∧
      (IsEquilibrium (ν + 1) B R (s1 A (Bc + 1) (C + 1)) (s2 (D + 1) (E + 1) (F + 1)) ∧
        W (ν + 1) B R (pure1 (s1 A (Bc + 1) (C + 1))) (pure2 (s2 (D + 1) (E + 1) (F + 1))) =
          ffgA (B : ℝ) R * (((ν : ℝ) + 1) * ν)) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cast_ffg B R
  obtain ⟨⟨o0, o1, o2, o3, o4, o5, o6⟩, -⟩ := ffg_claims hBr hRr
  have nn : ∀ q : ℚ, (0 : ℝ) < (q : ℝ) → 0 ≤ q := fun q hq => (Rat.cast_pos.1 hq).le
  have dA : (ffgA B R).den ∣ ν := (Nat.dvd_lcm_left _ _).trans hN
  have dB : (ffgB B R).den ∣ ν :=
    (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans hN)
  have dC : (ffgC B R).den ∣ ν :=
    (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans
      ((Nat.dvd_lcm_right _ _).trans hN))
  have dD : (ffgD B R).den ∣ ν :=
    (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans
      ((Nat.dvd_lcm_right _ _).trans hN)))
  have dE : (ffgE B R).den ∣ ν :=
    (Nat.dvd_lcm_left _ _).trans ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans
      ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans hN))))
  have dF : (ffgF B R).den ∣ ν :=
    (Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans
      ((Nat.dvd_lcm_right _ _).trans ((Nat.dvd_lcm_right _ _).trans hN))))
  obtain ⟨A, hA⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c1]; exact o0)) ν dA
  obtain ⟨Bc, hBc⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c2]; linarith)) ν dB
  obtain ⟨C, hC⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c3]; linarith)) ν dC
  obtain ⟨D, hD⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c4]; linarith)) ν dD
  obtain ⟨E, hE⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c5]; linarith)) ν dE
  obtain ⟨F, hF⟩ := exists_nat_of_den_dvd _ (nn _ (by rw [c6]; linarith)) ν dF
  rw [c1] at hA; rw [c2] at hBc; rw [c3] at hC; rw [c4] at hD; rw [c5] at hE; rw [c6] at hF
  obtain ⟨⟨-, r1, r2⟩, ⟨-, r3, r4⟩⟩ := cor_raise_a hBr hRr ν hν A Bc C D E F hA hBc hC hD hE hF
  exact ⟨A, Bc, C, D, E, F, hA, hBc, hC, hD, hE, hF, ⟨r1, r2⟩, ⟨r3, r4⟩⟩

/-! ## Part (b) -/

/-- The hypotheses of Corollary `cor:raise` (b) on the whole numbers `α, τ, κ, ρ, v ≥ 1`, `m`
and `φ`. (The paper says "whole numbers" for `m` and `φ`; they are taken in `ℕ` here, which is no
restriction since the bounds force `m > 0` and `φ > 0`.) -/
def CorBConds (B R : ℝ) (α τ κ ρ v m φ : ℕ) : Prop :=
  1 ≤ α ∧ 1 ≤ τ ∧ 1 ≤ κ ∧ 1 ≤ ρ ∧ 1 ≤ v ∧
  (2 + B) * (α : ℝ) = B * ((τ : ℝ) + κ) ∧ 2 * (1 + B) * (τ : ℝ) = R * κ ∧
  P B R * (ρ : ℝ) = R * v ∧ |(κ : ℝ) - 2 * v| ≤ 1 ∧ v < κ ∧
  |(m : ℝ) - 2 * ((τ : ℝ) + κ) - 2 * (1 + B) * ρ / B| ≤ 1 ∧
  (α : ℝ) + B * m / 2 ≤ φ ∧ (φ : ℝ) ≤ α + B * m / 2 + 1

/-- **Corollary `cor:raise` (b)**. Under `CorBConds`, the game with `n = φ + m` cards has an
equilibrium in pure strategies with the cut points `a' = α`, `d' = φ`, `e' = φ + ρ`,
`b' = n - τ - κ`, `c' = n - κ`, `f' = n - v`, which are in the order of Theorem `thm:raise`. -/
theorem cor_raise_b {B R : ℝ} (hB : 0 < B) (hR : 0 < R) {α τ κ ρ v m φ : ℕ}
    (hc : CorBConds B R α τ κ ρ v m φ) :
    Ordered (φ + m) α (φ + m - τ - κ) (φ + m - κ) φ (φ + ρ) (φ + m - v) ∧
    IsEquilibrium (φ + m) B R (s1 α (φ + m - τ - κ) (φ + m - κ)) (s2 φ (φ + ρ) (φ + m - v)) := by
  obtain ⟨hα, hτ, hκ, hρ, hv, e1, e2, e3, i1, hvk, i3, f1, f2⟩ := hc
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have split : 2 * (1 + B) * (ρ : ℝ) / B = 2 * ρ + 2 * ρ / B := by field_simp; ring
  have pos : 0 < 2 * (ρ : ℝ) / B := by positivity
  rw [abs_le] at i3
  have hm : τ + κ + ρ < m := by
    have : (τ : ℝ) + κ + ρ < m := by linarith [i3.1]
    exact_mod_cast this
  have hαφ : α < φ := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have : (α : ℝ) < φ := by nlinarith
    exact_mod_cast this
  have ord : Ordered (φ + m) α (φ + m - τ - κ) (φ + m - κ) φ (φ + ρ) (φ + m - v) :=
    ⟨hαφ, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨ord, (thm_raise hB hR (by omega) ord).2 ?_⟩
  have cb : ((φ + m - τ - κ : ℕ) : ℝ) = (φ : ℝ) + m - τ - κ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have cc : ((φ + m - κ : ℕ) : ℝ) = (φ : ℝ) + m - κ := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cf : ((φ + m - v : ℕ) : ℝ) = (φ : ℝ) + m - v := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have key : B * (2 * ((φ : ℝ) + m - τ - κ) - (φ + m) - φ) - 2 * (1 + B) * ((φ + ρ) - φ) =
      B * ((m : ℝ) - 2 * ((τ : ℝ) + κ) - 2 * (1 + B) * ρ / B) := by field_simp; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [cb]; push_cast; linear_combination e1
  · rw [cb, cc]; push_cast; linear_combination e2
  · rw [cf]; push_cast; linear_combination e3
  · rw [cc, cf]; push_cast
    rw [show 2 * ((φ : ℝ) + m - v) - (φ + m - κ) - (φ + m) = κ - 2 * v by ring]; exact i1
  · push_cast; linarith
  · push_cast; linarith
  · rw [cb]; push_cast; rw [key, abs_mul, abs_of_pos hB]
    have : |(m : ℝ) - 2 * ((τ : ℝ) + κ) - 2 * (1 + B) * ρ / B| ≤ 1 := abs_le.2 i3
    nlinarith [abs_nonneg ((m : ℝ) - 2 * ((τ : ℝ) + κ) - 2 * (1 + B) * ρ / B)]

/-- **Corollary `cor:raise` (b)**, the converse: all equilibria of Theorem `thm:raise` are of the
kind of `cor_raise_b`, with `m = n - d'`. -/
theorem cor_raise_b_converse {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    {n a' b' c' d' e' f' : ℕ} (hn : 2 ≤ n) (h : Ordered n a' b' c' d' e' f')
    (heq : IsEquilibrium n B R (s1 a' b' c') (s2 d' e' f')) :
    ∃ α τ κ ρ v m φ : ℕ, CorBConds B R α τ κ ρ v m φ ∧ n = φ + m ∧
      a' = α ∧ d' = φ ∧ e' = φ + ρ ∧ b' = n - τ - κ ∧ c' = n - κ ∧ f' = n - v := by
  obtain ⟨⟨e1, e2, e3⟩, i1, ⟨i2a, i2b⟩, i3⟩ := (thm_raise hB hR hn h).1 heq
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
  have hb' : (b' : ℝ) < n := by exact_mod_cast h6.trans' (h4.trans h5)
  have ha0 : 1 ≤ a' := by
    have : (0 : ℝ) < a' := by nlinarith
    have : 0 < a' := by exact_mod_cast this
    omega
  refine ⟨a', c' - b', n - c', e' - d', n - f', n - d', d', ⟨ha0, by omega, by omega, by omega,
    by omega, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩, by omega, rfl, rfl, by omega, by omega,
    by omega, by omega⟩
  all_goals
    simp only [Nat.cast_sub (by omega : b' ≤ c'), Nat.cast_sub (by omega : c' ≤ n),
      Nat.cast_sub (by omega : d' ≤ e'), Nat.cast_sub (by omega : f' ≤ n),
      Nat.cast_sub (by omega : d' ≤ n)]
  · linear_combination e1
  · linear_combination e2
  · exact e3
  · rw [show (n : ℝ) - c' - 2 * ((n : ℝ) - f') = 2 * (f' : ℝ) - c' - n by ring]; exact i1
  · rw [show ((n : ℝ) - d') - 2 * (((c' : ℝ) - b') + (n - c')) - 2 * (1 + B) * ((e' : ℝ) - d') / B =
      (B * (2 * (b' : ℝ) - n - d') - 2 * (1 + B) * ((e' : ℝ) - d')) / B by field_simp; ring]
    rw [abs_div, abs_of_pos hB, div_le_one hB]; exact i3
  · have : (a' : ℝ) + B * ((n : ℝ) - d') / 2 = ((2 * a' + B * n - B * d') : ℝ) / 2 := by ring
    linarith
  · linarith

/-! ## The worked examples -/

/-- The deck sizes given by Corollary `cor:raise` (b). -/
def CorBSizes (B R : ℝ) (n : ℕ) : Prop := ∃ α τ κ ρ v m φ : ℕ, CorBConds B R α τ κ ρ v m φ ∧ n = φ + m

/-- `B = 2, R = 6`: the cut points of the continuous solution. -/
theorem ffg_2_6 :
    ffgA (2 : ℝ) 6 = 2 / 21 ∧ ffgB (2 : ℝ) 6 = 17 / 21 ∧ ffgC (2 : ℝ) 6 = 19 / 21 ∧
    ffgD (2 : ℝ) 6 = 23 / 42 ∧ ffgE (2 : ℝ) 6 = 4 / 7 ∧ ffgF (2 : ℝ) 6 = 20 / 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ffgA, ffgB, ffgC, ffgD, ffgE, ffgF, Θ, P]

/-- `B = 2, R = 6`: `N = 42`. -/
theorem N_2_6 : Nlcd 2 6 = 42 := by
  have hA : ffgA (2 : ℚ) 6 = 2 / 21 := by norm_num [ffgA, Θ, P]
  have hB : ffgB (2 : ℚ) 6 = 17 / 21 := by norm_num [ffgB, ffgA, Θ, P]
  have hC : ffgC (2 : ℚ) 6 = 19 / 21 := by norm_num [ffgC, Θ, P]
  have hD : ffgD (2 : ℚ) 6 = 23 / 42 := by norm_num [ffgD, ffgA, Θ, P]
  have hE : ffgE (2 : ℚ) 6 = 4 / 7 := by norm_num [ffgE, ffgA, Θ, P]
  have hF : ffgF (2 : ℚ) 6 = 20 / 21 := by norm_num [ffgF, Θ, P]
  unfold Nlcd
  rw [hA, hB, hC, hD, hE, hF]
  decide +kernel

/-- `B = 2, R = 6`: the hypotheses of part (b) in whole numbers. -/
lemma conds_2_6 (α τ κ ρ v m φ : ℕ) :
    CorBConds 2 6 α τ κ ρ v m φ ↔
      (1 ≤ ρ ∧ α = κ ∧ τ = κ ∧ v = 2 * ρ ∧ κ ≤ 4 * ρ + 1 ∧ 4 * ρ ≤ κ + 1 ∧
        4 * κ + 3 * ρ ≤ m + 1 ∧ m ≤ 4 * κ + 3 * ρ + 1 ∧ κ + m ≤ φ ∧ φ ≤ κ + m + 1) := by
  unfold CorBConds P
  constructor
  · rintro ⟨hα, hτ, hκ, hρ, hv, e1, e2, e3, i1, hvk, i3, f1, f2⟩
    rw [abs_le] at i1 i3
    have q1 : 2 * α = τ + κ := by exact_mod_cast (by linarith : (2 : ℝ) * α = τ + κ)
    have q2 : τ = κ := by exact_mod_cast (by linarith : (τ : ℝ) = κ)
    have q3 : v = 2 * ρ := by exact_mod_cast (by linarith : (v : ℝ) = 2 * ρ)
    have q4 : κ ≤ 2 * v + 1 := by exact_mod_cast (by linarith : (κ : ℝ) ≤ 2 * v + 1)
    have q5 : 2 * v ≤ κ + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * v ≤ κ + 1)
    have q6 : 2 * (τ + κ) + 3 * ρ ≤ m + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (τ + κ) + 3 * ρ ≤ m + 1)
    have q7 : m ≤ 2 * (τ + κ) + 3 * ρ + 1 := by
      exact_mod_cast (by linarith : (m : ℝ) ≤ 2 * (τ + κ) + 3 * ρ + 1)
    have q8 : α + m ≤ φ := by exact_mod_cast (by linarith : (α : ℝ) + m ≤ φ)
    have q9 : φ ≤ α + m + 1 := by exact_mod_cast (by linarith : (φ : ℝ) ≤ α + m + 1)
    omega
  · rintro ⟨hρ, hz1, hz2, hz3, h1, h2, h3, h4, h5, h6⟩
    subst hz1 hz2 hz3
    have r1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have r2 : (τ : ℝ) ≤ 4 * ρ + 1 := by exact_mod_cast h1
    have r3 : (4 : ℝ) * ρ ≤ τ + 1 := by exact_mod_cast h2
    have r4 : (4 : ℝ) * τ + 3 * ρ ≤ m + 1 := by exact_mod_cast h3
    have r5 : (m : ℝ) ≤ 4 * τ + 3 * ρ + 1 := by exact_mod_cast h4
    have r6 : (τ : ℝ) + m ≤ φ := by exact_mod_cast h5
    have r7 : (φ : ℝ) ≤ τ + m + 1 := by exact_mod_cast h6
    refine ⟨by omega, by omega, by omega, hρ, by omega, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · ring
    · ring
    · push_cast; ring
    · rw [abs_le]; push_cast; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith

/-- `B = 2, R = 6`: part (b) requires `α = τ = κ = s`, `ρ = r`, `v = 2r` and `|s - 4r| ≤ 1`, and
gives the deck sizes `9s + 6r - 2, …, 9s + 6r + 3`. -/
theorem example_2_6_requires {α τ κ ρ v m φ : ℕ} (hc : CorBConds 2 6 α τ κ ρ v m φ) :
    α = κ ∧ τ = κ ∧ v = 2 * ρ ∧ |(κ : ℤ) - 4 * ρ| ≤ 1 ∧
      9 * κ + 6 * ρ ≤ φ + m + 2 ∧ φ + m ≤ 9 * κ + 6 * ρ + 3 := by
  obtain ⟨hρ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (conds_2_6 _ _ _ _ _ _ _).1 hc
  refine ⟨h1, h2, h3, abs_le.2 ⟨by omega, by omega⟩, by omega, by omega⟩

/-- `B = 2, R = 6`: the deck sizes of part (b) are exactly the three windows of six consecutive
numbers `42r - 11, …, 42r - 6`, `42r - 2, …, 42r + 3`, `42r + 7, …, 42r + 12` (`r ≥ 1`). -/
theorem example_2_6_sizes (n : ℕ) :
    CorBSizes 2 6 n ↔ ∃ r : ℕ, 1 ≤ r ∧
      ((42 * r - 11 ≤ n ∧ n ≤ 42 * r - 6) ∨ (42 * r - 2 ≤ n ∧ n ≤ 42 * r + 3) ∨
        (42 * r + 7 ≤ n ∧ n ≤ 42 * r + 12)) := by
  constructor
  · rintro ⟨α, τ, κ, ρ, v, m, φ, hc, rfl⟩
    obtain ⟨hρ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (conds_2_6 _ _ _ _ _ _ _).1 hc
    refine ⟨ρ, hρ, ?_⟩
    -- the case split helps `omega`, which does not implement the dark and grey shadows
    have hk : κ + 1 = 4 * ρ ∨ κ = 4 * ρ ∨ κ = 4 * ρ + 1 := by omega
    rcases hk with hk | hk | hk
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro ⟨r, hr, hn⟩
    -- `s` is `4r - 1`, `4r` or `4r + 1`; `t = n - (9s + 6r - 2)` is between 0 and 5
    have : ∃ s, s + 1 ≥ 4 * r ∧ s ≤ 4 * r + 1 ∧ 9 * s + 6 * r ≤ n + 2 ∧ n ≤ 9 * s + 6 * r + 3 := by
      rcases hn with hn | hn | hn
      · exact ⟨4 * r - 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨4 * r, by omega, by omega, by omega, by omega⟩
      · exact ⟨4 * r + 1, by omega, by omega, by omega, by omega⟩
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := this
    set t := n + 2 - (9 * s + 6 * r) with ht
    refine ⟨s, s, s, r, 2 * r, 4 * s + 3 * r + t / 2 - 1, s + (4 * s + 3 * r + t / 2 - 1) + t % 2,
      (conds_2_6 _ _ _ _ _ _ _).2 ⟨hr, rfl, rfl, rfl, by omega, by omega, by omega, by omega,
        by omega, by omega⟩, by omega⟩

/-- `B = 1, R = 2`: the hypotheses of part (b) in whole numbers. -/
lemma conds_1_2 (α τ κ ρ v m φ : ℕ) :
    CorBConds 1 2 α τ κ ρ v m φ ↔
      (1 ≤ ρ ∧ α = 3 * ρ ∧ τ = 3 * ρ ∧ κ = 6 * ρ ∧ v = 3 * ρ ∧
        22 * ρ ≤ m + 1 ∧ m ≤ 22 * ρ + 1 ∧ 2 * α + m ≤ 2 * φ ∧ 2 * φ ≤ 2 * α + m + 2) := by
  unfold CorBConds P
  constructor
  · rintro ⟨hα, hτ, hκ, hρ, hv, e1, e2, e3, i1, hvk, i3, f1, f2⟩
    rw [abs_le] at i1 i3
    have q1 : 3 * α = τ + κ := by exact_mod_cast (by linarith : (3 : ℝ) * α = τ + κ)
    have q2 : 2 * τ = κ := by exact_mod_cast (by linarith : (2 : ℝ) * τ = κ)
    have q3 : v = 3 * ρ := by exact_mod_cast (by linarith : (v : ℝ) = 3 * ρ)
    have q4 : κ ≤ 2 * v + 1 := by exact_mod_cast (by linarith : (κ : ℝ) ≤ 2 * v + 1)
    have q5 : 2 * v ≤ κ + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * v ≤ κ + 1)
    have q6 : 2 * (τ + κ) + 4 * ρ ≤ m + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (τ + κ) + 4 * ρ ≤ m + 1)
    have q7 : m ≤ 2 * (τ + κ) + 4 * ρ + 1 := by
      exact_mod_cast (by linarith : (m : ℝ) ≤ 2 * (τ + κ) + 4 * ρ + 1)
    have q8 : 2 * α + m ≤ 2 * φ := by exact_mod_cast (by linarith : (2 : ℝ) * α + m ≤ 2 * φ)
    have q9 : 2 * φ ≤ 2 * α + m + 2 := by
      exact_mod_cast (by linarith : (2 : ℝ) * φ ≤ 2 * α + m + 2)
    omega
  · rintro ⟨hρ, hz1, hz2, hz3, hz4, h3, h4, h5, h6⟩
    subst hz1 hz2 hz3 hz4
    have r1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have r4 : (22 : ℝ) * ρ ≤ m + 1 := by exact_mod_cast h3
    have r5 : (m : ℝ) ≤ 22 * ρ + 1 := by exact_mod_cast h4
    have r6 : (2 : ℝ) * (3 * ρ) + m ≤ 2 * φ := by exact_mod_cast h5
    have r7 : (2 : ℝ) * φ ≤ 2 * (3 * ρ) + m + 2 := by exact_mod_cast h6
    refine ⟨by omega, by omega, by omega, hρ, by omega, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · push_cast; ring
    · push_cast; ring
    · push_cast; ring
    · rw [abs_le]; push_cast; constructor <;> linarith
    · rw [abs_le]; push_cast; constructor <;> linarith
    · push_cast; linarith
    · push_cast; linarith

/-- `B = 1, R = 2`: part (b) requires `α = τ = 3r`, `κ = 6r`, `ρ = r`, `v = 3r`, and gives
`n = 36r - 1, …, 36r + 2`. -/
theorem example_1_2_requires {α τ κ ρ v m φ : ℕ} (hc : CorBConds 1 2 α τ κ ρ v m φ) :
    α = 3 * ρ ∧ τ = 3 * ρ ∧ κ = 6 * ρ ∧ v = 3 * ρ ∧
      36 * ρ ≤ φ + m + 1 ∧ φ + m ≤ 36 * ρ + 2 := by
  obtain ⟨hρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (conds_1_2 _ _ _ _ _ _ _).1 hc
  refine ⟨h1, h2, h3, h4, by omega, by omega⟩

/-- `B = 1, R = 2`: the deck sizes of part (b) are exactly `36r - 1, …, 36r + 2` (`r ≥ 1`). -/
theorem example_1_2_sizes (n : ℕ) :
    CorBSizes 1 2 n ↔ ∃ r : ℕ, 1 ≤ r ∧ 36 * r - 1 ≤ n ∧ n ≤ 36 * r + 2 := by
  constructor
  · rintro ⟨α, τ, κ, ρ, v, m, φ, hc, rfl⟩
    obtain ⟨hρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (conds_1_2 _ _ _ _ _ _ _).1 hc
    exact ⟨ρ, hρ, by omega⟩
  · rintro ⟨r, hr, hn1, hn2⟩
    set t := n + 1 - 36 * r with ht
    refine ⟨3 * r, 3 * r, 6 * r, r, 3 * r, 22 * r - 1 + (t + 1) / 2, n - (22 * r - 1 + (t + 1) / 2),
      (conds_1_2 _ _ _ _ _ _ _).2 ⟨hr, rfl, rfl, rfl, rfl, by omega, by omega, by omega,
        by omega⟩, by omega⟩

end VNGeneral.RaiseCor
