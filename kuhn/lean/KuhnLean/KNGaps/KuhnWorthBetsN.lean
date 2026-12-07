import KuhnLean.KNGaps.KuhnWorthBetsA

/-!
# Kuhn poker with any bet: Theorem `thm:worthbets`(a), the constants and the choice of the strategy

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:worthbets`, second half of the
proof of Theorem `thm:worthbets`(a).

* `sg`, `AA`, `C1`, `del`: the numbers `s`, `A`, `C₁(β)` and `δ` of a rational bet `β = p/q`
  (`AA_div`: `A = (p + q)/gcd(p, 2)`).
* `N3 n β`: `n ≥ n₁(β)` and the four displayed inequalities of the proof; `N3.mono`: they then hold
  for every larger `n`; `exists_N3`: such numbers exist; `n3`: the least of them (`n3_isLeast`,
  `N3_iff_le`). The second inequality implies `n ≥ n₁(β)` (`n1_le_of_i2`, `N3_iff`).
* `C1_one`, `C1_two`, `n3_one`, `n3_two`: the numbers of the text, `C₁(1) = 81/16`, `C₁(2) = 57/8`,
  `n₃(1) = 49`, `n₃(2) = 37`; also the bets `1/2` and `3`.
* `choice`, `bounds`, `params`: the choice of `t` and `j`, and the conditions on `b_L`, `b_H`, `k_H`
  and `k_M`.
* `exists_pure`, `cert_a`: for `n ≥ n₃(β)` a strategy without randomisation with `L(x) = 0` and
  `R(x) ≤ C₁(β)`, so that it guarantees `n(n-1)V(n) - C₁(β)` over the deals.
-/

namespace KNGaps.KuhnWorthBets

open Kuhn Finset

/-! ### The constants -/

/-- `s = gcd(p, 2)` for the bet `β = p/q` in lowest terms. -/
def sg (β : ℚ) : ℕ := Nat.gcd β.num.natAbs 2

/-- `A = (p + q)/s`. -/
def AA (β : ℚ) : ℚ := ((β.num : ℚ) + β.den) / sg β

/-- `C₁(β) = (2+β)²/16 + (2+β)/2 + βA²/4 + βA`. -/
def C1 (β : ℚ) : ℚ := (2 + β) ^ 2 / 16 + (2 + β) / 2 + β * AA β ^ 2 / 4 + β * AA β

/-- `δ = (2+β)(1/2 + A)/(2+2β)`. -/
def del (β : ℚ) : ℚ := (2 + β) * (1 / 2 + AA β) / (2 + 2 * β)

/-- The conditions that define `n₃(β)`: `n ≥ n₁(β)` and, with `m = n - 1`, the four inequalities
`(1-e)m ≥ 1 + (2-β)/(2+2β) + δ`, `(h-a)m ≥ 1 + (2+β)/4 + β/(2+2β) + βδ/(2+β)`,
`2gm ≥ 2 + β + (2+2β)(A+δ)` and `βgm/(1+β) ≥ A + δ + β/(2+2β)`. -/
structure N3 (n : ℕ) (β : ℚ) : Prop where
  ge_n1 : n1 β ≤ n
  i1 : 1 + (2 - β) / (2 + 2 * β) + del β ≤ (1 - tE β) * ((n : ℚ) - 1)
  i2 : 1 + (2 + β) / 4 + β / (2 + 2 * β) + β * del β / (2 + β) ≤ (tH β - tA β) * ((n : ℚ) - 1)
  i3 : 2 + β + (2 + 2 * β) * (AA β + del β) ≤ 2 * tG β * ((n : ℚ) - 1)
  i4 : AA β + del β + β / (2 + 2 * β) ≤ β * tG β * ((n : ℚ) - 1) / (1 + β)

open Classical in
/-- `n₃(β)`: the least `n ≥ n₁(β)` for which the four inequalities hold. -/
noncomputable def n3 (β : ℚ) : ℕ := if h : ∃ n, N3 n β then Nat.find h else 0

lemma sg_pos (β : ℚ) : 0 < sg β := Nat.gcd_pos_of_pos_right _ (by norm_num)

/-- For `p` and `q` without a common factor, `A = (p + q)/gcd(p, 2)` for the bet `p/q`. -/
lemma AA_div {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    AA ((p : ℚ) / q) = ((p : ℚ) + q) / Nat.gcd p 2 := by
  have e1 : ((p : ℚ) / q).num = p := by
    have := Rat.num_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
      (by simpa using hpq)
    simpa using this
  have e2 : ((p : ℚ) / q).den = q := by
    have := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
      (by simpa using hpq)
    exact_mod_cast (by simpa using this : (((p : ℚ) / q).den : ℤ) = q)
  rw [AA, sg, e1, e2]
  simp

section constants

variable {β : ℚ}

lemma one_sub_tE (hβ : 0 < β) : 1 - tE β = 2 / ((1 + β) * (2 + β)) := by
  rw [tE]; field_simp; ring

lemma tH_sub_tA (hβ : 0 < β) : tH β - tA β = β ^ 2 / ((1 + β) * (2 + β) ^ 2) := by
  rw [tH, tA]; field_simp; ring

/-- The four inequalities then hold for every larger `n` as well. -/
theorem N3.mono (hβ : 0 < β) {n n' : ℕ} (h : N3 n β) (hn : n ≤ n') : N3 n' β := by
  have hm : (n : ℚ) - 1 ≤ (n' : ℚ) - 1 := by
    have : (n : ℚ) ≤ n' := by exact_mod_cast hn
    linarith
  have c1 : 0 ≤ 1 - tE β := by rw [one_sub_tE hβ]; positivity
  have c2 : 0 ≤ tH β - tA β := by rw [tH_sub_tA hβ]; positivity
  have c3 : 0 ≤ tG β := by rw [tG]; positivity
  refine ⟨h.ge_n1.trans (by exact_mod_cast hn), h.i1.trans ?_, h.i2.trans ?_, h.i3.trans ?_,
    h.i4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left hm c1
  · exact mul_le_mul_of_nonneg_left hm c2
  · exact mul_le_mul_of_nonneg_left hm (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)

/-- A linear function with positive slope exceeds any bound. -/
lemma exists_linear {c : ℚ} (hc : 0 < c) (b : ℚ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b ≤ c * ((n : ℚ) - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b / c + 1)
  refine ⟨N, fun n hn => ?_⟩
  have : (N : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : b / c ≤ (n : ℚ) - 1 := by linarith
  rw [div_le_iff₀ hc] at h2
  linarith

/-- There are numbers of cards for which the conditions hold. -/
theorem exists_N3 (hβ : 0 < β) : ∃ n, N3 n β := by
  have c1 : 0 < 1 - tE β := by rw [one_sub_tE hβ]; positivity
  have c2 : 0 < tH β - tA β := by rw [tH_sub_tA hβ]; positivity
  have c3 : 0 < 2 * tG β := by rw [tG]; positivity
  have c4 : 0 < β * tG β / (1 + β) := by rw [tG]; positivity
  obtain ⟨n0, h0⟩ := exists_nat_ge (Kuhn.n1 β)
  obtain ⟨n1, h1⟩ := exists_linear c1 (1 + (2 - β) / (2 + 2 * β) + del β)
  obtain ⟨n2, h2⟩ := exists_linear c2
    (1 + (2 + β) / 4 + β / (2 + 2 * β) + β * del β / (2 + β))
  obtain ⟨n3, h3⟩ := exists_linear c3 (2 + β + (2 + 2 * β) * (AA β + del β))
  obtain ⟨n4, h4⟩ := exists_linear c4 (AA β + del β + β / (2 + 2 * β))
  have k4 := h4 (n0 + n1 + n2 + n3 + n4) (by omega)
  refine ⟨n0 + n1 + n2 + n3 + n4, ⟨h0.trans (by exact_mod_cast (by omega)), h1 _ (by omega),
    h2 _ (by omega), h3 _ (by omega), k4.trans (le_of_eq ?_)⟩⟩
  ring

theorem n3_spec (hβ : 0 < β) : N3 (n3 β) β := by
  classical
  rw [n3, dite_eq_left (exists_N3 hβ)]
  exact Nat.find_spec (exists_N3 hβ)

/-- `n₃(β)` is the least number that meets the conditions. -/
theorem n3_isLeast (hβ : 0 < β) : IsLeast {n | N3 n β} (n3 β) := by
  classical
  refine ⟨n3_spec hβ, fun n hn => ?_⟩
  rw [n3, dite_eq_left (exists_N3 hβ)]
  exact Nat.find_min' (exists_N3 hβ) hn

/-- The conditions hold exactly for `n ≥ n₃(β)`. -/
theorem N3_iff_le (hβ : 0 < β) {n : ℕ} : N3 n β ↔ n3 β ≤ n :=
  ⟨fun h => (n3_isLeast hβ).2 h, fun h => (n3_spec hβ).mono hβ h⟩

/-- A number `n₃` for which the conditions hold and fail just below is `n₃(β)`. -/
lemma n3_eq (hβ : 0 < β) {n : ℕ} (h1 : N3 (n + 1) β) (h2 : ¬ N3 n β) : n3 β = n + 1 := by
  rw [N3_iff_le hβ] at h1 h2
  omega

end constants

/-! ### The numbers of the text -/

section numbers

lemma AA_one : AA 1 = 2 := by
  have h := AA_div (p := 1) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma AA_two : AA 2 = 3 / 2 := by
  have h := AA_div (p := 2) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma AA_half : AA (1 / 2) = 3 := by
  have h := AA_div (p := 1) (q := 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma AA_three : AA 3 = 4 := by
  have h := AA_div (p := 3) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- `C₁(1) = 81/16`. -/
theorem C1_one : C1 1 = 81 / 16 := by norm_num [C1, AA_one]

/-- `C₁(2) = 57/8`. -/
theorem C1_two : C1 2 = 57 / 8 := by norm_num [C1, AA_two]

/-- `C₁(1/2) = 273/64`. -/
theorem C1_half : C1 (1 / 2) = 273 / 64 := by rw [C1, AA_half]; norm_num

/-- `C₁(3) = 449/16`. -/
theorem C1_three : C1 3 = 449 / 16 := by norm_num [C1, AA_three]

/-- `n₃(1) = 49`. -/
theorem n3_one : n3 1 = 49 := by
  refine n3_eq (by norm_num) ⟨?_, ?_, ?_, ?_, ?_⟩ fun h => ?_
  · norm_num [Kuhn.n1, n0]
  · norm_num [del, AA_one, tE]
  · norm_num [del, AA_one, tH, tA]
  · norm_num [del, AA_one, tG]
  · norm_num [del, AA_one, tG]
  · have := h.i2
    norm_num [del, AA_one, tH, tA] at this

/-- `n₃(2) = 37`. -/
theorem n3_two : n3 2 = 37 := by
  refine n3_eq (by norm_num) ⟨?_, ?_, ?_, ?_, ?_⟩ fun h => ?_
  · norm_num [Kuhn.n1, n0]
  · norm_num [del, AA_two, tE]
  · norm_num [del, AA_two, tH, tA]
  · norm_num [del, AA_two, tG]
  · norm_num [del, AA_two, tG]
  · have := h.i2
    norm_num [del, AA_two, tH, tA] at this

/-- `n₃(1/2) = 93`. -/
theorem n3_half : n3 (1 / 2) = 93 := by
  refine n3_eq (by norm_num) ⟨?_, ?_, ?_, ?_, ?_⟩ fun h => ?_
  · norm_num [Kuhn.n1, n0]
  · rw [del, AA_half]; norm_num [tE]
  · rw [del, AA_half]; norm_num [tH, tA]
  · rw [del, AA_half]; norm_num [tG]
  · rw [del, AA_half]; norm_num [tG]
  · have := h.i4
    rw [del, AA_half] at this
    norm_num [tG] at this

/-- `n₃(3) = 51`. -/
theorem n3_three : n3 3 = 51 := by
  refine n3_eq (by norm_num) ⟨?_, ?_, ?_, ?_, ?_⟩ fun h => ?_
  · norm_num [Kuhn.n1, n0]
  · norm_num [del, AA_three, tE]
  · norm_num [del, AA_three, tH, tA]
  · norm_num [del, AA_three, tG]
  · norm_num [del, AA_three, tG]
  · have := h.i3
    norm_num [del, AA_three, tG] at this

end numbers

/-! ### The whole numbers `b_L`, `b_H`, `k_M` -/

section params

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The choice of `t` and `j`: whole numbers with `|j| ≤ A` and `|W₁| ≤ (2+β)/2`, where
`W₁ = (2+2β)T - (2+2β)b_H + (2+β)j + β - 2M` and `b_H = rt`. -/
lemma choice [FloorRing K] {β A Y M : K} (hβ : 0 < β) {p r : ℕ} (hp : 1 ≤ p)
    (hr : β * r = (2 + β) * p) (hA : (p : K) + r = 2 * A) :
    ∃ t j : ℤ, |(j : K)| ≤ A ∧
      |(2 + 2 * β) * Y - (2 + 2 * β) * (r * t) + (2 + β) * j + β - 2 * M| ≤ (2 + β) / 2 := by
  have h2 : 0 < 2 + β := by linarith
  have hp' : (1 : K) ≤ p := by exact_mod_cast hp
  have hr0 : (0 : K) ≤ r := Nat.cast_nonneg r
  have hNpos : 0 < (p : K) + r := by linarith
  set c0 : K := ((2 + 2 * β) * Y + β - 2 * M) / (2 + β) with hc0
  have ec0 : (2 + β) * c0 = (2 + 2 * β) * Y + β - 2 * M := by
    rw [hc0]; field_simp
  set u : ℤ := round (-c0) with hu
  have hu1 : |-c0 - (u : K)| ≤ 1 / 2 := abs_sub_round (-c0)
  set t : ℤ := -round ((u : K) / ((p : K) + r)) with ht
  refine ⟨t, u + ((p : ℤ) + r) * t, ?_, ?_⟩
  · have e := abs_sub_round ((u : K) / ((p : K) + r))
    have e2 : ((u + ((p : ℤ) + r) * t : ℤ) : K) =
        ((p : K) + r) * ((u : K) / ((p : K) + r) - (round ((u : K) / ((p : K) + r)) : K)) := by
      rw [ht]; push_cast; field_simp; ring
    rw [e2, abs_mul, abs_of_pos hNpos]
    calc ((p : K) + r) * |(u : K) / ((p : K) + r) - (round ((u : K) / ((p : K) + r)) : K)|
        ≤ ((p : K) + r) * (1 / 2) := mul_le_mul_of_nonneg_left e hNpos.le
      _ = A := by rw [hA]; ring
  · have e3 : (2 + 2 * β) * Y - (2 + 2 * β) * (r * t) +
        (2 + β) * ((u + ((p : ℤ) + r) * t : ℤ) : K) + β - 2 * M = (2 + β) * (u + c0) := by
      push_cast
      linear_combination (-t : K) * hr - ec0
    rw [e3, abs_mul, abs_of_pos h2]
    have : |(u : K) + c0| ≤ 1 / 2 := by
      rw [← abs_neg]; convert hu1 using 2; ring
    calc (2 + β) * |(u : K) + c0| ≤ (2 + β) * (1 / 2) := mul_le_mul_of_nonneg_left this h2.le
      _ = (2 + β) / 2 := by ring

/-- The bounds of `b_L`, `b_H` (here `B`), `k_H = T - b_H` and `k_M = k_H + j`, from
`|W₁| ≤ (2+β)/2`, `|j| ≤ A` and the four inequalities: `b_H > 0`, `μ - b_L ≥ 1 + (2+β)/4`, `k_H ≥ A`
and `k_M ≤ M`. The four inequalities are written with `μ = hm` and `ν = (1-e)m + μ`. -/
lemma bounds {β μ ν φ ψ A δ B j T M bL : K} (hβ : 0 < β) (hμν : (2 + β) * μ = β * ν)
    (hφ : 0 ≤ φ) (hφ' : φ < 1) (hψ : 0 ≤ ψ) (hψ' : ψ < 1) (hT : T = ν - ψ)
    (hM : M = (1 + β) * μ - 1 + φ + ψ) (hδ : (2 + 2 * β) * δ = (2 + β) * (1 / 2 + A))
    (hbL : β * B = (2 + β) * bL) (hj : |j| ≤ A)
    (hW : |(2 + 2 * β) * T - (2 + 2 * β) * B + (2 + β) * j + β - 2 * M| ≤ (2 + β) / 2)
    (I1 : 1 + (2 - β) / (2 + 2 * β) + δ ≤ ν - μ)
    (I2 : 1 + (2 + β) / 4 + β / (2 + 2 * β) + β * δ / (2 + β) ≤ β * μ / (2 + β))
    (I3 : 2 + β + (2 + 2 * β) * (A + δ) ≤ 2 * (1 + β) * μ)
    (I4 : A + δ + β / (2 + 2 * β) ≤ β * μ) :
    0 < B ∧ 1 + (2 + β) / 4 ≤ μ - bL ∧ A ≤ T - B ∧ T - B + j ≤ M := by
  have hD : 0 < 2 + 2 * β := by linarith
  have h2 : 0 < 2 + β := by linarith
  obtain ⟨hj1, hj2⟩ := abs_le.1 hj
  obtain ⟨hW1, hW2⟩ := abs_le.1 hW
  have l1 : (2 + β) * j ≤ (2 + β) * A := mul_le_mul_of_nonneg_left hj2 h2.le
  have l2 : (2 + β) * (-A) ≤ (2 + β) * j := mul_le_mul_of_nonneg_left hj1 h2.le
  -- `|b_H - b_H*| ≤ δ`
  have b1 : (2 + 2 * β) * T - 2 * M + β - (2 + 2 * β) * δ ≤ (2 + 2 * β) * B := by linarith
  have b2 : (2 + 2 * β) * B ≤ (2 + 2 * β) * T - 2 * M + β + (2 + 2 * β) * δ := by linarith
  -- the four inequalities without denominators
  have I1' : (2 + 2 * β) + (2 - β) + (2 + 2 * β) * δ ≤ (2 + 2 * β) * (ν - μ) := by
    have := mul_le_mul_of_nonneg_left I1 hD.le
    have e : (2 + 2 * β) * ((2 - β) / (2 + 2 * β)) = 2 - β := by field_simp
    linarith
  have I4' : (2 + 2 * β) * (A + δ) + β ≤ (2 + 2 * β) * (β * μ) := by
    have := mul_le_mul_of_nonneg_left I4 hD.le
    have e : (2 + 2 * β) * (β / (2 + 2 * β)) = β := by field_simp
    linarith
  subst hT hM
  have p1 : 0 ≤ (2 + 2 * β) * (1 - ψ) := mul_nonneg hD.le (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 < (2 + 2 * β) * B := by linarith
    exact (mul_pos_iff_of_pos_left hD).1 this
  · have b3 : (2 + 2 * β) * B ≤ (2 + 2 * β) * (ν - μ) + (2 + β) + (2 + 2 * β) * δ := by
      have : 0 ≤ (2 + 2 * β) * ψ := mul_nonneg hD.le hψ
      linarith
    have b4 : B ≤ (ν - μ) + (2 + β) / (2 + 2 * β) + δ := by
      refine le_of_mul_le_mul_left ?_ hD
      have e : (2 + 2 * β) * ((2 + β) / (2 + 2 * β)) = 2 + β := by field_simp
      linarith
    have b5 : bL ≤ 2 * μ / (2 + β) + β / (2 + 2 * β) + β * δ / (2 + β) := by
      refine le_of_mul_le_mul_left ?_ h2
      rw [← hbL]
      have e : (2 + β) * (2 * μ / (2 + β) + β / (2 + 2 * β) + β * δ / (2 + β)) =
          β * ((ν - μ) + (2 + β) / (2 + 2 * β) + δ) := by
        field_simp
        linear_combination (2 * (1 + β)) * hμν
      rw [e]
      exact mul_le_mul_of_nonneg_left b4 hβ.le
    have e2 : μ - 2 * μ / (2 + β) = β * μ / (2 + β) := by field_simp; ring
    linarith
  · refine le_of_mul_le_mul_left ?_ hD
    linarith
  · refine le_of_mul_le_mul_left ?_ hD
    have p2 : 0 ≤ β * (φ + ψ) := mul_nonneg hβ.le (by linarith)
    have l3 : (2 + 2 * β) * j ≤ (2 + 2 * β) * A := mul_le_mul_of_nonneg_left hj2 hD.le
    linarith

/-- **The choice of the strategy.** Let `p` and `r` be whole numbers with `βr = (2+β)p` and
`p + r = 2A`. Under the four inequalities, written with `μ = hm` and `ν = (1-e)m + μ`, there are
whole numbers `t ≥ 1` and `j` such that for `b_L = pt`, `b_H = rt`, `k_H = T - b_H`, `k_M = k_H + j`
all the conditions of the proof hold: `0 ≤ b_L ≤ d₁ - 1`, `0 ≤ k_M ≤ M` and `b_H ≤ T` (`CValid`),
`βb_H = (2+β)b_L`, `|j| ≤ A ≤ k_H`, `|W₁| ≤ (2+β)/2` and `d₁ - b_L ≥ 1 + (2+β)/4`. -/
theorem params [FloorRing K] {n X Y L : ℕ} {β μ ν la π σ θ A δ : K}
    (h : Hyp n β μ ν la π σ θ X Y L) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hM : X + Y + 3 ≤ n) {p r : ℕ}
    (hp : 1 ≤ p) (hr : β * r = (2 + β) * p) (hA : (p : K) + r = 2 * A)
    (hδ : (2 + 2 * β) * δ = (2 + β) * (1 / 2 + A))
    (I1 : 1 + (2 - β) / (2 + 2 * β) + δ ≤ ν - μ)
    (I2 : 1 + (2 + β) / 4 + β / (2 + 2 * β) + β * δ / (2 + β) ≤ β * μ / (2 + β))
    (I3 : 2 + β + (2 + 2 * β) * (A + δ) ≤ 2 * (1 + β) * μ)
    (I4 : A + δ + β / (2 + 2 * β) ≤ β * μ) :
    ∃ (t kM : ℕ) (j : ℤ), 1 ≤ t ∧ CValid n X Y (p * t) kM (r * t) .F .K ∧
      β * ((r * t : ℕ) : K) = (2 + β) * ((p * t : ℕ) : K) ∧
      |(j : K)| ≤ A ∧ (kM : K) = Y - ((r * t : ℕ) : K) + j ∧ A ≤ (Y : K) - ((r * t : ℕ) : K) ∧
      |(2 + β) * kM + β * (Y - ((r * t : ℕ) : K)) + β - 2 * ((n : K) - Y - X - 2)| ≤
        (2 + β) / 2 ∧
      1 + (2 + β) / 4 ≤ (X : K) + 1 - ((p * t : ℕ) : K) := by
  have hβ := h.hβ
  have hm := rest_eq h
  have hr0 : (0 : K) ≤ r := Nat.cast_nonneg r
  obtain ⟨t', j, hj, hW⟩ := choice (Y := (Y : K)) (M := (n : K) - Y - X - 2) hβ hp hr hA
  have hbL : β * ((r : K) * t') = (2 + β) * ((p : K) * t') := by
    linear_combination (t' : K) * hr
  obtain ⟨g1, g2, g3, g4⟩ := bounds (φ := μ - X) (ψ := ν - Y) (T := (Y : K)) hβ h.hμν
    (by linarith [h.hX]) (by linarith [h.hX']) (by linarith [h.hY]) (by linarith [h.hY'])
    (by ring) (by linear_combination hm) hδ hbL hj hW I1 I2 I3 I4
  -- `t ≥ 1`
  have ht : 1 ≤ t' := by
    have h1 : (0 : K) < t' := by
      by_contra hc
      exact absurd g1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr0 (not_lt.1 hc)))
    have : (0 : ℤ) < t' := by exact_mod_cast h1
    omega
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, t' = t := ⟨t'.toNat, by omega⟩
  have ht1 : 1 ≤ t := by exact_mod_cast ht
  simp only [Int.cast_natCast] at hW hbL g1 g2 g3 g4
  -- `k_M ≥ 0`
  have hkM0 : 0 ≤ (Y : ℤ) - r * t + j := by
    have : (0 : K) ≤ (Y : K) - r * t + j := by linarith [(abs_le.1 hj).1]
    exact_mod_cast this
  obtain ⟨kM, hkM⟩ : ∃ kM : ℕ, (Y : ℤ) - r * t + j = kM := ⟨((Y : ℤ) - r * t + j).toNat, by omega⟩
  have ekM : (kM : K) = Y - ((r * t : ℕ) : K) + j := by
    have : ((kM : ℤ) : K) = ((Y : ℤ) - r * t + j : ℤ) := by rw [hkM]
    push_cast at this ⊢
    exact this
  have c1 : ((p * t : ℕ) : K) = p * (t : K) := Nat.cast_mul p t
  have c2 : ((r * t : ℕ) : K) = r * (t : K) := Nat.cast_mul r t
  have hAnn : 0 ≤ A := (abs_nonneg _).trans hj
  -- the conditions
  have v1 : p * t ≤ X := by
    have : ((p * t : ℕ) : K) < ((X : ℕ) : K) := by
      rw [c1]; linarith [h.hX']
    exact (Nat.cast_lt.1 this).le
  have v2 : kM + X + Y + 2 ≤ n := by
    have : ((kM + X + Y + 2 : ℕ) : K) ≤ ((n : ℕ) : K) := by
      push_cast
      rw [ekM, c2]
      linarith
    exact Nat.cast_le.1 this
  have v3 : r * t ≤ Y := by
    have : ((r * t : ℕ) : K) ≤ ((Y : ℕ) : K) := by rw [c2]; linarith
    exact Nat.cast_le.1 this
  refine ⟨t, kM, j, ht1, ⟨hX, hY, hM, by simpa [Act.ind] using v1, by simp [Act.ind], v2, v3,
    by decide⟩, ?_, hj, ekM, ?_, ?_, ?_⟩
  · rw [c1, c2]; exact hbL
  · rw [c2]; exact g3
  · have e : (2 + β) * (kM : K) + β * (Y - ((r * t : ℕ) : K)) + β - 2 * ((n : K) - Y - X - 2) =
        (2 + 2 * β) * Y - (2 + 2 * β) * (r * (t : K)) + (2 + β) * j + β -
          2 * ((n : K) - Y - X - 2) := by
      rw [ekM, c2]; ring
    rw [e]; exact hW
  · rw [c1]; linarith [h.hX']

end params

/-! ### The whole numbers `p/s` and `(2q+p)/s` -/

section whole

variable {β : ℚ}

/-- `p/s` for the bet `β = p/q` in lowest terms. -/
def pp (β : ℚ) : ℕ := β.num.natAbs / sg β

/-- `(2q+p)/s` for the bet `β = p/q` in lowest terms. -/
def rr (β : ℚ) : ℕ := (2 * β.den + β.num.natAbs) / sg β

lemma sg_mul_pp (β : ℚ) : sg β * pp β = β.num.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma sg_mul_rr (β : ℚ) : sg β * rr β = 2 * β.den + β.num.natAbs :=
  Nat.mul_div_cancel' (dvd_add ((Nat.gcd_dvd_right _ _).mul_right _) (Nat.gcd_dvd_left _ _))

lemma natAbs_num (hβ : 0 < β) : ((β.num.natAbs : ℕ) : ℚ) = β.num := by
  have : ((β.num.natAbs : ℕ) : ℤ) = β.num := Int.natAbs_of_nonneg (Rat.num_pos.2 hβ).le
  rw [← Int.cast_natCast, this]

lemma one_le_pp (hβ : 0 < β) : 1 ≤ pp β := by
  have h1 := sg_mul_pp β
  have h2 : 0 < β.num.natAbs := Int.natAbs_pos.2 (Rat.num_pos.2 hβ).ne'
  rw [← h1] at h2
  exact Nat.pos_of_mul_pos_left h2

/-- `p/s + (2q+p)/s = 2A`. -/
lemma pp_add_rr (hβ : 0 < β) : (pp β : ℚ) + rr β = 2 * AA β := by
  have hs : (0 : ℚ) < sg β := by exact_mod_cast sg_pos β
  have h1 : (sg β : ℚ) * pp β = β.num := by
    rw [← natAbs_num hβ]; exact_mod_cast sg_mul_pp β
  have h2 : (sg β : ℚ) * rr β = 2 * β.den + β.num := by
    rw [← natAbs_num hβ]; exact_mod_cast sg_mul_rr β
  rw [AA]
  field_simp
  linear_combination h1 + h2

/-- `β(2q+p)/s = (2+β)p/s`. -/
lemma beta_mul_rr (hβ : 0 < β) : β * rr β = (2 + β) * pp β := by
  have hs : (0 : ℚ) < sg β := by exact_mod_cast sg_pos β
  have hd : (0 : ℚ) < β.den := by exact_mod_cast β.den_pos
  have h1 : (sg β : ℚ) * pp β = β.num := by
    rw [← natAbs_num hβ]; exact_mod_cast sg_mul_pp β
  have h2 : (sg β : ℚ) * rr β = 2 * β.den + β.num := by
    rw [← natAbs_num hβ]; exact_mod_cast sg_mul_rr β
  have h3 : β * β.den = β.num := Rat.mul_den_eq_num β
  refine mul_left_cancel₀ hs.ne' ?_
  linear_combination β * h2 - (2 + β) * h1 + 2 * h3

lemma AA_pos (hβ : 0 < β) : 0 < AA β := by
  have h1 := pp_add_rr hβ
  have h2 : (1 : ℚ) ≤ pp β := by exact_mod_cast one_le_pp hβ
  have h3 : (0 : ℚ) ≤ rr β := Nat.cast_nonneg _
  linarith

/-- The second of the four inequalities implies `n ≥ n₁(β)`. -/
lemma n1_le_of_i2 (hβ : 0 < β) {n : ℕ}
    (h : 1 + (2 + β) / 4 + β / (2 + 2 * β) + β * del β / (2 + β) ≤ (tH β - tA β) * ((n : ℚ) - 1)) :
    n1 β ≤ n := by
  have hA := AA_pos hβ
  have hdel : 0 < del β := by rw [del]; positivity
  have h1 : 0 < β / (2 + 2 * β) := by positivity
  have h2 : 0 < β * del β / (2 + β) := by positivity
  rw [tH_sub_tA hβ] at h
  have h3 : 1 + (2 + β) / 4 ≤ β ^ 2 / ((1 + β) * (2 + β) ^ 2) * ((n : ℚ) - 1) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  have hb2 : 0 < β ^ 2 := by positivity
  have hb3 : 0 < β ^ 3 := by positivity
  have hb4 : 0 < β ^ 4 := by positivity
  refine max_le (max_le ?_ ?_) ?_
  · refine le_of_mul_le_mul_left ?_ hb2
    have e : β ^ 2 * (4 + β + 2 / β) = 4 * β ^ 2 + β ^ 3 + 2 * β := by field_simp
    rw [e]
    linarith
  · refine le_of_mul_le_mul_left ?_ hb2
    linarith
  · refine le_of_mul_le_mul_left ?_ hb2
    have e : β ^ 2 * ((1 + β) * (2 + β) ^ 2 / β ^ 2 + (β + 4) / 2) =
        (1 + β) * (2 + β) ^ 2 + β ^ 2 * ((β + 4) / 2) := by field_simp
    rw [e]
    linarith

/-- The conditions that define `n₃(β)` are the four inequalities. -/
theorem N3_iff (hβ : 0 < β) {n : ℕ} : N3 n β ↔
    1 + (2 - β) / (2 + 2 * β) + del β ≤ (1 - tE β) * ((n : ℚ) - 1) ∧
    1 + (2 + β) / 4 + β / (2 + 2 * β) + β * del β / (2 + β) ≤ (tH β - tA β) * ((n : ℚ) - 1) ∧
    2 + β + (2 + 2 * β) * (AA β + del β) ≤ 2 * tG β * ((n : ℚ) - 1) ∧
    AA β + del β + β / (2 + 2 * β) ≤ β * tG β * ((n : ℚ) - 1) / (1 + β) :=
  ⟨fun h => ⟨h.i1, h.i2, h.i3, h.i4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨n1_le_of_i2 hβ h2, h1, h2, h3, h4⟩⟩

end whole

/-! ### The strategy for `n ≥ n₃(β)` -/

section cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma cast_n0 (β : ℚ) : n0 (β : K) = ((n0 β : ℚ) : K) := by
  simp [n0]

variable [FloorRing K]

/-- For `n ≥ n₃(β)`: a strategy of the first player without randomisation with `L(x) = 0` and
`R(x) ≤ C₁(β)` against `y_n`. -/
theorem exists_pure {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n3 β ≤ n) :
    n0 (β : K) ≤ n ∧ ∃ x : First K, IsFirst n x ∧ IsPure1 n x ∧ Lx n (β : K) (yn n β) x = 0 ∧
      Rx n (β : K) x (yn n β) ≤ (C1 β : K) := by
  have hN := (N3_iff_le hβ).2 hn
  have hb : (0 : K) < (β : K) := Rat.cast_pos.2 hβ
  have hn0 : n0 (β : K) ≤ n := by
    rw [cast_n0]
    have h1 : n0 β ≤ (n : ℚ) := (le_max_left _ _).trans hN.ge_n1
    exact_mod_cast h1
  refine ⟨hn0, ?_⟩
  have h := hyp_of_le hb hn0
  obtain ⟨hX, hY, hM⟩ := groups hb hn0
  have hD : (0 : K) < 2 + 2 * (β : K) := by linarith
  have h2 : (0 : K) < 2 + (β : K) := by linarith
  have h1 : (0 : K) < 1 + (β : K) := by linarith
  -- the constants in `K`
  have hr : (β : K) * rr β = (2 + (β : K)) * pp β := by exact_mod_cast beta_mul_rr hβ
  have hA : (pp β : K) + rr β = 2 * (AA β : K) := by exact_mod_cast pp_add_rr hβ
  have hδ : (2 + 2 * (β : K)) * (del β : K) = (2 + (β : K)) * (1 / 2 + (AA β : K)) := by
    have e : (2 + 2 * β) * del β = (2 + β) * (1 / 2 + AA β) := by
      rw [del]; field_simp
    have e' := congrArg (Rat.cast : ℚ → K) e
    push_cast at e'
    exact e'
  -- the four inequalities
  have I1 : 1 + (2 - (β : K)) / (2 + 2 * β) + (del β : K) ≤ nu n (β : K) - mu n (β : K) := by
    have i := hN.i1
    rw [one_sub_tE hβ] at i
    have i' := (Rat.cast_le (K := K)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu, nu]; field_simp; ring
  have I2 : 1 + (2 + (β : K)) / 4 + β / (2 + 2 * β) + β * (del β : K) / (2 + β) ≤
      β * mu n (β : K) / (2 + β) := by
    have i := hN.i2
    rw [tH_sub_tA hβ] at i
    have i' := (Rat.cast_le (K := K)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  have I3 : 2 + (β : K) + (2 + 2 * β) * ((AA β : K) + (del β : K)) ≤
      2 * (1 + β) * mu n (β : K) := by
    have i := hN.i3
    rw [tG] at i
    have i' := (Rat.cast_le (K := K)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  have I4 : (AA β : K) + (del β : K) + β / (2 + 2 * β) ≤ β * mu n (β : K) := by
    have i := hN.i4
    rw [tG] at i
    have i' := (Rat.cast_le (K := K)).2 i
    push_cast at i'
    refine i'.trans (le_of_eq ?_)
    rw [mu]; field_simp
  obtain ⟨t, kM, j, -, hv, hz, hj, hkM, hA', hW, hL⟩ :=
    params h hX hY hM (one_le_pp hβ) hr hA hδ I1 I2 I3 I4
  set X := ⌊mu n (β : K)⌋₊ with hXdef
  set Y := ⌊nu n (β : K)⌋₊ with hYdef
  set bL := pp β * t with hbL
  set bH := rr β * t with hbH
  have hAnn : (0 : K) ≤ (AA β : K) := (abs_nonneg _).trans hj
  obtain ⟨e1, e2⟩ := w_d1_d2 (K := K) (β := (β : K)) hv
  have eW2 : -(β : K) * ((kM : K) - ((Y : K) - bH)) = -((β : K) * j) := by rw [hkM]; ring
  rw [eW2] at e2
  set W1 : K := (2 + (β : K)) * kM + β * ((Y : K) - bH) + β - 2 * ((n : K) - Y - X - 2) with hW1
  have aW2 : |-((β : K) * j)| ≤ (β : K) * (AA β : K) := by
    rw [abs_neg, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hj hb.le
  have hRx := Rx_canon_le h hv hz e1 e2 (by linarith)
    (aW2.trans (by nlinarith))
  refine ⟨xw n X Y bL kM bH, ofAct_isFirst _ _, ofAct_pure _ _, Lx_canon h hv, ?_⟩
  refine hRx.trans ?_
  have s1 : W1 ^ 2 ≤ ((2 + (β : K)) / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hW).1])
    (abs_le.1 hW).2
  have s2 : (-((β : K) * j)) ^ 2 ≤ ((β : K) * (AA β : K)) ^ 2 :=
    sq_le_sq' (abs_le.1 aW2).1 (abs_le.1 aW2).2
  have s3 : (-((β : K) * j)) ^ 2 / (4 * (β : K)) ≤ (β : K) * (AA β : K) ^ 2 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    refine s2.trans (le_of_eq ?_)
    ring
  rw [C1]
  push_cast
  have s4 : W1 ^ 2 / 4 ≤ (2 + (β : K)) ^ 2 / 16 := by
    rw [div_le_iff₀ (by norm_num)]
    refine s1.trans (le_of_eq ?_)
    ring
  linarith

/-- **Theorem `thm:worthbets`(a), as a certificate.** For every rational bet `β > 0` and every
`n ≥ n₃(β)` the first player has a strategy without randomisation that wins at least
`n(n-1)V(n) - C₁(β)` over the `n(n-1)` deals against every strategy of the second player. -/
theorem cert_a {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n3 β ≤ n) :
    ∃ x : First K, IsFirst n x ∧ IsPure1 n x ∧
      ∀ y, IsSecond n y → valueSum n (β : K) - (C1 β : K) ≤ payoff n (β : K) x y := by
  have hb : (0 : K) < (β : K) := Rat.cast_pos.2 hβ
  obtain ⟨hn0, x, hx, hp, hL, hR⟩ := exists_pure (K := K) hβ hn
  refine ⟨x, hx, hp, fun y hy => le_trans ?_ (guar_le x hy)⟩
  rw [guar_eq_opt hb hn0 x (yn_optY hb hn0), hL]
  linarith

end cert

end KNGaps.KuhnWorthBets
