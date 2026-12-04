import KuhnLean.VonNeumann.Equilibria

/-!
# Theorem 1(b)

`theorem1b` (whole-number bet `b ≥ 1`) and `theorem1b_rat` (rational bet `b = u/v > 0`): the game
with `n ≥ 2` cards has an equilibrium in pure strategies if and only if `n ≤ 2 + b/2`, or there
are whole numbers `s ≥ 1` and `j ∈ {-1, 0, 1}` with `Ls + j(b+2)/2 ≤ n ≤ Ls + j(b+2)/2 + 1`.
Here `L = p₁ + (b+2)t₁`, where `p₁` and `t₁` are the least whole numbers with `(b+2)p₁ = bt₁`;
for a whole-number bet `L = (b+1)(b+4)/gcd(b,2)`.

The proof solves `(b+2)p = bt` in whole numbers by the gcd argument, `p = s p₁` and `t = s t₁`
(`solutions_gen`), and writes the whole number `C ∈ I₂` as `2t + j` (`assembly`).
-/

namespace VonNeumann

/-- The gcd argument: if `cp = at` with `a > 0` and `p ≥ 1`, then `p = s·a/g` and `t = s·c/g`
for a whole number `s ≥ 1`, where `g = gcd(a, c)`. -/
lemma solutions_gen {a c p t : ℕ} (ha : 0 < a) (hp : 1 ≤ p) (h : c * p = a * t) :
    ∃ s, 1 ≤ s ∧ p = s * (a / Nat.gcd a c) ∧ t = s * (c / Nat.gcd a c) := by
  have gpos : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left _ ha
  have cop : Nat.Coprime (a / Nat.gcd a c) (c / Nat.gcd a c) := Nat.coprime_div_gcd_div_gcd gpos
  obtain ⟨a', ha'⟩ : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
  obtain ⟨c', hc'⟩ : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  have e1 : a / Nat.gcd a c = a' := by nth_rw 1 [ha']; rw [Nat.mul_div_cancel_left _ gpos]
  have e2 : c / Nat.gcd a c = c' := by nth_rw 1 [hc']; rw [Nat.mul_div_cancel_left _ gpos]
  rw [e1, e2] at cop ⊢
  have h' : c' * p = a' * t := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    rw [← mul_assoc, ← mul_assoc, ← hc', ← ha', h]
  obtain ⟨s, rfl⟩ : a' ∣ p := cop.dvd_of_dvd_mul_left ⟨t, h'⟩
  have a'pos : 0 < a' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ha'; omega
  refine ⟨s, Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega, by ring, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left a'pos
  rw [← h']; ring

/-- The assembly step: given the least solution `(P, T)` of `(b+2)p = bt`, the condition of
`hasPureEquilibrium_iff` on `p`, `t` and `C` is the window condition with `L = P + (b+2)T`. -/
theorem assembly {b : ℚ} (n : ℕ) {P T : ℕ} (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hPT : (b + 2) * P = b * T)
    (hsol : ∀ p t : ℕ, 1 ≤ p → (b + 2) * p = b * t → ∃ s, 1 ≤ s ∧ p = s * P ∧ t = s * T) :
    (∃ p t C : ℕ, 1 ≤ p ∧ (b + 2) * p = b * t ∧
        2 * ((n : ℚ) - p - 1) ≤ (b + 2) * C ∧ (b + 2) * C ≤ 2 * ((n : ℚ) - p) ∧
        2 * (t : ℚ) - 1 ≤ C ∧ (C : ℚ) ≤ 2 * t + 1) ↔
      ∃ s : ℕ, 1 ≤ s ∧ ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧
        (P + (b + 2) * T) * s + j * ((b + 2) / 2) ≤ n ∧
        (n : ℚ) ≤ (P + (b + 2) * T) * s + j * ((b + 2) / 2) + 1 := by
  constructor
  · rintro ⟨p, t, C, hp, hpt, h1, h2, h3, h4⟩
    obtain ⟨s, hs, rfl, rfl⟩ := hsol p t hp hpt
    refine ⟨s, hs, (C : ℤ) - 2 * (s * T : ℕ), ?_, ?_, ?_⟩
    · exact (Int.cast_le (R := ℚ)).1 (by push_cast at h3 ⊢; linarith)
    · exact (Int.cast_le (R := ℚ)).1 (by push_cast at h4 ⊢; linarith)
    · have key : ((P : ℚ) + (b + 2) * T) * s +
          (((C : ℤ) - 2 * (s * T : ℕ) : ℤ) : ℚ) * ((b + 2) / 2) =
          (s * P : ℕ) + (b + 2) * C / 2 := by
        push_cast; ring
      rw [key]
      constructor <;> linarith
  · rintro ⟨s, hs, j, hj1, hj2, w1, w2⟩
    have ht : 1 ≤ s * T := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = 2 * (s * T : ℕ) + j :=
      ⟨(2 * (s * T : ℕ) + j).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hCq : (C : ℚ) = 2 * (s * T : ℕ) + j := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hC; push_cast at this ⊢; linarith
    have key : ((P : ℚ) + (b + 2) * T) * s + (j : ℚ) * ((b + 2) / 2) =
        (s * P : ℕ) + (b + 2) * C / 2 := by
      rw [hCq]; push_cast; ring
    rw [key] at w1 w2
    have hjq1 : (-1 : ℚ) ≤ j := by exact_mod_cast hj1
    have hjq2 : (j : ℚ) ≤ 1 := by exact_mod_cast hj2
    refine ⟨s * P, s * T, C, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      ?_, by linarith, by linarith, ?_, ?_⟩
    · push_cast; linear_combination (s : ℚ) * hPT
    · rw [hCq]; push_cast; linarith
    · rw [hCq]; push_cast; linarith

section wholeBet

variable (b : ℕ)

/-- `p₁ = b / gcd(b, 2)`. -/
def p₁ : ℕ := b / Nat.gcd b 2

/-- `t₁ = (b + 2) / gcd(b, 2)`. -/
def t₁ : ℕ := (b + 2) / Nat.gcd b 2

variable {b}

lemma gcd_pos (hb : 1 ≤ b) : 0 < Nat.gcd b 2 := Nat.gcd_pos_of_pos_left _ (by omega)

lemma gcd_add_two : Nat.gcd b (b + 2) = Nat.gcd b 2 := by
  rw [add_comm, Nat.gcd_add_self_right]

lemma gcd_dvd_add_two : Nat.gcd b 2 ∣ b + 2 := by
  rw [← gcd_add_two]; exact Nat.gcd_dvd_right _ _

lemma p₁_cast (hb : 1 ≤ b) : (p₁ b : ℚ) = b / Nat.gcd b 2 := by
  rw [p₁, Nat.cast_div (Nat.gcd_dvd_left b 2) (by exact_mod_cast (gcd_pos hb).ne')]

lemma t₁_cast (hb : 1 ≤ b) : (t₁ b : ℚ) = (b + 2) / Nat.gcd b 2 := by
  rw [t₁, Nat.cast_div gcd_dvd_add_two (by exact_mod_cast (gcd_pos hb).ne')]; push_cast; rfl

lemma one_le_p₁ (hb : 1 ≤ b) : 1 ≤ p₁ b :=
  Nat.div_pos (Nat.gcd_le_left 2 (by omega)) (gcd_pos hb)

lemma one_le_t₁ (hb : 1 ≤ b) : 1 ≤ t₁ b :=
  Nat.div_pos (Nat.gcd_le_left 2 (by omega) |>.trans (by omega)) (gcd_pos hb)

/-- `p₁ + (b+2) t₁ = L = (b+1)(b+4)/gcd(b,2)`. -/
lemma p₁_add_t₁ (hb : 1 ≤ b) : (p₁ b : ℚ) + (b + 2) * t₁ b = period b := by
  have hg : (Nat.gcd b 2 : ℚ) ≠ 0 := by exact_mod_cast (gcd_pos hb).ne'
  rw [p₁_cast hb, t₁_cast hb, period]
  field_simp
  ring

/-- `(b+2) p₁ = b t₁`. -/
lemma p₁_t₁ (hb : 1 ≤ b) : ((b : ℚ) + 2) * p₁ b = b * t₁ b := by
  have hg : (Nat.gcd b 2 : ℚ) ≠ 0 := by exact_mod_cast (gcd_pos hb).ne'
  rw [p₁_cast hb, t₁_cast hb]
  field_simp

/-- The whole-number solutions of `(b+2)p = bt` with `p ≥ 1` are `p = s p₁`, `t = s t₁`, `s ≥ 1`. -/
lemma solutions (hb : 1 ≤ b) {p t : ℕ} (hp : 1 ≤ p) (h : (b + 2) * p = b * t) :
    ∃ s, 1 ≤ s ∧ p = s * p₁ b ∧ t = s * t₁ b := by
  have := solutions_gen (by omega : 0 < b) hp h
  rwa [gcd_add_two] at this

end wholeBet

/-- **Theorem 1(b)** of the von Neumann note, for a whole-number bet `b ≥ 1`: the game with
`n ≥ 2` cards has an equilibrium in pure strategies if and only if `n ≤ 2 + b/2`, or there are
whole numbers `s ≥ 1` and `j ∈ {-1, 0, 1}` with `Ls + j(b+2)/2 ≤ n ≤ Ls + j(b+2)/2 + 1`, where
`L = (b+1)(b+4)/gcd(b,2)`. -/
theorem theorem1b (b n : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    HasPureEquilibrium n (b : ℚ) ↔ Theorem1bCondition n b := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  rw [hasPureEquilibrium_iff hbq hn, Theorem1bCondition, ← p₁_add_t₁ hb]
  refine or_congr Iff.rfl (assembly n (one_le_p₁ hb) (one_le_t₁ hb) (p₁_t₁ hb) ?_)
  intro p t hp hpt
  exact solutions hb hp (by exact_mod_cast hpt)

section rationalBet

variable {b : ℚ}

/-- `u = b.num` as a natural number, for `b > 0`. -/
lemma num_toNat_cast (hb : 0 < b) : (b.num.toNat : ℚ) = b * b.den := by
  have h1 : ((b.num.toNat : ℤ) : ℚ) = (b.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hb.le)]
  push_cast at h1
  rw [h1, Rat.mul_den_eq_num]

lemma num_toNat_pos (hb : 0 < b) : 0 < b.num.toNat := by
  have := Rat.num_pos.2 hb; omega

lemma ratGcd_eq : Nat.gcd b.num.toNat (b.num.toNat + 2 * b.den) = ratGcd b := by
  rw [ratGcd, add_comm, Nat.gcd_add_self_right]

lemma ratGcd_pos (hb : 0 < b) : 0 < ratGcd b := Nat.gcd_pos_of_pos_left _ (num_toNat_pos hb)

lemma ratP₁_cast (hb : 0 < b) : (ratP₁ b : ℚ) = b.num.toNat / ratGcd b := by
  rw [ratP₁, Nat.cast_div (by rw [ratGcd]; exact Nat.gcd_dvd_left _ _)
    (by exact_mod_cast (ratGcd_pos hb).ne')]

lemma ratT₁_cast (hb : 0 < b) :
    (ratT₁ b : ℚ) = (b.num.toNat + 2 * b.den : ℕ) / ratGcd b := by
  rw [ratT₁, Nat.cast_div (by rw [← ratGcd_eq]; exact Nat.gcd_dvd_right _ _)
    (by exact_mod_cast (ratGcd_pos hb).ne')]

lemma one_le_ratP₁ (hb : 0 < b) : 1 ≤ ratP₁ b :=
  Nat.div_pos (Nat.gcd_le_left _ (num_toNat_pos hb)) (ratGcd_pos hb)

lemma one_le_ratT₁ (hb : 0 < b) : 1 ≤ ratT₁ b :=
  Nat.div_pos ((Nat.gcd_le_left _ (num_toNat_pos hb)).trans (by omega)) (ratGcd_pos hb)

/-- `(b+2) p₁ = b t₁`. -/
lemma ratP₁_ratT₁ (hb : 0 < b) : (b + 2) * ratP₁ b = b * ratT₁ b := by
  have hg : (ratGcd b : ℚ) ≠ 0 := by exact_mod_cast (ratGcd_pos hb).ne'
  rw [ratP₁_cast hb, ratT₁_cast hb]
  push_cast
  rw [num_toNat_cast hb]
  field_simp

/-- The whole-number solutions of `(b+2)p = bt` with `p ≥ 1` are `p = s p₁`, `t = s t₁`, `s ≥ 1`:
multiplying by `v` gives `(u + 2v)p = ut`, and `gcd(u, u + 2v) = gcd(u, 2v) = h`. -/
lemma ratSolutions (hb : 0 < b) {p t : ℕ} (hp : 1 ≤ p) (h : (b + 2) * p = b * t) :
    ∃ s, 1 ≤ s ∧ p = s * ratP₁ b ∧ t = s * ratT₁ b := by
  have h' : (b.num.toNat + 2 * b.den) * p = b.num.toNat * t := by
    have : (((b.num.toNat + 2 * b.den) * p : ℕ) : ℚ) = ((b.num.toNat * t : ℕ) : ℚ) := by
      push_cast; rw [num_toNat_cast hb]; linear_combination (b.den : ℚ) * h
    exact_mod_cast this
  have := solutions_gen (num_toNat_pos hb) hp h'
  rwa [ratGcd_eq] at this

end rationalBet

/-- **Theorem 1(b)** of the von Neumann note, for a rational bet `b = u/v > 0` in lowest terms:
the game with `n ≥ 2` cards has an equilibrium in pure strategies if and only if `n ≤ 2 + b/2`,
or there are whole numbers `s ≥ 1` and `j ∈ {-1, 0, 1}` with
`Ls + j(b+2)/2 ≤ n ≤ Ls + j(b+2)/2 + 1`, where `h = gcd(u, 2v)`, `p₁ = u/h`, `t₁ = (u+2v)/h`
and `L = p₁ + (b+2)t₁`. -/
theorem theorem1b_rat (b : ℚ) (n : ℕ) (hb : 0 < b) (hn : 2 ≤ n) :
    HasPureEquilibrium n b ↔ Theorem1bConditionRat n b := by
  rw [hasPureEquilibrium_iff hb hn, Theorem1bConditionRat, ratPeriod]
  exact or_congr Iff.rfl (assembly n (one_le_ratP₁ hb) (one_le_ratT₁ hb) (ratP₁_ratT₁ hb)
    fun _ _ hp hpt => ratSolutions hb hp hpt)

/-- For a whole-number bet the two periods agree, so `theorem1b_rat` extends `theorem1b`. -/
lemma ratPeriod_natCast (b : ℕ) (hb : 1 ≤ b) : ratPeriod b = period b := by
  rw [ratPeriod, ← p₁_add_t₁ hb, ratP₁, ratT₁, ratGcd, p₁, t₁]
  simp

end VonNeumann
