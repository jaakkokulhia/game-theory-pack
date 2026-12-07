import KuhnLean.Kuhn.Replies

/-!
# Theorem 1: the value of Kuhn poker with `n` cards and any bet, and optimal strategies

For every bet `β > 0` and every deck of `n ≥ n₀(β) = max(4 + β + 2/β, 3 + 3β/2 + β²/4)` cards,
`(x_n, y_n)` is a saddle point of the game, and

  `n(n-1) V(n) = -β(n-1)(βn+2)/((1+β)(2+β)²) + φ(1-φ) + βψ(1-ψ)`,

where `φ` and `ψ` are the fractional parts of `μ = β(n-1)/((1+β)(2+β))` and `ν = (n-1)/(1+β)`.

The proof follows Section 5 of the paper: Lemma 3 (`hyp_of_le`) gives the hypotheses `Hyp` of
Lemmas 2 and 4 for `n ≥ n₀(β)`; these give the saddle point (`saddle`); and the payoff of the pair
is the sum over the cards of the first player's best against `y_n` (`sum_vY`).
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma sum_Ioc_cast {a b : ℕ} (h : a ≤ b) :
    ∑ c ∈ Ioc a b, (c : K) = ((b : K) * (b + 1) - a * (a + 1)) / 2 := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab, ih]
    push_cast
    ring

lemma sum_Ioc_affine {a b : ℕ} (h : a ≤ b) (p q : K) :
    ∑ c ∈ Ioc a b, (p * c + q) =
      p * (((b : K) * (b + 1) - a * (a + 1)) / 2) + q * ((b : K) - a) := by
  rw [sum_add_distrib, ← mul_sum, sum_Ioc_cast h, sum_const, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub h]
  ring

/-- The sum over the cards of the first player's best against `y_n`. -/
lemma sum_vY {n : ℕ} {β μ la : K} {X Y : ℕ} (hXY : X + Y + 2 ≤ n) :
    ∑ c ∈ Icc 1 n, vY n β μ la X Y c =
      ((X : K) + 1) * (1 - n) +
      ((((n : K) - Y - 1) * (n - Y) - (X + 1) * (X + 2)) + (-(n : K) - 1 - 2 * μ) *
        ((n - Y - 1) - (X + 1))) +
      ((n : K) - 2 * Y - 1 + β * (μ - Y)) +
      ((1 + β) * ((n : K) * (n + 1) - (n - Y) * (n - Y + 1)) +
        (-(n : K) - 1 + β * (la - 1 - 2 * n)) * Y) := by
  obtain ⟨B, rfl⟩ : ∃ B, n = B + Y + 1 := ⟨n - Y - 1, by omega⟩
  have e0 : Icc 1 (B + Y + 1) = Ioc 0 (B + Y + 1) := by ext c; simp only [mem_Icc, mem_Ioc]; omega
  rw [e0, ← sum_Ioc_consecutive _ (Nat.zero_le (B + 1)) (by omega : B + 1 ≤ B + Y + 1),
    ← sum_Ioc_consecutive _ (Nat.zero_le B) (Nat.le_succ B),
    ← sum_Ioc_consecutive _ (Nat.zero_le (X + 1)) (by omega : X + 1 ≤ B), sum_Ioc_succ_top le_rfl,
    Ioc_self, sum_empty, zero_add]
  have k1 : ∑ c ∈ Ioc 0 (X + 1), vY (B + Y + 1) β μ la X Y c = ∑ c ∈ Ioc 0 (X + 1),
      ((0 : K) * c + (1 - ((B + Y + 1 : ℕ) : K))) := by
    refine sum_congr rfl fun c hc => ?_
    rw [mem_Ioc] at hc
    simp [vY, hc.2]
  have k2 : ∑ c ∈ Ioc (X + 1) B, vY (B + Y + 1) β μ la X Y c = ∑ c ∈ Ioc (X + 1) B,
      ((2 : K) * c + (-((B + Y + 1 : ℕ) : K) - 1 - 2 * μ)) := by
    refine sum_congr rfl fun c hc => ?_
    rw [mem_Ioc] at hc
    rw [vY, ite_eq_right (by omega), ite_eq_left (by omega)]
    ring
  have k3 : vY (B + Y + 1) β μ la X Y (B + 1) =
      ((B + Y + 1 : ℕ) : K) - 2 * Y - 1 + β * (μ - Y) := by
    rw [vY, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have k4 : ∑ c ∈ Ioc (B + 1) (B + Y + 1), vY (B + Y + 1) β μ la X Y c =
      ∑ c ∈ Ioc (B + 1) (B + Y + 1), ((2 + 2 * β) * c +
        (-((B + Y + 1 : ℕ) : K) - 1 + β * (la - 1 - 2 * ((B + Y + 1 : ℕ) : K)))) := by
    refine sum_congr rfl fun c hc => ?_
    rw [mem_Ioc] at hc
    rw [vY, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  rw [k1, k2, k3, k4, sum_Ioc_affine (Nat.zero_le _), sum_Ioc_affine (by omega),
    sum_Ioc_affine (by omega)]
  push_cast
  ring

section theorem1

variable [FloorRing K]

/-- `n₀(β) = max(4 + β + 2/β, 3 + 3β/2 + β²/4)`. -/
def n0 (β : K) : K := max (4 + β + 2 / β) (3 + 3 * β / 2 + β ^ 2 / 4)

omit [IsStrictOrderedRing K] in
lemma floor_cast {a : K} (h : 0 ≤ a) : ((⌊a⌋ : ℤ) : K) = (⌊a⌋₊ : K) := by
  rw [← Int.natCast_floor_eq_floor h, Int.cast_natCast]

/-- Lemma 3: for `n ≥ n₀(β)`, the numbers behind `x_n` and `y_n` satisfy `Hyp`. -/
lemma hyp_of_le {n : ℕ} {β : K} (hβ : 0 < β) (hn : n0 β ≤ n) :
    Hyp n β (mu n β) (nu n β) (lam n β) (piK n β) (sig n β) (tht n β)
      ⌊mu n β⌋₊ ⌊nu n β⌋₊ ⌊lam n β⌋₊ := by
  have hA : 4 + β + 2 / β ≤ (n : K) := (le_max_left _ _).trans hn
  have hB : 3 + 3 * β / 2 + β ^ 2 / 4 ≤ (n : K) := (le_max_right _ _).trans hn
  have hA' : 4 * β + β ^ 2 + 2 ≤ β * n := by
    have := mul_le_mul_of_nonneg_left hA hβ.le
    have e : β * (4 + β + 2 / β) = 4 * β + β ^ 2 + 2 := by field_simp
    linarith
  have hB' : 12 + 6 * β + β ^ 2 ≤ 4 * n := by linarith
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have h2β : 0 < 2 / β := by positivity
  have hn4 : (4 : K) ≤ n := by linarith
  have hD : 0 < (1 + β) * (2 + β) := by positivity
  have hm : (0 : K) < n - 1 := by linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β' : (0 : K) < 2 + β := by linarith
  have hμ0 : 0 ≤ mu n β := by unfold mu; exact div_nonneg (mul_nonneg hβ.le hm.le) hD.le
  have hν0 : 0 ≤ nu n β := by unfold nu; exact div_nonneg hm.le h1β.le
  have hla0 : 0 ≤ lam n β := by unfold lam; exact div_nonneg (by linarith) h2β'.le
  have hla : lam n β = mu n β + nu n β := by unfold lam mu nu; field_simp; ring
  have hμν : (2 + β) * mu n β = β * nu n β := by unfold mu nu; field_simp
  have hlan : (2 + β) * lam n β = 2 * ((n : K) - 1) := by unfold lam; field_simp
  have hμ1 : 1 ≤ mu n β := by
    unfold mu; rw [le_div_iff₀ hD]; linarith
  have hX := Nat.floor_le hμ0
  have hX' := Nat.lt_floor_add_one (mu n β)
  have hY := Nat.floor_le hν0
  have hY' := Nat.lt_floor_add_one (nu n β)
  have hL := Nat.floor_le hla0
  have hL' := Nat.lt_floor_add_one (lam n β)
  have hd1 : d1 n β = (⌊mu n β⌋₊ : K) + 1 := by rw [d1, floor_cast hμ0]
  have hd2 : d2 n β = (n : K) - ⌊nu n β⌋₊ := by rw [d2, floor_cast hν0]
  set X := ⌊mu n β⌋₊
  set Y := ⌊nu n β⌋₊
  set L := ⌊lam n β⌋₊
  have eσ : sig n β = (2 * β * ((n : K) - Y) + 2 * ((X : K) + 1) - β) / (2 + 2 * β) := by
    rw [sig, hd1, hd2]
  have eθ : tht n β = 2 * ((n : K) - Y) - 1 - sig n β := by rw [tht, hd2]
  have eπ : piK n β = β * ((n : K) - tht n β) / (2 + β) := rfl
  -- The identities of Lemma 3.
  have iσ : sig n β - (X + 1) = β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) +
      β * ((mu n β - X) + (nu n β - Y)) / (1 + β) := by
    rw [eσ]; unfold mu nu; field_simp; ring
  have iσ' : ((n : K) - Y - 1) - sig n β = (2 * β * n - 4 - 6 * β - β ^ 2) /
      (2 * ((1 + β) * (2 + β))) + ((mu n β - X) + (nu n β - Y)) / (1 + β) := by
    rw [eσ]; unfold mu nu; field_simp; ring
  have iπ : ((X : K) + 1) - piK n β =
      β ^ 2 * (2 * n - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) +
      (1 - (mu n β - X)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) +
      β * (nu n β - Y) / (1 + β) := by
    rw [eπ, eθ, eσ]; unfold mu nu; field_simp; ring
  have iθ : (n : K) - tht n β = (4 * n - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) +
      ((2 + β) * (1 - (nu n β - Y)) + (1 - (mu n β - X))) / (1 + β) := by
    rw [eθ, eσ]; unfold mu nu; field_simp; ring
  have iθ' : tht n β - (n - L) = (4 * β * n - 8 - 14 * β - 3 * β ^ 2) /
      (2 * ((1 + β) * (2 + β))) + (1 - (lam n β - L)) +
      ((2 + β) * (nu n β - Y) + (mu n β - X)) / (1 + β) := by
    rw [eθ, eσ]; unfold mu nu lam; field_simp; ring
  have hθn : tht n β ≤ n := by
    have t1 : 0 ≤ (4 * (n : K) - 12 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ ((2 + β) * (1 - (nu n β - Y)) + (1 - (mu n β - X))) / (1 + β) :=
      div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) h1β.le
    linarith
  refine
    { hβ := hβ, hla := hla, hμν := hμν, hlan := hlan, hX := hX, hX' := hX', hY := hY,
      hY' := hY', hL := hL, hL' := hL', hμ1 := hμ1, hXL := ?_, hXY := ?_, hσ := ?_,
      hθ := eθ, hπ := ?_, hπ0 := ?_, hπX := ?_, hXσ := ?_, hσY := ?_, hLθ := ?_,
      hθn := hθn }
  · have e : mu n β + lam n β = ((n : K) - 1) - ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by
      unfold mu lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by positivity
    have : ((X + L + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  · have e : lam n β = ((n : K) - 1) - ((n : K) - 1) * β / (2 + β) := by
      unfold lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β / (2 + β) := by positivity
    have : ((X + Y + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  · rw [eσ]; field_simp
  · rw [eπ]; field_simp
  · rw [eπ]; exact div_nonneg (mul_nonneg hβ.le (by linarith)) (by positivity)
  · have t1 : 0 ≤ β ^ 2 * (2 * (n : K) - β - 4) / (2 * ((1 + β) * (2 + β)) * (2 + β)) :=
      div_nonneg (mul_nonneg hβ2 (by linarith)) (by positivity)
    have t2 : 0 ≤ (1 - (mu n β - X)) * ((1 + β) * (2 + β) - β) / ((1 + β) * (2 + β)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
    have t3 : 0 ≤ β * (nu n β - Y) / (1 + β) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) h1β.le
    linarith
  · have t1 : 0 ≤ β * (2 * β * n - 2 - 3 * β) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) (by positivity)
    have t2 : 0 ≤ β * ((mu n β - X) + (nu n β - Y)) / (1 + β) :=
      div_nonneg (mul_nonneg hβ.le (by linarith)) h1β.le
    linarith
  · have t1 : 0 ≤ (2 * β * n - 4 - 6 * β - β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ ((mu n β - X) + (nu n β - Y)) / (1 + β) := div_nonneg (by linarith) h1β.le
    linarith
  · have t1 : 0 ≤ (4 * β * n - 8 - 14 * β - 3 * β ^ 2) / (2 * ((1 + β) * (2 + β))) :=
      div_nonneg (by linarith) (by positivity)
    have t2 : 0 ≤ ((2 + β) * (nu n β - Y) + (mu n β - X)) / (1 + β) :=
      div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) h1β.le
    linarith

/-- Theorem 1: for `n ≥ n₀(β)`, `x_n` and `y_n` are strategies, each is a best reply to the other
(so the pair is a saddle point and both are optimal), and `n(n-1)` times the value is
`valueSum n β`. -/
theorem theorem1 {n : ℕ} {β : K} (hβ : 0 < β) (hn : n0 β ≤ n) :
    IsFirst n (xn n β) ∧ IsSecond n (yn n β) ∧
      (∀ x, IsFirst n x → payoff n β x (yn n β) ≤ payoff n β (xn n β) (yn n β)) ∧
      (∀ y, IsSecond n y → payoff n β (xn n β) (yn n β) ≤ payoff n β (xn n β) y) ∧
      payoff n β (xn n β) (yn n β) = valueSum n β := by
  have h := hyp_of_le hβ hn
  have ex : xn n β = xS n (piK n β) (sig n β) (tht n β) := rfl
  have ey : yn n β = yS n (mu n β) (nu n β) (lam n β) := by
    simp only [yn, yS]
  rw [ex, ey]
  have hx := xS_isFirst h
  have hy := yS_isSecond h
  have hxy := fun c (hc : c ∈ Icc 1 n) => his_support h hc
  obtain ⟨s1, s2⟩ := saddle hx hy hxy (fun d hd => her h hd)
  refine ⟨hx, hy, s1, s2, ?_⟩
  rw [payoff_eq_Mx _ hx hxy, sum_congr rfl (fun c hc => (his h hc).1), sum_vY h.hXY, valueSum,
    ← Int.self_sub_floor, ← Int.self_sub_floor, floor_cast (by linarith [h.hμ1]),
    floor_cast (by linarith [h.hY, Nat.cast_nonneg (α := K) ⌊nu n β⌋₊]), h.hla]
  generalize ⌊mu n β⌋₊ = X
  generalize ⌊nu n β⌋₊ = Y
  unfold mu nu
  have : (1 + β) ≠ 0 := by positivity
  have : (2 + β) ≠ 0 := by positivity
  field_simp
  ring

end theorem1

end Kuhn
