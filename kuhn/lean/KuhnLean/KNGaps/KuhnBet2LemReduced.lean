import KuhnLean.KNGaps.KuhnWorth2

/-!
# Lemma `lem:reduced` of the Kuhn paper

Section `sec:pw2`, the bet 1.  A reduced strategy `(C, μ, ν)` of the second player
(`KNGaps.KuhnWorth2.yred n C μ ν`) calls with the `C` highest cards and, after a check, bets with
the `μ` lowest and the `ν` highest cards, with `ν = 3μ + δ` for some `δ ∈ {-2, -1, 0, 1}` and
`μ + ν ≤ n` (`IsReduced`).  Write `τ = μ + ν`, `u = 2n - 2 - 3C`, `v = C - τ`, `δ⁺ = max(δ, 0)`,
`δ⁻ = max(-δ, 0)`,
`B(μ, δ) = 10μ² + (1 + 3δ - 2n)μ + δ⁻(n - τ)`, `Σ(x) = ∑_{j ≥ 1} (x - 2j)⁺`, `Σ'(x) = x⁺ + Σ(x)`.

`lemma_reduced` gives the first player's winnings, summed over the deals, in the four cases (a)–(d)
of the paper, as payoffs of explicit strategies of the first player (`xcheck`) and of the first
player's best reply (`bestX`).

The proof computes, card by card, `W_B(c) - (2c - n - 1) = ω(c)` (`omZ`) and
`max(W_K, W_F)(c) - (2c - n - 1) = h(c)` (`hZ`, equation `eq:h`), and sums them over the three
blocks of cards `c ≤ μ`, `μ < c ≤ n - ν`, `c > n - ν`, as in the paper.
-/

namespace KNGaps.KuhnBet2LemReduced

open Finset Kuhn KNGaps.KuhnWorth2 KNGaps.KuhnWorth2Arith

/-! ## The notation of Section `sec:pw2` -/

/-- `δ⁻ = max(-δ, 0)`. -/
def dneg (δ : ℤ) : ℤ := max (-δ) 0

/-- `δ⁺ = max(δ, 0)`. -/
def dpos (δ : ℤ) : ℤ := max δ 0

/-- `B(μ, δ) = 10μ² + (1 + 3δ - 2n)μ + δ⁻(n - τ)` for `n` cards, with `τ = μ + ν = 4μ + δ`. -/
def Bf (n μ δ : ℤ) : ℤ := 10 * μ ^ 2 + (1 + 3 * δ - 2 * n) * μ + dneg δ * (n - (4 * μ + δ))

/-- `Σ(x) = ∑_{j ≥ 1} (x - 2j)⁺`.  Only the terms with `2j < x` can be positive, so the sum is
taken over `j = 1, …, x`; by `Sig_eq` every range `j = 1, …, N` that contains all the positive
terms gives the same sum. -/
def Sig (x : ℤ) : ℤ := ∑ j ∈ range x.toNat, max (x - 2 * ((j : ℤ) + 1)) 0

/-- `Σ'(x) = x⁺ + Σ(x) = ∑_{j ≥ 0} (x - 2j)⁺`. -/
def Sig' (x : ℤ) : ℤ := max x 0 + Sig x

/-- `u = 2n - 2 - 3C`. -/
def uu (n C : ℕ) : ℤ := 2 * (n : ℤ) - 2 - 3 * C

/-- `v = C - τ`, `τ = μ + ν`. -/
def vv (C μ ν : ℕ) : ℤ := (C : ℤ) - (μ + ν)

/-- `(C, μ, ν)` is a reduced strategy for `n` cards with `ν = 3μ + δ`: `C ≤ n` (the strategy
calls with `C` of the cards), `μ + ν ≤ n`, `ν = 3μ + δ` and `δ ∈ {-2, -1, 0, 1}`. -/
def IsReduced (n C μ ν : ℕ) (δ : ℤ) : Prop :=
  C ≤ n ∧ μ + ν ≤ n ∧ (ν : ℤ) = 3 * μ + δ ∧ -2 ≤ δ ∧ δ ≤ 1

/-- The first player's strategy that bets with the cards where `b = 1` and with every other card
checks and then calls or folds, whichever is better against `y` (calling on a tie). -/
def xcheck (n : ℕ) (y : Second ℚ) (b : ℕ → ℚ) : First ℚ :=
  ⟨b, fun c => (1 - b c) * (if WF n 1 y c ≤ WK n 1 y c then 1 else 0),
    fun c => (1 - b c) * (if WF n 1 y c ≤ WK n 1 y c then 0 else 1)⟩

/-! ## `Σ` and `Σ'` -/

lemma Sig_nonneg (x : ℤ) : 0 ≤ Sig x := sum_nonneg fun _ _ => le_max_right _ _

lemma Sig'_nonneg (x : ℤ) : 0 ≤ Sig' x := add_nonneg (le_max_right _ _) (Sig_nonneg x)

lemma sum_range_ext (f : ℕ → ℤ) {K L : ℕ} (hKL : K ≤ L) (hK : ∀ j : ℕ, K ≤ j → f j = 0) :
    ∑ j ∈ range K, f j = ∑ j ∈ range L, f j := by
  refine sum_subset (range_subset_range.2 hKL) fun j _ hj' => ?_
  simp only [mem_range, not_lt] at hj'
  exact hK j hj'

/-- `Σ(x)` is `∑_{j=1}^{N} (x - 2j)⁺` for every `N` with `x ≤ 2N + 2`, that is whenever the
terms with `j > N` vanish. -/
lemma Sig_eq (x : ℤ) (N : ℕ) (h : x ≤ 2 * N + 2) :
    ∑ j ∈ range N, max (x - 2 * ((j : ℤ) + 1)) 0 = Sig x := by
  unfold Sig
  have hN : ∀ j : ℕ, N ≤ j → max (x - 2 * ((j : ℤ) + 1)) 0 = 0 := by
    intro j hj; apply max_eq_right; omega
  have hM : ∀ j : ℕ, x.toNat ≤ j → max (x - 2 * ((j : ℤ) + 1)) 0 = 0 := by
    intro j hj
    have := Int.self_le_toNat x
    apply max_eq_right; omega
  rw [sum_range_ext _ (le_max_left N x.toNat) hN,
    sum_range_ext _ (le_max_right N x.toNat) hM]

/-- `Σ'(y)` is `∑_{j=0}^{N-1} (y - 2j)⁺` for every `N` with `y ≤ 2N`. -/
lemma Sig'_eq (y : ℤ) (N : ℕ) (h : y ≤ 2 * N) :
    ∑ j ∈ range N, max (y - 2 * (j : ℤ)) 0 = Sig' y := by
  unfold Sig'
  rcases N with _ | N
  · have e : Sig y = 0 := by
      unfold Sig
      rw [show y.toNat = 0 by omega]; simp
    rw [e, max_eq_right (by omega)]; simp
  · rw [sum_range_succ', ← Sig_eq y N (by push_cast at h; omega)]
    push_cast
    simp only [sub_zero]
    ring

/-! ## The payoff card by card against a reduced strategy -/

/-- `ω(c) = max(L(c), R(c))` with `L(c) = 2n - 3C - 2c` and `R(c) = 2c - 2n + C - 1`:
`W_B(c) - (2c - n - 1)` against a strategy that calls with the `C` highest cards. -/
def omZ (n C c : ℤ) : ℤ := max (2 * n - 3 * C - 2 * c) (2 * c - 2 * n + C - 1)

/-- `h(c) = max(a(c) + a(c+1) - τ, -2a(c))` (equation `eq:h`): `max(W_K, W_F)(c) - (2c - n - 1)`
against the betting set of the `μ` lowest and `ν` highest cards. -/
def hZ (n μ ν c : ℤ) : ℤ := max (aZ n μ ν c + aZ n μ ν (c + 1) - (μ + ν)) (-2 * aZ n μ ν c)

lemma phiC_eq (n C μ ν c : ℤ) : phiC n C μ ν c = max (omZ n C c) (hZ n μ ν c) := rfl

lemma WB_yred {n C μ ν c : ℕ} (hc : c ∈ Icc 1 n) (hC : C ≤ n) :
    WB n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 + omZ n C c : ℤ) : ℚ) := by
  rw [mem_Icc] at hc
  have eB : WB n 1 (yred n C μ ν) c = (((n : ℤ) - 1 + ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℤ)
      - 3 * ((min n n - max c (n - C) : ℕ) : ℤ) : ℤ) : ℚ) := by
    simp only [WB, yred, lo_ind, hi_ind]; push_cast; ring
  have k1 : ((n : ℤ) - 1 + ((min c (n + 1) - max 1 (n - C + 1) : ℕ) : ℤ)
      - 3 * ((min n n - max c (n - C) : ℕ) : ℤ)) = 2 * (c : ℤ) - n - 1 + omZ n C c := by
    unfold omZ; omega
  rw [eB, k1]

lemma KF_yred {n C μ ν c : ℕ} (hc : c ∈ Icc 1 n) (hτ : μ + ν ≤ n) :
    max (WK n 1 (yred n C μ ν) c) (WF n 1 (yred n C μ ν) c) =
      ((2 * (c : ℤ) - n - 1 + hZ n μ ν c : ℤ) : ℚ) := by
  rw [mem_Icc] at hc
  have eK : WK n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 +
      (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) + ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) -
      (((min n μ - max c 0 : ℕ) : ℤ) + ((min n n - max c (n - ν) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WK, yred, lo_add, hi_add, lo_ind, hi_ind]; push_cast; ring
  have eF : WF n 1 (yred n C μ ν) c = ((2 * (c : ℤ) - n - 1 -
      2 * (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ) +
        ((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [WF, yred, lo_add, lo_ind]; push_cast; ring
  have t1 : (((min c (μ + 1) - max 1 (0 + 1) : ℕ) : ℤ)) = min ((c : ℤ) - 1) μ := by omega
  have t2 : (((min c (n + 1) - max 1 (n - ν + 1) : ℕ) : ℤ)) = max 0 ((c : ℤ) - 1 - (n - ν)) := by
    omega
  have t3 : (((min n μ - max c 0 : ℕ) : ℤ)) = max 0 ((μ : ℤ) - c) := by omega
  have t4 : (((min n n - max c (n - ν) : ℕ) : ℤ)) = n - max (c : ℤ) (n - ν) := by omega
  rw [eK, eF, ← Int.cast_max, t1, t2, t3, t4]
  congr 1
  unfold hZ aZ
  omega

/-- `h(c)` on the low block. -/
lemma hZ_low {n μ ν δ c : ℤ} (hν : ν = 3 * μ + δ) (hδ : -2 ≤ δ) (hτ : μ + ν ≤ n)
    (h2 : c ≤ μ) : hZ n μ ν c = 2 - 2 * c := by
  unfold hZ aZ; omega

/-- `h(c) = H = -2μ + δ⁻` on the middle block. -/
lemma hZ_mid {n μ ν δ c : ℤ} (hν : ν = 3 * μ + δ) (h1 : μ < c) (h2 : c ≤ n - ν) :
    hZ n μ ν c = -2 * μ + dneg δ := by
  unfold hZ aZ dneg; omega

/-- `h(c)` on the high block, `c = n - ν + i`. -/
lemma hZ_high {n μ ν δ c : ℤ} (hν : ν = 3 * μ + δ) (hδ : δ ≤ 1) (hτ : μ + ν ≤ n)
    (h1 : n - ν < c) : hZ n μ ν c = μ - ν - 1 + 2 * (c - (n - ν)) := by
  unfold hZ aZ; omega

lemma omZ_L {n C c : ℤ} (h : c ≤ n - C) : omZ n C c = 2 * n - 3 * C - 2 * c := by
  unfold omZ; omega

lemma omZ_R {n C c : ℤ} (h : n - C < c) : omZ n C c = 2 * c - 2 * n + C - 1 := by
  unfold omZ; omega

/-- The best payoff on a middle card, case (d): `H` plus the excesses of `L` and `R` over `H`. -/
lemma phiC_mid {n C μ ν δ c : ℤ} (hν : ν = 3 * μ + δ) (hδ1 : -2 ≤ δ) (hδ2 : δ ≤ 1) (hμ : 0 ≤ μ)
    (hC1 : ν < C) (h1 : μ < c) (h2 : c ≤ n - ν) :
    phiC n C μ ν c = -2 * μ + dneg δ + max (2 * n - 2 - 3 * C - dneg δ - 2 * (c - μ - 1)) 0 +
      max (C - (μ + ν) - 1 - dpos δ - 2 * (n - ν - c)) 0 := by
  rw [phiC_eq, hZ_mid hν h1 h2]
  unfold omZ dneg dpos
  omega

/-! ## Sums over the three blocks -/

lemma sum_three (g : ℕ → ℤ) (μ m ν : ℕ) :
    ∑ c ∈ Icc 1 (μ + m + ν), g c =
      ∑ j ∈ range μ, g (1 + j) + ∑ j ∈ range m, g (μ + 1 + j) +
        ∑ j ∈ range ν, g (μ + m + 1 + j) := by
  have hI : Icc 1 (μ + m + ν) = Ioc 0 (μ + m + ν) := by ext; simp; omega
  rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le (μ + m)) (by omega : μ + m ≤ μ + m + ν),
    ← sum_Ioc_consecutive _ (Nat.zero_le μ) (by omega : μ ≤ μ + m)]
  have e0 : Ioc 0 μ = Ioc 0 (0 + μ) := by simp
  rw [e0, sum_Ioc_shift, sum_Ioc_shift, sum_Ioc_shift]

lemma sum_ap (N : ℕ) (a b : ℤ) :
    ∑ j ∈ range N, (a + 2 * b * (j : ℤ)) = N * a + b * N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_lin_int (n : ℕ) : ∑ c ∈ Icc 1 n, (2 * (c : ℤ) - n - 1) = 0 := by
  have h : ∀ m : ℕ, ∑ c ∈ Icc 1 m, (2 * (c : ℤ)) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  rw [sum_sub_distrib, sum_sub_distrib, h]
  simp; ring

/-- The low block of `h`: `∑_{c ≤ μ} h(c) = μ - μ²`. -/
lemma sum_low_h {n μ ν : ℕ} {δ : ℤ} (hν : (ν : ℤ) = 3 * μ + δ) (hδ : -2 ≤ δ) (hτ : μ + ν ≤ n) :
    ∑ j ∈ range μ, hZ n μ ν ((1 + j : ℕ) : ℤ) = μ - μ ^ 2 := by
  rw [sum_congr rfl fun j hj => hZ_low hν hδ (by omega) (by simp at hj; push_cast; omega)]
  rw [show ∑ j ∈ range μ, (2 - 2 * ((1 + j : ℕ) : ℤ)) = ∑ j ∈ range μ, (0 + 2 * (-1) * (j : ℤ)) from
    sum_congr rfl fun j _ => by push_cast; ring, sum_ap]
  ring

/-- The middle block of `h`: `∑ h(c) = (n - τ)H`. -/
lemma sum_mid_h {μ m ν : ℕ} {δ : ℤ} (hν : (ν : ℤ) = 3 * μ + δ) :
    ∑ j ∈ range m, hZ (μ + m + ν : ℕ) μ ν ((μ + 1 + j : ℕ) : ℤ) = m * (-2 * μ + dneg δ) := by
  rw [sum_congr rfl fun j hj => hZ_mid hν (by push_cast; omega) (by simp at hj; push_cast; omega)]
  simp

/-- The high block of `h`: `∑_{c > n - ν} h(c) = νμ`. -/
lemma sum_high_h {μ m ν : ℕ} {δ : ℤ} (hν : (ν : ℤ) = 3 * μ + δ) (hδ : δ ≤ 1) :
    ∑ j ∈ range ν, hZ (μ + m + ν : ℕ) μ ν ((μ + m + 1 + j : ℕ) : ℤ) = ν * μ := by
  rw [sum_congr rfl fun j _ => hZ_high hν hδ (by push_cast; omega) (by push_cast; omega)]
  rw [show ∑ j ∈ range ν, ((μ : ℤ) - ν - 1 + 2 * (((μ + m + 1 + j : ℕ) : ℤ) -
      (((μ + m + ν : ℕ) : ℤ) - ν))) = ∑ j ∈ range ν, (((μ : ℤ) - ν + 1) + 2 * 1 * (j : ℤ)) from
    sum_congr rfl fun j _ => by push_cast; ring, sum_ap]
  ring

/-- `B(μ, δ)` for `n = μ + m + ν` cards. -/
lemma Bf_eq {μ m ν : ℕ} {δ : ℤ} (hν : (ν : ℤ) = 3 * μ + δ) :
    Bf (μ + m + ν : ℕ) μ δ = μ - μ ^ 2 + m * (-2 * μ + dneg δ) + ν * μ := by
  unfold Bf
  have hm : ((μ + m + ν : ℕ) : ℤ) - (4 * μ + δ) = m := by push_cast; omega
  rw [hm]
  push_cast
  rw [hν]
  ring

/-! ## The four sums of Lemma `lem:reduced`, as integers -/

/-- (a): `∑_c h(c) = B(μ, δ)`. -/
lemma sum_a {n μ ν : ℕ} {δ : ℤ} (hτ : μ + ν ≤ n) (hν : (ν : ℤ) = 3 * μ + δ) (hδ1 : -2 ≤ δ)
    (hδ2 : δ ≤ 1) : ∑ c ∈ Icc 1 n, hZ n μ ν c = Bf n μ δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + m + ν := ⟨n - μ - ν, by omega⟩
  rw [sum_three (fun c : ℕ => hZ ((μ + m + ν : ℕ) : ℤ) μ ν c), sum_low_h hν hδ1 (by omega),
    sum_mid_h hν, sum_high_h hν hδ2, Bf_eq hν]

/-- (b): betting with the cards `1, …, μ` gives `B(μ, δ) + μu`, when `C ≤ n - μ`. -/
lemma sum_b {n C μ ν : ℕ} {δ : ℤ} (hτ : μ + ν ≤ n) (hν : (ν : ℤ) = 3 * μ + δ) (hδ1 : -2 ≤ δ)
    (hδ2 : δ ≤ 1) (hC : C ≤ n - μ) :
    ∑ c ∈ Icc 1 n, (if 0 < c ∧ c ≤ μ then omZ n C c else hZ n μ ν c) = Bf n μ δ + μ * uu n C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + m + ν := ⟨n - μ - ν, by omega⟩
  rw [sum_three (fun c : ℕ => if 0 < c ∧ c ≤ μ then omZ ((μ + m + ν : ℕ) : ℤ) C c
    else hZ ((μ + m + ν : ℕ) : ℤ) μ ν c)]
  have e1 : ∑ j ∈ range μ, (if 0 < 1 + j ∧ 1 + j ≤ μ then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((1 + j : ℕ) : ℤ)) = μ * uu (μ + m + ν) C + μ - μ ^ 2 := by
    rw [sum_congr rfl fun j hj => by
      rw [ite_eq_left (by simp at hj; omega), omZ_L (by simp at hj; push_cast; omega)]]
    rw [show ∑ j ∈ range μ, (2 * (((μ + m + ν : ℕ) : ℤ)) - 3 * (C : ℤ) - 2 * ((1 + j : ℕ) : ℤ)) =
        ∑ j ∈ range μ, ((2 * (((μ + m + ν : ℕ) : ℤ)) - 3 * C - 2) + 2 * (-1) * (j : ℤ)) from
      sum_congr rfl fun j _ => by push_cast; ring, sum_ap]
    unfold uu; ring
  have e2 : ∑ j ∈ range m, (if 0 < μ + 1 + j ∧ μ + 1 + j ≤ μ then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((μ + 1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((μ + 1 + j : ℕ) : ℤ)) = m * (-2 * μ + dneg δ) := by
    rw [sum_congr rfl fun j _ => by rw [ite_eq_right (by omega)], sum_mid_h hν]
  have e3 : ∑ j ∈ range ν, (if 0 < μ + m + 1 + j ∧ μ + m + 1 + j ≤ μ then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((μ + m + 1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((μ + m + 1 + j : ℕ) : ℤ)) = ν * μ := by
    rw [sum_congr rfl fun j _ => by rw [ite_eq_right (by omega)], sum_high_h hν hδ2]
  rw [e1, e2, e3, Bf_eq hν]
  ring

/-- (c): betting with the cards `n - ν + 1, …, n` gives `B(μ, δ) + νv`, when `ν ≤ C ≤ n`. -/
lemma sum_c {n C μ ν : ℕ} {δ : ℤ} (hτ : μ + ν ≤ n) (hν : (ν : ℤ) = 3 * μ + δ) (hδ1 : -2 ≤ δ)
    (hC1 : ν ≤ C) (hC2 : C ≤ n) :
    ∑ c ∈ Icc 1 n, (if n - ν < c ∧ c ≤ n then omZ n C c else hZ n μ ν c) =
      Bf n μ δ + ν * vv C μ ν := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + m + ν := ⟨n - μ - ν, by omega⟩
  rw [sum_three (fun c : ℕ => if μ + m + ν - ν < c ∧ c ≤ μ + m + ν then
    omZ ((μ + m + ν : ℕ) : ℤ) C c else hZ ((μ + m + ν : ℕ) : ℤ) μ ν c)]
  have e1 : ∑ j ∈ range μ, (if μ + m + ν - ν < 1 + j ∧ 1 + j ≤ μ + m + ν then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((1 + j : ℕ) : ℤ)) = μ - μ ^ 2 := by
    rw [sum_congr rfl fun j hj => by rw [ite_eq_right (by simp at hj; omega)],
      sum_low_h hν hδ1 (by omega)]
  have e2 : ∑ j ∈ range m, (if μ + m + ν - ν < μ + 1 + j ∧ μ + 1 + j ≤ μ + m + ν then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((μ + 1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((μ + 1 + j : ℕ) : ℤ)) = m * (-2 * μ + dneg δ) := by
    rw [sum_congr rfl fun j hj => by rw [ite_eq_right (by simp at hj; omega)], sum_mid_h hν]
  have e3 : ∑ j ∈ range ν, (if μ + m + ν - ν < μ + m + 1 + j ∧ μ + m + 1 + j ≤ μ + m + ν then
      omZ ((μ + m + ν : ℕ) : ℤ) C ((μ + m + 1 + j : ℕ) : ℤ)
      else hZ ((μ + m + ν : ℕ) : ℤ) μ ν ((μ + m + 1 + j : ℕ) : ℤ)) = ν * (C - ν) := by
    rw [sum_congr rfl fun j hj => by
      rw [ite_eq_left (by simp at hj; omega), omZ_R (by simp at hj; push_cast; omega)]]
    rw [show ∑ j ∈ range ν, (2 * ((μ + m + 1 + j : ℕ) : ℤ) - 2 * (((μ + m + ν : ℕ) : ℤ)) +
        (C : ℤ) - 1) = ∑ j ∈ range ν, (((C : ℤ) - 2 * ν + 1) + 2 * 1 * (j : ℤ)) from
      sum_congr rfl fun j _ => by push_cast; ring, sum_ap]
    ring
  rw [e1, e2, e3, Bf_eq hν]
  unfold vv
  ring

/-- (d): the best payoff `∑_c max(ω, h)(c)`, when `ν < C < n - μ`. -/
lemma sum_d {n C μ ν : ℕ} {δ : ℤ} (hτ : μ + ν ≤ n) (hν : (ν : ℤ) = 3 * μ + δ) (hδ1 : -2 ≤ δ)
    (hδ2 : δ ≤ 1) (hC1 : ν < C) (hC2 : C < n - μ) :
    Phi n C μ ν = Bf n μ δ + μ * max (uu n C) 0 + ν * max (vv C μ ν) 0 +
      Sig (uu n C + 2 - dneg δ) + Sig' (vv C μ ν - 1 - dpos δ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = μ + m + ν := ⟨n - μ - ν, by omega⟩
  unfold Phi
  rw [sum_three (fun c : ℕ => phiC ((μ + m + ν : ℕ) : ℤ) C μ ν c)]
  have e1 : ∑ j ∈ range μ, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((1 + j : ℕ) : ℤ) =
      μ - μ ^ 2 + μ * max (uu (μ + m + ν) C) 0 := by
    have : ∀ j ∈ range μ, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((1 + j : ℕ) : ℤ) =
        (max (uu (μ + m + ν) C) 0 + 0) + 2 * (-1) * (j : ℤ) := by
      intro j hj
      simp at hj
      rw [phiC_eq, omZ_L (by push_cast; omega), hZ_low hν hδ1 (by push_cast; omega)
        (by push_cast; omega)]
      unfold uu; push_cast; omega
    rw [sum_congr rfl this, sum_ap]
    ring
  have e2 : ∑ j ∈ range m, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((μ + 1 + j : ℕ) : ℤ) =
      m * (-2 * μ + dneg δ) + Sig (uu (μ + m + ν) C + 2 - dneg δ) +
        Sig' (vv C μ ν - 1 - dpos δ) := by
    have : ∀ j ∈ range m, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((μ + 1 + j : ℕ) : ℤ) =
        (-2 * μ + dneg δ) + max ((uu (μ + m + ν) C + 2 - dneg δ) - 2 * ((j : ℤ) + 1)) 0 +
          (fun k : ℕ => max ((vv C μ ν - 1 - dpos δ) - 2 * (k : ℤ)) 0) (m - 1 - j) := by
      intro j hj
      simp at hj
      rw [phiC_mid hν hδ1 hδ2 (by positivity) (by omega) (by push_cast; omega)
        (by push_cast; omega)]
      have e : ((m - 1 - j : ℕ) : ℤ) = m - 1 - j := by omega
      simp only [e]
      unfold uu vv
      push_cast
      ring_nf
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib,
      sum_range_reflect (fun k : ℕ => max ((vv C μ ν - 1 - dpos δ) - 2 * (k : ℤ)) 0) m,
      Sig_eq _ m ?_, Sig'_eq _ m ?_]
    · simp
    · unfold vv dpos; omega
    · unfold uu dneg; push_cast; omega
  have e3 : ∑ j ∈ range ν, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((μ + m + 1 + j : ℕ) : ℤ) =
      ν * μ + ν * max (vv C μ ν) 0 := by
    have : ∀ j ∈ range ν, phiC ((μ + m + ν : ℕ) : ℤ) C μ ν ((μ + m + 1 + j : ℕ) : ℤ) =
        ((μ : ℤ) - ν + 1 + max (vv C μ ν) 0) + 2 * 1 * (j : ℤ) := by
      intro j hj
      simp at hj
      rw [phiC_eq, omZ_R (by push_cast; omega), hZ_high hν hδ2 (by push_cast; omega)
        (by push_cast; omega)]
      unfold vv; push_cast; omega
    rw [sum_congr rfl this, sum_ap]
    ring
  rw [e1, e2, e3, Bf_eq hν]
  ring

/-! ## The first player's strategies -/

lemma xcheck_isFirst {n : ℕ} (y : Second ℚ) {b : ℕ → ℚ} (hb : ∀ c ∈ Icc 1 n, b c = 0 ∨ b c = 1) :
    IsFirst n (xcheck n y b) := by
  intro c hc
  simp only [xcheck]
  rcases hb c hc with h | h <;> rw [h] <;> split_ifs <;> norm_num

lemma xcheck_pure {n : ℕ} (y : Second ℚ) {b : ℕ → ℚ} (hb : ∀ c ∈ Icc 1 n, b c = 0 ∨ b c = 1) :
    IsPure1 n (xcheck n y b) := by
  intro c hc
  simp only [xcheck]
  rcases hb c hc with h | h <;> rw [h] <;> split_ifs <;> norm_num

lemma payoff_xcheck (n : ℕ) (y : Second ℚ) (b : ℕ → ℚ) :
    payoff n 1 (xcheck n y b) y = ∑ c ∈ Icc 1 n,
      (b c * WB n 1 y c + (1 - b c) * max (WK n 1 y c) (WF n 1 y c)) := by
  rw [payoff_eq_W]
  refine sum_congr rfl fun c _ => ?_
  simp only [xcheck]
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_lt (not_le.1 h))]; ring

/-- The payoff of `xcheck` against a reduced strategy when the first player bets with the block
`a < c ≤ b`. -/
lemma payoff_xcheck_ind {n C μ ν : ℕ} (hC : C ≤ n) (hτ : μ + ν ≤ n) (a b : ℕ) :
    payoff n 1 (xcheck n (yred n C μ ν) (ind a b)) (yred n C μ ν) =
      ((∑ c ∈ Icc 1 n, (if a < c ∧ c ≤ b then omZ n C c else hZ n μ ν c) : ℤ) : ℚ) := by
  rw [payoff_xcheck]
  have : ∀ c ∈ Icc 1 n, ind a b c * WB n 1 (yred n C μ ν) c +
      (1 - ind a b c) * max (WK n 1 (yred n C μ ν) c) (WF n 1 (yred n C μ ν) c) =
      (((2 * (c : ℤ) - n - 1) + (if a < c ∧ c ≤ b then omZ n C c else hZ n μ ν c) : ℤ) : ℚ) := by
    intro c hc
    rw [WB_yred hc hC, KF_yred hc hτ]
    simp only [ind]
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl this]
  push_cast
  rw [sum_add_distrib]
  have h0 := sum_lin_int n
  have h0' : ∑ c ∈ Icc 1 n, (2 * (c : ℚ) - n - 1) = 0 := by exact_mod_cast h0
  rw [h0', zero_add]

/-- **Lemma `lem:reduced`** (the bet 1).

Hypotheses: `IsReduced n C μ ν δ`, that is `C ≤ n`, `μ + ν ≤ n`, `ν = 3μ + δ` and
`δ ∈ {-2, -1, 0, 1}`; `C ≤ n` is implicit in the paper (`C` is a number of cards).  The
second player plays the reduced strategy `yred n C μ ν`.  With `u = uu n C = 2n - 2 - 3C`,
`v = vv C μ ν = C - τ` and `B(μ, δ) = Bf n μ δ`, the first player wins, summed over the deals:

(a) `B(μ, δ)` with `xcheck n y (fun _ => 0)`: the first player checks with every card and then calls or folds,
whichever is better;

(b) `B(μ, δ) + μu` with `xcheck n y (ind 0 μ)`: moreover the first player bets with the cards
`1, …, μ`, provided `C ≤ n - μ`;

(c) `B(μ, δ) + νv` with `xcheck n y (ind (n - ν) n)`: instead the first player bets with the cards
`n - ν + 1, …, n`, provided `C ≥ ν`;

(d) `B(μ, δ) + μu⁺ + νv⁺ + Σ(u + 2 - δ⁻) + Σ'(v - 1 - δ⁺)` with the first player's best reply
`bestX`, and no strategy of the first player wins more, provided `ν < C < n - μ`.

The strategies in (a)–(c) are strategies without randomisation. -/
theorem lemma_reduced {n C μ ν : ℕ} {δ : ℤ} (h : IsReduced n C μ ν δ) :
    (IsFirst n (xcheck n (yred n C μ ν) (fun _ => 0)) ∧
        IsPure1 n (xcheck n (yred n C μ ν) (fun _ => 0)) ∧
        payoff n 1 (xcheck n (yred n C μ ν) (fun _ => 0)) (yred n C μ ν) = (Bf n μ δ : ℚ)) ∧
      (C ≤ n - μ → IsFirst n (xcheck n (yred n C μ ν) (ind 0 μ)) ∧
        IsPure1 n (xcheck n (yred n C μ ν) (ind 0 μ)) ∧
        payoff n 1 (xcheck n (yred n C μ ν) (ind 0 μ)) (yred n C μ ν) =
          ((Bf n μ δ + μ * uu n C : ℤ) : ℚ)) ∧
      (ν ≤ C → IsFirst n (xcheck n (yred n C μ ν) (ind (n - ν) n)) ∧
        IsPure1 n (xcheck n (yred n C μ ν) (ind (n - ν) n)) ∧
        payoff n 1 (xcheck n (yred n C μ ν) (ind (n - ν) n)) (yred n C μ ν) =
          ((Bf n μ δ + ν * vv C μ ν : ℤ) : ℚ)) ∧
      (ν < C → C < n - μ →
        payoff n 1 (bestX n 1 (yred n C μ ν)) (yred n C μ ν) =
          ((Bf n μ δ + μ * max (uu n C) 0 + ν * max (vv C μ ν) 0 +
            Sig (uu n C + 2 - dneg δ) + Sig' (vv C μ ν - 1 - dpos δ) : ℤ) : ℚ) ∧
        ∀ x, IsFirst n x → payoff n 1 x (yred n C μ ν) ≤
          ((Bf n μ δ + μ * max (uu n C) 0 + ν * max (vv C μ ν) 0 +
            Sig (uu n C + 2 - dneg δ) + Sig' (vv C μ ν - 1 - dpos δ) : ℤ) : ℚ)) := by
  obtain ⟨hC, hτ, hν, hδ1, hδ2⟩ := h
  have h01 : ∀ a b : ℕ, ∀ c ∈ Icc 1 n, ind a b c = 0 ∨ ind a b c = 1 := fun a b c _ => ind_01 a b c
  have hz : (fun _ : ℕ => (0 : ℚ)) = ind 0 0 := by
    funext c; simp only [ind]; split_ifs <;> first | omega | rfl
  refine ⟨?_, fun hCμ => ?_, fun hCν => ?_, fun hC1 hC2 => ?_⟩
  · rw [hz]
    refine ⟨xcheck_isFirst _ (h01 0 0), xcheck_pure _ (h01 0 0), ?_⟩
    rw [payoff_xcheck_ind hC hτ, ← sum_a hτ hν hδ1 hδ2]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [ite_eq_right (by omega)]
  · refine ⟨xcheck_isFirst _ (h01 0 μ), xcheck_pure _ (h01 0 μ), ?_⟩
    rw [payoff_xcheck_ind hC hτ, sum_b hτ hν hδ1 hδ2 hCμ]
  · refine ⟨xcheck_isFirst _ (h01 _ _), xcheck_pure _ (h01 _ _), ?_⟩
    rw [payoff_xcheck_ind hC hτ, sum_c hτ hν hδ1 hCν hC]
  · have e : payoff n 1 (bestX n 1 (yred n C μ ν)) (yred n C μ ν) = (Phi n C μ ν : ℚ) := by
      rw [payoff_bestX, sum_Mx_yred hC hτ]
    rw [sum_d hτ hν hδ1 hδ2 hC1 hC2] at e
    refine ⟨e, fun x hx => ?_⟩
    rw [← e, payoff_bestX]
    exact payoff_le_Mx _ hx

end KNGaps.KuhnBet2LemReduced
