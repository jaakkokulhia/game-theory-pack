import KuhnLean.Kuhn.First1

/-!
# Kuhn poker with the bet 1: what randomisation is worth to the first player (lower bound)

The paper *Kuhn Poker with n Cards and Any Bet Size*, Theorem `thm:worth`, first half:
the pure block strategy `x¹_n` guarantees `⌊N(n)⌋ - δ(n)` over the `n(n-1)` deals.

Here this is proved for every `n ≥ 3` without the computer checks of `kuhn_worth.py`: the
guarantee of any block strategy `blk n p (p+q) (p+q+s)` with `t = 3p` highest betting cards and
`s ≤ 2q` is computed in closed form (`guar_blk`), and the closed form is evaluated on each residue
class modulo 18 (`guar_x1`).

* `x1 n`: the strategy `x¹_n`, with `p`, `q`, `s`, `t` as in the paper.
* `guar n x`: `payoff x never + ∑_d min(0, z(d)) + min(0, w(d))`, the guarantee of `x`
  (`guar_le`, `guar_attained`).
* `cTab`: the table of `c(r)`.
* `guar_x1`: `guar n (x1 n) = N(n) - c(n mod 18)`.
* `floor_sub_delta`: `⌊N(n)⌋ - δ(n) = N(n) - c(n mod 18)`.
-/

namespace KNGaps.KuhnWorth1

open Kuhn Finset

/-! ### Elementary sums -/

/-- `Σ(m) = ∑_{j ≥ 1} (m - 2j)⁺`, in closed form. -/
def Sg (m : ℕ) : ℕ := (m / 2) * ((m - 1) / 2)

lemma Sg_add2 (m : ℕ) : Sg (m + 2) = Sg m + m := by
  unfold Sg
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · rcases a with _ | a
    · simp
    · rw [show 2 * (a + 1) + 2 = 2 * (a + 2) by ring, show 2 * (a + 2) - 1 = 2 * (a + 1) + 1 by omega,
        show 2 * (a + 1) - 1 = 2 * a + 1 by omega]
      simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      rw [show (2 * (a + 1) + 1) / 2 = a + 1 by omega, show (2 * a + 1) / 2 = a by omega]
      ring
  · rw [show 2 * a + 1 + 2 - 1 = 2 * (a + 1) by omega, show 2 * a + 1 - 1 = 2 * a by omega,
      show (2 * a + 1 + 2) / 2 = a + 1 by omega, show (2 * a + 1) / 2 = a by omega]
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    ring

lemma Sg_le1 {m : ℕ} (h : m ≤ 1) : Sg m = 0 := by
  interval_cases m <;> rfl

/-- `∑_{i<q} min(0, 2(i+1) - m) = -Σ(m)` when `m ≤ 2q + 1`. -/
lemma sum_min_range (q : ℕ) : ∀ m : ℕ, m ≤ 2 * q + 1 →
    ∑ i ∈ range q, min (0 : ℚ) (2 * ((i : ℚ) + 1) - m) = -(Sg m : ℚ) := by
  induction q with
  | zero =>
    intro m hm
    rw [Sg_le1 (by omega)]; simp
  | succ q ih =>
    intro m hm
    rw [sum_range_succ']
    rcases le_or_gt m 1 with h1 | h1
    · rw [Sg_le1 h1]
      have hm' : (m : ℚ) ≤ 1 := by exact_mod_cast h1
      rw [sum_eq_zero fun i _ => ?_]
      · simp only [Nat.cast_zero, zero_add]
        rw [min_eq_left (by linarith)]; simp
      · have : (0 : ℚ) ≤ i := Nat.cast_nonneg _
        push_cast
        rw [min_eq_left (by linarith)]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have e := ih m' (by omega)
      have e' : ∑ i ∈ range q, min (0 : ℚ) (2 * (((i + 1 : ℕ) : ℚ) + 1) - ((m' + 2 : ℕ) : ℚ)) =
          ∑ i ∈ range q, min (0 : ℚ) (2 * ((i : ℚ) + 1) - m') := by
        refine sum_congr rfl fun i _ => ?_
        push_cast; ring_nf
      rw [e', e, Sg_add2]
      push_cast
      have : (0 : ℚ) ≤ m' := Nat.cast_nonneg _
      rw [min_eq_right (by linarith)]
      ring

lemma sum_range_affine (t : ℕ) (a b : ℚ) :
    ∑ j ∈ range t, (a + b * j) = t * a + b * (t * ((t : ℚ) - 1) / 2) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih]; push_cast; ring

lemma Ioc_range (a b : ℕ) (f : ℕ → ℚ) :
    ∑ c ∈ Ioc a (a + b), f c = ∑ j ∈ range b, f (a + 1 + j) := by
  rw [show Ioc a (a + b) = Ico (a + 1) (a + b + 1) by ext; simp only [mem_Ioc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, show a + b + 1 - (a + 1) = b by omega]

lemma Icc_Ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by ext; simp only [mem_Icc, mem_Ioc]; omega

/-! ### The guarantee of a pure strategy -/

/-- The guarantee of a strategy of the first player, summed over the deals: what the first player wins against
the second player's best reply, chosen card by card. -/
def guar (n : ℕ) (x : First ℚ) : ℚ := payoff n 1 x never + ∑ d ∈ Icc 1 n, Mn n 1 x d

lemma guar_le {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) :
    guar n x ≤ payoff n 1 x y := Mn_le_payoff x hy

lemma guar_attained {n : ℕ} (x : First ℚ) : payoff n 1 x (bestY n 1 x) = guar n x :=
  payoff_bestY x

/-! ### The guarantee of a block strategy in closed form -/

lemma cs {a b : ℕ} (h : b ≤ a) : ((a - b : ℕ) : ℚ) = a - b := Nat.cast_sub h

set_option maxHeartbeats 800000 in
/-- The guarantee of the block strategy that bets with the lowest `p` cards, checks and folds
with the next `q`, checks and calls with the next `s` and bets with the highest `t = 3p`, when
`s ≤ 2q`. -/
theorem guar_blk (p q s : ℕ) (hs : s ≤ 2 * q) :
    guar (p + q + s + 3 * p) (blk (p + q + s + 3 * p) p (p + q) (p + q + s)) =
      2 * (p : ℚ) * (p + q + s + 3 * p) - p ^ 2 - p - (3 * p) ^ 2 - p * ((2 * q - s : ℕ) : ℚ) -
        s * (3 * p) - Sg (2 * q - s) - Sg (s + 1) := by
  set n := p + q + s + 3 * p with hn
  set x := blk n p (p + q) (p + q + s) with hx
  -- the payoff against `never`
  have hpay : payoff n 1 x never = 2 * (p : ℚ) * n - p * (p + 1) + 3 * p * (3 * p - 1) := by
    rw [payoff_eq_W, Icc_Ioc]
    have e : ∀ c ∈ Ioc 0 n, x.bet c * WB n 1 never c + x.call c * WK n 1 never c +
        x.fold c * WF n 1 never c = (if c ≤ p ∨ p + q + s < c then (n : ℚ) - 1
          else 2 * (c : ℚ) - n - 1) := by
      intro c hc
      have hc' := mem_Ioc.1 hc
      simp only [WB, WK, WF, lo, hi, never, sum_const_zero, x, blk, ind]
      split_ifs <;> first | (exfalso; omega) | ring
    rw [sum_congr rfl e]
    change S _ 0 n = _
    rw [S_split _ (show 0 ≤ p + q + s by omega) (show p + q + s ≤ n by omega),
      S_split _ (show 0 ≤ p by omega) (show p ≤ p + q + s by omega)]
    have h1 : S (fun c => if c ≤ p ∨ p + q + s < c then (n : ℚ) - 1 else 2 * (c : ℚ) - n - 1)
        0 p = ∑ c ∈ Ioc 0 p, (0 * (c : ℚ) + ((n : ℚ) - 1)) :=
      sum_congr rfl fun c hc => by have := mem_Ioc.1 hc; dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    have h2 : S (fun c => if c ≤ p ∨ p + q + s < c then (n : ℚ) - 1 else 2 * (c : ℚ) - n - 1)
        p (p + q + s) = ∑ c ∈ Ioc p (p + q + s), (2 * (c : ℚ) + (-(n : ℚ) - 1)) :=
      sum_congr rfl fun c hc => by have := mem_Ioc.1 hc; dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    have h3 : S (fun c => if c ≤ p ∨ p + q + s < c then (n : ℚ) - 1 else 2 * (c : ℚ) - n - 1)
        (p + q + s) n = ∑ c ∈ Ioc (p + q + s) n, (0 * (c : ℚ) + ((n : ℚ) - 1)) :=
      sum_congr rfl fun c hc => by have := mem_Ioc.1 hc; dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    rw [h1, h2, h3, sum_Ioc_affine (by omega), sum_Ioc_affine (by omega),
      sum_Ioc_affine (by omega), hn]
    push_cast; ring
  -- the sum of `min(0, z)`
  have hz : ∑ d ∈ Ioc 0 n, min 0 (zz n 1 x d) = -(2 * (3 * (p : ℚ)) ^ 2 - 3 * p) := by
    change S _ 0 n = _
    rw [S_split _ (show 0 ≤ p + q + s by omega) (show p + q + s ≤ n by omega),
      S_zero fun d h1 h2 => ?_]
    · change 0 + ∑ d ∈ Ioc (p + q + s) (p + q + s + 3 * p), min 0 (zz n 1 x d) = _
      rw [Ioc_range]
      have e : ∀ j ∈ range (3 * p), min 0 (zz n 1 x (p + q + s + 1 + j)) =
          -1 + (-4) * (j : ℚ) := by
        intro j hj
        have hj' := mem_range.1 hj
        rw [hx, zz_blk, show min n p - max (p + q + s + 1 + j) 0 = 0 by omega,
          show min n n - max (p + q + s + 1 + j) (p + q + s) = 3 * p - (1 + j) by omega,
          show min (p + q + s + 1 + j) (p + 1) - max 1 (0 + 1) = p by omega,
          show min (p + q + s + 1 + j) (n + 1) - max 1 (p + q + s + 1) = j by omega,
          cs (show 1 + j ≤ 3 * p by omega)]
        push_cast
        rw [min_eq_right (by have : (0 : ℚ) ≤ j := Nat.cast_nonneg _; linarith)]
        ring
      rw [sum_congr rfl e, sum_range_affine]; push_cast; ring
    · rw [hx, zz_blk]
      rcases le_or_gt d p with h | h
      · rw [show min n p - max d 0 = p - d by omega,
          show min n n - max d (p + q + s) = 3 * p by omega,
          show min d (p + 1) - max 1 (0 + 1) = d - 1 by omega,
          show min d (n + 1) - max 1 (p + q + s + 1) = 0 by omega, cs h, cs (show 1 ≤ d by omega)]
        have : (d : ℚ) ≤ p := by exact_mod_cast h
        push_cast
        rw [min_eq_left (by linarith)]
      · rw [show min n p - max d 0 = 0 by omega,
          show min n n - max d (p + q + s) = 3 * p by omega,
          show min d (p + 1) - max 1 (0 + 1) = p by omega,
          show min d (n + 1) - max 1 (p + q + s + 1) = 0 by omega]
        push_cast
        rw [min_eq_left (by linarith)]
  -- the sum of `min(0, w)`
  have hw : ∑ d ∈ Ioc 0 n, min 0 (ww n 1 x d) =
      -(p : ℚ) * ((2 * q - s : ℕ) : ℚ) - Sg (2 * q - s) - Sg (s + 1) - s * (3 * p) := by
    change S _ 0 n = _
    rw [S_split _ (show 0 ≤ p by omega) (show p ≤ n by omega),
      S_split _ (show p ≤ p + q by omega) (show p + q ≤ n by omega),
      S_split _ (show p + q ≤ p + q + s by omega) (show p + q + s ≤ n by omega)]
    have w1 : S (fun d => min 0 (ww n 1 x d)) 0 p =
        ∑ d ∈ Ioc 0 p, (0 * (d : ℚ) + (-((2 * q - s : ℕ) : ℚ))) := by
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_Ioc.1 hd
      dsimp only
      rw [hx, ww_blk, show min n (p + q + s) - max d (p + q) = s by omega,
        show min d (p + q + s + 1) - max 1 (p + q + 1) = 0 by omega,
        show min n (p + q) - max d p = q by omega, cs hs]
      push_cast
      rw [min_eq_right (by have : (s : ℚ) ≤ 2 * q := by exact_mod_cast hs
                           linarith)]
      ring
    have w2 : S (fun d => min 0 (ww n 1 x d)) p (p + q) =
        ∑ i ∈ range q, min (0 : ℚ) (2 * ((i : ℚ) + 1) - ((2 * q - s : ℕ) : ℚ)) := by
      change ∑ d ∈ Ioc p (p + q), _ = _
      rw [Ioc_range]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [hx, ww_blk, show min n (p + q + s) - max (p + 1 + i) (p + q) = s by omega,
        show min (p + 1 + i) (p + q + s + 1) - max 1 (p + q + 1) = 0 by omega,
        show min n (p + q) - max (p + 1 + i) p = q - (1 + i) by omega, cs hs,
        cs (show 1 + i ≤ q by omega)]
      push_cast; ring_nf
    have w3 : S (fun d => min 0 (ww n 1 x d)) (p + q) (p + q + s) =
        ∑ i ∈ range s, min (0 : ℚ) (2 * ((i : ℚ) + 1) - ((s + 1 : ℕ) : ℚ)) := by
      change ∑ d ∈ Ioc (p + q) (p + q + s), _ = _
      rw [Ioc_range, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [hx, ww_blk, show min n (p + q + s) - max (p + q + 1 + (s - 1 - i)) (p + q) = i by omega,
        show min (p + q + 1 + (s - 1 - i)) (p + q + s + 1) - max 1 (p + q + 1) = s - (1 + i) by
          omega,
        show min n (p + q) - max (p + q + 1 + (s - 1 - i)) p = 0 by omega,
        cs (show 1 + i ≤ s by omega)]
      push_cast; ring_nf
    have w4 : S (fun d => min 0 (ww n 1 x d)) (p + q + s) n =
        ∑ d ∈ Ioc (p + q + s) n, (0 * (d : ℚ) + (-(s : ℚ))) := by
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_Ioc.1 hd
      dsimp only
      rw [hx, ww_blk, show min n (p + q + s) - max d (p + q) = 0 by omega,
        show min d (p + q + s + 1) - max 1 (p + q + 1) = s by omega,
        show min n (p + q) - max d p = 0 by omega]
      push_cast
      rw [min_eq_right (by have : (0 : ℚ) ≤ s := Nat.cast_nonneg _; linarith)]
      ring
    rw [w1, w2, w3, w4, sum_min_range q _ (by omega), sum_min_range s _ (by omega),
      sum_Ioc_affine (by omega), sum_Ioc_affine (by omega), hn]
    push_cast; ring
  unfold guar
  rw [hpay, Icc_Ioc]
  simp only [Mn, sum_add_distrib]
  rw [hz, hw, hn]
  push_cast; ring

/-! ### The strategy `x¹_n` -/

/-- `(e₀, …, e₈) = (0, 1, 1, 1, 2, 2, 3, 3, 0)`. -/
def eTab : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 | _ => 0

/-- For `n = 9k + ρ`: `p = k` if `ρ ≤ 7` and `p = k + 1` if `ρ = 8`. -/
def pp (n : ℕ) : ℕ := n / 9 + if n % 9 = 8 then 1 else 0

/-- `q = 2p + e_ρ`. -/
def qq (n : ℕ) : ℕ := 2 * pp n + eTab (n % 9)

/-- `s = n - p - q - t` with `t = 3p`. -/
def ss (n : ℕ) : ℕ := n - pp n - qq n - 3 * pp n

/-- The strategy `x¹_n` of Theorem `thm:worth`: it bets with the lowest `p` cards, checks and
folds with the next `q`, checks and calls with the next `s` and bets with the highest `t = 3p`. -/
def x1 (n : ℕ) : First ℚ := blk n (pp n) (pp n + qq n) (pp n + qq n + ss n)

/-- `δ(n) = 1` if `n ≡ 6` or `7 (mod 9)`, and `0` otherwise. -/
def delta (n : ℕ) : ℤ := if n % 9 = 6 ∨ n % 9 = 7 then 1 else 0

/-- The table of `c(r)`, `r = 0, …, 17` (Table `tab:c` of the paper). -/
def cTab : ℕ → ℚ
  | 0 => 1 / 2 | 1 => 0 | 2 => 1 / 6 | 3 => 2 / 3 | 4 => 1 / 2 | 5 => 2 / 3 | 6 => 7 / 6
  | 7 => 1 | 8 => 1 / 2 | 9 => 1 / 3 | 10 => 1 / 2 | 11 => 0 | 12 => 5 / 6 | 13 => 0
  | 14 => 5 / 6 | 15 => 1 | 16 => 3 / 2 | _ => 1 / 3

lemma blocks_fit (n : ℕ) (hn : 3 ≤ n) :
    pp n + qq n + ss n + 3 * pp n = n ∧ ss n ≤ 2 * qq n := by
  have hr := Nat.mod_lt n (show 0 < 9 by norm_num)
  unfold ss qq pp
  generalize hρ : n % 9 = ρ at *
  have hk : 9 * (n / 9) + ρ = n := by omega
  interval_cases ρ <;> simp only [eTab] <;> norm_num <;> omega

lemma x1_isFirst (n : ℕ) : IsFirst n (x1 n) :=
  blk_isFirst (by omega) (by omega)

lemma x1_pure (n : ℕ) : IsPure1 n (x1 n) :=
  blk_pure (by omega) (by omega)

/-- The closed form of `guar_blk` for `x¹_n`. -/
def guarF (n : ℕ) : ℚ :=
  2 * (pp n : ℚ) * n - (pp n : ℚ) ^ 2 - pp n - (3 * (pp n : ℚ)) ^ 2 -
    pp n * ((2 * qq n - ss n : ℕ) : ℚ) - ss n * (3 * (pp n : ℚ)) - Sg (2 * qq n - ss n) -
      Sg (ss n + 1)

lemma guar_x1_F {n : ℕ} (hn : 3 ≤ n) : guar n (x1 n) = guarF n := by
  obtain ⟨h1, h2⟩ := blocks_fit n hn
  have e := guar_blk (pp n) (qq n) (ss n) h2
  rw [h1] at e
  rw [x1, e, guarF]
  have h1' : ((pp n : ℚ) + qq n + ss n + 3 * pp n) = n := by exact_mod_cast h1
  rw [h1']

lemma Sg_even (a : ℕ) : (Sg (2 * a) : ℚ) = a * ((a : ℚ) - 1) := by
  unfold Sg
  rcases a with _ | a
  · simp
  · rw [Nat.mul_div_cancel_left _ (by norm_num), show (2 * (a + 1) - 1) / 2 = a by omega]
    push_cast; ring

lemma Sg_odd (a : ℕ) : (Sg (2 * a + 1) : ℚ) = a * a := by
  unfold Sg
  rw [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1 - 1) / 2 = a by omega]
  push_cast; ring

lemma case0 (ℓ : ℕ) : guarF (18 * ℓ + 0) = N1 (18 * ℓ + 0) - cTab 0 := by
  have hp : pp (18 * ℓ + 0) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 0) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 0) % 9 = 0 by omega]; norm_num
  have hq : qq (18 * ℓ + 0) = 4 * ℓ + 0 := by
    unfold qq; rw [hp, show (18 * ℓ + 0) % 9 = 0 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 0) = 6 * ℓ + 0 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 0) - ss (18 * ℓ + 0) = 2 * ℓ + 0 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 0) % 6 = 0 by omega]
  rw [show 2 * ℓ + 0 = 2 * (ℓ + 0) by omega, Sg_even]
  rw [show 6 * ℓ + 0 + 1 = 2 * (3 * ℓ + 0) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case1 (ℓ : ℕ) : guarF (18 * ℓ + 1) = N1 (18 * ℓ + 1) - cTab 1 := by
  have hp : pp (18 * ℓ + 1) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 1) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 1) % 9 = 1 by omega]; norm_num
  have hq : qq (18 * ℓ + 1) = 4 * ℓ + 1 := by
    unfold qq; rw [hp, show (18 * ℓ + 1) % 9 = 1 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 1) = 6 * ℓ + 0 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 1) - ss (18 * ℓ + 1) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 1) % 6 = 1 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 0 + 1 = 2 * (3 * ℓ + 0) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case2 (ℓ : ℕ) : guarF (18 * ℓ + 2) = N1 (18 * ℓ + 2) - cTab 2 := by
  have hp : pp (18 * ℓ + 2) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 2) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 2) % 9 = 2 by omega]; norm_num
  have hq : qq (18 * ℓ + 2) = 4 * ℓ + 1 := by
    unfold qq; rw [hp, show (18 * ℓ + 2) % 9 = 2 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 2) = 6 * ℓ + 1 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 2) - ss (18 * ℓ + 2) = 2 * ℓ + 1 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 2) % 6 = 2 by omega]
  rw [show 2 * ℓ + 1 = 2 * (ℓ + 0) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 1 + 1 = 2 * (3 * ℓ + 1) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case3 (ℓ : ℕ) : guarF (18 * ℓ + 3) = N1 (18 * ℓ + 3) - cTab 3 := by
  have hp : pp (18 * ℓ + 3) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 3) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 3) % 9 = 3 by omega]; norm_num
  have hq : qq (18 * ℓ + 3) = 4 * ℓ + 1 := by
    unfold qq; rw [hp, show (18 * ℓ + 3) % 9 = 3 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 3) = 6 * ℓ + 2 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 3) - ss (18 * ℓ + 3) = 2 * ℓ + 0 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 3) % 6 = 3 by omega]
  rw [show 2 * ℓ + 0 = 2 * (ℓ + 0) by omega, Sg_even]
  rw [show 6 * ℓ + 2 + 1 = 2 * (3 * ℓ + 1) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case4 (ℓ : ℕ) : guarF (18 * ℓ + 4) = N1 (18 * ℓ + 4) - cTab 4 := by
  have hp : pp (18 * ℓ + 4) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 4) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 4) % 9 = 4 by omega]; norm_num
  have hq : qq (18 * ℓ + 4) = 4 * ℓ + 2 := by
    unfold qq; rw [hp, show (18 * ℓ + 4) % 9 = 4 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 4) = 6 * ℓ + 2 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 4) - ss (18 * ℓ + 4) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 4) % 6 = 4 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 2 + 1 = 2 * (3 * ℓ + 1) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case5 (ℓ : ℕ) : guarF (18 * ℓ + 5) = N1 (18 * ℓ + 5) - cTab 5 := by
  have hp : pp (18 * ℓ + 5) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 5) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 5) % 9 = 5 by omega]; norm_num
  have hq : qq (18 * ℓ + 5) = 4 * ℓ + 2 := by
    unfold qq; rw [hp, show (18 * ℓ + 5) % 9 = 5 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 5) = 6 * ℓ + 3 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 5) - ss (18 * ℓ + 5) = 2 * ℓ + 1 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 5) % 6 = 5 by omega]
  rw [show 2 * ℓ + 1 = 2 * (ℓ + 0) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 3 + 1 = 2 * (3 * ℓ + 2) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case6 (ℓ : ℕ) : guarF (18 * ℓ + 6) = N1 (18 * ℓ + 6) - cTab 6 := by
  have hp : pp (18 * ℓ + 6) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 6) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 6) % 9 = 6 by omega]; norm_num
  have hq : qq (18 * ℓ + 6) = 4 * ℓ + 3 := by
    unfold qq; rw [hp, show (18 * ℓ + 6) % 9 = 6 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 6) = 6 * ℓ + 3 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 6) - ss (18 * ℓ + 6) = 2 * ℓ + 3 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 6) % 6 = 0 by omega]
  rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 3 + 1 = 2 * (3 * ℓ + 2) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case7 (ℓ : ℕ) : guarF (18 * ℓ + 7) = N1 (18 * ℓ + 7) - cTab 7 := by
  have hp : pp (18 * ℓ + 7) = 2 * ℓ + 0 := by
    unfold pp; rw [show (18 * ℓ + 7) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 7) % 9 = 7 by omega]; norm_num
  have hq : qq (18 * ℓ + 7) = 4 * ℓ + 3 := by
    unfold qq; rw [hp, show (18 * ℓ + 7) % 9 = 7 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 7) = 6 * ℓ + 4 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 7) - ss (18 * ℓ + 7) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 7) % 6 = 1 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 4 + 1 = 2 * (3 * ℓ + 2) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case8 (ℓ : ℕ) : guarF (18 * ℓ + 8) = N1 (18 * ℓ + 8) - cTab 8 := by
  have hp : pp (18 * ℓ + 8) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 8) / 9 = 2 * ℓ + 0 by omega, show (18 * ℓ + 8) % 9 = 8 by omega]; norm_num
  have hq : qq (18 * ℓ + 8) = 4 * ℓ + 2 := by
    unfold qq; rw [hp, show (18 * ℓ + 8) % 9 = 8 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 8) = 6 * ℓ + 2 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 8) - ss (18 * ℓ + 8) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 8) % 6 = 2 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 2 + 1 = 2 * (3 * ℓ + 1) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case9 (ℓ : ℕ) : guarF (18 * ℓ + 9) = N1 (18 * ℓ + 9) - cTab 9 := by
  have hp : pp (18 * ℓ + 9) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 9) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 9) % 9 = 0 by omega]; norm_num
  have hq : qq (18 * ℓ + 9) = 4 * ℓ + 2 := by
    unfold qq; rw [hp, show (18 * ℓ + 9) % 9 = 0 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 9) = 6 * ℓ + 3 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 9) - ss (18 * ℓ + 9) = 2 * ℓ + 1 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 9) % 6 = 3 by omega]
  rw [show 2 * ℓ + 1 = 2 * (ℓ + 0) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 3 + 1 = 2 * (3 * ℓ + 2) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case10 (ℓ : ℕ) : guarF (18 * ℓ + 10) = N1 (18 * ℓ + 10) - cTab 10 := by
  have hp : pp (18 * ℓ + 10) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 10) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 10) % 9 = 1 by omega]; norm_num
  have hq : qq (18 * ℓ + 10) = 4 * ℓ + 3 := by
    unfold qq; rw [hp, show (18 * ℓ + 10) % 9 = 1 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 10) = 6 * ℓ + 3 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 10) - ss (18 * ℓ + 10) = 2 * ℓ + 3 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 10) % 6 = 4 by omega]
  rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 3 + 1 = 2 * (3 * ℓ + 2) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case11 (ℓ : ℕ) : guarF (18 * ℓ + 11) = N1 (18 * ℓ + 11) - cTab 11 := by
  have hp : pp (18 * ℓ + 11) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 11) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 11) % 9 = 2 by omega]; norm_num
  have hq : qq (18 * ℓ + 11) = 4 * ℓ + 3 := by
    unfold qq; rw [hp, show (18 * ℓ + 11) % 9 = 2 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 11) = 6 * ℓ + 4 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 11) - ss (18 * ℓ + 11) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 11) % 6 = 5 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 4 + 1 = 2 * (3 * ℓ + 2) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case12 (ℓ : ℕ) : guarF (18 * ℓ + 12) = N1 (18 * ℓ + 12) - cTab 12 := by
  have hp : pp (18 * ℓ + 12) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 12) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 12) % 9 = 3 by omega]; norm_num
  have hq : qq (18 * ℓ + 12) = 4 * ℓ + 3 := by
    unfold qq; rw [hp, show (18 * ℓ + 12) % 9 = 3 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 12) = 6 * ℓ + 5 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 12) - ss (18 * ℓ + 12) = 2 * ℓ + 1 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 12) % 6 = 0 by omega]
  rw [show 2 * ℓ + 1 = 2 * (ℓ + 0) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 5 + 1 = 2 * (3 * ℓ + 3) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case13 (ℓ : ℕ) : guarF (18 * ℓ + 13) = N1 (18 * ℓ + 13) - cTab 13 := by
  have hp : pp (18 * ℓ + 13) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 13) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 13) % 9 = 4 by omega]; norm_num
  have hq : qq (18 * ℓ + 13) = 4 * ℓ + 4 := by
    unfold qq; rw [hp, show (18 * ℓ + 13) % 9 = 4 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 13) = 6 * ℓ + 5 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 13) - ss (18 * ℓ + 13) = 2 * ℓ + 3 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 13) % 6 = 1 by omega]
  rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 5 + 1 = 2 * (3 * ℓ + 3) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case14 (ℓ : ℕ) : guarF (18 * ℓ + 14) = N1 (18 * ℓ + 14) - cTab 14 := by
  have hp : pp (18 * ℓ + 14) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 14) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 14) % 9 = 5 by omega]; norm_num
  have hq : qq (18 * ℓ + 14) = 4 * ℓ + 4 := by
    unfold qq; rw [hp, show (18 * ℓ + 14) % 9 = 5 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 14) = 6 * ℓ + 6 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 14) - ss (18 * ℓ + 14) = 2 * ℓ + 2 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 14) % 6 = 2 by omega]
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by omega, Sg_even]
  rw [show 6 * ℓ + 6 + 1 = 2 * (3 * ℓ + 3) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case15 (ℓ : ℕ) : guarF (18 * ℓ + 15) = N1 (18 * ℓ + 15) - cTab 15 := by
  have hp : pp (18 * ℓ + 15) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 15) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 15) % 9 = 6 by omega]; norm_num
  have hq : qq (18 * ℓ + 15) = 4 * ℓ + 5 := by
    unfold qq; rw [hp, show (18 * ℓ + 15) % 9 = 6 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 15) = 6 * ℓ + 6 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 15) - ss (18 * ℓ + 15) = 2 * ℓ + 4 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 15) % 6 = 3 by omega]
  rw [show 2 * ℓ + 4 = 2 * (ℓ + 2) by omega, Sg_even]
  rw [show 6 * ℓ + 6 + 1 = 2 * (3 * ℓ + 3) + 1 by omega, Sg_odd]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case16 (ℓ : ℕ) : guarF (18 * ℓ + 16) = N1 (18 * ℓ + 16) - cTab 16 := by
  have hp : pp (18 * ℓ + 16) = 2 * ℓ + 1 := by
    unfold pp; rw [show (18 * ℓ + 16) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 16) % 9 = 7 by omega]; norm_num
  have hq : qq (18 * ℓ + 16) = 4 * ℓ + 5 := by
    unfold qq; rw [hp, show (18 * ℓ + 16) % 9 = 7 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 16) = 6 * ℓ + 7 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 16) - ss (18 * ℓ + 16) = 2 * ℓ + 3 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 16) % 6 = 4 by omega]
  rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 7 + 1 = 2 * (3 * ℓ + 4) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring

lemma case17 (ℓ : ℕ) : guarF (18 * ℓ + 17) = N1 (18 * ℓ + 17) - cTab 17 := by
  have hp : pp (18 * ℓ + 17) = 2 * ℓ + 2 := by
    unfold pp; rw [show (18 * ℓ + 17) / 9 = 2 * ℓ + 1 by omega, show (18 * ℓ + 17) % 9 = 8 by omega]; norm_num
  have hq : qq (18 * ℓ + 17) = 4 * ℓ + 4 := by
    unfold qq; rw [hp, show (18 * ℓ + 17) % 9 = 8 by omega]; simp only [eTab]; omega
  have hs : ss (18 * ℓ + 17) = 6 * ℓ + 5 := by unfold ss; rw [hp, hq]; omega
  unfold guarF
  rw [show 2 * qq (18 * ℓ + 17) - ss (18 * ℓ + 17) = 2 * ℓ + 3 by rw [hq, hs]; omega, hp, hs,
    N1, show (18 * ℓ + 17) % 6 = 5 by omega]
  rw [show 2 * ℓ + 3 = 2 * (ℓ + 1) + 1 by omega, Sg_odd]
  rw [show 6 * ℓ + 5 + 1 = 2 * (3 * ℓ + 3) by omega, Sg_even]
  simp only [kappa1, cTab]
  push_cast
  ring


/-- The guarantee of `x¹_n` is `N(n) - c(n mod 18)`. -/
theorem guar_x1 {n : ℕ} (hn : 3 ≤ n) : guar n (x1 n) = N1 n - cTab (n % 18) := by
  rw [guar_x1_F hn]
  obtain ⟨ℓ, r, hr, rfl⟩ : ∃ ℓ r, r < 18 ∧ n = 18 * ℓ + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  rw [show (18 * ℓ + r) % 18 = r by omega]
  interval_cases r
  exacts [case0 ℓ, case1 ℓ, case2 ℓ, case3 ℓ, case4 ℓ, case5 ℓ, case6 ℓ, case7 ℓ, case8 ℓ,
    case9 ℓ, case10 ℓ, case11 ℓ, case12 ℓ, case13 ℓ, case14 ℓ, case15 ℓ, case16 ℓ, case17 ℓ]

/-- The guarantee of a pure strategy is a whole number (Lemma `lem:integer`, first part). -/
lemma guar_int {n : ℕ} {x : First ℚ} (hx : IsPure1 n x) : ∃ G : ℤ, (G : ℚ) = guar n x := by
  rw [← guar_attained]; exact mem_ZR.1 (pure_int hx (bestY_pure _))

/-- `⌊N(n)⌋ - δ(n) = N(n) - c(n mod 18)`. -/
theorem floor_sub_delta {n : ℕ} (hn : 3 ≤ n) :
    ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) = N1 n - cTab (n % 18) := by
  obtain ⟨G, hG⟩ := guar_int (x1_pure n)
  rw [guar_x1 hn] at hG
  have key : (delta n : ℚ) ≤ cTab (n % 18) ∧ cTab (n % 18) < delta n + 1 := by
    unfold delta; rw [show n % 9 = n % 18 % 9 by omega]
    have := Nat.mod_lt n (show 0 < 18 by norm_num)
    generalize n % 18 = r at *
    interval_cases r <;> norm_num [cTab]
  have : ⌊(N1 n : ℚ)⌋ = G + delta n := by
    rw [Int.floor_eq_iff]
    push_cast; constructor <;> linarith [key.1, key.2]
  rw [this]; push_cast; linarith

/-- Theorem `thm:worth`, the lower bound: the pure strategy `x¹_n` guarantees
`⌊N(n)⌋ - δ(n)` over the `n(n-1)` deals, and exactly this much. -/
theorem worth_lower {n : ℕ} (hn : 3 ≤ n) :
    IsFirst n (x1 n) ∧ IsPure1 n (x1 n) ∧
      (∀ y, IsSecond n y → ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) ≤ payoff n 1 (x1 n) y) ∧
      payoff n 1 (x1 n) (bestY n 1 (x1 n)) = ((⌊(N1 n : ℚ)⌋ - delta n : ℤ) : ℚ) := by
  refine ⟨x1_isFirst n, x1_pure n, fun y hy => ?_, ?_⟩
  · rw [floor_sub_delta hn, ← guar_x1 hn]; exact guar_le _ hy
  · rw [floor_sub_delta hn, ← guar_x1 hn, guar_attained]

end KNGaps.KuhnWorth1
