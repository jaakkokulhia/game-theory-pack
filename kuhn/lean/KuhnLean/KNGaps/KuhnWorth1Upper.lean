import KuhnLean.KNGaps.KuhnWorth1

/-!
# Kuhn poker with the bet 1: no pure strategy guarantees more than `⌊N(n)⌋ - δ(n)`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:pw1`, second half, with
Lemma `lem:near`.

* `guar_eq`: for every strategy `x` of the first player and `y` of the second, the guarantee of
  `x` is `∑_c max(W_B, W_K, W_F)(c) - L(x) - R(x)` (the identity behind Lemma `lem:near`).
* `lemma_near` (Lemma `lem:near`): if `x` guarantees at least `N(n) - ε` and `y` is optimal,
  then `L(x) + R(x) ≤ ε`.
* `no_floor6`, `no_floor16`: for `n ≡ 6, 16 (mod 18)` no pure strategy guarantees `⌊N(n)⌋`.
-/

namespace KNGaps.KuhnWorth1Upper

open Kuhn Finset KNGaps.KuhnWorth1

/-! ### Lemma `lem:near` -/

/-- The loss of `x` at card `c` against `y`: `max(W_B, W_K, W_F)(c) - W_{x(c)}(c)`. -/
def Lcard (n : ℕ) (y : Second ℚ) (x : First ℚ) (c : ℕ) : ℚ :=
  Mx n 1 y c - (x.bet c * WB n 1 y c + x.call c * WK n 1 y c + x.fold c * WF n 1 y c)

/-- `L(x)`. -/
def Lx (n : ℕ) (y : Second ℚ) (x : First ℚ) : ℚ := ∑ c ∈ Icc 1 n, Lcard n y x c

/-- The term of `R(x)` at card `d`: `γz⁺ + (1-γ)z⁻ + ηw⁺ + (1-η)w⁻`. -/
def Rcard (n : ℕ) (x : First ℚ) (y : Second ℚ) (d : ℕ) : ℚ :=
  y.call d * max 0 (zz n 1 x d) + (1 - y.call d) * max 0 (-zz n 1 x d) +
    y.bet d * max 0 (ww n 1 x d) + (1 - y.bet d) * max 0 (-ww n 1 x d)

/-- `R(x)`. -/
def Rx (n : ℕ) (x : First ℚ) (y : Second ℚ) : ℚ := ∑ d ∈ Icc 1 n, Rcard n x y d

lemma Lcard_nonneg {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) {c : ℕ}
    (hc : c ∈ Icc 1 n) : 0 ≤ Lcard n y x c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx c hc
  have e1 : WB n 1 y c ≤ Mx n 1 y c := le_max_left _ _
  have e2 : WK n 1 y c ≤ Mx n 1 y c := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : WF n 1 y c ≤ Mx n 1 y c := (le_max_right _ _).trans (le_max_right _ _)
  have := mul_le_mul_of_nonneg_left e1 h1
  have := mul_le_mul_of_nonneg_left e2 h2
  have := mul_le_mul_of_nonneg_left e3 h3
  unfold Lcard
  have e : Mx n 1 y c = (x.bet c + x.call c + x.fold c) * Mx n 1 y c := by rw [h4, one_mul]
  linarith

lemma Rcard_nonneg {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {d : ℕ}
    (hd : d ∈ Icc 1 n) : 0 ≤ Rcard n x y d := by
  obtain ⟨h1, h2, h3, h4⟩ := hy d hd
  unfold Rcard
  have := mul_nonneg h1 (le_max_left 0 (zz n 1 x d))
  have := mul_nonneg (sub_nonneg.2 h2) (le_max_left 0 (-zz n 1 x d))
  have := mul_nonneg h3 (le_max_left 0 (ww n 1 x d))
  have := mul_nonneg (sub_nonneg.2 h4) (le_max_left 0 (-ww n 1 x d))
  linarith

lemma Lx_nonneg {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) : 0 ≤ Lx n y x :=
  sum_nonneg fun _ hc => Lcard_nonneg hx y hc

lemma Rx_nonneg {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) : 0 ≤ Rx n x y :=
  sum_nonneg fun _ hd => Rcard_nonneg x hy hd

lemma maxsub (z : ℚ) : max 0 z - max 0 (-z) = z := by
  rcases le_total 0 z with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma minmax (z : ℚ) : min 0 z = -max 0 (-z) := by
  rcases le_total 0 z with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]

/-- The identity behind Lemma `lem:near`: the guarantee of `x` is
`∑_c max(W_B, W_K, W_F)(c) - L(x) - R(x)`, for any strategies `x` and `y`. -/
theorem guar_eq (n : ℕ) (x : First ℚ) (y : Second ℚ) :
    guar n x = ∑ c ∈ Icc 1 n, Mx n 1 y c - Lx n y x - Rx n x y := by
  have h1 := payoff_eq_W n (1 : ℚ) x y
  have h2 := payoff_eq_zw n (1 : ℚ) x y
  have hL : ∑ c ∈ Icc 1 n, Mx n 1 y c - Lx n y x = payoff n 1 x y := by
    rw [h1, Lx, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold Lcard; ring
  have hR : Rx n x y = ∑ d ∈ Icc 1 n, (y.call d * zz n 1 x d + y.bet d * ww n 1 x d) -
      ∑ d ∈ Icc 1 n, Mn n 1 x d := by
    rw [Rx, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold Rcard Mn
    rw [minmax, minmax]
    have a := maxsub (zz n 1 x d)
    have b := maxsub (ww n 1 x d)
    linear_combination y.call d * a + y.bet d * b
  rw [hL, hR, h2, guar]; ring

/-- If `y` is an optimal strategy of the second player, the most the first player can win
against it is `N(n)`. -/
lemma sum_Mx_opt {n : ℕ} (hn : 3 ≤ n) {y : Second ℚ} (hy : IsOpt2 n y) :
    ∑ c ∈ Icc 1 n, Mx n 1 y c = N1 n := by
  obtain ⟨-, -, xo, hxo, hxo'⟩ := theorem4 (K := ℚ) hn
  refine le_antisymm ?_ ?_
  · rw [← payoff_bestX]; exact hy.2 _ (bestX_isFirst y)
  · exact (hxo' y hy.1).trans (payoff_le_Mx y hxo)

/-- Lemma `lem:near`: if a strategy `x` of the first player guarantees at least `N(n) - ε` over
the deals and `y` is an optimal strategy of the second player, then `L(x) + R(x) ≤ ε`. (The
paper states it for pure `x`; it holds for every `x`.) -/
theorem lemma_near {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} {y : Second ℚ} (hy : IsOpt2 n y) {ε : ℚ}
    (h : N1 n - ε ≤ guar n x) : Lx n y x + Rx n x y ≤ ε := by
  rw [guar_eq n x y, sum_Mx_opt hn hy] at h
  linarith

/-! ### Tools for the two remaining cases -/

lemma bet_term {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) {c : ℕ}
    (hc : c ∈ Icc 1 n) (h : x.bet c = 1) : Mx n 1 y c - WB n 1 y c = Lcard n y x c := by
  obtain ⟨-, h2, h3, h4⟩ := hx c hc
  have : x.call c = 0 := by linarith
  have : x.fold c = 0 := by linarith
  unfold Lcard; simp_all

lemma call_term {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) {c : ℕ}
    (hc : c ∈ Icc 1 n) (h : x.call c = 1) : Mx n 1 y c - WK n 1 y c = Lcard n y x c := by
  obtain ⟨h1, -, h3, h4⟩ := hx c hc
  have : x.bet c = 0 := by linarith
  have : x.fold c = 0 := by linarith
  unfold Lcard; simp_all

lemma fold_term {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) {c : ℕ}
    (hc : c ∈ Icc 1 n) (h : x.fold c = 1) : Mx n 1 y c - WF n 1 y c = Lcard n y x c := by
  obtain ⟨h1, h2, -, h4⟩ := hx c hc
  have : x.bet c = 0 := by linarith
  have : x.call c = 0 := by linarith
  unfold Lcard; simp_all

lemma Lcard_le {n : ℕ} {x : First ℚ} (hx : IsFirst n x) (y : Second ℚ) {c : ℕ}
    (hc : c ∈ Icc 1 n) : Lcard n y x c ≤ Lx n y x :=
  single_le_sum (fun _ h => Lcard_nonneg hx y h) hc

lemma Rcard_le {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {d : ℕ}
    (hd : d ∈ Icc 1 n) : Rcard n x y d ≤ Rx n x y :=
  single_le_sum (fun _ h => Rcard_nonneg x hy h) hd

lemma Rcard_two {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {a b : ℕ}
    (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) (hab : a ≠ b) :
    Rcard n x y a + Rcard n x y b ≤ Rx n x y := by
  have : ({a, b} : Finset ℕ) ⊆ Icc 1 n := by
    intro c hc; simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> assumption
  have h := sum_le_sum_of_subset_of_nonneg this (fun i hi _ => Rcard_nonneg x hy hi)
  rwa [sum_pair hab] at h

lemma Rcard_four {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {a b c d : ℕ}
    (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) (hc : c ∈ Icc 1 n) (hd : d ∈ Icc 1 n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Rcard n x y a + Rcard n x y b + Rcard n x y c + Rcard n x y d ≤ Rx n x y := by
  have : ({a, b, c, d} : Finset ℕ) ⊆ Icc 1 n := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have h := sum_le_sum_of_subset_of_nonneg this (fun i hi _ => Rcard_nonneg x hy hi)
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
    sum_pair hcd] at h
  unfold Rx; linarith

/-- The `w`-part of `R` at a card where `η` is known. -/
lemma Rcard_w {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {d : ℕ}
    (hd : d ∈ Icc 1 n) {e : ℚ} (he : y.bet d = e) :
    e * max 0 (ww n 1 x d) + (1 - e) * max 0 (-ww n 1 x d) ≤ Rcard n x y d := by
  obtain ⟨h1, h2, -, -⟩ := hy d hd
  unfold Rcard
  rw [he]
  have := mul_nonneg h1 (le_max_left 0 (zz n 1 x d))
  have := mul_nonneg (sub_nonneg.2 h2) (le_max_left 0 (-zz n 1 x d))
  linarith

/-- The `z`-part of `R` at a card where `γ = 0`, and the `w`-part where `η = 1/2`. -/
lemma Rcard_zw {n : ℕ} (x : First ℚ) {y : Second ℚ} {d : ℕ} {g e : ℚ} (hg : y.call d = g) (he : y.bet d = e) :
    g * max 0 (zz n 1 x d) + (1 - g) * max 0 (-zz n 1 x d) +
      (e * max 0 (ww n 1 x d) + (1 - e) * max 0 (-ww n 1 x d)) = Rcard n x y d := by
  unfold Rcard; rw [hg, he]; ring

/-- The `z`-part of `R` at a card where `γ` is known. -/
lemma Rcard_z {n : ℕ} (x : First ℚ) {y : Second ℚ} (hy : IsSecond n y) {d : ℕ}
    (hd : d ∈ Icc 1 n) {g : ℚ} (hg : y.call d = g) :
    g * max 0 (zz n 1 x d) + (1 - g) * max 0 (-zz n 1 x d) ≤ Rcard n x y d := by
  obtain ⟨-, -, h3, h4⟩ := hy d hd
  unfold Rcard
  rw [hg]
  have := mul_nonneg h3 (le_max_left 0 (ww n 1 x d))
  have := mul_nonneg (sub_nonneg.2 h4) (le_max_left 0 (-ww n 1 x d))
  linarith

lemma zero_of_loss {v W W' M L ε : ℚ} (hv : v = 0 ∨ v = 1) (hterm : v = 1 → M - W = L)
    (hL : L ≤ ε) (hlt : W + ε < W') (hM : W' ≤ M) : v = 0 := by
  rcases hv with h | h
  · exact h
  · exfalso; have := hterm h; linarith

lemma int_of_le {a b : ℤ} (h : (a : ℚ) ≤ b) : a ≤ b := by exact_mod_cast h

/-! ### `n ≡ 6 (mod 18)` -/

set_option maxHeartbeats 4000000 in
/-- For `n ≡ 6 (mod 18)` no pure strategy of the first player guarantees `⌊N(n)⌋`. -/
theorem no_floor6 {n : ℕ} (h : n % 18 = 6) {x : First ℚ} (hx : IsFirst n x) (hp : IsPure1 n x)
    (hg : N1 n - 1 / 6 ≤ guar n x) : False := by
  obtain ⟨ℓ, hn'⟩ : ∃ ℓ : ℕ, n = 18 * ℓ + 6 := ⟨n / 18, by omega⟩
  have hnq : (n : ℚ) = 18 * ℓ + 6 := by rw [hn']; push_cast; ring
  have hl0 : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg _
  have hL : (n : ℚ) - lam n 1 = 6 * ℓ + 8 / 3 := by unfold lam; rw [hnq]; ring
  have hm : mu n (1 : ℚ) = 3 * ℓ + 5 / 6 := by unfold mu; rw [hnq]; ring
  have hH : (n : ℚ) - nu n 1 = 9 * ℓ + 7 / 2 := by unfold nu; rw [hnq]; ring
  have hyo := yn_opt (show 3 ≤ n by omega)
  have hLR := lemma_near (show 3 ≤ n by omega) hyo hg
  have hL0 := Lx_nonneg hx (yn n 1)
  have hR0 := Rx_nonneg x hyo.1
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have Lle : ∀ c, 1 ≤ c → c ≤ n → Lcard n (yn n 1) x c ≤ 1 / 6 := fun c h1 h2 => by
    have := Lcard_le hx (yn n 1) (mem c h1 h2); linarith
  -- the first player's best actions against `y_n`, with margins above `1/6`
  have zK : ∀ c, 1 ≤ c → c ≤ 3 * ℓ + 1 → x.call c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) h1 (by omega) hL hm hH
    have c1 : (1 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 3 * ℓ + 1 := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 8 / 3) n = 0 := by rw [hnq]; len_eval
    have l2 : len (c : ℚ) n (6 * ℓ + 8 / 3) n = n - (6 * ℓ + 8 / 3) := by rw [hnq]; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 6) = c - 1 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 7 / 2) n = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (9 * ℓ + 7 / 2) n = n - (9 * ℓ + 7 / 2) := by rw [hnq]; len_eval
    have hlt : WK n (1 : ℚ) (yn n 1) c + 1 / 6 < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l1, l2, l3, l4, l6]
      rcases le_or_gt c (3 * ℓ) with h3 | h3
      · have c3 : (c : ℚ) ≤ 3 * ℓ := by exact_mod_cast h3
        have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 6) = 3 * ℓ + 5 / 6 - c := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
      · have c3 : (c : ℚ) = 3 * ℓ + 1 := by exact_mod_cast (show c = 3 * ℓ + 1 by omega)
        have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 6) = 0 := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
    exact zero_of_loss (hp c (mem c h1 (by omega))).2.1
      (call_term hx (yn n 1) (mem c h1 (by omega))) (Lle c h1 (by omega)) hlt (le_max_left _ _)
  have zB : ∀ c, 3 * ℓ + 2 ≤ c → c ≤ 9 * ℓ + 4 → x.bet c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) (by omega) (by omega) hL hm hH
    have c1 : (3 * ℓ + 2 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 9 * ℓ + 4 := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 6) = 3 * ℓ + 5 / 6 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 7 / 2) n = 0 := by rw [hnq]; len_eval
    have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 6) = 0 := by rw [hnq]; len_eval
    have hlt : WB n (1 : ℚ) (yn n 1) c + 1 / 6 < WK n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l3, l4, l5]
      rcases le_or_gt c (9 * ℓ + 3) with h4 | h4
      · have c4 : (c : ℚ) ≤ 9 * ℓ + 3 := by exact_mod_cast h4
        have l6 : len (c : ℚ) n (9 * ℓ + 7 / 2) n = n - (9 * ℓ + 7 / 2) := by
          rw [hnq]; len_eval
        rw [l6]
        rcases le_or_gt c (6 * ℓ + 2) with h3 | h3
        · have c3 : (c : ℚ) ≤ 6 * ℓ + 2 := by exact_mod_cast h3
          have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 8 / 3) n = 0 := by rw [hnq]; len_eval
          have l2 : len (c : ℚ) n (6 * ℓ + 8 / 3) n = n - (6 * ℓ + 8 / 3) := by
            rw [hnq]; len_eval
          rw [l1, l2, hnq]; linarith
        · rcases le_or_gt c (6 * ℓ + 3) with h5 | h5
          · have c3 : (c : ℚ) = 6 * ℓ + 3 := by exact_mod_cast (show c = 6 * ℓ + 3 by omega)
            have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 8 / 3) n = 0 := by rw [hnq]; len_eval
            have l2 : len (c : ℚ) n (6 * ℓ + 8 / 3) n = n - c := by rw [hnq]; len_eval
            rw [l1, l2, hnq]; linarith
          · have c3 : (6 * ℓ + 4 : ℚ) ≤ c := by exact_mod_cast h5
            have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 8 / 3) n = c - 1 - (6 * ℓ + 8 / 3) := by
              rw [hnq]; len_eval
            have l2 : len (c : ℚ) n (6 * ℓ + 8 / 3) n = n - c := by rw [hnq]; len_eval
            rw [l1, l2, hnq]; linarith
      · have c4 : (c : ℚ) = 9 * ℓ + 4 := by exact_mod_cast (show c = 9 * ℓ + 4 by omega)
        have l6 : len (c : ℚ) n (9 * ℓ + 7 / 2) n = n - c := by rw [hnq]; len_eval
        have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 8 / 3) n = c - 1 - (6 * ℓ + 8 / 3) := by
          rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (6 * ℓ + 8 / 3) n = n - c := by rw [hnq]; len_eval
        rw [l6, l1, l2, hnq]; linarith
    exact zero_of_loss (hp c (mem c (by omega) (by omega))).1
      (bet_term hx (yn n 1) (mem c (by omega) (by omega))) (Lle c (by omega) (by omega)) hlt
      ((le_max_left _ _).trans (le_max_right _ _))
  have zF : ∀ c, 9 * ℓ + 4 ≤ c → c ≤ n → x.fold c = 0 := by
    intro c h1 h2
    obtain ⟨-, eK, eF⟩ := W_yn (c := c) (by omega) h2 hL hm hH
    have c1 : (9 * ℓ + 4 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ n := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 6) = 3 * ℓ + 5 / 6 := by len_eval
    have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 6) = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (9 * ℓ + 7 / 2) n = n - c := by rw [hnq] at c2 ⊢; len_eval
    have hlt : WF n (1 : ℚ) (yn n 1) c + 1 / 6 < WK n (1 : ℚ) (yn n 1) c := by
      rw [eK, eF, l3, l5, l6]
      rcases le_or_gt c (9 * ℓ + 4) with h3 | h3
      · have c3 : (c : ℚ) = 9 * ℓ + 4 := by exact_mod_cast (show c = 9 * ℓ + 4 by omega)
        have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 7 / 2) n = 0 := by rw [hnq]; len_eval
        rw [l4, hnq]; linarith
      · have c3 : (9 * ℓ + 5 : ℚ) ≤ c := by exact_mod_cast h3
        have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 7 / 2) n = c - 1 - (9 * ℓ + 7 / 2) := by
          rw [hnq] at c2 ⊢; len_eval
        rw [l4, hnq]; linarith
    exact zero_of_loss (hp c (mem c (by omega) h2)).2.2
      (fold_term hx (yn n 1) (mem c (by omega) h2)) (Lle c (by omega) h2) hlt
      ((le_max_left _ _).trans (le_max_right _ _))
  -- the second player's betting probabilities at the cards `3ℓ+1` and `9ℓ+4`
  have yb1 : (yn n (1 : ℚ)).bet (3 * ℓ + 1) = 5 / 6 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (ℓ : ℚ) + 1 - 1) (3 * ℓ + 1) 0 (3 * ℓ + 5 / 6) = 5 / 6 := by len_eval
    have e2 : len (3 * (ℓ : ℚ) + 1 - 1) (3 * ℓ + 1) (9 * ℓ + 7 / 2) n = 0 := by
      rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb2 : (yn n (1 : ℚ)).bet (9 * ℓ + 4) = 1 / 2 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (9 * (ℓ : ℚ) + 4 - 1) (9 * ℓ + 4) 0 (3 * ℓ + 5 / 6) = 0 := by len_eval
    have e2 : len (9 * (ℓ : ℚ) + 4 - 1) (9 * ℓ + 4) (9 * ℓ + 7 / 2) n = 1 / 2 := by
      rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  -- the first player's counts
  have pK : ∀ c, 0 < c → c ≤ n → x.call c = 0 ∨ x.call c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.1
  have pF : ∀ c, 0 < c → c ≤ n → x.fold c = 0 ∨ x.fold c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.2
  obtain ⟨kM, hkM⟩ := S_nat (f := x.call) (a := 3 * ℓ + 1) (b := 9 * ℓ + 3)
    fun c h1 h2 => pK c (by omega) (by omega)
  obtain ⟨fM, hfM⟩ := S_nat (f := x.fold) (a := 3 * ℓ + 1) (b := 9 * ℓ + 3)
    fun c h1 h2 => pF c (by omega) (by omega)
  obtain ⟨kH, hkH⟩ := S_nat (f := x.call) (a := 9 * ℓ + 4) (b := n)
    fun c h1 h2 => pK c (by omega) h2
  have cM : (kM : ℚ) + fM = 6 * ℓ + 2 := by
    rw [← hkM, ← hfM, S_pair fun c h1 h2 => ?_]
    · rw [show 9 * ℓ + 3 - (3 * ℓ + 1) = 6 * ℓ + 2 by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx c (mem c (by omega) (by omega))
      rw [zB c (by omega) (by omega)] at g4; linarith
  have kT : x.call (9 * ℓ + 4) = 1 := by
    obtain ⟨-, -, -, g4⟩ := hx (9 * ℓ + 4) (mem _ (by omega) (by omega))
    rw [zB _ (by omega) le_rfl, zF _ le_rfl (by omega)] at g4; linarith
  -- `w` at the two cards
  have W1 : ww n 1 x (9 * ℓ + 4) = (kH : ℚ) - kM := by
    unfold ww
    rw [lo_S (show 9 * ℓ + 4 = 9 * ℓ + 3 + 1 by omega)]
    change 1 * (S x.call (9 * ℓ + 4) n - S x.call 0 (9 * ℓ + 3)) - 2 * S x.fold (9 * ℓ + 4) n = _
    rw [S_split x.call (show 0 ≤ 3 * ℓ + 1 by omega) (show 3 * ℓ + 1 ≤ 9 * ℓ + 3 by omega),
      S_zero (f := x.call) (a := 0) (b := 3 * ℓ + 1) fun c h1 h2 => zK c h1 h2,
      S_zero (f := x.fold) (a := 9 * ℓ + 4) (b := n) fun c h1 h2 => zF c (by omega) h2,
      hkM, hkH]
    ring
  have W2 : ww n 1 x (3 * ℓ + 1) = (kM : ℚ) + 1 + kH - 2 * fM := by
    unfold ww
    rw [lo_S (show 3 * ℓ + 1 = 3 * ℓ + 1 by omega)]
    change 1 * (S x.call (3 * ℓ + 1) n - S x.call 0 (3 * ℓ)) - 2 * S x.fold (3 * ℓ + 1) n = _
    rw [S_zero (f := x.call) (a := 0) (b := 3 * ℓ) fun c h1 h2 => zK c h1 (by omega),
      S_split x.call (show 3 * ℓ + 1 ≤ 9 * ℓ + 3 by omega) (show 9 * ℓ + 3 ≤ n by omega),
      S_split x.call (show 9 * ℓ + 3 ≤ 9 * ℓ + 4 by omega) (show 9 * ℓ + 4 ≤ n by omega),
      S_one, S_split x.fold (show 3 * ℓ + 1 ≤ 9 * ℓ + 3 by omega) (show 9 * ℓ + 3 ≤ n by omega),
      S_zero (f := x.fold) (a := 9 * ℓ + 3) (b := n) fun c h1 h2 => zF c (by omega) h2,
      kT, hkM, hkH, hfM]
    ring
  -- `R(x) ≤ 1/6` at the two cards
  have R2 := Rcard_two x hyo.1 (mem (9 * ℓ + 4) (by omega) (by omega))
    (mem (3 * ℓ + 1) (by omega) (by omega)) (by omega)
  have T1 := Rcard_w x hyo.1 (mem (9 * ℓ + 4) (by omega) (by omega)) yb2
  have T2 := Rcard_w x hyo.1 (mem (3 * ℓ + 1) (by omega) (by omega)) yb1
  rw [W1] at T1
  rw [W2] at T2
  have a1 := le_max_left (0 : ℚ) ((kH : ℚ) - kM)
  have a2 := le_max_right (0 : ℚ) ((kH : ℚ) - kM)
  have a3 := le_max_left (0 : ℚ) (-((kH : ℚ) - kM))
  have a4 := le_max_right (0 : ℚ) (-((kH : ℚ) - kM))
  have b1 := le_max_left (0 : ℚ) ((kM : ℚ) + 1 + kH - 2 * fM)
  have b2 := le_max_right (0 : ℚ) ((kM : ℚ) + 1 + kH - 2 * fM)
  have b3 := le_max_left (0 : ℚ) (-((kM : ℚ) + 1 + kH - 2 * fM))
  have b4 := le_max_right (0 : ℚ) (-((kM : ℚ) + 1 + kH - 2 * fM))
  have I1 := int_of_le (a := 3 * (kH - kM) + 5 * (kM + 1 + kH - 2 * fM)) (b := 1)
    (by push_cast; linarith)
  have I2 := int_of_le (a := -3 * (kH - kM) + 5 * (kM + 1 + kH - 2 * fM)) (b := 1)
    (by push_cast; linarith)
  have I3 := int_of_le (a := 3 * (kH - kM) - (kM + 1 + kH - 2 * fM)) (b := 1)
    (by push_cast; linarith)
  have I4 := int_of_le (a := -3 * (kH - kM) - (kM + 1 + kH - 2 * fM)) (b := 1)
    (by push_cast; linarith)
  have I5 := int_of_le (a := kM + fM) (b := 6 * ℓ + 2) (by push_cast; linarith)
  have I6 := int_of_le (a := 6 * ℓ + 2) (b := kM + fM) (by push_cast; linarith)
  omega

/-! ### `n ≡ 16 (mod 18)` -/

set_option maxHeartbeats 4000000 in
/-- For `n ≡ 16 (mod 18)` no pure strategy of the first player guarantees `⌊N(n)⌋`. -/
theorem no_floor16 {n : ℕ} (h : n % 18 = 16) {x : First ℚ} (hx : IsFirst n x) (hp : IsPure1 n x)
    (hg : N1 n - 1 / 2 ≤ guar n x) : False := by
  obtain ⟨ℓ, hn'⟩ : ∃ ℓ : ℕ, n = 18 * ℓ + 16 := ⟨n / 18, by omega⟩
  have hnq : (n : ℚ) = 18 * ℓ + 16 := by rw [hn']; push_cast; ring
  have hl0 : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg _
  have hL : (n : ℚ) - lam n 1 = 6 * ℓ + 6 := by unfold lam; rw [hnq]; ring
  have hm : mu n (1 : ℚ) = 3 * ℓ + 5 / 2 := by unfold mu; rw [hnq]; ring
  have hH : (n : ℚ) - nu n 1 = 9 * ℓ + 17 / 2 := by unfold nu; rw [hnq]; ring
  have hyo := yn_opt (show 3 ≤ n by omega)
  have hLR := lemma_near (show 3 ≤ n by omega) hyo hg
  have hL0 := Lx_nonneg hx (yn n 1)
  have hR0 := Rx_nonneg x hyo.1
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have Lle : ∀ c, 1 ≤ c → c ≤ n → Lcard n (yn n 1) x c ≤ 1 / 2 := fun c h1 h2 => by
    have := Lcard_le hx (yn n 1) (mem c h1 h2); linarith
  -- the first player's best actions against `y_n`, with margins above `1/2`
  have zK : ∀ c, 1 ≤ c → c ≤ 3 * ℓ + 3 → x.call c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) h1 (by omega) hL hm hH
    have c1 : (1 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 3 * ℓ + 3 := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 6) n = 0 := by rw [hnq]; len_eval
    have l2 : len (c : ℚ) n (6 * ℓ + 6) n = n - (6 * ℓ + 6) := by rw [hnq]; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 2) = c - 1 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 17 / 2) n = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (9 * ℓ + 17 / 2) n = n - (9 * ℓ + 17 / 2) := by rw [hnq]; len_eval
    have hlt : WK n (1 : ℚ) (yn n 1) c + 1 / 2 < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l1, l2, l3, l4, l6]
      rcases le_or_gt c (3 * ℓ + 2) with h3 | h3
      · have c3 : (c : ℚ) ≤ 3 * ℓ + 2 := by exact_mod_cast h3
        have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 2) = 3 * ℓ + 5 / 2 - c := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
      · have c3 : (c : ℚ) = 3 * ℓ + 3 := by exact_mod_cast (show c = 3 * ℓ + 3 by omega)
        have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 2) = 0 := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
    exact zero_of_loss (hp c (mem c h1 (by omega))).2.1
      (call_term hx (yn n 1) (mem c h1 (by omega))) (Lle c h1 (by omega)) hlt (le_max_left _ _)
  have zB : ∀ c, 3 * ℓ + 4 ≤ c → c ≤ 9 * ℓ + 8 → x.bet c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) (by omega) (by omega) hL hm hH
    have c1 : (3 * ℓ + 4 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 9 * ℓ + 8 := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 2) = 3 * ℓ + 5 / 2 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 17 / 2) n = 0 := by rw [hnq]; len_eval
    have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 2) = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (9 * ℓ + 17 / 2) n = n - (9 * ℓ + 17 / 2) := by rw [hnq]; len_eval
    have hlt : WB n (1 : ℚ) (yn n 1) c + 1 / 2 < WK n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l3, l4, l5, l6]
      rcases le_or_gt c (6 * ℓ + 6) with h3 | h3
      · have c3 : (c : ℚ) ≤ 6 * ℓ + 6 := by exact_mod_cast h3
        have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 6) n = 0 := by rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (6 * ℓ + 6) n = n - (6 * ℓ + 6) := by rw [hnq]; len_eval
        rw [l1, l2, hnq]; linarith
      · have c3 : (6 * ℓ + 7 : ℚ) ≤ c := by exact_mod_cast h3
        have l1 : len 0 ((c : ℚ) - 1) (6 * ℓ + 6) n = c - 1 - (6 * ℓ + 6) := by
          rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (6 * ℓ + 6) n = n - c := by rw [hnq]; len_eval
        rw [l1, l2, hnq]; linarith
    exact zero_of_loss (hp c (mem c (by omega) (by omega))).1
      (bet_term hx (yn n 1) (mem c (by omega) (by omega))) (Lle c (by omega) (by omega)) hlt
      ((le_max_left _ _).trans (le_max_right _ _))
  have zF : ∀ c, 9 * ℓ + 10 ≤ c → c ≤ n → x.fold c = 0 := by
    intro c h1 h2
    obtain ⟨-, eK, eF⟩ := W_yn (c := c) (by omega) h2 hL hm hH
    have c1 : (9 * ℓ + 10 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ n := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 (3 * ℓ + 5 / 2) = 3 * ℓ + 5 / 2 := by len_eval
    have l5 : len (c : ℚ) n 0 (3 * ℓ + 5 / 2) = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (9 * ℓ + 17 / 2) n = n - c := by rw [hnq] at c2 ⊢; len_eval
    have l4 : len 0 ((c : ℚ) - 1) (9 * ℓ + 17 / 2) n = c - 1 - (9 * ℓ + 17 / 2) := by
      rw [hnq] at c2 ⊢; len_eval
    have hlt : WF n (1 : ℚ) (yn n 1) c + 1 / 2 < WK n (1 : ℚ) (yn n 1) c := by
      rw [eK, eF, l3, l5, l6, l4, hnq]; linarith
    exact zero_of_loss (hp c (mem c (by omega) h2)).2.2
      (fold_term hx (yn n 1) (mem c (by omega) h2)) (Lle c (by omega) h2) hlt
      ((le_max_left _ _).trans (le_max_right _ _))
  -- the loss at the card `T = 9ℓ + 9`: betting and checking and folding each lose `1/2`
  have hT : 9 * ℓ + 9 ∈ Icc 1 n := mem _ (by omega) (by omega)
  have LT : Lcard n (yn n 1) x (9 * ℓ + 9) =
      (x.bet (9 * ℓ + 9) + x.fold (9 * ℓ + 9)) / 2 := by
    obtain ⟨eB, eK, eF⟩ := W_yn (c := 9 * ℓ + 9) (by omega) (by omega) hL hm hH
    push_cast at eB eK eF
    have l1 : len 0 (9 * (ℓ : ℚ) + 9 - 1) (6 * ℓ + 6) n = 3 * ℓ + 2 := by rw [hnq]; len_eval
    have l2 : len (9 * (ℓ : ℚ) + 9) n (6 * ℓ + 6) n = n - (9 * ℓ + 9) := by rw [hnq]; len_eval
    have l3 : len 0 (9 * (ℓ : ℚ) + 9 - 1) 0 (3 * ℓ + 5 / 2) = 3 * ℓ + 5 / 2 := by len_eval
    have l4 : len 0 (9 * (ℓ : ℚ) + 9 - 1) (9 * ℓ + 17 / 2) n = 0 := by rw [hnq]; len_eval
    have l5 : len (9 * (ℓ : ℚ) + 9) n 0 (3 * ℓ + 5 / 2) = 0 := by rw [hnq]; len_eval
    have l6 : len (9 * (ℓ : ℚ) + 9) n (9 * ℓ + 17 / 2) n = n - (9 * ℓ + 9) := by
      rw [hnq]; len_eval
    rw [l1, l2] at eB
    rw [l3, l4, l5, l6] at eK
    rw [l3, l4] at eF
    have k1 : WB n (1 : ℚ) (yn n 1) (9 * ℓ + 9) = WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9) - 1 / 2 := by
      rw [eB, eK, hnq]; ring
    have k2 : WF n (1 : ℚ) (yn n 1) (9 * ℓ + 9) = WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9) - 1 / 2 := by
      rw [eF, eK, hnq]; ring
    have k3 : Mx n (1 : ℚ) (yn n 1) (9 * ℓ + 9) = WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9) := by
      unfold Mx; rw [k1, k2]
      have w0 : WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9) - 1 / 2 ≤ WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9) := by
        linarith
      rw [max_eq_left w0, max_eq_right w0]
    obtain ⟨-, -, -, g4⟩ := hx _ hT
    unfold Lcard
    rw [k1, k2, k3]
    linear_combination (-WK n (1 : ℚ) (yn n 1) (9 * ℓ + 9)) * g4
  -- the second player's probabilities at four cards
  have yc1 : (yn n (1 : ℚ)).call (6 * ℓ + 6) = 0 := by
    rw [(yn_at hL hm hH).1]; push_cast
    rw [hnq]; len_eval
  have yc2 : (yn n (1 : ℚ)).call (6 * ℓ + 7) = 1 := by
    rw [(yn_at hL hm hH).1]; push_cast
    rw [hnq]; len_eval
  have yb1 : (yn n (1 : ℚ)).bet (3 * ℓ + 3) = 1 / 2 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (ℓ : ℚ) + 3 - 1) (3 * ℓ + 3) 0 (3 * ℓ + 5 / 2) = 1 / 2 := by len_eval
    have e2 : len (3 * (ℓ : ℚ) + 3 - 1) (3 * ℓ + 3) (9 * ℓ + 17 / 2) n = 0 := by
      rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb2 : (yn n (1 : ℚ)).bet (9 * ℓ + 9) = 1 / 2 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (9 * (ℓ : ℚ) + 9 - 1) (9 * ℓ + 9) 0 (3 * ℓ + 5 / 2) = 0 := by len_eval
    have e2 : len (9 * (ℓ : ℚ) + 9 - 1) (9 * ℓ + 9) (9 * ℓ + 17 / 2) n = 1 / 2 := by
      rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  -- the first player's counts
  have pB : ∀ c, 0 < c → c ≤ n → x.bet c = 0 ∨ x.bet c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).1
  have pK : ∀ c, 0 < c → c ≤ n → x.call c = 0 ∨ x.call c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.1
  have pF : ∀ c, 0 < c → c ≤ n → x.fold c = 0 ∨ x.fold c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.2
  obtain ⟨bL, hbL⟩ := S_nat (f := x.bet) (a := 0) (b := 3 * ℓ + 3)
    fun c h1 h2 => pB c h1 (by omega)
  obtain ⟨kM, hkM⟩ := S_nat (f := x.call) (a := 3 * ℓ + 3) (b := 9 * ℓ + 8)
    fun c h1 h2 => pK c (by omega) (by omega)
  obtain ⟨fM, hfM⟩ := S_nat (f := x.fold) (a := 3 * ℓ + 3) (b := 9 * ℓ + 8)
    fun c h1 h2 => pF c (by omega) (by omega)
  obtain ⟨bH, hbH⟩ := S_nat (f := x.bet) (a := 9 * ℓ + 9) (b := n)
    fun c h1 h2 => pB c (by omega) h2
  obtain ⟨kH, hkH⟩ := S_nat (f := x.call) (a := 9 * ℓ + 9) (b := n)
    fun c h1 h2 => pK c (by omega) h2
  obtain ⟨eB, heB, heB'⟩ := nat_of_01 (pB (9 * ℓ + 9) (by omega) (by omega))
  obtain ⟨eC, heC, heC'⟩ := nat_of_01 (pK (9 * ℓ + 9) (by omega) (by omega))
  obtain ⟨eF, heF, heF'⟩ := nat_of_01 (pF (9 * ℓ + 9) (by omega) (by omega))
  have cT : (eB : ℚ) + eC + eF = 1 := by
    obtain ⟨-, -, -, g4⟩ := hx _ hT
    rw [← heB, ← heC, ← heF]; exact g4
  have cM : (kM : ℚ) + fM = 6 * ℓ + 5 := by
    rw [← hkM, ← hfM, S_pair fun c h1 h2 => ?_]
    · rw [show 9 * ℓ + 8 - (3 * ℓ + 3) = 6 * ℓ + 5 by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx c (mem c (by omega) (by omega))
      rw [zB c (by omega) (by omega)] at g4; linarith
  have cH : (bH : ℚ) + kH = 9 * ℓ + 7 := by
    rw [← hbH, ← hkH, S_pair fun c h1 h2 => ?_]
    · rw [show n - (9 * ℓ + 9) = 9 * ℓ + 7 by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx c (mem c (by omega) h2)
      rw [zF c (by omega) h2] at g4; linarith
  -- `z` and `w` at the four cards
  have Z1 : zz n 1 x (6 * ℓ + 6) = (bH : ℚ) + eB - 3 * bL := by
    unfold zz
    rw [lo_S (show 6 * ℓ + 6 = 6 * ℓ + 5 + 1 by omega)]
    change 1 * S x.bet (6 * ℓ + 6) n - (2 + 1) * S x.bet 0 (6 * ℓ + 5) = _
    rw [S_split x.bet (show 6 * ℓ + 6 ≤ 9 * ℓ + 8 by omega) (show 9 * ℓ + 8 ≤ n by omega),
      S_zero (f := x.bet) (a := 6 * ℓ + 6) (b := 9 * ℓ + 8) fun c h1 h2 => zB c (by omega) h2,
      S_split x.bet (show 9 * ℓ + 8 ≤ 9 * ℓ + 9 by omega) (show 9 * ℓ + 9 ≤ n by omega), S_one,
      S_split x.bet (show 0 ≤ 3 * ℓ + 3 by omega) (show 3 * ℓ + 3 ≤ 6 * ℓ + 5 by omega),
      S_zero (f := x.bet) (a := 3 * ℓ + 3) (b := 6 * ℓ + 5) fun c h1 h2 => zB c (by omega)
        (by omega), hbL, hbH, heB]
    ring
  have Z2 : zz n 1 x (6 * ℓ + 7) = (bH : ℚ) + eB - 3 * bL := by
    unfold zz
    rw [lo_S (show 6 * ℓ + 7 = 6 * ℓ + 6 + 1 by omega)]
    change 1 * S x.bet (6 * ℓ + 7) n - (2 + 1) * S x.bet 0 (6 * ℓ + 6) = _
    rw [S_split x.bet (show 6 * ℓ + 7 ≤ 9 * ℓ + 8 by omega) (show 9 * ℓ + 8 ≤ n by omega),
      S_zero (f := x.bet) (a := 6 * ℓ + 7) (b := 9 * ℓ + 8) fun c h1 h2 => zB c (by omega) h2,
      S_split x.bet (show 9 * ℓ + 8 ≤ 9 * ℓ + 9 by omega) (show 9 * ℓ + 9 ≤ n by omega), S_one,
      S_split x.bet (show 0 ≤ 3 * ℓ + 3 by omega) (show 3 * ℓ + 3 ≤ 6 * ℓ + 6 by omega),
      S_zero (f := x.bet) (a := 3 * ℓ + 3) (b := 6 * ℓ + 6) fun c h1 h2 => zB c (by omega)
        (by omega), hbL, hbH, heB]
    ring
  have W1 : ww n 1 x (9 * ℓ + 9) = (kH : ℚ) - kM := by
    unfold ww
    rw [lo_S (show 9 * ℓ + 9 = 9 * ℓ + 8 + 1 by omega)]
    change 1 * (S x.call (9 * ℓ + 9) n - S x.call 0 (9 * ℓ + 8)) - 2 * S x.fold (9 * ℓ + 9) n = _
    rw [S_split x.call (show 0 ≤ 3 * ℓ + 3 by omega) (show 3 * ℓ + 3 ≤ 9 * ℓ + 8 by omega),
      S_zero (f := x.call) (a := 0) (b := 3 * ℓ + 3) fun c h1 h2 => zK c h1 h2,
      S_zero (f := x.fold) (a := 9 * ℓ + 9) (b := n) fun c h1 h2 => zF c (by omega) h2,
      hkM, hkH]
    ring
  have W2 : ww n 1 x (3 * ℓ + 3) = (kM : ℚ) + eC + kH - 2 * (fM + eF) := by
    unfold ww
    rw [lo_S (show 3 * ℓ + 3 = 3 * ℓ + 2 + 1 by omega)]
    change 1 * (S x.call (3 * ℓ + 3) n - S x.call 0 (3 * ℓ + 2)) - 2 * S x.fold (3 * ℓ + 3) n = _
    rw [S_zero (f := x.call) (a := 0) (b := 3 * ℓ + 2) fun c h1 h2 => zK c h1 (by omega),
      S_split x.call (show 3 * ℓ + 3 ≤ 9 * ℓ + 8 by omega) (show 9 * ℓ + 8 ≤ n by omega),
      S_split x.call (show 9 * ℓ + 8 ≤ 9 * ℓ + 9 by omega) (show 9 * ℓ + 9 ≤ n by omega),
      S_one, S_split x.fold (show 3 * ℓ + 3 ≤ 9 * ℓ + 8 by omega) (show 9 * ℓ + 8 ≤ n by omega),
      S_split x.fold (show 9 * ℓ + 8 ≤ 9 * ℓ + 9 by omega) (show 9 * ℓ + 9 ≤ n by omega),
      S_one, S_zero (f := x.fold) (a := 9 * ℓ + 9) (b := n) fun c h1 h2 => zF c (by omega) h2,
      hkM, hkH, hfM, heC, heF]
    ring
  -- `L(x) + R(x) ≤ 1/2`, restricted to these cards
  have LTle := Lcard_le hx (yn n 1) hT
  rw [LT, heB, heF] at LTle
  have R4 := Rcard_four x hyo.1 (mem (6 * ℓ + 6) (by omega) (by omega))
    (mem (6 * ℓ + 7) (by omega) (by omega)) (mem (3 * ℓ + 3) (by omega) (by omega)) hT
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have T1 := Rcard_z x hyo.1 (mem (6 * ℓ + 6) (by omega) (by omega)) yc1
  have T2 := Rcard_z x hyo.1 (mem (6 * ℓ + 7) (by omega) (by omega)) yc2
  have T3 := Rcard_w x hyo.1 (mem (3 * ℓ + 3) (by omega) (by omega)) yb1
  have T4 := Rcard_w x hyo.1 hT yb2
  rw [Z1] at T1; rw [Z2] at T2; rw [W2] at T3; rw [W1] at T4
  set Z : ℚ := (bH : ℚ) + eB - 3 * bL with hZ
  set A : ℚ := (kM : ℚ) + eC + kH - 2 * (fM + eF) with hA
  set B : ℚ := (kH : ℚ) - kM with hB
  have z1 := le_max_left (0 : ℚ) Z
  have z2 := le_max_right (0 : ℚ) Z
  have z3 := le_max_left (0 : ℚ) (-Z)
  have z4 := le_max_right (0 : ℚ) (-Z)
  have a1 := le_max_left (0 : ℚ) A
  have a2 := le_max_right (0 : ℚ) A
  have a3 := le_max_left (0 : ℚ) (-A)
  have a4 := le_max_right (0 : ℚ) (-A)
  have b1 := le_max_left (0 : ℚ) B
  have b2 := le_max_right (0 : ℚ) B
  have b3 := le_max_left (0 : ℚ) (-B)
  have b4 := le_max_right (0 : ℚ) (-B)
  have heB0 : (0 : ℚ) ≤ eB := Nat.cast_nonneg _
  have heF0 : (0 : ℚ) ≤ eF := Nat.cast_nonneg _
  have I1 := int_of_le (a := 2 * (bH + eB - 3 * bL)) (b := 1) (by push_cast; linarith)
  have I2 := int_of_le (a := -2 * (bH + eB - 3 * bL)) (b := 1) (by push_cast; linarith)
  have I3 := int_of_le (a := eB + eF + (kM + eC + kH - 2 * (fM + eF)) + (kH - kM)) (b := 1)
    (by push_cast; linarith)
  have I4 := int_of_le (a := eB + eF + (kM + eC + kH - 2 * (fM + eF)) - (kH - kM)) (b := 1)
    (by push_cast; linarith)
  have I5 := int_of_le (a := eB + eF - (kM + eC + kH - 2 * (fM + eF)) + (kH - kM)) (b := 1)
    (by push_cast; linarith)
  have I6 := int_of_le (a := eB + eF - (kM + eC + kH - 2 * (fM + eF)) - (kH - kM)) (b := 1)
    (by push_cast; linarith)
  have I7 := int_of_le (a := kM + fM) (b := 6 * ℓ + 5) (by push_cast; linarith)
  have I8 := int_of_le (a := 6 * ℓ + 5) (b := kM + fM) (by push_cast; linarith)
  have I9 := int_of_le (a := bH + kH) (b := 9 * ℓ + 7) (by push_cast; linarith)
  have I10 := int_of_le (a := 9 * ℓ + 7) (b := bH + kH) (by push_cast; linarith)
  have I11 := int_of_le (a := eB + eC + eF) (b := 1) (by push_cast; linarith)
  have I12 := int_of_le (a := 1) (b := eB + eC + eF) (by push_cast; linarith)
  have hBc : (kH : ℤ) = kM ∨ (kH : ℤ) = kM + 1 ∨ (kM : ℤ) = kH + 1 := by omega
  interval_cases eB <;> interval_cases eF <;> rcases hBc with hB' | hB' | hB' <;> omega

end KNGaps.KuhnWorth1Upper
