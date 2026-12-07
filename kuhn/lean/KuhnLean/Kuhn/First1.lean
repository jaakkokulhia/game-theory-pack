import KuhnLean.Kuhn.Second1

/-!
# Kuhn poker with the bet 1: Theorem 5 (the first player without randomisation), Corollary 2

* `blk n p σ θ`: the pure strategy that bets with cards `1, …, p`, checks and folds with
  `p+1, …, σ`, checks and calls with `σ+1, …, θ` and bets with `θ+1, …, n`.
* `theorem5_blocks`: for `n = 18ℓ + r` with `r = 1, 11, 13` (`n ≥ 3`), the block strategy with
  `(p, q, s, t) = (2ℓ, 4ℓ+1, 6ℓ, 6ℓ)`, `(2ℓ+1, 4ℓ+3, 6ℓ+4, 6ℓ+3)` or `(2ℓ+1, 4ℓ+4, 6ℓ+5, 6ℓ+3)`
  is optimal. The proof checks directly that it and `y_n` are best replies to each other; it does
  not use the strategy `x̂_n` of the paper or its computer-assisted optimality.
* `theorem5`: the first player has an optimal strategy without randomisation if and only if
  `n ≡ 1, 11` or `13 (mod 18)`.
* `corollary2`: the game has an equilibrium in pure strategies if and only if `n ≡ 1` or
  `13 (mod 18)`.
-/

namespace Kuhn

open Finset

/-- The pure strategy with blocks: bet with `1..p`, check and fold with `p+1..σ`, check and call
with `σ+1..θ`, bet with `θ+1..n`. -/
def blk (n p σ θ : ℕ) : First ℚ := ⟨fun c => ind 0 p c + ind θ n c, ind σ θ, ind p σ⟩

lemma blk_isFirst {n p σ θ : ℕ} (h1 : p ≤ σ) (h2 : σ ≤ θ) : IsFirst n (blk n p σ θ) := by
  intro c hc
  rw [mem_Icc] at hc
  simp only [blk, ind]
  split_ifs <;> first | (exfalso; omega) | (refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)

lemma blk_pure {n p σ θ : ℕ} (h1 : p ≤ σ) (h2 : σ ≤ θ) : IsPure1 n (blk n p σ θ) := by
  intro c _
  refine ⟨?_, ind_01 _ _ _, ind_01 _ _ _⟩
  simp only [blk, ind]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma zz_blk (n p σ θ d : ℕ) : zz n (1 : ℚ) (blk n p σ θ) d =
    ((((min n p - max d 0 : ℕ) : ℚ) + ((min n n - max d θ : ℕ) : ℚ)) -
      3 * (((min d (p + 1) - max 1 (0 + 1) : ℕ) : ℚ) + ((min d (n + 1) - max 1 (θ + 1) : ℕ) : ℚ))) := by
  unfold zz
  change 1 * hi n (fun c => ind 0 p c + ind θ n c) d -
    (2 + 1) * lo (fun c => ind 0 p c + ind θ n c) d = _
  rw [hi_add, lo_add, hi_ind, hi_ind, lo_ind, lo_ind]
  ring

lemma ww_blk (n p σ θ d : ℕ) : ww n (1 : ℚ) (blk n p σ θ) d =
    (((min n θ - max d σ : ℕ) : ℚ) - ((min d (θ + 1) - max 1 (σ + 1) : ℕ) : ℚ)) -
      2 * ((min n σ - max d p : ℕ) : ℚ) := by
  unfold ww
  change 1 * (hi n (ind σ θ) d - lo (ind σ θ) d) - 2 * hi n (ind p σ) d = _
  rw [hi_ind, hi_ind, lo_ind]
  ring

lemma q3_le {A B C D : ℕ} (h : A + B ≤ 3 * (C + D)) : ((A : ℚ) + B) - 3 * ((C : ℚ) + D) ≤ 0 := by
  have : ((A + B : ℕ) : ℚ) ≤ ((3 * (C + D) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this; linarith

lemma q3_ge {A B C D : ℕ} (h : 3 * (C + D) ≤ A + B) : 0 ≤ ((A : ℚ) + B) - 3 * ((C : ℚ) + D) := by
  have : ((3 * (C + D) : ℕ) : ℚ) ≤ ((A + B : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this; linarith

lemma q2_le {A B C : ℕ} (h : A ≤ B + 2 * C) : ((A : ℚ) - B) - 2 * (C : ℚ) ≤ 0 := by
  have : ((A : ℕ) : ℚ) ≤ ((B + 2 * C : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this; linarith

lemma q2_ge {A B C : ℕ} (h : B + 2 * C ≤ A) : 0 ≤ ((A : ℚ) - B) - 2 * (C : ℚ) := by
  have : ((B + 2 * C : ℕ) : ℚ) ≤ ((A : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this; linarith

/-- When `y_n` is a best reply to a strategy `x`: the conditions in terms of the ends of her
blocks, `n - λ`, `μ` and `n - ν`. -/
lemma yn_reply {n : ℕ} {x : First ℚ} {Lc μ Hb : ℚ} (hL : (n : ℚ) - lam n 1 = Lc)
    (hm : mu n (1 : ℚ) = μ) (hH : (n : ℚ) - nu n 1 = Hb)
    (H : ∀ d ∈ Icc 1 n, (Lc < d → zz n 1 x d ≤ 0) ∧ ((d : ℚ) - 1 < Lc → 0 ≤ zz n 1 x d) ∧
      ((d : ℚ) - 1 < μ ∨ Hb < d → ww n 1 x d ≤ 0) ∧ (μ < d ∧ (d : ℚ) - 1 < Hb → 0 ≤ ww n 1 x d)) :
    ∀ d ∈ Icc 1 n, (0 < (yn n (1 : ℚ)).call d → zz n 1 x d ≤ 0) ∧
      ((yn n (1 : ℚ)).call d < 1 → 0 ≤ zz n 1 x d) ∧
      (0 < (yn n (1 : ℚ)).bet d → ww n 1 x d ≤ 0) ∧ ((yn n (1 : ℚ)).bet d < 1 → 0 ≤ ww n 1 x d) := by
  intro d hd
  obtain ⟨h1, h2, h3, h4⟩ := H d hd
  have d1 : (1 : ℚ) ≤ d := by exact_mod_cast (mem_Icc.1 hd).1
  have dn : (d : ℚ) ≤ n := by exact_mod_cast (mem_Icc.1 hd).2
  have ec : (yn n (1 : ℚ)).call d = ov Lc n d := by
    change ov ((n : ℚ) - lam n 1) n d = _; rw [hL]
  have eb : (yn n (1 : ℚ)).bet d = ov 0 μ d + ov Hb n d := by
    change ov 0 (mu n 1) d + ov ((n : ℚ) - nu n 1) n d = _; rw [hm, hH]
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_⟩
  · rw [ec] at h; exact (ov_pos h).1
  · rw [ec] at h
    rcases ov_lt_one h with h' | h'
    · exact h'
    · linarith
  · rw [eb] at h
    rcases lt_or_ge 0 (ov 0 μ d) with h' | h'
    · exact Or.inl (ov_pos h').2
    · have : 0 < ov Hb n d := by linarith
      exact Or.inr (ov_pos this).1
  · rw [eb] at h
    have a1 : ov 0 μ d < 1 := by linarith [ov_nonneg Hb (n : ℚ) d]
    have a2 : ov Hb n d < 1 := by linarith [ov_nonneg 0 μ d]
    refine ⟨?_, ?_⟩
    · rcases ov_lt_one a1 with h' | h'
      · linarith
      · exact h'
    · rcases ov_lt_one a2 with h' | h'
      · exact h'
      · linarith

lemma n0_le {n : ℕ} (hn : 7 ≤ n) : n0 (1 : ℚ) ≤ n := by
  have : (7 : ℚ) ≤ n := by exact_mod_cast hn
  unfold n0
  rw [max_le_iff]
  constructor <;> norm_num <;> linarith

/-- A block strategy whose blocks fit those of `y_n` is a best reply to `y_n` (Lemma 2). -/
lemma blk_reply {n p σ θ X Y : ℕ} (h7 : 7 ≤ n) (hX : ⌊mu n (1 : ℚ)⌋₊ = X)
    (hY : ⌊nu n (1 : ℚ)⌋₊ = Y) (hb : ∀ c, c ≤ n → (c ≤ p ∨ θ < c) → c ≤ X + 1 ∨ n < c + Y)
    (hk : ∀ c, σ < c → c ≤ θ → X + 2 ≤ c) (hf : ∀ c, p < c → c ≤ σ → c + Y < n) :
    ∀ c ∈ Icc 1 n, (0 < (blk n p σ θ).bet c → Mx n (1 : ℚ) (yn n 1) c ≤ WB n (1 : ℚ) (yn n 1) c) ∧
      (0 < (blk n p σ θ).call c → Mx n (1 : ℚ) (yn n 1) c ≤ WK n (1 : ℚ) (yn n 1) c) ∧
      (0 < (blk n p σ θ).fold c → Mx n (1 : ℚ) (yn n 1) c ≤ WF n (1 : ℚ) (yn n 1) c) := by
  intro c hc
  have hyp := hyp_of_le (one_pos (α := ℚ)) (n0_le h7)
  have ey : yn n (1 : ℚ) = yS n (mu n 1) (nu n 1) (lam n 1) := by simp only [yn, yS]
  rw [ey]
  obtain ⟨k0, kB, kK, kF⟩ := his hyp hc
  rw [hX, hY] at k0 kB kK kF
  have hcn := (mem_Icc.1 hc).2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [k0, kB (hb c hcn ?_)]
    simp only [blk, ind] at h
    split_ifs at h with h1 h2 <;> first | omega | norm_num at h
  · rw [k0, kK ?_]
    simp only [blk, ind] at h
    split_ifs at h with h1 <;> first | exact hk c h1.1 h1.2 | norm_num at h
  · rw [k0, kF ?_]
    simp only [blk, ind] at h
    split_ifs at h with h1 <;> first | exact hf c h1.1 h1.2 | norm_num at h

/-- A pure strategy that is a best reply to `y_n`, and to which `y_n` is a best reply, is
optimal. -/
lemma opt_of_reply {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} (hx : IsFirst n x)
    (hxy : ∀ c ∈ Icc 1 n, (0 < x.bet c → Mx n (1 : ℚ) (yn n 1) c ≤ WB n (1 : ℚ) (yn n 1) c) ∧
      (0 < x.call c → Mx n (1 : ℚ) (yn n 1) c ≤ WK n (1 : ℚ) (yn n 1) c) ∧
      (0 < x.fold c → Mx n (1 : ℚ) (yn n 1) c ≤ WF n (1 : ℚ) (yn n 1) c))
    (hyx : ∀ d ∈ Icc 1 n, (0 < (yn n (1 : ℚ)).call d → zz n 1 x d ≤ 0) ∧
      ((yn n (1 : ℚ)).call d < 1 → 0 ≤ zz n 1 x d) ∧
      (0 < (yn n (1 : ℚ)).bet d → ww n 1 x d ≤ 0) ∧ ((yn n (1 : ℚ)).bet d < 1 → 0 ≤ ww n 1 x d)) :
    IsOpt1 n x := by
  obtain ⟨hyn, -, xo, hxo, hxo'⟩ := theorem4 (K := ℚ) hn
  obtain ⟨s1, s2⟩ := saddle hx hyn hxy hyx
  exact ⟨hx, fun y hy => ((hxo' _ hyn).trans (s1 xo hxo)).trans (s2 y hy)⟩

lemma lt_nat {a b : ℕ} (h : (a : ℚ) < b) : a < b := by exact_mod_cast h

/-- Theorem 5, the strategies: for `n = 18ℓ + 1`, `18ℓ + 11`, `18ℓ + 13` the block strategies
are optimal and do not randomise. -/
theorem theorem5_blocks {n : ℕ} (hn : 3 ≤ n) :
    (n % 18 = 1 → IsPure1 n (blk n (2 * (n / 18)) (6 * (n / 18) + 1) (12 * (n / 18) + 1)) ∧
      IsOpt1 n (blk n (2 * (n / 18)) (6 * (n / 18) + 1) (12 * (n / 18) + 1))) ∧
    (n % 18 = 11 → IsPure1 n (blk n (2 * (n / 18) + 1) (6 * (n / 18) + 4) (12 * (n / 18) + 8)) ∧
      IsOpt1 n (blk n (2 * (n / 18) + 1) (6 * (n / 18) + 4) (12 * (n / 18) + 8))) ∧
    (n % 18 = 13 → IsPure1 n (blk n (2 * (n / 18) + 1) (6 * (n / 18) + 5) (12 * (n / 18) + 10)) ∧
      IsOpt1 n (blk n (2 * (n / 18) + 1) (6 * (n / 18) + 5) (12 * (n / 18) + 10))) := by
  set ℓ := n / 18 with hℓ
  have hl : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hn' : n = 18 * ℓ + 1 := by omega
    have hnq : (n : ℚ) = 18 * ℓ + 1 := by rw [hn']; push_cast; ring
    have hX : ⌊mu n (1 : ℚ)⌋₊ = 3 * ℓ := by
      rw [Nat.floor_eq_iff (by unfold mu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold mu; rw [hnq]; push_cast; constructor <;> linarith
    have hY : ⌊nu n (1 : ℚ)⌋₊ = 9 * ℓ := by
      rw [Nat.floor_eq_iff (by unfold nu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold nu; rw [hnq]; push_cast; constructor <;> linarith
    refine ⟨blk_pure (by omega) (by omega), opt_of_reply hn (blk_isFirst (by omega) (by omega))
      (blk_reply (by omega) hX hY (fun c _ h => by omega) (fun c h1 h2 => by omega)
        (fun c h1 h2 => by omega)) (yn_reply (Lc := 6 * ℓ + 1) (μ := 3 * ℓ) (Hb := 9 * ℓ + 1)
        (by unfold lam; rw [hnq]; ring) (by unfold mu; rw [hnq]; ring)
        (by unfold nu; rw [hnq]; ring) fun d hd => ?_)⟩
    have hd' := mem_Icc.1 hd
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lt_nat (a := 6 * ℓ + 1) (b := d) (by push_cast; linarith)
      rw [zz_blk]; exact q3_le (by omega)
    · have := lt_nat (a := d) (b := 6 * ℓ + 2) (by push_cast; linarith)
      rw [zz_blk]; exact q3_ge (by omega)
    · rw [ww_blk]; refine q2_le ?_
      rcases h with h | h
      · have := lt_nat (a := d) (b := 3 * ℓ + 1) (by push_cast; linarith)
        omega
      · have := lt_nat (a := 9 * ℓ + 1) (b := d) (by push_cast; linarith)
        omega
    · have := lt_nat (a := 3 * ℓ) (b := d) (by push_cast; linarith [h.1])
      have := lt_nat (a := d) (b := 9 * ℓ + 2) (by push_cast; linarith [h.2])
      rw [ww_blk]; exact q2_ge (by omega)
  · have hn' : n = 18 * ℓ + 11 := by omega
    have hnq : (n : ℚ) = 18 * ℓ + 11 := by rw [hn']; push_cast; ring
    have hX : ⌊mu n (1 : ℚ)⌋₊ = 3 * ℓ + 1 := by
      rw [Nat.floor_eq_iff (by unfold mu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold mu; rw [hnq]; push_cast; constructor <;> linarith
    have hY : ⌊nu n (1 : ℚ)⌋₊ = 9 * ℓ + 5 := by
      rw [Nat.floor_eq_iff (by unfold nu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold nu; rw [hnq]; push_cast; constructor <;> linarith
    refine ⟨blk_pure (by omega) (by omega), opt_of_reply hn (blk_isFirst (by omega) (by omega))
      (blk_reply (by omega) hX hY (fun c _ h => by omega) (fun c h1 h2 => by omega)
        (fun c h1 h2 => by omega))
      (yn_reply (Lc := 6 * ℓ + 13 / 3) (μ := 3 * ℓ + 5 / 3) (Hb := 9 * ℓ + 6)
        (by unfold lam; rw [hnq]; ring) (by unfold mu; rw [hnq]; ring)
        (by unfold nu; rw [hnq]; ring) fun d hd => ?_)⟩
    have hd' := mem_Icc.1 hd
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lt_nat (a := 18 * ℓ + 13) (b := 3 * d) (by push_cast; linarith)
      rw [zz_blk]; exact q3_le (by omega)
    · have := lt_nat (a := 3 * d) (b := 18 * ℓ + 16) (by push_cast; linarith)
      rw [zz_blk]; exact q3_ge (by omega)
    · rw [ww_blk]; refine q2_le ?_
      rcases h with h | h
      · have := lt_nat (a := 3 * d) (b := 9 * ℓ + 8) (by push_cast; linarith)
        omega
      · have := lt_nat (a := 9 * ℓ + 6) (b := d) (by push_cast; linarith)
        omega
    · have := lt_nat (a := 9 * ℓ + 5) (b := 3 * d) (by push_cast; linarith [h.1])
      have := lt_nat (a := d) (b := 9 * ℓ + 7) (by push_cast; linarith [h.2])
      rw [ww_blk]; exact q2_ge (by omega)
  · have hn' : n = 18 * ℓ + 13 := by omega
    have hnq : (n : ℚ) = 18 * ℓ + 13 := by rw [hn']; push_cast; ring
    have hX : ⌊mu n (1 : ℚ)⌋₊ = 3 * ℓ + 2 := by
      rw [Nat.floor_eq_iff (by unfold mu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold mu; rw [hnq]; push_cast; constructor <;> linarith
    have hY : ⌊nu n (1 : ℚ)⌋₊ = 9 * ℓ + 6 := by
      rw [Nat.floor_eq_iff (by unfold nu; rw [hnq]; apply div_nonneg <;> linarith)]
      unfold nu; rw [hnq]; push_cast; constructor <;> linarith
    refine ⟨blk_pure (by omega) (by omega), opt_of_reply hn (blk_isFirst (by omega) (by omega))
      (blk_reply (by omega) hX hY (fun c _ h => by omega) (fun c h1 h2 => by omega)
        (fun c h1 h2 => by omega))
      (yn_reply (Lc := 6 * ℓ + 5) (μ := 3 * ℓ + 2) (Hb := 9 * ℓ + 7)
        (by unfold lam; rw [hnq]; ring) (by unfold mu; rw [hnq]; ring)
        (by unfold nu; rw [hnq]; ring) fun d hd => ?_)⟩
    have hd' := mem_Icc.1 hd
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lt_nat (a := 6 * ℓ + 5) (b := d) (by push_cast; linarith)
      rw [zz_blk]; exact q3_le (by omega)
    · have := lt_nat (a := d) (b := 6 * ℓ + 6) (by push_cast; linarith)
      rw [zz_blk]; exact q3_ge (by omega)
    · rw [ww_blk]; refine q2_le ?_
      rcases h with h | h
      · have := lt_nat (a := d) (b := 3 * ℓ + 3) (by push_cast; linarith)
        omega
      · have := lt_nat (a := 9 * ℓ + 7) (b := d) (by push_cast; linarith)
        omega
    · have := lt_nat (a := 3 * ℓ + 2) (b := d) (by push_cast; linarith [h.1])
      have := lt_nat (a := d) (b := 9 * ℓ + 8) (by push_cast; linarith [h.2])
      rw [ww_blk]; exact q2_ge (by omega)


/-! ### No pure optimal strategy for `n ≡ 7` or `15 (mod 18)` -/

/-- `S f a b = f(a+1) + … + f(b)`. -/
def S (f : ℕ → ℚ) (a b : ℕ) : ℚ := ∑ c ∈ Ioc a b, f c

lemma S_split (f : ℕ → ℚ) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : S f a c = S f a b + S f b c :=
  (sum_Ioc_consecutive f h1 h2).symm

lemma S_one (f : ℕ → ℚ) (a : ℕ) : S f a (a + 1) = f (a + 1) := by
  simp [S, Nat.Ioc_succ_singleton]

lemma S_zero {f : ℕ → ℚ} {a b : ℕ} (h : ∀ c, a < c → c ≤ b → f c = 0) : S f a b = 0 :=
  sum_eq_zero fun c hc => h c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2

lemma S_pair {f g : ℕ → ℚ} {a b : ℕ} (h : ∀ c, a < c → c ≤ b → f c + g c = 1) :
    S f a b + S g a b = ((b - a : ℕ) : ℚ) := by
  unfold S
  rw [← sum_add_distrib, sum_congr rfl fun c hc => h c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2]
  simp

lemma S_nat {f : ℕ → ℚ} {a b : ℕ} (h : ∀ c, a < c → c ≤ b → f c = 0 ∨ f c = 1) :
    ∃ m : ℕ, S f a b = m :=
  sum_01 fun c hc => h c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2

lemma lo_S {f : ℕ → ℚ} {d e : ℕ} (h : d = e + 1) : lo f d = S f 0 e := by
  subst h; unfold lo S
  rw [show Ico 1 (e + 1) = Ioc 0 e by ext c; simp only [mem_Ico, mem_Ioc]; omega]

lemma nat_of_01 {v : ℚ} (h : v = 0 ∨ v = 1) : ∃ m : ℕ, v = m ∧ m ≤ 1 := by
  rcases h with h | h
  · exact ⟨0, by simp [h], by norm_num⟩
  · exact ⟨1, by simp [h], le_refl _⟩

lemma zero_of_lt {v W M W' : ℚ} (hv : v = 0 ∨ v = 1) (hs : 0 < v → M ≤ W) (hlt : W < W')
    (hM : W' ≤ M) : v = 0 := by
  rcases hv with h | h
  · exact h
  · exfalso; have := hs (by rw [h]; norm_num); linarith

lemma int_le_of_q {a b : ℤ} (h : (a : ℚ) ≤ b) : a ≤ b := by exact_mod_cast h

/-- The first player's winnings against `y_n`, through the ends of her blocks. -/
lemma W_yn {n c : ℕ} {Lc μ Hb : ℚ} (hc1 : 1 ≤ c) (hcn : c ≤ n) (hL : (n : ℚ) - lam n 1 = Lc)
    (hm : mu n (1 : ℚ) = μ) (hH : (n : ℚ) - nu n 1 = Hb) :
    WB n (1 : ℚ) (yn n 1) c = ((n : ℚ) - 1) + len 0 ((c : ℚ) - 1) Lc n -
        3 * len (c : ℚ) n Lc n ∧
      WK n (1 : ℚ) (yn n 1) c = (2 * (c : ℚ) - n - 1) +
        ((len 0 ((c : ℚ) - 1) 0 μ + len 0 ((c : ℚ) - 1) Hb n) -
          (len (c : ℚ) n 0 μ + len (c : ℚ) n Hb n)) ∧
      WF n (1 : ℚ) (yn n 1) c = (2 * (c : ℚ) - n - 1) -
        2 * (len 0 ((c : ℚ) - 1) 0 μ + len 0 ((c : ℚ) - 1) Hb n) := by
  have ec : (yn n (1 : ℚ)).call = ov Lc n := by rw [← hL]; rfl
  have eb : (yn n (1 : ℚ)).bet = fun d => ov 0 μ d + ov Hb n d := by rw [← hm, ← hH]; rfl
  unfold WB WK WF
  rw [ec, eb, lo_add, hi_add, lo_ov _ _ hc1, lo_ov _ _ hc1, lo_ov _ _ hc1, hi_ov _ _ hcn,
    hi_ov _ _ hcn, hi_ov _ _ hcn]
  refine ⟨by ring, by ring, by ring⟩

lemma yn_at {n d : ℕ} {Lc μ Hb : ℚ} (hL : (n : ℚ) - lam n 1 = Lc) (hm : mu n (1 : ℚ) = μ)
    (hH : (n : ℚ) - nu n 1 = Hb) :
    (yn n (1 : ℚ)).call d = len ((d : ℚ) - 1) d Lc n ∧
      (yn n (1 : ℚ)).bet d = len ((d : ℚ) - 1) d 0 μ + len ((d : ℚ) - 1) d Hb n := by
  refine ⟨?_, ?_⟩
  · change ov ((n : ℚ) - lam n 1) n d = _; rw [hL, ov_eq_len]
  · change ov 0 (mu n 1) d + ov ((n : ℚ) - nu n 1) n d = _; rw [hm, hH, ov_eq_len, ov_eq_len]

lemma core7 {ℓ bL bH kM fM kH K0 F0 c1 c2 : ℕ} (hKF : K0 + F0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (E1 : 0 ≤ (bH : ℚ) - 3 * bL) (E2 : (bH : ℚ) - 3 * bL ≤ 0)
    (E3 : (K0 : ℚ) + kM + kH - 2 * (F0 + fM) ≤ 0) (E4 : 0 ≤ (kM : ℚ) + kH - 2 * fM)
    (E5 : 0 ≤ (kH : ℚ) - (K0 + (kM - c1))) (E6 : (kH : ℚ) - c2 - (K0 + kM) ≤ 0)
    (E7 : (kM : ℚ) + fM = 2 * (3 * ℓ + 1)) (E8 : (bH : ℚ) + kH = 3 * (3 * ℓ + 1)) : False := by
  have I1 := int_le_of_q (a := 3 * bL) (b := bH) (by push_cast; linarith)
  have I2 := int_le_of_q (a := bH) (b := 3 * bL) (by push_cast; linarith)
  have I3 := int_le_of_q (a := K0 + kM + kH) (b := 2 * (F0 + fM)) (by push_cast; linarith)
  have I4 := int_le_of_q (a := 2 * fM) (b := kM + kH) (by push_cast; linarith)
  have I5 := int_le_of_q (a := K0 + kM) (b := kH + c1) (by push_cast; linarith)
  have I6 := int_le_of_q (a := kH) (b := c2 + K0 + kM) (by push_cast; linarith)
  have I7 := int_le_of_q (a := kM + fM) (b := 2 * (3 * ℓ + 1)) (by push_cast; linarith)
  have I7' := int_le_of_q (a := 2 * (3 * ℓ + 1)) (b := kM + fM) (by push_cast; linarith)
  have I8 := int_le_of_q (a := bH + kH) (b := 3 * (3 * ℓ + 1)) (by push_cast; linarith)
  have I8' := int_le_of_q (a := 3 * (3 * ℓ + 1)) (b := bH + kH) (by push_cast; linarith)
  omega

set_option maxHeartbeats 2000000 in
/-- For `n ≡ 7 (mod 18)` the first player has no optimal strategy without randomisation. -/
theorem no_pure7 {n : ℕ} (h : n % 18 = 7) {x : First ℚ} (hp : IsPure1 n x) (hx : IsOpt1 n x) :
    False := by
  obtain ⟨ℓ, j, hj, hn'⟩ : ∃ ℓ j : ℕ, j = 3 * ℓ + 1 ∧ n = 6 * j + 1 :=
    ⟨n / 18, 3 * (n / 18) + 1, rfl, by omega⟩
  have hnq : (n : ℚ) = 6 * j + 1 := by rw [hn']; push_cast; ring
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hL : (n : ℚ) - lam n 1 = 2 * j + 1 := by unfold lam; rw [hnq]; ring
  have hm : mu n (1 : ℚ) = j := by unfold mu; rw [hnq]; ring
  have hH : (n : ℚ) - nu n 1 = 3 * j + 1 := by unfold nu; rw [hnq]; ring
  obtain ⟨hs, hr⟩ := support_of_opt hx (yn_opt (by omega))
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have zK : ∀ c, 0 < c → c ≤ j → x.call c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) h1 (by omega) hL hm hH
    have c1 : (1 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ j := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (2 * j + 1) n = 0 := by rw [hnq]; len_eval
    have l2 : len (c : ℚ) n (2 * j + 1) n = n - (2 * j + 1) := by rw [hnq]; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 j = c - 1 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 1) n = 0 := by rw [hnq]; len_eval
    have l5 : len (c : ℚ) n 0 j = j - c := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (3 * j + 1) n = n - (3 * j + 1) := by rw [hnq]; len_eval
    have hlt : WK n (1 : ℚ) (yn n 1) c < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l1, l2, l3, l4, l5, l6, hnq]; linarith
    exact zero_of_lt (hp c (mem c h1 (by omega))).2.1 (hs c (mem c h1 (by omega))).2.1 hlt
      (le_max_left _ _)
  have zB : ∀ c, j + 2 ≤ c → c ≤ 3 * j + 1 → x.bet c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) (by omega) (by omega) hL hm hH
    have c1 : (j : ℚ) + 2 ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 3 * j + 1 := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 j = j := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 1) n = 0 := by rw [hnq]; len_eval
    have l5 : len (c : ℚ) n 0 j = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (3 * j + 1) n = n - (3 * j + 1) := by rw [hnq]; len_eval
    have hlt : WB n (1 : ℚ) (yn n 1) c < WK n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l3, l4, l5, l6]
      rcases le_or_gt c (2 * j + 1) with h3 | h3
      · have c3 : (c : ℚ) ≤ 2 * j + 1 := by exact_mod_cast h3
        have l1 : len 0 ((c : ℚ) - 1) (2 * j + 1) n = 0 := by rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (2 * j + 1) n = n - (2 * j + 1) := by rw [hnq]; len_eval
        rw [l1, l2, hnq]; linarith
      · have c3 : (2 * j + 2 : ℚ) ≤ c := by exact_mod_cast h3
        have l1 : len 0 ((c : ℚ) - 1) (2 * j + 1) n = c - 1 - (2 * j + 1) := by
          rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (2 * j + 1) n = n - c := by rw [hnq]; len_eval
        rw [l1, l2, hnq]; linarith
    exact zero_of_lt (hp c (mem c (by omega) (by omega))).1 (hs c (mem c (by omega) (by omega))).1
      hlt ((le_max_left _ _).trans (le_max_right _ _))
  have zF : ∀ c, 3 * j + 1 < c → c ≤ n → x.fold c = 0 := by
    intro c h1 h2
    obtain ⟨eB, -, eF⟩ := W_yn (c := c) (by omega) h2 hL hm hH
    have c1 : (3 * j + 2 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ n := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (2 * j + 1) n = c - 1 - (2 * j + 1) := by rw [hnq] at c2 ⊢; len_eval
    have l2 : len (c : ℚ) n (2 * j + 1) n = n - c := by rw [hnq] at c2 ⊢; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 j = j := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 1) n = c - 1 - (3 * j + 1) := by
      rw [hnq] at c2 ⊢; len_eval
    have hlt : WF n (1 : ℚ) (yn n 1) c < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eF, l1, l2, l3, l4, hnq]; linarith
    exact zero_of_lt (hp c (mem c (by omega) h2)).2.2 (hs c (mem c (by omega) h2)).2.2 hlt
      (le_max_left _ _)
  -- the second player's actions at six cards
  have yc1 : (yn n (1 : ℚ)).call (2 * j + 1) < 1 := by
    rw [(yn_at hL hm hH).1]; push_cast
    have : len (2 * (j : ℚ) + 1 - 1) (2 * j + 1) (2 * j + 1) n = 0 := by rw [hnq]; len_eval
    rw [this]; norm_num
  have yc2 : 0 < (yn n (1 : ℚ)).call (2 * j + 2) := by
    rw [(yn_at hL hm hH).1]; push_cast
    have : len (2 * (j : ℚ) + 2 - 1) (2 * j + 2) (2 * j + 1) n = 1 := by rw [hnq]; len_eval
    rw [this]; norm_num
  have yb1 : 0 < (yn n (1 : ℚ)).bet j := by
    rw [(yn_at hL hm hH).2]
    have : len ((j : ℚ) - 1) j 0 j = 1 := by len_eval
    rw [this]; linarith [len_nonneg ((j : ℚ) - 1) j (3 * j + 1) n]
  have yb2 : (yn n (1 : ℚ)).bet (j + 1) < 1 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len ((j : ℚ) + 1 - 1) (j + 1) 0 j = 0 := by len_eval
    have e2 : len ((j : ℚ) + 1 - 1) (j + 1) (3 * j + 1) n = 0 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb3 : (yn n (1 : ℚ)).bet (3 * j + 1) < 1 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (j : ℚ) + 1 - 1) (3 * j + 1) 0 j = 0 := by len_eval
    have e2 : len (3 * (j : ℚ) + 1 - 1) (3 * j + 1) (3 * j + 1) n = 0 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb4 : 0 < (yn n (1 : ℚ)).bet (3 * j + 2) := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (j : ℚ) + 2 - 1) (3 * j + 2) 0 j = 0 := by len_eval
    have e2 : len (3 * (j : ℚ) + 2 - 1) (3 * j + 2) (3 * j + 1) n = 1 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  -- the first player's counts
  have pB : ∀ c, 0 < c → c ≤ n → x.bet c = 0 ∨ x.bet c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).1
  have pK : ∀ c, 0 < c → c ≤ n → x.call c = 0 ∨ x.call c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.1
  have pF : ∀ c, 0 < c → c ≤ n → x.fold c = 0 ∨ x.fold c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.2
  obtain ⟨bL, hbL⟩ := S_nat (f := x.bet) (a := 0) (b := j + 1) fun c h1 h2 => pB c h1 (by omega)
  obtain ⟨bH, hbH⟩ := S_nat (f := x.bet) (a := 3 * j + 1) (b := n)
    fun c h1 h2 => pB c (by omega) h2
  obtain ⟨kM, hkM⟩ := S_nat (f := x.call) (a := j + 1) (b := 3 * j + 1)
    fun c h1 h2 => pK c (by omega) (by omega)
  obtain ⟨fM, hfM⟩ := S_nat (f := x.fold) (a := j + 1) (b := 3 * j + 1)
    fun c h1 h2 => pF c (by omega) (by omega)
  obtain ⟨kH, hkH⟩ := S_nat (f := x.call) (a := 3 * j + 1) (b := n)
    fun c h1 h2 => pK c (by omega) h2
  obtain ⟨K0, hK0, hK0'⟩ := nat_of_01 (pK (j + 1) (by omega) (by omega))
  obtain ⟨F0, hF0, hF0'⟩ := nat_of_01 (pF (j + 1) (by omega) (by omega))
  obtain ⟨c1, hc1, hc1'⟩ := nat_of_01 (pK (3 * j + 1) (by omega) (by omega))
  obtain ⟨c2, hc2, hc2'⟩ := nat_of_01 (pK (3 * j + 2) (by omega) (by omega))
  have hKF : K0 + F0 ≤ 1 := by
    obtain ⟨g1, -, -, g4⟩ := hx.1 (j + 1) (mem _ (by omega) (by omega))
    have : ((K0 + F0 : ℕ) : ℚ) ≤ ((1 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have cM : (kM : ℚ) + fM = 2 * j := by
    rw [← hkM, ← hfM, S_pair fun c h1 h2 => ?_]
    · rw [show 3 * j + 1 - (j + 1) = 2 * j by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx.1 c (mem c (by omega) (by omega))
      rw [zB c (by omega) h2] at g4; linarith
  have cH : (bH : ℚ) + kH = 3 * j := by
    rw [← hbH, ← hkH, S_pair fun c h1 h2 => ?_]
    · rw [show n - (3 * j + 1) = 3 * j by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx.1 c (mem c (by omega) h2)
      rw [zF c h1 h2] at g4; linarith
  -- `z` and `w` at the six cards
  have Z1 : zz n 1 x (2 * j + 1) = (bH : ℚ) - 3 * bL := by
    unfold zz
    rw [lo_S (rfl : 2 * j + 1 = 2 * j + 1)]
    change 1 * S x.bet (2 * j + 1) n - (2 + 1) * S x.bet 0 (2 * j) = _
    rw [S_split x.bet (show 2 * j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_zero (f := x.bet) (a := 2 * j + 1) (b := 3 * j + 1) fun c h1 h2 => zB c (by omega) h2,
      S_split x.bet (show 0 ≤ j + 1 by omega) (show j + 1 ≤ 2 * j by omega),
      S_zero (f := x.bet) (a := j + 1) (b := 2 * j) fun c h1 h2 => zB c (by omega) (by omega),
      hbL, hbH]
    ring
  have Z2 : zz n 1 x (2 * j + 2) = (bH : ℚ) - 3 * bL := by
    unfold zz
    rw [lo_S (rfl : 2 * j + 2 = 2 * j + 1 + 1)]
    change 1 * S x.bet (2 * j + 2) n - (2 + 1) * S x.bet 0 (2 * j + 1) = _
    rw [S_split x.bet (show 2 * j + 2 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_zero (f := x.bet) (a := 2 * j + 2) (b := 3 * j + 1) fun c h1 h2 => zB c (by omega) h2,
      S_split x.bet (show 0 ≤ j + 1 by omega) (show j + 1 ≤ 2 * j + 1 by omega),
      S_zero (f := x.bet) (a := j + 1) (b := 2 * j + 1) fun c h1 h2 => zB c (by omega) (by omega),
      hbL, hbH]
    ring
  have W1 : ww n 1 x j = ((K0 : ℚ) + kM + kH) - 2 * ((F0 : ℚ) + fM) := by
    unfold ww
    rw [lo_S (show j = (j - 1) + 1 by omega),
      S_zero (f := x.call) (a := 0) (b := j - 1) fun c h1 h2 => zK c h1 (by omega)]
    change 1 * (S x.call j n - 0) - 2 * S x.fold j n = _
    rw [S_split x.call (show j ≤ j + 1 by omega) (show j + 1 ≤ n by omega), S_one,
      S_split x.call (show j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_split x.fold (show j ≤ j + 1 by omega) (show j + 1 ≤ n by omega), S_one,
      S_split x.fold (show j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_zero (f := x.fold) (a := 3 * j + 1) (b := n) fun c h1 h2 => zF c h1 h2,
      hkM, hkH, hfM, hK0, hF0]
    ring
  have W2 : ww n 1 x (j + 1) = ((kM : ℚ) + kH) - 2 * fM := by
    unfold ww
    rw [lo_S (rfl : j + 1 = j + 1),
      S_zero (f := x.call) (a := 0) (b := j) fun c h1 h2 => zK c h1 h2]
    change 1 * (S x.call (j + 1) n - 0) - 2 * S x.fold (j + 1) n = _
    rw [S_split x.call (show j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_split x.fold (show j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ n by omega),
      S_zero (f := x.fold) (a := 3 * j + 1) (b := n) fun c h1 h2 => zF c h1 h2, hkM, hkH, hfM]
    ring
  have W3 : ww n 1 x (3 * j + 1) = (kH : ℚ) - (K0 + (kM - c1)) := by
    have e : S x.call (j + 1) (3 * j + 1) = S x.call (j + 1) (3 * j) + x.call (3 * j + 1) := by
      rw [S_split x.call (show j + 1 ≤ 3 * j by omega) (show 3 * j ≤ 3 * j + 1 by omega), S_one]
    unfold ww
    rw [lo_S (rfl : 3 * j + 1 = 3 * j + 1)]
    change 1 * (S x.call (3 * j + 1) n - S x.call 0 (3 * j)) - 2 * S x.fold (3 * j + 1) n = _
    rw [S_split x.call (show 0 ≤ j by omega) (show j ≤ 3 * j by omega),
      S_zero (f := x.call) (a := 0) (b := j) fun c h1 h2 => zK c h1 h2,
      S_split x.call (show j ≤ j + 1 by omega) (show j + 1 ≤ 3 * j by omega), S_one,
      S_zero (f := x.fold) (a := 3 * j + 1) (b := n) fun c h1 h2 => zF c h1 h2, hkH, hK0]
    rw [hkM, hc1] at e
    linarith
  have W4 : ww n 1 x (3 * j + 2) = ((kH : ℚ) - c2) - (K0 + kM) := by
    have e : S x.call (3 * j + 1) n = x.call (3 * j + 2) + S x.call (3 * j + 2) n := by
      rw [S_split x.call (show 3 * j + 1 ≤ 3 * j + 2 by omega) (show 3 * j + 2 ≤ n by omega),
        S_one]
    unfold ww
    rw [lo_S (rfl : 3 * j + 2 = 3 * j + 1 + 1)]
    change 1 * (S x.call (3 * j + 2) n - S x.call 0 (3 * j + 1)) - 2 * S x.fold (3 * j + 2) n = _
    rw [S_split x.call (show 0 ≤ j by omega) (show j ≤ 3 * j + 1 by omega),
      S_zero (f := x.call) (a := 0) (b := j) fun c h1 h2 => zK c h1 h2,
      S_split x.call (show j ≤ j + 1 by omega) (show j + 1 ≤ 3 * j + 1 by omega), S_one,
      S_zero (f := x.fold) (a := 3 * j + 2) (b := n) fun c h1 h2 => zF c (by omega) h2, hkM,
      hK0]
    rw [hkH, hc2] at e
    linarith
  have E1 := (hr (2 * j + 1) (mem _ (by omega) (by omega))).2.1 yc1
  have E2 := (hr (2 * j + 2) (mem _ (by omega) (by omega))).1 yc2
  have E3 := (hr j (mem _ (by omega) (by omega))).2.2.1 yb1
  have E4 := (hr (j + 1) (mem _ (by omega) (by omega))).2.2.2 yb2
  have E5 := (hr (3 * j + 1) (mem _ (by omega) (by omega))).2.2.2 yb3
  have E6 := (hr (3 * j + 2) (mem _ (by omega) (by omega))).2.2.1 yb4
  rw [Z1] at E1; rw [Z2] at E2; rw [W1] at E3; rw [W2] at E4; rw [W3] at E5; rw [W4] at E6
  exact core7 (ℓ := ℓ) hKF hc1' hc2' E1 E2 E3 E4 E5 E6 (by rw [cM, hj]; push_cast; ring)
    (by rw [cH, hj]; push_cast; ring)


lemma core15 {ℓ bL bH kM fM kH c1 c2 : ℕ} (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (E1 : 0 ≤ (bH : ℚ) - 3 * bL) (E2 : (bH : ℚ) - 3 * bL ≤ 0)
    (E3 : (kM : ℚ) + kH - 2 * fM ≤ 0) (E4 : 0 ≤ (kM : ℚ) + kH - 2 * fM)
    (E5 : 0 ≤ (kH : ℚ) - (kM - c1)) (E6 : (kH : ℚ) - c2 - kM ≤ 0)
    (E7 : (kM : ℚ) + fM = 2 * (3 * ℓ + 2) + 1) (E8 : (bH : ℚ) + kH = 3 * (3 * ℓ + 2) + 1) :
    False := by
  have I1 := int_le_of_q (a := 3 * bL) (b := bH) (by push_cast; linarith)
  have I2 := int_le_of_q (a := bH) (b := 3 * bL) (by push_cast; linarith)
  have I3 := int_le_of_q (a := kM + kH) (b := 2 * fM) (by push_cast; linarith)
  have I4 := int_le_of_q (a := 2 * fM) (b := kM + kH) (by push_cast; linarith)
  have I5 := int_le_of_q (a := kM) (b := kH + c1) (by push_cast; linarith)
  have I6 := int_le_of_q (a := kH) (b := c2 + kM) (by push_cast; linarith)
  have I7 := int_le_of_q (a := kM + fM) (b := 2 * (3 * ℓ + 2) + 1) (by push_cast; linarith)
  have I7' := int_le_of_q (a := 2 * (3 * ℓ + 2) + 1) (b := kM + fM) (by push_cast; linarith)
  have I8 := int_le_of_q (a := bH + kH) (b := 3 * (3 * ℓ + 2) + 1) (by push_cast; linarith)
  have I8' := int_le_of_q (a := 3 * (3 * ℓ + 2) + 1) (b := bH + kH) (by push_cast; linarith)
  omega

set_option maxHeartbeats 2000000 in
/-- For `n ≡ 15 (mod 18)` the first player has no optimal strategy without randomisation. -/
theorem no_pure15 {n : ℕ} (h : n % 18 = 15) {x : First ℚ} (hp : IsPure1 n x) (hx : IsOpt1 n x) :
    False := by
  obtain ⟨ℓ, j, hj, hn'⟩ : ∃ ℓ j : ℕ, j = 3 * ℓ + 2 ∧ n = 6 * j + 3 :=
    ⟨n / 18, 3 * (n / 18) + 2, rfl, by omega⟩
  have hnq : (n : ℚ) = 6 * j + 3 := by rw [hn']; push_cast; ring
  have hj1 : (2 : ℚ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have hL : (n : ℚ) - lam n 1 = 2 * j + 5 / 3 := by unfold lam; rw [hnq]; ring
  have hm : mu n (1 : ℚ) = j + 1 / 3 := by unfold mu; rw [hnq]; ring
  have hH : (n : ℚ) - nu n 1 = 3 * j + 2 := by unfold nu; rw [hnq]; ring
  obtain ⟨hs, hr⟩ := support_of_opt hx (yn_opt (by omega))
  have mem : ∀ c, 1 ≤ c → c ≤ n → c ∈ Icc 1 n := fun c h1 h2 => mem_Icc.2 ⟨h1, h2⟩
  have zK : ∀ c, 0 < c → c ≤ j + 1 → x.call c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) h1 (by omega) hL hm hH
    have c1 : (1 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ j + 1 := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (2 * j + 5 / 3) n = 0 := by rw [hnq]; len_eval
    have l2 : len (c : ℚ) n (2 * j + 5 / 3) n = n - (2 * j + 5 / 3) := by rw [hnq]; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 (j + 1 / 3) = c - 1 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 2) n = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (3 * j + 2) n = n - (3 * j + 2) := by rw [hnq]; len_eval
    have hlt : WK n (1 : ℚ) (yn n 1) c < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l1, l2, l3, l4, l6]
      rcases le_or_gt c j with h3 | h3
      · have c3 : (c : ℚ) ≤ j := by exact_mod_cast h3
        have l5 : len (c : ℚ) n 0 (j + 1 / 3) = j + 1 / 3 - c := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
      · have c3 : (j : ℚ) + 1 ≤ c := by exact_mod_cast h3
        have l5 : len (c : ℚ) n 0 (j + 1 / 3) = 0 := by rw [hnq]; len_eval
        rw [l5, hnq]; linarith
    exact zero_of_lt (hp c (mem c h1 (by omega))).2.1 (hs c (mem c h1 (by omega))).2.1 hlt
      (le_max_left _ _)
  have zB : ∀ c, j + 2 ≤ c → c ≤ 3 * j + 2 → x.bet c = 0 := by
    intro c h1 h2
    obtain ⟨eB, eK, -⟩ := W_yn (c := c) (by omega) (by omega) hL hm hH
    have c1 : (j : ℚ) + 2 ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ 3 * j + 2 := by exact_mod_cast h2
    have l3 : len 0 ((c : ℚ) - 1) 0 (j + 1 / 3) = j + 1 / 3 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 2) n = 0 := by rw [hnq]; len_eval
    have l5 : len (c : ℚ) n 0 (j + 1 / 3) = 0 := by rw [hnq]; len_eval
    have l6 : len (c : ℚ) n (3 * j + 2) n = n - (3 * j + 2) := by rw [hnq]; len_eval
    have hlt : WB n (1 : ℚ) (yn n 1) c < WK n (1 : ℚ) (yn n 1) c := by
      rw [eB, eK, l3, l4, l5, l6]
      rcases le_or_gt c (2 * j + 1) with h3 | h3
      · have c3 : (c : ℚ) ≤ 2 * j + 1 := by exact_mod_cast h3
        have l1 : len 0 ((c : ℚ) - 1) (2 * j + 5 / 3) n = 0 := by rw [hnq]; len_eval
        have l2 : len (c : ℚ) n (2 * j + 5 / 3) n = n - (2 * j + 5 / 3) := by rw [hnq]; len_eval
        rw [l1, l2, hnq]; linarith
      · rcases le_or_gt c (2 * j + 2) with h4 | h4
        · have c3 : (c : ℚ) = 2 * j + 2 := by exact_mod_cast (show c = 2 * j + 2 by omega)
          have l1 : len 0 ((c : ℚ) - 1) (2 * j + 5 / 3) n = 0 := by rw [hnq]; len_eval
          have l2 : len (c : ℚ) n (2 * j + 5 / 3) n = n - c := by rw [hnq]; len_eval
          rw [l1, l2, hnq]; linarith
        · have c3 : (2 * j + 3 : ℚ) ≤ c := by exact_mod_cast h4
          have l1 : len 0 ((c : ℚ) - 1) (2 * j + 5 / 3) n = c - 1 - (2 * j + 5 / 3) := by
            rw [hnq]; len_eval
          have l2 : len (c : ℚ) n (2 * j + 5 / 3) n = n - c := by rw [hnq]; len_eval
          rw [l1, l2, hnq]; linarith
    exact zero_of_lt (hp c (mem c (by omega) (by omega))).1 (hs c (mem c (by omega) (by omega))).1
      hlt ((le_max_left _ _).trans (le_max_right _ _))
  have zF : ∀ c, 3 * j + 2 < c → c ≤ n → x.fold c = 0 := by
    intro c h1 h2
    obtain ⟨eB, -, eF⟩ := W_yn (c := c) (by omega) h2 hL hm hH
    have c1 : (3 * j + 3 : ℚ) ≤ c := by exact_mod_cast h1
    have c2 : (c : ℚ) ≤ n := by exact_mod_cast h2
    have l1 : len 0 ((c : ℚ) - 1) (2 * j + 5 / 3) n = c - 1 - (2 * j + 5 / 3) := by
      rw [hnq] at c2 ⊢; len_eval
    have l2 : len (c : ℚ) n (2 * j + 5 / 3) n = n - c := by rw [hnq] at c2 ⊢; len_eval
    have l3 : len 0 ((c : ℚ) - 1) 0 (j + 1 / 3) = j + 1 / 3 := by len_eval
    have l4 : len 0 ((c : ℚ) - 1) (3 * j + 2) n = c - 1 - (3 * j + 2) := by
      rw [hnq] at c2 ⊢; len_eval
    have hlt : WF n (1 : ℚ) (yn n 1) c < WB n (1 : ℚ) (yn n 1) c := by
      rw [eB, eF, l1, l2, l3, l4, hnq]; linarith
    exact zero_of_lt (hp c (mem c (by omega) h2)).2.2 (hs c (mem c (by omega) h2)).2.2 hlt
      (le_max_left _ _)
  -- the second player's actions at four cards
  have yc : (yn n (1 : ℚ)).call (2 * j + 2) = 1 / 3 := by
    rw [(yn_at hL hm hH).1]; push_cast
    rw [hnq]; len_eval
  have yb1 : (yn n (1 : ℚ)).bet (j + 1) = 1 / 3 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len ((j : ℚ) + 1 - 1) (j + 1) 0 (j + 1 / 3) = 1 / 3 := by len_eval
    have e2 : len ((j : ℚ) + 1 - 1) (j + 1) (3 * j + 2) n = 0 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb3 : (yn n (1 : ℚ)).bet (3 * j + 2) < 1 := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (j : ℚ) + 2 - 1) (3 * j + 2) 0 (j + 1 / 3) = 0 := by len_eval
    have e2 : len (3 * (j : ℚ) + 2 - 1) (3 * j + 2) (3 * j + 2) n = 0 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  have yb4 : 0 < (yn n (1 : ℚ)).bet (3 * j + 3) := by
    rw [(yn_at hL hm hH).2]; push_cast
    have e1 : len (3 * (j : ℚ) + 3 - 1) (3 * j + 3) 0 (j + 1 / 3) = 0 := by len_eval
    have e2 : len (3 * (j : ℚ) + 3 - 1) (3 * j + 3) (3 * j + 2) n = 1 := by rw [hnq]; len_eval
    rw [e1, e2]; norm_num
  -- the first player's counts
  have pB : ∀ c, 0 < c → c ≤ n → x.bet c = 0 ∨ x.bet c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).1
  have pK : ∀ c, 0 < c → c ≤ n → x.call c = 0 ∨ x.call c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.1
  have pF : ∀ c, 0 < c → c ≤ n → x.fold c = 0 ∨ x.fold c = 1 :=
    fun c h1 h2 => (hp c (mem c h1 h2)).2.2
  obtain ⟨bL, hbL⟩ := S_nat (f := x.bet) (a := 0) (b := j + 1) fun c h1 h2 => pB c h1 (by omega)
  obtain ⟨bH, hbH⟩ := S_nat (f := x.bet) (a := 3 * j + 2) (b := n)
    fun c h1 h2 => pB c (by omega) h2
  obtain ⟨kM, hkM⟩ := S_nat (f := x.call) (a := j + 1) (b := 3 * j + 2)
    fun c h1 h2 => pK c (by omega) (by omega)
  obtain ⟨fM, hfM⟩ := S_nat (f := x.fold) (a := j + 1) (b := 3 * j + 2)
    fun c h1 h2 => pF c (by omega) (by omega)
  obtain ⟨kH, hkH⟩ := S_nat (f := x.call) (a := 3 * j + 2) (b := n)
    fun c h1 h2 => pK c (by omega) h2
  obtain ⟨c1, hc1, hc1'⟩ := nat_of_01 (pK (3 * j + 2) (by omega) (by omega))
  obtain ⟨c2, hc2, hc2'⟩ := nat_of_01 (pK (3 * j + 3) (by omega) (by omega))
  have cM : (kM : ℚ) + fM = 2 * j + 1 := by
    rw [← hkM, ← hfM, S_pair fun c h1 h2 => ?_]
    · rw [show 3 * j + 2 - (j + 1) = 2 * j + 1 by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx.1 c (mem c (by omega) (by omega))
      rw [zB c (by omega) h2] at g4; linarith
  have cH : (bH : ℚ) + kH = 3 * j + 1 := by
    rw [← hbH, ← hkH, S_pair fun c h1 h2 => ?_]
    · rw [show n - (3 * j + 2) = 3 * j + 1 by omega]; push_cast; ring
    · obtain ⟨-, -, -, g4⟩ := hx.1 c (mem c (by omega) h2)
      rw [zF c h1 h2] at g4; linarith
  -- `z` and `w` at the four cards
  have Z : zz n 1 x (2 * j + 2) = (bH : ℚ) - 3 * bL := by
    unfold zz
    rw [lo_S (rfl : 2 * j + 2 = 2 * j + 1 + 1)]
    change 1 * S x.bet (2 * j + 2) n - (2 + 1) * S x.bet 0 (2 * j + 1) = _
    rw [S_split x.bet (show 2 * j + 2 ≤ 3 * j + 2 by omega) (show 3 * j + 2 ≤ n by omega),
      S_zero (f := x.bet) (a := 2 * j + 2) (b := 3 * j + 2) fun c h1 h2 => zB c (by omega) h2,
      S_split x.bet (show 0 ≤ j + 1 by omega) (show j + 1 ≤ 2 * j + 1 by omega),
      S_zero (f := x.bet) (a := j + 1) (b := 2 * j + 1) fun c h1 h2 => zB c (by omega) (by omega),
      hbL, hbH]
    ring
  have W2 : ww n 1 x (j + 1) = ((kM : ℚ) + kH) - 2 * fM := by
    unfold ww
    rw [lo_S (rfl : j + 1 = j + 1),
      S_zero (f := x.call) (a := 0) (b := j) fun c h1 h2 => zK c h1 (by omega)]
    change 1 * (S x.call (j + 1) n - 0) - 2 * S x.fold (j + 1) n = _
    rw [S_split x.call (show j + 1 ≤ 3 * j + 2 by omega) (show 3 * j + 2 ≤ n by omega),
      S_split x.fold (show j + 1 ≤ 3 * j + 2 by omega) (show 3 * j + 2 ≤ n by omega),
      S_zero (f := x.fold) (a := 3 * j + 2) (b := n) fun c h1 h2 => zF c h1 h2, hkM, hkH, hfM]
    ring
  have W3 : ww n 1 x (3 * j + 2) = (kH : ℚ) - (kM - c1) := by
    have e : S x.call (j + 1) (3 * j + 2) = S x.call (j + 1) (3 * j + 1) + x.call (3 * j + 2) := by
      rw [S_split x.call (show j + 1 ≤ 3 * j + 1 by omega) (show 3 * j + 1 ≤ 3 * j + 2 by omega),
        S_one]
    unfold ww
    rw [lo_S (rfl : 3 * j + 2 = 3 * j + 1 + 1)]
    change 1 * (S x.call (3 * j + 2) n - S x.call 0 (3 * j + 1)) - 2 * S x.fold (3 * j + 2) n = _
    rw [S_split x.call (show 0 ≤ j + 1 by omega) (show j + 1 ≤ 3 * j + 1 by omega),
      S_zero (f := x.call) (a := 0) (b := j + 1) fun c h1 h2 => zK c h1 h2,
      S_zero (f := x.fold) (a := 3 * j + 2) (b := n) fun c h1 h2 => zF c h1 h2, hkH]
    rw [hkM, hc1] at e
    linarith
  have W4 : ww n 1 x (3 * j + 3) = ((kH : ℚ) - c2) - kM := by
    have e : S x.call (3 * j + 2) n = x.call (3 * j + 3) + S x.call (3 * j + 3) n := by
      rw [S_split x.call (show 3 * j + 2 ≤ 3 * j + 3 by omega) (show 3 * j + 3 ≤ n by omega),
        S_one]
    unfold ww
    rw [lo_S (rfl : 3 * j + 3 = 3 * j + 2 + 1)]
    change 1 * (S x.call (3 * j + 3) n - S x.call 0 (3 * j + 2)) - 2 * S x.fold (3 * j + 3) n = _
    rw [S_split x.call (show 0 ≤ j + 1 by omega) (show j + 1 ≤ 3 * j + 2 by omega),
      S_zero (f := x.call) (a := 0) (b := j + 1) fun c h1 h2 => zK c h1 h2,
      S_zero (f := x.fold) (a := 3 * j + 3) (b := n) fun c h1 h2 => zF c (by omega) h2, hkM]
    rw [hkH, hc2] at e
    linarith
  have hd1 := mem (2 * j + 2) (by omega) (by omega)
  have hd2 := mem (j + 1) (by omega) (by omega)
  have E1 := (hr _ hd1).2.1 (by rw [yc]; norm_num)
  have E2 := (hr _ hd1).1 (by rw [yc]; norm_num)
  have E3 := (hr _ hd2).2.2.1 (by rw [yb1]; norm_num)
  have E4 := (hr _ hd2).2.2.2 (by rw [yb1]; norm_num)
  have E5 := (hr (3 * j + 2) (mem _ (by omega) (by omega))).2.2.2 yb3
  have E6 := (hr (3 * j + 3) (mem _ (by omega) (by omega))).2.2.1 yb4
  rw [Z] at E1 E2; rw [W2] at E3 E4; rw [W3] at E5; rw [W4] at E6
  exact core15 (ℓ := ℓ) hc1' hc2' E1 E2 E3 E4 E5 E6 (by rw [cM, hj]; push_cast; ring)
    (by rw [cH, hj]; push_cast; ring)

/-- Theorem 5: the first player has an optimal strategy without randomisation if and only if
`n ≡ 1, 11` or `13 (mod 18)`. -/
theorem theorem5 {n : ℕ} (hn : 3 ≤ n) :
    (∃ x, IsPure1 n x ∧ IsOpt1 n x) ↔ n % 18 = 1 ∨ n % 18 = 11 ∨ n % 18 = 13 := by
  constructor
  · rintro ⟨x, hp, hx⟩
    rcases mod18_of_pure1 hn hp hx with h | h | h | h | h
    · exact Or.inl h
    · exact (no_pure7 h hp hx).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (no_pure15 h hp hx).elim
  · obtain ⟨h1, h11, h13⟩ := theorem5_blocks hn
    rintro (h | h | h)
    · exact ⟨_, h1 h⟩
    · exact ⟨_, h11 h⟩
    · exact ⟨_, h13 h⟩

/-- An equilibrium in pure strategies: a pair of pure strategies, each a best reply to the other
against all mixed strategies. -/
def HasPureEquilibrium (n : ℕ) : Prop :=
  ∃ (x : First ℚ) (y : Second ℚ), IsPure1 n x ∧ IsPure2 n y ∧ IsFirst n x ∧ IsSecond n y ∧
    (∀ x', IsFirst n x' → payoff n 1 x' y ≤ payoff n 1 x y) ∧
    (∀ y', IsSecond n y' → payoff n 1 x y ≤ payoff n 1 x y')

/-- A pair of strategies is an equilibrium if and only if both are optimal. -/
lemma equilibrium_iff_opt {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} {y : Second ℚ} (hx : IsFirst n x)
    (hy : IsSecond n y) :
    ((∀ x', IsFirst n x' → payoff n 1 x' y ≤ payoff n 1 x y) ∧
      (∀ y', IsSecond n y' → payoff n 1 x y ≤ payoff n 1 x y')) ↔ IsOpt1 n x ∧ IsOpt2 n y := by
  obtain ⟨hyn, hyn', xo, hxo, hxo'⟩ := theorem4 (K := ℚ) hn
  constructor
  · rintro ⟨s1, s2⟩
    have u : payoff n 1 x y ≤ N1 n := (s2 _ hyn).trans (hyn' x hx)
    have l : N1 n ≤ payoff n 1 x y := (hxo' y hy).trans (s1 xo hxo)
    exact ⟨⟨hx, fun y' hy' => l.trans (s2 y' hy')⟩, ⟨hy, fun x' hx' => (s1 x' hx').trans u⟩⟩
  · rintro ⟨⟨-, ox⟩, ⟨-, oy⟩⟩
    exact ⟨fun x' hx' => (oy x' hx').trans (ox y hy),
      fun y' hy' => (oy x hx).trans (ox y' hy')⟩

/-- Corollary 2: Kuhn poker with `n ≥ 3` cards and the bet 1 has an equilibrium in pure strategies
if and only if `n ≡ 1` or `13 (mod 18)`. -/
theorem corollary2 {n : ℕ} (hn : 3 ≤ n) : HasPureEquilibrium n ↔ n % 18 = 1 ∨ n % 18 = 13 := by
  constructor
  · rintro ⟨x, y, px, py, hx, hy, s⟩
    obtain ⟨ox, oy⟩ := (equilibrium_iff_opt hn hx hy).1 s
    have h5 := (theorem5 hn).1 ⟨x, px, ox⟩
    have h6 := (theorem6 hn).1 ⟨y, py, oy⟩
    omega
  · intro h
    have h6 : n % 6 = 1 := by omega
    obtain ⟨py, oy⟩ := theorem6_yn hn h6
    obtain ⟨x, px, ox⟩ := (theorem5 hn).2 (by omega)
    exact ⟨x, _, px, py, ox.1, oy.1, (equilibrium_iff_opt hn ox.1 oy.1).2 ⟨ox, oy⟩⟩

end Kuhn
