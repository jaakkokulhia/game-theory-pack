import KuhnLean.KNGaps.KuhnXhat

/-!
# Kuhn poker with the bet 1: the strategy `x̂_n` is optimal (main theorems)

Continuation of `KuhnLean/KNGaps/KuhnXhat.lean`: the best-reply arguments and the main results
`xhat_isOpt`, `xhat_optimal` (Theorem `thm:value1` for `x̂_n`), `xhat_blocks` and `xhat_pure`
(Theorem `thm:first1`, the strategies).
-/

namespace KNGaps.KuhnXhatThm

open Kuhn Finset KNGaps.KuhnXhat

/-! ### Best replies -/

lemma floor_mu {n : ℕ} (hn : 1 ≤ n) : ⌊mu n (1 : ℚ)⌋₊ = (n - 1) / 6 := by
  have e : mu n (1 : ℚ) = ((n - 1 : ℕ) : ℚ) / 6 := by
    unfold mu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, Nat.floor_div_ofNat, Nat.floor_natCast]

lemma floor_nu {n : ℕ} (hn : 1 ≤ n) : ⌊nu n (1 : ℚ)⌋₊ = (n - 1) / 2 := by
  have e : nu n (1 : ℚ) = ((n - 1 : ℕ) : ℚ) / 2 := by
    unfold nu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, Nat.floor_div_ofNat, Nat.floor_natCast]

/-- The strategy uses only best actions against `y_n` (by Lemma 2, `Kuhn.his`). -/
lemma xt_reply {n P F Q AP AF AQ : ℕ} (h7 : 7 ≤ n) (hP : AP ≤ 12) (hF : AF ≤ 12) (hQ : AQ ≤ 12)
    (hB : FitsB n P F Q AP AF AQ) :
    ∀ c ∈ Icc 1 n,
      (0 < (xt n P F Q AP AF AQ).bet c → Mx n (1 : ℚ) (yn n 1) c ≤ WB n (1 : ℚ) (yn n 1) c) ∧
      (0 < (xt n P F Q AP AF AQ).call c → Mx n (1 : ℚ) (yn n 1) c ≤ WK n (1 : ℚ) (yn n 1) c) ∧
      (0 < (xt n P F Q AP AF AQ).fold c → Mx n (1 : ℚ) (yn n 1) c ≤ WF n (1 : ℚ) (yn n 1) c) := by
  intro c hc
  have hyp := hyp_of_le (one_pos (α := ℚ)) (n0_le h7)
  have ey : yn n (1 : ℚ) = yS n (mu n 1) (nu n 1) (lam n 1) := by simp only [yn, yS]
  rw [ey]
  obtain ⟨k0, kB, kK, kF⟩ := his hyp hc
  rw [floor_mu (by omega), floor_nu (by omega)] at k0 kB kK kF
  have hc' := mem_Icc.1 hc
  obtain ⟨b1, b2, b3⟩ := hB
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [k0, kB (b1 c hc'.1 hc'.2 (xt_bet_pos h))]
  · rw [k0, kK (b2 c hc'.1 hc'.2 (xt_call_pos hQ h))]
  · rw [k0, kF (b3 c hc'.1 hc'.2 (xt_fold_pos hP hF h))]

/-- `y_n` uses only best replies against the strategy. -/
lemma yn_reply_xt {n P F Q AP AF AQ : ℕ} (hZ : ∀ d, 1 ≤ d → d ≤ n → ZW n P F Q AP AF AQ d) :
    ∀ d ∈ Icc 1 n, (0 < (yn n (1 : ℚ)).call d → zz n 1 (xt n P F Q AP AF AQ) d ≤ 0) ∧
      ((yn n (1 : ℚ)).call d < 1 → 0 ≤ zz n 1 (xt n P F Q AP AF AQ) d) ∧
      (0 < (yn n (1 : ℚ)).bet d → ww n 1 (xt n P F Q AP AF AQ) d ≤ 0) ∧
      ((yn n (1 : ℚ)).bet d < 1 → 0 ≤ ww n 1 (xt n P F Q AP AF AQ) d) := by
  refine yn_reply (Lc := ((n : ℚ) + 2) / 3) (μ := ((n : ℚ) - 1) / 6) (Hb := ((n : ℚ) + 1) / 2)
    (by unfold lam; ring) (by unfold mu; ring) (by unfold nu; ring) fun d hd => ?_
  have hd' := mem_Icc.1 hd
  obtain ⟨z1, z2, w1, w2⟩ := hZ d hd'.1 hd'.2
  have ez := zz_xt n P F Q AP AF AQ d
  have ew := ww_xt n P F Q AP AF AQ d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have k : n + 2 < 3 * d := by
      have : ((n + 2 : ℕ) : ℚ) < ((3 * d : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have : (zI n P Q AP AQ d : ℚ) ≤ 0 := by exact_mod_cast z1 k
    linarith
  · have k : 3 * d < n + 5 := by
      have : ((3 * d : ℕ) : ℚ) < ((n + 5 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have : (0 : ℚ) ≤ (zI n P Q AP AQ d : ℚ) := by exact_mod_cast z2 k
    linarith
  · have k : 6 * d < n + 5 ∨ n + 1 < 2 * d := by
      rcases h with h | h
      · left
        have : ((6 * d : ℕ) : ℚ) < ((n + 5 : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      · right
        have : ((n + 1 : ℕ) : ℚ) < ((2 * d : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
    have : (wI n P F Q AP AF AQ d : ℚ) ≤ 0 := by exact_mod_cast w1 k
    linarith
  · have k1 : n < 6 * d + 1 := by
      have : ((n : ℕ) : ℚ) < ((6 * d + 1 : ℕ) : ℚ) := by push_cast; linarith [h.1]
      exact_mod_cast this
    have k2 : 2 * d < n + 3 := by
      have : ((2 * d : ℕ) : ℚ) < ((n + 3 : ℕ) : ℚ) := by push_cast; linarith [h.2]
      exact_mod_cast this
    have : (0 : ℚ) ≤ (wI n P F Q AP AF AQ d : ℚ) := by exact_mod_cast w2 ⟨k1, k2⟩
    linarith

/-! ### Optimality of `x̂_n` -/

lemma xhat'_eq {n : ℕ} (hn : n ≠ 3) :
    xhat' n = xt n (Pc n) (Fc n) (Qc n) (aP12 (n % 18)) (aF12 (n % 18)) (aQ12 (n % 18)) := by
  simp [xhat', hn]

/-- For `n ≥ 7`, `x̂_n` is optimal: it and `y_n` are best replies to each other. -/
lemma opt_ge7 {n : ℕ} (h7 : 7 ≤ n) : IsOpt1 n (xhat' n) := by
  obtain ⟨⟨h1, h2, h3, -, hP, hF, hQ, hZ⟩, hB⟩ := fits (by omega : 4 ≤ n)
  rw [xhat'_eq (by omega)]
  exact opt_of_reply (by omega) (xt_isFirst h1 h2 h3 hP hF hQ) (xt_reply h7 hP hF hQ (hB h7))
    (yn_reply_xt hZ)

/-- The payoff depends only on the strategies at the cards `1, …, n`. -/
lemma payoff_congr {n : ℕ} {x x' : First ℚ} (y : Second ℚ)
    (h : ∀ c ∈ Icc 1 n, x.bet c = x'.bet c ∧ x.call c = x'.call c ∧ x.fold c = x'.fold c) :
    payoff n (1 : ℚ) x y = payoff n 1 x' y := by
  unfold payoff
  refine sum_congr rfl fun c hc => sum_congr rfl fun d _ => ?_
  obtain ⟨h1, h2, h3⟩ := h c hc
  simp only [dealPayoff, h1, h2, h3]

/-- For `n = 3, …, 6`, `x̂_n` is the strategy `Kuhn.xhat n` on the cards. -/
lemma agree_small {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) :
    ∀ c ∈ Icc 1 n, (xhat' n).bet c = (xhat n).bet c ∧ (xhat' n).call c = (xhat n).call c ∧
      (xhat' n).fold c = (xhat n).fold c := by
  intro c hc
  obtain ⟨hc1, hc2⟩ := mem_Icc.1 hc
  interval_cases n
  · simp [xhat']
  all_goals
    interval_cases c <;>
    simp [xhat', xt, Pc, Fc, Qc, p0, f0, q0, aP12, aF12, aQ12, ind, xhat, xhatBet, xhatCall] <;>
    norm_num

lemma opt_small {n : ℕ} (h3 : 3 ≤ n) (h6 : n ≤ 6) : IsOpt1 n (xhat' n) := by
  obtain ⟨hx, hg⟩ := theorem4_xhat (K := ℚ) h3 h6
  have ha := agree_small h3 h6
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := ha c hc
    rw [e1, e2, e3]; exact hx c hc
  · rw [payoff_congr y ha]; exact hg y hy

/-! ### Main results -/

/-- Theorem `thm:value1`, the first player: for every `n ≥ 3`, `x̂_n` is a strategy and guarantees
`N(n)` over the `n(n-1)` deals against every strategy of the second player. -/
theorem xhat_isOpt {n : ℕ} (hn : 3 ≤ n) : IsOpt1 n (xhat' n) := by
  rcases le_or_gt 7 n with h | h
  · exact opt_ge7 h
  · exact opt_small hn (by omega)

theorem xhat_isFirst' {n : ℕ} (hn : 3 ≤ n) : IsFirst n (xhat' n) := (xhat_isOpt hn).1

theorem xhat_guarantee {n : ℕ} (hn : 3 ≤ n) (y : Second ℚ) (hy : IsSecond n y) :
    N1 n ≤ payoff n 1 (xhat' n) y := (xhat_isOpt hn).2 y hy

/-- Theorem `thm:value1`: for the bet 1 and every `n ≥ 3`, `x̂_n` and `y_n` are optimal: `x̂_n`
guarantees `N(n)` against every strategy of the second player, `y_n` holds the first player to
`N(n)` against every strategy of the first, and the payoff of the pair is `N(n)`. -/
theorem xhat_optimal {n : ℕ} (hn : 3 ≤ n) :
    IsFirst n (xhat' n) ∧ IsSecond n (yn n (1 : ℚ)) ∧
      (∀ y, IsSecond n y → N1 n ≤ payoff n 1 (xhat' n) y) ∧
      (∀ x : First ℚ, IsFirst n x → payoff n 1 x (yn n 1) ≤ N1 n) ∧
      payoff n 1 (xhat' n) (yn n 1) = N1 n := by
  obtain ⟨hx, hg⟩ := xhat_isOpt hn
  obtain ⟨hy, hu⟩ := yn_opt hn
  exact ⟨hx, hy, hg, hu, le_antisymm (hu _ hx) (hg _ hy)⟩

/-! ### Theorem `thm:first1`: `x̂_n` does not randomise for `r = 1, 11, 13` -/

lemma xt_pure_eq {n P F Q : ℕ} (h1 : 1 ≤ P) (h2 : P < F) (h3 : F < Q) :
    xt n P F Q 12 0 0 = blk n P F Q := by
  unfold xt blk
  congr 1 <;> funext c <;> simp only [ind] <;> split_ifs <;> first | (exfalso; omega) | norm_num

/-- For `n = 18ℓ + r ≥ 3` with `r = 1`, `11` or `13`, `x̂_n` bets with the lowest `p` cards, checks
and folds with the next `q`, checks and calls with the next `s` and bets with the highest `t`, where
`(p, q, s, t)` is `(2ℓ, 4ℓ+1, 6ℓ, 6ℓ)`, `(2ℓ+1, 4ℓ+3, 6ℓ+4, 6ℓ+3)` or `(2ℓ+1, 4ℓ+4, 6ℓ+5, 6ℓ+3)`. -/
theorem xhat_blocks {n : ℕ} (hn : 3 ≤ n) :
    (n % 18 = 1 → 2 * (n / 18) + (4 * (n / 18) + 1) + 6 * (n / 18) + 6 * (n / 18) = n ∧
      xhat' n = blk n (2 * (n / 18)) (2 * (n / 18) + (4 * (n / 18) + 1))
        (2 * (n / 18) + (4 * (n / 18) + 1) + 6 * (n / 18))) ∧
    (n % 18 = 11 → (2 * (n / 18) + 1) + (4 * (n / 18) + 3) + (6 * (n / 18) + 4) +
        (6 * (n / 18) + 3) = n ∧
      xhat' n = blk n (2 * (n / 18) + 1) ((2 * (n / 18) + 1) + (4 * (n / 18) + 3))
        ((2 * (n / 18) + 1) + (4 * (n / 18) + 3) + (6 * (n / 18) + 4))) ∧
    (n % 18 = 13 → (2 * (n / 18) + 1) + (4 * (n / 18) + 4) + (6 * (n / 18) + 5) +
        (6 * (n / 18) + 3) = n ∧
      xhat' n = blk n (2 * (n / 18) + 1) ((2 * (n / 18) + 1) + (4 * (n / 18) + 4))
        ((2 * (n / 18) + 1) + (4 * (n / 18) + 4) + (6 * (n / 18) + 5))) := by
  refine ⟨fun h => ⟨by omega, ?_⟩, fun h => ⟨by omega, ?_⟩, fun h => ⟨by omega, ?_⟩⟩ <;>
  · rw [xhat'_eq (by omega)]
    simp only [Pc, Fc, Qc, h, p0, f0, q0, aP12, aF12, aQ12]
    rw [xt_pure_eq (by omega) (by omega) (by omega)]
    congr 1 <;> omega

/-- Theorem `thm:first1`, the strategies: for `n ≡ 1, 11, 13 (mod 18)` the strategy `x̂_n` does not
randomise and is optimal. -/
theorem xhat_pure {n : ℕ} (hn : 3 ≤ n) (h : n % 18 = 1 ∨ n % 18 = 11 ∨ n % 18 = 13) :
    IsPure1 n (xhat' n) ∧ IsOpt1 n (xhat' n) := by
  refine ⟨?_, xhat_isOpt hn⟩
  obtain ⟨b1, b2, b3⟩ := xhat_blocks hn
  rcases h with h | h | h
  · rw [(b1 h).2]; exact blk_pure (by omega) (by omega)
  · rw [(b2 h).2]; exact blk_pure (by omega) (by omega)
  · rw [(b3 h).2]; exact blk_pure (by omega) (by omega)

end KNGaps.KuhnXhatThm
