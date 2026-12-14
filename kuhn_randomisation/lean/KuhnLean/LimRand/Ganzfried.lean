import KuhnLean.LimRand.GanzfriedDefs

/-!
# Ganzfried's strategies for the bet 1 are optimal (Proposition `prop:ganzfried`)

The strategies `gzSecond n` and `gzFirst n` of `GanzfriedDefs.lean`, which Ganzfried stated for
the bet 1 and every `n ≥ 3`, are optimal; the second player's strategy is `y_n`; the first
player's strategy is `x̂_n` exactly when `n` is even or `n ≡ 1, 7 (mod 18)`, and it uses no
randomisation exactly when `n ≡ 1 (mod 18)`.

Method.
* The second player: `gzSecond n` and `y_n` agree card by card (`gzSecond_eq`), and `y_n` is
  optimal (`KNGaps.KuhnAllMain.cor_all1`).
* The first player, even `n`: `gzFirst n` is `x̂_n` card by card (`gz_even_xhat`), which is
  optimal (`KNGaps.KuhnXhatThm.xhat_isOpt`).
* The first player, odd `n ≥ 7`: the cut-off ratio of `gzCall` reduces to "fold with the next
  `⌊q/3⌋` cards above `j = ⌊m/6⌋ + 1`, randomise with one, call with the rest" (`gz_odd_xs`), so
  that `gzFirst n` is a strategy `xs` of the same shape as `x̂_n` (three cards `P < F < Q`), with
  probabilities that are multiples of `1/9`. As in `KNGaps/KuhnXhat.lean`, `xs` uses only best
  actions against `y_n` (Lemma 2 of K1, `Kuhn.his`) and `y_n` uses only best replies against
  `xs` (the signs of `9 z(d)` and `9 w(d)`, written as integers and checked by `omega` for every
  `ℓ` and every card, one lemma per odd residue of `n` mod 18), so they form a saddle point.
* `n = 3, 5`: the guarantee is computed exactly (`decide +kernel`).
* Rational strategies are transferred to real ones through the best pure reply (`optX_of_isOpt1`).
-/

namespace LimRand.Ganzfried

open Kuhn Finset KNGaps.KuhnXhat KNGaps.KuhnXhatThm

/-! ### Strategies of the shape of `x̂_n` with probabilities in multiples of `1/9` -/

/-- The strategy with cards `P < F < Q` and probabilities `a_P = AP/9`, `a_F = AF/9`,
`a_Q = AQ/9`: `KNGaps.KuhnXhat.xt` with the denominator 9 in place of 12. -/
def xs (n P F Q AP AF AQ : ℕ) : First ℚ where
  bet := fun c => ind 0 (P - 1) c + (AP : ℚ) / 9 * ind (P - 1) P c +
    (AQ : ℚ) / 9 * ind (Q - 1) Q c + ind Q n c
  call := fun c => (AF : ℚ) / 9 * ind (F - 1) F c + ind F (Q - 1) c +
    (1 - (AQ : ℚ) / 9) * ind (Q - 1) Q c
  fold := fun c => (1 - (AP : ℚ) / 9) * ind (P - 1) P c + ind P (F - 1) c +
    (1 - (AF : ℚ) / 9) * ind (F - 1) F c

/-- `9 z(d)`. -/
def zJ (n P Q AP AQ d : ℕ) : ℤ :=
  (9 * H n 0 (P - 1) d + AP * H n (P - 1) P d + AQ * H n (Q - 1) Q d + 9 * H n Q n d) -
    3 * (9 * L 0 (P - 1) d + AP * L (P - 1) P d + AQ * L (Q - 1) Q d + 9 * L Q n d)

/-- `9 w(d)`. -/
def wJ (n P F Q AP AF AQ d : ℕ) : ℤ :=
  ((AF * H n (F - 1) F d + 9 * H n F (Q - 1) d + (9 - (AQ : ℤ)) * H n (Q - 1) Q d) -
    (AF * L (F - 1) F d + 9 * L F (Q - 1) d + (9 - (AQ : ℤ)) * L (Q - 1) Q d)) -
    2 * ((9 - (AP : ℤ)) * H n (P - 1) P d + 9 * H n P (F - 1) d +
      (9 - (AF : ℤ)) * H n (F - 1) F d)

lemma zz_xs (n P F Q AP AF AQ d : ℕ) :
    9 * zz n (1 : ℚ) (xs n P F Q AP AF AQ) d = (zJ n P Q AP AQ d : ℚ) := by
  unfold zz xs
  simp only [hi_add, lo_add, hi_mul, lo_mul, hi_ind, lo_ind]
  unfold zJ H L
  push_cast; ring

lemma ww_xs (n P F Q AP AF AQ d : ℕ) :
    9 * ww n (1 : ℚ) (xs n P F Q AP AF AQ) d = (wJ n P F Q AP AF AQ d : ℚ) := by
  unfold ww xs
  simp only [hi_add, lo_add, hi_mul, lo_mul, hi_ind, lo_ind]
  unfold wJ H L
  push_cast; ring

lemma xs_isFirst {n P F Q AP AF AQ : ℕ} (h1 : 1 ≤ P) (h2 : P < F) (h3 : F < Q)
    (hP : AP ≤ 9) (hF : AF ≤ 9) (hQ : AQ ≤ 9) : IsFirst n (xs n P F Q AP AF AQ) := by
  have hP' : (AP : ℚ) ≤ 9 := by exact_mod_cast hP
  have hF' : (AF : ℚ) ≤ 9 := by exact_mod_cast hF
  have hQ' : (AQ : ℚ) ≤ 9 := by exact_mod_cast hQ
  have hP0 : (0 : ℚ) ≤ AP := Nat.cast_nonneg _
  have hF0 : (0 : ℚ) ≤ AF := Nat.cast_nonneg _
  have hQ0 : (0 : ℚ) ≤ AQ := Nat.cast_nonneg _
  intro c hc
  have hc' := mem_Icc.1 hc
  simp only [xs, ind]
  split_ifs <;> first | (exfalso; omega) |
    (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | ring1 | linarith)

lemma xs_bet_pos {n P F Q AP AF AQ c : ℕ} (h : 0 < (xs n P F Q AP AF AQ).bet c) :
    (0 < c ∧ c ≤ P - 1) ∨ (c = P ∧ 0 < AP) ∨ (c = Q ∧ 0 < AQ) ∨ Q < c := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3, k4⟩ := hn
  have e2 : (AP : ℚ) / 9 * ind (P - 1) P c = 0 := by
    rcases Nat.eq_zero_or_pos AP with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e3 : (AQ : ℚ) / 9 * ind (Q - 1) Q c = 0 := by
    rcases Nat.eq_zero_or_pos AQ with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e1 : ind 0 (P - 1) c = 0 := by rw [ind_zero (by omega)]
  have e4 : ind Q n c = 0 := by rw [ind_zero (by omega)]
  change 0 < ind 0 (P - 1) c + (AP : ℚ) / 9 * ind (P - 1) P c +
    (AQ : ℚ) / 9 * ind (Q - 1) Q c + ind Q n c at h
  rw [e1, e2, e3, e4] at h
  norm_num at h

lemma xs_call_pos {n P F Q AP AF AQ c : ℕ} (hQ : AQ ≤ 9)
    (h : 0 < (xs n P F Q AP AF AQ).call c) :
    (c = F ∧ 0 < AF) ∨ (F < c ∧ c ≤ Q - 1) ∨ (c = Q ∧ AQ < 9) := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3⟩ := hn
  have e1 : (AF : ℚ) / 9 * ind (F - 1) F c = 0 := by
    rcases Nat.eq_zero_or_pos AF with hA | hA
    · simp [hA]
    · rw [ind_zero (by omega)]; ring
  have e3 : (1 - (AQ : ℚ) / 9) * ind (Q - 1) Q c = 0 := by
    rcases lt_or_eq_of_le hQ with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e2 : ind F (Q - 1) c = 0 := by rw [ind_zero (by omega)]
  change 0 < (AF : ℚ) / 9 * ind (F - 1) F c + ind F (Q - 1) c +
    (1 - (AQ : ℚ) / 9) * ind (Q - 1) Q c at h
  rw [e1, e2, e3] at h
  norm_num at h

lemma xs_fold_pos {n P F Q AP AF AQ c : ℕ} (hP : AP ≤ 9) (hF : AF ≤ 9)
    (h : 0 < (xs n P F Q AP AF AQ).fold c) :
    (c = P ∧ AP < 9) ∨ (P < c ∧ c ≤ F - 1) ∨ (c = F ∧ AF < 9) := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3⟩ := hn
  have e1 : (1 - (AP : ℚ) / 9) * ind (P - 1) P c = 0 := by
    rcases lt_or_eq_of_le hP with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e3 : (1 - (AF : ℚ) / 9) * ind (F - 1) F c = 0 := by
    rcases lt_or_eq_of_le hF with hA | hA
    · rw [ind_zero (by omega)]; ring
    · simp [hA]
  have e2 : ind P (F - 1) c = 0 := by rw [ind_zero (by omega)]
  change 0 < (1 - (AP : ℚ) / 9) * ind (P - 1) P c + ind P (F - 1) c +
    (1 - (AF : ℚ) / 9) * ind (F - 1) F c at h
  rw [e1, e2, e3] at h
  norm_num at h

/-- The signs of `z(d)` and `w(d)` that make `y_n` a best reply (as `KNGaps.KuhnXhat.ZW`). -/
def ZW9 (n P F Q AP AF AQ d : ℕ) : Prop :=
  (n + 2 < 3 * d → zJ n P Q AP AQ d ≤ 0) ∧ (3 * d < n + 5 → 0 ≤ zJ n P Q AP AQ d) ∧
    (6 * d < n + 5 ∨ n + 1 < 2 * d → wJ n P F Q AP AF AQ d ≤ 0) ∧
    (n < 6 * d + 1 ∧ 2 * d < n + 3 → 0 ≤ wJ n P F Q AP AF AQ d)

/-- The cards are ordered, the probabilities are probabilities, and `y_n` is a best reply. -/
def Fits9 (n P F Q AP AF AQ : ℕ) : Prop :=
  1 ≤ P ∧ P < F ∧ F < Q ∧ Q ≤ n ∧ AP ≤ 9 ∧ AF ≤ 9 ∧ AQ ≤ 9 ∧
    ∀ d, 1 ≤ d → d ≤ n → ZW9 n P F Q AP AF AQ d

/-- Each action of the strategy is used only where it is a best action against `y_n` (as
`KNGaps.KuhnXhat.FitsB`). -/
def FitsB9 (n P F Q AP AF AQ : ℕ) : Prop :=
  (∀ c, 1 ≤ c → c ≤ n → ((0 < c ∧ c ≤ P - 1) ∨ (c = P ∧ 0 < AP) ∨ (c = Q ∧ 0 < AQ) ∨ Q < c) →
      c ≤ (n - 1) / 6 + 1 ∨ n < c + (n - 1) / 2) ∧
    (∀ c, 1 ≤ c → c ≤ n → ((c = F ∧ 0 < AF) ∨ (F < c ∧ c ≤ Q - 1) ∨ (c = Q ∧ AQ < 9)) →
      (n - 1) / 6 + 2 ≤ c) ∧
    (∀ c, 1 ≤ c → c ≤ n → ((c = P ∧ AP < 9) ∨ (P < c ∧ c ≤ F - 1) ∨ (c = F ∧ AF < 9)) →
      c + (n - 1) / 2 < n)

/-- The strategy uses only best actions against `y_n`. -/
lemma xs_reply {n P F Q AP AF AQ : ℕ} (h7 : 7 ≤ n) (hP : AP ≤ 9) (hF : AF ≤ 9) (hQ : AQ ≤ 9)
    (hB : FitsB9 n P F Q AP AF AQ) :
    ∀ c ∈ Icc 1 n,
      (0 < (xs n P F Q AP AF AQ).bet c → Mx n (1 : ℚ) (yn n 1) c ≤ WB n (1 : ℚ) (yn n 1) c) ∧
      (0 < (xs n P F Q AP AF AQ).call c → Mx n (1 : ℚ) (yn n 1) c ≤ WK n (1 : ℚ) (yn n 1) c) ∧
      (0 < (xs n P F Q AP AF AQ).fold c → Mx n (1 : ℚ) (yn n 1) c ≤ WF n (1 : ℚ) (yn n 1) c) := by
  intro c hc
  have hyp := hyp_of_le (one_pos (α := ℚ)) (n0_le h7)
  have ey : yn n (1 : ℚ) = yS n (mu n 1) (nu n 1) (lam n 1) := by simp only [yn, yS]
  rw [ey]
  obtain ⟨k0, kB, kK, kF⟩ := his hyp hc
  rw [floor_mu (by omega), floor_nu (by omega)] at k0 kB kK kF
  have hc' := mem_Icc.1 hc
  obtain ⟨b1, b2, b3⟩ := hB
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [k0, kB (b1 c hc'.1 hc'.2 (xs_bet_pos h))]
  · rw [k0, kK (b2 c hc'.1 hc'.2 (xs_call_pos hQ h))]
  · rw [k0, kF (b3 c hc'.1 hc'.2 (xs_fold_pos hP hF h))]

/-- `y_n` uses only best replies against the strategy. -/
lemma yn_reply_xs {n P F Q AP AF AQ : ℕ} (hZ : ∀ d, 1 ≤ d → d ≤ n → ZW9 n P F Q AP AF AQ d) :
    ∀ d ∈ Icc 1 n, (0 < (yn n (1 : ℚ)).call d → zz n 1 (xs n P F Q AP AF AQ) d ≤ 0) ∧
      ((yn n (1 : ℚ)).call d < 1 → 0 ≤ zz n 1 (xs n P F Q AP AF AQ) d) ∧
      (0 < (yn n (1 : ℚ)).bet d → ww n 1 (xs n P F Q AP AF AQ) d ≤ 0) ∧
      ((yn n (1 : ℚ)).bet d < 1 → 0 ≤ ww n 1 (xs n P F Q AP AF AQ) d) := by
  refine yn_reply (Lc := ((n : ℚ) + 2) / 3) (μ := ((n : ℚ) - 1) / 6) (Hb := ((n : ℚ) + 1) / 2)
    (by unfold lam; ring) (by unfold mu; ring) (by unfold nu; ring) fun d hd => ?_
  have hd' := mem_Icc.1 hd
  obtain ⟨z1, z2, w1, w2⟩ := hZ d hd'.1 hd'.2
  have ez := zz_xs n P F Q AP AF AQ d
  have ew := ww_xs n P F Q AP AF AQ d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have k : n + 2 < 3 * d := by
      have : ((n + 2 : ℕ) : ℚ) < ((3 * d : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have : (zJ n P Q AP AQ d : ℚ) ≤ 0 := by exact_mod_cast z1 k
    linarith
  · have k : 3 * d < n + 5 := by
      have : ((3 * d : ℕ) : ℚ) < ((n + 5 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have : (0 : ℚ) ≤ (zJ n P Q AP AQ d : ℚ) := by exact_mod_cast z2 k
    linarith
  · have k : 6 * d < n + 5 ∨ n + 1 < 2 * d := by
      rcases h with h | h
      · left
        have : ((6 * d : ℕ) : ℚ) < ((n + 5 : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      · right
        have : ((n + 1 : ℕ) : ℚ) < ((2 * d : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
    have : (wJ n P F Q AP AF AQ d : ℚ) ≤ 0 := by exact_mod_cast w1 k
    linarith
  · have k1 : n < 6 * d + 1 := by
      have : ((n : ℕ) : ℚ) < ((6 * d + 1 : ℕ) : ℚ) := by push_cast; linarith [h.1]
      exact_mod_cast this
    have k2 : 2 * d < n + 3 := by
      have : ((2 * d : ℕ) : ℚ) < ((n + 3 : ℕ) : ℚ) := by push_cast; linarith [h.2]
      exact_mod_cast this
    have : (0 : ℚ) ≤ (wJ n P F Q AP AF AQ d : ℚ) := by exact_mod_cast w2 ⟨k1, k2⟩
    linarith

/-- A strategy of the shape `xs` that fits is optimal for `n ≥ 7`. -/
lemma xs_opt {n P F Q AP AF AQ : ℕ} (h7 : 7 ≤ n) (hA : Fits9 n P F Q AP AF AQ)
    (hB : FitsB9 n P F Q AP AF AQ) : IsOpt1 n (xs n P F Q AP AF AQ) := by
  obtain ⟨h1, h2, h3, -, hP, hF, hQ, hZ⟩ := hA
  exact opt_of_reply (by omega) (xs_isFirst h1 h2 h3 hP hF hQ) (xs_reply h7 hP hF hQ hB)
    (yn_reply_xs hZ)

/-! ### The data of Ganzfried's first player for odd `n` -/

/-- `j = ⌊m/6⌋ + 1` (`= d₁`), with `m = n - 1`. -/
def oJ (n : ℕ) : ℕ := (n - 1) / 6 + 1
/-- `9 q/3`, nine times the folds above `j`: `3 (n - j) - m`. -/
def oN9 (n : ℕ) : ℕ := 3 * (n - oJ n) - (n - 1)
/-- The card `P = ⌊m/9⌋ + 1` and `9 a_P = 9 {m/9}`. -/
def oP (n : ℕ) : ℕ := (n - 1) / 9 + 1
def oAP (n : ℕ) : ℕ := (n - 1) % 9
/-- The card `F = j + ⌊q/3⌋ + 1`, where the folds end, and `9 a_F = 9 (1 - {q/3})`. -/
def oF (n : ℕ) : ℕ := oJ n + oN9 n / 9 + 1
def oAF (n : ℕ) : ℕ := 9 - oN9 n % 9
/-- The card `Q = ⌊2m/3⌋ + 2` and `9 a_Q = 9 (1 - {2m/3})`. -/
def oQ (n : ℕ) : ℕ := 2 * (n - 1) / 3 + 2
def oAQ (n : ℕ) : ℕ := 9 - 3 * (2 * (n - 1) % 3)

set_option maxHeartbeats 4000000 in
lemma ocase1 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 1) :
    Fits9 (18 * ℓ + 1) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 0 9 9 ∧
      FitsB9 (18 * ℓ + 1) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 0 9 9 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata1 (ℓ : ℕ) :
    oP (18 * ℓ + 1) = 2 * ℓ + 1 ∧ oF (18 * ℓ + 1) = 6 * ℓ + 2 ∧
      oQ (18 * ℓ + 1) = 12 * ℓ + 2 ∧ oAP (18 * ℓ + 1) = 0 ∧
      oAF (18 * ℓ + 1) = 9 ∧ oAQ (18 * ℓ + 1) = 9 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase3 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 3) :
    Fits9 (18 * ℓ + 3) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 3) 2 5 6 ∧
      FitsB9 (18 * ℓ + 3) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 3) 2 5 6 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata3 (ℓ : ℕ) :
    oP (18 * ℓ + 3) = 2 * ℓ + 1 ∧ oF (18 * ℓ + 3) = 6 * ℓ + 2 ∧
      oQ (18 * ℓ + 3) = 12 * ℓ + 3 ∧ oAP (18 * ℓ + 3) = 2 ∧
      oAF (18 * ℓ + 3) = 5 ∧ oAQ (18 * ℓ + 3) = 6 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase5 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 5) :
    Fits9 (18 * ℓ + 5) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 4 1 3 ∧
      FitsB9 (18 * ℓ + 5) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 4) 4 1 3 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata5 (ℓ : ℕ) :
    oP (18 * ℓ + 5) = 2 * ℓ + 1 ∧ oF (18 * ℓ + 5) = 6 * ℓ + 2 ∧
      oQ (18 * ℓ + 5) = 12 * ℓ + 4 ∧ oAP (18 * ℓ + 5) = 4 ∧
      oAF (18 * ℓ + 5) = 1 ∧ oAQ (18 * ℓ + 5) = 3 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase7 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 7) :
    Fits9 (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 6 9 9 ∧
      FitsB9 (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 6 9 9 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata7 (ℓ : ℕ) :
    oP (18 * ℓ + 7) = 2 * ℓ + 1 ∧ oF (18 * ℓ + 7) = 6 * ℓ + 4 ∧
      oQ (18 * ℓ + 7) = 12 * ℓ + 6 ∧ oAP (18 * ℓ + 7) = 6 ∧
      oAF (18 * ℓ + 7) = 9 ∧ oAQ (18 * ℓ + 7) = 9 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase9 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 9) :
    Fits9 (18 * ℓ + 9) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 7) 8 5 6 ∧
      FitsB9 (18 * ℓ + 9) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 7) 8 5 6 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata9 (ℓ : ℕ) :
    oP (18 * ℓ + 9) = 2 * ℓ + 1 ∧ oF (18 * ℓ + 9) = 6 * ℓ + 4 ∧
      oQ (18 * ℓ + 9) = 12 * ℓ + 7 ∧ oAP (18 * ℓ + 9) = 8 ∧
      oAF (18 * ℓ + 9) = 5 ∧ oAQ (18 * ℓ + 9) = 6 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase11 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 11) :
    Fits9 (18 * ℓ + 11) (2 * ℓ + 2) (6 * ℓ + 4) (12 * ℓ + 8) 1 1 3 ∧
      FitsB9 (18 * ℓ + 11) (2 * ℓ + 2) (6 * ℓ + 4) (12 * ℓ + 8) 1 1 3 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata11 (ℓ : ℕ) :
    oP (18 * ℓ + 11) = 2 * ℓ + 2 ∧ oF (18 * ℓ + 11) = 6 * ℓ + 4 ∧
      oQ (18 * ℓ + 11) = 12 * ℓ + 8 ∧ oAP (18 * ℓ + 11) = 1 ∧
      oAF (18 * ℓ + 11) = 1 ∧ oAQ (18 * ℓ + 11) = 3 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase13 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 13) :
    Fits9 (18 * ℓ + 13) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 3 9 9 ∧
      FitsB9 (18 * ℓ + 13) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 10) 3 9 9 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata13 (ℓ : ℕ) :
    oP (18 * ℓ + 13) = 2 * ℓ + 2 ∧ oF (18 * ℓ + 13) = 6 * ℓ + 6 ∧
      oQ (18 * ℓ + 13) = 12 * ℓ + 10 ∧ oAP (18 * ℓ + 13) = 3 ∧
      oAF (18 * ℓ + 13) = 9 ∧ oAQ (18 * ℓ + 13) = 9 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase15 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 15) :
    Fits9 (18 * ℓ + 15) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 11) 5 5 6 ∧
      FitsB9 (18 * ℓ + 15) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 11) 5 5 6 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata15 (ℓ : ℕ) :
    oP (18 * ℓ + 15) = 2 * ℓ + 2 ∧ oF (18 * ℓ + 15) = 6 * ℓ + 6 ∧
      oQ (18 * ℓ + 15) = 12 * ℓ + 11 ∧ oAP (18 * ℓ + 15) = 5 ∧
      oAF (18 * ℓ + 15) = 5 ∧ oAQ (18 * ℓ + 15) = 6 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
lemma ocase17 (ℓ : ℕ) (h7 : 7 ≤ 18 * ℓ + 17) :
    Fits9 (18 * ℓ + 17) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 7 1 3 ∧
      FitsB9 (18 * ℓ + 17) (2 * ℓ + 2) (6 * ℓ + 6) (12 * ℓ + 12) 7 1 3 := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun d hd1 hdn => ?_⟩,
    ⟨fun c h1 h2 h => by omega, fun c h1 h2 h => by omega, fun c h1 h2 h => by omega⟩⟩
  unfold ZW9 zJ wJ H L
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

lemma odata17 (ℓ : ℕ) :
    oP (18 * ℓ + 17) = 2 * ℓ + 2 ∧ oF (18 * ℓ + 17) = 6 * ℓ + 6 ∧
      oQ (18 * ℓ + 17) = 12 * ℓ + 12 ∧ oAP (18 * ℓ + 17) = 7 ∧
      oAF (18 * ℓ + 17) = 1 ∧ oAQ (18 * ℓ + 17) = 3 := by
  unfold oP oF oQ oAP oAF oAQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- For odd `n ≥ 7` the data fit. -/
lemma ofits {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) :
    Fits9 n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n) ∧
      FitsB9 n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n) := by
  obtain ⟨ℓ, r, hr, rfl⟩ : ∃ ℓ r, r < 18 ∧ n = 18 * ℓ + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  interval_cases r <;> try (exfalso; omega)
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata1 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase1 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata3 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase3 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata5 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase5 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata7 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase7 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata9 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase9 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata11 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase11 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata13 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase13 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata15 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase15 ℓ h7
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata17 ℓ
    rw [e1, e2, e3, e4, e5, e6]; exact ocase17 ℓ h7

/-! ### Odd `n`: the cut-off ratio of `gzCall` reduces to the shape `xs` -/

/-- The first player's checking probability summed over the cards `j < i ≤ c`. -/
def Sq (n c : ℕ) : ℚ := ∑ i ∈ Ioc (oJ n) c, (1 - (gzBet n i : ℚ))

lemma clamp_zero {v : ℚ} (h : v ≤ 0) : max 0 (min 1 v) = 0 := by
  rw [min_eq_right (by linarith), max_eq_left h]

lemma clamp_id {v : ℚ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : max 0 (min 1 v) = v := by
  rw [min_eq_right h1, max_eq_right h0]

lemma clamp_one {v : ℚ} (h : 1 ≤ v) : max 0 (min 1 v) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

lemma ofacts {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) :
    oP n ≤ oJ n ∧ oJ n < oF n ∧ oF n < oQ n ∧ oQ n ≤ n ∧
      3 * (oQ n - 1 - oJ n) + 2 * (n - 1) % 3 = oN9 n := by
  unfold oP oF oQ oN9 oJ
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma obet_mid {n : ℕ} (ho : n % 2 = 1) {i : ℕ} (h1 : oJ n < i) (h2 : i < oQ n) :
    (gzBet n i : ℚ) = 0 := by
  unfold oJ at h1; unfold oQ at h2
  rw [gzBet, ite_eq_left ho]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma obet_Q {n : ℕ} (ho : n % 2 = 1) : (gzBet n (oQ n) : ℚ) = 1 - fr (2 * (n - 1)) 3 := by
  unfold oQ
  rw [gzBet, ite_eq_left ho]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma obet_high {n : ℕ} (ho : n % 2 = 1) {i : ℕ} (h : oQ n < i) : (gzBet n i : ℚ) = 1 := by
  unfold oQ at h
  rw [gzBet, ite_eq_left ho]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma Sq_mid {n : ℕ} (ho : n % 2 = 1) {c : ℕ} (h2 : c < oQ n) :
    Sq n c = ((c - oJ n : ℕ) : ℚ) := by
  unfold Sq
  rw [sum_congr rfl fun i hi => by
    rw [obet_mid ho (mem_Ioc.1 hi).1 (lt_of_le_of_lt (mem_Ioc.1 hi).2 h2), sub_zero]]
  simp

lemma Sq_Q {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) :
    Sq n (oQ n) = ((oQ n - 1 - oJ n : ℕ) : ℚ) + fr (2 * (n - 1)) 3 := by
  have hf := ofacts h7 ho
  obtain ⟨k, hk⟩ : ∃ k, oQ n = k + 1 := ⟨oQ n - 1, by omega⟩
  have hS : Sq n (k + 1) = Sq n k + (1 - gzBet n (k + 1)) := by
    unfold Sq; exact sum_Ioc_succ_top (by omega) _
  rw [hk, hS, Sq_mid ho (by omega)]
  rw [show k + 1 - 1 - oJ n = k - oJ n by omega, ← hk, obet_Q ho]; ring

lemma Sq_n {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) : Sq n n = Sq n (oQ n) := by
  have hf := ofacts h7 ho
  unfold Sq
  rw [← sum_Ioc_consecutive _ (le_of_lt (hf.2.1.trans hf.2.2.1)) hf.2.2.2.1]
  have : ∑ i ∈ Ioc (oQ n) n, (1 - (gzBet n i : ℚ)) = 0 :=
    sum_eq_zero fun i hi => by rw [obet_high ho (mem_Ioc.1 hi).1, sub_self]
  rw [this, add_zero]

/-- The folds above `j`: `q/3 = ⌊q/3⌋ + {q/3}`, with `9 q/3 = oN9 n`. -/
lemma oFv {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) :
    Sq n n / 3 = ((oN9 n / 9 : ℕ) : ℚ) + ((oN9 n % 9 : ℕ) : ℚ) / 9 := by
  have hf := ofacts h7 ho
  rw [Sq_n h7 ho, Sq_Q h7 ho]
  unfold fr
  have e : ((3 * (oQ n - 1 - oJ n) + 2 * (n - 1) % 3 : ℕ) : ℚ) =
      9 * ((oN9 n / 9 : ℕ) : ℚ) + ((oN9 n % 9 : ℕ) : ℚ) := by
    rw [hf.2.2.2.2]; exact_mod_cast (Nat.div_add_mod (oN9 n) 9).symm
  push_cast at e ⊢
  linarith

lemma ocall_low {n : ℕ} (ho : n % 2 = 1) {c : ℕ} (h : c ≤ oJ n) : (gzCall n c : ℚ) = 0 := by
  rw [gzCall, ite_eq_left ho]; dsimp only; rw [ite_eq_left (show c ≤ (n - 1) / 6 + 1 from h)]

lemma ocall_eq {n : ℕ} (ho : n % 2 = 1) {c : ℕ} (h : oJ n < c) :
    (gzCall n c : ℚ) = max 0 (min 1 ((Sq n c - Sq n n / 3) / (1 - gzBet n c))) := by
  rw [gzCall, ite_eq_left ho]; dsimp only
  rw [ite_eq_right (show ¬ c ≤ (n - 1) / 6 + 1 by unfold oJ at h; omega)]; rfl

lemma gz_odd_bet {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) {c : ℕ} (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    (gzBet n c : ℚ) = (xs n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n)).bet c := by
  have hf := ofacts h7 ho
  have eP : oP n = (n - 1) / 9 + 1 := rfl
  have eQ : oQ n = 2 * (n - 1) / 3 + 2 := rfl
  have hs : 3 * (2 * (n - 1) % 3) ≤ 9 := by omega
  rw [gzBet, ite_eq_left ho]
  split_ifs <;>
    simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
      zero_add]
  all_goals simp only [fr, oAP, oAQ]; push_cast [Nat.cast_sub hs]; ring

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **The reduction.** For odd `n ≥ 7`, Ganzfried's first player folds with the cards up to
`j = ⌊m/6⌋ + 1` that do not bet, with the next `⌊q/3⌋` cards, randomises with one card and calls
with the rest: the first player plays the strategy `xs` with `P = ⌊m/9⌋ + 1`,
`F = j + ⌊q/3⌋ + 1` and `Q = ⌊2m/3⌋ + 2`. -/
theorem gz_odd_xs {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) {c : ℕ} (hc : c ∈ Icc 1 n) :
    (gzFirst n : First ℚ).bet c = (xs n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n)).bet c ∧
      (gzFirst n : First ℚ).call c =
        (xs n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n)).call c ∧
      (gzFirst n : First ℚ).fold c =
        (xs n (oP n) (oF n) (oQ n) (oAP n) (oAF n) (oAQ n)).fold c := by
  have hc' := mem_Icc.1 hc
  have hf := ofacts h7 ho
  have hb := gz_odd_bet h7 ho hc'.1 hc'.2
  have eP : oP n = (n - 1) / 9 + 1 := rfl
  have eQ : oQ n = 2 * (n - 1) / 3 + 2 := rfl
  have eF : oF n = oJ n + oN9 n / 9 + 1 := rfl
  have hAF : oAF n = 9 - oN9 n % 9 := rfl
  have hAQ : oAQ n = 9 - 3 * (2 * (n - 1) % 3) := rfl
  have hs : 3 * (2 * (n - 1) % 3) ≤ 9 := by omega
  have hb9 : oN9 n % 9 < 9 := Nat.mod_lt _ (by norm_num)
  show gzBet n c = _ ∧ (1 - gzBet n c) * gzCall n c = _ ∧ (1 - gzBet n c) * (1 - gzCall n c) = _
  refine ⟨hb, ?_⟩
  rcases (by omega : c ≤ oJ n ∨ (oJ n < c ∧ c < oQ n) ∨ c = oQ n ∨ oQ n < c) with
    h | ⟨h1, h2⟩ | h | h
  · rw [ocall_low ho h, hb]
    simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
      zero_add]
    split_ifs <;> first | (exfalso; omega) | (refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring)
  · rw [ocall_eq ho h1, obet_mid ho h1 h2, Sq_mid ho h2, oFv h7 ho, sub_zero, div_one]
    have hb0 : ((oN9 n % 9 : ℕ) : ℚ) ≤ 8 := by exact_mod_cast (by omega : oN9 n % 9 ≤ 8)
    have hb1 : (0 : ℚ) ≤ ((oN9 n % 9 : ℕ) : ℚ) := Nat.cast_nonneg _
    rcases (by omega : c < oF n ∨ c = oF n ∨ oF n < c) with h3 | h3 | h3
    · have : ((c - oJ n : ℕ) : ℚ) ≤ ((oN9 n / 9 : ℕ) : ℚ) := by exact_mod_cast (by omega)
      rw [clamp_zero (by linarith)]
      simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
        zero_add]
      refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring
    · have : ((c - oJ n : ℕ) : ℚ) = ((oN9 n / 9 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : c - oJ n = oN9 n / 9 + 1)
      rw [this, clamp_id (by linarith) (by linarith)]
      simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
        zero_add]
      rw [hAF, Nat.cast_sub hb9.le]; push_cast
      refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring
    · have : ((oN9 n / 9 : ℕ) : ℚ) + 2 ≤ ((c - oJ n : ℕ) : ℚ) := by
        exact_mod_cast (by omega : oN9 n / 9 + 2 ≤ c - oJ n)
      rw [clamp_one (by linarith)]
      simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
        zero_add]
      refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring
  · rw [h, obet_Q ho]
    unfold fr
    rcases Nat.eq_zero_or_pos (2 * (n - 1) % 3) with h0 | h0
    · rw [h0]
      simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
        zero_add]
      rw [hAQ, h0]; norm_num
    · rw [ocall_eq ho (hf.2.1.trans hf.2.2.1), Sq_Q h7 ho, oFv h7 ho, obet_Q ho]
      unfold fr
      have hs0 : (0 : ℚ) < ((2 * (n - 1) % 3 : ℕ) : ℚ) := by exact_mod_cast h0
      have hq : ((oN9 n / 9 : ℕ) : ℚ) + 1 ≤ ((oQ n - 1 - oJ n : ℕ) : ℚ) := by
        exact_mod_cast (by omega : oN9 n / 9 + 1 ≤ oQ n - 1 - oJ n)
      have hb0 : ((oN9 n % 9 : ℕ) : ℚ) ≤ 8 := by exact_mod_cast (by omega : oN9 n % 9 ≤ 8)
      rw [clamp_one]
      · simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
          zero_add]
        rw [hAQ, Nat.cast_sub hs]; push_cast
        refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring
      · rw [le_div_iff₀ (by push_cast; linarith)]
        push_cast; linarith
  · rw [obet_high ho h]
    simp (disch := omega) only [xs, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero, add_zero,
      zero_add]
    refine ⟨?_, ?_⟩ <;> (try trivial) <;> ring

/-! ### Optimality of Ganzfried's first player over `ℚ` -/

lemma isOpt1_of_guar {n : ℕ} {x : First ℚ} (hx : IsFirst n x)
    (h : N1 n ≤ payoff n 1 x never + ∑ d ∈ Icc 1 n, Mn n 1 x d) : IsOpt1 n x :=
  ⟨hx, fun _ hy => h.trans (Mn_le_payoff x hy)⟩

lemma isOpt1_congr {n : ℕ} {x x' : First ℚ} (hx : IsOpt1 n x')
    (h : ∀ c ∈ Icc 1 n, x.bet c = x'.bet c ∧ x.call c = x'.call c ∧ x.fold c = x'.fold c) :
    IsOpt1 n x := by
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := h c hc; rw [e1, e2, e3]; exact hx.1 c hc
  · rw [payoff_congr y h]; exact hx.2 y hy

lemma gz_odd_opt {n : ℕ} (h7 : 7 ≤ n) (ho : n % 2 = 1) : IsOpt1 n (gzFirst n : First ℚ) := by
  obtain ⟨hA, hB⟩ := ofits h7 ho
  exact isOpt1_congr (xs_opt h7 hA hB) fun c hc => gz_odd_xs h7 ho hc

/-- `n = 3`: the guarantee, computed exactly, is `N(3)`. -/
lemma gz3 : IsOpt1 3 (gzFirst 3 : First ℚ) :=
  isOpt1_of_guar (by unfold IsFirst; decide +kernel) (by decide +kernel)

/-- `n = 5`: the guarantee, computed exactly, is `N(5)`. -/
lemma gz5 : IsOpt1 5 (gzFirst 5 : First ℚ) :=
  isOpt1_of_guar (by unfold IsFirst; decide +kernel) (by decide +kernel)

set_option linter.unusedSimpArgs false in
lemma gz_even_agree {n P F Q AP AF AQ : ℕ} (he : n % 2 = 0) (hP : P = (n + 7) / 9)
    (hF : F = (n + 4) / 3) (hQ : Q = 2 * (n - 1) / 3 + 2) (h1 : 1 ≤ P) (h2 : P < F) (h3 : F < Q)
    (hAP : (AP : ℚ) / 12 = gzPL (n % 18))
    (hAF : (AF : ℚ) / 12 = if n % 6 = 4 then 1 / 4 else 3 / 4)
    (hAQ : (AQ : ℚ) / 12 = if n % 6 = 4 then 3 / 4 else 1 / 4) {c : ℕ} (hc : c ∈ Icc 1 n) :
    (gzFirst n : First ℚ).bet c = (xt n P F Q AP AF AQ).bet c ∧
      (gzFirst n : First ℚ).call c = (xt n P F Q AP AF AQ).call c ∧
      (gzFirst n : First ℚ).fold c = (xt n P F Q AP AF AQ).fold c := by
  have hc' := mem_Icc.1 hc
  have hne : ¬ n % 2 = 1 := by omega
  show gzBet n c = _ ∧ (1 - gzBet n c) * gzCall n c = _ ∧ (1 - gzBet n c) * (1 - gzCall n c) = _
  rw [gzBet, gzCall, ite_eq_right hne, ite_eq_right hne]
  subst hP hF hQ
  rcases (by omega : c < (n + 7) / 9 ∨ c = (n + 7) / 9 ∨ ((n + 7) / 9 < c ∧ c < (n + 4) / 3) ∨
    c = (n + 4) / 3 ∨ ((n + 4) / 3 < c ∧ c < 2 * (n - 1) / 3 + 2) ∨ c = 2 * (n - 1) / 3 + 2 ∨
    2 * (n - 1) / 3 + 2 < c) with h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [xt, ind, ite_eq_left, ite_eq_right, mul_one, mul_zero,
    add_zero, zero_add, hAP, hAF, hAQ]
  all_goals refine ⟨?_, ?_, ?_⟩ <;> (try trivial) <;> ring

lemma even_data {n : ℕ} (he : n % 2 = 0) (h4 : 4 ≤ n) :
    Pc n = (n + 7) / 9 ∧ Fc n = (n + 4) / 3 ∧ Qc n = 2 * (n - 1) / 3 + 2 ∧
      (aP12 (n % 18) : ℚ) / 12 = gzPL (n % 18) ∧
      (aF12 (n % 18) : ℚ) / 12 = (if n % 6 = 4 then 1 / 4 else 3 / 4) ∧
      (aQ12 (n % 18) : ℚ) / 12 = (if n % 6 = 4 then 3 / 4 else 1 / 4) := by
  obtain ⟨ℓ, r, hr, rfl⟩ : ∃ ℓ r, r < 18 ∧ n = 18 * ℓ + r :=
    ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
  have e1 : (18 * ℓ + r) / 18 = ℓ := by omega
  have e2 : (18 * ℓ + r) % 18 = r := by omega
  have e3 : (18 * ℓ + r) % 6 = r % 6 := by omega
  simp only [Pc, Fc, Qc, e1, e2, e3]
  interval_cases r <;> (try (exfalso; omega)) <;>
    exact ⟨by simp only [p0]; omega, by simp only [f0]; omega, by simp only [q0]; omega,
      by norm_num [aP12, gzPL], by norm_num [aF12], by norm_num [aQ12]⟩

/-- For even `n`, Ganzfried's first player is `x̂_n` on the cards: the cards `⌈m/9⌉`,
`⌈(n+2)/3⌉`, `⌊2m/3⌋ + 2` are `P`, `F`, `Q` of Table 2 of K1, with the probabilities `a_P`,
`a_F`, `a_Q`. -/
theorem gz_even_xhat {n : ℕ} (h4 : 4 ≤ n) (he : n % 2 = 0) :
    ∀ c ∈ Icc 1 n, (gzFirst n : First ℚ).bet c = (xhat' n).bet c ∧
      (gzFirst n : First ℚ).call c = (xhat' n).call c ∧
      (gzFirst n : First ℚ).fold c = (xhat' n).fold c := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := even_data he h4
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := fits h4
  rw [xhat'_eq (by omega)]
  exact fun c hc => gz_even_agree he e1 e2 e3 h1 h2 h3 e4 e5 e6 hc

/-- Ganzfried's first player guarantees `N(n)` (rational probabilities). -/
theorem gz_isOpt1 {n : ℕ} (hn : 3 ≤ n) : IsOpt1 n (gzFirst n : First ℚ) := by
  by_cases he : n % 2 = 0
  · exact isOpt1_congr (xhat_isOpt hn) (gz_even_xhat (by omega) he)
  · have ho : n % 2 = 1 := by omega
    rcases (by omega : n = 3 ∨ n = 5 ∨ 7 ≤ n) with rfl | rfl | h7
    · exact gz3
    · exact gz5
    · exact gz_odd_opt h7 ho

/-! ### From rational to real probabilities -/

/-- A strategy of the first player with rational probabilities, read with real ones. -/
def castF (x : First ℚ) : First ℝ := ⟨fun c => x.bet c, fun c => x.call c, fun c => x.fold c⟩

/-- A strategy of the second player with rational probabilities, read with real ones. -/
def castS (y : Second ℚ) : Second ℝ := ⟨fun d => y.call d, fun d => y.bet d⟩

lemma cast_payoff (n : ℕ) (x : First ℚ) (y : Second ℚ) :
    ((payoff n 1 x y : ℚ) : ℝ) = payoff n 1 (castF x) (castS y) := by
  simp only [payoff, dealPayoff, showdown, castF, castS]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  rfl

lemma castS_never : castS (never : Second ℚ) = never := by
  simp [castS, never]

lemma cast_Mn (n : ℕ) (x : First ℚ) (d : ℕ) :
    ((Mn n 1 x d : ℚ) : ℝ) = Mn n 1 (castF x) d := by
  simp only [Mn, zz, ww, hi, lo, castF]
  push_cast
  rfl

lemma cast_kappa {m : ℕ} (hm : m < 6) : ((kappa1 m : ℚ) : ℝ) = kappa1 m := by
  interval_cases m <;> norm_num [kappa1]

lemma cast_N1 (n : ℕ) : ((N1 n : ℚ) : ℝ) = N1 n := by
  unfold N1; push_cast; rw [cast_kappa (Nat.mod_lt _ (by norm_num))]

/-- A strategy with rational probabilities that guarantees `N(n)` against every strategy with
rational probabilities is optimal among strategies with real probabilities: its guarantee is
attained by a pure reply. -/
theorem optX_of_isOpt1 {n : ℕ} (hn : 3 ≤ n) {x : First ℚ} (hx : IsOpt1 n x) :
    OptX n 1 (castF x) := by
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨a, b, c', d⟩ := hx.1 c hc
    simp only [castF]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c', by exact_mod_cast d⟩
  · rw [valueSum_one (by omega)]
    have h1 := hx.2 _ (bestY_isSecond (n := n) (β := (1 : ℚ)) x)
    rw [payoff_bestY] at h1
    have h2 : ((N1 n : ℚ) : ℝ) ≤ ((payoff n 1 x never + ∑ d ∈ Icc 1 n, Mn n 1 x d : ℚ) : ℝ) := by
      exact_mod_cast h1
    rw [cast_N1] at h2
    push_cast [cast_payoff, cast_Mn, castS_never] at h2
    exact h2.trans (Mn_le_payoff _ hy)

lemma cast_fr (t k : ℕ) : ((fr t k : ℚ) : ℝ) = fr t k := by
  simp only [fr, Rat.cast_div, Rat.cast_natCast]

lemma cast_gzPL (r : ℕ) : ((gzPL r : ℚ) : ℝ) = gzPL r := by
  unfold gzPL
  split_ifs <;> norm_num

lemma cast_gzBet (n c : ℕ) : ((gzBet n c : ℚ) : ℝ) = gzBet n c := by
  unfold gzBet
  split_ifs <;> simp only [Rat.cast_one, Rat.cast_zero, Rat.cast_sub, cast_fr, cast_gzPL,
    Rat.cast_div, Rat.cast_ofNat]

lemma cast_gzCall (n c : ℕ) : ((gzCall n c : ℚ) : ℝ) = gzCall n c := by
  unfold gzCall
  dsimp only
  split_ifs <;> push_cast [cast_gzBet] <;> rfl

lemma gzFirst_cast (n : ℕ) : (gzFirst n : First ℝ) = castF (gzFirst n) := by
  simp only [gzFirst, castF, First.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext c <;> push_cast [cast_gzBet, cast_gzCall] <;> rfl

/-- Ganzfried's first player is optimal. -/
theorem gzFirst_opt {n : ℕ} (hn : 3 ≤ n) : OptX n 1 (gzFirst n : First ℝ) := by
  rw [gzFirst_cast]; exact optX_of_isOpt1 hn (gz_isOpt1 hn)

/-! ### The second player -/

lemma fr_nonneg' (t k : ℕ) : (0 : ℝ) ≤ fr t k := by unfold fr; positivity

lemma fr_lt_one' (t k : ℕ) (hk : 0 < k) : (fr t k : ℝ) < 1 := by
  unfold fr
  rw [div_lt_one (by exact_mod_cast hk)]
  exact_mod_cast Nat.mod_lt t hk

lemma ov_low {n A c : ℕ} {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hc : c ≤ n) :
    ov ((A : ℝ) + f) n c = if c ≤ A then 0 else if c = A + 1 then 1 - f else 1 := by
  have hc' : (c : ℝ) ≤ n := by exact_mod_cast hc
  unfold ov
  split_ifs with h1 h2
  · have h : (c : ℝ) ≤ A := by exact_mod_cast h1
    simp only [max_def, min_def]; split_ifs <;> linarith
  · have h : (c : ℝ) = A + 1 := by rw [h2]; push_cast; ring
    simp only [max_def, min_def]; split_ifs <;> linarith
  · have h : (A : ℝ) + 2 ≤ c := by exact_mod_cast (by omega : A + 2 ≤ c)
    simp only [max_def, min_def]; split_ifs <;> linarith

lemma ov_high {B c : ℕ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hc : 1 ≤ c) :
    ov 0 ((B : ℝ) + g) c = if c ≤ B then 1 else if c = B + 1 then g else 0 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  unfold ov
  split_ifs with h1 h2
  · have h : (c : ℝ) ≤ B := by exact_mod_cast h1
    simp only [max_def, min_def]; split_ifs <;> linarith
  · have h : (c : ℝ) = B + 1 := by rw [h2]; push_cast; ring
    simp only [max_def, min_def]; split_ifs <;> linarith
  · have h : (B : ℝ) + 2 ≤ c := by exact_mod_cast (by omega : B + 2 ≤ c)
    simp only [max_def, min_def]; split_ifs <;> linarith

/-- `(n - 1)/k = ⌊(n - 1)/k⌋ + {(n - 1)/k}`. -/
lemma nat_split {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) :
    ((n : ℝ) - 1) / k = (((n - 1) / k : ℕ) : ℝ) + fr (n - 1) k := by
  unfold fr
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have h2 : (k : ℝ) * (((n - 1) / k : ℕ) : ℝ) + (((n - 1) % k : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [← h1]; exact_mod_cast Nat.div_add_mod (n - 1) k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  linarith

/-- Ganzfried's second player is `y_n` on the cards. -/
theorem gzSecond_eq {n : ℕ} (hn : 3 ≤ n) : ∀ d ∈ Icc 1 n,
    (gzSecond n : Second ℝ).call d = (yn n 1).call d ∧
      (gzSecond n : Second ℝ).bet d = (yn n 1).bet d := by
  intro d hd
  have hd' := mem_Icc.1 hd
  have s3 := nat_split (k := 3) (by omega : 1 ≤ n) (by norm_num)
  have s6 := nat_split (k := 6) (by omega : 1 ≤ n) (by norm_num)
  have s2 := nat_split (k := 2) (by omega : 1 ≤ n) (by norm_num)
  push_cast at s3 s6 s2
  have ec : (n : ℝ) - lam n 1 = (((n - 1) / 3 + 1 : ℕ) : ℝ) + fr (n - 1) 3 := by
    unfold lam; push_cast; linarith
  have em : mu n (1 : ℝ) = (((n - 1) / 6 : ℕ) : ℝ) + fr (n - 1) 6 := by
    unfold mu; linarith
  have eh : (n : ℝ) - nu n 1 = (((n - 1) / 2 + 1 : ℕ) : ℝ) + fr (n - 1) 2 := by
    unfold nu; push_cast; linarith
  constructor
  · show _ = ov ((n : ℝ) - lam n 1) n d
    rw [ec, ov_low (fr_nonneg' _ _) (fr_lt_one' _ _ (by norm_num)) hd'.2]
    simp only [gzSecond]
  · show _ = ov 0 (mu n 1) d + ov ((n : ℝ) - nu n 1) n d
    rw [em, eh, ov_high (fr_nonneg' _ _) (fr_lt_one' _ _ (by norm_num)) hd'.1,
      ov_low (fr_nonneg' _ _) (fr_lt_one' _ _ (by norm_num)) hd'.2]
    simp only [gzSecond]
    split_ifs <;> first | (exfalso; omega) | ring

/-- Ganzfried's second player is optimal. -/
theorem gzSecond_opt {n : ℕ} (hn : 3 ≤ n) : OptY n 1 (gzSecond n : Second ℝ) := by
  have hy := (KNGaps.KuhnAllMain.cor_all1 hn).1.2
  have he := gzSecond_eq hn
  refine ⟨fun d hd => ?_, fun x hx => ?_⟩
  · obtain ⟨e1, e2⟩ := he d hd; rw [e1, e2]; exact hy.1 d hd
  · have : payoff n 1 x (gzSecond n) = payoff n 1 x (yn n 1) := by
      unfold payoff
      refine sum_congr rfl fun c _ => sum_congr rfl fun d hd => ?_
      obtain ⟨e1, e2⟩ := he d hd
      simp only [dealPayoff, e1, e2]
    rw [this]; exact hy.2 x hx

/-! ### When the first player's strategy is `x̂_n`, and when it randomises -/

lemma gzBet_oP {K : Type*} [Field K] [LinearOrder K] {n : ℕ} (ho : n % 2 = 1) :
    (gzBet n (oP n) : K) = fr (n - 1) 9 := by
  unfold oP
  rw [gzBet, ite_eq_left ho, ite_eq_right (by omega), ite_eq_left rfl]

set_option linter.unusedSimpArgs false in
/-- For odd `n ≢ 1, 7 (mod 18)`, the first player bets with card `⌊m/9⌋ + 1` with probability
`{m/9}`, while `x̂_n` does not. -/
lemma odd_differ {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (h1 : n % 18 ≠ 1) (h7 : n % 18 ≠ 7) :
    (gzFirst n : First ℚ).bet (oP n) ≠ (xhat' n).bet (oP n) := by
  show gzBet n (oP n) ≠ _
  rw [gzBet_oP ho]
  rcases (by omega : n = 3 ∨ 5 ≤ n) with rfl | h5
  · simp [xhat', xhat, xhatBet, oP, fr]
  · rw [xhat'_eq (by omega)]
    obtain ⟨ℓ, r, hr, rfl⟩ : ∃ ℓ r, r < 18 ∧ n = 18 * ℓ + r :=
      ⟨n / 18, n % 18, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 18).symm⟩
    have e1 : (18 * ℓ + r) / 18 = ℓ := by omega
    have e2 : (18 * ℓ + r) % 18 = r := by omega
    have e3 : (18 * ℓ + r - 1) % 9 = (r - 1) % 9 := by omega
    simp only [Pc, Fc, Qc, e1, e2, fr, e3, oP]
    interval_cases r <;> (try (exfalso; omega)) <;>
      simp (disch := omega) only [xt, ind, p0, q0, aP12, aQ12, ite_eq_left, ite_eq_right] <;>
      norm_num

set_option linter.unusedSimpArgs false in
lemma xs_xt_1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : ℕ} (hc : c ∈ Icc 1 (18 * ℓ + 1)) :
    (xs (18 * ℓ + 1) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 0 9 9).bet c =
        (xt (18 * ℓ + 1) (2 * ℓ) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0).bet c ∧
      (xs (18 * ℓ + 1) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 0 9 9).call c =
        (xt (18 * ℓ + 1) (2 * ℓ) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0).call c ∧
      (xs (18 * ℓ + 1) (2 * ℓ + 1) (6 * ℓ + 2) (12 * ℓ + 2) 0 9 9).fold c =
        (xt (18 * ℓ + 1) (2 * ℓ) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0).fold c := by
  have hc' := mem_Icc.1 hc
  rcases (by omega : c < 2 * ℓ ∨ c = 2 * ℓ ∨ c = 2 * ℓ + 1 ∨ (2 * ℓ + 1 < c ∧ c < 6 * ℓ + 1) ∨
    c = 6 * ℓ + 1 ∨ c = 6 * ℓ + 2 ∨ (6 * ℓ + 2 < c ∧ c < 12 * ℓ + 1) ∨ c = 12 * ℓ + 1 ∨
    c = 12 * ℓ + 2 ∨ 12 * ℓ + 2 < c) with h | h | h | h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [xs, xt, ind, ite_eq_left, ite_eq_right, mul_one,
    mul_zero, add_zero, zero_add]
  all_goals norm_num

set_option linter.unusedSimpArgs false in
lemma xs_xt_7 (ℓ : ℕ) {c : ℕ} (hc : c ∈ Icc 1 (18 * ℓ + 7)) :
    (xs (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 6 9 9).bet c =
        (xt (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0).bet c ∧
      (xs (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 6 9 9).call c =
        (xt (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0).call c ∧
      (xs (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 4) (12 * ℓ + 6) 6 9 9).fold c =
        (xt (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0).fold c := by
  have hc' := mem_Icc.1 hc
  rcases (by omega : c < 2 * ℓ + 1 ∨ c = 2 * ℓ + 1 ∨ (2 * ℓ + 1 < c ∧ c < 6 * ℓ + 3) ∨
    c = 6 * ℓ + 3 ∨ c = 6 * ℓ + 4 ∨ (6 * ℓ + 4 < c ∧ c < 12 * ℓ + 5) ∨ c = 12 * ℓ + 5 ∨
    c = 12 * ℓ + 6 ∨ 12 * ℓ + 6 < c) with h | h | h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [xs, xt, ind, ite_eq_left, ite_eq_right, mul_one,
    mul_zero, add_zero, zero_add]
  all_goals norm_num

/-- For even `n` and for `n ≡ 1, 7 (mod 18)`, Ganzfried's first player is `x̂_n` on the cards. -/
theorem gz_eq_xhat {n : ℕ} (hn : 3 ≤ n) (h : n % 2 = 0 ∨ n % 18 = 1 ∨ n % 18 = 7) :
    ∀ c ∈ Icc 1 n, (gzFirst n : First ℚ).bet c = (xhat' n).bet c ∧
      (gzFirst n : First ℚ).call c = (xhat' n).call c ∧
      (gzFirst n : First ℚ).fold c = (xhat' n).fold c := by
  rcases h with he | h1 | h7
  · exact gz_even_xhat (by omega) he
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, n = 18 * ℓ + 1 := ⟨n / 18, by omega⟩
    intro c hc
    obtain ⟨g1, g2, g3⟩ := gz_odd_xs (by omega) (by omega) hc
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata1 ℓ
    rw [e1, e2, e3, e4, e5, e6] at g1 g2 g3
    obtain ⟨x1, x2, x3⟩ := xs_xt_1 (by omega) hc
    have hx : xhat' (18 * ℓ + 1) = xt (18 * ℓ + 1) (2 * ℓ) (6 * ℓ + 1) (12 * ℓ + 1) 12 0 0 := by
      rw [xhat'_eq (by omega)]
      have a1 : (18 * ℓ + 1) / 18 = ℓ := by omega
      have a2 : (18 * ℓ + 1) % 18 = 1 := by omega
      rw [Pc, Fc, Qc, a1, a2]; rfl
    rw [hx]
    exact ⟨g1.trans x1, g2.trans x2, g3.trans x3⟩
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, n = 18 * ℓ + 7 := ⟨n / 18, by omega⟩
    intro c hc
    obtain ⟨g1, g2, g3⟩ := gz_odd_xs (by omega) (by omega) hc
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := odata7 ℓ
    rw [e1, e2, e3, e4, e5, e6] at g1 g2 g3
    obtain ⟨x1, x2, x3⟩ := xs_xt_7 ℓ hc
    have hx : xhat' (18 * ℓ + 7) =
        xt (18 * ℓ + 7) (2 * ℓ + 1) (6 * ℓ + 3) (12 * ℓ + 5) 8 0 0 := by
      rw [xhat'_eq (by omega)]
      have a1 : (18 * ℓ + 7) / 18 = ℓ := by omega
      have a2 : (18 * ℓ + 7) % 18 = 7 := by omega
      rw [Pc, Fc, Qc, a1, a2]; rfl
    rw [hx]
    exact ⟨g1.trans x1, g2.trans x2, g3.trans x3⟩

/-- Ganzfried's first player is `x̂_n` on the cards if and only if `n` is even or
`n ≡ 1, 7 (mod 18)`. -/
theorem gz_xhat_iff {n : ℕ} (hn : 3 ≤ n) :
    (∀ c ∈ Icc 1 n, (gzFirst n : First ℝ).bet c = (xhatR n).bet c ∧
        (gzFirst n : First ℝ).call c = (xhatR n).call c ∧
        (gzFirst n : First ℝ).fold c = (xhatR n).fold c) ↔
      (n % 2 = 0 ∨ n % 18 = 1 ∨ n % 18 = 7) := by
  rw [gzFirst_cast]
  simp only [castF, xhatR, Rat.cast_inj]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have ho : n % 2 = 1 := by omega
    exact odd_differ hn ho hne.2.1 hne.2.2
      (h (oP n) (mem_Icc.2 ⟨by unfold oP; omega, by unfold oP; omega⟩)).1
  · exact gz_eq_xhat hn

lemma gzPL_ne (r : ℕ) : (gzPL r : ℝ) ≠ 0 ∧ (gzPL r : ℝ) ≠ 1 := by
  unfold gzPL; split_ifs <;> norm_num

/-- Ganzfried's first player uses no randomisation if and only if `n ≡ 1 (mod 18)`. -/
theorem gz_pure_iff {n : ℕ} (hn : 3 ≤ n) : IsPure1 n (gzFirst n : First ℝ) ↔ n % 18 = 1 := by
  constructor
  · intro hp
    by_contra h
    by_cases he : n % 2 = 0
    · have hc : (n + 7) / 9 ∈ Icc 1 n := mem_Icc.2 ⟨by omega, by omega⟩
      have hb : (gzFirst n : First ℝ).bet ((n + 7) / 9) = gzPL (n % 18) := by
        show gzBet n _ = _
        rw [gzBet, ite_eq_right (by omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      rcases (hp _ hc).1 with h0 | h0 <;> rw [hb] at h0
      · exact (gzPL_ne _).1 h0
      · exact (gzPL_ne _).2 h0
    · have ho : n % 2 = 1 := by omega
      have hc : oP n ∈ Icc 1 n := mem_Icc.2 ⟨by unfold oP; omega, by unfold oP; omega⟩
      have hb : (gzFirst n : First ℝ).bet (oP n) = fr (n - 1) 9 := gzBet_oP ho
      have k1 : (1 : ℝ) ≤ ((n - 1) % 9 : ℕ) := by exact_mod_cast (by omega : 1 ≤ (n - 1) % 9)
      have k2 : (((n - 1) % 9 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : (n - 1) % 9 ≤ 8)
      rcases (hp _ hc).1 with h0 | h0 <;> rw [hb] at h0 <;> unfold fr at h0 <;>
        push_cast at h0 <;> field_simp at h0 <;> linarith
  · intro h1
    have hq := gz_eq_xhat hn (Or.inr (Or.inl h1))
    have hp := (xhat_pure hn (Or.inl h1)).1
    intro c hc
    rw [gzFirst_cast]
    obtain ⟨e1, e2, e3⟩ := hq c hc
    obtain ⟨p1, p2, p3⟩ := hp c hc
    simp only [castF, e1, e2, e3]
    rcases p1 with h | h <;> rcases p2 with h' | h' <;> rcases p3 with h'' | h'' <;>
      simp [h, h', h'']

/-- **Proposition `prop:ganzfried`.** For the bet 1 and every `n ≥ 3`: Ganzfried's strategy of the
second player is `y_n` on the cards and is optimal; Ganzfried's strategy of the first player is
optimal; it is `x̂_n` on the cards if and only if `n` is even or `n ≡ 1, 7 (mod 18)`; and it uses no
randomisation if and only if `n ≡ 1 (mod 18)`. -/
theorem prop_ganzfried : PropGanzfried := fun _ hn =>
  ⟨gzSecond_eq hn, gzSecond_opt hn, gzFirst_opt hn, gz_xhat_iff hn, gz_pure_iff hn⟩

end LimRand.Ganzfried
