import KuhnLean.LimRand.Immune
import KuhnLean.LimRand.Integrality
import KuhnLean.LimRand.First

/-!
# The bet 1 with `k` equally likely outcomes (Theorem `thm:p1`, Corollary `cor:p1`)

For the bet 1 and `r = n mod 18`:
* `thm_p1 : ThmP1`: the first player has an optimal strategy with `k` outcomes (equivalently,
  `V₁(n;k) = V(n)`) if and only if `r ∈ {1, 11, 13}`; or `r ∈ {7, 15}` and `k ≥ 2`; or
  `r ∈ {3, 5, 9, 17}` and `3 ∣ k`; or `r ∈ {0, 4, 8}` and `4 ∣ k`; or `r` is another even
  remainder and `12 ∣ k`;
* `cor_p1 : CorP1`: the corollary read off from it.

The proof follows the paper. Sufficiency: the pure optimal strategies of the earlier paper
(`Kuhn.theorem5`, made real by `LimRand.Immune.coin_of_pure`); the family `x(u)` with
`u = ⌈k/3⌉/k` (`LimRand.Immune.xuCoin_opt`); the strategy `x̂_n`, whose probabilities lie in
`{0, 1/3, 2/3, 1}` (`xhat_behav`); and for even `n`, Theorem `thm:first`(c) with the formulas
`eq:pieven` (`pieven`). Necessity: `Kuhn.theorem5` for `k = 1` (through `pure_real_to_rat`, a
real optimal strategy without randomisation gives a rational one), Lemma `lem:integrality` for
`r ∈ {3, 5, 9, 17}`, and Theorem `thm:first`(c) for even `n`.

The helpers on coin strategies (`behav1_play`, `coinSet_one_sub`, `optX_castF`, `xhat_behav`)
are also used for Theorem `thm:known` in `Known.lean`.
-/

namespace LimRand.Bet1

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis KNGaps.KuhnWorthBets
open LimRand.Integrality LimRand.Immune LimRand.First

/-! ## Sets of probabilities -/

lemma behav1_mono {n : ℕ} {S T : Set ℝ} (h : S ⊆ T) {x : First ℝ} (hx : Behav1 n S x) :
    Behav1 n T x := fun c hc => by
  obtain ⟨s, hs, t, ht, e⟩ := hx c hc
  exact ⟨s, h hs, t, h ht, e⟩

lemma val_mem_coinSet (k : Coin) (p : ℝ) : k.val p ∈ coinSet p := by
  cases k <;> simp [Coin.val, coinSet]

/-- A coin strategy at the bias `p` has its probabilities in `{0, p, 1 - p, 1}`. -/
lemma behav1_play (n : ℕ) (x : CoinFirst) (p : ℝ) : Behav1 n (coinSet p) (x.play p) :=
  fun c _ => ⟨_, val_mem_coinSet (x.bet c) p, _, val_mem_coinSet (x.call c) p, rfl, rfl, rfl⟩

lemma coinSet_one_sub (p : ℝ) : coinSet (1 - p) = coinSet p := by
  ext t
  simp only [coinSet, sub_sub_cancel, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma coinSet_sub_grid {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : p ∈ grid k) : coinSet p ⊆ grid k := by
  obtain ⟨j, hj, rfl⟩ := hp
  have kne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rintro t (rfl | rfl | rfl | rfl)
  · exact zero_mem_grid k
  · exact ⟨j, hj, rfl⟩
  · exact ⟨k - j, Nat.sub_le _ _, by rw [Nat.cast_sub hj]; field_simp⟩
  · exact one_mem_grid hk

lemma grid_mono {a k : ℕ} (hk : 1 ≤ k) (h : a ∣ k) : grid a ⊆ grid k := by
  obtain ⟨m, rfl⟩ := h
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hk
    · exact hm
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at hk
    · exact ha
  rintro t ⟨j, hj, rfl⟩
  have ane : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have mne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact ⟨j * m, Nat.mul_le_mul_right m hj, by push_cast; field_simp⟩

lemma one_third_grid : coinSet (1 / 3) ⊆ grid 3 :=
  coinSet_sub_grid (by norm_num) ⟨1, by norm_num, by norm_num⟩

/-! ## From rational strategies to real ones -/

/-- A strategy of the second player with rational probabilities, read with real ones. -/
def castS (y : Second ℚ) : Second ℝ := ⟨fun d => y.call d, fun d => y.bet d⟩

lemma payoff_cast (n : ℕ) (x : First ℚ) (y : Second ℚ) :
    payoff n 1 (castF x) (castS y) = ((payoff n 1 x y : ℚ) : ℝ) := by
  simp only [payoff, dealPayoff, showdown, castF, castS]
  push_cast
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  split_ifs <;> push_cast <;> ring

/-- A rational strategy that is optimal (it guarantees `N(n)` against every rational strategy)
is optimal over the reals. -/
theorem optX_castF {n : ℕ} (hn : 1 ≤ n) {xq : First ℚ} (ho : IsOpt1 n xq) :
    OptX n 1 (castF xq) := by
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨b0, k0, f0, hs⟩ := ho.1 c hc
    simp only [castF]
    exact ⟨by exact_mod_cast b0, by exact_mod_cast k0, by exact_mod_cast f0, by exact_mod_cast hs⟩
  · rw [valueSum_one hn]
    refine le_trans ?_ (Mn_le_payoff (castF xq) hy)
    have h1 := ho.2 _ (bestY_isSecond (β := (1 : ℚ)) xq)
    rw [payoff_bestY] at h1
    rw [payoff_castF, ← N1_cast]
    simp only [Mn_castF]
    rw [← Rat.cast_sum, ← Rat.cast_add]
    exact_mod_cast h1

lemma grid_one {t : ℝ} (h : t ∈ grid 1) : t = 0 ∨ t = 1 := by
  obtain ⟨j, hj, rfl⟩ := h
  interval_cases j <;> simp

/-- A real optimal strategy with probabilities 0 and 1 gives a rational one, so that
`Kuhn.theorem5` applies: then `n ≡ 1, 11` or `13 (mod 18)`. -/
theorem pure_real_to_rat {n : ℕ} (hn : 3 ≤ n) {x : First ℝ} (hb : Behav1 n (grid 1) x)
    (ho : OptX n 1 x) : n % 18 = 1 ∨ n % 18 = 11 ∨ n % 18 = 13 := by
  classical
  have hv : ∀ c ∈ Icc 1 n, (x.bet c = 0 ∨ x.bet c = 1) ∧ (x.call c = 0 ∨ x.call c = 1) ∧
      (x.fold c = 0 ∨ x.fold c = 1) := by
    intro c hc
    obtain ⟨s, hs, t, ht, e1, e2, e3⟩ := hb c hc
    rw [e1, e2, e3]
    rcases grid_one hs with rfl | rfl <;> rcases grid_one ht with rfl | rfl <;> norm_num
  let xq : First ℚ := ⟨fun c => if x.bet c = 1 then 1 else 0,
    fun c => if x.call c = 1 then 1 else 0, fun c => if x.fold c = 1 then 1 else 0⟩
  have hag : ∀ c ∈ Icc 1 n, x.bet c = (castF xq).bet c ∧ x.call c = (castF xq).call c ∧
      x.fold c = (castF xq).fold c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hv c hc
    simp only [castF, xq]
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | h <;> simp [h]
    · rcases h2 with h | h <;> simp [h]
    · rcases h3 with h | h <;> simp [h]
  refine (theorem5 hn).1 ⟨xq, fun c hc => ?_, fun c hc => ?_, fun y hy => ?_⟩
  · simp only [xq]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
  · obtain ⟨e1, e2, e3⟩ := hag c hc
    obtain ⟨b0, k0, f0, hs⟩ := ho.1 c hc
    rw [e1, e2, e3] at *
    simp only [castF] at b0 k0 f0 hs
    exact ⟨by exact_mod_cast b0, by exact_mod_cast k0, by exact_mod_cast f0, by exact_mod_cast hs⟩
  · have hy' : IsSecond n (castS y) := fun d hd => by
      obtain ⟨a1, a2, a3, a4⟩ := hy d hd
      simp only [castS]
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3,
        by exact_mod_cast a4⟩
    have h := ho.2 _ hy'
    rw [valueSum_one (by omega), payoff_congr hag (fun _ _ => ⟨rfl, rfl⟩), payoff_cast,
      ← N1_cast] at h
    exact_mod_cast h

/-! ## The strategy `x̂_n` for `r ∈ {3, 5, 9, 17}` -/

open KNGaps.KuhnXhat KNGaps.KuhnXhatThm in
lemma behav_xt {n P F Q AP AF : ℕ} {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hP : (AP : ℝ) / 12 ∈ S) (hF : (AF : ℝ) / 12 ∈ S) (h1P : 1 ≤ P) (hPF : P < F)
    (hFQ : F < Q) : Behav1 n S (castF (xt n P F Q AP AF 0)) := by
  intro c hc0
  obtain ⟨c1, c2⟩ := mem_Icc.1 hc0
  simp only [castF, xt, ind]
  rcases lt_trichotomy c P with hc | rfl | hc
  · refine ⟨1, h1, 0, h0, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | (push_cast; ring)
  · refine ⟨(AP : ℝ) / 12, hP, 0, h0, ?_, ?_, ?_⟩ <;> split_ifs <;>
      first | omega | (push_cast; ring)
  rcases lt_trichotomy c F with hc' | rfl | hc'
  · refine ⟨0, h0, 0, h0, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | (push_cast; ring)
  · refine ⟨0, h0, (AF : ℝ) / 12, hF, ?_, ?_, ?_⟩ <;> split_ifs <;>
      first | omega | (push_cast; ring)
  by_cases hq : c ≤ Q
  · refine ⟨0, h0, 1, h1, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | (push_cast; ring)
  · refine ⟨1, h1, 0, h0, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | (push_cast; ring)

open KNGaps.KuhnXhat KNGaps.KuhnXhatThm in
/-- For `n ≡ 3, 5, 9, 17 (mod 18)` the strategy `x̂_n` of the earlier paper has its behavioural
probabilities in `{0, 1/3, 2/3, 1}` and is optimal. -/
theorem xhat_behav {n : ℕ} (hn : 3 ≤ n)
    (h : n % 18 = 3 ∨ n % 18 = 5 ∨ n % 18 = 9 ∨ n % 18 = 17) :
    Behav1 n (coinSet (1 / 3)) (castF (xhat' n)) ∧ OptX n 1 (castF (xhat' n)) := by
  refine ⟨?_, optX_castF (by omega) (xhat_isOpt hn)⟩
  have m0 : (0 : ℝ) ∈ coinSet (1 / 3) := by simp [coinSet]
  have m1 : (1 : ℝ) ∈ coinSet (1 / 3) := by simp [coinSet]
  have m3 : (1 / 3 : ℝ) ∈ coinSet (1 / 3) := by simp [coinSet]
  by_cases h3 : n = 3
  · subst h3
    intro c hc
    obtain ⟨c1, c2⟩ := mem_Icc.1 hc
    simp only [xhat', ↓reduceIte]
    interval_cases c
    · exact ⟨0, m0, 0, m0, by simp [castF, xhat, xhatBet, xhatCall]⟩
    · exact ⟨0, m0, 1 / 3, m3, by norm_num [castF, xhat, xhatBet, xhatCall]⟩
    · exact ⟨0, m0, 1, m1, by norm_num [castF, xhat, xhatBet, xhatCall]⟩
  have e : xhat' n = xt n (Pc n) (Fc n) (Qc n) (aP12 (n % 18)) (aF12 (n % 18)) 0 := by
    simp only [xhat', h3, ↓reduceIte]
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  rw [e]
  simp only [Pc, Fc, Qc]
  rcases h with h | h | h | h <;> rw [h] <;> simp only [p0, f0, q0, aP12, aF12] <;>
    refine behav_xt m0 m1 ?_ ?_ (by omega) (by omega) (by omega) <;> norm_num [coinSet]

/-! ## Even `n`: the formulas `eq:pieven` -/

lemma floor_mu_one {n : ℕ} (hn : 1 ≤ n) : ⌊mu n (1 : ℝ)⌋₊ = (n - 1) / 6 := by
  have e : mu n (1 : ℝ) = ((n - 1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by
    unfold mu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, Nat.floor_div_eq_div]

lemma floor_nu_one {n : ℕ} (hn : 1 ≤ n) : ⌊nu n (1 : ℝ)⌋₊ = (n - 1) / 2 := by
  have e : nu n (1 : ℝ) = ((n - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    unfold nu; rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, Nat.floor_div_eq_div]

/-- The formulas `eq:pieven` for the bet 1 and even `n ≥ 4`: `d₁ = ⌈(n-1)/6⌉`, `d₂ = n/2 + 1`,
`σ = (n + 1 + 2d₁)/4`, `π = (n - 3 + 2d₁)/12 = (σ - 1)/3` and `n - θ = 3π`. -/
theorem pieven {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) :
    dc1 n (1 : ℝ) = (n + 4) / 6 ∧ dc2 n (1 : ℝ) = n / 2 + 1 ∧
    sig n (1 : ℝ) = ((n : ℝ) + 1 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 4 ∧
    piK n (1 : ℝ) = ((n : ℝ) - 3 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 12 ∧
    piK n (1 : ℝ) = (sig n (1 : ℝ) - 1) / 3 ∧ tht n (1 : ℝ) = (n : ℝ) - 3 * piK n 1 ∧
    (dc2 n (1 : ℝ) : ℝ) = (n : ℝ) / 2 + 1 := by
  have h1 : dc1 n (1 : ℝ) = (n + 4) / 6 := by unfold dc1; rw [floor_mu_one (by omega)]; omega
  have h2 : dc2 n (1 : ℝ) = n / 2 + 1 := by unfold dc2; rw [floor_nu_one (by omega)]; omega
  obtain ⟨-, e1, e2⟩ := dc_cast (β := (1 : ℝ)) one_pos (show 1 ≤ n by omega)
  have hd2 : (dc2 n (1 : ℝ) : ℝ) = (n : ℝ) / 2 + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [h2, show 2 * m / 2 = m by omega]
    push_cast; ring
  have es : sig n (1 : ℝ) = ((n : ℝ) + 1 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 4 := by
    unfold sig; rw [← e2, hd2, e1]; ring
  have et : tht n (1 : ℝ) = 2 * ((n : ℝ) / 2 + 1) - 1 - sig n 1 := by
    unfold tht; rw [← e2, hd2]
  have ep : piK n (1 : ℝ) = ((n : ℝ) - 3 + 2 * (dc1 n (1 : ℝ) : ℝ)) / 12 := by
    unfold piK; rw [et, es]; ring
  refine ⟨h1, h2, es, ep, by rw [ep, es]; ring, by rw [et, ep, es]; ring, hd2⟩

lemma deck0_even {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) : Deck0 n 1 := by
  by_cases h7 : 7 ≤ n
  · exact Or.inl ⟨one_pos, by rw [Families.n0_one]; exact_mod_cast h7⟩
  · exact Or.inr ⟨rfl, by omega⟩

lemma fract_mu_pos {n : ℕ} (he : n % 2 = 0) : 0 < Int.fract (mu n (1 : ℝ)) := by
  refine fract_pos_of fun z hz => ?_
  rw [Families.mu_one] at hz
  have h' : (n : ℝ) - 1 = 6 * z := by rw [← hz]; ring
  have h'' : (n : ℤ) - 1 = 6 * z := by exact_mod_cast h'
  omega

lemma fract_nu_pos {n : ℕ} (he : n % 2 = 0) : 0 < Int.fract (nu n (1 : ℝ)) := by
  refine fract_pos_of fun z hz => ?_
  rw [Families.nu_one] at hz
  have h' : (n : ℝ) - 1 = 2 * z := by rw [← hz]; ring
  have h'' : (n : ℤ) - 1 = 2 * z := by exact_mod_cast h'
  omega

lemma whole_div12 (k g : ℕ) : Whole k ((g : ℝ) / 12) ↔ 12 ∣ k * g := by
  constructor
  · rintro ⟨z, hz⟩
    have h : ((k * g : ℕ) : ℤ) = 12 * z := by
      have : ((k * g : ℕ) : ℝ) = 12 * z := by push_cast; rw [← hz]; ring
      exact_mod_cast this
    have : (12 : ℤ) ∣ ((k * g : ℕ) : ℤ) := ⟨z, h⟩
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : ((k * g : ℕ) : ℝ) = 12 * m := by exact_mod_cast hm
    push_cast at this ⊢
    linear_combination this / 12

lemma dvd12_iff {k g : ℕ} (hg : g % 2 = 1) : 12 ∣ k * g ↔ 4 ∣ k ∧ (3 ∣ k ∨ 3 ∣ g) := by
  constructor
  · intro h
    have h4 : 4 ∣ k * g := dvd_trans (by norm_num) h
    have h3 : 3 ∣ k * g := dvd_trans (by norm_num) h
    have cop : Nat.Coprime 4 g := by
      have : Nat.Coprime 2 g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      simpa using Nat.Coprime.pow_left 2 this
    exact ⟨cop.dvd_of_dvd_mul_right h4, (Nat.Prime.dvd_mul Nat.prime_three).1 h3⟩
  · rintro ⟨h4, h3 | h3⟩
    · have : 4 * 3 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h3
      exact dvd_mul_of_dvd_left this g
    · exact (mul_dvd_mul h4 h3 : 4 * 3 ∣ k * g)

/-- Even `n`: by Theorem `thm:first`(c), `k` outcomes suffice exactly when `kπ` is whole, which is
the condition of Theorem `thm:p1`. -/
theorem even_iff {n k : ℕ} (hn : 3 ≤ n) (he : n % 2 = 0) (hk : 1 ≤ k) :
    (∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) ↔ P1cond (n % 18) k := by
  have hn4 : 4 ≤ n := by omega
  obtain ⟨h1, -, -, hp, hps, -⟩ := pieven hn4 he
  rw [(thm_first_c n 1 (deck0_even hn4 he) (fract_mu_pos he) (fract_nu_pos he) k hk).1]
  have hg : ((n - 3 + 2 * dc1 n (1 : ℝ) : ℕ) : ℝ) = (n : ℝ) - 3 + 2 * (dc1 n (1 : ℝ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hpi : piK n (1 : ℝ) = ((n - 3 + 2 * dc1 n (1 : ℝ) : ℕ) : ℝ) / 12 := by rw [hg, hp]
  have hsig : sig n (1 : ℝ) = 3 * piK n 1 + 1 := by rw [hps]; ring
  have key : ((∃ a : ℤ, (k : ℝ) * piK n 1 = a) ∧ (∃ b : ℤ, (k : ℝ) * sig n 1 = b)) ↔
      Whole k (piK n 1) := by
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨z, hz⟩ := h
    refine ⟨3 * z + k, ?_⟩
    rw [hsig]
    push_cast
    rw [← hz]
    ring
  rw [key, hpi, whole_div12, dvd12_iff (by rw [h1]; omega), h1]
  unfold P1cond
  omega

/-! ## Odd `n` -/

/-- For `r ∈ {3, 5, 9, 17}`, Lemma `lem:integrality`: `N(n)` has denominator 3, and `k²N(n)` must
be whole, so `3 ∣ k`. -/
theorem three_dvd_of {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (h : n % 18 = 3 ∨ n % 18 = 5 ∨ n % 18 = 9 ∨ n % 18 = 17)
    (hx : ∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) : 3 ∣ k := by
  have hd : (0 < (1 : ℝ) ∧ n0 (1 : ℝ) ≤ (n : ℝ)) ∨ ((1 : ℝ) = 1 ∧ 3 ≤ n) := Or.inr ⟨rfl, hn⟩
  have e := (V1k_eq_V_iff hk hd).2 hx
  obtain ⟨z, hz⟩ := (lem_integrality 1 1 1 one_pos one_pos (by norm_num) n k hk).2.2.1 e
  rw [V_mul' hd, valueSum_one (by omega)] at hz
  have h6 : n % 6 = 3 ∨ n % 6 = 5 := by omega
  have hκ : (kappa1 (n % 6) : ℝ) = 1 / 3 := by
    rcases h6 with h6 | h6 <;> rw [h6] <;> norm_num [kappa1]
  simp only [N1, hκ] at hz
  have hz' : (k : ℤ) ^ 2 * (6 - ((n * (n + 1) : ℕ) : ℤ)) = 18 * z := by
    have : ((k : ℝ) ^ 2 * (6 - ((n * (n + 1) : ℕ) : ℝ))) = 18 * z := by
      rw [← hz]; push_cast; ring
    exact_mod_cast this
  have hm : (n * (n + 1)) % 18 = 12 ∨ (n * (n + 1)) % 18 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases h with h | h | h | h <;> rw [h] <;> norm_num
  have hq := Nat.div_add_mod (n * (n + 1)) 18
  set m := n * (n + 1)
  set q : ℤ := ((m / 18 : ℕ) : ℤ) with hqdef
  have hmz : (m : ℤ) = 18 * q + ((m % 18 : ℕ) : ℤ) := by rw [hqdef]; exact_mod_cast hq.symm
  have h3 : (3 : ℤ) ∣ (k : ℤ) ^ 2 * (3 * q + 1) ∨ (3 : ℤ) ∣ (k : ℤ) ^ 2 * (1 - 3 * q) := by
    rcases hm with hm | hm <;> rw [hm] at hmz <;> push_cast at hmz <;> rw [hmz] at hz'
    · exact Or.inl ⟨-z, Int.eq_of_mul_eq_mul_left (show (-6 : ℤ) ≠ 0 by norm_num)
        (by linear_combination hz')⟩
    · exact Or.inr ⟨z, Int.eq_of_mul_eq_mul_left (show (6 : ℤ) ≠ 0 by norm_num)
        (by linear_combination hz')⟩
  have hk3 : (3 : ℤ) ∣ (k : ℤ) ^ 2 := by
    rcases h3 with h3 | h3 <;> rcases Int.prime_three.dvd_or_dvd h3 with h3 | h3
    · exact h3
    · omega
    · exact h3
    · omega
  have := Int.prime_three.dvd_of_dvd_pow hk3
  omega

/-- Odd `n`: Theorem `thm:p1` from the pure strategies, the family `x(u)` and `x̂_n`. -/
theorem odd_iff {n k : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (hk : 1 ≤ k) :
    (∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) ↔ P1cond (n % 18) k := by
  rcases (show (n % 18 = 1 ∨ n % 18 = 11 ∨ n % 18 = 13) ∨ (n % 18 = 7 ∨ n % 18 = 15) ∨
      (n % 18 = 3 ∨ n % 18 = 5 ∨ n % 18 = 9 ∨ n % 18 = 17) by omega) with h | h | h
  · have hc : P1cond (n % 18) k := Or.inl h
    simp only [hc, iff_true]
    obtain ⟨xq, hp, hq⟩ := (theorem5 hn).2 h
    obtain ⟨x, hx⟩ := coin_of_pure (by omega) hp hq
    exact ⟨x.play 0, behav1_mono (coinSet_sub_grid hk (zero_mem_grid k)) (behav1_play n x 0),
      hx 0⟩
  · have hc : P1cond (n % 18) k ↔ 2 ≤ k := by unfold P1cond; omega
    rw [hc]
    constructor
    · rintro ⟨x, hb, hx⟩
      by_contra h2
      obtain rfl : k = 1 := by omega
      have := pure_real_to_rat hn hb hx
      omega
    · intro h2
      have kpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hj1 : k ≤ 3 * ((k + 2) / 3) := by omega
      have hj2 : 4 * ((k + 2) / 3) ≤ 3 * k := by omega
      have hj1' : (k : ℝ) ≤ 3 * (((k + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hj1
      have hj2' : 4 * (((k + 2) / 3 : ℕ) : ℝ) ≤ 3 * k := by exact_mod_cast hj2
      have u1 : 1 / 3 ≤ (((k + 2) / 3 : ℕ) : ℝ) / k := by rw [le_div_iff₀ kpos]; linarith
      have u2 : (((k + 2) / 3 : ℕ) : ℝ) / k ≤ 3 / 4 := by rw [div_le_iff₀ kpos]; linarith
      exact ⟨(xuCoin n).play ((((k + 2) / 3 : ℕ) : ℝ) / k),
        behav1_mono (coinSet_sub_grid hk ⟨(k + 2) / 3, by omega, rfl⟩) (behav1_play n _ _),
        xuCoin_opt (by omega) hn u2 (by linarith) (fun _ => u1)⟩
  · have hc : P1cond (n % 18) k ↔ 3 ∣ k := by unfold P1cond; omega
    rw [hc]
    refine ⟨three_dvd_of hn hk h, fun h3 => ?_⟩
    obtain ⟨hb, hx⟩ := xhat_behav hn h
    exact ⟨_, behav1_mono (one_third_grid.trans (grid_mono hk h3)) hb, hx⟩

/-- Theorem `thm:p1`, the second equivalence: an optimal strategy with `k` outcomes exists if and
only if the condition on `n mod 18` and `k` holds. -/
theorem exists_iff {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (∃ x, Behav1 n (grid k) x ∧ OptX n 1 x) ↔ P1cond (n % 18) k := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact even_iff hn he hk
  · exact odd_iff hn ho hk

/-- **Theorem `thm:p1`.** For the bet 1, `n ≥ 3` and `k ≥ 1`: `V₁(n;k) = V(n)`, and equally the
existence of an optimal strategy of the first player with `k` equally likely outcomes, holds if
and only if `r = n mod 18` is 1, 11 or 13; or `r ∈ {7, 15}` and `k ≥ 2`; or `r ∈ {3, 5, 9, 17}`
and `3 ∣ k`; or `r ∈ {0, 4, 8}` and `4 ∣ k`; or `r ∈ {2, 6, 10, 12, 14, 16}` and `12 ∣ k`. -/
theorem thm_p1 : ThmP1 := by
  intro n k hn hk
  rw [V1k_eq_V_iff hk (Or.inr ⟨rfl, hn⟩)]
  exact ⟨exists_iff hn hk, exists_iff hn hk⟩

/-- **Corollary `cor:p1`.** For the bet 1 and `n ≥ 3`: a fair coin suffices for the first player
if and only if `n ≡ 1, 7, 11, 13, 15 (mod 18)`, that is, if and only if `N(n)` is whole; a die
(six outcomes) if and only if `n` is odd; twelve outcomes always; for even `n` no odd number of
outcomes suffices, and four outcomes suffice if and only if `n ≡ 0, 4, 8 (mod 18)`. -/
theorem cor_p1 : CorP1 := by
  intro n hn
  refine ⟨?_, (N1_int_iff n).symm, ?_, ?_, ?_, ?_⟩
  · rw [exists_iff hn (by norm_num)]; unfold P1cond; omega
  · rw [exists_iff hn (by norm_num)]; unfold P1cond; omega
  · exact (exists_iff hn (by norm_num)).2 (by unfold P1cond; omega)
  · intro he k hk hx
    have := (exists_iff hn (by omega)).1 hx
    unfold P1cond at this
    omega
  · intro he
    rw [exists_iff hn (by norm_num)]
    unfold P1cond
    omega

end LimRand.Bet1
