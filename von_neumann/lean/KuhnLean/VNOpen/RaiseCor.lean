import KuhnLean.VNOpen.RaiseIdent

/-!
# Limit betting and pot-limit betting with any number of raises

The corollaries `oq:cor:limit` and `oq:cor:pot` of the paper *Solutions to twenty-eight problems on
von Neumann poker*. They specialise the theorem on alternating bids with any number of raises
(`VNOpen.Raise.RaiseStatement`) to two sequences of stakes; a game with `k` raises has `K = k + 1`
bets.

**Limit betting** with bets of size `B > 0`: the stakes are `s_ℓ = 1 + ℓ B` (`limitStakes`,
`stakes_limit`).

* `elements_limit`: `a_ℓ = ((1 + ℓ B) / (2 + (2 ℓ + 1) B))² < 1/4`.
* `value_limit`: the strategies of the theorem form an equilibrium with the payment
  `V_k(B) = B / ((2 + B)² (1 + g^{(k)}) + B)` (`limitV`), where `g^{(k)}` (`limitG`) is the finite
  continued fraction `a_1 / (1 + a_2 / (1 + ⋯ + a_k / 1))` (`cf`).
* `diff_limit`: `|V_{k+1}(B) - V_k(B)| ≤ 4^{-k}`.
* `order_limit`: the values converge, and `V_1 < V_3 < V_5 < ⋯ < V_∞ < ⋯ < V_4 < V_2 < V_0`.
* `cor_limit`: all this together.

**Pot-limit betting**: the stakes are `s_ℓ = 3^ℓ` (`potStakes`, `stakes_pot`).

* `elements_pot`: every `a_ℓ` equals `3/16`.
* `value_pot`: the strategies of the theorem form an equilibrium with the payment
  `1 / (9 + 8 g^{(k)})`, where `g^{(0)} = 0` and `g^{(k)} = (3/16) / (1 + g^{(k-1)})` (`potG`).
* `limit_pot`, `pot_limit_eq`, `approx_pot`: the values tend to
  `1 / (5 + 2 √7) = (2 √7 - 5) / 3 ≈ 0.09717`.
* `order_pot`: the values of pot-limit betting also converge geometrically and alternate around the
  limit.
* `cor_pot`: all this together.

Only the statements on the value (`value_limit`, `value_pot`, `cor_limit`, `cor_pot`) use the
theorem on raises, as the hypothesis `hR`; the other statements are about the numbers that occur in
it.

The convergence and the order hold for every continued fraction with elements in `(0, 1/4]`:
`abs_cf_sub_le` (the maps `g ↦ α / (1 + g)` are contractions on `[0, ∞)`), `cf_alternate` (the even
approximants increase and the odd ones decrease), `val_cf`.
-/

open Filter Topology

noncomputable section

namespace VNOpen.RaiseCor

open VNOpen.Raise

/-! ## Finite continued fractions with elements in `(0, 1/4]` -/

/-- The finite continued fraction `α_i / (1 + α_{i+1} / (1 + ⋯ + α_{i+m-1} / 1))` with `m`
elements; it is `0` for `m = 0`. -/
def cf (α : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, i => α i / (1 + cf α m (i + 1))

lemma cf_zero (α : ℕ → ℝ) (i : ℕ) : cf α 0 i = 0 := rfl

lemma cf_succ (α : ℕ → ℝ) (m i : ℕ) : cf α (m + 1) i = α i / (1 + cf α m (i + 1)) := rfl

/-- The continued fractions of the theorem on raises. -/
lemma gf_eq_cf (s : ℕ → ℝ) (m i : ℕ) : gf s m i = cf (a s) m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [cf_succ, ← ih]; rfl

lemma cf_congr {α β : ℕ → ℝ} (h : ∀ i, 1 ≤ i → α i = β i) (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    cf α m i = cf β m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [cf_succ, cf_succ, h i hi, ih (by omega)]

section cf

variable {α : ℕ → ℝ}

lemma cf_nonneg (h0 : ∀ i, 1 ≤ i → 0 < α i) (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : 0 ≤ cf α m i := by
  induction m generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
    rw [cf_succ]
    exact div_nonneg (h0 i hi).le (by linarith [ih (i := i + 1) (by omega)])

lemma cf_pos (h0 : ∀ i, 1 ≤ i → 0 < α i) (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : 0 < cf α (m + 1) i := by
  rw [cf_succ]
  exact div_pos (h0 i hi) (by linarith [cf_nonneg h0 m (i := i + 1) (by omega)])

/-- The map `g ↦ c / (1 + g)` is a contraction on `[0, ∞)` with constant `c`. -/
lemma abs_div_sub_le {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |c / (1 + x) - c / (1 + y)| ≤ c * |x - y| := by
  have e : c / (1 + x) - c / (1 + y) = c * (y - x) / ((1 + x) * (1 + y)) := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_nonneg hc, abs_sub_comm y x,
    abs_of_pos (by positivity : 0 < (1 + x) * (1 + y))]
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg hx hy])

/-- `|g^{(m+1)} - g^{(m)}| ≤ 4^{-m} α_{m+1}` (for `i = 1`). -/
lemma abs_cf_sub_le (h0 : ∀ i, 1 ≤ i → 0 < α i) (h4 : ∀ i, 1 ≤ i → α i ≤ 1 / 4) (m : ℕ) {i : ℕ}
    (hi : 1 ≤ i) : |cf α (m + 1) i - cf α m i| ≤ (1 / 4) ^ m * α (i + m) := by
  induction m generalizing i with
  | zero =>
    rw [cf_succ, cf_zero, cf_zero]
    simp [abs_of_pos (h0 i hi)]
  | succ m ih =>
    rw [cf_succ α (m + 1) i, cf_succ α m i]
    calc |α i / (1 + cf α (m + 1) (i + 1)) - α i / (1 + cf α m (i + 1))|
        ≤ α i * |cf α (m + 1) (i + 1) - cf α m (i + 1)| :=
          abs_div_sub_le (h0 i hi).le (cf_nonneg h0 _ (by omega)) (cf_nonneg h0 _ (by omega))
      _ ≤ 1 / 4 * ((1 / 4) ^ m * α (i + 1 + m)) :=
          mul_le_mul (h4 i hi) (ih (by omega)) (abs_nonneg _) (by norm_num)
      _ = (1 / 4) ^ (m + 1) * α (i + (m + 1)) := by
          rw [show i + 1 + m = i + (m + 1) by omega]; ring

/-- The even approximants increase and the odd ones decrease. -/
lemma cf_alternate (h0 : ∀ i, 1 ≤ i → 0 < α i) (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (Even m → cf α m i < cf α (m + 2) i) ∧ (Odd m → cf α (m + 2) i < cf α m i) := by
  induction m generalizing i with
  | zero =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [cf_zero]
    exact cf_pos h0 1 hi
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (i := i + 1) (by omega)
    have p1 := cf_nonneg h0 m (i := i + 1) (by omega)
    have p2 := cf_nonneg h0 (m + 2) (i := i + 1) (by omega)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm : Odd m := by
        rcases Nat.even_or_odd m with h1m | h2m
        · exact absurd h (by rw [Nat.not_even_iff_odd]; exact h1m.add_one)
        · exact h2m
      rw [cf_succ α m i, show m + 1 + 2 = (m + 2) + 1 by omega, cf_succ α (m + 2) i]
      exact div_lt_div_of_pos_left (h0 i hi) (by linarith) (by linarith [h2 hm])
    · have hm : Even m := by
        rcases Nat.even_or_odd m with h1m | h2m
        · exact h1m
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact h2m.add_one)
      rw [cf_succ α m i, show m + 1 + 2 = (m + 2) + 1 by omega, cf_succ α (m + 2) i]
      exact div_lt_div_of_pos_left (h0 i hi) (by linarith) (by linarith [h1 hm])

/-- The approximants converge. -/
lemma cf_tendsto (h0 : ∀ i, 1 ≤ i → 0 < α i) (h4 : ∀ i, 1 ≤ i → α i ≤ 1 / 4) :
    ∃ L, 0 ≤ L ∧ Tendsto (fun k => cf α k 1) atTop (𝓝 L) := by
  have hC : CauchySeq fun k => cf α k 1 := by
    refine cauchySeq_of_le_geometric (1 / 4) 1 (by norm_num) fun k => ?_
    rw [dist_comm, Real.dist_eq]
    calc |cf α (k + 1) 1 - cf α k 1| ≤ (1 / 4) ^ k * α (1 + k) := abs_cf_sub_le h0 h4 k le_rfl
      _ ≤ (1 / 4) ^ k * 1 :=
          mul_le_mul_of_nonneg_left ((h4 _ (by omega)).trans (by norm_num)) (by positivity)
      _ = 1 * (1 / 4) ^ k := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨L, ge_of_tendsto' hL fun k => cf_nonneg h0 k le_rfl, hL⟩

end cf

/-! ## The value as a function of the continued fraction -/

/-- The value `d_1 / (σ_1² (1 + g) + d_1)` as a function of `g`. -/
def val (D S g : ℝ) : ℝ := D / (S ^ 2 * (1 + g) + D)

lemma val_lt {D S g g' : ℝ} (hD : 0 < D) (hS : 0 < S) (hg : 0 ≤ g) (h : g < g') :
    val D S g' < val D S g := by
  unfold val
  have h1 : 0 < S ^ 2 * (1 + g) + D := by positivity
  refine div_lt_div_of_pos_left hD h1 ?_
  have : S ^ 2 * (1 + g) < S ^ 2 * (1 + g') := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith

/-- The derivative of the value is at most `1` in absolute value. -/
lemma abs_val_sub_le {D S g g' : ℝ} (hD : 0 < D) (hS : 0 < S) (hg : 0 ≤ g) (hg' : 0 ≤ g') :
    |val D S g' - val D S g| ≤ |g' - g| := by
  have h1 : 0 < S ^ 2 * (1 + g) + D := by positivity
  have h2 : 0 < S ^ 2 * (1 + g') + D := by positivity
  have e : val D S g' - val D S g =
      D * S ^ 2 * (g - g') / ((S ^ 2 * (1 + g') + D) * (S ^ 2 * (1 + g) + D)) := by
    unfold val
    field_simp
    ring
  have h3 : 0 < D * S ^ 2 := by positivity
  rw [e, abs_div, abs_mul, abs_of_pos h3, abs_of_pos (mul_pos h2 h1), abs_sub_comm g g',
    div_le_iff₀ (mul_pos h2 h1), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h4 : S ^ 2 ≤ S ^ 2 * (1 + g') + D := by nlinarith [sq_nonneg S]
  have h5 : D ≤ S ^ 2 * (1 + g) + D := by
    have : 0 ≤ S ^ 2 * (1 + g) := by positivity
    linarith
  calc D * S ^ 2 = S ^ 2 * D := by ring
    _ ≤ _ := mul_le_mul h4 h5 hD.le h2.le

lemma continuousAt_val {D S g : ℝ} (hD : 0 < D) (hg : 0 ≤ g) : ContinuousAt (val D S) g := by
  have h1 : 0 < S ^ 2 * (1 + g) + D := by positivity
  have h2 : Continuous fun g : ℝ => S ^ 2 * (1 + g) + D := by fun_prop
  exact continuousAt_const.div h2.continuousAt h1.ne'

/-- The values of `val` at the approximants of a continued fraction with elements in `(0, 1/4]`:
they converge geometrically and alternate around the limit. -/
theorem val_cf {D S : ℝ} (hD : 0 < D) (hS : 0 < S) {α : ℕ → ℝ} (h0 : ∀ i, 1 ≤ i → 0 < α i)
    (h4 : ∀ i, 1 ≤ i → α i ≤ 1 / 4) :
    (∀ k, |val D S (cf α (k + 1) 1) - val D S (cf α k 1)| ≤ (1 / 4) ^ k) ∧
    (∀ k, val D S (cf α (2 * k + 1) 1) < val D S (cf α (2 * k + 3) 1)) ∧
    (∀ k, val D S (cf α (2 * k + 2) 1) < val D S (cf α (2 * k) 1)) ∧
    ∃ L, 0 ≤ L ∧ Tendsto (fun k => cf α k 1) atTop (𝓝 L) ∧
      Tendsto (fun k => val D S (cf α k 1)) atTop (𝓝 (val D S L)) ∧
      ∀ k, val D S (cf α (2 * k + 1) 1) < val D S L ∧ val D S L < val D S (cf α (2 * k) 1) := by
  have nn := fun k => cf_nonneg h0 k (i := 1) le_rfl
  have hodd : ∀ k, val D S (cf α (2 * k + 1) 1) < val D S (cf α (2 * k + 3) 1) := fun k =>
    val_lt hD hS (nn _) ((cf_alternate h0 (2 * k + 1) le_rfl).2 (odd_two_mul_add_one k))
  have heven : ∀ k, val D S (cf α (2 * k + 2) 1) < val D S (cf α (2 * k) 1) := fun k =>
    val_lt hD hS (nn _) ((cf_alternate h0 (2 * k) le_rfl).1 (even_two_mul k))
  refine ⟨fun k => ?_, hodd, heven, ?_⟩
  · calc |val D S (cf α (k + 1) 1) - val D S (cf α k 1)| ≤ |cf α (k + 1) 1 - cf α k 1| :=
          abs_val_sub_le hD hS (nn _) (nn _)
      _ ≤ (1 / 4) ^ k * α (1 + k) := abs_cf_sub_le h0 h4 k le_rfl
      _ ≤ (1 / 4) ^ k * 1 :=
          mul_le_mul_of_nonneg_left ((h4 _ (by omega)).trans (by norm_num)) (by positivity)
      _ = (1 / 4) ^ k := mul_one _
  · obtain ⟨L, hL0, hL⟩ := cf_tendsto h0 h4
    have hV : Tendsto (fun k => val D S (cf α k 1)) atTop (𝓝 (val D S L)) :=
      (continuousAt_val hD hL0).tendsto.comp hL
    refine ⟨L, hL0, hL, hV, fun k => ⟨?_, ?_⟩⟩
    · have hmono : Monotone fun j => val D S (cf α (2 * j + 1) 1) :=
        monotone_nat_of_le_succ fun j => (hodd j).le
      have ht : Tendsto (fun j => val D S (cf α (2 * j + 1) 1)) atTop (𝓝 (val D S L)) :=
        hV.comp (tendsto_atTop_mono (fun j => (by omega : j ≤ 2 * j + 1)) tendsto_id)
      exact (hodd k).trans_le (hmono.ge_of_tendsto ht (k + 1))
    · have hanti : Antitone fun j => val D S (cf α (2 * j) 1) :=
        antitone_nat_of_succ_le fun j => (heven j).le
      have ht : Tendsto (fun j => val D S (cf α (2 * j) 1)) atTop (𝓝 (val D S L)) :=
        hV.comp (tendsto_atTop_mono (fun j => (by omega : j ≤ 2 * j)) tendsto_id)
      exact (hanti.le_of_tendsto ht (k + 1)).trans_lt (heven k)

/-! ## The value of the game with the stakes `s` -/

/-- The value of the theorem on raises, `β_1`, as a function of the continued fraction with the
elements `a_1, …, a_k`, in the game with `k` raises, that is `k + 1` bets. -/
lemma β_eq_val {s : ℕ → ℝ} {k : ℕ} (hs : Stakes (k + 1) s) :
    β s (k + 1) 1 = val (d s 1) (sig s 1) (cf (a s) k 1) := by
  rw [β_one_eq hs, val, g, gf_eq_cf, Nat.add_sub_cancel]

/-! ## Limit betting -/

/-- Limit betting with bets of size `B`: the stakes `s_ℓ = 1 + ℓ B`. -/
def limitStakes (B : ℝ) (ℓ : ℕ) : ℝ := 1 + ℓ * B

/-- `a_ℓ = ((1 + ℓ B) / (2 + (2 ℓ + 1) B))²`, the elements of the continued fraction for limit
betting. -/
def limitA (B : ℝ) (ℓ : ℕ) : ℝ := ((1 + ℓ * B) / (2 + (2 * ℓ + 1) * B)) ^ 2

/-- `g^{(k)} = a_1 / (1 + a_2 / (1 + ⋯ + a_k / 1))`, `g^{(0)} = 0`, for limit betting. -/
def limitG (B : ℝ) (k : ℕ) : ℝ := cf (limitA B) k 1

/-- `V_k(B) = B / ((2 + B)² (1 + g^{(k)}) + B)`. -/
def limitV (B : ℝ) (k : ℕ) : ℝ := B / ((2 + B) ^ 2 * (1 + limitG B k) + B)

section limit

variable {B : ℝ}

/-- The stakes of limit betting with `k` raises are stakes of a game with `k + 1` bets. -/
lemma stakes_limit (hB : 0 < B) (k : ℕ) : Stakes (k + 1) (limitStakes B) := by
  refine ⟨by omega, by simp [limitStakes], fun ℓ _ => ?_⟩
  unfold limitStakes
  push_cast
  linarith

lemma limitA_pos (hB : 0 < B) (ℓ : ℕ) : 0 < limitA B ℓ := by
  unfold limitA; positivity

lemma limitA_lt (hB : 0 < B) (ℓ : ℕ) : limitA B ℓ < 1 / 4 := by
  unfold limitA
  have h1 : 0 < 2 + (2 * (ℓ : ℝ) + 1) * B := by positivity
  have h2 : 0 ≤ (1 + ℓ * B) / (2 + (2 * (ℓ : ℝ) + 1) * B) := by positivity
  have h3 : (1 + ℓ * B) / (2 + (2 * (ℓ : ℝ) + 1) * B) < 1 / 2 := by
    rw [div_lt_div_iff₀ h1 (by norm_num)]
    linarith
  calc ((1 + ℓ * B) / (2 + (2 * (ℓ : ℝ) + 1) * B)) ^ 2 < (1 / 2) ^ 2 := by gcongr
    _ = 1 / 4 := by norm_num

/-- The elements `a_ℓ` of the theorem on raises, for limit betting. -/
lemma a_limit (hB : 0 < B) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : a (limitStakes B) ℓ = limitA B ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold a d sig limitStakes limitA
  simp only [Nat.add_sub_cancel]
  push_cast
  have h1 : 0 < 2 + (2 * ((m : ℝ) + 1) + 1) * B := by positivity
  have e1 : (1 + ((m : ℝ) + 1 + 1) * B) - (1 + ((m : ℝ) + 1) * B) = B := by ring
  have e2 : (1 + ((m : ℝ) + 1) * B) - (1 + (m : ℝ) * B) = B := by ring
  have e3 : (1 + ((m : ℝ) + 1) * B) + (1 + ((m : ℝ) + 1 + 1) * B) =
      2 + (2 * ((m : ℝ) + 1) + 1) * B := by ring
  rw [e1, e2, e3]
  field_simp

lemma limitG_eq (hB : 0 < B) (k : ℕ) : limitG B k = cf (a (limitStakes B)) k 1 :=
  (cf_congr (fun _ hi => a_limit hB hi) k le_rfl).symm

lemma limitV_eq_val (k : ℕ) : limitV B k = val B (2 + B) (cf (limitA B) k 1) := rfl

/-- The value of the theorem on raises is `V_k(B)`. -/
lemma β_limit (hB : 0 < B) (k : ℕ) : β (limitStakes B) (k + 1) 1 = limitV B k := by
  rw [β_eq_val (stakes_limit hB k), ← limitG_eq hB]
  have e1 : d (limitStakes B) 1 = B := by simp [d, limitStakes]
  have e2 : sig (limitStakes B) 1 = 2 + B := by simp [sig, limitStakes]; ring
  rw [e1, e2]
  rfl

/-- **The value with `k` raises is `V_k(B)`**: the strategies of the theorem on raises form an
equilibrium in which the first player's expected payment is `V_k(B)`. -/
theorem value_limit (hR : ∀ (K : ℕ) (s : ℕ → ℝ), Stakes K s → RaiseStatement s K) (hB : 0 < B)
    (k : ℕ) :
    (game (k + 1) (limitStakes B)).IsEqC (pureS (strat1C (limitStakes B) (k + 1)))
        (pureS (strat2C (limitStakes B) (k + 1))) ∧
      (game (k + 1) (limitStakes B)).payC (pureS (strat1C (limitStakes B) (k + 1)))
        (pureS (strat2C (limitStakes B) (k + 1))) = limitV B k := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hR (k + 1) (limitStakes B) (stakes_limit hB k)
  exact ⟨h1, h2.trans (β_limit hB k)⟩

/-- **The elements**: `a_ℓ = ((1 + ℓ B) / (2 + (2 ℓ + 1) B))² < 1/4`. -/
theorem elements_limit (hB : 0 < B) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    a (limitStakes B) ℓ = ((1 + ℓ * B) / (2 + (2 * ℓ + 1) * B)) ^ 2 ∧
      a (limitStakes B) ℓ < 1 / 4 := by
  rw [a_limit hB hℓ]
  exact ⟨rfl, limitA_lt hB ℓ⟩

/-- **The differences**: `|V_{k+1}(B) - V_k(B)| ≤ 4^{-k}`. -/
theorem diff_limit (hB : 0 < B) (k : ℕ) : |limitV B (k + 1) - limitV B k| ≤ 1 / 4 ^ k := by
  have := (val_cf hB (by linarith : 0 < 2 + B) (fun i _ => limitA_pos hB i)
    fun i _ => (limitA_lt hB i).le).1 k
  rw [one_div_pow] at this
  exact this

/-- **The order**: the values converge, and `V_1 < V_3 < V_5 < ⋯ < V_∞ < ⋯ < V_4 < V_2 < V_0`. -/
theorem order_limit (hB : 0 < B) : ∃ Vinf, Tendsto (limitV B) atTop (𝓝 Vinf) ∧
    (∀ k, limitV B (2 * k + 1) < limitV B (2 * k + 3)) ∧
    (∀ k, limitV B (2 * k + 2) < limitV B (2 * k)) ∧
    (∀ k, limitV B (2 * k + 1) < Vinf) ∧ ∀ k, Vinf < limitV B (2 * k) := by
  obtain ⟨-, h1, h2, L, -, -, h3, h4⟩ := val_cf hB (by linarith : 0 < 2 + B)
    (fun i _ => limitA_pos hB i) fun i _ => (limitA_lt hB i).le
  exact ⟨_, h3, h1, h2, fun k => (h4 k).1, fun k => (h4 k).2⟩

/-- **Corollary (limit betting).** Let the bets have the size `B > 0`, so that the stakes are
`s_ℓ = 1 + ℓ B`, and let there be `k` raises, that is `K = k + 1` bets. Then
`a_ℓ = ((1 + ℓ B) / (2 + (2 ℓ + 1) B))² < 1/4`, the value of the game is
`V_k(B) = B / ((2 + B)² (1 + g^{(k)}) + B)` with the finite continued fraction
`g^{(k)} = a_1 / (1 + a_2 / (1 + ⋯ + a_k / 1))`, `|V_{k+1}(B) - V_k(B)| ≤ 4^{-k}`, and as `k → ∞`
the values converge, with `V_1 < V_3 < V_5 < ⋯ < V_∞ < ⋯ < V_4 < V_2 < V_0`. -/
theorem cor_limit (hR : ∀ (K : ℕ) (s : ℕ → ℝ), Stakes K s → RaiseStatement s K) (hB : 0 < B) :
    (∀ ℓ : ℕ, 1 ≤ ℓ → a (limitStakes B) ℓ = ((1 + ℓ * B) / (2 + (2 * ℓ + 1) * B)) ^ 2 ∧
      a (limitStakes B) ℓ < 1 / 4) ∧
    (∀ k, Stakes (k + 1) (limitStakes B) ∧
      (game (k + 1) (limitStakes B)).IsEqC (pureS (strat1C (limitStakes B) (k + 1)))
        (pureS (strat2C (limitStakes B) (k + 1))) ∧
      (game (k + 1) (limitStakes B)).payC (pureS (strat1C (limitStakes B) (k + 1)))
        (pureS (strat2C (limitStakes B) (k + 1))) = limitV B k) ∧
    (∀ k, |limitV B (k + 1) - limitV B k| ≤ 1 / 4 ^ k) ∧
    ∃ Vinf, Tendsto (limitV B) atTop (𝓝 Vinf) ∧
      (∀ k, limitV B (2 * k + 1) < limitV B (2 * k + 3)) ∧
      (∀ k, limitV B (2 * k + 2) < limitV B (2 * k)) ∧
      (∀ k, limitV B (2 * k + 1) < Vinf) ∧ ∀ k, Vinf < limitV B (2 * k) :=
  ⟨elements_limit hB, fun k => ⟨stakes_limit hB k, value_limit hR hB k⟩, diff_limit hB,
    order_limit hB⟩

end limit

/-- The continued fractions `g^{(k)}` of limit betting for `k = 0, 1, 2, 3`, written out. -/
lemma limitG_small (B : ℝ) : limitG B 0 = 0 ∧ limitG B 1 = limitA B 1 ∧
    limitG B 2 = limitA B 1 / (1 + limitA B 2) ∧
    limitG B 3 = limitA B 1 / (1 + limitA B 2 / (1 + limitA B 3)) := by
  simp [limitG, cf]

/-! ## Pot-limit betting -/

/-- Pot-limit betting: the stakes `s_ℓ = 3^ℓ`. -/
def potStakes (ℓ : ℕ) : ℝ := 3 ^ ℓ

/-- `g^{(0)} = 0` and `g^{(k)} = (3/16) / (1 + g^{(k-1)})`. -/
def potG : ℕ → ℝ
  | 0 => 0
  | k + 1 => 3 / 16 / (1 + potG k)

section pot

/-- The stakes of pot-limit betting with `k` raises are stakes of a game with `k + 1` bets. -/
lemma stakes_pot (k : ℕ) : Stakes (k + 1) potStakes := by
  refine ⟨by omega, by simp [potStakes], fun ℓ _ => ?_⟩
  unfold potStakes
  have : (0 : ℝ) < 3 ^ ℓ := by positivity
  rw [pow_succ]
  linarith

/-- **Every `a_ℓ` equals `3/16`.** -/
theorem elements_pot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : a potStakes ℓ = 3 / 16 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold a d sig potStakes
  simp only [Nat.add_sub_cancel]
  have h : (3 : ℝ) ^ m ≠ 0 := by positivity
  rw [show (3 : ℝ) ^ (m + 1 + 1) = 9 * 3 ^ m by ring, show (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m by ring]
  have e1 : (9 : ℝ) * 3 ^ m - 3 * 3 ^ m = 6 * 3 ^ m := by ring
  have e2 : (3 : ℝ) * 3 ^ m - 3 ^ m = 2 * 3 ^ m := by ring
  have e3 : (3 : ℝ) * 3 ^ m + 9 * 3 ^ m = 12 * 3 ^ m := by ring
  rw [e1, e2, e3]
  field_simp
  norm_num

lemma cf_const_eq_potG (k i : ℕ) : cf (fun _ => 3 / 16) k i = potG k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [cf_succ, ih]; rfl

lemma potG_nonneg (k : ℕ) : 0 ≤ potG k := by
  rw [← cf_const_eq_potG k 1]
  exact cf_nonneg (fun _ _ => by norm_num) k le_rfl

lemma potV_eq_val (k : ℕ) : 1 / (9 + 8 * potG k) = val 2 4 (potG k) := by
  have := potG_nonneg k
  have h1 : 0 < 9 + 8 * potG k := by positivity
  unfold val
  rw [div_eq_div_iff h1.ne' (by positivity)]
  ring

/-- The value of the theorem on raises is `1 / (9 + 8 g^{(k)})`. -/
lemma β_pot (k : ℕ) : β potStakes (k + 1) 1 = 1 / (9 + 8 * potG k) := by
  rw [β_eq_val (stakes_pot k), cf_congr (fun _ hi => elements_pot hi) k le_rfl, cf_const_eq_potG,
    potV_eq_val]
  have e1 : d potStakes 1 = 2 := by simp [d, potStakes]; norm_num
  have e2 : sig potStakes 1 = 4 := by simp [sig, potStakes]; norm_num
  rw [e1, e2]

/-- **The value with `k` raises is `1 / (9 + 8 g^{(k)})`**: the strategies of the theorem on raises
form an equilibrium in which the first player's expected payment is this number. -/
theorem value_pot (hR : ∀ (K : ℕ) (s : ℕ → ℝ), Stakes K s → RaiseStatement s K) (k : ℕ) :
    (game (k + 1) potStakes).IsEqC (pureS (strat1C potStakes (k + 1)))
        (pureS (strat2C potStakes (k + 1))) ∧
      (game (k + 1) potStakes).payC (pureS (strat1C potStakes (k + 1)))
        (pureS (strat2C potStakes (k + 1))) = 1 / (9 + 8 * potG k) := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hR (k + 1) potStakes (stakes_pot k)
  exact ⟨h1, h2.trans (β_pot k)⟩

/-- The limit of the continued fractions is `(√7 - 2) / 4`. -/
theorem tendsto_potG : Tendsto potG atTop (𝓝 ((√7 - 2) / 4)) := by
  obtain ⟨L, hL0, hL⟩ := cf_tendsto (α := fun _ => 3 / 16) (fun _ _ => by norm_num)
    fun _ _ => by norm_num
  have hL' : Tendsto potG atTop (𝓝 L) := by
    simpa only [cf_const_eq_potG] using hL
  have h1 : Tendsto (fun k => potG (k + 1)) atTop (𝓝 L) := hL'.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => 3 / 16 / (1 + potG k)) atTop (𝓝 (3 / 16 / (1 + L))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hL') (by positivity)
  have h3 : L = 3 / 16 / (1 + L) := tendsto_nhds_unique h1 h2
  have h4 : L * (1 + L) = 3 / 16 := by
    have : 1 + L ≠ 0 := by positivity
    rw [eq_div_iff this] at h3
    exact h3
  have h5 : √7 = 4 * L + 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)]
    linear_combination (-16 : ℝ) * h4
  have h6 : L = (√7 - 2) / 4 := by rw [h5]; ring
  rwa [← h6]

lemma pot_limit_eq : 1 / (5 + 2 * √7) = (2 * √7 - 5) / 3 := by
  have h : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < 5 + 2 * √7 := by positivity
  rw [div_eq_div_iff h0.ne' (by norm_num)]
  linear_combination (-4 : ℝ) * h

/-- **The limit**: as `k → ∞` the values tend to `1 / (5 + 2 √7)`. -/
theorem limit_pot : Tendsto (fun k => 1 / (9 + 8 * potG k)) atTop (𝓝 (1 / (5 + 2 * √7))) := by
  have e : 5 + 2 * √7 = 9 + 8 * ((√7 - 2) / 4) := by ring
  rw [e]
  refine tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_potG)) ?_
  rw [← e]
  positivity

/-- The limit to five digits. -/
theorem approx_pot : |(2 * √7 - 5) / 3 - 0.09717| < 0.000005 := by
  have h1 : 2.645751 < √7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √7 < 2.645752 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_lt]
  constructor <;> linarith

/-- The values of pot-limit betting also converge geometrically and alternate around the limit. -/
theorem order_pot :
    (∀ k, |1 / (9 + 8 * potG (k + 1)) - 1 / (9 + 8 * potG k)| ≤ 1 / 4 ^ k) ∧
    (∀ k, 1 / (9 + 8 * potG (2 * k + 1)) < 1 / (9 + 8 * potG (2 * k + 3))) ∧
    (∀ k, 1 / (9 + 8 * potG (2 * k + 2)) < 1 / (9 + 8 * potG (2 * k))) ∧
    (∀ k, 1 / (9 + 8 * potG (2 * k + 1)) < (2 * √7 - 5) / 3) ∧
    ∀ k, (2 * √7 - 5) / 3 < 1 / (9 + 8 * potG (2 * k)) := by
  obtain ⟨h0, h1, h2, L, -, -, h3, h4⟩ := val_cf (D := 2) (S := 4) (α := fun _ => 3 / 16)
    (by norm_num) (by norm_num) (fun _ _ => by norm_num) fun _ _ => by norm_num
  simp only [cf_const_eq_potG, ← potV_eq_val] at h0 h1 h2 h3 h4
  have e : val 2 4 L = (2 * √7 - 5) / 3 := by
    rw [← pot_limit_eq]
    exact tendsto_nhds_unique h3 limit_pot
  rw [e] at h4
  refine ⟨fun k => ?_, h1, h2, fun k => (h4 k).1, fun k => (h4 k).2⟩
  have := h0 k
  rwa [one_div_pow] at this

/-- **Corollary (pot-limit betting).** For the stakes `s_ℓ = 3^ℓ` every `a_ℓ` equals `3/16`, the
value of the game with `k` raises, that is `K = k + 1` bets, is `1 / (9 + 8 g^{(k)})` with
`g^{(0)} = 0` and `g^{(k)} = (3/16) / (1 + g^{(k-1)})`, and as `k → ∞` it tends to
`1 / (5 + 2 √7) = (2 √7 - 5) / 3 ≈ 0.09717`. -/
theorem cor_pot (hR : ∀ (K : ℕ) (s : ℕ → ℝ), Stakes K s → RaiseStatement s K) :
    (∀ ℓ, 1 ≤ ℓ → a potStakes ℓ = 3 / 16) ∧
    (∀ k, Stakes (k + 1) potStakes ∧
      (game (k + 1) potStakes).IsEqC (pureS (strat1C potStakes (k + 1)))
        (pureS (strat2C potStakes (k + 1))) ∧
      (game (k + 1) potStakes).payC (pureS (strat1C potStakes (k + 1)))
        (pureS (strat2C potStakes (k + 1))) = 1 / (9 + 8 * potG k)) ∧
    (potG 0 = 0 ∧ ∀ k, potG (k + 1) = 3 / 16 / (1 + potG k)) ∧
    Tendsto (fun k => 1 / (9 + 8 * potG k)) atTop (𝓝 (1 / (5 + 2 * √7))) ∧
    1 / (5 + 2 * √7) = (2 * √7 - 5) / 3 ∧ |(2 * √7 - 5) / 3 - 0.09717| < 0.000005 :=
  ⟨fun _ h => elements_pot h, fun k => ⟨stakes_pot k, value_pot hR k⟩, ⟨rfl, fun _ => rfl⟩,
    limit_pot, pot_limit_eq, approx_pot⟩

end pot

end VNOpen.RaiseCor
