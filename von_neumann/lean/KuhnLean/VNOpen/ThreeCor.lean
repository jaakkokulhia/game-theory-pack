import KuhnLean.VNOpen.ThreeDefs
import KuhnLean.KNGaps.NewmanThree

/-!
# Three players on the deck of `n` cards: the limit of the equilibria

Corollary `oq:cor:three` of the section "The deck of `n` cards" of the chapter "Three players" of
the paper. `Af b C`, `Bf C` and `V3 b A B C` are the functions `A(C)`, `B(C)` and `V₃(b)` of the
continuous model (`KNGaps.NewmanThree.thm_three`), and `C` is the root of its equation in
`(√(b/(b+3)), 1)`, of which there is exactly one. Theorem `oq:thm:three` (`ThreeStatement`) is the
hypothesis `hT` of the main theorems.

* `cor_three_a`: part (a). If for every `n` of an infinite set `I` some cut points
  `1 ≤ α < γ < β ≤ n - 1` form an equilibrium, then, as `n → ∞` in `I`, `α/n`, `β/n` and `γ/n`
  tend to `A`, `B` and `C`, and the first player's expected payoff, `tot1 / (n (n - 1) (n - 2))`,
  tends to `V₃(b)`.
* `cor_three_a_unif`: part (a) with `ε` and `N`, for all equilibria by cut points.
* `cor_three_b`: part (b). For `b = 1, 2, 3, 4` there are infinitely many `n` with cut points
  `1 ≤ α < γ < β ≤ n - 1` that form an equilibrium.
* `infinite_of_inR`: the general statement behind part (b), for every `b > 0`: it is enough that the
  deviations `α₁ - n₁ A`, `β₁ - n₁ B`, `γ₁ - n₁ C` lie in the open parallelepiped `R` (`CorAux.InR`)
  for one deck size `n₁` and whole numbers `α₁`, `β₁`, `γ₁`.
* `cor_three`: both parts of the corollary.
* `table_three`: the numbers of Table `nw:tab:three` (`A`, `B`, `C`, `V₃(b)` for `b = 1, 2, 3, 4`).
* `example_two`, `example_two_start`: the example after the corollary, for `b = 2`, with
  `n = 15936189` and `q = 15935056`.

The proof of (a) divides the conditions of the theorem by `n²` (`CorAux.condT_div`): every cluster
point of the triples `(α/n, β/n, γ/n)` solves the three equations of the continuous model
(`CorAux.limit_eqs`), which have one solution (`CorAux.limit_unique`). The proof of (b) expands the
conditions at the deviations (`CorAux.eventually_condT`) and finds arbitrarily large `q` for which
`q A`, `q B` and `q C` are close to whole numbers (`CorAux.exists_rec`, recurrence in the compact
group `(ℝ/ℤ)³`).
-/

open Filter Topology Finset
open KNGaps.NewmanThree (Af Bf V3)

noncomputable section

namespace VNOpen.Three

namespace CorAux

/-! ### The limits of the cut points -/

/-- The limit of a continuous function of four converging quantities. -/
lemma tendsto4 {ι : Type*} {l : Filter ι} {t u v w : ι → ℝ} {s x y z : ℝ}
    (ht : Tendsto t l (𝓝 s)) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (hw : Tendsto w l (𝓝 z)) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Tendsto (fun i => F (t i) (u i) (v i) (w i)) l (𝓝 (F s x y z)) :=
  (hF.tendsto (s, x, y, z)).comp
    (ht.prodMk_nhds (hu.prodMk_nhds (hv.prodMk_nhds hw)))

/-- `D / n²` below the callers' cut point, in terms of `t = 1/n`, `u = x/n`, `w = γ/n`. -/
def dA (b t u w : ℝ) : ℝ :=
  (b + 3) * (w - t) * (w - 2 * t) - b * (1 - t) * (1 - 2 * t) - 3 * u * (u - t)

/-- `D / (b n²)` from the callers' cut point on, in terms of `t = 1/n`, `v = x/n`, `w = γ/n`. -/
def dB (t v w : ℝ) : ℝ := (v - t) * (3 * v - 2 * w) - (1 - t) * (1 - 2 * t)

/-- `(α Q - b (n - 2)(n - β)) / n²`, in terms of `t = 1/n`, `u = α/n`, `v = β/n`, `w = γ/n`. -/
def dG (b t u v w : ℝ) : ℝ :=
  u * ((2 * b + 3) * w - 2 * (b + 3) * t - b) - b * (1 - 2 * t) * (1 - v)

section scaled

variable {n : ℕ} (hn : 0 < n) (b : ℝ)
include hn

lemma D_low_div {γ x : ℕ} (h : x < γ) :
    D n b γ x / (n : ℝ) ^ 2 = dA b (1 / n) (x / n) (γ / n) := by
  have hN : (n : ℝ) ≠ 0 := by positivity
  unfold D dA
  rw [ite_eq_left h]
  field_simp

lemma D_high_div {γ x : ℕ} (h : γ ≤ x) :
    D n b γ x / (n : ℝ) ^ 2 = b * dB (1 / n) (x / n) (γ / n) := by
  have hN : (n : ℝ) ≠ 0 := by positivity
  unfold D dB
  rw [ite_eq_right (not_lt.2 h)]
  field_simp

omit hn in
lemma pred_div {x : ℕ} (h : 1 ≤ x) : ((x - 1 : ℕ) : ℝ) / n = (x : ℝ) / n - 1 / n := by
  rw [Nat.cast_pred h]
  ring

lemma G_div (α γ β : ℕ) :
    (α * Q n b γ - b * ((n : ℝ) - 2) * (n - β)) / (n : ℝ) ^ 2 =
      dG b (1 / n) (α / n) (β / n) (γ / n) := by
  have hN : (n : ℝ) ≠ 0 := by positivity
  unfold Q dG
  field_simp
  ring

end scaled

/-- The conditions of the theorem, divided by `n²`. -/
lemma condT_div {n : ℕ} {b : ℝ} {α γ β : ℕ} (hb : 0 < b) (h1 : 1 ≤ α) (h2 : α < γ) (h3 : γ < β)
    (h4 : β + 1 ≤ n) (hc : CondT n b α γ β) :
    (0 ≤ (α : ℝ) / n ∧ (α : ℝ) / n ≤ γ / n ∧ (γ : ℝ) / n ≤ β / n ∧ (β : ℝ) / n ≤ 1) ∧
    (0 ≤ dA b (1 / n) ((α : ℝ) / n - 1 / n) (γ / n) ∧ dA b (1 / n) (α / n) (γ / n) ≤ 0) ∧
    (dB (1 / n) ((β : ℝ) / n - 1 / n) (γ / n) ≤ 0 ∧ 0 ≤ dB (1 / n) (β / n) (γ / n)) ∧
    (-((2 * b + 3) * (α / n) * (1 / n)) ≤ dG b (1 / n) (α / n) (β / n) (γ / n) ∧
      dG b (1 / n) (α / n) (β / n) (γ / n) ≤ 0) := by
  have hn : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  refine ⟨⟨by positivity, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (div_le_div_iff_of_pos_right hN).2 (by exact_mod_cast h2.le)
  · exact (div_le_div_iff_of_pos_right hN).2 (by exact_mod_cast h3.le)
  · exact (div_le_one hN).2 (by exact_mod_cast (by omega : β ≤ n))
  · rw [← pred_div h1, ← D_low_div hn b (by omega : α - 1 < γ)]
    exact div_nonneg hc.bluff hN2.le
  · rw [← D_low_div hn b h2]
    exact div_nonpos_of_nonpos_of_nonneg hc.check_low hN2.le
  · have := div_nonpos_of_nonpos_of_nonneg hc.check_high hN2.le
    rw [D_high_div hn b (by omega : γ ≤ β - 1), pred_div (by omega : 1 ≤ β)] at this
    exact nonpos_of_mul_nonpos_right this hb
  · have := div_nonneg hc.value hN2.le
    rw [D_high_div hn b h3.le] at this
    exact nonneg_of_mul_nonneg_right this hb
  · have := (div_le_div_iff_of_pos_right hN2).2 hc.call
    rw [G_div hn b] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  · rw [← G_div hn b]
    exact div_nonpos_of_nonpos_of_nonneg (hc.fold.trans (min_le_left _ _)) hN2.le

/-- The equations satisfied by a limit of `(α, β, γ)/n` as `n → ∞`. -/
lemma limit_eqs {b : ℝ} (hb : 0 < b) {ι : Type*} {l : Filter ι} [l.NeBot] {n α γ β : ι → ℕ}
    (hn : Tendsto n l atTop)
    (hc : ∀ᶠ i in l, 1 ≤ α i ∧ α i < γ i ∧ γ i < β i ∧ β i + 1 ≤ n i ∧
      CondT (n i) b (α i) (γ i) (β i)) {x y z : ℝ}
    (hx : Tendsto (fun i => (α i : ℝ) / n i) l (𝓝 x))
    (hy : Tendsto (fun i => (β i : ℝ) / n i) l (𝓝 y))
    (hz : Tendsto (fun i => (γ i : ℝ) / n i) l (𝓝 z)) :
    0 ≤ x ∧ x ≤ z ∧ z ≤ y ∧ y ≤ 1 ∧ (b + 3) * z ^ 2 - b = 3 * x ^ 2 ∧
      3 * y ^ 2 - 2 * y * z - 1 = 0 ∧ x * ((2 * b + 3) * z - b) = b * (1 - y) := by
  have ht : Tendsto (fun i => 1 / (n i : ℝ)) l (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn
  have hq := hc.mono fun i h => condT_div hb h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have l1 := ge_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t u _ w => dA b t (u - t) w) (by unfold dA; fun_prop)) (hq.mono fun i h => h.2.1.1)
  have l2 := le_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t u _ w => dA b t u w) (by unfold dA; fun_prop)) (hq.mono fun i h => h.2.1.2)
  have l3 := le_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t _ v w => dB t (v - t) w) (by unfold dB; fun_prop)) (hq.mono fun i h => h.2.2.1.1)
  have l4 := ge_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t _ v w => dB t v w) (by unfold dB; fun_prop)) (hq.mono fun i h => h.2.2.1.2)
  have l5 := ge_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t u v w => dG b t u v w + (2 * b + 3) * u * t) (by unfold dG; fun_prop))
    (hq.mono fun i h => show (0 : ℝ) ≤ _ by have := h.2.2.2.1; linarith)
  have l6 := le_of_tendsto (tendsto4 ht hx hy hz
    (F := fun t u v w => dG b t u v w) (by unfold dG; fun_prop)) (hq.mono fun i h => h.2.2.2.2)
  refine ⟨ge_of_tendsto hx (hq.mono fun i h => h.1.1),
    le_of_tendsto_of_tendsto hx hz (hq.mono fun i h => h.1.2.1),
    le_of_tendsto_of_tendsto hz hy (hq.mono fun i h => h.1.2.2.1),
    le_of_tendsto hy (hq.mono fun i h => h.1.2.2.2), ?_, ?_, ?_⟩
  · simp only [dA] at l1 l2
    linarith
  · simp only [dB] at l3 l4
    linarith
  · simp only [dG] at l5 l6
    linarith

/-- The three equations have only one solution with `0 ≤ A ≤ C ≤ B ≤ 1`: the thresholds of the
continuous model. -/
lemma limit_unique {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {x y z : ℝ}
    (hx : 0 ≤ x) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ 1)
    (h1 : (b + 3) * z ^ 2 - b = 3 * x ^ 2) (h2 : 3 * y ^ 2 - 2 * y * z - 1 = 0)
    (h3 : x * ((2 * b + 3) * z - b) = b * (1 - y)) :
    x = Af b C ∧ y = Bf C ∧ z = C := by
  have hx0 : 0 < x := by
    rcases hx.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hy1 : y = 1 := by
        have : b * (1 - y) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      subst hy1
      have hz1 : z = 1 := by linarith
      subst hz1
      linarith
  have hz0 : 0 < z := hx0.trans_le hxz
  have hz1 : z < 1 := by
    rcases (hzy.trans hy).lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hy1 : y = 1 := le_antisymm hy hzy
      subst hy1
      have : x * (b + 3) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
  have hzI : z ∈ Set.Ioo (√(b / (b + 3))) 1 := by
    refine ⟨(Real.sqrt_lt' hz0).2 ?_, hz1⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hA : Af b z = x := by
    unfold Af
    rw [h1, show 3 * x ^ 2 / 3 = x ^ 2 by ring, Real.sqrt_sq hx]
  have hB : Bf z = y := by
    unfold Bf
    rw [show z ^ 2 + 3 = (3 * y - z) ^ 2 by linear_combination (-3) * h2,
      Real.sqrt_sq (by linarith)]
    ring
  have hzC : z = C := (KNGaps.NewmanThree.root_unique hb).unique
    ⟨hzI, by rw [hA, hB]; linear_combination h3⟩ ⟨hC, he⟩
  subst hzC
  exact ⟨hA.symm, hB.symm, rfl⟩

/-- If the conditions hold along `n → ∞`, the cut points divided by `n` tend to the thresholds of
the continuous model: every cluster point of the triples solves the three equations. -/
lemma tendsto_cuts {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {ι : Type*} {l : Filter ι}
    {n α γ β : ι → ℕ} (hn : Tendsto n l atTop)
    (hc : ∀ᶠ i in l, 1 ≤ α i ∧ α i < γ i ∧ γ i < β i ∧ β i + 1 ≤ n i ∧
      CondT (n i) b (α i) (γ i) (β i)) :
    Tendsto (fun i => ((α i : ℝ) / n i, (β i : ℝ) / n i, (γ i : ℝ) / n i)) l
      (𝓝 (Af b C, Bf C, C)) := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hc] with i h
    obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := condT_div hb h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    exact ⟨⟨h0, by linarith⟩, ⟨by linarith, h3⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨x, y, z⟩ - hcl
    obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    obtain ⟨hx, hyz⟩ := (Prod.tendsto_iff _ _).1 hUt
    obtain ⟨hy, hz⟩ := (Prod.tendsto_iff _ _).1 hyz
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := limit_eqs hb (hn.mono_left hU) (hU hc) hx hy hz
    obtain ⟨hA, hB, hZ⟩ := limit_unique hb hC he e1 e2 e3 e4 e5 e6 e7
    exact Prod.ext hA (Prod.ext hB hZ)

/-! ### The first player's expected payoff -/

lemma sum_low (K : ℝ) (m : ℕ) :
    ∑ x ∈ range m, (K - 3 * (x : ℝ) * ((x : ℝ) - 1)) = m * K - m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_high (g M : ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ x ∈ Ico m n, (((x : ℝ) - 1) * (3 * x - 2 * g) - M) =
      n * ((n - 1) * (n - 2 - g) + 2 * g) - m * ((m - 1) * (m - 2 - g) + 2 * g) -
        (n - m) * M := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; push_cast; ring

/-- The first player's total in closed form. -/
lemma sum_D {n : ℕ} {b : ℝ} {α γ β : ℕ} (h2 : α < γ) (h3 : γ < β) (h4 : β + 1 ≤ n) :
    ∑ x ∈ range α, D n b γ x + ∑ x ∈ Ico β n, D n b γ x =
      α * ((b + 3) * ((γ : ℝ) - 1) * (γ - 2) - b * ((n : ℝ) - 1) * (n - 2)) -
        α * (α - 1) * (α - 2) +
      b * (n * ((n - 1) * (n - 2 - γ) + 2 * γ) - β * ((β - 1) * (β - 2 - γ) + 2 * γ) -
        (n - β) * (((n : ℝ) - 1) * (n - 2))) := by
  rw [← sum_low, ← sum_high (γ : ℝ) (((n : ℝ) - 1) * (n - 2)) (by omega : β ≤ n), mul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    unfold D
    rw [ite_eq_left (by omega)]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_Ico] at hx
    unfold D
    rw [ite_eq_right (by omega)]

/-- The total divided by `n³`, in terms of `t = 1/n`, `u = α/n`, `v = β/n`, `w = γ/n`. -/
def dV (b t u v w : ℝ) : ℝ :=
  u * ((b + 3) * (w - t) * (w - 2 * t) - b * (1 - t) * (1 - 2 * t)) -
    u * (u - t) * (u - 2 * t) +
  b * ((1 - t) * (1 - 2 * t - w) + 2 * w * t - v * ((v - t) * (v - 2 * t - w) + 2 * w * t) -
    (1 - v) * ((1 - t) * (1 - 2 * t)))

lemma sum_D_div {n : ℕ} {b : ℝ} {α γ β : ℕ} (h2 : α < γ) (h3 : γ < β) (h4 : β + 1 ≤ n) :
    (∑ x ∈ range α, D n b γ x + ∑ x ∈ Ico β n, D n b γ x) / ((n : ℝ) * (n - 1) * (n - 2)) =
      dV b (1 / n) (α / n) (β / n) (γ / n) / ((1 - 1 / n) * (1 - 2 * (1 / n))) := by
  have hn : 3 ≤ n := by omega
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 : (n : ℝ) ≠ 0 := by linarith
  have e1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have e3 : (1 - 1 / (n : ℝ)) * (1 - 2 * (1 / n)) = ((n : ℝ) - 1) * (n - 2) / (n : ℝ) ^ 2 := by
    field_simp
  rw [sum_D h2 h3 h4, e3]
  unfold dV
  field_simp

/-- The limit of `dV / ((1 - t)(1 - 2t))` is the value of the continuous model. -/
lemma dV_zero (b A B C : ℝ) : dV b 0 A B C / ((1 - 0) * (1 - 2 * 0)) = V3 b A B C := by
  unfold dV V3
  ring

/-- The limits of part (a), along any index set on which `n → ∞`. -/
lemma tendsto_all
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β)
    {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {ι : Type*} {l : Filter ι}
    {n α γ β : ι → ℕ} (hn : Tendsto n l atTop)
    (hc : ∀ᶠ i in l, 1 ≤ α i ∧ α i < γ i ∧ γ i < β i ∧ β i + 1 ≤ n i ∧
      IsEq (n i) b (betS (α i) (β i)) (callS (γ i)) (callS (γ i))) :
    Tendsto (fun i => (α i : ℝ) / n i) l (𝓝 (Af b C)) ∧
    Tendsto (fun i => (β i : ℝ) / n i) l (𝓝 (Bf C)) ∧
    Tendsto (fun i => (γ i : ℝ) / n i) l (𝓝 C) ∧
    Tendsto (fun i => tot1 (n i) b (betS (α i) (β i)) (callS (γ i)) (callS (γ i)) /
      ((n i : ℝ) * (n i - 1) * (n i - 2))) l (𝓝 (V3 b (Af b C) (Bf C) C)) := by
  have hc' : ∀ᶠ i in l, 1 ≤ α i ∧ α i < γ i ∧ γ i < β i ∧ β i + 1 ≤ n i ∧
      CondT (n i) b (α i) (γ i) (β i) := hc.mono fun i ⟨h1, h2, h3, h4, h⟩ =>
    ⟨h1, h2, h3, h4, (hT _ b _ _ _ hb h1 h2 h3 h4).1.1 h⟩
  have ht : Tendsto (fun i => 1 / (n i : ℝ)) l (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn
  obtain ⟨hx, hyz⟩ := (Prod.tendsto_iff _ _).1 (tendsto_cuts hb hC he hn hc')
  obtain ⟨hy, hz⟩ := (Prod.tendsto_iff _ _).1 hyz
  refine ⟨hx, hy, hz, ?_⟩
  have hV := (tendsto4 ht hx hy hz (F := fun t u v w => dV b t u v w)
    (by unfold dV; fun_prop)).div (tendsto4 ht hx hy hz
    (F := fun t _ _ _ => (1 - t) * (1 - 2 * t)) (by fun_prop)) (by norm_num)
  simp only [dV_zero] at hV
  refine hV.congr' (hc.mono fun i ⟨h1, h2, h3, h4, h⟩ => ?_)
  simp only [Pi.div_apply]
  rw [(hT _ b _ _ _ hb h1 h2 h3 h4).2 h, sum_D_div h2 h3 h4]

end CorAux

/-! ### Part (a) -/

/-- **Corollary `oq:cor:three` (a).** Let `b > 0` and let `C` be the root of the continuous model,
`A = Af b C`, `B = Bf C`. If `I` is an infinite set of deck sizes `n`, and for each `n ∈ I` the cut
points `1 ≤ α n < γ n < β n ≤ n - 1` form an equilibrium, then, as `n → ∞` in `I` (the filter
`atTop ⊓ 𝓟 I`, which is not trivial), `α n / n → A`, `β n / n → B`, `γ n / n → C`, and the first
player's expected payoff, the total divided by the number of deals, tends to `V₃(b)`. -/
theorem cor_three_a
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β)
    {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C))
    {I : Set ℕ} (hI : I.Infinite) {α γ β : ℕ → ℕ}
    (hcut : ∀ n ∈ I, 1 ≤ α n ∧ α n < γ n ∧ γ n < β n ∧ β n + 1 ≤ n)
    (heq : ∀ n ∈ I, IsEq n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n))) :
    (atTop ⊓ 𝓟 I).NeBot ∧
    Tendsto (fun n : ℕ => (α n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Af b C)) ∧
    Tendsto (fun n : ℕ => (β n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Bf C)) ∧
    Tendsto (fun n : ℕ => (γ n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 C) ∧
    Tendsto (fun n : ℕ => tot1 n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n)) /
      ((n : ℝ) * (n - 1) * (n - 2))) (atTop ⊓ 𝓟 I) (𝓝 (V3 b (Af b C) (Bf C) C)) := by
  have hI' : ∀ᶠ n in atTop ⊓ 𝓟 I, n ∈ I := mem_inf_of_right (mem_principal_self I)
  refine ⟨?_, CorAux.tendsto_all hT hb hC he (n := fun n => n)
    (tendsto_id.mono_left inf_le_left) (hI'.mono fun n hn => ?_)⟩
  · rw [← frequently_mem_iff_neBot]
    exact Nat.frequently_atTop_iff_infinite.2 hI
  · obtain ⟨h1, h2, h3, h4⟩ := hcut n hn
    exact ⟨h1, h2, h3, h4, heq n hn⟩

/-- Part (a) with `ε` and `N`: for `n ≥ N`, in every equilibrium by cut points
`1 ≤ α < γ < β ≤ n - 1`, the quotients `α/n`, `β/n`, `γ/n` differ from `A`, `B`, `C`, and the first
player's expected payoff from `V₃(b)`, by less than `ε`. -/
theorem cor_three_a_unif
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β)
    {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n α γ β : ℕ, N ≤ n → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      IsEq n b (betS α β) (callS γ) (callS γ) →
      |(α : ℝ) / n - Af b C| < ε ∧ |(β : ℝ) / n - Bf C| < ε ∧ |(γ : ℝ) / n - C| < ε ∧
      |tot1 n b (betS α β) (callS γ) (callS γ) / ((n : ℝ) * (n - 1) * (n - 2)) -
        V3 b (Af b C) (Bf C) C| < ε := by
  by_contra hcon
  push Not at hcon
  choose n α γ β hN h1 h2 h3 h4 heq hbad using hcon
  obtain ⟨tA, tB, tC, tV⟩ := CorAux.tendsto_all hT hb hC he (n := n) (α := α) (γ := γ) (β := β)
    (tendsto_atTop_mono hN tendsto_id)
    (Eventually.of_forall fun i => ⟨h1 i, h2 i, h3 i, h4 i, heq i⟩)
  have ev := fun {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) =>
    (Metric.tendsto_nhds.1 h) ε hε
  obtain ⟨i, eA, eB, eC, eV⟩ := ((ev tA).and ((ev tB).and ((ev tC).and (ev tV)))).exists
  rw [Real.dist_eq] at eA eB eC eV
  exact absurd eV (not_lt.2 (hbad i eA eB eC))

/-! ### Part (b): the conditions near the limit, and recurrence -/

namespace CorAux

/-- `L₁`: the limit of `D(α)/n` for cut points `α = n A + a`, `γ = n C + c`. -/
def L1 (b A C a c : ℝ) : ℝ := 2 * (b + 3) * C * c - 6 * A * a + 3 * A - 3 * (b + 3) * C + 3 * b

/-- `L₂`: the limit of `D(β)/(b n)` for cut points `β = n B + e`, `γ = n C + c`. -/
def L2 (B C e c : ℝ) : ℝ := (6 * B - 2 * C) * e - 2 * B * c - 3 * B + 2 * C + 3

/-- `L₃`: the limit of `(α Q - b (n - 2)(n - β))/n`. -/
def L3 (b A B C a e c : ℝ) : ℝ :=
  ((2 * b + 3) * C - b) * a + A * ((2 * b + 3) * c - 2 * b - 6) + b * e + 2 * b * (1 - B)

/-- The deviations `(a, e, c)` lie in the open parallelepiped `R`: `-6A < L₁ < 0`,
`0 < L₂ < 6B - 2C` and `-(2b + 3)A < L₃ < 0`. -/
structure InR (b A B C a e c : ℝ) : Prop where
  gt1 : -(6 * A) < L1 b A C a c
  lt1 : L1 b A C a c < 0
  gt2 : 0 < L2 B C e c
  lt2 : L2 B C e c < 6 * B - 2 * C
  gt3 : -((2 * b + 3) * A) < L3 b A B C a e c
  lt3 : L3 b A B C a e c < 0

lemma D_low {n : ℕ} {b : ℝ} {γ x : ℕ} (h : x < γ) : D n b γ x =
    (b + 3) * ((γ : ℝ) - 1) * (γ - 2) - b * ((n : ℝ) - 1) * (n - 2) - 3 * x * ((x : ℝ) - 1) :=
  ite_eq_left h

lemma D_high {n : ℕ} {b : ℝ} {γ x : ℕ} (h : γ ≤ x) : D n b γ x =
    b * (((x : ℝ) - 1) * (3 * x - 2 * γ) - ((n : ℝ) - 1) * (n - 2)) :=
  ite_eq_right (not_lt.2 h)

/-- The terms of order 1 of `D(α)`, of `D(β)/b` and of `α Q - b (n - 2)(n - β)`. -/
def K1 (b a c : ℝ) : ℝ := (b + 3) * (c ^ 2 - 3 * c + 2) - 2 * b - 3 * (a ^ 2 - a)
def K2 (e c : ℝ) : ℝ := 3 * e ^ 2 - 2 * e * c - 3 * e + 2 * c - 2
def K3 (b a e c : ℝ) : ℝ := a * ((2 * b + 3) * c - 2 * b - 6) - 2 * b * e

/-- If the deviations of the cut points tend to a point of `R`, the conditions of the theorem hold
eventually. -/
lemma eventually_condT {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {a e c : ℝ}
    (hR : InR b (Af b C) (Bf C) C a e c) {ι : Type*} {l : Filter ι} {n α γ β : ι → ℕ}
    (hn : Tendsto n l atTop)
    (hα : Tendsto (fun i => (α i : ℝ) - n i * Af b C) l (𝓝 a))
    (hβ : Tendsto (fun i => (β i : ℝ) - n i * Bf C) l (𝓝 e))
    (hγ : Tendsto (fun i => (γ i : ℝ) - n i * C) l (𝓝 c)) :
    ∀ᶠ i in l, 1 ≤ α i ∧ α i < γ i ∧ γ i < β i ∧ β i + 1 ≤ n i ∧
      CondT (n i) b (α i) (γ i) (β i) := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := KNGaps.NewmanThree.order hb hC
  have hA2 := KNGaps.NewmanThree.A_sq hb hC
  have hB2 := KNGaps.NewmanThree.B_eq C
  have hq : 0 < (2 * b + 3) * C - b := by
    have := KNGaps.NewmanThree.lin_pos hb (hA0.trans hAC).le
      (KNGaps.NewmanThree.gt_of_c0 hb hC).le
    linarith
  set A := Af b C
  set B := Bf C
  have ht : Tendsto (fun i => 1 / (n i : ℝ)) l (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn
  have lim : ∀ {F : ℝ → ℝ → ℝ → ℝ → ℝ},
      (Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) → 0 < F 0 a e c →
      ∀ᶠ i in l, 0 < F (1 / (n i : ℝ)) (α i - n i * A) (β i - n i * B) (γ i - n i * C) :=
    fun hF h0 => (tendsto4 ht hα hβ hγ hF).eventually_const_lt h0
  have p1 := lim (F := fun t a _ _ => A + t * a) (by fun_prop) (by linarith)
  have p2 := lim (F := fun t a _ c => C - A + t * (c - a)) (by fun_prop) (by linarith)
  have p3 := lim (F := fun t _ e c => B - C + t * (e - c)) (by fun_prop) (by linarith)
  have p4 := lim (F := fun t _ e _ => 1 - B - t * e) (by fun_prop) (by linarith)
  have p5 := lim (F := fun t a _ c => -(L1 b A C a c + t * K1 b a c))
    (by unfold L1 K1; fun_prop) (by linarith [hR.lt1])
  have p6 := lim (F := fun t a _ c => L1 b A C a c + 6 * A + t * (K1 b a c + 6 * a - 6))
    (by unfold L1 K1; fun_prop) (by linarith [hR.gt1])
  have p7 := lim (F := fun t _ e c => L2 B C e c + t * K2 e c)
    (by unfold L2 K2; fun_prop) (by linarith [hR.gt2])
  have p8 := lim (F := fun t _ e c => 6 * B - 2 * C - L2 B C e c -
    t * (K2 e c - 6 * e + 2 * c + 6)) (by unfold L2 K2; fun_prop) (by linarith [hR.lt2])
  have p9 := lim (F := fun t a e c => L3 b A B C a e c + (2 * b + 3) * A +
    t * (K3 b a e c + (2 * b + 3) * a)) (by unfold L3 K3; fun_prop) (by linarith [hR.gt3])
  have p10 := lim (F := fun t a e c => -(L3 b A B C a e c + t * K3 b a e c))
    (by unfold L3 K3; fun_prop) (by linarith [hR.lt3])
  have p11 := lim (F := fun t a e c => (2 * b + 3) * C - b - L3 b A B C a e c -
    t * (K3 b a e c - ((2 * b + 3) * c - 2 * b - 6)))
    (by unfold L3 K3; fun_prop) (by linarith [hR.lt3])
  filter_upwards [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, hn.eventually_ge_atTop 1]
    with i q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 hi
  clear p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 lim
  have hN : (0 : ℝ) < n i := by exact_mod_cast hi
  have hNt : (n i : ℝ) * (1 / n i) = 1 := by field_simp
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, (α i : ℝ) - n i * A = a' := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : ℝ, (β i : ℝ) - n i * B = e' := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, (γ i : ℝ) - n i * C = c' := ⟨_, rfl⟩
  rw [ha'] at q1 q2 q5 q6 q9 q10 q11
  rw [he'] at q3 q4 q7 q8 q9 q10 q11
  rw [hc'] at q2 q3 q5 q6 q7 q8 q9 q10 q11
  have hα' : (α i : ℝ) = n i * A + a' := by linarith
  have hβ' : (β i : ℝ) = n i * B + e' := by linarith
  have hγ' : (γ i : ℝ) = n i * C + c' := by linarith
  have h1 : (0 : ℝ) < α i :=
    (mul_pos hN q1).trans_eq (by linear_combination a' * hNt - hα')
  have h2 : (α i : ℝ) < γ i := sub_pos.1 ((mul_pos hN q2).trans_eq
    (by linear_combination (c' - a') * hNt - hγ' + hα'))
  have h3 : (γ i : ℝ) < β i := sub_pos.1 ((mul_pos hN q3).trans_eq
    (by linear_combination (e' - c') * hNt - hβ' + hγ'))
  have h4 : (β i : ℝ) < n i := sub_pos.1 ((mul_pos hN q4).trans_eq
    (by linear_combination -e' * hNt + hβ'))
  have g1 : 1 ≤ α i := by exact_mod_cast h1
  have g2 : α i < γ i := by exact_mod_cast h2
  have g3 : γ i < β i := by exact_mod_cast h3
  have g4 : β i + 1 ≤ n i := by exact_mod_cast h4
  have hG : (α i : ℝ) * Q (n i) b (γ i) - b * ((n i : ℝ) - 2) * (n i - β i) =
      n i * (L3 b A B C a' e' c' + 1 / n i * K3 b a' e' c') := by
    unfold Q L3 K3
    rw [hα', hβ', hγ']
    linear_combination (n i : ℝ) ^ 2 * he - (a' * ((2 * b + 3) * c' - 2 * b - 6) - 2 * b * e') * hNt
  have hQ : Q (n i) b (γ i) =
      n i * ((2 * b + 3) * C - b + 1 / n i * ((2 * b + 3) * c' - 2 * b - 6)) := by
    unfold Q
    rw [hγ']
    linear_combination -((2 * b + 3) * c' - 2 * b - 6) * hNt
  refine ⟨g1, g2, g3, g4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [D_low (by omega), Nat.cast_pred (by omega)]
    refine ((mul_pos hN q6).trans_eq ?_).le
    rw [hα', hγ']
    unfold L1 K1
    linear_combination (n i : ℝ) ^ 2 * hA2 +
      ((b + 3) * (c' ^ 2 - 3 * c' + 2) - 2 * b - 3 * (a' ^ 2 - a') + 6 * a' - 6) * hNt
  · rw [D_low g2, ← neg_nonneg]
    refine ((mul_pos hN q5).trans_eq ?_).le
    rw [hα', hγ']
    unfold L1 K1
    linear_combination -(n i : ℝ) ^ 2 * hA2 -
      ((b + 3) * (c' ^ 2 - 3 * c' + 2) - 2 * b - 3 * (a' ^ 2 - a')) * hNt
  · rw [D_high (by omega), Nat.cast_pred (by omega)]
    refine mul_nonpos_of_nonneg_of_nonpos hb.le ?_
    rw [← neg_nonneg]
    refine ((mul_pos hN q8).trans_eq ?_).le
    rw [hβ', hγ']
    unfold L2 K2
    linear_combination (n i : ℝ) ^ 2 * hB2 -
      (3 * e' ^ 2 - 2 * e' * c' - 3 * e' + 2 * c' - 2 - 6 * e' + 2 * c' + 6) * hNt
  · rw [D_high g3.le]
    refine mul_nonneg hb.le ((mul_pos hN q7).trans_eq ?_).le
    rw [hβ', hγ']
    unfold L2 K2
    linear_combination -(n i : ℝ) ^ 2 * hB2 +
      (3 * e' ^ 2 - 2 * e' * c' - 3 * e' + 2 * c' - 2) * hNt
  · rw [hG]
    have := mul_pos hN q9
    have e1 : n i * (L3 b A B C a' e' c' + (2 * b + 3) * A +
        1 / n i * (K3 b a' e' c' + (2 * b + 3) * a')) =
        n i * (L3 b A B C a' e' c' + 1 / n i * K3 b a' e' c') + (2 * b + 3) * α i := by
      rw [hα']
      linear_combination (2 * b + 3) * a' * hNt
    linarith
  · rw [hG, le_min_iff, hQ]
    have m10 := mul_pos hN q10
    have m11 := mul_pos hN q11
    constructor <;> linarith

/-- The distance of `q A` from the nearest whole number is the norm of `q A` in the circle. -/
lemma tendsto_round {A : ℝ} {q : ℕ → ℕ}
    (h : Tendsto (fun k => q k • (A : UnitAddCircle)) atTop (𝓝 0)) :
    Tendsto (fun k => (round ((q k : ℝ) * A) : ℝ) - q k * A) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr fun k => ?_
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq, Real.norm_eq_abs, abs_sub_comm]

/-- Recurrence: there are arbitrarily large `q` for which `q A`, `q B` and `q C` are all close to
whole numbers. -/
lemma exists_rec {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ q pA pB pC : ℕ → ℕ, StrictMono q ∧
      Tendsto (fun k => (pA k : ℝ) - q k * A) atTop (𝓝 0) ∧
      Tendsto (fun k => (pB k : ℝ) - q k * B) atTop (𝓝 0) ∧
      Tendsto (fun k => (pC k : ℝ) - q k * C) atTop (𝓝 0) := by
  obtain ⟨q, hq, hqt⟩ := (mapClusterPt_zero_atTop_nsmul
    ((A : UnitAddCircle), (B : UnitAddCircle), (C : UnitAddCircle))).tendsto_subseq
  obtain ⟨tA, tBC⟩ := (Prod.tendsto_iff _ _).1 hqt
  obtain ⟨tB, tC⟩ := (Prod.tendsto_iff _ _).1 tBC
  have key : ∀ {X : ℝ}, 0 ≤ X → Tendsto (fun k => q k • (X : UnitAddCircle)) atTop (𝓝 0) →
      Tendsto (fun k => ((round ((q k : ℝ) * X)).toNat : ℝ) - q k * X) atTop (𝓝 0) := by
    intro X hX h
    refine (tendsto_round h).congr fun k => ?_
    have h0 : 0 ≤ round ((q k : ℝ) * X) := by
      rw [round_eq]
      exact Int.floor_nonneg.2 (by positivity)
    have h1 : (((round ((q k : ℝ) * X)).toNat : ℤ) : ℝ) = (round ((q k : ℝ) * X) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    rw [← h1, Int.cast_natCast]
  exact ⟨q, _, _, _, hq, key hA tA, key hB tB, key hC tC⟩

/-- If the deviations at `n₁` lie in `R`, the conditions hold for infinitely many `n`. -/
lemma infinite_condT {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {n₁ α₁ β₁ γ₁ : ℕ}
    (hR : InR b (Af b C) (Bf C) C (α₁ - n₁ * Af b C) (β₁ - n₁ * Bf C) (γ₁ - n₁ * C)) :
    {n : ℕ | ∃ α γ β : ℕ, 1 ≤ α ∧ α < γ ∧ γ < β ∧ β + 1 ≤ n ∧ CondT n b α γ β}.Infinite := by
  obtain ⟨hA0, hAC, hCB, -⟩ := KNGaps.NewmanThree.order hb hC
  obtain ⟨q, pA, pB, pC, hq, tA, tB, tC⟩ :=
    exists_rec hA0.le (hA0.trans (hAC.trans hCB)).le (hA0.trans hAC).le
  have hn : Tendsto (fun k => n₁ + q k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left _ _) hq.tendsto_atTop
  have key : ∀ {X : ℝ} {x : ℕ} {p : ℕ → ℕ},
      Tendsto (fun k => (p k : ℝ) - q k * X) atTop (𝓝 0) →
      Tendsto (fun k => ((x + p k : ℕ) : ℝ) - ((n₁ + q k : ℕ) : ℝ) * X) atTop
        (𝓝 (x - n₁ * X)) := by
    intro X x p h
    have := h.const_add ((x : ℝ) - n₁ * X)
    rw [add_zero] at this
    refine this.congr fun k => ?_
    push_cast
    ring
  have ev := eventually_condT hb hC he hR hn (key tA) (key tB) (key tC)
  exact Nat.frequently_atTop_iff_infinite.1
    (hn.frequently (ev.frequently.mono fun k h => ⟨_, _, _, h⟩))

/-! ### Bounds for the thresholds -/

lemma Af_le_of {b c a : ℝ} (ha : 0 ≤ a) (h : (b + 3) * c ^ 2 - b ≤ 3 * a ^ 2) : Af b c ≤ a :=
  Real.sqrt_le_iff.2 ⟨ha, by linarith⟩

lemma le_Af_of {b c a : ℝ} (h : 3 * a ^ 2 ≤ (b + 3) * c ^ 2 - b) : a ≤ Af b c :=
  Real.le_sqrt_of_sq_le (by linarith)

lemma Bf_le_of {c d : ℝ} (h0 : c ≤ 3 * d) (h : 1 + 2 * c * d ≤ 3 * d ^ 2) : Bf c ≤ d := by
  have : √(c ^ 2 + 3) ≤ 3 * d - c := Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  unfold Bf
  linarith

lemma le_Bf_of {c d : ℝ} (h : 3 * d ^ 2 ≤ 1 + 2 * c * d) : d ≤ Bf c := by
  have : 3 * d - c ≤ √(c ^ 2 + 3) := Real.le_sqrt_of_sq_le (by linarith)
  unfold Bf
  linarith

section bounds

variable {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
  (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C))
include hb hC he

/-- A lower bound for the root. -/
lemma lt_root {c a d : ℝ} (hl : b ≤ 2 * b * c + 3 * c) (ha : 0 ≤ a)
    (hA : (b + 3) * c ^ 2 - b ≤ 3 * a ^ 2) (h0 : c ≤ 3 * d) (hB : 1 + 2 * c * d ≤ 3 * d ^ 2)
    (h : a * (2 * b * c + 3 * c - b) < b * (1 - d)) : c < C := by
  by_contra hn
  have h1 : KNGaps.NewmanThree.phi b C ≤ KNGaps.NewmanThree.phi b c := by
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · exact (KNGaps.NewmanThree.phi_lt hb hC.1.le h).le
    · rw [h]
  unfold KNGaps.NewmanThree.phi at h1
  have h2 : Af b c * (2 * b * c + 3 * c - b) ≤ a * (2 * b * c + 3 * c - b) :=
    mul_le_mul_of_nonneg_right (Af_le_of ha hA) (by linarith)
  have h3 : b * (1 - d) ≤ b * (1 - Bf c) :=
    mul_le_mul_of_nonneg_left (by linarith [Bf_le_of h0 hB]) hb.le
  linarith

omit hC in
/-- An upper bound for the root. -/
lemma root_lt {c a d : ℝ} (hc : 0 ≤ c) (hl : b ≤ 2 * b * c + 3 * c)
    (hA : 3 * a ^ 2 ≤ (b + 3) * c ^ 2 - b) (hB : 3 * d ^ 2 ≤ 1 + 2 * c * d)
    (h : b * (1 - d) < a * (2 * b * c + 3 * c - b)) : C < c := by
  by_contra hn
  have hc0 : √(b / (b + 3)) ≤ c := by
    rw [Real.sqrt_le_iff]
    refine ⟨hc, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h1 : KNGaps.NewmanThree.phi b c ≤ KNGaps.NewmanThree.phi b C := by
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · exact (KNGaps.NewmanThree.phi_lt hb hc0 h).le
    · rw [h]
  unfold KNGaps.NewmanThree.phi at h1
  have h2 : a * (2 * b * c + 3 * c - b) ≤ Af b c * (2 * b * c + 3 * c - b) :=
    mul_le_mul_of_nonneg_right (le_Af_of hA) (by linarith)
  have h3 : b * (1 - Bf c) ≤ b * (1 - d) :=
    mul_le_mul_of_nonneg_left (by linarith [le_Bf_of hB]) hb.le
  linarith

omit hC he in
/-- Bounds for `A` and `B` from bounds for `C`. -/
lemma AB_bounds {c c' : ℝ} (hc : 0 ≤ c) (h1 : c < C) (h2 : C < c') {a a' d d' : ℝ}
    (ha : 3 * a ^ 2 ≤ (b + 3) * c ^ 2 - b) (ha0 : 0 ≤ a')
    (ha' : (b + 3) * c' ^ 2 - b ≤ 3 * a' ^ 2)
    (hd : 3 * d ^ 2 ≤ 1 + 2 * c * d) (hd0 : c' ≤ 3 * d') (hd' : 1 + 2 * c' * d' ≤ 3 * d' ^ 2) :
    (a ≤ Af b C ∧ Af b C ≤ a') ∧ (d ≤ Bf C ∧ Bf C ≤ d') :=
  ⟨⟨(le_Af_of ha).trans (KNGaps.NewmanThree.Af_le hb hc h1.le),
    (KNGaps.NewmanThree.Af_le hb (hc.trans h1.le) h2.le).trans (Af_le_of ha0 ha')⟩,
   ⟨(le_Bf_of hd).trans (KNGaps.NewmanThree.Bf_lt hc h1).le,
    (KNGaps.NewmanThree.Bf_lt (hc.trans h1.le) h2).le.trans (Bf_le_of hd0 hd')⟩⟩

end bounds

/-- `b = 1`: bounds for the thresholds. -/
lemma bounds_one {C : ℝ} (hC : C ∈ Set.Ioo (√((1 : ℝ) / (1 + 3))) 1)
    (he : Af 1 C * (2 * 1 * C + 3 * C - 1) = 1 * (1 - Bf C)) :
    (0.5151835330753 < C ∧ C < 0.5151835330754) ∧
    (0.1433600258182 ≤ Af 1 C ∧ Af 1 C ≤ 0.1433600258187) ∧
    (0.7740764028038 ≤ Bf C ∧ Bf C ≤ 0.774076402804) := by
  have hb : (0 : ℝ) < 1 := by norm_num
  have c1 : 0.5151835330753 < C :=
    lt_root (a := 0.1433600258182117) (d := 0.7740764028038966) hb hC he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : C < 0.5151835330754 :=
    root_lt (a := 0.1433600258186907) (d := 0.7740764028039394) hb he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨c1, c2⟩, AB_bounds hb (by norm_num) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `b = 1`: for the 38 cards and the cut points `α = 5`, `γ = 20`, `β = 30` the deviations lie in
`R`. -/
lemma inR_one {C : ℝ} (hC : C ∈ Set.Ioo (√((1 : ℝ) / (1 + 3))) 1)
    (he : Af 1 C * (2 * 1 * C + 3 * C - 1) = 1 * (1 - Bf C)) :
    InR 1 (Af 1 C) (Bf C) C ((5 : ℕ) - (38 : ℕ) * Af 1 C) ((30 : ℕ) - (38 : ℕ) * Bf C)
      ((20 : ℕ) - (38 : ℕ) * C) := by
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, b1, b2⟩ := bounds_one hC he
  have hA := KNGaps.NewmanThree.A_sq (by norm_num : (0 : ℝ) < 1) hC
  have hB := KNGaps.NewmanThree.B_eq C
  generalize Af 1 C = A at *
  generalize Bf C = B at *
  push_cast
  constructor
  · unfold L1; linarith
  · unfold L1; linarith
  · unfold L2; linarith
  · unfold L2; linarith
  · unfold L3; linarith
  · unfold L3; linarith

/-- `b = 2`: bounds for the thresholds. -/
lemma bounds_two {C : ℝ} (hC : C ∈ Set.Ioo (√((2 : ℝ) / (2 + 3))) 1)
    (he : Af 2 C * (2 * 2 * C + 3 * C - 2) = 2 * (1 - Bf C)) :
    (0.6413041159851 < C ∧ C < 0.6413041159852) ∧
    (0.1370581943277 ≤ Af 2 C ∧ Af 2 C ≤ 0.1370581943286) ∧
    (0.8294222497953 ≤ Bf C ∧ Bf C ≤ 0.8294222497955) := by
  have hb : (0 : ℝ) < 2 := by norm_num
  have c1 : 0.6413041159851 < C :=
    lt_root (a := 0.1370581943277538) (d := 0.8294222497953553) hb hC he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : C < 0.6413041159852 :=
    root_lt (a := 0.1370581943285336) (d := 0.8294222497954001) hb he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨c1, c2⟩, AB_bounds hb (by norm_num) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `b = 2`: for the 29 cards and the cut points `α = 4`, `γ = 19`, `β = 24` the deviations lie in
`R`. -/
lemma inR_two {C : ℝ} (hC : C ∈ Set.Ioo (√((2 : ℝ) / (2 + 3))) 1)
    (he : Af 2 C * (2 * 2 * C + 3 * C - 2) = 2 * (1 - Bf C)) :
    InR 2 (Af 2 C) (Bf C) C ((4 : ℕ) - (29 : ℕ) * Af 2 C) ((24 : ℕ) - (29 : ℕ) * Bf C)
      ((19 : ℕ) - (29 : ℕ) * C) := by
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, b1, b2⟩ := bounds_two hC he
  have hA := KNGaps.NewmanThree.A_sq (by norm_num : (0 : ℝ) < 2) hC
  have hB := KNGaps.NewmanThree.B_eq C
  generalize Af 2 C = A at *
  generalize Bf C = B at *
  push_cast
  constructor
  · unfold L1; linarith
  · unfold L1; linarith
  · unfold L2; linarith
  · unfold L2; linarith
  · unfold L3; linarith
  · unfold L3; linarith

/-- `b = 3`: bounds for the thresholds. -/
lemma bounds_three {C : ℝ} (hC : C ∈ Set.Ioo (√((3 : ℝ) / (3 + 3))) 1)
    (he : Af 3 C * (2 * 3 * C + 3 * C - 3) = 3 * (1 - Bf C)) :
    (0.7123183337707 < C ∧ C < 0.7123183337708) ∧
    (0.1216339477766 ≤ Af 3 C ∧ Af 3 C ≤ 0.1216339477779) ∧
    (0.861707674745 ≤ Bf C ∧ Bf C ≤ 0.8617076747452) := by
  have hb : (0 : ℝ) < 3 := by norm_num
  have c1 : 0.7123183337707 < C :=
    lt_root (a := 0.1216339477766497) (d := 0.8617076747450698) hb hC he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : C < 0.7123183337708 :=
    root_lt (a := 0.1216339477778209) (d := 0.8617076747451157) hb he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨c1, c2⟩, AB_bounds hb (by norm_num) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `b = 3`: for the 50 cards and the cut points `α = 6`, `γ = 36`, `β = 43` the deviations lie in
`R`. -/
lemma inR_three {C : ℝ} (hC : C ∈ Set.Ioo (√((3 : ℝ) / (3 + 3))) 1)
    (he : Af 3 C * (2 * 3 * C + 3 * C - 3) = 3 * (1 - Bf C)) :
    InR 3 (Af 3 C) (Bf C) C ((6 : ℕ) - (50 : ℕ) * Af 3 C) ((43 : ℕ) - (50 : ℕ) * Bf C)
      ((36 : ℕ) - (50 : ℕ) * C) := by
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, b1, b2⟩ := bounds_three hC he
  have hA := KNGaps.NewmanThree.A_sq (by norm_num : (0 : ℝ) < 3) hC
  have hB := KNGaps.NewmanThree.B_eq C
  generalize Af 3 C = A at *
  generalize Bf C = B at *
  push_cast
  constructor
  · unfold L1; linarith
  · unfold L1; linarith
  · unfold L2; linarith
  · unfold L2; linarith
  · unfold L3; linarith
  · unfold L3; linarith

/-- `b = 4`: bounds for the thresholds. -/
lemma bounds_four {C : ℝ} (hC : C ∈ Set.Ioo (√((4 : ℝ) / (4 + 3))) 1)
    (he : Af 4 C * (2 * 4 * C + 3 * C - 4) = 4 * (1 - Bf C)) :
    (0.7591773996454 < C ∧ C < 0.7591773996455) ∧
    (0.1071638448458 ≤ Af 4 C ∧ Af 4 C ≤ 0.1071638448476) ∧
    (0.883433829913 ≤ Bf C ∧ Bf C ≤ 0.8834338299131) := by
  have hb : (0 : ℝ) < 4 := by norm_num
  have c1 : 0.7591773996454 < C :=
    lt_root (a := 0.1071638448458866) (d := 0.8834338299130005) hb hC he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : C < 0.7591773996455 :=
    root_lt (a := 0.1071638448475395) (d := 0.8834338299130471) hb he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨c1, c2⟩, AB_bounds hb (by norm_num) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- `b = 4`: for the 101 cards and the cut points `α = 11`, `γ = 77`, `β = 89` the deviations lie in
`R`. -/
lemma inR_four {C : ℝ} (hC : C ∈ Set.Ioo (√((4 : ℝ) / (4 + 3))) 1)
    (he : Af 4 C * (2 * 4 * C + 3 * C - 4) = 4 * (1 - Bf C)) :
    InR 4 (Af 4 C) (Bf C) C ((11 : ℕ) - (101 : ℕ) * Af 4 C) ((89 : ℕ) - (101 : ℕ) * Bf C)
      ((77 : ℕ) - (101 : ℕ) * C) := by
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, b1, b2⟩ := bounds_four hC he
  have hA := KNGaps.NewmanThree.A_sq (by norm_num : (0 : ℝ) < 4) hC
  have hB := KNGaps.NewmanThree.B_eq C
  generalize Af 4 C = A at *
  generalize Bf C = B at *
  push_cast
  constructor
  · unfold L1; linarith
  · unfold L1; linarith
  · unfold L2; linarith
  · unfold L2; linarith
  · unfold L3; linarith
  · unfold L3; linarith

/-- The four decks are themselves equilibria by cut points. -/
lemma condT_start : CondT 38 1 5 20 30 ∧ CondT 29 2 4 19 24 ∧ CondT 50 3 6 36 43 ∧
    CondT 101 4 11 77 89 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [D, Q]

end CorAux

/-- The statement behind part (b), for every `b > 0`: if for one deck size `n₁` there are whole
numbers `α₁`, `β₁`, `γ₁` whose deviations `α₁ - n₁ A`, `β₁ - n₁ B`, `γ₁ - n₁ C` lie in the open
parallelepiped `R`, then for infinitely many `n` there are cut points `1 ≤ α < γ < β ≤ n - 1` that
form an equilibrium. -/
theorem infinite_of_inR
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β)
    {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    (he : Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C)) {n₁ α₁ β₁ γ₁ : ℕ}
    (hR : CorAux.InR b (Af b C) (Bf C) C (α₁ - n₁ * Af b C) (β₁ - n₁ * Bf C) (γ₁ - n₁ * C)) :
    {n : ℕ | ∃ α γ β : ℕ, 1 ≤ α ∧ α < γ ∧ γ < β ∧ β + 1 ≤ n ∧
      IsEq n b (betS α β) (callS γ) (callS γ)}.Infinite := by
  refine (CorAux.infinite_condT hb hC he hR).mono ?_
  rintro n ⟨α, γ, β, h1, h2, h3, h4, h⟩
  exact ⟨α, γ, β, h1, h2, h3, h4, (hT n b α γ β hb h1 h2 h3 h4).1.2 h⟩

/-- **Corollary `oq:cor:three` (b).** For `b = 1, 2, 3, 4` there are infinitely many deck sizes `n`
with cut points `1 ≤ α < γ < β ≤ n - 1` that form an equilibrium. -/
theorem cor_three_b
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β)
    {b : ℝ} (hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) :
    {n : ℕ | ∃ α γ β : ℕ, 1 ≤ α ∧ α < γ ∧ γ < β ∧ β + 1 ≤ n ∧
      IsEq n b (betS α β) (callS γ) (callS γ)}.Infinite := by
  have hb0 : 0 < b := by rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨C, hC, he⟩ := (KNGaps.NewmanThree.root_unique hb0).exists
  rcases hb with rfl | rfl | rfl | rfl
  · exact infinite_of_inR hT hb0 hC he (CorAux.inR_one hC he)
  · exact infinite_of_inR hT hb0 hC he (CorAux.inR_two hC he)
  · exact infinite_of_inR hT hb0 hC he (CorAux.inR_three hC he)
  · exact infinite_of_inR hT hb0 hC he (CorAux.inR_four hC he)

/-- **Corollary `oq:cor:three`**, both parts. -/
theorem cor_three
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β) :
    (∀ b C : ℝ, 0 < b → C ∈ Set.Ioo (√(b / (b + 3))) 1 →
      Af b C * (2 * b * C + 3 * C - b) = b * (1 - Bf C) →
      ∀ (I : Set ℕ) (α γ β : ℕ → ℕ), I.Infinite →
        (∀ n ∈ I, (1 ≤ α n ∧ α n < γ n ∧ γ n < β n ∧ β n + 1 ≤ n) ∧
          IsEq n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n))) →
        Tendsto (fun n : ℕ => (α n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Af b C)) ∧
        Tendsto (fun n : ℕ => (β n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 (Bf C)) ∧
        Tendsto (fun n : ℕ => (γ n : ℝ) / n) (atTop ⊓ 𝓟 I) (𝓝 C) ∧
        Tendsto (fun n : ℕ => tot1 n b (betS (α n) (β n)) (callS (γ n)) (callS (γ n)) /
          ((n : ℝ) * (n - 1) * (n - 2))) (atTop ⊓ 𝓟 I) (𝓝 (V3 b (Af b C) (Bf C) C))) ∧
    (∀ b : ℝ, b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 →
      {n : ℕ | ∃ α γ β : ℕ, 1 ≤ α ∧ α < γ ∧ γ < β ∧ β + 1 ≤ n ∧
        IsEq n b (betS α β) (callS γ) (callS γ)}.Infinite) :=
  ⟨fun _ _ hb hC he _ _ _ _ hI h => (cor_three_a hT hb hC he hI (fun n hn => (h n hn).1)
    (fun n hn => (h n hn).2)).2, fun _ hb => cor_three_b hT hb⟩

/-! ### The table of the thresholds, and the example after the corollary -/

namespace CorAux

/-- The value of the continuous model at its thresholds: `V₃(b) = 2A³ + b (B - C)(1 - B²)`. -/
lemma V3_eq {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1) :
    V3 b (Af b C) (Bf C) C = 2 * Af b C ^ 3 + b * ((Bf C - C) * (1 - Bf C ^ 2)) := by
  have hA := KNGaps.NewmanThree.A_sq hb hC
  unfold V3
  linear_combination (-Af b C) * hA

/-- Bounds for the value from bounds for the thresholds. -/
lemma V3_bounds {b C : ℝ} (hb : 0 < b) (hC : C ∈ Set.Ioo (√(b / (b + 3))) 1)
    {c c' a a' d d' : ℝ} (hc : c < C ∧ C < c') (ha : a ≤ Af b C ∧ Af b C ≤ a')
    (hd : d ≤ Bf C ∧ Bf C ≤ d') (ha0 : 0 ≤ a) (hd0 : c' ≤ d) (hd1 : d' ≤ 1) :
    2 * a ^ 3 + b * ((d - c') * (1 - d' ^ 2)) ≤ V3 b (Af b C) (Bf C) C ∧
    V3 b (Af b C) (Bf C) C ≤ 2 * a' ^ 3 + b * ((d' - c) * (1 - d ^ 2)) := by
  obtain ⟨hA0, hAC, hCB, hB1⟩ := KNGaps.NewmanThree.order hb hC
  have hB0 : 0 ≤ Bf C := (hA0.trans (hAC.trans hCB)).le
  have hd2 : 0 ≤ d := by linarith
  rw [V3_eq hb hC]
  have e1 : a ^ 3 ≤ Af b C ^ 3 := pow_le_pow_left₀ ha0 ha.1 3
  have e2 : Af b C ^ 3 ≤ a' ^ 3 := pow_le_pow_left₀ hA0.le ha.2 3
  have e3 : d ^ 2 ≤ Bf C ^ 2 := pow_le_pow_left₀ hd2 hd.1 2
  have e4 : Bf C ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ hB0 hd.2 2
  have e5 : d' ^ 2 ≤ 1 := pow_le_one₀ (hB0.trans hd.2) hd1
  constructor
  · have := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hd.1, hc.2] : d - c' ≤ Bf C - C)
      (by linarith : 1 - d' ^ 2 ≤ 1 - Bf C ^ 2) (by linarith) (by linarith)) hb.le
    linarith
  · have := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hd.2, hc.1] : Bf C - C ≤ d' - c)
      (by linarith : 1 - Bf C ^ 2 ≤ 1 - d ^ 2) (by linarith) (by linarith [hd.2, hc.1])) hb.le
    linarith

end CorAux

/-- A row of Table `nw:tab:three`: the numbers are the thresholds `A`, `B`, `C` of the continuous
model and the first player's expected payoff `V₃(b)`, rounded to ten decimals. (The root `c` is
unique, `KNGaps.NewmanThree.root_unique`.) -/
def ThreeRow (b A B C V : ℝ) : Prop :=
  ∀ c, c ∈ Set.Ioo (√(b / (b + 3))) 1 → Af b c * (2 * b * c + 3 * c - b) = b * (1 - Bf c) →
    |Af b c - A| ≤ 5e-11 ∧ |Bf c - B| ≤ 5e-11 ∧ |c - C| ≤ 5e-11 ∧
    |V3 b (Af b c) (Bf c) c - V| ≤ 5e-11

/-- **Table `nw:tab:three`** of the paper. -/
theorem table_three :
    ThreeRow 1 0.1433600258 0.7740764028 0.5151835331 0.1096584420 ∧
    ThreeRow 2 0.1370581943 0.8294222498 0.6413041160 0.1225570747 ∧
    ThreeRow 3 0.1216339478 0.8617076747 0.7123183338 0.1189843909 ∧
    ThreeRow 4 0.1071638448 0.8834338299 0.7591773996 0.1115807054 := by
  refine ⟨fun c hc he => ?_, fun c hc he => ?_, fun c hc he => ?_, fun c hc he => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := CorAux.bounds_one hc he
    obtain ⟨v1, v2⟩ := CorAux.V3_bounds (by norm_num) hc h1 h2 h3 (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at v1 v2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · obtain ⟨h1, h2, h3⟩ := CorAux.bounds_two hc he
    obtain ⟨v1, v2⟩ := CorAux.V3_bounds (by norm_num) hc h1 h2 h3 (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at v1 v2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · obtain ⟨h1, h2, h3⟩ := CorAux.bounds_three hc he
    obtain ⟨v1, v2⟩ := CorAux.V3_bounds (by norm_num) hc h1 h2 h3 (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at v1 v2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · obtain ⟨h1, h2, h3⟩ := CorAux.bounds_four hc he
    obtain ⟨v1, v2⟩ := CorAux.V3_bounds (by norm_num) hc h1 h2 h3 (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at v1 v2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The example after the corollary: for `b = 2` the cut points `α = 2184185`, `γ = 10219944`,
`β = 13217830` form an equilibrium of the deck of 15,936,189 cards, at which the first player's
expected payoff is 0.122557065, against `V₃(2) = 0.122557075` (both rounded to nine decimals). -/
theorem example_two
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β) :
    IsEq 15936189 2 (betS 2184185 13217830) (callS 10219944) (callS 10219944) ∧
    |tot1 15936189 2 (betS 2184185 13217830) (callS 10219944) (callS 10219944) /
      (15936189 * (15936189 - 1) * (15936189 - 2)) - 0.122557065| ≤ 5e-10 ∧
    ∀ C, C ∈ Set.Ioo (√((2 : ℝ) / (2 + 3))) 1 →
      Af 2 C * (2 * 2 * C + 3 * C - 2) = 2 * (1 - Bf C) →
      |V3 2 (Af 2 C) (Bf C) C - 0.122557075| ≤ 5e-10 := by
  obtain ⟨h1, h2⟩ := hT 15936189 2 2184185 10219944 13217830 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hE : IsEq 15936189 2 (betS 2184185 13217830) (callS 10219944) (callS 10219944) :=
    h1.2 (by constructor <;> norm_num [D, Q])
  refine ⟨hE, ?_, fun C hC he => ?_⟩
  · rw [h2 hE, CorAux.sum_D (by norm_num) (by norm_num) (by norm_num), abs_le]
    constructor <;> norm_num
  · have h := (abs_le.1 (table_three.2.1 C hC he).2.2.2)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]

/-- The construction behind the example: the deck of `n₁ = 1133` cards has the equilibrium with the
cut points `α₁ = 155`, `γ₁ = 727`, `β₁ = 940`, whose deviations lie in `R`; and for `q = 15935056`
the numbers `q A`, `q B`, `q C` differ by less than 0.002, which is less than `q^(-1/3)`, from the
whole numbers 2184030, 13216890 and 10219217. The sums `n₁ + q` and so on are the deck size and the
cut points of `example_two`. -/
theorem example_two_start
    (hT : ∀ (n : ℕ) (b : ℝ) (α γ β : ℕ), 0 < b → 1 ≤ α → α < γ → γ < β → β + 1 ≤ n →
      ThreeStatement n b α γ β) :
    IsEq 1133 2 (betS 155 940) (callS 727) (callS 727) ∧
    (0.002 : ℝ) ^ 3 * 15935056 < 1 ∧
    ∀ C, C ∈ Set.Ioo (√((2 : ℝ) / (2 + 3))) 1 →
      Af 2 C * (2 * 2 * C + 3 * C - 2) = 2 * (1 - Bf C) →
      CorAux.InR 2 (Af 2 C) (Bf C) C (155 - 1133 * Af 2 C) (940 - 1133 * Bf C) (727 - 1133 * C) ∧
      |15935056 * Af 2 C - 2184030| < 0.002 ∧ |15935056 * Bf C - 13216890| < 0.002 ∧
      |15935056 * C - 10219217| < 0.002 := by
  refine ⟨(hT 1133 2 155 727 940 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1.2 (by constructor <;> norm_num [D, Q]), by norm_num, fun C hC he => ?_⟩
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, b1, b2⟩ := CorAux.bounds_two hC he
  have hA := KNGaps.NewmanThree.A_sq (by norm_num : (0 : ℝ) < 2) hC
  have hB := KNGaps.NewmanThree.B_eq C
  generalize Af 2 C = A at *
  generalize Bf C = B at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold CorAux.L1; linarith
  · unfold CorAux.L1; linarith
  · unfold CorAux.L2; linarith
  · unfold CorAux.L2; linarith
  · unfold CorAux.L3; linarith
  · unfold CorAux.L3; linarith
  all_goals rw [abs_lt]; constructor <;> linarith

end VNOpen.Three
