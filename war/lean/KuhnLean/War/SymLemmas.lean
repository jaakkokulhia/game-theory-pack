import KuhnLean.War.SymDefs

/-!
# Lemmas `lem:diff` and `lem:stable` (Section `sec:sym`)

* Lemma `lem:diff`: `lem_diff`. For every mixed strategy `q` and every `t ∈ X`,
  `U_q(t) = V(1 - Q_t) + αVq_t - ∑_{j=1}^t Q_j`, and for `t < x`
  `U_q(t+1) - U_q(t) = (1-α)Vq_t + αVq_{t+1} - Q_{t+1}`.
  The general forms: `U_succ_sub` (the difference, for every `q : ℕ → ℝ`) and `U_eq_general`
  (`U_q(t) = V(∑_s q_s - Q_t) + αVq_t - ∑_{j=1}^t Q_j` for every `q`); `U_zero`: `U_q(0) = αVq_0`.
  The lemma holds for all real `V` and `α`, and only `∑_s q_s = 1` is used, not `q ≥ 0`.
* Lemma `lem:stable`: `lem_stable_identity` (the identity
  `zᵀAz = -∑_{j=1}^x Z_j² - (1/2 - α)V ∑_t z_t²` when `∑_t z_t = 0`, for all real `V`, `α`),
  `lem_stable_neg` (`zᵀAz < 0` unless `z = 0`), `lem_stable_neg'` (the same as a disjunction), and
  `symEq_unique` (at most one symmetric equilibrium). For `α = 1/2` the second term of the identity
  vanishes and the strictness comes from the first term alone; the proofs use only
  `(1/2 - α)V ≥ 0`, that is `V ≥ 0` and `α ≤ 1/2`.
-/

namespace War.SymLemmas

open Finset War.SymDefs

/-! ### Lemma `lem:diff` -/

/-- One step of the payoff: `u(t+1, s) - u(t, s) = (1-α)V [s = t] + αV [s = t+1] - [s ≥ t+1]`. -/
theorem u_succ_sub (V α : ℝ) (t s : ℕ) :
    u V α (t + 1) s - u V α t s =
      (1 - α) * V * (if s = t then 1 else 0) + α * V * (if s = t + 1 then 1 else 0)
        - (if t + 1 ≤ s then 1 else 0) := by
  unfold u
  split_ifs <;> first | (exfalso; omega) | (subst_vars; push_cast; ring)

theorem sum_mul_indicator_eq (x : ℕ) (q : ℕ → ℝ) {a : ℕ} (ha : a ≤ x) :
    ∑ s ∈ range (x + 1), q s * (if s = a then 1 else 0) = q a := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_range_of_le ha)]

theorem sum_mul_indicator_le (x : ℕ) (q : ℕ → ℝ) (a : ℕ) :
    ∑ s ∈ range (x + 1), q s * (if a ≤ s then 1 else 0) = Q x q a := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold Q
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- The difference formula of Lemma `lem:diff`, for every `q : ℕ → ℝ`. -/
theorem U_succ_sub (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) {t : ℕ} (ht : t < x) :
    U V α x q (t + 1) - U V α x q t =
      (1 - α) * V * q t + α * V * q (t + 1) - Q x q (t + 1) := by
  unfold U
  rw [← Finset.sum_sub_distrib]
  have h : ∀ s ∈ range (x + 1), q s * u V α (t + 1) s - q s * u V α t s =
      (1 - α) * V * (q s * (if s = t then 1 else 0)) +
        α * V * (q s * (if s = t + 1 then 1 else 0)) - q s * (if t + 1 ≤ s then 1 else 0) := by
    intro s _
    rw [← mul_sub, u_succ_sub]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_mul_indicator_eq x q (by omega), sum_mul_indicator_eq x q (by omega),
    sum_mul_indicator_le]

/-- `U_q(0) = αVq_0`. -/
theorem U_zero (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) : U V α x q 0 = α * V * q 0 := by
  unfold U
  rw [Finset.sum_range_succ']
  have h : ∀ s ∈ range x, q (s + 1) * u V α 0 (s + 1) = 0 := by
    intro s _
    unfold u
    simp
  rw [Finset.sum_eq_zero h]
  unfold u
  simp only [lt_self_iff_false, ↓reduceIte, CharP.cast_eq_zero, sub_zero, zero_add]
  ring

theorem Q_zero (x : ℕ) (q : ℕ → ℝ) : Q x q 0 = ∑ s ∈ range (x + 1), q s := by
  unfold Q
  rw [Finset.range_eq_Ico]

theorem Q_succ (x : ℕ) (q : ℕ → ℝ) {t : ℕ} (ht : t ≤ x) : Q x q t = q t + Q x q (t + 1) := by
  unfold Q
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem Q_of_gt (x : ℕ) (q : ℕ → ℝ) {t : ℕ} (ht : x < t) : Q x q t = 0 := by
  unfold Q
  rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]

/-- The closed formula of Lemma `lem:diff` for every `q : ℕ → ℝ`:
`U_q(t) = V(∑_s q_s - Q_t) + αVq_t - ∑_{j=1}^t Q_j`. -/
theorem U_eq_general (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) {t : ℕ} (ht : t ≤ x) :
    U V α x q t =
      V * ((∑ s ∈ range (x + 1), q s) - Q x q t) + α * V * q t - ∑ j ∈ Icc 1 t, Q x q j := by
  induction t with
  | zero =>
    rw [U_zero, Q_zero]
    simp
  | succ t ih =>
    have h1 := U_succ_sub V α x q (t := t) (by omega)
    have h2 := ih (by omega)
    have h3 := Q_succ x q (t := t) (by omega)
    have h4 : ∑ j ∈ Icc 1 (t + 1), Q x q j = ∑ j ∈ Icc 1 t, Q x q j + Q x q (t + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [h4]
    linear_combination h1 + h2 - V * h3

/-- **Lemma `lem:diff`.** For every mixed strategy `q` and every `t ∈ X`,
`U_q(t) = V(1 - Q_t) + αVq_t - ∑_{j=1}^t Q_j`, and for `t < x`,
`U_q(t+1) - U_q(t) = (1-α)Vq_t + αVq_{t+1} - Q_{t+1}`. -/
theorem lem_diff (V α : ℝ) (x : ℕ) (q : ℕ → ℝ) (hq : IsMixed x q) :
    (∀ t ≤ x, U V α x q t = V * (1 - Q x q t) + α * V * q t - ∑ j ∈ Icc 1 t, Q x q j) ∧
    (∀ t < x, U V α x q (t + 1) - U V α x q t =
      (1 - α) * V * q t + α * V * q (t + 1) - Q x q (t + 1)) := by
  refine ⟨fun t ht => ?_, fun t ht => U_succ_sub V α x q ht⟩
  rw [U_eq_general V α x q ht, hq.2.2]

/-! ### Lemma `lem:stable` -/

/-- `u(t, s) = V W_{ts} - M_{ts}` with `W_{ts} = [t > s] + α [t = s]` and `M_{ts} = min(t, s)`. -/
theorem u_eq_W_sub_min (V α : ℝ) (t s : ℕ) :
    u V α t s =
      V * ((if s < t then 1 else 0) + α * (if t = s then 1 else 0)) - ((min t s : ℕ) : ℝ) := by
  unfold u
  rcases lt_trichotomy s t with h | rfl | h
  · rw [min_eq_right h.le]
    simp [h, h.ne']
  · simp only [lt_self_iff_false, ↓reduceIte, min_self, mul_one, zero_add]
    ring
  · rw [min_eq_left h.le]
    simp [not_lt.mpr h.le, h.ne]

/-- `min(t, s) = ∑_{j=1}^x [t ≥ j] [s ≥ j]` for `t ≤ x` (and every `s`). -/
theorem min_eq_sum {x t : ℕ} (s : ℕ) (ht : t ≤ x) :
    ((min t s : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 x, (if j ≤ t then (1 : ℝ) else 0) * (if j ≤ s then 1 else 0) := by
  have h : ∀ j ∈ Icc 1 x, (if j ≤ t then (1 : ℝ) else 0) * (if j ≤ s then 1 else 0) =
      if j ≤ min t s then 1 else 0 := by
    intro j _
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_boole]
  have hf : (Icc 1 x).filter (fun j => j ≤ min t s) = Icc 1 (min t s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf, Nat.card_Icc, Nat.add_sub_cancel]

/-- `zᵀMz = ∑_{j=1}^x Z_j²`. -/
theorem sum_min (x : ℕ) (z : ℕ → ℝ) :
    ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * ((min t s : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 x, (Q x z j) ^ 2 := by
  calc ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * ((min t s : ℕ) : ℝ)
      = ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), ∑ j ∈ Icc 1 x,
          (z t * (if j ≤ t then 1 else 0)) * (z s * (if j ≤ s then 1 else 0)) := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s _ => ?_
        rw [min_eq_sum s (le_of_mem_range ht), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ t ∈ range (x + 1), ∑ j ∈ Icc 1 x, ∑ s ∈ range (x + 1),
          (z t * (if j ≤ t then 1 else 0)) * (z s * (if j ≤ s then 1 else 0)) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ j ∈ Icc 1 x, ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1),
          (z t * (if j ≤ t then 1 else 0)) * (z s * (if j ≤ s then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ j ∈ Icc 1 x, (Q x z j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sum_mul_indicator_le x z j, sq, Finset.sum_mul_sum]

/-- **Lemma `lem:stable`, the identity.** For every `z` with `∑_t z_t = 0`,
`zᵀAz = -∑_{j=1}^x Z_j² - (1/2 - α)V ∑_{t=0}^x z_t²`, where `Z_j = ∑_{t ≥ j} z_t = Q x z j`.
It holds for all real `V` and `α`. -/
theorem lem_stable_identity (V α : ℝ) (x : ℕ) (z : ℕ → ℝ)
    (hz : ∑ t ∈ range (x + 1), z t = 0) :
    bil V α x z z =
      -∑ j ∈ Icc 1 x, (Q x z j) ^ 2 - (1 / 2 - α) * V * ∑ t ∈ range (x + 1), (z t) ^ 2 := by
  set L := ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * (if s < t then (1 : ℝ) else 0)
    with hL
  set G := ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * (if t < s then (1 : ℝ) else 0)
    with hG
  set D := ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * (if t = s then (1 : ℝ) else 0)
    with hD
  have hsum : L + G + D = 0 := by
    have h : (∑ t ∈ range (x + 1), z t) * (∑ s ∈ range (x + 1), z s) = L + G + D := by
      rw [Finset.sum_mul_sum, hL, hG, hD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> first | (exfalso; omega) | ring
    rw [← h, hz, zero_mul]
  have hGL : G = L := by
    rw [hG, hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hD' : D = ∑ t ∈ range (x + 1), (z t) ^ 2 := by
    rw [hD]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left ht, sq]
  have hbil : bil V α x z z = V * L + α * V * D -
      ∑ t ∈ range (x + 1), ∑ s ∈ range (x + 1), z t * z s * ((min t s : ℕ) : ℝ) := by
    unfold bil
    rw [hL, hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [u_eq_W_sub_min]
    ring
  rw [hbil, sum_min, ← hD']
  have hL2 : L = -D / 2 := by linarith
  rw [hL2]
  ring

/-- **Lemma `lem:stable`, the sign.** If `∑_t z_t = 0` and `z ≠ 0` (on `X`), then `zᵀAz < 0`.
Only `V ≥ 0` and `α ≤ 1/2` are used. -/
theorem lem_stable_neg {V α : ℝ} (hV : 0 ≤ V) (hα : α ≤ 1 / 2) (x : ℕ) (z : ℕ → ℝ)
    (hz : ∑ t ∈ range (x + 1), z t = 0) (hne : ∃ t ≤ x, z t ≠ 0) : bil V α x z z < 0 := by
  rw [lem_stable_identity V α x z hz]
  by_contra hcon
  push Not at hcon
  have h1 : 0 ≤ ∑ j ∈ Icc 1 x, (Q x z j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ (1 / 2 - α) * V * ∑ t ∈ range (x + 1), (z t) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hV) (Finset.sum_nonneg fun t _ => sq_nonneg _)
  have h3 : ∑ j ∈ Icc 1 x, (Q x z j) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at h3
  have hZ : ∀ j, 1 ≤ j → Q x z j = 0 := by
    intro j hj
    by_cases hjx : j ≤ x
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp (h3 j (Finset.mem_Icc.mpr ⟨hj, hjx⟩))
    · exact Q_of_gt x z (by omega)
  obtain ⟨t, ht, hzt⟩ := hne
  apply hzt
  have hsplit := Q_succ x z ht
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    have hQ0 : Q x z 0 = 0 := by rw [Q_zero]; exact hz
    linarith [hZ 1 le_rfl]
  · linarith [hZ t hpos, hZ (t + 1) (by omega)]

/-- **Lemma `lem:stable`, the sign, as stated:** for `∑_t z_t = 0`, `zᵀAz < 0` unless `z = 0`. -/
theorem lem_stable_neg' {V α : ℝ} (hV : 0 ≤ V) (hα : α ≤ 1 / 2) (x : ℕ) (z : ℕ → ℝ)
    (hz : ∑ t ∈ range (x + 1), z t = 0) : bil V α x z z < 0 ∨ ∀ t ≤ x, z t = 0 := by
  by_cases h : ∃ t ≤ x, z t ≠ 0
  · exact Or.inl (lem_stable_neg hV hα x z hz h)
  · push Not at h
    exact Or.inr h

/-- Bilinearity: `(p - p')ᵀA(p - p') = pᵀAp - pᵀAp' - p'ᵀAp + p'ᵀAp'`. -/
theorem bil_sub (V α : ℝ) (x : ℕ) (p p' : ℕ → ℝ) :
    bil V α x (fun t => p t - p' t) (fun t => p t - p' t) =
      pay₁ V α x p p - pay₁ V α x p p' - pay₁ V α x p' p + pay₁ V α x p' p' := by
  unfold bil pay₁
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Lemma `lem:stable`, the consequence:** the game has at most one symmetric equilibrium.
Only `V ≥ 0` and `α ≤ 1/2` are used. -/
theorem symEq_unique {V α : ℝ} (hV : 0 ≤ V) (hα : α ≤ 1 / 2) {x : ℕ} {p p' : ℕ → ℝ}
    (hp : IsSymEq V α x p) (hp' : IsSymEq V α x p') : p = p' := by
  have h1 : pay₁ V α x p' p ≤ pay₁ V α x p p := hp.2.2.1 p' hp'.1
  have h2 : pay₁ V α x p p' ≤ pay₁ V α x p' p' := hp'.2.2.1 p hp.1
  have hz : ∑ t ∈ range (x + 1), (p t - p' t) = 0 := by
    rw [Finset.sum_sub_distrib, hp.1.2.2, hp'.1.2.2, sub_self]
  have hnn : 0 ≤ bil V α x (fun t => p t - p' t) (fun t => p t - p' t) := by
    rw [bil_sub]
    linarith
  funext t
  by_cases ht : t ≤ x
  · by_contra hne
    have := lem_stable_neg hV hα x (fun t => p t - p' t) hz ⟨t, ht, sub_ne_zero.mpr hne⟩
    linarith
  · rw [hp.1.2.1 t (by omega), hp'.1.2.1 t (by omega)]

/-- **Lemma `lem:stable`** with the standing hypotheses of the paper (`V > 0`, `0 ≤ α ≤ 1/2`):
the identity, the sign, and at most one symmetric equilibrium. -/
theorem lem_stable {V α : ℝ} (hV : 0 < V) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (x : ℕ) :
    (∀ z : ℕ → ℝ, ∑ t ∈ range (x + 1), z t = 0 →
      bil V α x z z =
        -∑ j ∈ Icc 1 x, (Q x z j) ^ 2 - (1 / 2 - α) * V * ∑ t ∈ range (x + 1), (z t) ^ 2) ∧
    (∀ z : ℕ → ℝ, ∑ t ∈ range (x + 1), z t = 0 → (∃ t ≤ x, z t ≠ 0) → bil V α x z z < 0) ∧
    (∀ p p' : ℕ → ℝ, IsSymEq V α x p → IsSymEq V α x p' → p = p') :=
  ⟨fun z hz => lem_stable_identity V α x z hz,
    fun z hz hne => lem_stable_neg hV.le hα1 x z hz hne,
    fun _ _ hp hp' => symEq_unique hV.le hα1 hp hp'⟩

end War.SymLemmas
