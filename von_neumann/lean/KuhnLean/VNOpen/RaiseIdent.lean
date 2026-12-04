import KuhnLean.VNOpen.RaiseDefs

/-!
# Alternating bids with any number of raises: the identities and the order of the cut points

The parts "Identities" and "Order" of the proof of the theorem on alternating bids with any number of
raises, and the telescoping sum of its part "Value".

* `V_rec`: the recursion `V_ℓ + s_ℓ d_{ℓ+1} V_{ℓ+1} / (d_ℓ σ_{ℓ+1}) = s_{ℓ-1} V_{ℓ-1} / σ_ℓ`, also for `ℓ = 1`
  (with `V_0 = 1 - β_1`) and `ℓ = K` (with `V_{K+1} = 0`).
* `sig_mul_β` (I), `sig_mul_F1`, `sig_mul_F` (II), `ident1`, `ident` (III).
* `V_anti`, `β1_pos`, `β1_lt`, `c_lt_t`, `t_lt_y`, `y_gt`: the order.
* `value_sum`: `β_1² + ∑ d_m V_m² = β_1`.
-/

open Finset

noncomputable section

namespace VNOpen.Raise

variable {K : ℕ} {s : ℕ → ℝ}

namespace Stakes

lemma one_le_s (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K) : 1 ≤ s ℓ := by
  induction ℓ with
  | zero => rw [hs.zero]
  | succ m ih => exact (ih (by omega)).trans (hs.lt m (by omega)).le

lemma s_pos (hs : Stakes K s) {ℓ : ℕ} (h : ℓ ≤ K) : 0 < s ℓ := by linarith [hs.one_le_s h]

lemma d_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < d s ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  unfold d; have := hs.lt m (by omega); simp only [Nat.add_sub_cancel]; linarith

lemma sig_pos (hs : Stakes K s) {ℓ : ℕ} (_h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < sig s ℓ := by
  unfold sig; have := hs.s_pos h2; have := hs.s_pos (ℓ := ℓ - 1) (by omega); linarith

lemma sig_sub_d (_hs : Stakes K s) (ℓ : ℕ) : sig s ℓ - d s ℓ = 2 * s (ℓ - 1) := by
  unfold sig d; ring

lemma sig_add_d (_hs : Stakes K s) (ℓ : ℕ) : sig s ℓ + d s ℓ = 2 * s ℓ := by
  unfold sig d; ring

lemma a_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : 0 < a s ℓ := by
  unfold a
  have := hs.s_pos h2.le
  have := hs.d_pos h1 h2.le
  have := hs.d_pos (ℓ := ℓ + 1) (by omega) h2
  have := hs.sig_pos (ℓ := ℓ + 1) (by omega) h2
  positivity

lemma g_last : g s K K = 0 := by simp [g, gf]

lemma g_of_le {ℓ : ℕ} (h : K ≤ ℓ) : g s K ℓ = 0 := by
  unfold g; rw [Nat.sub_eq_zero_of_le h]; rfl

lemma g_rec {ℓ : ℕ} (h : ℓ < K) : g s K ℓ = a s ℓ / (1 + g s K (ℓ + 1)) := by
  unfold g
  obtain ⟨m, hm⟩ : ∃ m, K - ℓ = m + 1 := ⟨K - ℓ - 1, by omega⟩
  rw [hm, show K - (ℓ + 1) = m by omega]; rfl

lemma g_nonneg (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) : 0 ≤ g s K ℓ := by
  by_cases h2 : K ≤ ℓ
  · rw [g_of_le h2]
  push Not at h2
  -- downward induction
  obtain ⟨m, hm⟩ : ∃ m, K = ℓ + m := ⟨K - ℓ, by omega⟩
  have key : ∀ m ℓ, 1 ≤ ℓ → K = ℓ + m → 0 ≤ g s K ℓ := by
    intro m
    induction m with
    | zero => intro ℓ _ h; rw [g_of_le (by omega)]
    | succ m ih =>
      intro ℓ h1 h
      rw [g_rec (by omega)]
      have h3 := ih (ℓ + 1) (by omega) (by omega)
      exact div_nonneg (hs.a_pos h1 (by omega)).le (by linarith)
  exact key m ℓ h1 hm

lemma g_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : 0 < g s K ℓ := by
  rw [g_rec h2]
  exact div_pos (hs.a_pos h1 h2) (by linarith [hs.g_nonneg (ℓ := ℓ + 1) (by omega)])

lemma g_le_a (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : g s K ℓ ≤ a s ℓ := by
  rw [g_rec h2]
  exact div_le_self (hs.a_pos h1 h2).le (by linarith [hs.g_nonneg (ℓ := ℓ + 1) (by omega)])

end Stakes

open Stakes

lemma V_one : V s K 1 = V1 s K := rfl

lemma V_zero : V s K 0 = 1 - β s K 1 := rfl

lemma t_zero : t s K 0 = β s K 1 := by unfold t; rw [V_zero]; ring

lemma V_succ {ℓ : ℕ} (h : 1 ≤ ℓ) : V s K (ℓ + 1) =
    g s K ℓ * d s ℓ * sig s (ℓ + 1) / (s ℓ * d s (ℓ + 1)) * V s K ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rfl

lemma V_gt (hs : Stakes K s) {ℓ : ℕ} (h : K < ℓ) : V s K ℓ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have := hs.one_le
  rw [V_succ (by omega), g_of_le (by omega)]; simp

lemma V_last (hs : Stakes K s) : V s K (K + 1) = 0 := V_gt hs (by omega)

lemma β_last (hs : Stakes K s) : β s K (K + 1) = 0 := by unfold β; rw [V_last hs]; simp

lemma t_last (hs : Stakes K s) : t s K (K + 1) = 1 := by unfold t; rw [V_last hs]; simp

lemma y_last (hs : Stakes K s) : y s K (K + 1) = c s K K := by
  unfold y; rw [β_last hs]; simp

lemma V1_den_pos (hs : Stakes K s) : 0 < sig s 1 ^ 2 * (1 + g s K 1) + d s 1 := by
  have h1 := hs.sig_pos le_rfl hs.one_le
  have h2 := hs.d_pos le_rfl hs.one_le
  have h3 := hs.g_nonneg (ℓ := 1) le_rfl
  positivity

lemma V_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < V s K ℓ := by
  induction ℓ, h1 using Nat.le_induction with
  | base => rw [V_one]; exact div_pos (hs.sig_pos le_rfl h2) (V1_den_pos hs)
  | succ m hm ih =>
    rw [V_succ hm]
    have := ih (by omega)
    have := hs.g_pos hm (by omega)
    have := hs.d_pos hm (by omega)
    have := hs.sig_pos (ℓ := m + 1) (by omega) h2
    have := hs.s_pos (ℓ := m) (by omega)
    have := hs.d_pos (ℓ := m + 1) (by omega) h2
    positivity

/-- The equation behind the recursion: `s_ℓ d_{ℓ+1} V_{ℓ+1} / (d_ℓ σ_{ℓ+1}) = g_ℓ V_ℓ`. -/
lemma V_mul (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * V s K (ℓ + 1) = g s K ℓ * V s K ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · rw [V_succ h1]
    have := (hs.d_pos h1 h2).ne'
    have := (hs.sig_pos (ℓ := ℓ + 1) (by omega) h).ne'
    have := (hs.s_pos h2).ne'
    have := (hs.d_pos (ℓ := ℓ + 1) (by omega) h).ne'
    field_simp
  · rw [V_last hs, g_last]; ring

/-- **The recursion** `V_ℓ + s_ℓ d_{ℓ+1} V_{ℓ+1} / (d_ℓ σ_{ℓ+1}) = s_{ℓ-1} V_{ℓ-1} / σ_ℓ` for `1 ≤ ℓ ≤ K`. -/
lemma V_rec (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    V s K ℓ + s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * V s K (ℓ + 1) =
      s (ℓ - 1) / sig s ℓ * V s K (ℓ - 1) := by
  rw [V_mul hs h1 h2]
  rcases h1.lt_or_eq with h | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hm : 1 ≤ m := by omega
    have e1 : g s K m * (1 + g s K (m + 1)) = a s m := by
      rw [g_rec (by omega)]
      have : (1 + g s K (m + 1)) ≠ 0 := by
        have := hs.g_nonneg (ℓ := m + 1) (by omega); positivity
      field_simp
    have h3 := (hs.d_pos hm (by omega)).ne'
    have h4 := (hs.sig_pos (ℓ := m + 1) (by omega) h2).ne'
    have h5 := (hs.s_pos (ℓ := m) (by omega)).ne'
    have h6 := (hs.d_pos (ℓ := m + 1) (by omega) h2).ne'
    calc V s K (m + 1) + g s K (m + 1) * V s K (m + 1)
        = (g s K m * (1 + g s K (m + 1))) * (d s m * sig s (m + 1) / (s m * d s (m + 1))) *
            V s K m := by rw [V_succ hm]; ring
      _ = s m / sig s (m + 1) * V s K m := by
          rw [e1]; unfold a; field_simp
  · have h3 := V1_den_pos hs
    have h4 := (hs.sig_pos le_rfl h2).ne'
    simp only [Nat.sub_self]
    rw [V_zero, V_one, hs.zero]
    unfold β
    rw [V_one]
    unfold V1
    field_simp
    ring

/-- (I): `σ_ℓ β_ℓ = d_ℓ V_ℓ`. -/
lemma sig_mul_β (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    sig s ℓ * β s K ℓ = d s ℓ * V s K ℓ := by
  unfold β
  have := (hs.sig_pos h1 h2).ne'
  field_simp

lemma β_pos (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : 0 < β s K ℓ := by
  unfold β
  have := hs.sig_pos h1 h2
  have := hs.d_pos h1 h2
  have := V_pos hs h1 h2
  positivity

lemma β_nonneg (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K + 1) : 0 ≤ β s K ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · exact (β_pos hs h1 (by omega)).le
  · rw [β_last hs]

/-- `M_ℓ = β_ℓ + V_ℓ = 2 s_ℓ V_ℓ / σ_ℓ`, the measure of the hands with which the `ℓ`th bet is made. -/
lemma β_add_V (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    β s K ℓ + V s K ℓ = 2 * s ℓ * V s K ℓ / sig s ℓ := by
  unfold β
  have h3 := (hs.sig_pos h1 h2).ne'
  field_simp
  have := hs.sig_add_d ℓ
  linear_combination (V s K ℓ) * this

/-- `F_1 = c_1 - β_2`, `F_ℓ = β_{ℓ-1} + c_ℓ - t_{ℓ-1} - β_{ℓ+1}`: the measure of the hands that fold to the
`ℓ`th bet. -/
def F (s : ℕ → ℝ) (K ℓ : ℕ) : ℝ :=
  if ℓ = 1 then c s K 1 - β s K 2
  else β s K (ℓ - 1) + c s K ℓ - t s K (ℓ - 1) - β s K (ℓ + 1)

lemma c_one : c s K 1 = (d s 1 + 2 * β s K 1) / sig s 1 + β s K 2 := by simp [c]

lemma c_of_two_le {ℓ : ℕ} (h : 2 ≤ ℓ) : c s K ℓ = t s K (ℓ - 1) - β s K (ℓ - 1) +
    2 * s (ℓ - 1) * (d s (ℓ - 1) + d s ℓ) / (sig s (ℓ - 1) * sig s ℓ) * V s K (ℓ - 1) +
      β s K (ℓ + 1) := by
  unfold c; rw [ite_eq_right (by omega)]

/-- (II) for the first bet: `σ_1 F_1 = d_1 + 2 β_1`. -/
lemma sig_mul_F1 (hs : Stakes K s) : sig s 1 * F s K 1 = d s 1 + 2 * β s K 1 := by
  have h := (hs.sig_pos le_rfl hs.one_le).ne'
  unfold F
  rw [ite_eq_left rfl, c_one]
  field_simp
  ring

/-- (II): `σ_ℓ F_ℓ = (s_ℓ - s_{ℓ-2}) M_{ℓ-1}` for `2 ≤ ℓ ≤ K`. -/
lemma sig_mul_F (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    sig s ℓ * F s K ℓ = (s ℓ - s (ℓ - 2)) * (β s K (ℓ - 1) + V s K (ℓ - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have h3 := (hs.sig_pos (ℓ := m + 2) (by omega) h2).ne'
  have h4 := (hs.sig_pos (ℓ := m + 1) (by omega) (by omega)).ne'
  unfold F
  rw [ite_eq_right (by omega), c_of_two_le h1, β_add_V hs (by omega) (by omega)]
  simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  have e : d s (m + 1) + d s (m + 2) = s (m + 2) - s m := by
    unfold d; simp
  rw [e]
  field_simp
  ring

/-- `M_{ℓ-1} - F_ℓ = 2 s_{ℓ-1} V_{ℓ-1} / σ_ℓ` for `2 ≤ ℓ ≤ K`: the measure of the hands that do not fold to
the `ℓ`th bet. -/
lemma M_sub_F (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    β s K (ℓ - 1) + V s K (ℓ - 1) - F s K ℓ = 2 * s (ℓ - 1) * V s K (ℓ - 1) / sig s ℓ := by
  have h := sig_mul_F hs h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl] at h ⊢
  have h3 := (hs.sig_pos (ℓ := m + 2) (by omega) h2).ne'
  have h4 := (hs.sig_pos (ℓ := m + 1) (by omega) (by omega)).ne'
  have h5 := β_add_V hs (ℓ := m + 1) (by omega) (by omega)
  rw [eq_div_iff h3]
  have e : sig s (m + 2) - (s (m + 2) - s m) = sig s (m + 1) := by
    unfold sig; simp; ring
  have h6 : sig s (m + 1) * (β s K (m + 1) + V s K (m + 1)) = 2 * s (m + 1) * V s K (m + 1) := by
    rw [h5]; field_simp
  linear_combination -h + h6 + (β s K (m + 1) + V s K (m + 1)) * e

/-- (III) for the first bet: `d_1 (1 - 2 V_1 - F_1) = 2 s_1 β_2`. -/
lemma ident1 (hs : Stakes K s) :
    d s 1 * (1 - 2 * V s K 1 - F s K 1) = 2 * s 1 * β s K 2 := by
  have h1 := sig_mul_F1 hs
  have h2 := V_rec hs (ℓ := 1) le_rfl hs.one_le
  have h3 := (hs.sig_pos le_rfl hs.one_le).ne'
  have h4 := (hs.d_pos le_rfl hs.one_le).ne'
  simp only [Nat.sub_self, hs.zero, V_zero] at h2
  have e0 : sig s 1 - d s 1 = 2 := by
    have := hs.sig_sub_d 1
    simp only [Nat.sub_self, hs.zero] at this; linarith
  have e1 : 1 - F s K 1 = 2 / sig s 1 * (1 - β s K 1) := by
    field_simp; linear_combination -h1 + e0
  have e2 : s 1 * d s 2 / (d s 1 * sig s 2) * V s K 2 = s 1 * β s K 2 / d s 1 := by
    unfold β; ring
  rw [show (1 + 1 : ℕ) = 2 from rfl, e2] at h2
  have e3 : s 1 * β s K 2 / d s 1 * d s 1 = s 1 * β s K 2 := by field_simp
  have e4 : 1 - 2 * V s K 1 - F s K 1 = 2 * (s 1 * β s K 2 / d s 1) := by
    linear_combination e1 + (-2) * h2
  rw [e4]; linear_combination 2 * e3

/-- (III): `d_ℓ (M_{ℓ-1} - F_ℓ - 2 V_ℓ) = 2 s_ℓ β_{ℓ+1}` for `2 ≤ ℓ ≤ K`. -/
lemma ident (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    d s ℓ * (β s K (ℓ - 1) + V s K (ℓ - 1) - F s K ℓ - 2 * V s K ℓ) = 2 * s ℓ * β s K (ℓ + 1) := by
  have h3 := M_sub_F hs h1 h2
  have h4 := V_rec hs (ℓ := ℓ) (by omega) h2
  have h5 := (hs.d_pos (ℓ := ℓ) (by omega) h2).ne'
  have e2 : s ℓ * d s (ℓ + 1) / (d s ℓ * sig s (ℓ + 1)) * V s K (ℓ + 1) =
      s ℓ * β s K (ℓ + 1) / d s ℓ := by unfold β; ring
  rw [e2] at h4
  have e3 : s ℓ * β s K (ℓ + 1) / d s ℓ * d s ℓ = s ℓ * β s K (ℓ + 1) := by field_simp
  have e4 : β s K (ℓ - 1) + V s K (ℓ - 1) - F s K ℓ - 2 * V s K ℓ =
      2 * (s ℓ * β s K (ℓ + 1) / d s ℓ) := by linear_combination h3 + (-2) * h4
  rw [e4]; linear_combination 2 * e3

/-! ### Order -/

lemma V_succ_lt (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    V s K (ℓ + 1) < V s K ℓ := by
  rcases h2.lt_or_eq with h | rfl
  · have h3 := V_rec hs (ℓ := ℓ + 1) (by omega) h
    simp only [Nat.add_sub_cancel] at h3
    have h4 := V_pos hs h1 h2
    have h5 := hs.sig_pos (ℓ := ℓ + 1) (by omega) h
    have h6 := hs.s_pos h2
    have h8 : 0 ≤ s (ℓ + 1) * d s (ℓ + 2) / (d s (ℓ + 1) * sig s (ℓ + 2)) * V s K (ℓ + 2) := by
      have e := V_mul hs (ℓ := ℓ + 1) (by omega) h
      rw [show ℓ + 2 = ℓ + 1 + 1 from rfl, e]
      exact mul_nonneg (hs.g_nonneg (by omega)) (V_pos hs (by omega) h).le
    have h9 : s ℓ / sig s (ℓ + 1) < 1 := by
      rw [div_lt_one h5]; unfold sig; simp only [Nat.add_sub_cancel]
      linarith [hs.s_pos h]
    calc V s K (ℓ + 1) ≤ s ℓ / sig s (ℓ + 1) * V s K ℓ := by
          rw [show ℓ + 2 = ℓ + 1 + 1 from rfl] at h8; linarith
      _ < 1 * V s K ℓ := mul_lt_mul_of_pos_right h9 h4
      _ = V s K ℓ := one_mul _
  · rw [V_last hs]; exact V_pos hs h1 le_rfl

/-- `V_{ℓ+1} / V_ℓ ≤ s_ℓ / σ_{ℓ+1}`. -/
lemma V_succ_le (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) :
    V s K (ℓ + 1) ≤ s ℓ / sig s (ℓ + 1) * V s K ℓ := by
  have h3 := V_rec hs (ℓ := ℓ + 1) (by omega) h2
  simp only [Nat.add_sub_cancel] at h3
  have h8 : 0 ≤ s (ℓ + 1) * d s (ℓ + 1 + 1) / (d s (ℓ + 1) * sig s (ℓ + 1 + 1)) *
      V s K (ℓ + 1 + 1) := by
    rw [V_mul hs (ℓ := ℓ + 1) (by omega) h2]
    exact mul_nonneg (hs.g_nonneg (by omega)) (V_pos hs (by omega) h2).le
  linarith

lemma V_anti (hs : Stakes K s) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ K + 1) :
    V s K j < V s K i := by
  induction j, h2 using Nat.le_induction with
  | base => exact V_succ_lt hs h1 (by omega)
  | succ m hm ih => exact (V_succ_lt hs (by omega) (by omega)).trans (ih (by omega))

/-- The value: `β_1 = d_1 / (σ_1² (1 + g_1) + d_1)`. -/
lemma β_one_eq (hs : Stakes K s) : β s K 1 = d s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1) := by
  unfold β
  rw [V_one]
  unfold V1
  have h1 := (hs.sig_pos le_rfl hs.one_le).ne'
  have h2 := (V1_den_pos hs).ne'
  field_simp

lemma β_one_pos (hs : Stakes K s) : 0 < β s K 1 := β_pos hs le_rfl hs.one_le

lemma β_one_lt_one (hs : Stakes K s) : β s K 1 < 1 := by
  rw [β_one_eq hs, div_lt_one (V1_den_pos hs)]
  have h1 := hs.sig_pos le_rfl hs.one_le
  have h3 := hs.g_nonneg (ℓ := 1) le_rfl
  have : 0 < sig s 1 ^ 2 * (1 + g s K 1) := by positivity
  linarith

/-- `M_1 ≤ 2 / (s_1 + 3) < 1`. -/
lemma M1_le (hs : Stakes K s) : β s K 1 + V s K 1 ≤ 2 / (s 1 + 3) := by
  have h1 := hs.sig_pos le_rfl hs.one_le
  have h2 := hs.d_pos le_rfl hs.one_le
  have h3 := hs.g_nonneg (ℓ := 1) le_rfl
  have h4 := hs.s_pos hs.one_le
  rw [β_add_V hs le_rfl hs.one_le, V_one]
  unfold V1
  have e : 2 * s 1 * (sig s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1)) / sig s 1 =
      2 * s 1 / (sig s 1 ^ 2 * (1 + g s K 1) + d s 1) := by
    have := (V1_den_pos hs).ne'
    field_simp
  rw [e, div_le_div_iff₀ (V1_den_pos hs) (by linarith)]
  have e1 : sig s 1 = 1 + s 1 := by unfold sig; simp [hs.zero]
  have e2 : d s 1 = s 1 - 1 := by unfold d; simp [hs.zero]
  rw [e1, e2] at *
  nlinarith [mul_nonneg h3 (sq_nonneg (1 + s 1))]

lemma β_one_lt_t_one (hs : Stakes K s) : β s K 1 < t s K 1 := by
  have h1 := M1_le hs
  have h2 := hs.one_le_s hs.one_le
  have : 2 / (s 1 + 3) < 1 := by rw [div_lt_one (by linarith)]; linarith
  unfold t; linarith

/-- `β_1 < c_1 - β_2`. -/
lemma β_one_lt_y (hs : Stakes K s) : β s K 1 < c s K 1 - β s K 2 := by
  have h1 := sig_mul_F1 hs
  have h2 := hs.sig_pos le_rfl hs.one_le
  have h3 := hs.d_pos le_rfl hs.one_le
  have h4 := β_one_lt_one hs
  have h5 : F s K 1 = c s K 1 - β s K 2 := by simp [F]
  have e0 : sig s 1 - d s 1 = 2 := by
    have := hs.sig_sub_d 1
    simp only [Nat.sub_self, hs.zero] at this; linarith
  have h6 : sig s 1 * (F s K 1 - β s K 1) = d s 1 * (1 - β s K 1) := by
    linear_combination h1 - β s K 1 * e0
  rw [← h5]
  have : 0 < sig s 1 * (F s K 1 - β s K 1) := by
    rw [h6]; exact mul_pos h3 (by linarith)
  have := pos_of_mul_pos_right this h2.le
  linarith

/-- `F_ℓ - β_{ℓ-1} = d_ℓ (s_{ℓ-1} + s_{ℓ-2}) V_{ℓ-1} / (σ_{ℓ-1} σ_ℓ)` for `2 ≤ ℓ ≤ K`, which is
`d_ℓ V_{ℓ-1} / σ_ℓ`. -/
lemma F_sub_β (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    F s K ℓ - β s K (ℓ - 1) = d s ℓ * V s K (ℓ - 1) / sig s ℓ := by
  have h3 := M_sub_F hs h1 h2
  have h4 := (hs.sig_pos (ℓ := ℓ) (by omega) h2).ne'
  have h5 := hs.sig_sub_d ℓ
  have e : F s K ℓ - β s K (ℓ - 1) = V s K (ℓ - 1) - 2 * s (ℓ - 1) * V s K (ℓ - 1) / sig s ℓ := by
    linarith
  rw [e]
  field_simp
  linear_combination V s K (ℓ - 1) * h5

/-- `t_{ℓ-1} < c_ℓ - β_{ℓ+1}` for `2 ≤ ℓ ≤ K`. -/
lemma t_lt_y (hs : Stakes K s) {ℓ : ℕ} (h1 : 2 ≤ ℓ) (h2 : ℓ ≤ K) :
    t s K (ℓ - 1) < c s K ℓ - β s K (ℓ + 1) := by
  have h3 := F_sub_β hs h1 h2
  have h4 : 0 < d s ℓ * V s K (ℓ - 1) / sig s ℓ := by
    have := hs.sig_pos (ℓ := ℓ) (by omega) h2
    have := hs.d_pos (ℓ := ℓ) (by omega) h2
    have := V_pos hs (ℓ := ℓ - 1) (by omega) (by omega)
    positivity
  have h5 : F s K ℓ = β s K (ℓ - 1) + c s K ℓ - t s K (ℓ - 1) - β s K (ℓ + 1) := by
    unfold F; rw [ite_eq_right (by omega)]
  linarith

/-- `t_ℓ - c_ℓ = V_ℓ + (2 s_ℓ / d_ℓ - 1) β_{ℓ+1}` for `1 ≤ ℓ ≤ K`. -/
lemma t_sub_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) :
    t s K ℓ - c s K ℓ = V s K ℓ + (2 * s ℓ / d s ℓ - 1) * β s K (ℓ + 1) := by
  have h5 := (hs.d_pos h1 h2).ne'
  rcases h1.lt_or_eq with h | rfl
  · have h3 := ident hs (ℓ := ℓ) (by omega) h2
    have h4 : F s K ℓ = β s K (ℓ - 1) + c s K ℓ - t s K (ℓ - 1) - β s K (ℓ + 1) := by
      unfold F; rw [ite_eq_right (by omega)]
    rw [h4] at h3
    unfold t at h3 ⊢
    field_simp
    linear_combination h3
  · have h3 := ident1 hs
    have h4 : F s K 1 = c s K 1 - β s K 2 := by simp [F]
    rw [h4] at h3
    unfold t
    field_simp
    linear_combination h3

/-- `c_ℓ < t_ℓ` for `1 ≤ ℓ ≤ K`. -/
lemma c_lt_t (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : c s K ℓ < t s K ℓ := by
  have h3 := t_sub_c hs h1 h2
  have h4 := V_pos hs h1 h2
  have h5 := β_nonneg hs (ℓ := ℓ + 1) (by omega) (by omega)
  have h6 := hs.d_pos h1 h2
  have h7 : 0 ≤ 2 * s ℓ / d s ℓ - 1 := by
    rw [sub_nonneg, le_div_iff₀ h6]
    have := hs.sig_add_d ℓ
    have := hs.sig_pos h1 h2
    linarith
  have := mul_nonneg h7 h5
  linarith

/-- `t_ℓ < c_{ℓ+1}` for `1 ≤ ℓ < K`. -/
lemma t_lt_c (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < K) : t s K ℓ < c s K (ℓ + 1) := by
  have h3 := t_lt_y hs (ℓ := ℓ + 1) (by omega) h2
  simp only [Nat.add_sub_cancel] at h3
  have := β_nonneg hs (ℓ := ℓ + 2) (by omega) (by omega)
  linarith

lemma t_K_lt_one (hs : Stakes K s) : t s K K < 1 := by
  unfold t; linarith [V_pos hs hs.one_le le_rfl]

lemma t_lt_succ (hs : Stakes K s) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ K) : t s K ℓ < t s K (ℓ + 1) := by
  unfold t; linarith [V_succ_lt hs h1 h2]

/-- The telescoping sum: `β_1² + ∑ d_m V_m² = β_1`. -/
lemma value_sum (hs : Stakes K s) :
    β s K 1 ^ 2 + ∑ m ∈ Icc 1 K, d s m * V s K m ^ 2 = β s K 1 := by
  -- `P_ℓ = s_ℓ d_{ℓ+1} V_ℓ V_{ℓ+1} / σ_{ℓ+1}`
  let P : ℕ → ℝ := fun ℓ => s ℓ * d s (ℓ + 1) * V s K ℓ * V s K (ℓ + 1) / sig s (ℓ + 1)
  have key : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ K → d s ℓ * V s K ℓ ^ 2 = P (ℓ - 1) - P ℓ := by
    intro ℓ h1 h2
    have h3 := V_rec hs h1 h2
    have h5 := (hs.d_pos h1 h2).ne'
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h3 ⊢
    simp only [P]
    have e : s (m + 1) * d s (m + 1 + 1) * V s K (m + 1) * V s K (m + 1 + 1) / sig s (m + 1 + 1) =
        d s (m + 1) * V s K (m + 1) * (s (m + 1) * d s (m + 1 + 1) /
          (d s (m + 1) * sig s (m + 1 + 1)) * V s K (m + 1 + 1)) := by
      field_simp
    rw [e]
    linear_combination (d s (m + 1) * V s K (m + 1)) * h3
  have hsum : ∀ n, n ≤ K → ∑ m ∈ Icc 1 n, d s m * V s K m ^ 2 = P 0 - P n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_Icc_succ_top (by omega), ih (by omega), key (n + 1) (by omega) hn]
      simp
  rw [hsum K le_rfl]
  have h1 : P K = 0 := by simp only [P]; rw [V_last hs]; simp
  have h2 : P 0 = (1 - β s K 1) * β s K 1 := by
    simp only [P, hs.zero, V_zero, zero_add]
    unfold β; ring
  rw [h1, h2]; ring

end VNOpen.Raise
