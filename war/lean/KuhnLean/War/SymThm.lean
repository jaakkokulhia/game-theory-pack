import KuhnLean.War.SymLemmas
import KuhnLean.War.SymRec

/-!
# Theorem `thm:sym`: the symmetric equilibrium of Γ(V, x, α)

Standing hypotheses `V > 0`, `0 ≤ α ≤ 1/2`, `x ≥ 1` (the last is not used).

* `isSymEq_pSym`: `(pSym, pSym)` is an equilibrium (`isSymEq_pSym_a` for `αV ≥ x`,
  `isSymEq_pSym_b` for `αV < x`); the proof verifies the best-reply conditions directly, as in the
  paper, and does not use an existence theorem for equilibria.
* `thm_sym_existsUnique`: the game has exactly one symmetric equilibrium;
  `isSymEq_iff_eq_pSym`: it is `pSym`.
* `thm_sym_a`: part (a). `thm_sym_b`: part (b), all of it (the recursion, the bounds
  `r̲ ≤ r_t < 1`, the formula for `p`, the support, the best replies, the payoff).
  `support_eq`: the support as a finite set. `thm_sym`: the whole theorem.
* The remarks after the theorem: `r_eq_stay` (`r_t` is the probability of staying from `t` to
  `t + 1`) and `support_all` (for `αV < 1`, `k = 0`, `m = x - 1` and the support is `X`).

In case (b) the proof follows the paper: with `P_t = r_0 ⋯ r_{t-1}` (`P`), the tails of `p` are
`P_t` for `t ≤ m + 1` (`Q_low`) and `p_x = P_{m+1}` for `m < t ≤ x` (`Q_high`); by Lemma
`lem:diff` the payoffs `U_p(t)` agree for `t ≤ m` (`U_const`), and for `m < t ≤ x`
`U_p(t) = U_p(m) + (1-α)Vp_m + αVp_t - (t - m)p_x` (`U_high`), whence `U_p(x) = U_p(m)` (`U_x`)
and `U_p(t) = U_p(m) - (t - m - 1 + f)p_x` for `m < t < x` (`U_mid`).
-/

namespace War.SymThm

open Finset War.SymDefs War.SymLemmas War.SymRec

variable {V α : ℝ} {x : ℕ}

/-- `P_t = r_0 r_1 ⋯ r_{t-1}`. -/
noncomputable def P (V α : ℝ) (x t : ℕ) : ℝ := ∏ i ∈ range t, r V α x i

theorem P_zero : P V α x 0 = 1 := by simp [P]

theorem P_succ (t : ℕ) : P V α x (t + 1) = P V α x t * r V α x t := by
  unfold P
  rw [prod_range_succ]

theorem P_pos (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (t : ℕ) : 0 < P V α x t :=
  prod_pos fun i _ => r_pos hV hα0 hα1 x i

/-! ### Case (a): `αV ≥ x` -/

theorem pSym_a (ha : (x : ℝ) ≤ α * V) : pSym V α x = pureAt x := by
  funext t
  unfold pSym pureAt
  rw [ite_eq_left ha]

theorem U_pure (V α : ℝ) {s : ℕ} (hs : s ≤ x) (t : ℕ) : U V α x (pureAt s) t = u V α t s := by
  unfold U pureAt
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_range_of_le hs)]

theorem isSymEq_pSym_a (ha : (x : ℝ) ≤ α * V) : IsSymEq V α x (pSym V α x) := by
  rw [pSym_a ha, isSymEq_iff]
  refine ⟨isMixed_pure le_rfl, fun t ht => ?_⟩
  rw [pay₁_pure V α le_rfl, U_pure V α le_rfl, U_pure V α le_rfl]
  unfold u
  rcases Nat.lt_or_ge t x with h | h
  · have h1 : ¬ x < t := by omega
    have h2 : t ≠ x := by omega
    simp only [h1, h2, lt_self_iff_false, ↓reduceIte]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · have : t = x := by omega
    subst this
    exact le_rfl

/-! ### Case (b): `αV < x` -/

theorem k_lt (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) : k V α < x := by
  have h := k_le (mul_nonneg hα0 hV.le)
  exact_mod_cast h.trans_lt hb

theorem m_add (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) : m V α x + 1 + k V α = x := by
  have := k_lt hV hα0 hb
  unfold m
  omega

theorem m_cast (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) :
    (x : ℝ) - m V α x = k V α + 1 := by
  have h : ((m V α x + 1 + k V α : ℕ) : ℝ) = x := by rw [m_add hV hα0 hb]
  push_cast at h
  linarith

theorem pSym_of_le (hb : α * V < x) {t : ℕ} (ht : t ≤ m V α x) :
    pSym V α x t = (1 - r V α x t) * P V α x t := by
  unfold pSym P
  rw [ite_eq_right (not_le.mpr hb), ite_eq_left ht]

theorem pSym_x (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) :
    pSym V α x x = P V α x (m V α x + 1) := by
  have := m_add hV hα0 hb
  unfold pSym P
  rw [ite_eq_right (not_le.mpr hb), ite_eq_right (by omega), ite_eq_left rfl]

theorem pSym_of_gt (hb : α * V < x) {t : ℕ} (h1 : m V α x < t) (h2 : t ≠ x) :
    pSym V α x t = 0 := by
  unfold pSym
  rw [ite_eq_right (not_le.mpr hb), ite_eq_right (by omega), ite_eq_right h2]

/-- For `m < t ≤ x` the tail of `p` is `p_x = P_{m+1}`. -/
theorem Q_high (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) {t : ℕ} (h1 : m V α x + 1 ≤ t)
    (h2 : t ≤ x) : Q x (pSym V α x) t = P V α x (m V α x + 1) := by
  unfold Q
  rw [Finset.sum_Ico_succ_top h2, pSym_x hV hα0 hb]
  have : ∑ s ∈ Ico t x, pSym V α x s = 0 := Finset.sum_eq_zero fun s hs => by
    rw [Finset.mem_Ico] at hs
    exact pSym_of_gt hb (by omega) (by omega)
  rw [this, zero_add]

/-- For `t ≤ m + 1` the tail of `p` is `P_t = r_0 ⋯ r_{t-1}`. -/
theorem Q_low (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) {t : ℕ}
    (ht : t ≤ m V α x + 1) : Q x (pSym V α x) t = P V α x t := by
  have hmx := m_add hV hα0 hb
  have key : ∀ n, n ≤ m V α x + 1 →
      Q x (pSym V α x) (m V α x + 1 - n) = P V α x (m V α x + 1 - n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using Q_high hV hα0 hb le_rfl (by omega)
    | succ n ih =>
      intro hn
      have e : m V α x + 1 - n = (m V α x + 1 - (n + 1)) + 1 := by omega
      have hsm : m V α x + 1 - (n + 1) ≤ m V α x := by omega
      have h1 := Q_succ x (pSym V α x) (t := m V α x + 1 - (n + 1)) (by omega)
      have h2 := ih (by omega)
      rw [e] at h2
      rw [h1, h2, pSym_of_le hb hsm, P_succ]
      ring
  have := key (m V α x + 1 - t) (by omega)
  rwa [Nat.sub_sub_self ht] at this

theorem pSym_nonneg_b (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) (t : ℕ) :
    0 ≤ pSym V α x t := by
  rcases le_or_gt t (m V α x) with h | h
  · rw [pSym_of_le hb h]
    exact mul_nonneg (by linarith [(r_mem hV hα0 hα1 x t).2]) (P_pos hV hα0 hα1 t).le
  · by_cases hx : t = x
    · subst hx
      rw [pSym_x hV hα0 hb]
      exact (P_pos hV hα0 hα1 _).le
    · rw [pSym_of_gt hb h hx]

theorem isMixed_pSym_b (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    IsMixed x (pSym V α x) := by
  have hmx := m_add hV hα0 hb
  refine ⟨pSym_nonneg_b hV hα0 hα1 hb, fun t ht => pSym_of_gt hb (by omega) (by omega), ?_⟩
  rw [← Q_zero, Q_low hV hα0 hb (Nat.zero_le _), P_zero]

/-- All times `t ≤ m` yield the same payoff against `p`. -/
theorem U_const (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    ∀ t ≤ m V α x, U V α x (pSym V α x) t = U V α x (pSym V α x) 0 := by
  have hmx := m_add hV hα0 hb
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h1 := U_succ_sub V α x (pSym V α x) (t := t) (by omega)
    rw [pSym_of_le hb (t := t) (by omega), pSym_of_le hb (t := t + 1) ht,
      Q_low hV hα0 hb (t := t + 1) (by omega), P_succ] at h1
    have h2 := phi_identity hV hα0 hα1 (ρ := r V α x (t + 1)) (r_pos hV hα0 hα1 x (t + 1)).le
    rw [← r_succ V α x (t := t) (by omega)] at h2
    linear_combination h1 + ih (by omega) + P V α x t * h2

/-- For `m < t ≤ x`: `U_p(t) = U_p(m) + (1-α)Vp_m + αVp_t - (t - m)p_x`. -/
theorem U_high (hV : 0 < V) (hα0 : 0 ≤ α) (hb : α * V < x) :
    ∀ t, m V α x + 1 ≤ t → t ≤ x →
      U V α x (pSym V α x) t = U V α x (pSym V α x) (m V α x) +
        (1 - α) * V * pSym V α x (m V α x) + α * V * pSym V α x t -
          ((t : ℝ) - m V α x) * P V α x (m V α x + 1) := by
  have hmx := m_add hV hα0 hb
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    have h1 := U_succ_sub V α x (pSym V α x) (t := m V α x) (by omega)
    rw [Q_high hV hα0 hb le_rfl (by omega)] at h1
    push_cast
    linear_combination h1
  | succ t ht ih =>
    intro htx
    have h1 := U_succ_sub V α x (pSym V α x) (t := t) (by omega)
    rw [Q_high hV hα0 hb (by omega) htx, pSym_of_gt hb (t := t) (by omega) (by omega)] at h1
    have ih' := ih (by omega)
    rw [pSym_of_gt hb (t := t) (by omega) (by omega)] at ih'
    push_cast
    linear_combination h1 + ih'

theorem r_m_rBack (V α : ℝ) (x : ℕ) : r V α x (m V α x) = rBack V α 0 := by
  unfold r
  rw [Nat.sub_self]

/-- `(1-α)Vp_m = (1 - f)p_x`, the definition of `r_m`. -/
theorem coef_m (hV : 0 < V) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    (1 - α) * V * pSym V α x (m V α x) = (1 - f V α) * P V α x (m V α x + 1) := by
  rw [pSym_of_le hb le_rfl, P_succ, r_m_rBack]
  linear_combination P V α x (m V α x) * rBack_zero_identity hV hα1

/-- `U_p(x) = U_p(m)`. -/
theorem U_x (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    U V α x (pSym V α x) x = U V α x (pSym V α x) (m V α x) := by
  have hmx := m_add hV hα0 hb
  have h := U_high hV hα0 hb x (by omega) le_rfl
  rw [coef_m hV hα1 hb, pSym_x hV hα0 hb, m_cast hV hα0 hb] at h
  rw [h]
  linear_combination P V α x (m V α x + 1) * αV_eq V α

/-- For `m < t < x`: `U_p(t) = U_p(m) - (t - m - 1 + f)p_x`, that is
`U_p(t) - U_p(m) = (x - t - αV)p_x`. -/
theorem U_mid (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) {t : ℕ}
    (h1 : m V α x < t) (h2 : t < x) :
    U V α x (pSym V α x) t = U V α x (pSym V α x) (m V α x) -
      ((t : ℝ) - m V α x - 1 + f V α) * P V α x (m V α x + 1) := by
  have h := U_high hV hα0 hb t h1 h2.le
  rw [coef_m hV hα1 hb, pSym_of_gt hb h1 h2.ne] at h
  rw [h]
  ring

/-- The form of the paper: `U_p(t) - U_p(m) = (x - t - αV)p_x` for `m < t < x`. -/
theorem U_mid' (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) {t : ℕ}
    (h1 : m V α x < t) (h2 : t < x) :
    U V α x (pSym V α x) t - U V α x (pSym V α x) (m V α x) =
      ((x : ℝ) - t - α * V) * pSym V α x x := by
  rw [U_mid hV hα0 hα1 hb h1 h2, pSym_x hV hα0 hb]
  have h3 := m_cast hV hα0 hb
  have h4 := αV_eq V α
  linear_combination (-(P V α x (m V α x + 1))) * h3 + P V α x (m V α x + 1) * h4

theorem U0_eq (hb : α * V < x) : U V α x (pSym V α x) 0 = α * V * (1 - r V α x 0) := by
  rw [U_zero, pSym_of_le hb (Nat.zero_le _), P_zero, mul_one]

/-- The payoff of `(p, p)` is `U_p(0)`. -/
theorem pay_eq (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    pay₁ V α x (pSym V α x) (pSym V α x) = U V α x (pSym V α x) 0 := by
  rw [pay₁_eq_sum_U]
  have hmix := isMixed_pSym_b hV hα0 hα1 hb
  have h : ∀ t ∈ range (x + 1), pSym V α x t * U V α x (pSym V α x) t =
      pSym V α x t * U V α x (pSym V α x) 0 := by
    intro t ht
    have ht' := le_of_mem_range ht
    rcases le_or_gt t (m V α x) with h | h
    · rw [U_const hV hα0 hα1 hb t h]
    · rcases Nat.lt_or_ge t x with h' | h'
      · rw [pSym_of_gt hb h h'.ne, zero_mul, zero_mul]
      · have hx : t = x := by omega
        rw [hx, U_x hV hα0 hα1 hb, U_const hV hα0 hα1 hb _ le_rfl]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hmix.2.2, one_mul]

/-- No time yields more than `U_p(0)` against `p`. -/
theorem U_le (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) {t : ℕ}
    (ht : t ≤ x) : U V α x (pSym V α x) t ≤ U V α x (pSym V α x) 0 := by
  have hm0 := U_const hV hα0 hα1 hb (m V α x) le_rfl
  rcases le_or_gt t (m V α x) with h | h
  · rw [U_const hV hα0 hα1 hb t h]
  · rcases Nat.lt_or_ge t x with h' | h'
    · rw [U_mid hV hα0 hα1 hb h h', hm0]
      have hπ := P_pos hV hα0 hα1 (x := x) (m V α x + 1)
      have hf := f_nonneg (mul_nonneg hα0 hV.le)
      have ht' : (m V α x : ℝ) + 1 ≤ t := by exact_mod_cast h
      nlinarith
    · have hx : t = x := by omega
      rw [hx, U_x hV hα0 hα1 hb, hm0]

theorem isSymEq_pSym_b (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    IsSymEq V α x (pSym V α x) := by
  rw [isSymEq_iff]
  refine ⟨isMixed_pSym_b hV hα0 hα1 hb, fun t ht => ?_⟩
  rw [pay_eq hV hα0 hα1 hb]
  exact U_le hV hα0 hα1 hb ht

/-! ### Existence and uniqueness -/

/-- `(pSym, pSym)` is a symmetric equilibrium. -/
theorem isSymEq_pSym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    IsSymEq V α x (pSym V α x) := by
  by_cases ha : (x : ℝ) ≤ α * V
  · exact isSymEq_pSym_a ha
  · exact isSymEq_pSym_b hV hα0 hα1 (not_le.mp ha)

/-- **Theorem `thm:sym`, first sentence.** The game has exactly one symmetric equilibrium. -/
theorem thm_sym_existsUnique (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (_hx : 1 ≤ x) :
    ∃! p, IsSymEq V α x p :=
  ⟨pSym V α x, isSymEq_pSym hV hα0 hα1,
    fun _ hp => symEq_unique hV.le hα1 hp (isSymEq_pSym hV hα0 hα1)⟩

/-- The symmetric equilibrium is `pSym`. -/
theorem isSymEq_iff_eq_pSym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {p : ℕ → ℝ} :
    IsSymEq V α x p ↔ p = pSym V α x :=
  ⟨fun hp => symEq_unique hV.le hα1 hp (isSymEq_pSym hV hα0 hα1),
    fun h => h ▸ isSymEq_pSym hV hα0 hα1⟩

/-! ### Part (a) -/

/-- **Theorem `thm:sym`(a).** If `αV ≥ x`, then `p` puts probability 1 on `x`, and the equilibrium
payoff is `αV - x`. -/
theorem thm_sym_a (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (_hx : 1 ≤ x)
    (ha : (x : ℝ) ≤ α * V) {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    (p x = 1 ∧ ∀ t, t ≠ x → p t = 0) ∧ pay₁ V α x p p = α * V - x := by
  rw [(isSymEq_iff_eq_pSym hV hα0 hα1).mp hp, pSym_a ha]
  refine ⟨⟨by simp [pureAt], fun t ht => by simp [pureAt, ht]⟩, ?_⟩
  rw [pay₁_pure V α le_rfl, U_pure V α le_rfl]
  unfold u
  simp

/-! ### Part (b) -/

/-- The best replies against `pSym` in case (b). -/
theorem bestReply_b (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) :
    (∀ t ≤ x, (t ≤ m V α x ∨ t = x) →
      U V α x (pSym V α x) t = pay₁ V α x (pSym V α x) (pSym V α x)) ∧
    (f V α = 0 → 1 ≤ k V α →
      U V α x (pSym V α x) (m V α x + 1) = pay₁ V α x (pSym V α x) (pSym V α x)) ∧
    (∀ t ≤ x, ¬ (t ≤ m V α x ∨ t = x) → ¬ (t = m V α x + 1 ∧ f V α = 0 ∧ 1 ≤ k V α) →
      U V α x (pSym V α x) t < pay₁ V α x (pSym V α x) (pSym V α x)) := by
  have hmx := m_add hV hα0 hb
  have hm0 := U_const hV hα0 hα1 hb (m V α x) le_rfl
  have hπ := P_pos hV hα0 hα1 (x := x) (m V α x + 1)
  have hf := f_nonneg (mul_nonneg hα0 hV.le)
  rw [pay_eq hV hα0 hα1 hb]
  refine ⟨fun t _ h => ?_, fun hf0 hk => ?_, fun t ht h1 h2 => ?_⟩
  · rcases h with h | h
    · exact U_const hV hα0 hα1 hb t h
    · rw [h, U_x hV hα0 hα1 hb, hm0]
  · rw [U_mid hV hα0 hα1 hb (by omega) (by omega), hm0, hf0]
    push_cast
    ring
  · push Not at h1
    have hmt : m V α x < t := by omega
    have htx : t < x := by omega
    rw [U_mid hV hα0 hα1 hb hmt htx, hm0]
    have ht' : (m V α x : ℝ) + 1 ≤ t := by exact_mod_cast hmt
    rcases Nat.lt_or_ge (m V α x + 1) t with h3 | h3
    · have ht'' : (m V α x : ℝ) + 2 ≤ t := by exact_mod_cast h3
      nlinarith
    · have hteq : t = m V α x + 1 := by omega
      have hk : 1 ≤ k V α := by omega
      have hf0 : f V α ≠ 0 := fun h => h2 ⟨hteq, h, hk⟩
      have hfpos : 0 < f V α := lt_of_le_of_ne hf (Ne.symm hf0)
      have : ((t : ℕ) : ℝ) = (m V α x : ℝ) + 1 := by rw [hteq]; push_cast; ring
      rw [this]
      nlinarith

/-- The support of `pSym` in case (b): `p_t > 0` exactly for `t ≤ m` and `t = x`. -/
theorem pSym_pos_iff (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x) (t : ℕ) :
    0 < pSym V α x t ↔ (t ≤ m V α x ∨ t = x) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [pSym_of_gt hb (by omega) hc.2] at h
    exact lt_irrefl 0 h
  · rintro (h | h)
    · rw [pSym_of_le hb h]
      exact mul_pos (by linarith [(r_mem hV hα0 hα1 x t).2]) (P_pos hV hα0 hα1 t)
    · rw [h, pSym_x hV hα0 hb]
      exact P_pos hV hα0 hα1 _

/-- **Theorem `thm:sym`(b).** If `αV < x`, let `m = x - 1 - k` and let `r_m, …, r_0` be given by the
recursion `eq:rec`. Then `r̲ ≤ r_t < 1` for every `t ≤ m`, and the symmetric equilibrium `p`
satisfies `p_t = (1 - r_t) r_0 ⋯ r_{t-1}` (`0 ≤ t ≤ m`), `p_t = 0` (`m < t < x`),
`p_x = r_0 ⋯ r_m`. Its support is `{0, …, m} ∪ {x}`. Against `p` every time in the support is a
best reply, and so is `m + 1` when `f = 0` and `k ≥ 1`; every other time is a strictly worse reply.
The equilibrium payoff is `αV(1 - r_0) = αVp_0`. -/
theorem thm_sym_b (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (_hx : 1 ≤ x) (hb : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    -- the recursion `eq:rec`
    (r V α x (m V α x) = (1 - α) * V / ((1 - α) * V + 1 - f V α) ∧
      ∀ t < m V α x, r V α x t = φ V α (r V α x (t + 1))) ∧
    -- the bounds
    (∀ t ≤ m V α x, rlow V α ≤ r V α x t ∧ r V α x t < 1) ∧
    -- the formula for `p`
    (∀ t ≤ m V α x, p t = (1 - r V α x t) * ∏ i ∈ range t, r V α x i) ∧
    (∀ t, m V α x < t → t < x → p t = 0) ∧
    p x = ∏ i ∈ range (m V α x + 1), r V α x i ∧
    -- the support
    (∀ t ≤ x, (0 < p t ↔ (t ≤ m V α x ∨ t = x))) ∧
    -- the best replies
    (∀ t ≤ x, (t ≤ m V α x ∨ t = x) → IsBestReply V α x p t) ∧
    (f V α = 0 → 1 ≤ k V α → IsBestReply V α x p (m V α x + 1)) ∧
    (∀ t ≤ x, ¬ (t ≤ m V α x ∨ t = x) → ¬ (t = m V α x + 1 ∧ f V α = 0 ∧ 1 ≤ k V α) →
      U V α x p t < pay₁ V α x p p) ∧
    -- the payoff
    pay₁ V α x p p = α * V * (1 - r V α x 0) ∧ α * V * (1 - r V α x 0) = α * V * p 0 := by
  have hmx := m_add hV hα0 hb
  have hpe := (isSymEq_iff_eq_pSym hV hα0 hα1).mp hp
  have hBR := bestReply_b hV hα0 hα1 hb
  subst hpe
  refine ⟨⟨r_m_eq V α x, fun t ht => r_succ V α x ht⟩, fun t _ => r_mem hV hα0 hα1 x t,
    fun t ht => pSym_of_le hb ht, fun t h1 h2 => pSym_of_gt hb h1 h2.ne, pSym_x hV hα0 hb,
    fun t _ => pSym_pos_iff hV hα0 hα1 hb t, fun t ht h => ?_, fun hf hk => ?_,
    hBR.2.2, ?_, ?_⟩
  · exact (isBestReply_iff hp ht).mpr (hBR.1 t ht h)
  · exact (isBestReply_iff hp (by omega)).mpr (hBR.2.1 hf hk)
  · rw [pay_eq hV hα0 hα1 hb, U0_eq hb]
  · rw [pSym_of_le hb (Nat.zero_le _), P_zero, mul_one]

/-- The support of the symmetric equilibrium in case (b), as a finite set:
`{t ∈ X | p_t > 0} = {0, …, m} ∪ {x}`. -/
theorem support_eq (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    (range (x + 1)).filter (fun t => 0 < p t) = range (m V α x + 1) ∪ {x} := by
  have hmx := m_add hV hα0 hb
  rw [(isSymEq_iff_eq_pSym hV hα0 hα1).mp hp]
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hpos⟩
    rcases (pSym_pos_iff hV hα0 hα1 hb t).mp hpos with h | h
    · left; omega
    · right; exact h
  · intro h
    refine ⟨by omega, (pSym_pos_iff hV hα0 hα1 hb t).mpr ?_⟩
    rcases h with h | h
    · left; omega
    · right; exact h

/-! ### The whole theorem -/

/-- **Theorem `thm:sym`.** The game Γ(V, x, α) has exactly one symmetric equilibrium `(p, p)`.
(a) If `αV ≥ x`, then `p` puts probability 1 on `x` and the equilibrium payoff is `αV - x`.
(b) If `αV < x`, then the statements of `thm_sym_b` hold. -/
theorem thm_sym (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x) :
    (∃! p, IsSymEq V α x p) ∧
    ((x : ℝ) ≤ α * V → ∀ p, IsSymEq V α x p →
      (p x = 1 ∧ ∀ t, t ≠ x → p t = 0) ∧ pay₁ V α x p p = α * V - x) ∧
    (α * V < x → ∀ p, IsSymEq V α x p →
      (r V α x (m V α x) = (1 - α) * V / ((1 - α) * V + 1 - f V α) ∧
        ∀ t < m V α x, r V α x t = φ V α (r V α x (t + 1))) ∧
      (∀ t ≤ m V α x, rlow V α ≤ r V α x t ∧ r V α x t < 1) ∧
      (∀ t ≤ m V α x, p t = (1 - r V α x t) * ∏ i ∈ range t, r V α x i) ∧
      (∀ t, m V α x < t → t < x → p t = 0) ∧
      p x = ∏ i ∈ range (m V α x + 1), r V α x i ∧
      (∀ t ≤ x, (0 < p t ↔ (t ≤ m V α x ∨ t = x))) ∧
      (∀ t ≤ x, (t ≤ m V α x ∨ t = x) → IsBestReply V α x p t) ∧
      (f V α = 0 → 1 ≤ k V α → IsBestReply V α x p (m V α x + 1)) ∧
      (∀ t ≤ x, ¬ (t ≤ m V α x ∨ t = x) → ¬ (t = m V α x + 1 ∧ f V α = 0 ∧ 1 ≤ k V α) →
        U V α x p t < pay₁ V α x p p) ∧
      pay₁ V α x p p = α * V * (1 - r V α x 0) ∧ α * V * (1 - r V α x 0) = α * V * p 0) :=
  ⟨thm_sym_existsUnique hV hα0 hα1 hx, fun ha _ hp => thm_sym_a hV hα0 hα1 hx ha hp,
    fun hb _ hp => thm_sym_b hV hα0 hα1 hx hb hp⟩

/-! ### The remarks after the theorem -/

/-- After Theorem `thm:sym`: `r_t` is the probability that a player who is still in at time `t`
stays to `t + 1`, that is `Q_t > 0` and `Q_{t+1} = r_t Q_t` for `t ≤ m`. -/
theorem r_eq_stay (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hb : α * V < x)
    {p : ℕ → ℝ} (hp : IsSymEq V α x p) {t : ℕ} (ht : t ≤ m V α x) :
    0 < Q x p t ∧ Q x p (t + 1) = r V α x t * Q x p t := by
  rw [(isSymEq_iff_eq_pSym hV hα0 hα1).mp hp, Q_low hV hα0 hb (by omega),
    Q_low hV hα0 hb (by omega), P_succ]
  exact ⟨P_pos hV hα0 hα1 t, by ring⟩

/-- After Theorem `thm:sym`: if `αV < 1`, then `k = 0`, `m = x - 1` and the support is all of
`X`. -/
theorem support_all (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x)
    (h1 : α * V < 1) {p : ℕ → ℝ} (hp : IsSymEq V α x p) :
    k V α = 0 ∧ m V α x = x - 1 ∧ ∀ t ≤ x, 0 < p t := by
  have hk : k V α = 0 := Nat.floor_eq_zero.mpr h1
  have hb : α * V < x := lt_of_lt_of_le h1 (by exact_mod_cast hx)
  have hm : m V α x = x - 1 := by
    unfold m
    rw [hk, Nat.sub_zero]
  refine ⟨hk, hm, fun t ht => ?_⟩
  rw [(isSymEq_iff_eq_pSym hV hα0 hα1).mp hp, pSym_pos_iff hV hα0 hα1 hb t]
  omega

end War.SymThm
