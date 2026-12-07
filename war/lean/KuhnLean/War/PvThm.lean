import KuhnLean.War.PvTable
import KuhnLean.War.PvCompute

/-!
# Private values on a grid: Theorem `thm:pv`

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*.

Theorem `thm:pv`.  Let `y ≥ x ≥ 1`.
(a) Under rule `N`, the war of attrition has a symmetric pure equilibrium if and only if
`x = y = 1`; it is `β = (0,1)` (`thm_pv_a`, `thm_pv_a_exists`).
(b) Under rule `R`, it has a symmetric pure equilibrium if and only if `x = y ≤ 3`.  The
equilibrium is then unique: `β = (0,1)`, `(0,0,2)` and `(0,0,1,3)` for `x = 1, 2, 3`
(`thm_pv_b`, `thm_pv_b_exists`).

The proof of (b) follows the paper: for `x ≥ 25` the argument about the blocks near the top
(`no_symEq_R_large`), for `4 ≤ x ≤ 24` the dynamic programme over block structures
(`War.PvTable.no_symEq_R_mid`, a certificate checked by kernel evaluation), and for `x ≤ 3` the
bound `y ≤ ȳ(x)` of the dynamic programme with a search over the remaining bidding functions
(kernel evaluation, `search2`, `search3`).
-/

namespace War.PvThm

open Finset War.PvModel War.PvBlocks War.PvTable War.PvCompute

variable {x y : ℕ}

/-! ### Single-value blocks -/

lemma c_ge_two (β : Fin (x + 1) → Fin (y + 1)) {u u' : Fin (x + 1)} (hne : u ≠ u')
    (h : (β u : ℕ) = β u') : 2 ≤ c β (β u) := by
  unfold c
  have hsub : ({u, u'} : Finset (Fin (x + 1))) ⊆
      Finset.univ.filter (fun w : Fin (x + 1) => (β w : ℕ) = β u) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [h]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  exact this

/-- A value that forms a block by itself bids more than the value below it. -/
lemma lt_of_single {β : Fin (x + 1) → Fin (y + 1)} (hβ : Monotone β) {j : ℕ} (hj1 : 1 ≤ j)
    (hjx : j ≤ x) (hc : c β (bv β j) = 1) : bv β (j - 1) < bv β j := by
  have hle := bv_mono hβ (show j - 1 ≤ j by omega)
  rcases Nat.lt_or_ge (bv β (j - 1)) (bv β j) with h | h
  · exact h
  · exfalso
    have heq : bv β (j - 1) = bv β j := le_antisymm hle h
    rw [bv_of_lt β (show j - 1 < x + 1 by omega), bv_of_lt β (show j < x + 1 by omega)] at heq
    have hne : (⟨j - 1, by omega⟩ : Fin (x + 1)) ≠ ⟨j, by omega⟩ := by
      intro h'
      simp only [Fin.mk.injEq] at h'
      omega
    have := c_ge_two β hne heq
    rw [heq, ← bv_of_lt β (show j < x + 1 by omega)] at this
    omega

/-- A transition at a height `N > (S + 1)/2` under rule `R`: the gap is at least 2 (by (T1)), the
block below is a single value and `N n ≥ 2 G` (by (T2)). -/
lemma high_boundary {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq .R β) {v : ℕ} (hv1 : 1 ≤ v)
    (hvx : v ≤ x) (hb : bv β (v - 1) < bv β v) (hhigh : x + 2 < 2 * v) :
    c β (bv β (v - 1)) = 1 ∧ 2 * (x + 1 - v) ≤ v * c β (bv β v) := by
  obtain ⟨hg1, T1, -, T2⟩ := valid_at_boundary h hv1 hvx hb
  have hn : 1 ≤ c β (bv β (v - 1)) := by
    rw [bv_of_lt β (show v - 1 < x + 1 by omega)]
    exact c_pos β _
  have hn' : 1 ≤ c β (bv β v) := by
    rw [bv_of_lt β (show v < x + 1 by omega)]
    exact c_pos β _
  rcases Nat.lt_or_ge (bv β v - bv β (v - 1)) 2 with hg | hg
  · exfalso
    have hg1' : bv β v - bv β (v - 1) = 1 := by omega
    rw [hg1'] at T1
    have := Nat.mul_le_mul_left (v - 1) (show 2 ≤ c β (bv β (v - 1)) + c β (bv β v) by omega)
    omega
  · obtain ⟨A, B⟩ := T2 hg
    refine ⟨?_, B⟩
    by_contra hne
    have := Nat.mul_le_mul_left (v - 1) (show 2 ≤ c β (bv β (v - 1)) by omega)
    omega

/-! ### The case `x ≥ 25` -/

/-- Theorem `thm:pv`(b), the case `x ≥ 25`: under rule `R` there is no symmetric pure
equilibrium.  By `eq:G` the top block begins at a value `a > (S+3)/2`; every transition above the
height `(S+1)/2` has a single value below it, so all values from `h = ⌊(S+1)/2⌋ + 1` to `a - 1` are
single blocks, and the transition into the block `{h}` gives `h ≥ 2S/3 > h`. -/
theorem no_symEq_R_large (hx : 25 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .R β) : False := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .R (by omega) h
  have hG := eqG_value (by omega) hxy h
  set a := #{u | (β u : ℕ) < y} with ha
  have hlt : ∀ u : Fin (x + 1), (β u : ℕ) < y ↔ (u : ℕ) < a := fun u => lt_iff_lt_card hβ u y
  have ha1 : 1 ≤ a := by
    have := (hlt 0).1 (by rw [h0]; omega)
    simp at this
    omega
  have hax : a ≤ x := by
    by_contra hc
    have := (hlt (Fin.last x)).2 (by simp; omega)
    omega
  have hba : bv β a = y := by
    rw [bv_of_lt β (show a < x + 1 by omega)]
    have h1 := (hlt ⟨a, by omega⟩).not.2 (by simp)
    have h2 := Nat.lt_succ_iff.1 (β ⟨a, by omega⟩).2
    omega
  have hba1 : bv β (a - 1) < y := by
    rw [bv_of_lt β (show a - 1 < x + 1 by omega)]
    exact (hlt ⟨a - 1, by omega⟩).2 (by simp; omega)
  -- `eq:G` gives `2a > S + 3 = x + 4`
  have h2a : x + 4 < 2 * a := by
    by_contra hcon
    push Not at hcon
    have e1 : x + 1 - 1 = x := by omega
    have e2 : x + 1 + a - 1 = x + a := by omega
    rw [e1, e2] at hG
    have hG' : (2 * x * ((x : ℤ) + 1 - a) : ℤ) ≤ a * ((x : ℤ) + a) := by
      have : ((2 * x * (x + 1 - a) : ℕ) : ℤ) ≤ ((a * (x + a) : ℕ) : ℤ) := by exact_mod_cast hG
      push_cast [Nat.cast_sub (show a ≤ x + 1 by omega)] at this
      linarith
    have h1 : (0 : ℤ) ≤ ((x : ℤ) + 4 - 2 * a) * (2 * a + 7 * x + 4) :=
      mul_nonneg (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ ((x : ℤ) - 25) * x := mul_nonneg (by omega) (by omega)
    nlinarith
  set hh := (x + 2) / 2 + 1 with hhh
  have hh1 : x + 2 < 2 * hh := by omega
  have hh2 : hh < a := by omega
  have hh3 : 3 * hh < 2 * (x + 1) := by omega
  -- the values `hh, …, a - 1` form blocks by themselves
  have claim : ∀ k, hh + k ≤ a - 1 → c β (bv β (a - 1 - k)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have := (high_boundary h (by omega) hax (by rw [hba]; exact hba1) (by omega)).1
      simpa using this
    | succ k ih =>
      intro hk
      have hc := ih (by omega)
      have hj1 : 1 ≤ a - 1 - k := by omega
      have hjx : a - 1 - k ≤ x := by omega
      have hlt' := lt_of_single hβ hj1 hjx hc
      have := (high_boundary h hj1 hjx hlt' (by omega)).1
      have e : a - 1 - (k + 1) = a - 1 - k - 1 := by omega
      rw [e]
      exact this
  have hc := claim (a - 1 - hh) (by omega)
  have e : a - 1 - (a - 1 - hh) = hh := by omega
  rw [e] at hc
  have hlt' := lt_of_single hβ (by omega : 1 ≤ hh) (by omega : hh ≤ x) hc
  have := (high_boundary h (by omega) (by omega) hlt' hh1).2
  rw [hc] at this
  omega

/-! ### The cases `x ≤ 3`: search over the remaining bidding functions -/

lemma toList_eq (β : Fin (x + 1) → Fin (y + 1)) (L : List ℕ) (hL : L.length = x + 1)
    (h : ∀ v (hv : v < x + 1), (β ⟨v, hv⟩ : ℕ) = L.getD v 0) : toList β = L := by
  apply List.ext_getElem
  · rw [PvCompute.length_toList, hL]
  · intro i h1 h2
    rw [PvCompute.length_toList] at h1
    have e1 := getD_toList β h1
    rw [List.getD_eq_getElem _ _ (by rw [PvCompute.length_toList]; exact h1)] at e1
    rw [e1, h i h1, List.getD_eq_getElem _ _ h2]

/-- The search for `x = 2`, `y ∈ {2, 3}` (kernel evaluation): among the functions
`β = (0, b₁, y)`, only `(0, 0, 2)` is a symmetric pure equilibrium under rule `R`. -/
theorem search2 : ∀ y ≤ 3, 2 ≤ y → ∀ b₁ ≤ y,
    bestL .R [0, b₁, y] [0, b₁, y] y = true → y = 2 ∧ b₁ = 0 := by
  decide +kernel

/-- The search for `x = 3`, `y = 3` (kernel evaluation): among the functions
`β = (0, b₁, b₂, 3)`, only `(0, 0, 1, 3)` is a symmetric pure equilibrium under rule `R`. -/
theorem search33 : ∀ b₁ ≤ 3, ∀ b₂ ≤ 3,
    bestL .R [0, b₁, b₂, 3] [0, b₁, b₂, 3] 3 = true → b₁ = 0 ∧ b₂ = 1 := by
  decide +kernel

/-- The search for `x = 3`, `y = 4` (kernel evaluation): no function `β = (0, b₁, b₂, 4)` is a
symmetric pure equilibrium under rule `R`. -/
theorem search34 : ∀ b₁ ≤ 4, ∀ b₂ ≤ 4, bestL .R [0, b₁, b₂, 4] [0, b₁, b₂, 4] 4 = false := by
  decide +kernel

theorem search3 (y : ℕ) (hy3 : 3 ≤ y) (hy4 : y ≤ 4) (b₁ b₂ : ℕ) (hb₁ : b₁ ≤ y) (hb₂ : b₂ ≤ y)
    (h : bestL .R [0, b₁, b₂, y] [0, b₁, b₂, y] y = true) : y = 3 ∧ b₁ = 0 ∧ b₂ = 1 := by
  interval_cases y
  · exact ⟨rfl, search33 b₁ hb₁ b₂ hb₂ h⟩
  · rw [search34 b₁ hb₁ b₂ hb₂] at h
    exact absurd h Bool.false_ne_true

/-- The equilibria of Theorem `thm:pv`(b): `(0,1)`, `(0,0,2)` and `(0,0,1,3)` for `x = 1, 2, 3`. -/
def betaR : ℕ → List ℕ
  | 1 => [0, 1]
  | 2 => [0, 0, 2]
  | 3 => [0, 0, 1, 3]
  | _ => []

lemma betaR_isEq : bestL .R (betaR 1) (betaR 1) 1 = true ∧ bestL .R (betaR 2) (betaR 2) 2 = true ∧
    bestL .R (betaR 3) (betaR 3) 3 = true := by
  decide +kernel

lemma betaR_le : ∀ x ≤ 3, 1 ≤ x → ∀ v ≤ x, (betaR x).getD v 0 ≤ x := by
  decide

lemma length_betaR : ∀ x ≤ 3, 1 ≤ x → (betaR x).length = x + 1 := by
  decide

/-! ### Theorem `thm:pv`(b) -/

/-- The "only if" part of Theorem `thm:pv`(b). -/
theorem symEq_R_only (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .R β) : y = x ∧ x ≤ 3 ∧ ∀ v : Fin (x + 1), (β v : ℕ) = (betaR x).getD v 0 := by
  rcases Nat.lt_or_ge x 25 with h25 | h25
  swap
  · exact (no_symEq_R_large h25 hxy h).elim
  rcases Nat.lt_or_ge x 4 with h4 | h4
  swap
  · exact (no_symEq_R_mid h4 (by omega) hxy h).elim
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .R hx h
  obtain ⟨c1, c2, c3⟩ := cap_le_small hx (by omega) hxy h
  have hS := (isSymEq_iff .R β).1 h
  have h0' : ∀ hv : 0 < x + 1, (β ⟨0, hv⟩ : ℕ) = 0 := fun _ => h0
  have htop' : ∀ hv : x < x + 1, (β ⟨x, hv⟩ : ℕ) = y := fun _ => htop
  interval_cases x
  · -- x = 1
    have hy : y = 1 := by have := c1 rfl; omega
    subst hy
    refine ⟨rfl, by norm_num, ?_⟩
    intro v
    fin_cases v
    · simpa [betaR] using h0
    · simpa [betaR] using htop
  · -- x = 2
    have hL : toList β = [0, (β 1 : ℕ), y] := by
      apply toList_eq
      · rfl
      · intro v hv
        interval_cases v
        · simpa using h0
        · rfl
        · simpa using htop
    rw [hL] at hS
    have hb1 := Nat.lt_succ_iff.1 (β 1).2
    obtain ⟨hy, hb⟩ := search2 y (c2 rfl) (by omega) _ hb1 hS
    subst hy
    refine ⟨rfl, by norm_num, ?_⟩
    intro v
    fin_cases v
    · simpa [betaR] using h0
    · simpa [betaR] using hb
    · simpa [betaR] using htop
  · -- x = 3
    have hL : toList β = [0, (β 1 : ℕ), (β 2 : ℕ), y] := by
      apply toList_eq
      · rfl
      · intro v hv
        interval_cases v
        · simpa using h0
        · rfl
        · rfl
        · simpa using htop
    rw [hL] at hS
    have hb1 := Nat.lt_succ_iff.1 (β 1).2
    have hb2 := Nat.lt_succ_iff.1 (β 2).2
    obtain ⟨hy, hb, hb'⟩ := search3 y (by omega) (c3 rfl) _ _ hb1 hb2 hS
    subst hy
    refine ⟨rfl, by norm_num, ?_⟩
    intro v
    fin_cases v
    · simpa [betaR] using h0
    · simpa [betaR] using hb
    · simpa [betaR] using hb'
    · simpa [betaR] using htop

/-- The "if" part of Theorem `thm:pv`(b). -/
theorem symEq_R_of (hx : 1 ≤ x) {β : Fin (x + 1) → Fin (y + 1)} (hy : y = x) (hx3 : x ≤ 3)
    (hβ : ∀ v : Fin (x + 1), (β v : ℕ) = (betaR x).getD v 0) : IsSymEq .R β := by
  subst hy
  rw [isSymEq_iff]
  have hL : toList β = betaR y :=
    toList_eq β _ (length_betaR y hx3 hx) (fun v hv => hβ ⟨v, hv⟩)
  rw [hL]
  obtain ⟨e1, e2, e3⟩ := betaR_isEq
  interval_cases y
  · exact e1
  · exact e2
  · exact e3

/-- Theorem `thm:pv`(b): let `y ≥ x ≥ 1`.  Under rule `R`, `β` is a symmetric pure equilibrium if
and only if `x = y ≤ 3` and `β` is `(0,1)`, `(0,0,2)` or `(0,0,1,3)` for `x = 1, 2, 3`. -/
theorem thm_pv_b (hx : 1 ≤ x) (hxy : x ≤ y) (β : Fin (x + 1) → Fin (y + 1)) :
    IsSymEq .R β ↔ y = x ∧ x ≤ 3 ∧ ∀ v : Fin (x + 1), (β v : ℕ) = (betaR x).getD v 0 :=
  ⟨symEq_R_only hx hxy, fun ⟨hy, hx3, hβ⟩ => symEq_R_of hx hy hx3 hβ⟩

/-- Theorem `thm:pv`(b), existence: under rule `R` there is a symmetric pure equilibrium if and
only if `x = y ≤ 3`. -/
theorem thm_pv_b_exists (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∃ β : Fin (x + 1) → Fin (y + 1), IsSymEq .R β) ↔ y = x ∧ x ≤ 3 := by
  constructor
  · rintro ⟨β, h⟩
    obtain ⟨hy, hx3, -⟩ := symEq_R_only hx hxy h
    exact ⟨hy, hx3⟩
  · rintro ⟨hy, hx3⟩
    have hle := betaR_le x hx3 hx
    refine ⟨fun v => ⟨(betaR x).getD v 0, ?_⟩, symEq_R_of hx hy hx3 (fun v => rfl)⟩
    have := hle v (Nat.lt_succ_iff.1 v.2)
    omega

/-! ### Theorem `thm:pv`(a) -/

/-- The "only if" part of Theorem `thm:pv`(a): under rule `N` every gap is 1 (else the lowest
value of the block above gains by bidding one less), so `β(v) = v` and `y = x`; for `x ≥ 2` the
value 1 gains by bidding 0. -/
theorem symEq_N_only (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .N β) : x = 1 ∧ y = 1 ∧ ∀ v : Fin (x + 1), (β v : ℕ) = v := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .N hx h
  have hS : (0 : ℚ) < x + 1 := by positivity
  -- every gap is at most 1
  have step : ∀ v : ℕ, 1 ≤ v → v ≤ x → bv β v ≤ bv β (v - 1) + 1 := by
    intro v hv1 hvx
    by_contra hcon
    push Not at hcon
    have hb : bv β (v - 1) < bv β v := by omega
    have hcz : c β (bv β v - 1) = 0 := boundary_c hβ hv1 hb (by omega) (by omega)
    have hGv : G β (bv β v) = x + 1 - v := boundary_G hβ hv1 hb hb le_rfl
    have ha := lem_pv_a .N β v (bv β v - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ bv β v), hcz, hGv] at ha
    have hdev := h.1 ⟨v, by omega⟩ ⟨bv β v - 1, by have := bv_le β v; omega⟩
    simp only at hdev
    rw [← bv_of_lt β (show v < x + 1 by omega)] at hdev
    simp only [θ] at ha
    have hpos : (0 : ℚ) < ((x + 1 - v : ℕ) : ℚ) := by
      have : 0 < x + 1 - v := by omega
      exact_mod_cast this
    have hprod := mul_nonneg hS.le (sub_nonneg.2 hdev)
    norm_num at ha
    linarith
  -- hence `β(v) ≤ v`
  have hle : ∀ v, v ≤ x → bv β v ≤ v := by
    intro v
    induction v with
    | zero =>
      intro _
      rw [bv_of_lt β (by omega)]
      simpa using h0.le
    | succ v ih =>
      intro hv
      have := step (v + 1) (by omega) hv
      simp only [Nat.add_sub_cancel] at this
      have := ih (by omega)
      omega
  have hbx : bv β x = y := by
    rw [bv_of_lt β (by omega)]
    exact htop
  have hyx : y = x := by
    have := hle x le_rfl
    omega
  -- and `β(v) ≥ v`
  have hge : ∀ k v, v + k = x → v ≤ bv β v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      simp only [Nat.add_zero] at hv
      subst hv
      omega
    | succ k ih =>
      intro v hv
      have h1 := ih (v + 1) (by omega)
      have h2 := step (v + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      omega
  have hid : ∀ u : Fin (x + 1), (β u : ℕ) = u := by
    intro u
    have h1 := hle u (Nat.lt_succ_iff.1 u.2)
    have h2 := hge (x - u) u (by have := u.2; omega)
    rw [bv_fin] at h1 h2
    omega
  -- for `x ≥ 2` the value 1 gains by bidding 0
  have hx1 : x = 1 := by
    by_contra hne
    have hx2 : 2 ≤ x := by omega
    have ha := lem_pv_a .N β 1 0
    have hc0 : c β 0 = 1 := by
      unfold c
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hid]
      constructor
      · intro hu
        exact Fin.ext hu
      · intro hu
        rw [hu]
        rfl
    have hG1 : G β 1 = x := by
      have e1 := card_lt_add_card_ge β 1
      have e2 : #{u | (β u : ℕ) < 1} = 1 := by
        have e3 := card_val_lt (x := x) (v := 1) (by omega)
        have : (Finset.univ.filter fun u : Fin (x + 1) => (β u : ℕ) < 1) =
            Finset.univ.filter fun u : Fin (x + 1) => (u : ℕ) < 1 := by
          ext u
          simp [hid]
        rw [this]
        exact e3
      omega
    rw [hc0, hG1] at ha
    have hdev := h.1 ⟨1, by omega⟩ 0
    simp only [Fin.val_zero] at hdev
    rw [hid ⟨1, by omega⟩] at hdev
    simp only [θ] at ha
    have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx2
    push_cast at ha hdev
    nlinarith
  exact ⟨hx1, by omega, hid⟩

/-- The "if" part of Theorem `thm:pv`(a): for `x = y = 1`, `β = (0,1)` is a symmetric pure
equilibrium under rule `N` (kernel evaluation). -/
theorem symEq_N_of (hx : x = 1) (hy : y = 1) {β : Fin (x + 1) → Fin (y + 1)}
    (hβ : ∀ v : Fin (x + 1), (β v : ℕ) = v) : IsSymEq .N β := by
  subst hx hy
  rw [isSymEq_iff]
  have hL : toList β = [0, 1] := by
    apply toList_eq
    · rfl
    · intro v hv
      interval_cases v
      · simpa using hβ 0
      · simpa using hβ 1
  rw [hL]
  decide +kernel

/-- Theorem `thm:pv`(a): let `y ≥ x ≥ 1`.  Under rule `N`, `β` is a symmetric pure equilibrium if
and only if `x = y = 1` and `β = (0,1)`. -/
theorem thm_pv_a (hx : 1 ≤ x) (hxy : x ≤ y) (β : Fin (x + 1) → Fin (y + 1)) :
    IsSymEq .N β ↔ x = 1 ∧ y = 1 ∧ ∀ v : Fin (x + 1), (β v : ℕ) = v :=
  ⟨symEq_N_only hx hxy, fun ⟨h1, h2, h3⟩ => symEq_N_of h1 h2 h3⟩

/-- Theorem `thm:pv`(a), existence: under rule `N` there is a symmetric pure equilibrium if and
only if `x = y = 1`. -/
theorem thm_pv_a_exists (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∃ β : Fin (x + 1) → Fin (y + 1), IsSymEq .N β) ↔ x = 1 ∧ y = 1 := by
  constructor
  · rintro ⟨β, h⟩
    obtain ⟨h1, h2, -⟩ := symEq_N_only hx hxy h
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    subst h1 h2
    exact ⟨fun v => ⟨v, v.2⟩, symEq_N_of rfl rfl (fun v => rfl)⟩

end War.PvThm
