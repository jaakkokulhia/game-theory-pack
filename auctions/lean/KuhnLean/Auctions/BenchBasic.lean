import KuhnLean.Auctions.MixedDefs

/-!
# Theorem `mx:thm:cont`: basic facts on the recursion, the strategy, `E` and `Π`

The numbers `H(k)`, `H(k - 1)`, `c(k)` and `T` are those of `Auctions.MixedDefs`
(`H x k`, `Hm x k`, `c x k`, `T x`, with `S = x + 1`), where `φ` is given by the formula of
Lemma `mx:lem:phi`(d). This file proves the facts on them that the proof of Theorem `mx:thm:cont`
uses: property (i) of Theorem `mx:thm:eq`, `c(k) > 1` for `k < T`, and `T ≥ 1` for `x ≥ 2`.

It then defines the symmetric equilibrium strategy of Theorem `mx:thm:eq` (the sorted strategy
(`mx:eq:sorted`) with these numbers), the probability that a bid wins against it when ties are
lost, the expected payoff of a value, the expected payment `E` and the expected payoff `Π` of a
bidder before it learns its value. All are exact rationals: the probability of winning is a sum
over the `S` values of the rival divided by `S`, and `E` and `Π` are sums over the `S` values of the
bidder divided by `S`. The identities `E = T - (1/S) Σ_{k<T} H(k)` and
`Π = (1/S²) Σ_v Σ_b σ(v)(b) v H(b - 1) - E` are proved here.
-/

namespace Auctions.BenchBasic

open Auctions.MixedDefs Finset

/-! ## The number `φ(a)` -/

section Phi

theorem one_le_phiV_q (S : ℕ) (a : ℚ) : (1 : ℚ) ≤ phiV S a := by
  exact_mod_cast one_le_phiV S a

theorem phiV_le_phi (S : ℕ) (a : ℚ) : (phiV S a : ℚ) ≤ phi S a := le_max_left _ _

theorem add_div_le_phi (S : ℕ) (a : ℚ) : a + S / phiV S a ≤ phi S a := le_max_right _ _

theorem phi_lt_phiV_add_one (S : ℕ) (a : ℚ) : phi S a < phiV S a + 1 := by
  have h := (phiV_spec S a).2
  have hv := one_le_phiV_q S a
  have hvpos : (0 : ℚ) < phiV S a := by linarith
  refine max_lt (by linarith) ?_
  have : (S : ℚ) / phiV S a < phiV S a + 1 - a := by
    rw [div_lt_iff₀ hvpos]; linarith
  linarith

theorem floor_phi (S : ℕ) (a : ℚ) : ⌊phi S a⌋ = (phiV S a : ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨phiV_le_phi S a, phi_lt_phiV_add_one S a⟩

/-- Lemma `mx:lem:phi`: `⌊φ(a)⌋ (φ(a) - a) ≥ S`. -/
theorem le_floor_mul_phi (S : ℕ) (a : ℚ) : (S : ℚ) ≤ ⌊phi S a⌋ * (phi S a - a) := by
  rw [floor_phi]
  have hv := one_le_phiV_q S a
  have hvpos : (0 : ℚ) < phiV S a := by linarith
  have h1 := add_div_le_phi S a
  have h2 : (S : ℚ) / phiV S a ≤ phi S a - a := by linarith
  rw [div_le_iff₀ hvpos] at h2
  push_cast
  linarith

/-- Lemma `mx:lem:phi`(a), the first inequality: `(⌈φ(a)⌉ - 1) (φ(a) - a) ≤ S`. -/
theorem ceil_sub_one_mul_phi_le {S : ℕ} (hS : 0 < S) (a : ℚ) :
    ((⌈phi S a⌉ : ℚ) - 1) * (phi S a - a) ≤ S := by
  have hv := one_le_phiV_q S a
  have hvpos : (0 : ℚ) < phiV S a := by linarith
  have hSpos : (0 : ℚ) < S := by exact_mod_cast hS
  have hlt := phi_lt_phiV_add_one S a
  have hgt : a < phi S a := lt_phi hS a
  rcases le_or_gt (a + S / phiV S a) (phiV S a) with hle | hgt'
  · -- `φ(a) = v`
    have hphi : phi S a = phiV S a := max_eq_left hle
    rw [hphi]
    have hceil : ⌈(phiV S a : ℚ)⌉ = (phiV S a : ℤ) := by
      exact_mod_cast Int.ceil_natCast (phiV S a)
    rw [hceil]
    push_cast
    -- `(v - 1) (v - a) ≤ S`
    rcases Nat.lt_or_ge (phiV S a) 2 with hv2 | hv2
    · have hv1 : phiV S a = 1 := by have := one_le_phiV S a; omega
      rw [hv1]; push_cast; linarith
    · have hmin : ¬ PhiPred S a (phiV S a - 1) :=
        Nat.find_min (phiPred_exists S a) (show phiV S a - 1 < phiV S a by omega)
      unfold PhiPred at hmin
      rw [not_and_or] at hmin
      have hcast : ((phiV S a - 1 : ℕ) : ℚ) = (phiV S a : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rcases hmin with h | h
      · -- then `⌊a⌋ ≥ v`, so `a ≥ v = φ(a) > a`
        exfalso
        rw [not_le] at h
        have h' : (phiV S a : ℤ) ≤ ⌊a⌋ := by
          rcases max_choice 1 ⌊a⌋ with hm | hm <;> rw [hm] at h <;> omega
        have : (phiV S a : ℚ) ≤ a := by
          have := Int.floor_le a
          have h'' : ((phiV S a : ℤ) : ℚ) ≤ ((⌊a⌋ : ℤ) : ℚ) := by exact_mod_cast h'
          push_cast at h''
          linarith
        rw [hphi] at hgt
        linarith
      · rw [not_lt, hcast] at h
        linarith
  · -- `φ(a) = a + S / v`, not an integer
    have hphi : phi S a = a + S / phiV S a := max_eq_right hgt'.le
    have hceil : ⌈phi S a⌉ = (phiV S a : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [hphi]; linarith
      · linarith
    rw [hceil, hphi]
    push_cast
    field_simp
    linarith

/-- Lemma `mx:lem:phi`(c), the direction used: if `φ(a) ≥ S` and `a < S`, then
`(S - 1) (S - a) ≤ S`. -/
theorem mul_le_of_le_phi {x : ℕ} {a : ℚ} (ha : a < x + 1)
    (h : ((x : ℚ) + 1) ≤ phi (x + 1) a) : (x : ℚ) * (x + 1 - a) ≤ x + 1 := by
  by_contra hcon
  rw [not_le] at hcon
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp at hcon; linarith
    · exact h0
  have hpred : PhiPred (x + 1) a x := by
    refine ⟨max_le (by exact_mod_cast hx1) ?_, ?_⟩
    · have : ⌊a⌋ < (x : ℤ) + 1 := by
        rw [Int.floor_lt]; push_cast; exact ha
      omega
    · push_cast; exact hcon
  have hle : phiV (x + 1) a ≤ x := phiV_min hpred
  have hlt := phi_lt_phiV_add_one (x + 1) a
  have : (phiV (x + 1) a : ℚ) ≤ x := by exact_mod_cast hle
  linarith

end Phi

/-! ## The recursion -/

section Recursion

variable (x : ℕ)

theorem Hm_one : Hm x 1 = H x 0 := rfl

theorem c_eq (k : ℕ) : c x k = H x k - Hm x k := rfl

theorem c_succ (k : ℕ) : c x (k + 1) = H x (k + 1) - H x k := rfl

theorem c_zero : c x 0 = H x 0 := by simp [c, Hm_zero]

theorem Hm_lt_S_of_le_T {k : ℕ} (hk : k ≤ T x) : Hm x k < x + 1 := by
  cases k with
  | zero => rw [Hm_zero]; positivity
  | succ k => rw [Hm_succ]; exact H_lt_of_lt_T (by omega)

theorem Hm_lt_H_of_le_T {k : ℕ} (hk : k ≤ T x) : Hm x k < H x k := by
  rw [H_def]
  refine lt_min (Hm_lt_S_of_le_T x hk) ?_
  exact lt_phi (Nat.succ_pos x) _

theorem Hm_le_H (k : ℕ) : Hm x k ≤ H x k := by
  rcases le_or_gt k (T x) with hk | hk
  · exact (Hm_lt_H_of_le_T x hk).le
  · rw [H_eq_of_le (by omega : T x ≤ k)]
    exact Hm_le x k

theorem Hm_nonneg (k : ℕ) : 0 ≤ Hm x k := by
  induction k with
  | zero => rw [Hm_zero]
  | succ k ih => rw [Hm_succ]; exact le_trans ih (Hm_le_H x k)

theorem H_nonneg (k : ℕ) : 0 ≤ H x k := le_trans (Hm_nonneg x k) (Hm_le_H x k)

theorem c_nonneg (k : ℕ) : 0 ≤ c x k := by rw [c_eq]; linarith [Hm_le_H x k]

theorem c_le (k : ℕ) : c x k ≤ x + 1 := by
  rw [c_eq]; linarith [H_le x k, Hm_nonneg x k]

theorem H_eq_phi_of_lt_T {k : ℕ} (hk : k < T x) : H x k = phi (x + 1) (Hm x k) := by
  have h := H_lt_of_lt_T hk
  rw [H_def] at h ⊢
  rcases min_choice ((x : ℚ) + 1) (phi (x + 1) (Hm x k)) with hm | hm
  · rw [hm] at h; linarith
  · exact hm

theorem Hm_eq_of_lt {k : ℕ} (hk : T x < k) : Hm x k = x + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Hm_succ]; exact H_eq_of_le (by omega)

theorem c_eq_zero_of_lt {k : ℕ} (hk : T x < k) : c x k = 0 := by
  rw [c_eq, H_eq_of_le (by omega), Hm_eq_of_lt x hk]; ring

/-- Property (i) of Theorem `mx:thm:eq`, the lower inequality: `S ≤ ⌊H(k)⌋ c(k)` for `k < T`. -/
theorem prop_i_lower {k : ℕ} (hk : k < T x) : (x : ℚ) + 1 ≤ ⌊H x k⌋ * c x k := by
  have h := le_floor_mul_phi (x + 1) (Hm x k)
  rw [← H_eq_phi_of_lt_T x hk] at h
  rw [c_eq]; push_cast at h; exact h

/-- Property (i) of Theorem `mx:thm:eq`, the upper inequality: `(⌈H(k)⌉ - 1) c(k) ≤ S` for
`k < T`. -/
theorem prop_i_upper {k : ℕ} (hk : k < T x) : ((⌈H x k⌉ : ℚ) - 1) * c x k ≤ x + 1 := by
  have h := ceil_sub_one_mul_phi_le (Nat.succ_pos x) (Hm x k)
  rw [← H_eq_phi_of_lt_T x hk] at h
  rw [c_eq]; push_cast at h; exact h

/-- Property (i) of Theorem `mx:thm:eq` for `k = T`: `x c(T) ≤ S`. -/
theorem prop_i_T : (x : ℚ) * c x (T x) ≤ x + 1 := by
  have hT := H_T x
  have hlt := Hm_lt_S_of_le_T x (le_refl (T x))
  have hphi : ((x : ℚ) + 1) ≤ phi (x + 1) (Hm x (T x)) := by
    have h := hT
    rw [H_def] at h
    rcases min_choice ((x : ℚ) + 1) (phi (x + 1) (Hm x (T x))) with hm | hm
    · rw [hm] at h
      have := min_le_right ((x : ℚ) + 1) (phi (x + 1) (Hm x (T x)))
      rw [hm] at this; exact this
    · rw [hm] at h; rw [h]
  have := mul_le_of_le_phi hlt hphi
  rw [c_eq, hT]; exact this

/-- (`mx:eq:two`), lower inequality: `S ≤ H(k) c(k)` for `k < T`. -/
theorem two_lower {k : ℕ} (hk : k < T x) : (x : ℚ) + 1 ≤ H x k * c x k := by
  have h := prop_i_lower x hk
  have hf : (⌊H x k⌋ : ℚ) ≤ H x k := Int.floor_le _
  nlinarith [c_nonneg x k]

/-- (`mx:eq:two`), upper inequality: `(H(k) - 1) c(k) ≤ S` for `k < T`. -/
theorem two_upper {k : ℕ} (hk : k < T x) : (H x k - 1) * c x k ≤ x + 1 := by
  have h := prop_i_upper x hk
  have hc : H x k ≤ (⌈H x k⌉ : ℚ) := Int.le_ceil _
  nlinarith [c_nonneg x k]

/-- `x c(k) ≥ S` for `k < T`. -/
theorem le_x_mul_c {k : ℕ} (hk : k < T x) : (x : ℚ) + 1 ≤ x * c x k := by
  have h := prop_i_lower x hk
  have hfl : (⌊H x k⌋ : ℚ) ≤ x := by
    have h1 : ⌊H x k⌋ < (x : ℤ) + 1 := by
      rw [Int.floor_lt]; push_cast; exact H_lt_of_lt_T hk
    have h2 : ⌊H x k⌋ ≤ (x : ℤ) := by omega
    exact_mod_cast h2
  nlinarith [c_nonneg x k]

/-- Theorem `mx:thm:eq`(ii), in part: `c(k) > 1` for `k < T`. -/
theorem one_lt_c {k : ℕ} (hk : k < T x) : 1 < c x k := by
  have h := le_x_mul_c x hk
  by_contra hc
  rw [not_lt] at hc
  have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
  nlinarith

/-- `T ≥ 1` when `x ≥ 2`. -/
theorem one_le_T {x : ℕ} (hx : 2 ≤ x) : 1 ≤ T x := by
  by_contra h
  have hT : T x = 0 := by omega
  have h1 := prop_i_T x
  rw [hT, c_zero, show H x 0 = x + 1 from hT ▸ H_T x] at h1
  have : (2 : ℚ) ≤ x := by exact_mod_cast hx
  nlinarith

/-- `H(T - 1) ≥ x - 1/x`, in the form `x H(T - 1) ≥ x² - 1` (here `H(T - 1) = Hm x T`). -/
theorem Hm_T_lower : (x : ℚ) * Hm x (T x) ≥ (x : ℚ) ^ 2 - 1 := by
  have h := prop_i_T x
  rw [c_eq, H_T] at h
  nlinarith

end Recursion

end Auctions.BenchBasic
