import KuhnLean.Auctions.AllPayModel

/-!
# The all-pay auction with two bidders: no pure equilibrium for `x ≥ 9`

Section `ap:sec:proofs` of *Equilibria of Discrete First-Price and All-Pay Auctions and Their
Continuous Benchmarks* (`auctions_src/15_discrete_auctions/main.tex`): for `x ≥ 9` the all-pay
auction with two bidders has no pure equilibrium, whether ties are broken at random
(`noEq_R`, the part of the proof of Theorem 9 for `x ≥ 9`) or lost by both bidders (`noEq_N`, the
part of the proof of Theorem 10 for `x ≥ 9`).

The proof follows the paper.  `T` is the highest bid used by either bidder and bidder 1 uses it
(`noEqR_of_top`, `noEqN_of_top`; the general case follows by exchanging the bidders).  In Lean
`T = t + 2`, so that the bids `T - 2, T - 1, T, T + 1` are `t, t + 1, t + 2, t + 3`, and
`a_k = c_1(T - k)`, `b_k = c_2(T - k)`.  Each step compares the bid of one value with another
bid, through `(ap:eq:diffR)` or `(ap:eq:diffN)`; the values named in the steps are located
through the numbers `L(b)` of values that bid below `b` (`bid_eq_of_low`).
-/

namespace Auctions.AllPayLarge

open Auctions.AllPayModel

variable {x : ℕ}

/-- Inequality `(ap:eq:nine)`: `2S < 3(x - 2)` holds exactly for `x ≥ 9`. -/
theorem nine_iff : 2 * (x + 1) < 3 * (x - 2) ↔ 9 ≤ x := by omega

/-! ### The deviations, under `R` (`(ap:eq:diffR)`) and under `N` (`(ap:eq:diffN)`) -/

/-- Under `R`, a value `v` that bids `b` does not gain by bidding `b + 1`:
`v (c_j(b) + c_j(b+1)) ≤ 2S`. -/
lemma R_up {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .R βi βj) (v : ℕ) (hv : v ≤ x)
    (b b' : ℕ) (hb' : b' = b + 1) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b) (hx : b' ≤ x) :
    v * (cnt βj b + cnt βj b') ≤ 2 * (x + 1) := by
  subst hb'
  have e := dev h v hv hb (b + 1) hx
  have d := diffR βj v b
  have : (v : ℤ) * ((cnt βj b : ℤ) + cnt βj (b + 1)) ≤ 2 * ((x : ℤ) + 1) := by linarith
  exact_mod_cast this

/-- Under `R`, a value `v` that bids `b + 1` does not gain by bidding `b`:
`v (c_j(b) + c_j(b+1)) ≥ 2S`. -/
lemma R_down {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .R βi βj) (v : ℕ) (hv : v ≤ x)
    (b b' : ℕ) (hb' : b' = b + 1) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b') :
    2 * (x + 1) ≤ v * (cnt βj b + cnt βj b') := by
  subst hb'
  have hbx : b ≤ x := by
    have := (βi ⟨v, Nat.lt_succ_of_le hv⟩).isLt
    omega
  have e := dev h v hv hb b hbx
  have d := diffR βj v b
  have : 2 * ((x : ℤ) + 1) ≤ (v : ℤ) * ((cnt βj b : ℤ) + cnt βj (b + 1)) := by linarith
  exact_mod_cast this

/-- Under `N`, a value `v` that bids `b` does not gain by bidding `b + 1`: `v c_j(b) ≤ S`. -/
lemma N_up {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .N βi βj) (v : ℕ) (hv : v ≤ x)
    (b : ℕ) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b) (hx : b + 1 ≤ x) :
    v * cnt βj b ≤ x + 1 := by
  have e := dev h v hv hb (b + 1) hx
  have d := diffN1 βj v b
  have : (v : ℤ) * (cnt βj b : ℤ) ≤ (x : ℤ) + 1 := by linarith
  exact_mod_cast this

/-- Under `N`, a value `v` that bids `b + 1` does not gain by bidding `b`: `v c_j(b) ≥ S`. -/
lemma N_down {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .N βi βj) (v : ℕ) (hv : v ≤ x)
    (b b' : ℕ) (hb' : b' = b + 1) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b') :
    x + 1 ≤ v * cnt βj b := by
  subst hb'
  have hbx : b ≤ x := by
    have := (βi ⟨v, Nat.lt_succ_of_le hv⟩).isLt
    omega
  have e := dev h v hv hb b hbx
  have d := diffN1 βj v b
  have : (x : ℤ) + 1 ≤ (v : ℤ) * (cnt βj b : ℤ) := by linarith
  exact_mod_cast this

/-- Under `N`, a value `v` that bids `b` does not gain by bidding `b + 2`:
`v (c_j(b) + c_j(b+1)) ≤ 2S`. -/
lemma N_up2 {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .N βi βj) (v : ℕ) (hv : v ≤ x)
    (b b' : ℕ) (hb' : b' = b + 1) (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b)
    (hx : b + 2 ≤ x) : v * (cnt βj b + cnt βj b') ≤ 2 * (x + 1) := by
  subst hb'
  have e := dev h v hv hb (b + 2) hx
  have d := diffN2 βj v b
  have : (v : ℤ) * ((cnt βj b : ℤ) + cnt βj (b + 1)) ≤ 2 * ((x : ℤ) + 1) := by linarith
  exact_mod_cast this

/-- Under `N`, a value `v` that bids `b + 2` does not gain by bidding `b`:
`v (c_j(b) + c_j(b+1)) ≥ 2S`. -/
lemma N_down2 {βi βj : Fin (x + 1) → Fin (x + 1)} (h : IsBestReply .N βi βj) (v : ℕ)
    (hv : v ≤ x) (b b' : ℕ) (hb' : b' = b + 1)
    (hb : (βi ⟨v, Nat.lt_succ_of_le hv⟩ : ℕ) = b + 2) :
    2 * (x + 1) ≤ v * (cnt βj b + cnt βj b') := by
  subst hb'
  have hbx : b ≤ x := by
    have := (βi ⟨v, Nat.lt_succ_of_le hv⟩).isLt
    omega
  have e := dev h v hv hb b hbx
  have d := diffN2 βj v b
  have : 2 * ((x : ℤ) + 1) ≤ (v : ℤ) * ((cnt βj b : ℤ) + cnt βj (b + 1)) := by linarith
  exact_mod_cast this

/-- `bid_eq_of_low` with the bid `b + 1` written as `b'`. -/
lemma bid_eq_of_low' {β : Fin (x + 1) → Fin (x + 1)} (hβ : Monotone β) (u : ℕ) (hu : u ≤ x)
    (b b' : ℕ) (hb' : b' = b + 1) (h1 : low β b ≤ u) (h2 : u < low β b') :
    (β ⟨u, Nat.lt_succ_of_le hu⟩ : ℕ) = b := by
  subst hb'
  exact bid_eq_of_low hβ u hu b h1 h2

/-! ### The inequalities between `x` and the counts -/

/-- `2S < 3x` for `x ≥ 3`. -/
lemma ar_le2 {n : ℕ} (hx : 3 ≤ x) (h : x * n ≤ 2 * (x + 1)) : n ≤ 2 := by
  by_contra hn
  have : x * 3 ≤ x * n := Nat.mul_le_mul_left x (by omega)
  omega

/-- `2x < 2S`. -/
lemma ar_ge3 {m n : ℕ} (hm : m ≤ x) (h : 2 * (x + 1) ≤ m * n) : 3 ≤ n := by
  by_contra hn
  have : m * n ≤ x * 2 := Nat.mul_le_mul hm (by omega)
  omega

/-- `2S < 3(x - 2)` for `x ≥ 9` (`(ap:eq:nine)`). -/
lemma ar_nine {m n : ℕ} (hx : 9 ≤ x) (hm : x ≤ m + 2) (h : m * n ≤ 2 * (x + 1)) : n ≤ 2 := by
  by_contra hn
  have : (x - 2) * 3 ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `S < 2x` for `x ≥ 2`. -/
lemma ar_le1 {n : ℕ} (hx : 2 ≤ x) (h : x * n ≤ x + 1) : n ≤ 1 := by
  by_contra hn
  have : x * 2 ≤ x * n := Nat.mul_le_mul_left x (by omega)
  omega

/-- `x < S`. -/
lemma ar_ge2 {m n : ℕ} (hm : m ≤ x) (h : x + 1 ≤ m * n) : 2 ≤ n := by
  by_contra hn
  have : m * n ≤ x * 1 := Nat.mul_le_mul hm (by omega)
  omega

/-- `S < 2(x - 1)` for `x ≥ 4`. -/
lemma ar_le1' {m n : ℕ} (hx : 4 ≤ x) (hm : x ≤ m + 1) (h : m * n ≤ x + 1) : n ≤ 1 := by
  by_contra hn
  have : (x - 1) * 2 ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### The setting for `x ≥ 9` -/

/-- The common setting of both proofs: both bidding functions are nondecreasing, the highest
bid `T = t + 2` of either bidder is made by the value `x` of bidder 1, `T ≤ x - 1`, and the
numbers `L(b)` near the top. -/
structure Top (rule : Rule) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) (t : ℕ) : Prop where
  m1 : Monotone β₁
  m2 : Monotone β₂
  top : (β₁ (Fin.last x) : ℕ) = t + 2
  hTx : t + 3 ≤ x
  L1 : low β₁ (t + 3) = x + 1
  L2 : low β₂ (t + 3) = x + 1
  c2 : cnt β₂ (t + 3) = 0

lemma top_of_eq {rule : Rule} (hx : 9 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)}
    (h : IsPureEq rule β₁ β₂) (htop : (β₂ (Fin.last x) : ℕ) ≤ β₁ (Fin.last x)) :
    ∃ t, Top rule β₁ β₂ t := by
  obtain ⟨-, -, ⟨m1, m2⟩, -⟩ := lem_basic h
  have hle1 : ∀ u, (β₁ u : ℕ) ≤ β₁ (Fin.last x) := fun u => m1 (Fin.le_last u)
  have hle2 : ∀ u, (β₂ u : ℕ) ≤ β₁ (Fin.last x) := fun u => le_trans (m2 (Fin.le_last u)) htop
  have hT2 : 2 ≤ (β₁ (Fin.last x) : ℕ) := by
    have hx' : (rule = .R ∧ 5 ≤ x) ∨ (rule = .N ∧ 3 ≤ x) := by
      cases rule
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    obtain ⟨v, hv | hv⟩ := lem_top h hx'
    · exact hv.trans (hle1 v)
    · exact hv.trans (hle2 v)
  have hTx : (β₁ (Fin.last x) : ℕ) + 1 ≤ x := by
    have h1 : ∀ v : Fin (x + 1), 1 ≤ (v : ℕ) → (β₁ v : ℕ) ≤ v - 1 := by
      cases rule
      · exact fun v hv => ((lem_basic h).2.2.2 rfl v hv).1
      · exact fun v hv => (lem_lost (by omega) h v hv).1
    have := h1 (Fin.last x) (by simp only [Fin.val_last]; omega)
    simp only [Fin.val_last] at this
    omega
  refine ⟨(β₁ (Fin.last x) : ℕ) - 2, m1, m2, by omega, by omega,
    low_of_lt β₁ (fun u => by have := hle1 u; omega),
    low_of_lt β₂ (fun u => by have := hle2 u; omega), ?_⟩
  have e := low_succ β₂ ((β₁ (Fin.last x) : ℕ) - 2 + 3)
  have h1 := low_of_lt β₂ (b := (β₁ (Fin.last x) : ℕ) - 2 + 3) (fun u => by have := hle2 u; omega)
  have h2 := low_le β₂ ((β₁ (Fin.last x) : ℕ) - 2 + 3 + 1)
  omega

/-! ### Proof of Theorem 9 for `x ≥ 9` -/

theorem noEqR_of_top (hx : 9 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .R β₁ β₂)
    (htop : (β₂ (Fin.last x) : ℕ) ≤ β₁ (Fin.last x)) : False := by
  obtain ⟨t, ⟨m1, m2, hxT', hTx, L1top, L2top, c2top⟩⟩ := top_of_eq hx h htop
  have hxT : (β₁ ⟨x, Nat.lt_succ_self x⟩ : ℕ) = t + 2 := hxT'
  have L1a : low β₁ (t + 3) = low β₁ (t + 2) + cnt β₁ (t + 2) := low_succ β₁ (t + 2)
  have L1b : low β₁ (t + 2) = low β₁ (t + 1) + cnt β₁ (t + 1) := low_succ β₁ (t + 1)
  have L1c : low β₁ (t + 1) = low β₁ t + cnt β₁ t := low_succ β₁ t
  have L2a : low β₂ (t + 3) = low β₂ (t + 2) + cnt β₂ (t + 2) := low_succ β₂ (t + 2)
  have L2b : low β₂ (t + 2) = low β₂ (t + 1) + cnt β₂ (t + 1) := low_succ β₂ (t + 1)
  have L2c : low β₂ (t + 1) = low β₂ t + cnt β₂ t := low_succ β₂ t
  -- `a_0 ≥ 1`: the value `x` of bidder 1 bids `T`
  have ha0 : 1 ≤ cnt β₁ (t + 2) := by
    have := mt (lt_low_iff' m1 x le_rfl (t + 2)).2 (by omega)
    omega
  -- (a) the value `x` of bidder 1 and the bid `T + 1`: `x b_0 ≤ 2S`, so `b_0 ≤ 2`
  have sa := R_up h.1 x le_rfl (t + 2) (t + 3) rfl hxT (by omega)
  rw [c2top, add_zero] at sa
  have hb0 : cnt β₂ (t + 2) ≤ 2 := ar_le2 (by omega) sa
  -- (b) the value `x - a_0 + 1` of bidder 1 and the bid `T - 1`: `b_0 + b_1 ≥ 3`
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 + cnt β₁ (t + 2) = x + 1 := ⟨x + 1 - cnt β₁ (t + 2), by omega⟩
  have bv1 := bid_eq_of_low' m1 v1 (by omega) (t + 2) (t + 3) rfl (by omega) (by omega)
  have sb := R_down h.1 v1 (by omega) (t + 1) (t + 2) rfl bv1
  have hb01 : 3 ≤ cnt β₂ (t + 1) + cnt β₂ (t + 2) := ar_ge3 (by omega : v1 ≤ x) sb
  -- (c) the value `x - b_0` of bidder 2, which bids `T - 1`, and the bid `T`: `a_0 + a_1 ≤ 2`
  obtain ⟨v2, hv2⟩ : ∃ v2, v2 + cnt β₂ (t + 2) = x := ⟨x - cnt β₂ (t + 2), by omega⟩
  have bv2 := bid_eq_of_low' m2 v2 (by omega) (t + 1) (t + 2) rfl (by omega) (by omega)
  have sc := R_up h.2 v2 (by omega) (t + 1) (t + 2) rfl bv2 (by omega)
  have ha01 : cnt β₁ (t + 1) + cnt β₁ (t + 2) ≤ 2 := ar_nine hx (by omega) sc
  by_cases hb0' : 1 ≤ cnt β₂ (t + 2)
  · -- (d) the value `x - b_0 + 1` of bidder 2 bids `T`; the bid `T - 1` gives `a_0 + a_1 ≥ 3`
    obtain ⟨v3, hv3⟩ : ∃ v3, v3 + cnt β₂ (t + 2) = x + 1 := ⟨x + 1 - cnt β₂ (t + 2), by omega⟩
    have bv3 := bid_eq_of_low' m2 v3 (by omega) (t + 2) (t + 3) rfl (by omega) (by omega)
    have sd := R_down h.2 v3 (by omega) (t + 1) (t + 2) rfl bv3
    have := ar_ge3 (by omega : v3 ≤ x) sd
    omega
  · -- (e) `b_0 = 0`, so `b_1 ≥ 3`
    have hb1 : 3 ≤ cnt β₂ (t + 1) := by omega
    -- the value `x - b_1 + 1 ≤ x - 2` of bidder 2 bids `T - 1`; the bid `T - 2` gives
    -- `a_1 + a_2 ≥ 3`
    obtain ⟨v4, hv4⟩ : ∃ v4, v4 + cnt β₂ (t + 1) = x + 1 := ⟨x + 1 - cnt β₂ (t + 1), by omega⟩
    have bv4 := bid_eq_of_low' m2 v4 (by omega) (t + 1) (t + 2) rfl (by omega) (by omega)
    have se := R_down h.2 v4 (by omega) t (t + 1) rfl bv4
    have ha12 : 3 ≤ cnt β₁ t + cnt β₁ (t + 1) := ar_ge3 (by omega : v4 ≤ x) se
    -- so `a_2 ≥ 2`, and the value `x - a_0 - a_1 ≥ x - 2` of bidder 1 bids `T - 2`; the bid
    -- `T - 1` gives `b_1 + b_2 ≤ 2`
    have ha2 : 2 ≤ cnt β₁ t := by omega
    obtain ⟨v5, hv5⟩ : ∃ v5, v5 + cnt β₁ (t + 1) + cnt β₁ (t + 2) = x :=
      ⟨x - cnt β₁ (t + 1) - cnt β₁ (t + 2), by omega⟩
    have bv5 := bid_eq_of_low' m1 v5 (by omega) t (t + 1) rfl (by omega) (by omega)
    have sf := R_up h.1 v5 (by omega) t (t + 1) rfl bv5 (by omega)
    have := ar_nine hx (by omega) sf
    omega

/-- **No pure equilibrium for `x ≥ 9` when ties are broken at random** (the part of the proof
of Theorem 9 for `x ≥ 9`). -/
theorem noEq_R (hx : 9 ≤ x) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) : ¬ IsPureEq .R β₁ β₂ := by
  intro h
  rcases le_total (β₂ (Fin.last x) : ℕ) (β₁ (Fin.last x)) with h' | h'
  · exact noEqR_of_top hx h h'
  · exact noEqR_of_top hx h.symm h'

/-! ### Proof of Theorem 10 for `x ≥ 9` -/

theorem noEqN_of_top (hx : 9 ≤ x) {β₁ β₂ : Fin (x + 1) → Fin (x + 1)} (h : IsPureEq .N β₁ β₂)
    (htop : (β₂ (Fin.last x) : ℕ) ≤ β₁ (Fin.last x)) : False := by
  obtain ⟨t, ⟨m1, m2, hxT', hTx, L1top, L2top, c2top⟩⟩ := top_of_eq hx h htop
  have hxT : (β₁ ⟨x, Nat.lt_succ_self x⟩ : ℕ) = t + 2 := hxT'
  have L1a : low β₁ (t + 3) = low β₁ (t + 2) + cnt β₁ (t + 2) := low_succ β₁ (t + 2)
  have L1b : low β₁ (t + 2) = low β₁ (t + 1) + cnt β₁ (t + 1) := low_succ β₁ (t + 1)
  have L1c : low β₁ (t + 1) = low β₁ t + cnt β₁ t := low_succ β₁ t
  have L2a : low β₂ (t + 3) = low β₂ (t + 2) + cnt β₂ (t + 2) := low_succ β₂ (t + 2)
  have L2b : low β₂ (t + 2) = low β₂ (t + 1) + cnt β₂ (t + 1) := low_succ β₂ (t + 1)
  have L2c : low β₂ (t + 1) = low β₂ t + cnt β₂ t := low_succ β₂ t
  -- `a_0 ≥ 1`: the value `x` of bidder 1 bids `T`
  have ha0 : 1 ≤ cnt β₁ (t + 2) := by
    have := mt (lt_low_iff' m1 x le_rfl (t + 2)).2 (by omega)
    omega
  -- (a) the value `x` of bidder 1 and the bid `T + 1`: `x b_0 ≤ S`, so `b_0 ≤ 1`
  have sa := N_up h.1 x le_rfl (t + 2) hxT (by omega)
  have hb0 : cnt β₂ (t + 2) ≤ 1 := ar_le1 (by omega) sa
  -- (b) the value `x - a_0 + 1` of bidder 1 and the bid `T - 1`: `x b_1 ≥ S`, so `b_1 ≥ 2`
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 + cnt β₁ (t + 2) = x + 1 := ⟨x + 1 - cnt β₁ (t + 2), by omega⟩
  have bv1 := bid_eq_of_low' m1 v1 (by omega) (t + 2) (t + 3) rfl (by omega) (by omega)
  have sb := N_down h.1 v1 (by omega) (t + 1) (t + 2) rfl bv1
  have hb1 : 2 ≤ cnt β₂ (t + 1) := ar_ge2 (by omega : v1 ≤ x) sb
  -- (c) if `a_1 ≥ 1`, then `a_0 ≥ 2`: otherwise the value `x - a_0 = x - 1` of bidder 1 bids
  -- `T - 1` and gains by bidding `T`
  have hc : 1 ≤ cnt β₁ (t + 1) → 2 ≤ cnt β₁ (t + 2) := by
    intro ha1
    by_contra hlt
    have ha0' : cnt β₁ (t + 2) = 1 := by omega
    have bv := bid_eq_of_low' m1 (x - 1) (by omega) (t + 1) (t + 2) rfl (by omega) (by omega)
    have sc := N_up h.1 (x - 1) (by omega) (t + 1) bv (by omega)
    have := ar_le1' (by omega : 4 ≤ x) (by omega : x ≤ (x - 1) + 1) sc
    omega
  by_cases hb0' : cnt β₂ (t + 2) = 1
  · -- (d) `b_0 = 1`: the value `x` of bidder 2 bids `T`; the bids `T + 1` and `T - 1` give
    -- `a_0 = 1` and `a_1 ≥ 2`, contrary to (c)
    have bx := bid_eq_of_low' m2 x le_rfl (t + 2) (t + 3) rfl (by omega) (by omega)
    have sd1 := N_up h.2 x le_rfl (t + 2) bx (by omega)
    have ha0' : cnt β₁ (t + 2) ≤ 1 := ar_le1 (by omega) sd1
    have sd2 := N_down h.2 x le_rfl (t + 1) (t + 2) rfl bx
    have ha1 : 2 ≤ cnt β₁ (t + 1) := ar_ge2 le_rfl sd2
    have := hc (by omega)
    omega
  · -- (e) `b_0 = 0`: the values `x - b_1 + 1, …, x` of bidder 2 bid `T - 1`
    have hb00 : cnt β₂ (t + 2) = 0 := by omega
    -- the value `x` of bidder 2 and the bid `T + 1`: `a_0 + a_1 ≤ 2`
    have bx := bid_eq_of_low' m2 x le_rfl (t + 1) (t + 2) rfl (by omega) (by omega)
    have se1 := N_up2 h.2 x le_rfl (t + 1) (t + 2) rfl bx (by omega)
    have ha01 : cnt β₁ (t + 1) + cnt β₁ (t + 2) ≤ 2 := ar_le2 (by omega) se1
    -- the value `x - b_1 + 1` of bidder 2 and the bid `T - 2`: `a_2 ≥ 2`
    obtain ⟨v4, hv4⟩ : ∃ v4, v4 + cnt β₂ (t + 1) = x + 1 := ⟨x + 1 - cnt β₂ (t + 1), by omega⟩
    have bv4 := bid_eq_of_low' m2 v4 (by omega) (t + 1) (t + 2) rfl (by omega) (by omega)
    have se2 := N_down h.2 v4 (by omega) t (t + 1) rfl bv4
    have ha2 : 2 ≤ cnt β₁ t := ar_ge2 (by omega : v4 ≤ x) se2
    -- by (c), `a_1 = 0`, so the value `x - a_0 ≥ x - 2` of bidder 1 bids `T - 2`
    have ha1 : cnt β₁ (t + 1) = 0 := by
      by_contra hne
      have := hc (by omega)
      omega
    obtain ⟨v6, hv6⟩ : ∃ v6, v6 + cnt β₁ (t + 2) = x := ⟨x - cnt β₁ (t + 2), by omega⟩
    have bv6 := bid_eq_of_low' m1 v6 (by omega) t (t + 1) rfl (by omega) (by omega)
    -- with `m = b_1 + b_2`: the value `x - a_0 + 1` and the bid `T - 2` give `m ≥ 3`, and the
    -- value `x - a_0` and the bid `T` give `(x - a_0) m ≤ 2S`, contrary to `(ap:eq:nine)`
    have se3 := N_down2 h.1 v1 (by omega) t (t + 1) rfl bv1
    have hm : 3 ≤ cnt β₂ t + cnt β₂ (t + 1) := ar_ge3 (by omega : v1 ≤ x) se3
    have se4 := N_up2 h.1 v6 (by omega) t (t + 1) rfl bv6 (by omega)
    have := ar_nine hx (by omega : x ≤ v6 + 2) se4
    omega

/-- **No pure equilibrium for `x ≥ 9` when ties are lost by both bidders** (the part of the
proof of Theorem 10 for `x ≥ 9`). -/
theorem noEq_N (hx : 9 ≤ x) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) : ¬ IsPureEq .N β₁ β₂ := by
  intro h
  rcases le_total (β₂ (Fin.last x) : ℕ) (β₁ (Fin.last x)) with h' | h'
  · exact noEqN_of_top hx h h'
  · exact noEqN_of_top hx h.symm h'

/-- No pure equilibrium for `x ≥ 9`, under either tie rule. -/
theorem noEq (rule : Rule) (hx : 9 ≤ x) (β₁ β₂ : Fin (x + 1) → Fin (x + 1)) :
    ¬ IsPureEq rule β₁ β₂ := by
  cases rule
  · exact noEq_R hx β₁ β₂
  · exact noEq_N hx β₁ β₂

end Auctions.AllPayLarge
