import KuhnLean.VonNeumann.Comparisons

/-!
# Lemma 1(c) and the shape of equilibria (Lemma 2)

Increments of `Δ` and `z` over blocks of cards, the monotonicity of `z`, and the fact that in an
equilibrium in pure strategies the checking cards form a block (no betting card lies strictly
between two checking cards).  We also compute `z` for the two-block strategy
`{1, …, p} ∪ {n - t + 1, …, n}`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section sums

variable {n : ℕ} {f : ℕ → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_sub {a c : ℕ} (ha : 1 ≤ a) (h : a ≤ c) : lo f c - lo f a = ∑ x ∈ Ico a c, f x := by
  unfold lo; rw [← sum_Ico_consecutive f ha h]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_sub {a c : ℕ} (h : a ≤ c) (hc : c ≤ n) : hi n f a - hi n f c = ∑ x ∈ Ioc a c, f x := by
  unfold hi; rw [← sum_Ioc_consecutive f h hc]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Ico_const {a c : ℕ} {k : K} (h : ∀ x ∈ Ico a c, f x = k) (hac : a ≤ c) :
    ∑ x ∈ Ico a c, f x = ((c : K) - a) * k := by
  rw [sum_congr rfl h, sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hac]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_Ioc_const {a c : ℕ} {k : K} (h : ∀ x ∈ Ioc a c, f x = k) (hac : a ≤ c) :
    ∑ x ∈ Ioc a c, f x = ((c : K) - a) * k := by
  rw [sum_congr rfl h, sum_const, Nat.card_Ioc,
    nsmul_eq_mul, Nat.cast_sub hac]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_one : lo f 1 = 0 := by simp [lo]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_self : hi n f n = 0 := by simp [hi]

omit [IsStrictOrderedRing K] in
/-- `f⁻(c) + f(c) + f⁺(c)` is the total `∑_{d=1}^n f(d)`. -/
lemma lo_add_hi {c : ℕ} (hc : c ∈ Icc 1 n) : lo f c + f c + hi n f c = ∑ x ∈ Icc 1 n, f x := by
  have h := sum_split n c hc f f
  have e : ∀ x ∈ Icc 1 n, f x = (if c = x then f x else 0) +
      (if c = x then 0 else if x < c then f x else f x) := by
    intro x _; split_ifs <;> simp
  rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq, ite_eq_left hc, h, lo, hi]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_congr {g : ℕ → K} (h : ∀ x ∈ Icc 1 n, f x = g x) {c : ℕ} (hc : c ≤ n + 1) :
    lo f c = lo g c :=
  sum_congr rfl fun x hx => h x (by simp only [mem_Ico, mem_Icc] at hx ⊢; omega)

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_congr {g : ℕ → K} (h : ∀ x ∈ Icc 1 n, f x = g x) (c : ℕ) :
    hi n f c = hi n g c :=
  sum_congr rfl fun x hx => h x (by simp only [mem_Ioc, mem_Icc] at hx ⊢; omega)

lemma sum_nonneg_of_pure (hf : IsPure n f) (s : Finset ℕ) (hs : s ⊆ Icc 1 n) :
    0 ≤ ∑ x ∈ s, f x :=
  sum_nonneg fun x hx => by rcases hf x (hs hx) with h | h <;> simp [h]

end sums

section gains

variable {n : ℕ} {b : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The increment of `Δ` from card `a` to card `c`. -/
lemma betGain_sub (γ : ℕ → K) {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ n) :
    betGain n b γ c - betGain n b γ a =
      -2 * ((c : K) - a) + b * ∑ x ∈ Ico a c, γ x + (b + 2) * ∑ x ∈ Ioc a c, γ x := by
  rw [← lo_sub ha hac, ← hi_sub hac hc]; unfold betGain; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The increment of `z` from card `d` to card `e`. -/
lemma callGain_sub (β : ℕ → K) {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) (he : e ≤ n) :
    callGain n b β e - callGain n b β d =
      -(b * ∑ x ∈ Ioc d e, β x + (b + 2) * ∑ x ∈ Ico d e, β x) := by
  rw [← lo_sub hd hde, ← hi_sub hde he]; unfold callGain; ring

/-- Lemma 1(c) for `Δ`. -/
lemma betGain_succ (γ : ℕ → K) {c : ℕ} (hc : 1 ≤ c) (hc' : c + 1 ≤ n) :
    betGain n b γ (c + 1) = betGain n b γ c - 2 + b * γ c + (b + 2) * γ (c + 1) := by
  have h := betGain_sub (n := n) (b := b) γ hc (Nat.le_succ c) hc'
  rw [Nat.Ico_succ_singleton, Nat.Ioc_succ_singleton, sum_singleton, sum_singleton] at h
  push_cast at h; linarith

/-- Lemma 1(c) for `z`. -/
lemma callGain_succ (β : ℕ → K) {d : ℕ} (hd : 1 ≤ d) (hd' : d + 1 ≤ n) :
    callGain n b β (d + 1) = callGain n b β d - b * β (d + 1) - (b + 2) * β d := by
  have h := callGain_sub (n := n) (b := b) β hd (Nat.le_succ d) hd'
  rw [Nat.Ico_succ_singleton, Nat.Ioc_succ_singleton, sum_singleton, sum_singleton] at h
  linarith

/-- `z` is non-increasing. -/
lemma callGain_anti (hb : 0 < b) {β : ℕ → K} (hβ : IsPure n β) {d e : ℕ} (hd : 1 ≤ d)
    (hde : d ≤ e) (he : e ≤ n) : callGain n b β e ≤ callGain n b β d := by
  have h := callGain_sub (n := n) (b := b) β hd hde he
  have h1 := sum_nonneg_of_pure hβ (Ioc d e) (fun x hx => by
    simp only [mem_Ioc, mem_Icc] at hx ⊢; omega)
  have h2 := sum_nonneg_of_pure hβ (Ico d e) (fun x hx => by
    simp only [mem_Ico, mem_Icc] at hx ⊢; omega)
  nlinarith

/-- On a block of cards where `γ = 0`, `Δ` falls by 2 per card. -/
lemma betGain_block_zero (γ : ℕ → K) {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ n)
    (h : ∀ x ∈ Icc a c, γ x = 0) :
    betGain n b γ c = betGain n b γ a - 2 * ((c : K) - a) := by
  have e := betGain_sub (n := n) (b := b) γ ha hac hc
  rw [sum_Ico_const (fun x hx => h x (Ico_subset_Icc_self hx)) hac,
    sum_Ioc_const (fun x hx => h x (Ioc_subset_Icc_self hx)) hac] at e
  linarith

/-- On a block of cards where `γ = 1`, `Δ` rises by `2b` per card. -/
lemma betGain_block_one (γ : ℕ → K) {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ n)
    (h : ∀ x ∈ Icc a c, γ x = 1) :
    betGain n b γ c = betGain n b γ a + 2 * b * ((c : K) - a) := by
  have e := betGain_sub (n := n) (b := b) γ ha hac hc
  rw [sum_Ico_const (fun x hx => h x (Ico_subset_Icc_self hx)) hac,
    sum_Ioc_const (fun x hx => h x (Ioc_subset_Icc_self hx)) hac] at e
  linarith

end gains

section equilibrium

variable {n : ℕ} {b : K} {β γ : ℕ → K}

/-- Lemma 2, in the form used below: if `S` is pure and (E1), (E2) hold, no betting card lies
strictly between two checking cards. -/
lemma no_gap (hb : 0 < b) (hβ : IsPure n β) (hγ : IsStrategy n γ) (h1 : E1 n b β γ)
    (h2 : E2 n b β γ) {a c e : ℕ} (ha : 1 ≤ a) (hac : a < c) (hce : c < e) (he : e ≤ n)
    (hβa : β a = 0) (hβc : β c = 1) (hβe : β e = 0) : False := by
  have mem : ∀ {x}, 1 ≤ x → x ≤ n → x ∈ Icc 1 n := fun h h' => mem_Icc.2 ⟨h, h'⟩
  have Dc := (h1 c (mem (by omega) (by omega))).1 hβc
  by_cases hz : 0 < callGain n b β c
  · -- `z > 0` on `[a, c]`, so `γ = 0` there and `Δ(a) = Δ(c) + 2(c - a) > 0`.
    have hγ0 : ∀ x ∈ Icc a c, γ x = 0 := fun x hx => by
      rw [mem_Icc] at hx
      exact (h2 x (mem (by omega) (by omega))).1
        (lt_of_lt_of_le hz (callGain_anti hb hβ (by omega) hx.2 (by omega)))
    have Da := (h1 a (mem ha (by omega))).2 hβa
    have := betGain_block_zero (n := n) (b := b) γ ha hac.le (by omega) hγ0
    have : (a : K) < c := by exact_mod_cast hac
    linarith
  · -- `z(c+1) ≤ z(c) - (b+2) < 0`, so `γ = 1` on `[c+1, e]` and `Δ(e) ≥ Δ(c+1) > 0`.
    push Not at hz
    have hs := callGain_succ (n := n) (b := b) β (d := c) (by omega) (by omega)
    have hb1 : 0 ≤ β (c + 1) := by
      rcases hβ (c + 1) (mem (by omega) (by omega)) with h | h <;> simp [h]
    have hz1 : callGain n b β (c + 1) < 0 := by rw [hs, hβc]; nlinarith
    have hγ1 : ∀ x ∈ Icc (c + 1) e, γ x = 1 := fun x hx => by
      rw [mem_Icc] at hx
      exact (h2 x (mem (by omega) (by omega))).2
        (lt_of_le_of_lt (callGain_anti hb hβ (by omega) hx.1 (by omega)) hz1)
    have hγc : 0 ≤ γ c := (hγ c (mem (by omega) (by omega))).1
    have step := betGain_succ (n := n) (b := b) γ (c := c) (by omega) (by omega)
    rw [hγ1 (c + 1) (mem_Icc.2 ⟨le_rfl, by omega⟩)] at step
    have blk := betGain_block_one (n := n) (b := b) γ (a := c + 1) (by omega) (by omega)
      (by omega) hγ1
    have De := (h1 e (mem (by omega) he)).2 hβe
    have : ((c + 1 : ℕ) : K) ≤ e := by exact_mod_cast hce
    nlinarith

end equilibrium

section block

/-- The two-block strategy `{1, …, p} ∪ {n - t + 1, …, n}`. -/
def block (n p t : ℕ) (x : ℕ) : K := if x ≤ p ∨ n - t < x then 1 else 0

variable {n p t : ℕ}

lemma block_isPure : IsPure n (block (K := K) n p t) := by
  intro x _; unfold block; split_ifs <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lo_block_low {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ p + 1) :
    lo (block n p t) d = (d : K) - 1 := by
  unfold lo
  rw [sum_congr rfl fun x hx => (show (block n p t x : K) = 1 by
    simp only [mem_Ico] at hx; unfold block; rw [ite_eq_left (Or.inl (by omega))]), sum_const,
    Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd]
  simp

lemma lo_block_mid {d : ℕ} (hd : p + 1 ≤ d) (hd' : d ≤ n - t + 1) :
    lo (block (K := K) n p t) d = p := by
  have e := lo_sub (f := block (K := K) n p t) (a := p + 1) (c := d) (by omega) hd
  rw [sum_Ico_const (k := 0) (fun x hx => by
    simp only [mem_Ico] at hx; unfold block; rw [ite_eq_right (by omega)]) hd,
    lo_block_low (by omega) le_rfl] at e
  push_cast at e; linarith

lemma hi_block_mid (hpt : p + t ≤ n) {d : ℕ} (hd : p ≤ d) (hd' : d ≤ n - t) :
    hi n (block (K := K) n p t) d = t := by
  have e := hi_sub (n := n) (f := block (K := K) n p t) (a := d) (c := n - t) hd' (by omega)
  rw [sum_Ioc_const (k := 0) (fun x hx => by
    simp only [mem_Ioc] at hx; unfold block
    rw [ite_eq_right (by omega)]) hd'] at e
  have e2 : hi n (block (K := K) n p t) (n - t) = t := by
    unfold hi
    rw [sum_congr rfl fun x hx => (show (block n p t x : K) = 1 by
      simp only [mem_Ioc] at hx; unfold block; rw [ite_eq_left (Or.inr (by omega))]), sum_const,
      Nat.card_Ioc, nsmul_eq_mul, Nat.sub_sub_self (show t ≤ n by omega), mul_one]
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hi_block_high {d : ℕ} (hd : n - t ≤ d) (hd' : d ≤ n) :
    hi n (block n p t) d = (n : K) - d := by
  unfold hi
  rw [sum_congr rfl fun x hx => (show (block n p t x : K) = 1 by
    simp only [mem_Ioc] at hx; unfold block; rw [ite_eq_left (Or.inr (by omega))]), sum_const,
    Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hd']
  simp

variable {b : K}

/-- `z = bt - (b+2)p` on the middle block `{p+1, …, n-t}`. -/
lemma callGain_block_mid (hpt : p + t ≤ n) {d : ℕ} (hd : p + 1 ≤ d) (hd' : d ≤ n - t) :
    callGain n b (block n p t) d = b * t - (b + 2) * p := by
  unfold callGain; rw [lo_block_mid hd (by omega), hi_block_mid hpt (by omega) hd']

/-- `z(p) = bt - (b+2)(p-1)`. -/
lemma callGain_block_p (hpt : p + t ≤ n) (hp : 1 ≤ p) :
    callGain n b (block n p t) p = b * t - (b + 2) * ((p : K) - 1) := by
  unfold callGain; rw [lo_block_low hp (by omega), hi_block_mid hpt le_rfl (by omega)]

/-- `z(n-t+1) = b(t-1) - (b+2)p`. -/
lemma callGain_block_top (hpt : p + t ≤ n) (ht : 1 ≤ t) :
    callGain n b (block n p t) (n - t + 1) = b * ((t : K) - 1) - (b + 2) * p := by
  unfold callGain
  rw [lo_block_mid (by omega) le_rfl, hi_block_high (by omega) (by omega)]
  push_cast [Nat.cast_sub (show t ≤ n by omega)]; ring

end block

end VonNeumann
