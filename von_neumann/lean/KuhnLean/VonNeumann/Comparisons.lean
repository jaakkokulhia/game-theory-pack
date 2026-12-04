import KuhnLean.VonNeumann.Defs

/-!
# Lemma 1 (comparisons) and the equilibrium conditions (E1), (E2)

`lo f c = f⁻(c) = ∑_{d<c} f d` and `hi n f c = f⁺(c) = ∑_{c<d≤n} f d`.
`betGain n b γ c = Δ(c)` is what betting rather than checking with card `c` changes the first
player's total by, against `γ`; `callGain n b β d = z(d)` is what calling rather than folding with
card `d` changes it by, against `β`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `f⁻(c) = ∑_{1 ≤ d < c} f d`. -/
def lo (f : ℕ → K) (c : ℕ) : K := ∑ d ∈ Ico 1 c, f d

/-- `f⁺(c) = ∑_{c < d ≤ n} f d`. -/
def hi (n : ℕ) (f : ℕ → K) (c : ℕ) : K := ∑ d ∈ Ioc c n, f d

/-- `Δ(c) = 2(n-c) + b γ⁻(c) - (b+2) γ⁺(c)`. -/
def betGain (n : ℕ) (b : K) (γ : ℕ → K) (c : ℕ) : K :=
  2 * ((n : K) - c) + b * lo γ c - (b + 2) * hi n γ c

/-- `z(d) = b β⁺(d) - (b+2) β⁻(d)`. -/
def callGain (n : ℕ) (b : K) (β : ℕ → K) (d : ℕ) : K :=
  b * hi n β d - (b + 2) * lo β d

/-- The showdown total, which does not depend on the strategies. -/
def showdownTotal (n : ℕ) : K :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c = d then 0 else showdown c d

/-- The first player's total when the second player never calls. -/
def foldTotal (n : ℕ) (β : ℕ → K) : K :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c = d then 0 else ((1 - β c) * showdown c d + β c)

omit [IsStrictOrderedRing K] in
lemma sum_split (n c : ℕ) (hc : c ∈ Icc 1 n) (F G : ℕ → K) :
    ∑ d ∈ Icc 1 n, (if c = d then 0 else if d < c then F d else G d)
      = ∑ d ∈ Ico 1 c, F d + ∑ d ∈ Ioc c n, G d := by
  rw [mem_Icc] at hc
  have h : ∀ d ∈ Icc 1 n, (if c = d then 0 else if d < c then F d else G d)
      = (if d < c then F d else 0) + (if c < d then G d else 0) := by
    intro d _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 2 <;> ext d <;> simp only [mem_filter, mem_Icc, mem_Ico, mem_Ioc] <;> omega

omit [IsStrictOrderedRing K] in
lemma sum_split' (n d : ℕ) (hd : d ∈ Icc 1 n) (F G : ℕ → K) :
    ∑ c ∈ Icc 1 n, (if c = d then 0 else if d < c then F c else G c)
      = ∑ c ∈ Ioc d n, F c + ∑ c ∈ Ico 1 d, G c := by
  rw [mem_Icc] at hd
  have h : ∀ c ∈ Icc 1 n, (if c = d then 0 else if d < c then F c else G c)
      = (if d < c then F c else 0) + (if c < d then G c else 0) := by
    intro c _
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 2 <;> ext c <;> simp only [mem_filter, mem_Icc, mem_Ico, mem_Ioc] <;> omega

omit [IsStrictOrderedRing K] in
/-- Lemma 1(a), summed: the first player's total is `showdownTotal n + ∑_c β(c) Δ(c)`. -/
lemma payoff_eq_betGain (n : ℕ) (b : K) (β γ : ℕ → K) :
    payoff n b β γ = showdownTotal n + ∑ c ∈ Icc 1 n, β c * betGain n b γ c := by
  unfold payoff showdownTotal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have h1 : ∀ d ∈ Icc 1 n, (if c = d then 0 else dealPayoff b c d (β c) (γ d)) =
      if c = d then 0 else if d < c then 1 + β c * b * γ d
        else (-1 + 2 * β c) - β c * (b + 2) * γ d := by
    intro d _
    unfold dealPayoff showdown
    split_ifs <;> ring
  have h2 : ∀ d ∈ Icc 1 n, (if c = d then (0 : K) else showdown c d) =
      if c = d then 0 else if d < c then (1 : K) else -1 := by
    intro d _
    unfold showdown
    split_ifs <;> rfl
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_split n c hc, sum_split n c hc]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ico, Nat.card_Ioc,
    nsmul_eq_mul]
  unfold betGain lo hi
  rw [mem_Icc] at hc
  push_cast [Nat.cast_sub hc.1, Nat.cast_sub hc.2]
  ring

omit [IsStrictOrderedRing K] in
/-- Lemma 1(b), summed: the first player's total is `foldTotal n β + ∑_d γ(d) z(d)`. -/
lemma payoff_eq_callGain (n : ℕ) (b : K) (β γ : ℕ → K) :
    payoff n b β γ = foldTotal n β + ∑ d ∈ Icc 1 n, γ d * callGain n b β d := by
  have h1 : ∀ c ∈ Icc 1 n, ∀ d ∈ Icc 1 n,
      (if c = d then 0 else dealPayoff b c d (β c) (γ d)) =
      (if c = d then 0 else ((1 - β c) * showdown c d + β c)) +
        γ d * (if c = d then 0 else if d < c then β c * b else -((b + 2) * β c)) := by
    intro c _ d _
    unfold dealPayoff showdown
    split_ifs <;> ring
  have h2 : ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
      γ d * (if c = d then 0 else if d < c then β c * b else -((b + 2) * β c)) =
      ∑ d ∈ Icc 1 n, γ d * callGain n b β d := by
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← mul_sum, sum_split' n d hd]
    unfold callGain hi lo
    rw [sum_neg_distrib, ← mul_sum, ← sum_mul]
    ring
  unfold payoff foldTotal
  rw [← h2, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun d hd => h1 c hc d hd

omit [IsStrictOrderedRing K] in
lemma payoff_sub_beta (n : ℕ) (b : K) (β β' γ : ℕ → K) :
    payoff n b β γ - payoff n b β' γ = ∑ c ∈ Icc 1 n, (β c - β' c) * betGain n b γ c := by
  rw [payoff_eq_betGain, payoff_eq_betGain, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by ring

omit [IsStrictOrderedRing K] in
lemma payoff_sub_gamma (n : ℕ) (b : K) (β γ γ' : ℕ → K) :
    payoff n b β γ' - payoff n b β γ = ∑ d ∈ Icc 1 n, (γ' d - γ d) * callGain n b β d := by
  rw [payoff_eq_callGain, payoff_eq_callGain n b β γ, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by ring

/-- (E1): `Δ ≥ 0` on `S` and `Δ ≤ 0` off `S`. -/
def E1 (n : ℕ) (b : K) (β γ : ℕ → K) : Prop :=
  ∀ c ∈ Icc 1 n, (β c = 1 → 0 ≤ betGain n b γ c) ∧ (β c = 0 → betGain n b γ c ≤ 0)

/-- (E2): `γ = 0` where `z > 0` and `γ = 1` where `z < 0`. -/
def E2 (n : ℕ) (b : K) (β γ : ℕ → K) : Prop :=
  ∀ d ∈ Icc 1 n, (0 < callGain n b β d → γ d = 0) ∧ (callGain n b β d < 0 → γ d = 1)

lemma IsPure.isStrategy {n : ℕ} {f : ℕ → K} (h : IsPure n f) : IsStrategy n f := by
  intro c hc
  rcases h c hc with h | h <;> simp [h]

/-- The one-card deviation `x ↦ 1 - f x` at `c`. -/
def flip (f : ℕ → K) (c : ℕ) : ℕ → K := fun x => if x = c then 1 - f c else f x

lemma IsPure.flip {n : ℕ} {f : ℕ → K} (h : IsPure n f) (c : ℕ) : IsPure n (flip f c) := by
  intro x hx
  unfold VonNeumann.flip
  split_ifs with hxc
  · subst hxc
    rcases h x hx with h | h <;> simp [h]
  · exact h x hx

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_flip {n c : ℕ} (hc : c ∈ Icc 1 n) (f g : ℕ → K) :
    ∑ x ∈ Icc 1 n, (f x - flip f c x) * g x = (2 * f c - 1) * g c := by
  rw [sum_eq_single c]
  · simp only [VonNeumann.flip, ↓reduceIte]; ring
  · intro x _ hx; simp [VonNeumann.flip, hx]
  · intro h; exact absurd hc h

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_flip' {n c : ℕ} (hc : c ∈ Icc 1 n) (f g : ℕ → K) :
    ∑ x ∈ Icc 1 n, (flip f c x - f x) * g x = (1 - 2 * f c) * g c := by
  rw [sum_eq_single c]
  · simp only [VonNeumann.flip, ↓reduceIte]; ring
  · intro x _ hx; simp [VonNeumann.flip, hx]
  · intro h; exact absurd hc h

/-- A pair of pure strategies is an equilibrium if and only if (E1) and (E2) hold. -/
theorem isEquilibrium_iff {n : ℕ} {b : K} {β γ : ℕ → K} (hβ : IsPure n β) (hγ : IsPure n γ) :
    IsEquilibrium n b β γ ↔ E1 n b β γ ∧ E2 n b β γ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    refine ⟨fun c hc => ?_, fun d hd => ?_⟩
    · have key := h1 _ (hβ.flip c).isStrategy
      have e := payoff_sub_beta n b β (flip β c) γ
      rw [sum_flip hc] at e
      constructor
      · intro h; rw [h] at e; linarith
      · intro h; rw [h] at e; linarith
    · have key := h2 _ (hγ.flip d).isStrategy
      have e := payoff_sub_gamma n b β γ (flip γ d)
      rw [sum_flip' hd] at e
      constructor
      · intro hz
        rcases hγ d hd with h | h
        · exact h
        · rw [h] at e; linarith
      · intro hz
        rcases hγ d hd with h | h
        · rw [h] at e; linarith
        · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨hβ.isStrategy, hγ.isStrategy, fun β' hβ' => ?_, fun γ' hγ' => ?_⟩
    · rw [← sub_nonneg, payoff_sub_beta]
      refine sum_nonneg fun c hc => ?_
      have := hβ' c hc
      rcases hβ c hc with h | h
      · rw [h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ((h1 c hc).2 h)
      · rw [h]; exact mul_nonneg (by linarith) ((h1 c hc).1 h)
    · rw [← sub_nonneg, payoff_sub_gamma]
      refine sum_nonneg fun d hd => ?_
      have := hγ' d hd
      rcases lt_trichotomy (callGain n b β d) 0 with hz | hz | hz
      · rw [(h2 d hd).2 hz]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hz.le
      · rw [hz, mul_zero]
      · rw [(h2 d hd).1 hz]; exact mul_nonneg (by linarith) hz.le

end VonNeumann
