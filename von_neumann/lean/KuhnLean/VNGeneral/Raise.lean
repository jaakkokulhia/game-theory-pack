import Mathlib

/-!
# Generalised von Neumann poker: the game with a raise on the deck `1, …, n`

Section `sec:res-raise` of "Von Neumann Poker with Arbitrary Hands, Decks, Bets and Dependence":
Theorem `thm:raise` and its proof in Section `sec:proof-dep`.

Each player antes one chip. The first player checks (showdown for the antes) or bets `B`. After a
bet the second player folds, calls (showdown for `1 + B`) or raises by a further `R`; after a raise
the first player folds, losing `1 + B`, or calls (showdown for `1 + B + R`).

The cards `1, …, n` are dealt without replacement. A card is identified with the number `k` of
lower cards, `0 ≤ k ≤ n - 1` (card `k + 1` of the paper), as in the proof of the paper. Winnings
are summed over the `n (n - 1)` ordered deals of two different cards, exactly over `ℝ`.

A pure strategy assigns to each card a plan (`Plan1` for the first player, `Plan2` for the
second); a mixed strategy assigns to each card a probability vector over the plans. A pair of pure
strategies is an equilibrium if each is a best reply to the other among all mixed strategies of
that player (`IsEquilibrium`); `isEquilibrium_iff` reduces this to a comparison card by card.
-/

namespace VNGeneral.Raise

open Finset

/-- The plans of the first player for one card. -/
inductive Plan1
  | check
  | betFold
  | betCall
  deriving DecidableEq, Fintype, Repr

/-- The plans of the second player for one card. -/
inductive Plan2
  | fold
  | call
  | raise
  deriving DecidableEq, Fintype, Repr

/-- The sign of `x - y` for two cards. -/
def sg (x y : ℕ) : ℝ := if y < x then 1 else if x < y then -1 else 0

/-- The first player's winnings with the card `x` against the card `y` (`x ≠ y`) when the first player uses
plan `p` and the second player plan `q`. -/
def pay (B R : ℝ) : Plan1 → Plan2 → ℕ → ℕ → ℝ
  | .check, _, x, y => sg x y
  | .betFold, .fold, _, _ => 1
  | .betCall, .fold, _, _ => 1
  | .betFold, .call, x, y => (1 + B) * sg x y
  | .betCall, .call, x, y => (1 + B) * sg x y
  | .betFold, .raise, _, _ => -(1 + B)
  | .betCall, .raise, x, y => (1 + B + R) * sg x y

/-- The first player's total winnings, summed over the `n (n - 1)` deals, when the players use the
mixed strategies `σ` and `τ` (probability vectors over the plans, card by card). -/
def W (n : ℕ) (B R : ℝ) (σ : ℕ → Plan1 → ℝ) (τ : ℕ → Plan2 → ℝ) : ℝ :=
  ∑ x ∈ range n, ∑ y ∈ range n,
    if x = y then 0 else ∑ p, ∑ q, σ x p * τ y q * pay B R p q x y

/-- A mixed strategy of the first player: a probability vector over the first player's plans for each card. -/
def IsMixed1 (n : ℕ) (σ : ℕ → Plan1 → ℝ) : Prop :=
  ∀ x < n, (∀ p, 0 ≤ σ x p) ∧ ∑ p, σ x p = 1

/-- A mixed strategy of the second player. -/
def IsMixed2 (n : ℕ) (τ : ℕ → Plan2 → ℝ) : Prop :=
  ∀ y < n, (∀ q, 0 ≤ τ y q) ∧ ∑ q, τ y q = 1

/-- The pure strategy `s` as a mixed strategy. -/
def pure1 (s : ℕ → Plan1) : ℕ → Plan1 → ℝ := fun x p => if s x = p then 1 else 0

/-- The pure strategy `t` as a mixed strategy. -/
def pure2 (t : ℕ → Plan2) : ℕ → Plan2 → ℝ := fun y q => if t y = q then 1 else 0

/-- The pure strategies `s` and `t` form an equilibrium: each is a best reply to the other among
all (mixed) strategies of that player. The first player maximises, the second minimises. -/
def IsEquilibrium (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (t : ℕ → Plan2) : Prop :=
  (∀ σ, IsMixed1 n σ → W n B R σ (pure2 t) ≤ W n B R (pure1 s) (pure2 t)) ∧
  (∀ τ, IsMixed2 n τ → W n B R (pure1 s) (pure2 t) ≤ W n B R (pure1 s) τ)

/-- The first player's total with the card `x` and plan `p` against the pure strategy `t`. -/
def U (n : ℕ) (B R : ℝ) (t : ℕ → Plan2) (p : Plan1) (x : ℕ) : ℝ :=
  ∑ y ∈ range n, if x = y then 0 else pay B R p (t y) x y

/-- The first player's total against the card `y` of the second player, who uses plan `q`, when
the first player uses the pure strategy `s`. -/
def V (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (q : Plan2) (y : ℕ) : ℝ :=
  ∑ x ∈ range n, if x = y then 0 else pay B R (s x) q x y

lemma pure1_mixed (n : ℕ) (s : ℕ → Plan1) : IsMixed1 n (pure1 s) := by
  intro x _
  refine ⟨fun p => by unfold pure1; split_ifs <;> norm_num, ?_⟩
  simp [pure1]

lemma pure2_mixed (n : ℕ) (t : ℕ → Plan2) : IsMixed2 n (pure2 t) := by
  intro y _
  refine ⟨fun q => by unfold pure2; split_ifs <;> norm_num, ?_⟩
  simp [pure2]

lemma W_pure2 (n : ℕ) (B R : ℝ) (σ : ℕ → Plan1 → ℝ) (t : ℕ → Plan2) :
    W n B R σ (pure2 t) = ∑ x ∈ range n, ∑ p, σ x p * U n B R t p x := by
  unfold W U pure2
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with h
  · simp
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [mul_ite, ite_mul]

lemma W_pure1 (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (τ : ℕ → Plan2 → ℝ) :
    W n B R (pure1 s) τ = ∑ y ∈ range n, ∑ q, τ y q * V n B R s q y := by
  have key : ∀ x y, (if x = y then (0:ℝ) else ∑ p, ∑ q, pure1 s x p * τ y q * pay B R p q x y) =
      ∑ q, τ y q * (if x = y then 0 else pay B R (s x) q x y) := by
    intro x y
    split_ifs with h
    · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp [pure1, ite_mul]
  unfold W V
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma W_pure_U (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (t : ℕ → Plan2) :
    W n B R (pure1 s) (pure2 t) = ∑ x ∈ range n, U n B R t (s x) x := by
  rw [W_pure2]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [pure1]

lemma W_pure_V (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (t : ℕ → Plan2) :
    W n B R (pure1 s) (pure2 t) = ∑ y ∈ range n, V n B R s (t y) y := by
  rw [W_pure1]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp [pure2]

/-- **Reduction to cards.** Pure strategies form an equilibrium if and only if, card by card,
the plan of each player is at least as good as each of that player's other plans. -/
theorem isEquilibrium_iff (n : ℕ) (B R : ℝ) (s : ℕ → Plan1) (t : ℕ → Plan2) :
    IsEquilibrium n B R s t ↔
      (∀ x < n, ∀ p, U n B R t p x ≤ U n B R t (s x) x) ∧
      (∀ y < n, ∀ q, V n B R s (t y) y ≤ V n B R s q y) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx p => ?_, fun y hy q => ?_⟩
    · have := h1 (pure1 (Function.update s x p)) (pure1_mixed _ _)
      rw [W_pure_U, W_pure_U] at this
      have hx' : x ∈ range n := mem_range.2 hx
      rw [← Finset.add_sum_erase _ _ hx', ← Finset.add_sum_erase _ _ hx'] at this
      have he : ∑ z ∈ (range n).erase x, U n B R t (Function.update s x p z) z =
          ∑ z ∈ (range n).erase x, U n B R t (s z) z := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      rw [he] at this
      simpa using this
    · have := h2 (pure2 (Function.update t y q)) (pure2_mixed _ _)
      rw [W_pure_V, W_pure_V] at this
      have hy' : y ∈ range n := mem_range.2 hy
      rw [← Finset.add_sum_erase _ _ hy', ← Finset.add_sum_erase _ _ hy'] at this
      have he : ∑ z ∈ (range n).erase y, V n B R s (Function.update t y q z) z =
          ∑ z ∈ (range n).erase y, V n B R s (t z) z := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      rw [he] at this
      simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun σ hσ => ?_, fun τ hτ => ?_⟩
    · rw [W_pure2, W_pure_U]
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hx' := mem_range.1 hx
      calc ∑ p, σ x p * U n B R t p x ≤ ∑ p, σ x p * U n B R t (s x) x :=
            Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (h1 x hx' p) ((hσ x hx').1 p))
        _ = U n B R t (s x) x := by rw [← Finset.sum_mul, (hσ x hx').2, one_mul]
    · rw [W_pure_V, W_pure1]
      refine Finset.sum_le_sum (fun y hy => ?_)
      have hy' := mem_range.1 hy
      calc V n B R s (t y) y = ∑ q, τ y q * V n B R s (t y) y := by
            rw [← Finset.sum_mul, (hτ y hy').2, one_mul]
        _ ≤ ∑ q, τ y q * V n B R s q y :=
            Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (h2 y hy' q) ((hτ y hy').1 q))

/-! ## Counting over blocks of cards -/

/-- The number of cards of the block `[lo, hi)` below `x` less the number above `x`. -/
def Cf (x lo hi : ℕ) : ℝ :=
  if x < lo then -((hi : ℝ) - lo) else if hi ≤ x then (hi : ℝ) - lo else 2 * (x : ℝ) - lo - hi + 1

/-- The number of cards of the block `[lo, hi)` other than `x`. -/
def Nf (x lo hi : ℕ) : ℝ := if lo ≤ x ∧ x < hi then (hi : ℝ) - lo - 1 else (hi : ℝ) - lo

lemma sum_sg_Ico (x lo hi : ℕ) (h : lo ≤ hi) : ∑ y ∈ Ico lo hi, sg x y = Cf x lo hi := by
  induction hi, h using Nat.le_induction with
  | base => simp only [Ico_self, sum_empty, Cf]; split_ifs <;> first | (exfalso; omega) | ring1
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    unfold Cf sg
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring1) |
      (have hxm : x = m := by omega
       subst hxm; push_cast; ring)

lemma sum_ne_Ico (x lo hi : ℕ) (h : lo ≤ hi) :
    ∑ y ∈ Ico lo hi, (if x = y then (0 : ℝ) else 1) = Nf x lo hi := by
  induction hi, h using Nat.le_induction with
  | base => simp only [Ico_self, sum_empty, Nf]; split_ifs <;> first | (exfalso; omega) | ring1
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    unfold Nf
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring1)

/-- The constant part of `pay` (the payoff with no showdown). -/
def α (B : ℝ) : Plan1 → Plan2 → ℝ
  | .check, _ => 0
  | .betFold, .fold => 1
  | .betCall, .fold => 1
  | .betFold, .raise => -(1 + B)
  | _, _ => 0

/-- The showdown part of `pay`: the amount won by the higher card. -/
def β (B R : ℝ) : Plan1 → Plan2 → ℝ
  | .check, _ => 1
  | _, .fold => 0
  | _, .call => 1 + B
  | .betFold, .raise => 0
  | .betCall, .raise => 1 + B + R

lemma pay_ite (B R : ℝ) (p : Plan1) (q : Plan2) (x y : ℕ) :
    (if x = y then 0 else pay B R p q x y) =
      α B p q * (if x = y then 0 else 1) + β B R p q * sg x y := by
  by_cases h : x = y
  · subst h; cases p <;> cases q <;> simp [α, β, sg]
  · simp only [h, ↓reduceIte]; cases p <;> cases q <;> simp [pay, α, β]

lemma sg_symm (x y : ℕ) : sg x y = - sg y x := by
  unfold sg; split_ifs <;> first | (exfalso; omega) | norm_num

/-- A block of the second player's cards with a common plan `q`, against the card `x`. -/
lemma blockU (B R : ℝ) (t : ℕ → Plan2) (p : Plan1) (q : Plan2) (x lo hi : ℕ) (h : lo ≤ hi)
    (ht : ∀ y, lo ≤ y → y < hi → t y = q) :
    ∑ y ∈ Ico lo hi, (if x = y then 0 else pay B R p (t y) x y) =
      α B p q * Nf x lo hi + β B R p q * Cf x lo hi := by
  have : ∀ y ∈ Ico lo hi, (if x = y then 0 else pay B R p (t y) x y) =
      α B p q * (if x = y then 0 else 1) + β B R p q * sg x y := by
    intro y hy
    rw [mem_Ico] at hy
    rw [ht y hy.1 hy.2, pay_ite]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ne_Ico _ _ _ h, sum_sg_Ico _ _ _ h]

/-- A block of the first player's cards with a common plan `p`, against the card `y`. -/
lemma blockV (B R : ℝ) (s : ℕ → Plan1) (p : Plan1) (q : Plan2) (y lo hi : ℕ) (h : lo ≤ hi)
    (hs : ∀ x, lo ≤ x → x < hi → s x = p) :
    ∑ x ∈ Ico lo hi, (if x = y then 0 else pay B R (s x) q x y) =
      α B p q * Nf y lo hi - β B R p q * Cf y lo hi := by
  have : ∀ x ∈ Ico lo hi, (if x = y then 0 else pay B R (s x) q x y) =
      α B p q * (if y = x then 0 else 1) + (- β B R p q) * sg y x := by
    intro x hx
    rw [mem_Ico] at hx
    rw [hs x hx.1 hx.2, pay_ite, sg_symm x y]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ne_Ico _ _ _ h, sum_sg_Ico _ _ _ h]
  ring

/-! ## The strategies with cut points -/

/-- The first player's strategy with the cut points `a' < b' < c'`: bet and fold to a raise below
`a'` and on `[b', c')`, check on `[a', b')`, bet and call a raise from `c'` on. -/
def s1 (a' b' c' : ℕ) (k : ℕ) : Plan1 :=
  if k < a' then .betFold else if k < b' then .check else if k < c' then .betFold else .betCall

/-- The second player's strategy with the cut points `d' < e' < f'`: fold below `d'`, raise on
`[d', e')` and from `f'` on, call on `[e', f')`. -/
def s2 (d' e' f' : ℕ) (k : ℕ) : Plan2 :=
  if k < d' then .fold else if k < e' then .raise else if k < f' then .call else .raise

lemma U_s2 (n : ℕ) (B R : ℝ) (d' e' f' : ℕ) (h1 : d' ≤ e') (h2 : e' ≤ f') (h3 : f' ≤ n)
    (p : Plan1) (x : ℕ) :
    U n B R (s2 d' e' f') p x =
      (α B p .fold * Nf x 0 d' + β B R p .fold * Cf x 0 d') +
      (α B p .raise * Nf x d' e' + β B R p .raise * Cf x d' e') +
      (α B p .call * Nf x e' f' + β B R p .call * Cf x e' f') +
      (α B p .raise * Nf x f' n + β B R p .raise * Cf x f' n) := by
  unfold U
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le d') (h1.trans (h2.trans h3)),
    ← Finset.sum_Ico_consecutive _ h1 (h2.trans h3), ← Finset.sum_Ico_consecutive _ h2 h3]
  rw [blockU B R _ p .fold x 0 d' (Nat.zero_le _) (fun y _ hy => by simp [s2, hy]),
    blockU B R _ p .raise x d' e' h1 (fun y hy1 hy2 => by
      simp [s2, hy2, show ¬ y < d' by omega]),
    blockU B R _ p .call x e' f' h2 (fun y hy1 hy2 => by
      simp [s2, hy2, show ¬ y < d' by omega, show ¬ y < e' by omega]),
    blockU B R _ p .raise x f' n h3 (fun y hy1 hy2 => by
      simp [s2, show ¬ y < d' by omega, show ¬ y < e' by omega, show ¬ y < f' by omega])]
  ring

lemma V_s1 (n : ℕ) (B R : ℝ) (a' b' c' : ℕ) (h1 : a' ≤ b') (h2 : b' ≤ c') (h3 : c' ≤ n)
    (q : Plan2) (y : ℕ) :
    V n B R (s1 a' b' c') q y =
      (α B .betFold q * Nf y 0 a' - β B R .betFold q * Cf y 0 a') +
      (α B .check q * Nf y a' b' - β B R .check q * Cf y a' b') +
      (α B .betFold q * Nf y b' c' - β B R .betFold q * Cf y b' c') +
      (α B .betCall q * Nf y c' n - β B R .betCall q * Cf y c' n) := by
  unfold V
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a') (h1.trans (h2.trans h3)),
    ← Finset.sum_Ico_consecutive _ h1 (h2.trans h3), ← Finset.sum_Ico_consecutive _ h2 h3]
  rw [blockV B R _ .betFold q y 0 a' (Nat.zero_le _) (fun x _ hx => by simp [s1, hx]),
    blockV B R _ .check q y a' b' h1 (fun x hx1 hx2 => by
      simp [s1, hx2, show ¬ x < a' by omega]),
    blockV B R _ .betFold q y b' c' h2 (fun x hx1 hx2 => by
      simp [s1, hx2, show ¬ x < a' by omega, show ¬ x < b' by omega]),
    blockV B R _ .betCall q y c' n h3 (fun x hx1 hx2 => by
      simp [s1, show ¬ x < a' by omega, show ¬ x < b' by omega, show ¬ x < c' by omega])]
  ring

/-! ## The totals of each plan, region by region (the counting of the paper) -/

/-- The order of the cut points assumed in Theorem `thm:raise`. -/
def Ordered (n a' b' c' d' e' f' : ℕ) : Prop :=
  a' < d' ∧ d' < e' ∧ e' < b' ∧ b' < c' ∧ c' < f' ∧ f' < n

section Regions

variable {n a' b' c' d' e' f' : ℕ} (B R : ℝ)

lemma itp {c : Prop} [Decidable c] {a b : ℝ} (h : c) : (if c then a else b) = a := by simp [h]
lemma itn {c : Prop} [Decidable c] {a b : ℝ} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-- `P = 2 + 2B + R`, the pot after a bet and a raise. -/
def P {K : Type*} [Field K] (B R : K) : K := 2 + 2 * B + R

/-- Checking with the card `x` wins `2x - n + 1` against any strategy. -/
lemma U_check (t : ℕ → Plan2) (x : ℕ) (hx : x < n) :
    U n B R t .check x = 2 * (x : ℝ) - n + 1 := by
  unfold U
  have : ∀ y ∈ range n, (if x = y then 0 else pay B R .check (t y) x y) = sg x y := by
    intro y _
    rw [pay_ite]; simp [α, β]
  rw [Finset.sum_congr rfl this, range_eq_Ico, sum_sg_Ico _ _ _ (Nat.zero_le n)]
  simp (disch := omega) only [Cf, itn]
  push_cast; ring

macro "region" : tactic =>
  `(tactic| (simp (disch := omega) only [Cf, Nf, α, β, itp, itn]; push_cast; ring1))

/-- The first player, cards `k < d'`. -/
lemma U_r1 (h : Ordered n a' b' c' d' e' f') (x : ℕ) (hx : x < d') :
    U n B R (s2 d' e' f') .betFold x - U n B R (s2 d' e' f') .check x =
        (2 + B) * d' - B * n - 2 - 2 * x ∧
    U n B R (s2 d' e' f') .betFold x - U n B R (s2 d' e' f') .betCall x =
        R * (((e' : ℝ) - d') + (n - f')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [U_check B R _ x (by omega), U_s2 n B R d' e' f' (by omega) (by omega) (by omega),
    U_s2 n B R d' e' f' (by omega) (by omega) (by omega)]
  constructor <;> region

/-- The first player, cards `d' ≤ k < e'`. -/
lemma U_r2 (h : Ordered n a' b' c' d' e' f') (x : ℕ) (hx1 : d' ≤ x) (hx2 : x < e') :
    U n B R (s2 d' e' f') .check x - U n B R (s2 d' e' f') .betFold x =
        2 * x + B * (n - 1) - (2 + B) * d' ∧
    U n B R (s2 d' e' f') .check x - U n B R (s2 d' e' f') .betCall x =
        B * ((n : ℝ) - d') + R * (((e' : ℝ) - d') + (n - f')) - (B + R) * (2 * ((x : ℝ) - d') + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [U_check B R _ x (by omega), U_s2 n B R d' e' f' (by omega) (by omega) (by omega),
    U_s2 n B R d' e' f' (by omega) (by omega) (by omega)]
  constructor <;> region

/-- The first player, cards `e' ≤ k < f'`. -/
lemma U_r3 (h : Ordered n a' b' c' d' e' f') (x : ℕ) (hx1 : e' ≤ x) (hx2 : x < f') :
    U n B R (s2 d' e' f') .betFold x - U n B R (s2 d' e' f') .check x =
        2 * B * x - B * (n - 1) - B * d' - 2 * (1 + B) * ((e' : ℝ) - d') ∧
    U n B R (s2 d' e' f') .betCall x - U n B R (s2 d' e' f') .betFold x =
        P B R * ((e' : ℝ) - d') - R * ((n : ℝ) - f') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [U_check B R _ x (by omega), U_s2 n B R d' e' f' (by omega) (by omega) (by omega),
    U_s2 n B R d' e' f' (by omega) (by omega) (by omega)]
  unfold P
  constructor <;> region

/-- The first player, cards `k ≥ f'`. -/
lemma U_r4 (h : Ordered n a' b' c' d' e' f') (x : ℕ) (hx1 : f' ≤ x) (hx2 : x < n) :
    U n B R (s2 d' e' f') .betCall x - U n B R (s2 d' e' f') .check x =
        B * ((n : ℝ) - d') + R * ((e' : ℝ) - d') - (2 * B + R) * ((n : ℝ) - f') +
          (B + R) * (2 * ((x : ℝ) - f') + 1) ∧
    U n B R (s2 d' e' f') .betCall x - U n B R (s2 d' e' f') .betFold x =
        P B R * ((e' : ℝ) - d') - R * ((n : ℝ) - f') + (1 + B + R) * (2 * ((x : ℝ) - f') + 1) -
          (1 + B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [U_check B R _ x (by omega), U_s2 n B R d' e' f' (by omega) (by omega) (by omega),
    U_s2 n B R d' e' f' (by omega) (by omega) (by omega)]
  unfold P
  constructor <;> region

/-- The second player, cards `k < a'`. -/
lemma V_r1 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy : y < a') :
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .fold y =
        B * ((a' : ℝ) + (n - b') - 1) - 2 * (1 + B) * y ∧
    V n B R (s1 a' b' c') .raise y - V n B R (s1 a' b' c') .fold y =
        (B + R) * ((n : ℝ) - c') - (2 + B) * ((a' : ℝ) + (c' - b')) + 2 + B := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  constructor <;> region

/-- The second player, cards `a' ≤ k < b'`. -/
lemma V_r2 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : a' ≤ y) (hy2 : y < b') :
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .fold y =
        B * ((n : ℝ) - b') - (2 + B) * a' ∧
    V n B R (s1 a' b' c') .raise y - V n B R (s1 a' b' c') .fold y =
        (B + R) * ((n : ℝ) - c') - (2 + B) * ((a' : ℝ) + (c' - b')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  constructor <;> region

/-- The second player, cards `b' ≤ k < c'`. -/
lemma V_r3 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : b' ≤ y) (hy2 : y < c') :
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .fold y =
        B * ((n : ℝ) - b') - (2 + B) * a' - B - 2 * (1 + B) * ((y : ℝ) - b') ∧
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .raise y =
        2 * (1 + B) * (((c' : ℝ) - b') - 1 - (y - b')) - R * ((n : ℝ) - c') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  constructor <;> region

/-- The second player, cards `k ≥ c'`. -/
lemma V_r4 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : c' ≤ y) (hy2 : y < n) :
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .fold y =
        B * ((n : ℝ) - c') - (2 + B) * ((a' : ℝ) + (c' - b')) - B - 2 * (1 + B) * ((y : ℝ) - c') ∧
    V n B R (s1 a' b' c') .call y - V n B R (s1 a' b' c') .raise y =
        -R * (((n : ℝ) - c') - 1 - 2 * ((y : ℝ) - c')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  constructor <;> region

end Regions

/-! ## Theorem `thm:raise` -/

/-- The three equations `eq:raise-eq`. -/
def RaiseEqs (n a' b' c' d' e' f' : ℕ) (B R : ℝ) : Prop :=
  (2 + B) * (a' : ℝ) = B * ((n : ℝ) - b') ∧
  2 * (1 + B) * ((c' : ℝ) - b') = R * ((n : ℝ) - c') ∧
  P B R * ((e' : ℝ) - d') = R * ((n : ℝ) - f')

/-- The three inequalities `eq:raise-in`. -/
def RaiseIneqs (n a' b' c' d' e' f' : ℕ) (B : ℝ) : Prop :=
  |2 * (f' : ℝ) - c' - n| ≤ 1 ∧
  (0 ≤ (2 + B) * (d' : ℝ) - B * n - 2 * a' ∧ (2 + B) * (d' : ℝ) - B * n - 2 * a' ≤ 2) ∧
  |B * (2 * (b' : ℝ) - n - d') - 2 * (1 + B) * ((e' : ℝ) - d')| ≤ B

section Theorem

variable {n a' b' c' d' e' f' : ℕ} {B R : ℝ}

lemma cast_pred {m : ℕ} (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
  rw [Nat.cast_sub hm, Nat.cast_one]

macro "plan" : tactic => `(tactic| (simp only [s1, s2]; split_ifs <;> (first | rfl | (exfalso; omega))))

/-- The conditions are necessary. -/
lemma raise_necessary (hB : 0 < B) (hR : 0 < R) (h : Ordered n a' b' c' d' e' f')
    (hU : ∀ x < n, ∀ p, U n B R (s2 d' e' f') p x ≤ U n B R (s2 d' e' f') (s1 a' b' c' x) x)
    (hV : ∀ y < n, ∀ q, V n B R (s1 a' b' c') (s2 d' e' f' y) y ≤ V n B R (s1 a' b' c') q y) :
    RaiseEqs n a' b' c' d' e' f' B R ∧ RaiseIneqs n a' b' c' d' e' f' B := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
  -- the second player, cards `d' - 1`, `d'`, `e'` (folds, raises, calls)
  have v1 := hV (d' - 1) (by omega)
  have v2 := hV d' (by omega)
  have v3 := hV e' (by omega)
  rw [show s2 d' e' f' (d' - 1) = .fold by plan] at v1
  rw [show s2 d' e' f' d' = .raise by plan] at v2
  rw [show s2 d' e' f' e' = .call by plan] at v3
  obtain ⟨r1, r1'⟩ := V_r2 B R h (d' - 1) (by omega) (by omega)
  obtain ⟨r2, r2'⟩ := V_r2 B R h d' (by omega) (by omega)
  obtain ⟨r3, r3'⟩ := V_r2 B R h e' (by omega) (by omega)
  have v1c := v1 .call
  have v1r := v1 .raise
  have v2f := v2 .fold
  have v3f := v3 .fold
  have eq1 : (2 + B) * (a' : ℝ) = B * ((n : ℝ) - b') := by linarith
  have eq2 : 2 * (1 + B) * ((c' : ℝ) - b') = R * ((n : ℝ) - c') := by linarith
  -- the second player, cards `f' - 1` and `f'` (calls, raises)
  have v4 := hV (f' - 1) (by omega) .raise
  have v5 := hV f' (by omega) .call
  rw [show s2 d' e' f' (f' - 1) = .call by plan] at v4
  rw [show s2 d' e' f' f' = .raise by plan] at v5
  obtain ⟨-, r4⟩ := V_r4 B R h (f' - 1) (by omega) (by omega)
  obtain ⟨-, r5⟩ := V_r4 B R h f' (by omega) (by omega)
  rw [cast_pred (by omega)] at r4
  have i1a : 0 ≤ ((n : ℝ) - c') - 1 - 2 * (((f' : ℝ) - 1) - c') := by nlinarith
  have i1b : ((n : ℝ) - c') - 1 - 2 * ((f' : ℝ) - c') ≤ 0 := by nlinarith
  -- the first player, cards `b'` and `c'` (bets and folds, bets and calls)
  have u1 := hU b' (by omega) .betCall
  have u2 := hU c' (by omega) .betFold
  rw [show s1 a' b' c' b' = .betFold by plan] at u1
  rw [show s1 a' b' c' c' = .betCall by plan] at u2
  obtain ⟨-, w1⟩ := U_r3 B R h b' (by omega) (by omega)
  obtain ⟨-, w2⟩ := U_r3 B R h c' (by omega) (by omega)
  have eq3 : P B R * ((e' : ℝ) - d') = R * ((n : ℝ) - f') := by linarith
  -- the first player, cards `a' - 1` and `a'` (bets and folds, checks)
  have hb' : (b' : ℝ) < n := by exact_mod_cast h6.trans' (h4.trans h5)
  have ha0 : 0 < a' := by
    have : (0 : ℝ) < a' := by nlinarith
    exact_mod_cast this
  have u3 := hU (a' - 1) (by omega) .check
  have u4 := hU a' (by omega) .betFold
  rw [show s1 a' b' c' (a' - 1) = .betFold by plan] at u3
  rw [show s1 a' b' c' a' = .check by plan] at u4
  obtain ⟨w3, -⟩ := U_r1 B R h (a' - 1) (by omega)
  obtain ⟨w4, -⟩ := U_r1 B R h a' (by omega)
  rw [cast_pred (by omega)] at w3
  -- the first player, cards `b' - 1` and `b'` (checks, bets and folds)
  have u5 := hU (b' - 1) (by omega) .betFold
  have u6 := hU b' (by omega) .check
  rw [show s1 a' b' c' (b' - 1) = .check by plan] at u5
  rw [show s1 a' b' c' b' = .betFold by plan] at u6
  obtain ⟨w5, -⟩ := U_r3 B R h (b' - 1) (by omega) (by omega)
  obtain ⟨w6, -⟩ := U_r3 B R h b' (by omega) (by omega)
  rw [cast_pred (by omega)] at w5
  refine ⟨⟨eq1, eq2, eq3⟩, ?_, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

lemma cl {x y : ℕ} (h : x < y) : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
lemma cle {x y : ℕ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h

/-- The conditions are sufficient. -/
lemma raise_sufficient (hB : 0 < B) (hR : 0 < R) (h : Ordered n a' b' c' d' e' f')
    (he : RaiseEqs n a' b' c' d' e' f' B R) (hi : RaiseIneqs n a' b' c' d' e' f' B) :
    (∀ x < n, ∀ p, U n B R (s2 d' e' f') p x ≤ U n B R (s2 d' e' f') (s1 a' b' c' x) x) ∧
    (∀ y < n, ∀ q, V n B R (s1 a' b' c') (s2 d' e' f' y) y ≤ V n B R (s1 a' b' c') q y) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
  obtain ⟨eq1, eq2, eq3⟩ := he
  obtain ⟨i1, ⟨i2a, i2b⟩, i3⟩ := hi
  rw [abs_le] at i1 i3
  obtain ⟨i1a, i1b⟩ := i1
  obtain ⟨i3a, i3b⟩ := i3
  have c1 := cl h1
  have c2 := cl h2
  have c3 := cl h3
  have c4 := cl h4
  have c5 := cl h5
  have c6 := cl h6
  unfold P at eq3
  refine ⟨fun x hx p => ?_, fun y hy q => ?_⟩
  · have cx := cl hx
    rcases Nat.lt_or_ge x d' with hx1 | hx1
    · obtain ⟨w1, w2⟩ := U_r1 B R h x hx1
      have hw2 : 0 < R * (((e' : ℝ) - d') + (n - f')) := mul_pos hR (by linarith)
      rcases Nat.lt_or_ge x a' with hx2 | hx2
      · rw [show s1 a' b' c' x = .betFold by plan]
        have := cl hx2
        cases p <;> linarith
      · rw [show s1 a' b' c' x = .check by plan]
        have := cle hx2
        cases p <;> linarith
    rcases Nat.lt_or_ge x e' with hx2 | hx2
    · obtain ⟨w1, w2⟩ := U_r2 B R h x hx1 hx2
      rw [show s1 a' b' c' x = .check by plan]
      have := cle hx1
      have := cl hx2
      have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ n - 1 - d' by linarith)
      have k2 := mul_nonneg hB.le (show (0 : ℝ) ≤ e' - 1 - x by linarith)
      have k3 := mul_nonneg hR.le (show (0 : ℝ) ≤ e' - 1 - x by linarith)
      have k4 := mul_nonneg hB.le (show (0 : ℝ) ≤ n - d' by linarith)
      cases p <;> linarith
    rcases Nat.lt_or_ge x f' with hx3 | hx3
    · obtain ⟨w1, w2⟩ := U_r3 B R h x hx2 hx3
      unfold P at w2
      have := cle hx2
      have := cl hx3
      rcases Nat.lt_or_ge x b' with hx4 | hx4
      · rw [show s1 a' b' c' x = .check by plan]
        have := cl hx4
        have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ b' - 1 - x by linarith)
        cases p <;> linarith
      · have := cle hx4
        have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ x - b' by linarith)
        rcases Nat.lt_or_ge x c' with hx5 | hx5
        · rw [show s1 a' b' c' x = .betFold by plan]
          cases p <;> linarith
        · rw [show s1 a' b' c' x = .betCall by plan]
          cases p <;> linarith
    · obtain ⟨w1, w2⟩ := U_r4 B R h x hx3 hx
      unfold P at w2
      rw [show s1 a' b' c' x = .betCall by plan]
      have := cle hx3
      have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ x - f' by linarith)
      have k2 := mul_nonneg hR.le (show (0 : ℝ) ≤ x - f' by linarith)
      have k3 := mul_nonneg hB.le (show (0 : ℝ) ≤ f' - 1 - b' by linarith)
      cases p <;> linarith
  · have cy := cl hy
    rcases Nat.lt_or_ge y a' with hy1 | hy1
    · obtain ⟨z1, z2⟩ := V_r1 B R h y hy1
      rw [show s2 d' e' f' y = .fold by plan]
      have := cl hy1
      have k1 := mul_nonneg (show (0 : ℝ) ≤ 1 + B by linarith) (show (0 : ℝ) ≤ a' - 1 - y by linarith)
      cases q <;> linarith
    rcases Nat.lt_or_ge y b' with hy2 | hy2
    · obtain ⟨z1, z2⟩ := V_r2 B R h y hy1 hy2
      cases s2 d' e' f' y <;> cases q <;> linarith
    rcases Nat.lt_or_ge y c' with hy3 | hy3
    · obtain ⟨z1, z2⟩ := V_r3 B R h y hy2 hy3
      rw [show s2 d' e' f' y = .call by plan]
      have := cle hy2
      have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ y - b' by linarith)
      cases q <;> linarith
    · obtain ⟨z1, z2⟩ := V_r4 B R h y hy3 hy
      have := cle hy3
      have k1 := mul_nonneg hB.le (show (0 : ℝ) ≤ y - c' by linarith)
      have k2 := mul_nonneg hR.le (show (0 : ℝ) ≤ y - c' by linarith)
      have k3 := mul_nonneg hB.le (show (0 : ℝ) ≤ c' - b' by linarith)
      rcases Nat.lt_or_ge y f' with hy4 | hy4
      · rw [show s2 d' e' f' y = .call by plan]
        have := cl hy4
        have k4 := mul_nonneg hR.le (show (0 : ℝ) ≤ ((n : ℝ) - c') - 1 - 2 * ((y : ℝ) - c') by linarith)
        cases q <;> linarith
      · rw [show s2 d' e' f' y = .raise by plan]
        have := cle hy4
        have k4 := mul_nonneg hR.le (show (0 : ℝ) ≤ -(((n : ℝ) - c') - 1 - 2 * ((y : ℝ) - c')) by linarith)
        cases q <;> linarith

/-- **Theorem `thm:raise`** (the equivalence). Let `B, R > 0`, `n ≥ 2` and
`0 ≤ a' < d' < e' < b' < c' < f' < n`. The strategies with these cut points form an equilibrium
if and only if the three equations `eq:raise-eq` and the three inequalities `eq:raise-in` hold. -/
theorem thm_raise (hB : 0 < B) (hR : 0 < R) (_hn : 2 ≤ n) (h : Ordered n a' b' c' d' e' f') :
    IsEquilibrium n B R (s1 a' b' c') (s2 d' e' f') ↔
      RaiseEqs n a' b' c' d' e' f' B R ∧ RaiseIneqs n a' b' c' d' e' f' B := by
  rw [isEquilibrium_iff]
  constructor
  · rintro ⟨hU, hV⟩
    exact raise_necessary hB hR h hU hV
  · rintro ⟨he, hi⟩
    exact raise_sufficient hB hR h he hi

end Theorem

/-! ## The total of Theorem `thm:raise` -/

/-- `Θ = B(4+B)P² + (1+B)(2+B)²R`. -/
def Θ {K : Type*} [Field K] (B R : K) : K := B * (4 + B) * P B R ^ 2 + (1 + B) * (2 + B) ^ 2 * R

/-- The cut points `a, …, f` of the continuous solution of Ferguson, Ferguson and Gawargy, as
displayed in the paper; the value of the continuous game is `ffgA`. -/
def ffgA {K : Type*} [Field K] (B R : K) : K := B ^ 2 * P B R ^ 2 / ((1 + B) * Θ B R)
def ffgB {K : Type*} [Field K] (B R : K) : K := 1 - (2 + B) / B * ffgA B R
def ffgC {K : Type*} [Field K] (B R : K) : K := 1 - 2 * B * (2 + B) * P B R / Θ B R
def ffgD {K : Type*} [Field K] (B R : K) : K := (B + 2 * ffgA B R) / (2 + B)
def ffgE {K : Type*} [Field K] (B R : K) : K := B / (1 + B) - ffgA B R
def ffgF {K : Type*} [Field K] (B R : K) : K := 1 - B * (2 + B) * P B R / Θ B R

lemma sum_Ico_lin (lo hi : ℕ) (h : lo ≤ hi) (A C : ℝ) :
    ∑ y ∈ Ico lo hi, (A + C * (y : ℝ)) =
      ((hi : ℝ) - lo) * A + C * (((hi : ℝ) - lo) * ((lo : ℝ) + hi - 1) / 2) := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    push_cast; ring

section Total

variable {n a' b' c' d' e' f' : ℕ} (B R : ℝ)

lemma Vt_r1 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy : y < a') :
    V n B R (s1 a' b' c') (s2 d' e' f' y) y = ((n : ℝ) - 1) + 0 * (y : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [show s2 d' e' f' y = .fold by plan, V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  region

lemma Vt_r2 (h : Ordered n a' b' c' d' e' f') (he : RaiseEqs n a' b' c' d' e' f' B R) (y : ℕ)
    (hy1 : a' ≤ y) (hy2 : y < b') :
    V n B R (s1 a' b' c') (s2 d' e' f' y) y = (2 * (a' : ℝ) + n - 1) + (-2) * (y : ℝ) := by
  obtain ⟨z1, z2⟩ := V_r2 B R h y hy1 hy2
  obtain ⟨eq1, eq2, -⟩ := he
  have hf : V n B R (s1 a' b' c') .fold y = (2 * (a' : ℝ) + n - 1) + (-2) * (y : ℝ) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
    region
  cases s2 d' e' f' y <;> linarith

lemma Vt_r3 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : b' ≤ y) (hy2 : y < c') :
    V n B R (s1 a' b' c') (s2 d' e' f' y) y =
      (-(1 + B) * ((a' : ℝ) - b' + 1 - n) - ((b' : ℝ) - a')) + (-2 * (1 + B)) * (y : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [show s2 d' e' f' y = .call by plan, V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  region

lemma Vt_r4 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : c' ≤ y) (hy2 : y < f') :
    V n B R (s1 a' b' c') (s2 d' e' f' y) y =
      (-(1 + B) * ((a' : ℝ) - b' + 1 - n) - ((b' : ℝ) - a')) + (-2 * (1 + B)) * (y : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [show s2 d' e' f' y = .call by plan, V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  region

lemma Vt_r5 (h : Ordered n a' b' c' d' e' f') (y : ℕ) (hy1 : f' ≤ y) (hy2 : y < n) :
    V n B R (s1 a' b' c') (s2 d' e' f' y) y =
      (-(1 + B) * ((a' : ℝ) + c' - b') - (1 + B + R) * (1 - (c' : ℝ) - n) - ((b' : ℝ) - a')) +
        (-2 * (1 + B + R)) * (y : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [show s2 d' e' f' y = .raise by plan, V_s1 n B R a' b' c' (by omega) (by omega) (by omega)]
  region

/-- The total as a polynomial in the cut points (before the equations are used to eliminate
`b'` and `c'`): the expression `2αb' - Bα(τ+κ) - α² - α - Rv(κ-v)` of the paper. -/
lemma total_poly (h : Ordered n a' b' c' d' e' f') (he : RaiseEqs n a' b' c' d' e' f' B R) :
    W n B R (pure1 (s1 a' b' c')) (pure2 (s2 d' e' f')) =
      2 * (a' : ℝ) * b' - B * a' * ((n : ℝ) - b') - (a' : ℝ) ^ 2 - a' -
        R * ((n : ℝ) - f') * (((f' : ℝ) - c')) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
  rw [W_pure_V, range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a') (by omega : a' ≤ n),
    ← Finset.sum_Ico_consecutive _ (by omega : a' ≤ b') (by omega : b' ≤ n),
    ← Finset.sum_Ico_consecutive _ (by omega : b' ≤ c') (by omega : c' ≤ n),
    ← Finset.sum_Ico_consecutive _ (by omega : c' ≤ f') (by omega : f' ≤ n)]
  rw [Finset.sum_congr rfl (fun y hy => Vt_r1 B R h y (mem_Ico.1 hy).2),
    Finset.sum_congr rfl (fun y hy => Vt_r2 B R h he y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2),
    Finset.sum_congr rfl (fun y hy => Vt_r3 B R h y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2),
    Finset.sum_congr rfl (fun y hy => Vt_r4 B R h y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2),
    Finset.sum_congr rfl (fun y hy => Vt_r5 B R h y (mem_Ico.1 hy).1 (mem_Ico.1 hy).2)]
  rw [sum_Ico_lin _ _ (Nat.zero_le _), sum_Ico_lin _ _ (by omega), sum_Ico_lin _ _ (by omega),
    sum_Ico_lin _ _ (by omega), sum_Ico_lin _ _ (by omega)]
  push_cast
  ring

lemma Θ_pos {B R : ℝ} (hB : 0 < B) (hR : 0 < R) : 0 < Θ B R := by
  unfold Θ P; positivity

lemma ffgA_inv {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    1 / ffgA B R = (1 + B) * Θ B R / (B ^ 2 * P B R ^ 2) := by
  have : 0 < P B R := by unfold P; positivity
  unfold ffgA; field_simp

/-- **Theorem `thm:raise`** (the total). Under the three equations `eq:raise-eq` (in particular
at an equilibrium with cut points in the order of the theorem), the first player's total over the
`n (n - 1)` deals is `a'(2n-1) - a'²/a + (R/4)(2f'-c'-n)²`, with `a` the value of the continuous
game. -/
theorem total_eq {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (h : Ordered n a' b' c' d' e' f')
    (he : RaiseEqs n a' b' c' d' e' f' B R) :
    W n B R (pure1 (s1 a' b' c')) (pure2 (s2 d' e' f')) =
      (a' : ℝ) * (2 * n - 1) - (a' : ℝ) ^ 2 / ffgA B R + R / 4 * (2 * (f' : ℝ) - c' - n) ^ 2 := by
  rw [total_poly B R h he]
  obtain ⟨eq1, eq2, -⟩ := he
  have hP : 0 < P B R := by unfold P; positivity
  have hb : (b' : ℝ) = n - (2 + B) * a' / B := by field_simp; linarith
  have hc : (c' : ℝ) = n - 2 * (1 + B) * (2 + B) * a' / (B * P B R) := by
    field_simp
    unfold P
    linear_combination (2 * (1 + B)) * eq1 + B * eq2
  rw [div_eq_mul_one_div ((a' : ℝ) ^ 2), ffgA_inv hB hR, hb, hc]
  unfold Θ
  field_simp
  ring

/-- **Theorem `thm:raise`**, the total at an equilibrium. -/
theorem thm_raise_total {B R : ℝ} (hB : 0 < B) (hR : 0 < R) (hn : 2 ≤ n)
    (h : Ordered n a' b' c' d' e' f') (heq : IsEquilibrium n B R (s1 a' b' c') (s2 d' e' f')) :
    W n B R (pure1 (s1 a' b' c')) (pure2 (s2 d' e' f')) =
      (a' : ℝ) * (2 * n - 1) - (a' : ℝ) ^ 2 / ffgA B R + R / 4 * (2 * (f' : ℝ) - c' - n) ^ 2 :=
  total_eq hB hR h ((thm_raise hB hR hn h).1 heq).1

end Total

/-! ## The continuous solution: `0 < a < d < e < b < c < f < 1` and `eq:ffg` -/

/-- The claims of the paper on the numbers `a, …, f` of Ferguson, Ferguson and Gawargy: the
order `0 < a < d < e < b < c < f < 1` and the six equations `eq:ffg`. (That they form the
equilibrium of the continuous game is cited in the paper and not formalised here.) -/
theorem ffg_claims {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    (0 < ffgA B R ∧ ffgA B R < ffgD B R ∧ ffgD B R < ffgE B R ∧ ffgE B R < ffgB B R ∧
      ffgB B R < ffgC B R ∧ ffgC B R < ffgF B R ∧ ffgF B R < 1) ∧
    ((2 + B) * ffgA B R = B * (1 - ffgB B R) ∧
      2 * (1 + B) * (ffgC B R - ffgB B R) = R * (1 - ffgC B R) ∧
      P B R * (ffgE B R - ffgD B R) = R * (1 - ffgF B R) ∧
      2 * ffgF B R = ffgC B R + 1 ∧
      (2 + B) * ffgD B R = B + 2 * ffgA B R ∧
      B * (2 * ffgB B R - 1 - ffgD B R) = 2 * (1 + B) * (ffgE B R - ffgD B R)) := by
  have hP : 0 < P B R := by unfold P; positivity
  have hT := Θ_pos hB hR
  have hT' : Θ B R = B * (4 + B) * P B R ^ 2 + (1 + B) * (2 + B) ^ 2 * R := rfl
  have hP' : P B R = 2 + 2 * B + R := rfl
  have hB0 := hB.ne'
  have hP0 := hP.ne'
  have hT0 := hT.ne'
  have h1B : (1 + B) ≠ 0 := by positivity
  have h2B : (2 + B) ≠ 0 := by positivity
  have da : ffgD B R - ffgA B R =
      B * (2 + B) * (B * P B R ^ 2 + (1 + B) ^ 2 * R) / ((1 + B) * Θ B R) := by
    unfold ffgD ffgA; field_simp; rw [hT']; ring
  have ed : ffgE B R - ffgD B R = B * (2 + B) * R / Θ B R := by
    unfold ffgE ffgD ffgA; field_simp; rw [hT', hP']; ring
  have be : ffgB B R - ffgE B R =
      (B * (2 + B) * P B R ^ 2 + (1 + B) * (2 + B) ^ 2 * R) / ((1 + B) * Θ B R) := by
    unfold ffgB ffgE ffgA; field_simp; rw [hT']; ring
  have cb : ffgC B R - ffgB B R = B * (2 + B) * P B R * R / ((1 + B) * Θ B R) := by
    unfold ffgC ffgB ffgA; field_simp; rw [hT', hP']; ring
  have fc : ffgF B R - ffgC B R = B * (2 + B) * P B R / Θ B R := by
    unfold ffgF ffgC; field_simp; ring
  have f1 : 1 - ffgF B R = B * (2 + B) * P B R / Θ B R := by
    unfold ffgF; field_simp; ring
  refine ⟨⟨by unfold ffgA; positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < ffgD B R - ffgA B R := by rw [da]; positivity
    linarith
  · have : 0 < ffgE B R - ffgD B R := by rw [ed]; positivity
    linarith
  · have : 0 < ffgB B R - ffgE B R := by rw [be]; positivity
    linarith
  · have : 0 < ffgC B R - ffgB B R := by rw [cb]; positivity
    linarith
  · have : 0 < ffgF B R - ffgC B R := by rw [fc]; positivity
    linarith
  · have : 0 < 1 - ffgF B R := by rw [f1]; positivity
    linarith
  · unfold ffgB; field_simp; ring
  · have c1 : 1 - ffgC B R = 2 * B * (2 + B) * P B R / Θ B R := by unfold ffgC; field_simp; ring
    rw [cb, c1, hP']; field_simp
  · rw [ed, f1]; field_simp
  · unfold ffgF ffgC; field_simp; ring
  · unfold ffgD; field_simp
  · have : (1 + B) * ffgE B R = B * ffgB B R + ffgA B R := by
      unfold ffgE ffgB; field_simp; ring
    have hd : (2 + B) * ffgD B R = B + 2 * ffgA B R := by unfold ffgD; field_simp
    linear_combination (-2) * this + hd

end VNGeneral.Raise
