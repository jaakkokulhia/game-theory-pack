import KuhnLean.Newman.Value

/-!
# Newman's poker: Theorem `thm:value` as a certificate

`Newman.thm1` proves the upper-value form of Theorem `thm:value`: the least amount to which the
second player can hold the first, summed over the deals, is the least value of `W_{n,b}` on
`[0, 3n]`, attained by `gamM n m` at every minimiser `m`.  Here we construct a strategy of the
first player that wins at least that amount against every strategy of the second player, so that
the least value of `W_{n,b}` is the value of the game, without a minimax theorem.

## The construction

Write a card of the first player by the number `k` of higher cards.  Against `gamM n m` the card
`k` gains `max{(2k - m)⁺, max_s (s m/(s+2) - s(2k+1))}` (`Newman.Mx_gamM`), and as a function of
`m` this is a sum of hinge functions (`Newman.Wn_eq_sum_hinge`): the bluff hinge `(2k - m)⁺` and
the value hinges `c_s (m - (2k+1) q_s)⁺`.  Its pieces are a bluff (any bet, slope `-1`), a check
(slope `0`) and the bet `r` for value (slope `r/(r+2)`); at `m` the card has an active piece on
the right (`rR`, the number of bets `s` with `(2k+1) q_s ≤ m`, or a bluff if `m < 2k`) and one on
the left (`rL`, with `<`, or a bluff if `m ≤ 2k`).  `W_{n,b}` is affine on each side of `m`, with
the slopes `SR = ∑_k slR` and `SL = ∑_k slL` (`Wn_rlin`, `Wn_llin`); at a minimiser `SL ≤ 0 ≤ SR`.
With `θ ∈ [0,1]` such that `(1-θ) SL + θ SR = 0` (`thetaOf`), the card `k` plays its left piece
with probability `1 - θ` and its right piece with probability `θ`, and the bluffs are divided
among the bets in the proportions `s V_s/(s+2)`, where `V_s` is the probability mass of the value
bets `s` (`sigStar`).  Every option used is a best reply to `gamM n m`, and for every bet `s` the
bluffs are `s/(s+2)` times the value bets, which makes `gamM n m` a best reply to `sigStar`
(`H_le_bal`, `H_ge_bal`, `sigStar_ge`).  So `sigStar` wins at least `W_{n,b}(m)` against every
strategy (`guarantee`, for `sigOpt n b m`, the strategy `sigStar` with `θ = thetaOf SL SR`).

## Main results

* `thm_value`: for `b ≥ 1`, at a minimiser `m₀ ∈ [0, 3n]` of `W_{n,b}`, the strategy
  `sigOpt n b m₀` guarantees `W_{n,b}(m₀)` against every strategy of the second player, and for every minimiser
  `m ∈ [0, 3n]` the strategy `gamM n m` concedes at most `W_{n,b}(m₀)` against every strategy of
  the first player; the pair is an equilibrium.
* `isTotalValue_iff`: `v` is the total value of the game (some strategy of the first player
  guarantees `v`, and some strategy of the second player concedes at most `v`) if and only if
  `v` is the least value of `W_{n,b}` on `[0, 3n]`.
* `optimal2_iff`: a strategy `γ` of the second player concedes at most the total value against
  every strategy of the first player if and only if `BR n b γ` equals the total value.
-/

namespace KNGaps.NewmanValue

open Finset Newman

variable {n b : ℕ}

/-! ### One-sided affinity -/

/-- `f` is affine with slope `a` on a right neighbourhood `[m, m + δ]` of `m`. -/
def RLin (f : ℚ → ℚ) (m a : ℚ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → f (m + ε) = f m + ε * a

/-- `f` is affine with slope `a` on a left neighbourhood `[m - δ, m]` of `m`. -/
def LLin (f : ℚ → ℚ) (m a : ℚ) : Prop :=
  ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → f (m - ε) = f m - ε * a

lemma RLin.add {f g : ℚ → ℚ} {m a c : ℚ} (hf : RLin f m a) (hg : RLin g m c) :
    RLin (fun x => f x + g x) m (a + c) := by
  obtain ⟨δ, hδ, h⟩ := hf
  obtain ⟨δ', hδ', h'⟩ := hg
  exact ⟨min δ δ', lt_min hδ hδ', fun ε hε hεδ => by
    dsimp only
    rw [h ε hε (hεδ.trans (min_le_left _ _)), h' ε hε (hεδ.trans (min_le_right _ _))]; ring⟩

lemma LLin.add {f g : ℚ → ℚ} {m a c : ℚ} (hf : LLin f m a) (hg : LLin g m c) :
    LLin (fun x => f x + g x) m (a + c) := by
  obtain ⟨δ, hδ, h⟩ := hf
  obtain ⟨δ', hδ', h'⟩ := hg
  exact ⟨min δ δ', lt_min hδ hδ', fun ε hε hεδ => by
    dsimp only
    rw [h ε hε (hεδ.trans (min_le_left _ _)), h' ε hε (hεδ.trans (min_le_right _ _))]; ring⟩

lemma RLin.const_mul {f : ℚ → ℚ} {m a : ℚ} (hf : RLin f m a) (c : ℚ) :
    RLin (fun x => c * f x) m (c * a) := by
  obtain ⟨δ, hδ, h⟩ := hf
  exact ⟨δ, hδ, fun ε hε hεδ => by dsimp only; rw [h ε hε hεδ]; ring⟩

lemma LLin.const_mul {f : ℚ → ℚ} {m a : ℚ} (hf : LLin f m a) (c : ℚ) :
    LLin (fun x => c * f x) m (c * a) := by
  obtain ⟨δ, hδ, h⟩ := hf
  exact ⟨δ, hδ, fun ε hε hεδ => by dsimp only; rw [h ε hε hεδ]; ring⟩

lemma RLin.sum {ι : Type*} (S : Finset ι) {f : ι → ℚ → ℚ} {a : ι → ℚ} {m : ℚ}
    (h : ∀ i ∈ S, RLin (f i) m (a i)) :
    RLin (fun x => ∑ i ∈ S, f i x) m (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ => by simp⟩
  | insert i S hi ih =>
    have h2 := (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h2

lemma LLin.sum {ι : Type*} (S : Finset ι) {f : ι → ℚ → ℚ} {a : ι → ℚ} {m : ℚ}
    (h : ∀ i ∈ S, LLin (f i) m (a i)) :
    LLin (fun x => ∑ i ∈ S, f i x) m (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ => by simp⟩
  | insert i S hi ih =>
    have h2 := (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h2

lemma rlin_up (p m : ℚ) : RLin (fun x => max (x - p) 0) m (if p ≤ m then 1 else 0) := by
  by_cases h : p ≤ m
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_T h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨p - m, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_F h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma rlin_down (p m : ℚ) : RLin (fun x => max (p - x) 0) m (if m < p then -1 else 0) := by
  by_cases h : m < p
  · refine ⟨p - m, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_T h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_F h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma llin_up (p m : ℚ) : LLin (fun x => max (x - p) 0) m (if p < m then 1 else 0) := by
  by_cases h : p < m
  · refine ⟨m - p, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_T h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_F h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma llin_down (p m : ℚ) : LLin (fun x => max (p - x) 0) m (if m ≤ p then -1 else 0) := by
  by_cases h : m ≤ p
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    dsimp only
    rw [ite_T h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · refine ⟨m - p, by linarith, fun ε hε hεδ => ?_⟩
    dsimp only
    rw [ite_F h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- At a global minimiser the right slope is non-negative. -/
lemma RLin.nonneg_of_min {f : ℚ → ℚ} {m a : ℚ} (hf : RLin f m a) (hmin : ∀ x, f m ≤ f x) :
    0 ≤ a := by
  obtain ⟨δ, hδ, h⟩ := hf
  have := hmin (m + δ)
  rw [h δ hδ le_rfl] at this
  by_contra ha
  rw [not_le] at ha
  nlinarith

/-- At a global minimiser the left slope is non-positive. -/
lemma LLin.nonpos_of_min {f : ℚ → ℚ} {m a : ℚ} (hf : LLin f m a) (hmin : ∀ x, f m ≤ f x) :
    a ≤ 0 := by
  obtain ⟨δ, hδ, h⟩ := hf
  have := hmin (m - δ)
  rw [h δ hδ le_rfl] at this
  by_contra ha
  rw [not_le] at ha
  nlinarith

/-! ### The slopes of `W_{n,b}` -/

/-- The right slope of the card with `k` higher cards at `m`. -/
def slR (b k : ℕ) (m : ℚ) : ℚ :=
  (if m < 2 * (k : ℚ) then -1 else 0) +
    ∑ s ∈ Icc 1 b, cH s * (if (2 * (k : ℚ) + 1) * qH s ≤ m then 1 else 0)

/-- The left slope of the card with `k` higher cards at `m`. -/
def slL (b k : ℕ) (m : ℚ) : ℚ :=
  (if m ≤ 2 * (k : ℚ) then -1 else 0) +
    ∑ s ∈ Icc 1 b, cH s * (if (2 * (k : ℚ) + 1) * qH s < m then 1 else 0)

lemma Wn_fun (n b : ℕ) : Wn n b = fun x => ∑ k ∈ range n, (max (2 * (k : ℚ) - x) 0 +
    ∑ s ∈ Icc 1 b, cH s * max (x - (2 * k + 1) * qH s) 0) :=
  funext (Wn_eq_sum_hinge n b)

lemma Wn_rlin (n b : ℕ) (m : ℚ) : RLin (Wn n b) m (∑ k ∈ range n, slR b k m) := by
  rw [Wn_fun]
  exact RLin.sum _ fun k _ => (rlin_down _ _).add
    (RLin.sum _ fun s _ => (rlin_up _ _).const_mul _)

lemma Wn_llin (n b : ℕ) (m : ℚ) : LLin (Wn n b) m (∑ k ∈ range n, slL b k m) := by
  rw [Wn_fun]
  exact LLin.sum _ fun k _ => (llin_down _ _).add
    (LLin.sum _ fun s _ => (llin_up _ _).const_mul _)

lemma Wn_zero_le {y : ℚ} (hy : y ≤ 0) : Wn n b 0 ≤ Wn n b y := by
  rw [Wn_eq_sum_hinge, Wn_eq_sum_hinge]
  refine sum_le_sum fun k _ => add_le_add (max_le_max (by linarith) le_rfl) ?_
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (cH_pos s).le
  have := qH_ge_three (mem_Icc.1 hs).1
  have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_right (by nlinarith)]; exact le_max_right _ _

lemma Wn_mono {x y : ℚ} (hx : 2 * (n : ℚ) - 2 ≤ x) (hxy : x ≤ y) : Wn n b x ≤ Wn n b y := by
  rw [Wn_eq_sum_hinge, Wn_eq_sum_hinge]
  refine sum_le_sum fun k hk => add_le_add ?_ ?_
  · have : (k : ℚ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl)
      (cH_pos s).le

/-- A minimiser of `W_{n,b}` on `[0, 3n]` minimises it on all of `ℚ`. -/
lemma global_min {m : ℚ} (hmin : IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m)) :
    ∀ x, Wn n b m ≤ Wn n b x := by
  intro x
  have low : ∀ y ∈ Set.Icc (0 : ℚ) (3 * n), Wn n b m ≤ Wn n b y :=
    fun y hy => hmin.2 ⟨y, hy, rfl⟩
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  rcases le_total x 0 with h | h
  · exact (low 0 ⟨le_rfl, by positivity⟩).trans (Wn_zero_le h)
  rcases le_total x (3 * n) with h' | h'
  · exact low x ⟨h, h'⟩
  · exact (low (3 * n) ⟨by positivity, le_rfl⟩).trans (Wn_mono (by linarith) h')

/-- At a minimiser, `SL ≤ 0 ≤ SR`. -/
lemma slopes_of_min {m : ℚ} (hmin : ∀ x, Wn n b m ≤ Wn n b x) :
    ∑ k ∈ range n, slL b k m ≤ 0 ∧ 0 ≤ ∑ k ∈ range n, slR b k m :=
  ⟨(Wn_llin n b m).nonpos_of_min hmin, (Wn_rlin n b m).nonneg_of_min hmin⟩

/-! ### The active value bets -/

lemma qH_eq {s : ℕ} (hs : 1 ≤ s) : qH s = ((s : ℚ) + 1) * ((s : ℚ) + 2) / 2 := by
  unfold qH
  split_ifs with h
  · subst h; norm_num
  · rfl

lemma qH_mono {s s' : ℕ} (hs : 1 ≤ s) (hss : s ≤ s') : qH s ≤ qH s' := by
  rw [qH_eq hs, qH_eq (hs.trans hss)]
  have : (s : ℚ) ≤ s' := by exact_mod_cast hss
  have h0 : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  apply div_le_div_of_nonneg_right _ zero_le_two
  nlinarith

lemma qH_ge {s : ℕ} (hs : 1 ≤ s) : (s : ℚ) + 2 ≤ qH s := by
  rw [qH_eq hs]
  have : (1 : ℚ) ≤ s := by exact_mod_cast hs
  rw [le_div_iff₀ two_pos]; nlinarith

/-- A downward closed subset of `[1, b]` is an initial segment. -/
lemma filter_initial (b : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ s s', 1 ≤ s → s ≤ s' → P s' → P s) :
    (Icc 1 b).filter P = Icc 1 ((Icc 1 b).filter P).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : P (b + 1)
    · have e : (Icc 1 (b + 1)).filter P = Icc 1 (b + 1) := by
        ext s
        simp only [mem_filter, mem_Icc]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hP s (b + 1) h'.1 h'.2 h⟩⟩
      rw [e, Nat.card_Icc, Nat.add_sub_cancel]
    · have e : (Icc 1 (b + 1)).filter P = (Icc 1 b).filter P := by
        ext s
        simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          by_contra h4
          exact h (by rwa [show s = b + 1 by omega] at h3)
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, by omega⟩, h3⟩
      rw [e]; exact ih

lemma mem_of_initial {b : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ s s', 1 ≤ s → s ≤ s' → P s' → P s) {s : ℕ} (hs : s ∈ Icc 1 b) :
    P s ↔ s ≤ ((Icc 1 b).filter P).card := by
  have e := filter_initial b P hP
  have h1 : s ∈ (Icc 1 b).filter P ↔ s ∈ Icc 1 ((Icc 1 b).filter P).card := by rw [← e]
  simp only [mem_filter, mem_Icc] at h1 hs
  constructor
  · intro h; exact (h1.1 ⟨hs, h⟩).2
  · intro h; exact (h1.2 ⟨hs.1, h⟩).2

/-- The value bet on the right of `m` for the card with `k` higher cards: the number of bets
`s ≤ b` with `(2k+1) q_s ≤ m`, which is the largest such `s` (`0`, a check, if there is none). -/
def rR (b k : ℕ) (m : ℚ) : ℕ := ((Icc 1 b).filter fun s => (2 * (k : ℚ) + 1) * qH s ≤ m).card

/-- The value bet on the left of `m`: the largest `s ≤ b` with `(2k+1) q_s < m`, that is
`(s+1)(s+2)(2k+1) < 2m`, the best bet of Theorem `thm:value` (`0` if there is none). -/
def rL (b k : ℕ) (m : ℚ) : ℕ := ((Icc 1 b).filter fun s => (2 * (k : ℚ) + 1) * qH s < m).card

lemma downR (k : ℕ) (m : ℚ) : ∀ s s', 1 ≤ s → s ≤ s' →
    (2 * (k : ℚ) + 1) * qH s' ≤ m → (2 * (k : ℚ) + 1) * qH s ≤ m := fun s s' hs hss h => by
  have := qH_mono hs hss
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  nlinarith

lemma downL (k : ℕ) (m : ℚ) : ∀ s s', 1 ≤ s → s ≤ s' →
    (2 * (k : ℚ) + 1) * qH s' < m → (2 * (k : ℚ) + 1) * qH s < m := fun s s' hs hss h => by
  have := qH_mono hs hss
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  nlinarith

lemma rR_le (b k : ℕ) (m : ℚ) : rR b k m ≤ b := by
  unfold rR; exact (card_filter_le _ _).trans (by simp)

lemma rL_le (b k : ℕ) (m : ℚ) : rL b k m ≤ b := by
  unfold rL; exact (card_filter_le _ _).trans (by simp)

lemma filter_rR (b k : ℕ) (m : ℚ) :
    (Icc 1 b).filter (fun s => (2 * (k : ℚ) + 1) * qH s ≤ m) = Icc 1 (rR b k m) :=
  filter_initial b _ (downR k m)

lemma filter_rL (b k : ℕ) (m : ℚ) :
    (Icc 1 b).filter (fun s => (2 * (k : ℚ) + 1) * qH s < m) = Icc 1 (rL b k m) :=
  filter_initial b _ (downL k m)

lemma mem_rR {k : ℕ} {m : ℚ} {s : ℕ} (hs : s ∈ Icc 1 b) :
    (2 * (k : ℚ) + 1) * qH s ≤ m ↔ s ≤ rR b k m :=
  mem_of_initial (P := fun s => (2 * (k : ℚ) + 1) * qH s ≤ m) (downR k m) hs

lemma mem_rL {k : ℕ} {m : ℚ} {s : ℕ} (hs : s ∈ Icc 1 b) :
    (2 * (k : ℚ) + 1) * qH s < m ↔ s ≤ rL b k m :=
  mem_of_initial (P := fun s => (2 * (k : ℚ) + 1) * qH s < m) (downL k m) hs

/-- No value bet is active before the first value hinge `3(2k+1)`. -/
lemma rR_eq_zero {k : ℕ} {m : ℚ} (h : m < 3 * (2 * (k : ℚ) + 1)) : rR b k m = 0 := by
  unfold rR
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs h'
  have := qH_ge_three (mem_Icc.1 hs).1
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  nlinarith

lemma rL_eq_zero {k : ℕ} {m : ℚ} (h : m ≤ 3 * (2 * (k : ℚ) + 1)) : rL b k m = 0 := by
  unfold rL
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs h'
  have := qH_ge_three (mem_Icc.1 hs).1
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  nlinarith

/-- `∑_{s ≤ r} c_s = r/(r+2)`: the slope of the bet `r` for value. -/
lemma sum_cH (r : ℕ) : ∑ s ∈ Icc 1 r, cH s = (r : ℚ) / (r + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Icc_succ, sum_insert (by simp), ih]
    unfold cH
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num
    · rw [ite_F (by omega)]; push_cast; field_simp; ring

/-- The value term of the bet `r` as a sum of hinge terms. -/
lemma valT_eq_sum (m : ℚ) (k : ℕ) :
    ∀ r : ℕ, valT m r k = ∑ s ∈ Icc 1 r, cH s * (m - (2 * k + 1) * qH s)
  | 0 => by simp [valT]
  | r + 1 => by
    rw [Icc_succ, sum_insert (by simp)]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Finset.Icc_eq_empty (by omega), sum_empty, add_zero]; exact valT_one m k
    · rw [valT_succ hr, valT_eq_sum m k r]; ring

lemma sum_ind_R (k : ℕ) (m : ℚ) :
    ∑ s ∈ Icc 1 b, cH s * (if (2 * (k : ℚ) + 1) * qH s ≤ m then 1 else 0) =
      (rR b k m : ℚ) / (rR b k m + 2) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_rR, sum_cH]

lemma sum_ind_L (k : ℕ) (m : ℚ) :
    ∑ s ∈ Icc 1 b, cH s * (if (2 * (k : ℚ) + 1) * qH s < m then 1 else 0) =
      (rL b k m : ℚ) / (rL b k m + 2) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_rL, sum_cH]

/-- The inner maximum of `W_{n,b}` is the value term of `rR`. -/
lemma fold_eq_R (k : ℕ) (m : ℚ) :
    (Icc 1 b).fold max 0 (fun s => valT m s k) = valT m (rR b k m) k := by
  rw [(fold_hinge m k b).1, valT_eq_sum, ← filter_rR,
    ← sum_filter_add_sum_filter_not (Icc 1 b) (fun s => (2 * (k : ℚ) + 1) * qH s ≤ m)]
  have h2 : ∑ s ∈ (Icc 1 b).filter (fun s => ¬ ((2 * (k : ℚ) + 1) * qH s ≤ m)),
      cH s * max (m - (2 * k + 1) * qH s) 0 = 0 :=
    sum_eq_zero fun s hs => by
      rw [mem_filter, not_le] at hs
      rw [max_eq_right (by linarith), mul_zero]
  rw [h2, add_zero]
  exact sum_congr rfl fun s hs => by
    rw [mem_filter] at hs
    rw [max_eq_left (by linarith)]

/-- The inner maximum of `W_{n,b}` is the value term of `rL`. -/
lemma fold_eq_L (k : ℕ) (m : ℚ) :
    (Icc 1 b).fold max 0 (fun s => valT m s k) = valT m (rL b k m) k := by
  rw [(fold_hinge m k b).1, valT_eq_sum, ← filter_rL,
    ← sum_filter_add_sum_filter_not (Icc 1 b) (fun s => (2 * (k : ℚ) + 1) * qH s < m)]
  have h2 : ∑ s ∈ (Icc 1 b).filter (fun s => ¬ ((2 * (k : ℚ) + 1) * qH s < m)),
      cH s * max (m - (2 * k + 1) * qH s) 0 = 0 :=
    sum_eq_zero fun s hs => by
      rw [mem_filter, not_lt] at hs
      rw [max_eq_right (by linarith), mul_zero]
  rw [h2, add_zero]
  exact sum_congr rfl fun s hs => by
    rw [mem_filter] at hs
    rw [max_eq_left (by linarith)]

lemma fold_nonneg (k : ℕ) (m : ℚ) : 0 ≤ (Icc 1 b).fold max 0 (fun s => valT m s k) :=
  (le_fold_max _).2 (Or.inl le_rfl)

lemma slR_eq (k : ℕ) (m : ℚ) :
    slR b k m = (if m < 2 * (k : ℚ) then -1 else 0) + (rR b k m : ℚ) / (rR b k m + 2) := by
  rw [slR, sum_ind_R]

lemma slL_eq (k : ℕ) (m : ℚ) :
    slL b k m = (if m ≤ 2 * (k : ℚ) then -1 else 0) + (rL b k m : ℚ) / (rL b k m + 2) := by
  rw [slL, sum_ind_L]

/-! ### The first player's strategy -/

/-- The probability with which the card with `k` higher cards bluffs: `1 - θ` if its left piece is
a bluff (`m ≤ 2k`), plus `θ` if its right piece is (`m < 2k`). -/
def pB (k : ℕ) (m θ : ℚ) : ℚ :=
  (1 - θ) * (if m ≤ 2 * (k : ℚ) then 1 else 0) + θ * (if m < 2 * (k : ℚ) then 1 else 0)

/-- The probability with which the card with `k` higher cards takes the option `o` for value
(`o = 0`: a check): its left piece `rL` with probability `1 - θ` if `2k < m`, and its right piece
`rR` with probability `θ` if `2k ≤ m`. -/
def pV (b k : ℕ) (m θ : ℚ) (o : ℕ) : ℚ :=
  (1 - θ) * (if 2 * (k : ℚ) < m ∧ rL b k m = o then 1 else 0) +
    θ * (if 2 * (k : ℚ) ≤ m ∧ rR b k m = o then 1 else 0)

/-- `V_s`: the total probability of the value bets `s`. -/
def Vtot (n b : ℕ) (m θ : ℚ) (s : ℕ) : ℚ := ∑ k ∈ range n, pV b k m θ s

/-- The total probability of the bluffs. -/
def Btot (n : ℕ) (m θ : ℚ) : ℚ := ∑ k ∈ range n, pB k m θ

/-- The share of the bluffs that use the bet `s`: `s V_s/((s+2) B)`. -/
def bw (n b : ℕ) (m θ : ℚ) (s : ℕ) : ℚ := (s : ℚ) / (s + 2) * Vtot n b m θ s / Btot n m θ

/-- **The first player's strategy**: with the card `c` (which has `n - c` higher cards) take the
option `o` with probability `pV + pB · bw` (bluffs only with bets `o ≥ 1`). -/
def sigStar (n b : ℕ) (m θ : ℚ) : ℕ → ℕ → ℚ := fun c o =>
  pV b (n - c) m θ o + if o = 0 then 0 else pB (n - c) m θ * bw n b m θ o

/-- The balance condition: the bluffs are as many as `∑_s s V_s/(s+2)`. -/
def Bal (n b : ℕ) (m θ : ℚ) : Prop :=
  ∑ s ∈ Icc 1 b, (s : ℚ) / (s + 2) * Vtot n b m θ s = Btot n m θ

section Strategy

variable {m θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
include hθ0 hθ1

lemma pB_nonneg (k : ℕ) : 0 ≤ pB k m θ := by
  unfold pB
  have : 0 ≤ 1 - θ := by linarith
  split_ifs <;> positivity

lemma pV_nonneg (k o : ℕ) : 0 ≤ pV b k m θ o := by
  unfold pV
  have : 0 ≤ 1 - θ := by linarith
  split_ifs <;> positivity

lemma Vtot_nonneg (s : ℕ) : 0 ≤ Vtot n b m θ s :=
  sum_nonneg fun k _ => pV_nonneg hθ0 hθ1 k s

lemma Btot_nonneg : 0 ≤ Btot n m θ := sum_nonneg fun k _ => pB_nonneg hθ0 hθ1 k

lemma bw_nonneg (s : ℕ) : 0 ≤ bw n b m θ s := by
  unfold bw
  have := Vtot_nonneg (n := n) (b := b) (m := m) hθ0 hθ1 s
  have := Btot_nonneg (n := n) (m := m) hθ0 hθ1
  positivity

end Strategy

lemma sum_ind_eq (P : Prop) [Decidable P] {r : ℕ} (hr : r ≤ b) :
    ∑ o ∈ range (b + 1), (if P ∧ r = o then (1 : ℚ) else 0) = if P then 1 else 0 := by
  by_cases h : P
  · simp only [h, true_and, ite_true]
    rw [sum_ite_eq, ite_T (mem_range.2 (by omega))]
  · simp [h]

lemma sum_pV (k : ℕ) (m θ : ℚ) :
    ∑ o ∈ range (b + 1), pV b k m θ o =
      (1 - θ) * (if 2 * (k : ℚ) < m then 1 else 0) + θ * (if 2 * (k : ℚ) ≤ m then 1 else 0) := by
  unfold pV
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ind_eq _ (rL_le b k m),
    sum_ind_eq _ (rR_le b k m)]

lemma pB_add_sum_pV (k : ℕ) (m θ : ℚ) :
    pB k m θ + ∑ o ∈ range (b + 1), pV b k m θ o = 1 := by
  rw [sum_pV]
  unfold pB
  by_cases h1 : m < 2 * (k : ℚ)
  · rw [ite_T h1, ite_T h1.le, ite_F (by linarith), ite_F (by linarith)]; ring
  · by_cases h2 : m = 2 * (k : ℚ)
    · rw [ite_F h1, ite_T h2.le, ite_F (by linarith), ite_T h2.ge]; ring
    · rw [ite_F h1, ite_F (by intro h; exact h2 (le_antisymm h (not_lt.1 h1))),
        ite_T (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)), ite_T (not_lt.1 h1)]; ring

lemma sum_bw {m θ : ℚ} (hbal : Bal n b m θ) (hB : Btot n m θ ≠ 0) :
    ∑ s ∈ Icc 1 b, bw n b m θ s = 1 := by
  unfold bw
  rw [← sum_div, hbal, div_self hB]

lemma pB_eq_zero {m θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : Btot n m θ = 0) {k : ℕ}
    (hk : k ∈ range n) : pB k m θ = 0 :=
  (sum_eq_zero_iff_of_nonneg fun k _ => pB_nonneg hθ0 hθ1 k).1 hB k hk

/-- `sigStar` is a strategy of the first player. -/
theorem sigStar_strat {m θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hbal : Bal n b m θ) :
    IsStrat1 n b (sigStar n b m θ) := by
  intro c hc
  have hk : n - c ∈ range n := by simp at hc ⊢; omega
  refine ⟨fun o _ => ?_, ?_⟩
  · unfold sigStar
    have := pV_nonneg (b := b) hθ0 hθ1 (m := m) (n - c) o
    split_ifs
    · linarith
    · have := pB_nonneg hθ0 hθ1 (m := m) (n - c)
      have := bw_nonneg (n := n) (b := b) hθ0 hθ1 (m := m) o
      positivity
  · unfold sigStar
    rw [sum_add_distrib]
    have e : ∑ o ∈ range (b + 1), (if o = 0 then 0 else pB (n - c) m θ * bw n b m θ o) =
        pB (n - c) m θ * ∑ o ∈ Icc 1 b, bw n b m θ o := by
      rw [range_insert, sum_insert (by simp), ite_T rfl, zero_add, mul_sum]
      exact sum_congr rfl fun o ho => by rw [ite_F (by simp at ho; omega)]
    rw [e]
    have h1 := pB_add_sum_pV (b := b) (n - c) m θ
    by_cases hB : Btot n m θ = 0
    · rw [pB_eq_zero hθ0 hθ1 hB hk] at h1 ⊢; linarith
    · rw [sum_bw hbal hB]; linarith

/-! ### The mixing probability and the balance -/

/-- The mixing probability: `θ` with `(1 - θ) SL + θ SR = 0`. -/
def thetaOf (SL SR : ℚ) : ℚ := if SR - SL = 0 then 0 else -SL / (SR - SL)

lemma thetaOf_spec {SL SR : ℚ} (hL : SL ≤ 0) (hR : 0 ≤ SR) :
    0 ≤ thetaOf SL SR ∧ thetaOf SL SR ≤ 1 ∧
      (1 - thetaOf SL SR) * SL + thetaOf SL SR * SR = 0 := by
  unfold thetaOf
  split_ifs with h
  · have h1 : SL = 0 := by linarith
    have h2 : SR = 0 := by linarith
    subst h1 h2; norm_num
  · have hpos : 0 < SR - SL := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
    field_simp
    ring

lemma sum_frac_ind (P : Prop) [Decidable P] {r : ℕ} (hr : r ≤ b) :
    ∑ s ∈ Icc 1 b, (s : ℚ) / (s + 2) * (if P ∧ r = s then 1 else 0) =
      if P then (r : ℚ) / (r + 2) else 0 := by
  by_cases h : P
  · simp only [h, true_and, ite_true, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    split_ifs with h'
    · rfl
    · have : r = 0 := by simp at h'; omega
      subst this; simp
  · simp [h]

/-- The slope of the card's mixed piece: `∑_s s/(s+2) · pV_s - pB = (1-θ) slL + θ slR`. -/
lemma card_slope (k : ℕ) (m θ : ℚ) :
    ∑ s ∈ Icc 1 b, (s : ℚ) / (s + 2) * pV b k m θ s - pB k m θ =
      (1 - θ) * slL b k m + θ * slR b k m := by
  have e : ∑ s ∈ Icc 1 b, (s : ℚ) / (s + 2) * pV b k m θ s =
      (1 - θ) * (if 2 * (k : ℚ) < m then (rL b k m : ℚ) / (rL b k m + 2) else 0) +
        θ * (if 2 * (k : ℚ) ≤ m then (rR b k m : ℚ) / (rR b k m + 2) else 0) := by
    unfold pV
    simp_rw [mul_add]
    rw [sum_add_distrib]
    simp_rw [mul_left_comm _ (1 - θ), mul_left_comm _ θ]
    rw [← mul_sum, ← mul_sum, sum_frac_ind _ (rL_le b k m), sum_frac_ind _ (rR_le b k m)]
  have eL : (if 2 * (k : ℚ) < m then (rL b k m : ℚ) / (rL b k m + 2) else 0) =
      (rL b k m : ℚ) / (rL b k m + 2) := by
    split_ifs with h
    · rfl
    · rw [rL_eq_zero (by linarith)]; simp
  have eR : (if 2 * (k : ℚ) ≤ m then (rR b k m : ℚ) / (rR b k m + 2) else 0) =
      (rR b k m : ℚ) / (rR b k m + 2) := by
    split_ifs with h
    · rfl
    · rw [rR_eq_zero (by linarith)]; simp
  rw [e, eL, eR, slL_eq, slR_eq]
  unfold pB
  split_ifs <;> ring

/-- With the mixing probability of `thetaOf`, the bluffs balance the value bets. -/
lemma balance {m θ : ℚ}
    (hθ : (1 - θ) * (∑ k ∈ range n, slL b k m) + θ * ∑ k ∈ range n, slR b k m = 0) :
    Bal n b m θ := by
  have h : ∑ k ∈ range n, (∑ s ∈ Icc 1 b, (s : ℚ) / (s + 2) * pV b k m θ s - pB k m θ) = 0 := by
    rw [sum_congr rfl fun k _ => card_slope k m θ, sum_add_distrib, ← mul_sum, ← mul_sum]
    exact hθ
  rw [sum_sub_distrib, sum_comm] at h
  unfold Bal Vtot Btot
  simp_rw [mul_sum]
  linarith

/-! ### Every option that `sigStar` uses is a best reply to `gamM n m` -/

lemma ind_mul_le {P : Prop} [Decidable P] {a x y : ℚ} (ha : 0 ≤ a) (h : P → x ≤ y) :
    a * (if P then 1 else 0) * x ≤ a * (if P then 1 else 0) * y := by
  split_ifs with hP
  · simpa using mul_le_mul_of_nonneg_left (h hP) ha
  · simp

section Reply

variable (hb : 1 ≤ b) {m : ℚ} (hm0 : 0 ≤ m) (hm : m ≤ 3 * n)
include hb hm0 hm

lemma Mx_value {c : ℕ} (hc : c ∈ Icc 1 n) (h : 2 * ((n - c : ℕ) : ℚ) ≤ m) :
    Mx n b (gamM n m) c = (Icc 1 b).fold max 0 (fun s => valT m s (n - c)) := by
  rw [Mx_gamM hb hc hm0 hm]
  exact max_eq_right ((by linarith : 2 * ((n - c : ℕ) : ℚ) - m ≤ 0).trans (fold_nonneg _ _))

lemma Mx_bluff {c : ℕ} (hc : c ∈ Icc 1 n) (h : m ≤ 2 * ((n - c : ℕ) : ℚ)) :
    Mx n b (gamM n m) c = 2 * ((n - c : ℕ) : ℚ) - m := by
  have hK : (0 : ℚ) ≤ ((n - c : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [Mx_gamM hb hc hm0 hm, fold_eq_R, rR_eq_zero (by linarith)]
  have : valT m 0 (n - c) = 0 := by simp [valT]
  rw [this]; exact max_eq_left (by linarith)

omit hb in
lemma D_ge_valT {o c : ℕ} (hc : c ∈ Icc 1 n) : valT m o (n - c) ≤ D n (gamM n m) o c := by
  rcases Nat.eq_zero_or_pos o with rfl | ho
  · rw [D_zero]; simp [valT]
  · rw [D_gamM ho hc hm0 hm]; exact le_max_of_le_right (le_max_right _ _)

omit hb in
lemma D_ge_bluff {o c : ℕ} (ho : 1 ≤ o) (hc : c ∈ Icc 1 n) :
    2 * ((n - c : ℕ) : ℚ) - m ≤ D n (gamM n m) o c := by
  rw [D_gamM ho hc hm0 hm]; exact le_max_left _ _

/-- Each option that `sigStar` uses with the card `c` gains the most against `gamM n m`. -/
lemma sigStar_reply {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {c : ℕ} (hc : c ∈ Icc 1 n) (o : ℕ) :
    sigStar n b m θ c o * Mx n b (gamM n m) c ≤ sigStar n b m θ c o * D n (gamM n m) o c := by
  unfold sigStar
  rw [add_mul, add_mul]
  apply add_le_add
  · unfold pV
    rw [add_mul, add_mul]
    apply add_le_add
    · refine ind_mul_le (by linarith) fun h => ?_
      rw [Mx_value hb hm0 hm hc h.1.le, fold_eq_L, h.2]
      exact D_ge_valT hm0 hm hc
    · refine ind_mul_le hθ0 fun h => ?_
      rw [Mx_value hb hm0 hm hc h.1, fold_eq_R, h.2]
      exact D_ge_valT hm0 hm hc
  · split_ifs with ho
    · simp
    · have hp := pB_nonneg (m := m) hθ0 hθ1 (n - c)
      have hw := bw_nonneg (n := n) (b := b) (m := m) hθ0 hθ1 o
      by_cases h : m ≤ 2 * ((n - c : ℕ) : ℚ)
      · rw [Mx_bluff hb hm0 hm hc h]
        exact mul_le_mul_of_nonneg_left (D_ge_bluff hm0 hm (by omega) hc) (by positivity)
      · have : pB (n - c) m θ = 0 := by
          unfold pB
          rw [ite_F h, ite_F (fun h' => h h'.le)]; ring
        rw [this]; simp

/-- Against `gamM n m`, `sigStar` wins `W_{n,b}(m)`, the most that can be won. -/
theorem payoff_sigStar_gamM {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hbal : Bal n b m θ) :
    payoff n b (sigStar n b m θ) (gamM n m) = Wn n b m := by
  have hσ := sigStar_strat (n := n) (b := b) hθ0 hθ1 hbal
  refine le_antisymm ((payoff_le_BR _ hσ).trans (BR_gamM hb hm0 hm).le) ?_
  rw [← BR_gamM hb hm0 hm, payoff_eq_D _ hσ, BR]
  refine sum_le_sum fun c hc => ?_
  calc Mx n b (gamM n m) c =
        ∑ o ∈ range (b + 1), sigStar n b m θ c o * Mx n b (gamM n m) c := by
        rw [← sum_mul, (hσ c hc).2, one_mul]
    _ ≤ _ := sum_le_sum fun o _ => sigStar_reply hb hm0 hm hθ0 hθ1 hc o

end Reply

/-! ### `gamM n m` is a best reply to `sigStar` -/

lemma H_eq (σ : ℕ → ℕ → ℚ) (s j : ℕ) :
    H n σ s j = ∑ c ∈ Icc 1 n, if c = j then 0 else
      σ c s * (if j < c then (s : ℚ) else -((s : ℚ) + 2)) := by
  unfold H
  refine sum_congr rfl fun c _ => ?_
  by_cases h1 : c = j
  · simp [h1]
  · rw [ite_F h1, ite_F h1]
    unfold sgn
    by_cases h2 : j < c
    · rw [ite_T h2, ite_T h2]; ring
    · rw [ite_F h2, ite_F h2]; ring

/-- If the bluffs of a bet all lie below the card `j`, the gain of a call with `j` is at most
`∑ (s · value - (s+2) · bluff)`. -/
lemma H_le_bal {σ val blf : ℕ → ℚ} {s j : ℕ} (hσ : ∀ c ∈ Icc 1 n, σ c = val c + blf c)
    (hv : ∀ c ∈ Icc 1 n, 0 ≤ val c) (h : ∀ c ∈ Icc 1 n, blf c ≠ 0 → c < j) :
    ∑ c ∈ Icc 1 n, (if c = j then 0 else σ c * (if j < c then (s : ℚ) else -((s : ℚ) + 2))) ≤
      ∑ c ∈ Icc 1 n, ((s : ℚ) * val c - (s + 2) * blf c) := by
  refine sum_le_sum fun c hc => ?_
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have hv' := hv c hc
  by_cases h1 : c = j
  · subst h1
    have : blf c = 0 := by by_contra h'; exact lt_irrefl _ (h c hc h')
    rw [ite_T rfl, this]; nlinarith
  · rw [ite_F h1, hσ c hc]
    by_cases h2 : j < c
    · have : blf c = 0 := by by_contra h'; have := h c hc h'; omega
      rw [ite_T h2, this]; ring_nf; rfl
    · rw [ite_F h2]; nlinarith

/-- If the value bets of a bet all lie above the card `j`, the gain of a call with `j` is at least
`∑ (s · value - (s+2) · bluff)`. -/
lemma H_ge_bal {σ val blf : ℕ → ℚ} {s j : ℕ} (hσ : ∀ c ∈ Icc 1 n, σ c = val c + blf c)
    (hbl : ∀ c ∈ Icc 1 n, 0 ≤ blf c) (h : ∀ c ∈ Icc 1 n, val c ≠ 0 → j < c) :
    ∑ c ∈ Icc 1 n, ((s : ℚ) * val c - (s + 2) * blf c) ≤
      ∑ c ∈ Icc 1 n, (if c = j then 0 else σ c * (if j < c then (s : ℚ) else -((s : ℚ) + 2))) := by
  refine sum_le_sum fun c hc => ?_
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have hb' := hbl c hc
  by_cases h1 : c = j
  · subst h1
    have : val c = 0 := by by_contra h'; exact lt_irrefl _ (h c hc h')
    rw [ite_T rfl, this]; nlinarith
  · rw [ite_F h1, hσ c hc]
    by_cases h2 : j < c
    · rw [ite_T h2]; nlinarith
    · have : val c = 0 := by by_contra h'; have := h c hc h'; omega
      rw [ite_F h2, this]; ring_nf; rfl

/-- For every bet the bluffs are `s/(s+2)` times the value bets. -/
lemma bal_sum {m θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hbal : Bal n b m θ) {s : ℕ}
    (hs : s ∈ Icc 1 b) :
    ∑ c ∈ Icc 1 n, ((s : ℚ) * pV b (n - c) m θ s - (s + 2) * (pB (n - c) m θ * bw n b m θ s)) =
      0 := by
  have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul,
    sum_rev (n := n) (fun k => pV b k m θ s), sum_rev (n := n) (fun k => pB k m θ)]
  change (s : ℚ) * Vtot n b m θ s - (s + 2) * (Btot n m θ * bw n b m θ s) = 0
  by_cases hB : Btot n m θ = 0
  · have hV : Vtot n b m θ s = 0 := by
      have h0 := hbal
      rw [Bal, hB] at h0
      have := (sum_eq_zero_iff_of_nonneg fun s' _ => mul_nonneg (by positivity)
        (Vtot_nonneg (n := n) (b := b) (m := m) hθ0 hθ1 s')).1 h0 s hs
      rcases mul_eq_zero.1 this with h | h
      · have : (0 : ℚ) < s / (s + 2) := by positivity
        linarith
      · exact h
    rw [hB, hV]; ring
  · unfold bw
    field_simp
    ring

lemma pV_ne_zero {k s : ℕ} (hs : s ∈ Icc 1 b) {m θ : ℚ} (h : pV b k m θ s ≠ 0) :
    (2 * (k : ℚ) + 1) * ((s : ℚ) + 2) ≤ m := by
  unfold pV at h
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  have hq := qH_ge (mem_Icc.1 hs).1
  by_cases h1 : 2 * (k : ℚ) < m ∧ rL b k m = s
  · have := (mem_rL (k := k) (m := m) hs).2 (le_of_eq h1.2.symm)
    nlinarith
  · by_cases h2 : 2 * (k : ℚ) ≤ m ∧ rR b k m = s
    · have := (mem_rR (k := k) (m := m) hs).2 (le_of_eq h2.2.symm)
      nlinarith
    · rw [ite_F h1, ite_F h2] at h; simp at h

lemma pB_ne_zero {k : ℕ} {m θ : ℚ} (h : pB k m θ ≠ 0) : m ≤ 2 * (k : ℚ) := by
  unfold pB at h
  by_contra h'
  rw [not_le] at h'
  rw [ite_F (not_le.2 h'), ite_F (not_lt.2 h'.le)] at h
  simp at h

lemma clampC_one {x : ℚ} (h : 1 ≤ x) : clampC x = 1 := by
  unfold clampC; rw [min_eq_left h, max_eq_right zero_le_one]

lemma clampC_zero {x : ℚ} (h : x ≤ 0) : clampC x = 0 := by
  unfold clampC; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- `gamM n m` is a best reply to `sigStar`: every strategy of the second player concedes at least
as much. -/
theorem sigStar_ge {m θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hbal : Bal n b m θ)
    {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) :
    payoff n b (sigStar n b m θ) (gamM n m) ≤ payoff n b (sigStar n b m θ) γ := by
  have h := payoff_sub (n := n) (b := b) (sigStar n b m θ) γ (gamM n m)
  suffices 0 ≤ ∑ s ∈ Icc 1 b, ∑ j ∈ Icc 1 n,
      (γ s j - gamM n m s j) * H n (sigStar n b m θ) s j by linarith
  refine sum_nonneg fun s hs => sum_nonneg fun j hj => ?_
  have hs1 := (mem_Icc.1 hs).1
  have hj' := mem_Icc.1 hj
  have hsq : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  set val : ℕ → ℚ := fun c => pV b (n - c) m θ s with hval
  set blf : ℕ → ℚ := fun c => pB (n - c) m θ * bw n b m θ s with hblf
  have hσ : ∀ c ∈ Icc 1 n, sigStar n b m θ c s = val c + blf c := fun c _ => by
    simp only [sigStar, val, blf, ite_F (show s ≠ 0 by omega)]
  have hv : ∀ c ∈ Icc 1 n, 0 ≤ val c := fun c _ => pV_nonneg hθ0 hθ1 _ _
  have hbl : ∀ c ∈ Icc 1 n, 0 ≤ blf c := fun c _ =>
    mul_nonneg (pB_nonneg hθ0 hθ1 _) (bw_nonneg hθ0 hθ1 _)
  have hbal0 : ∑ c ∈ Icc 1 n, ((s : ℚ) * val c - (s + 2) * blf c) = 0 :=
    bal_sum hθ0 hθ1 hbal hs
  -- the facts about the supports
  have Fv : ∀ c ∈ Icc 1 n, val c ≠ 0 → (2 * ((n - c : ℕ) : ℚ) + 1) * ((s : ℚ) + 2) ≤ m :=
    fun c _ h => pV_ne_zero hs h
  have Fb : ∀ c ∈ Icc 1 n, blf c ≠ 0 → m ≤ 2 * ((n - c : ℕ) : ℚ) := fun c _ h =>
    pB_ne_zero (θ := θ) (fun h' => h (by show pB (n - c) m θ * bw n b m θ s = 0; rw [h', zero_mul]))
  rw [H_eq]
  set d : ℚ := ((n - j : ℕ) : ℚ) with hd
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg _
  have hγ1 := hγ s hs j hj
  by_cases hA : (2 * d + 1) * ((s : ℚ) + 2) ≤ m
  · -- the card `j` calls: the gain of a call is at most `0`
    have hg : gamM n m s j = 1 := by
      unfold gamM
      apply clampC_one
      rw [← hd, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith
    have hU := H_le_bal (s := s) (j := j) hσ hv fun c hc h' => by
      have h1 := Fb c hc h'
      have : d < ((n - c : ℕ) : ℚ) := by nlinarith
      have : n - j < n - c := by rw [hd] at this; exact_mod_cast this
      have := mem_Icc.1 hc
      omega
    rw [hg]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hγ1.2]) (hU.trans hbal0.le)
  by_cases hC : m ≤ 2 * d
  · -- the card `j` folds: the gain of a call is at least `0`
    have hg : gamM n m s j = 0 := by
      unfold gamM
      apply clampC_zero
      rw [← hd, sub_nonpos, div_le_iff₀ (by positivity)]
      nlinarith
    have hL := H_ge_bal (s := s) (j := j) hσ hbl fun c hc h' => by
      have h1 := Fv c hc h'
      have hK : (0 : ℚ) ≤ ((n - c : ℕ) : ℚ) := Nat.cast_nonneg _
      have : ((n - c : ℕ) : ℚ) < d := by nlinarith
      have : n - c < n - j := by rw [hd] at this; exact_mod_cast this
      have := mem_Icc.1 hc
      omega
    rw [hg, sub_zero]
    exact mul_nonneg hγ1.1 (hbal0.symm.le.trans hL)
  · -- indifference
    rw [not_le] at hA hC
    have hU := H_le_bal (s := s) (j := j) hσ hv fun c hc h' => by
      have h1 := Fb c hc h'
      have : d < ((n - c : ℕ) : ℚ) := by linarith
      have : n - j < n - c := by rw [hd] at this; exact_mod_cast this
      have := mem_Icc.1 hc
      omega
    have hL := H_ge_bal (s := s) (j := j) hσ hbl fun c hc h' => by
      have h1 := Fv c hc h'
      have : ((n - c : ℕ) : ℚ) < d := by nlinarith
      have : n - c < n - j := by rw [hd] at this; exact_mod_cast this
      have := mem_Icc.1 hc
      omega
    have : ∑ c ∈ Icc 1 n, (if c = j then 0 else
        sigStar n b m θ c s * (if j < c then (s : ℚ) else -((s : ℚ) + 2))) = 0 := by
      linarith
    rw [this, mul_zero]

/-! ### Theorem `thm:value` -/

/-- The first player's optimal strategy at the level `m`: `sigStar` with the mixing probability
`θ = thetaOf SL SR` of the left and right slopes of `W_{n,b}` at `m`. -/
def sigOpt (n b : ℕ) (m : ℚ) : ℕ → ℕ → ℚ :=
  sigStar n b m (thetaOf (∑ k ∈ range n, slL b k m) (∑ k ∈ range n, slR b k m))

/-- **The first player's guarantee.**  At a minimiser `m ∈ [0, 3n]` of `W_{n,b}` on all of `ℚ`,
`sigOpt n b m` is a strategy of the first player, it wins `W_{n,b}(m)` against `gamM n m`, and it
wins at least `W_{n,b}(m)`, summed over the deals, against every strategy of the second
player. -/
theorem guarantee (hb : 1 ≤ b) {m : ℚ} (hm0 : 0 ≤ m) (hm : m ≤ 3 * n)
    (hmin : ∀ x, Wn n b m ≤ Wn n b x) :
    IsStrat1 n b (sigOpt n b m) ∧ payoff n b (sigOpt n b m) (gamM n m) = Wn n b m ∧
      ∀ γ, IsStrat2 n b γ → Wn n b m ≤ payoff n b (sigOpt n b m) γ := by
  obtain ⟨hL, hR⟩ := slopes_of_min hmin
  obtain ⟨hθ0, hθ1, hθ⟩ := thetaOf_spec hL hR
  have hbal := balance hθ
  refine ⟨sigStar_strat hθ0 hθ1 hbal, payoff_sigStar_gamM hb hm0 hm hθ0 hθ1 hbal,
    fun γ hγ => ?_⟩
  rw [← payoff_sigStar_gamM hb hm0 hm hθ0 hθ1 hbal]
  exact sigStar_ge hθ0 hθ1 hbal hγ

/-- `v` is the total value of the game, `n(n-1)V(n,b)`: the first player has a strategy that wins
at least `v`, summed over the deals, against every strategy of the second player, and the second
player has a strategy that concedes at most `v` against every strategy of the first. -/
def IsTotalValue (n b : ℕ) (v : ℚ) : Prop :=
  (∃ σ, IsStrat1 n b σ ∧ ∀ γ, IsStrat2 n b γ → v ≤ payoff n b σ γ) ∧
    ∃ γ, IsStrat2 n b γ ∧ ∀ σ, IsStrat1 n b σ → payoff n b σ γ ≤ v

/-- The total value is unique. -/
lemma IsTotalValue.unique {v v' : ℚ} (h : IsTotalValue n b v) (h' : IsTotalValue n b v') :
    v = v' := by
  obtain ⟨⟨σ, hσ, h1⟩, γ, hγ, h2⟩ := h
  obtain ⟨⟨σ', hσ', h1'⟩, γ', hγ', h2'⟩ := h'
  exact le_antisymm ((h1 γ' hγ').trans (h2' σ hσ)) ((h1' γ hγ).trans (h2 σ' hσ'))

/-- **Theorem `thm:value`** (certificate form).  Let `b ≥ 1`.  `W_{n,b}` attains its least value
on `[0, 3n]` at some `m₀`.  The first player's strategy `sigOpt n b m₀` wins at least
`W_{n,b}(m₀)`, summed over the deals, against every strategy of the second player.  For every
minimiser `m ∈ [0, 3n]`, the second player's strategy `gamM n m`, which calls each bet `s` with the
`m/(s+2)` highest cards and the next card with probability the fractional part of `m/(s+2)`,
concedes at most `W_{n,b}(m₀)` against every strategy of the first player, and the two strategies
form an equilibrium.  So `min_{[0,3n]} W_{n,b}` is the total value `n(n-1)V(n,b)`, and `gamM n m`
is optimal at every minimiser `m`.  (Convexity and piecewise linearity: `Newman.thm1_convex`,
`Newman.Wn_eq_hinge`; the best bet: `Newman.best_bet`.) -/
theorem thm_value (hb : 1 ≤ b) :
    ∃ m₀ ∈ Set.Icc (0 : ℚ) (3 * n), IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m₀) ∧
      IsStrat1 n b (sigOpt n b m₀) ∧
      (∀ γ, IsStrat2 n b γ → Wn n b m₀ ≤ payoff n b (sigOpt n b m₀) γ) ∧
      IsTotalValue n b (Wn n b m₀) ∧
      ∀ m ∈ Set.Icc (0 : ℚ) (3 * n), IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m) →
        IsStrat2 n b (gamM n m) ∧
        (∀ σ, IsStrat1 n b σ → payoff n b σ (gamM n m) ≤ Wn n b m₀) ∧
        IsEquilibrium n b (sigOpt n b m₀) (gamM n m) := by
  obtain ⟨m₀, hm₀, hmin⟩ := exists_min_Wn n b
  obtain ⟨hσ, -, hguar⟩ := guarantee hb hm₀.1 hm₀.2 (global_min hmin)
  have hconc : ∀ m ∈ Set.Icc (0 : ℚ) (3 * n),
      IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m) →
      ∀ σ, IsStrat1 n b σ → payoff n b σ (gamM n m) ≤ Wn n b m₀ := by
    intro m hm hl σ hσ'
    rw [hmin.unique hl, ← BR_gamM hb hm.1 hm.2]
    exact payoff_le_BR _ hσ'
  refine ⟨m₀, hm₀, hmin, hσ, hguar,
    ⟨⟨_, hσ, hguar⟩, gamM n m₀, gamM_strat m₀, hconc m₀ hm₀ hmin⟩, fun m hm hl => ?_⟩
  refine ⟨gamM_strat m, hconc m hm hl, hσ, gamM_strat m, fun σ' hσ' => ?_, fun γ' hγ' => ?_⟩
  · exact (hconc m hm hl σ' hσ').trans (hguar _ (gamM_strat m))
  · exact (hconc m hm hl _ hσ).trans (hguar γ' hγ')

/-- **Theorem `thm:value`**, the formula: for `b ≥ 1`, `v` is the total value `n(n-1)V(n,b)` of
the game if and only if `v = min_{0 ≤ m ≤ 3n} W_{n,b}(m)`. -/
theorem isTotalValue_iff (hb : 1 ≤ b) (v : ℚ) :
    IsTotalValue n b v ↔ IsLeast (Wn n b '' Set.Icc 0 (3 * n)) v := by
  obtain ⟨m₀, -, hmin, -, -, hval, -⟩ := thm_value (n := n) hb
  constructor
  · intro h; rw [h.unique hval]; exact hmin
  · intro h; rw [h.unique hmin]; exact hval

/-- A strategy of the second player is optimal (concedes at most the total value) if and only if
the most that the first player can win against it is `min W_{n,b}`; in particular `gamM n m` is
optimal at every minimiser `m ∈ [0, 3n]`. -/
theorem optimal2_iff (hb : 1 ≤ b) {v : ℚ} (hv : IsTotalValue n b v) {γ : ℕ → ℕ → ℚ}
    (hγ : IsStrat2 n b γ) :
    (∀ σ, IsStrat1 n b σ → payoff n b σ γ ≤ v) ↔ BR n b γ = v := by
  have hl := (isTotalValue_iff hb v).1 hv
  have hlb : IsLeast (brValues n b) v := (isLeast_brValues_iff hb v).2 hl
  constructor
  · intro h
    obtain ⟨σ, hσ, -, hp⟩ := exists_pure_BR (n := n) (b := b) γ
    exact le_antisymm (hp ▸ h σ hσ) (hlb.2 ⟨γ, hγ, rfl⟩)
  · intro h σ hσ
    rw [← h]; exact payoff_le_BR _ hσ

end KNGaps.NewmanValue
