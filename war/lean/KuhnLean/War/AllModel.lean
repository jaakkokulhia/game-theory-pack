import Mathlib

/-!
# The finite war of attrition `Γ(V, x, α)`: the model and Lemma `lem:diff`

The game of Section `sec:model` of *Equilibria of the Finite War of Attrition*.

* The times are `X = {0, …, x}`, represented by `Fin (x + 1)`.
* `u V α t s` is the payoff (`eq:u`) of a player who quits at `t` against `s`:
  `V - s` if `t > s`, `α V - t` if `t = s`, and `-t` if `t < s`. Its arguments are natural numbers.
* `IsMixed q`: `q : Fin (x + 1) → ℝ` is a mixed strategy, a probability vector over `X`.
* `tail q j` is the tail `Q_j = ∑_{s ≥ j} q_s`, for every natural number `j`; for a mixed
  strategy `Q_0 = 1` and `Q_{x+1} = 0`.
* `U V α q t` is `U_q(t) = ∑_s q_s u(t, s)`, the payoff of the time `t` against `q`.
* `payoff V α p q = ∑_t ∑_s p_t q_s u(t, s)` is the expected payoff of a player who uses `p`
  against `q`. In the profile `(p, q)` player 1 receives `payoff V α p q`, and player 2, by the
  symmetry of the game, `payoff V α q p`.
* `IsNash V α p q`: the pair `(p, q)` is a Nash equilibrium in mixed strategies: `p` and `q` are
  mixed strategies, and each is a best reply to the other against every mixed strategy.
* `pureStrat t` is the pure strategy `t`, the probability vector with `1` at `t`.
* `IsBestReply V α q p`: every time in the support of `p` maximises `U_q` over `X`.

Main results:
* `lem_diff`: Lemma `lem:diff`, both formulas.
* `isNash_iff`: `(p, q)` is a Nash equilibrium if and only if every time in the support of each
  strategy is a best reply, among the pure strategies, to the other strategy.
* `isNash_iff_pure`: equivalently, no pure strategy is a profitable deviation.
-/

open Finset

namespace War.AllModel

variable {x : ℕ}

/-- The payoff `u(t, s)` of equation (`eq:u`): `V - s` if `t > s`, `α V - t` if `t = s`,
`-t` if `t < s`. -/
def u (V α : ℝ) (t s : ℕ) : ℝ :=
  if s < t then V - s else if t = s then α * V - t else -t

/-- A mixed strategy: a probability vector over `X = {0, …, x}`. -/
def IsMixed (q : Fin (x + 1) → ℝ) : Prop :=
  (∀ t, 0 ≤ q t) ∧ ∑ t, q t = 1

/-- The tail `Q_j = ∑_{s ≥ j} q_s`. -/
def tail (q : Fin (x + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ s ∈ univ.filter (fun s : Fin (x + 1) => j ≤ (s : ℕ)), q s

/-- `U_q(t) = ∑_s q_s u(t, s)`: the payoff of the time `t` against the mixed strategy `q`. -/
def U (V α : ℝ) (q : Fin (x + 1) → ℝ) (t : ℕ) : ℝ :=
  ∑ s, q s * u V α t s

/-- The expected payoff `∑_t ∑_s p_t q_s u(t, s)` of a player who uses `p` against `q`. -/
def payoff (V α : ℝ) (p q : Fin (x + 1) → ℝ) : ℝ :=
  ∑ t, ∑ s, p t * q s * u V α t s

/-- A Nash equilibrium `(p, q)` in mixed strategies. Player 1 uses `p` and receives
`payoff V α p q`; player 2 uses `q` and receives `payoff V α q p`. Each strategy is a best reply
to the other against every mixed strategy. -/
def IsNash (V α : ℝ) (p q : Fin (x + 1) → ℝ) : Prop :=
  IsMixed p ∧ IsMixed q ∧
    (∀ p' : Fin (x + 1) → ℝ, IsMixed p' → payoff V α p' q ≤ payoff V α p q) ∧
    (∀ q' : Fin (x + 1) → ℝ, IsMixed q' → payoff V α q' p ≤ payoff V α q p)

/-- The pure strategy `t`. -/
def pureStrat (t : Fin (x + 1)) : Fin (x + 1) → ℝ :=
  fun s => if s = t then 1 else 0

/-- `p` is a best reply to `q` in the sense of supports: every time `t` with `p_t > 0`
maximises `U_q` over `X`. -/
def IsBestReply (V α : ℝ) (q p : Fin (x + 1) → ℝ) : Prop :=
  ∀ t : Fin (x + 1), 0 < p t → ∀ t' : Fin (x + 1), U V α q t' ≤ U V α q t

/-! ### Elementary facts -/

theorem payoff_eq (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    payoff V α p q = ∑ t, p t * U V α q t := by
  unfold payoff U
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem isMixed_pureStrat (t : Fin (x + 1)) : IsMixed (pureStrat t) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold pureStrat
    split_ifs <;> norm_num
  · simp [pureStrat]

theorem sum_pureStrat_mul (t : Fin (x + 1)) (f : Fin (x + 1) → ℝ) :
    ∑ s, pureStrat t s * f s = f t := by
  simp [pureStrat]

theorem U_pureStrat (V α : ℝ) (s : Fin (x + 1)) (t : ℕ) : U V α (pureStrat s) t = u V α t s := by
  unfold U
  rw [sum_pureStrat_mul s (fun r => u V α t r)]

theorem payoff_pureStrat (V α : ℝ) (t : Fin (x + 1)) (q : Fin (x + 1) → ℝ) :
    payoff V α (pureStrat t) q = U V α q t := by
  rw [payoff_eq, sum_pureStrat_mul t (fun r => U V α q r)]

theorem exists_pos {p : Fin (x + 1) → ℝ} (hp : IsMixed p) : ∃ t, 0 < p t := by
  by_contra hcon
  push Not at hcon
  have : ∑ t, p t = 0 := Finset.sum_eq_zero fun t _ => le_antisymm (hcon t) (hp.1 t)
  rw [hp.2] at this
  norm_num at this

theorem le_one {p : Fin (x + 1) → ℝ} (hp : IsMixed p) (t : Fin (x + 1)) : p t ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun s _ => hp.1 s) (mem_univ t)

/-- For a mixed strategy `p`, being a best reply against every mixed strategy is the support
condition `IsBestReply`. -/
theorem bestReply_iff (V α : ℝ) {p q : Fin (x + 1) → ℝ} (hp : IsMixed p) :
    (∀ p' : Fin (x + 1) → ℝ, IsMixed p' → payoff V α p' q ≤ payoff V α p q) ↔
      IsBestReply V α q p := by
  constructor
  · intro h t ht t'
    obtain ⟨m, -, hm⟩ :=
      Finset.exists_max_image univ (fun r : Fin (x + 1) => U V α q r) univ_nonempty
    have h1 : U V α q m ≤ ∑ s, p s * U V α q s := by
      have := h (pureStrat m) (isMixed_pureStrat m)
      rwa [payoff_pureStrat, payoff_eq] at this
    have hnn : ∀ s ∈ (univ : Finset (Fin (x + 1))), 0 ≤ p s * (U V α q m - U V α q s) :=
      fun s _ => mul_nonneg (hp.1 s) (sub_nonneg.2 (hm s (mem_univ s)))
    have h3 : ∑ s, p s * (U V α q m - U V α q s) = U V α q m - ∑ s, p s * U V α q s := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    have h2 : ∑ s, p s * (U V α q m - U V α q s) = 0 := by
      have h4 : 0 ≤ ∑ s, p s * (U V α q m - U V α q s) := Finset.sum_nonneg hnn
      linarith
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h2 t (mem_univ t)
    have h6 : U V α q m - U V α q t = 0 := by
      rcases mul_eq_zero.1 h5 with h7 | h7
      · linarith
      · exact h7
    have := hm t' (mem_univ t')
    linarith
  · intro h p' hp'
    obtain ⟨t0, ht0⟩ := exists_pos hp
    have hpq : payoff V α p q = U V α q t0 := by
      rw [payoff_eq]
      have e : ∀ t, p t * U V α q t = p t * U V α q t0 := by
        intro t
        rcases (hp.1 t).lt_or_eq with h' | h'
        · rw [le_antisymm (h t0 ht0 t) (h t h' t0)]
        · rw [← h']
          ring
      simp_rw [e, ← Finset.sum_mul, hp.2, one_mul]
    rw [hpq, payoff_eq]
    calc ∑ t, p' t * U V α q t ≤ ∑ t, p' t * U V α q t0 :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t0 ht0 t) (hp'.1 t)
      _ = U V α q t0 := by rw [← Finset.sum_mul, hp'.2, one_mul]

/-- A pair `(p, q)` is a Nash equilibrium if and only if every time in the support of `p` is a
best reply to `q` and every time in the support of `q` is a best reply to `p`. -/
theorem isNash_iff (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    IsNash V α p q ↔ IsMixed p ∧ IsMixed q ∧ IsBestReply V α q p ∧ IsBestReply V α p q := by
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    exact ⟨hp, hq, (bestReply_iff V α hp).1 h1, (bestReply_iff V α hq).1 h2⟩
  · rintro ⟨hp, hq, h1, h2⟩
    exact ⟨hp, hq, (bestReply_iff V α hp).2 h1, (bestReply_iff V α hq).2 h2⟩

/-- A pair `(p, q)` is a Nash equilibrium if and only if no pure strategy is a profitable
deviation for either player. -/
theorem isNash_iff_pure (V α : ℝ) (p q : Fin (x + 1) → ℝ) :
    IsNash V α p q ↔ IsMixed p ∧ IsMixed q ∧
      (∀ t : Fin (x + 1), payoff V α (pureStrat t) q ≤ payoff V α p q) ∧
      (∀ s : Fin (x + 1), payoff V α (pureStrat s) p ≤ payoff V α q p) := by
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    exact ⟨hp, hq, fun t => h1 _ (isMixed_pureStrat t), fun s => h2 _ (isMixed_pureStrat s)⟩
  · rintro ⟨hp, hq, h1, h2⟩
    refine ⟨hp, hq, fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [payoff_eq V α p']
      calc ∑ t, p' t * U V α q t ≤ ∑ t, p' t * payoff V α p q :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (by rw [← payoff_pureStrat]; exact h1 t) (hp'.1 t)
        _ = payoff V α p q := by rw [← Finset.sum_mul, hp'.2, one_mul]
    · rw [payoff_eq V α q']
      calc ∑ t, q' t * U V α p t ≤ ∑ t, q' t * payoff V α q p :=
            Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (by rw [← payoff_pureStrat]; exact h2 t) (hq'.1 t)
        _ = payoff V α q p := by rw [← Finset.sum_mul, hq'.2, one_mul]

/-- If `p` is a best reply to `q` (support condition) and `p` is mixed, the payoff of `p`
against `q` is the payoff of any time in its support. -/
theorem payoff_eq_of_bestReply {V α : ℝ} {p q : Fin (x + 1) → ℝ} (hp : IsMixed p)
    (h : IsBestReply V α q p) {t0 : Fin (x + 1)} (ht0 : 0 < p t0) :
    payoff V α p q = U V α q t0 := by
  rw [payoff_eq]
  have e : ∀ t, p t * U V α q t = p t * U V α q t0 := by
    intro t
    rcases (hp.1 t).lt_or_eq with h' | h'
    · rw [le_antisymm (h t0 ht0 t) (h t h' t0)]
    · rw [← h']
      ring
  simp_rw [e, ← Finset.sum_mul, hp.2, one_mul]

/-! ### Tails -/

theorem tail_zero {q : Fin (x + 1) → ℝ} (hq : IsMixed q) : tail q 0 = 1 := by
  unfold tail
  simp [hq.2]

theorem tail_eq_zero {q : Fin (x + 1) → ℝ} {j : ℕ}
    (h : ∀ s : Fin (x + 1), j ≤ (s : ℕ) → q s = 0) : tail q j = 0 :=
  Finset.sum_eq_zero fun s hs => h s (Finset.mem_filter.1 hs).2

theorem le_tail {q : Fin (x + 1) → ℝ} (hq : ∀ s, 0 ≤ q s) {j : ℕ} {b : Fin (x + 1)}
    (hb : j ≤ (b : ℕ)) : q b ≤ tail q j :=
  Finset.single_le_sum (fun s _ => hq s) (Finset.mem_filter.2 ⟨mem_univ _, hb⟩)

theorem tail_eq_self {q : Fin (x + 1) → ℝ} {a : Fin (x + 1)}
    (h : ∀ s : Fin (x + 1), a < s → q s = 0) : tail q a = q a := by
  unfold tail
  rw [Finset.sum_eq_single a]
  · intro s hs hne
    refine h s (Fin.lt_def.2 (lt_of_le_of_ne (Finset.mem_filter.1 hs).2 ?_))
    intro e
    exact hne (Fin.ext e.symm)
  · intro ha
    exact absurd (Finset.mem_filter.2 ⟨mem_univ _, le_rfl⟩) ha

/-! ### Lemma `lem:diff` -/

/-- The payoff written with indicators: `u(t, s) = V [s < t] + α V [s = t] - min(t, s)`. -/
theorem u_eq (V α : ℝ) (t s : ℕ) :
    u V α t s = V * (if s < t then 1 else 0) + α * V * (if s = t then 1 else 0)
      - ((min t s : ℕ) : ℝ) := by
  unfold u
  rcases lt_trichotomy s t with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right h.ne, min_eq_right h.le]
    ring
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), min_eq_left h.le]
    ring

/-- `∑_s q_s min(t, s) = ∑_{j=1}^t Q_j`. -/
theorem sum_min_eq (q : Fin (x + 1) → ℝ) (t : ℕ) :
    ∑ s, q s * ((min t (s : ℕ) : ℕ) : ℝ) = ∑ j ∈ Icc 1 t, tail q j := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih]
    unfold tail
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : n + 1 ≤ (s : ℕ)
    · rw [ite_eq_left h, min_eq_left h, min_eq_left (by omega : n ≤ (s : ℕ))]
      push_cast
      ring
    · rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega)]
      ring

/-- Lemma `lem:diff`, first formula: `U_q(t) = V (1 - Q_t) + α V q_t - ∑_{j=1}^t Q_j`. -/
theorem lem_diff_U (V α : ℝ) {q : Fin (x + 1) → ℝ} (hq : IsMixed q) (t : Fin (x + 1)) :
    U V α q t = V * (1 - tail q t) + α * V * q t - ∑ j ∈ Icc 1 (t : ℕ), tail q j := by
  have h1 : ∑ s, q s * (if (s : ℕ) < t then (1 : ℝ) else 0) = 1 - tail q t := by
    have e : ∑ s, q s = ∑ s, q s * (if (s : ℕ) < t then (1 : ℝ) else 0) + tail q t := by
      unfold tail
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : (s : ℕ) < t
      · rw [ite_eq_left h, ite_eq_right (by omega)]
        ring
      · rw [ite_eq_right h, ite_eq_left (by omega)]
        ring
    rw [hq.2] at e
    linarith
  have h2 : ∑ s, q s * (if (s : ℕ) = t then (1 : ℝ) else 0) = q t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      rw [ite_eq_right (fun h => hs (Fin.ext h))]
      ring
    · simp
  have e : U V α q t = V * ∑ s, q s * (if (s : ℕ) < t then (1 : ℝ) else 0)
      + α * V * ∑ s, q s * (if (s : ℕ) = t then (1 : ℝ) else 0)
      - ∑ s, q s * ((min (t : ℕ) (s : ℕ) : ℕ) : ℝ) := by
    unfold U
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [u_eq]
    ring
  rw [e, h1, h2, sum_min_eq]

/-- The difference of consecutive payoffs against a pure time:
`u(t+1, n) - u(t, n) = (1 - α) V [n = t] + α V [n = t + 1] - [n ≥ t + 1]`. -/
theorem u_succ_sub (V α : ℝ) (t n : ℕ) :
    u V α (t + 1) n - u V α t n =
      (1 - α) * V * (if n = t then 1 else 0) + α * V * (if n = t + 1 then 1 else 0)
        - (if t + 1 ≤ n then 1 else 0) := by
  unfold u
  rcases lt_trichotomy n t with h | rfl | h
  · split_ifs <;> first | omega | ring
  · split_ifs <;> first | omega | ring
  · rcases (show n = t + 1 ∨ t + 2 ≤ n by omega) with rfl | h'
    · split_ifs <;> first | omega | (push_cast; ring)
    · split_ifs <;> first | omega | (push_cast; ring)

/-- The difference of consecutive payoffs, for every vector `q` and every natural number `t`,
with the entries of `q` at `t` and `t + 1` written as sums (they vanish outside `X`). -/
theorem U_succ_sub (V α : ℝ) (q : Fin (x + 1) → ℝ) (t : ℕ) :
    U V α q (t + 1) - U V α q t =
      (1 - α) * V * ∑ s, q s * (if (s : ℕ) = t then (1 : ℝ) else 0)
        + α * V * ∑ s, q s * (if (s : ℕ) = t + 1 then (1 : ℝ) else 0) - tail q (t + 1) := by
  have e1 : tail q (t + 1) = ∑ s, q s * (if t + 1 ≤ (s : ℕ) then (1 : ℝ) else 0) := by
    unfold tail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [e1]
  unfold U
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_sub, u_succ_sub]
  ring

/-- Lemma `lem:diff`, second formula: for `t < x`,
`U_q(t+1) - U_q(t) = (1 - α) V q_t + α V q_{t+1} - Q_{t+1}`. -/
theorem lem_diff_succ (V α : ℝ) (q : Fin (x + 1) → ℝ) (t : ℕ) (ht : t < x) :
    U V α q (t + 1) - U V α q t =
      (1 - α) * V * q ⟨t, by omega⟩ + α * V * q ⟨t + 1, by omega⟩ - tail q (t + 1) := by
  rw [U_succ_sub]
  have e : ∀ r : ℕ, ∀ hr : r < x + 1,
      ∑ s, q s * (if (s : ℕ) = r then (1 : ℝ) else 0) = q ⟨r, hr⟩ := by
    intro r hr
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro s _ hs
      rw [ite_eq_right (fun h => hs (Fin.ext h))]
      ring
    · simp
  rw [e t (by omega), e (t + 1) (by omega)]

/-- Lemma `lem:diff`: for every mixed strategy `q` and every `t ∈ X`,
`U_q(t) = V (1 - Q_t) + α V q_t - ∑_{j=1}^t Q_j`, and for `t < x`,
`U_q(t+1) - U_q(t) = (1 - α) V q_t + α V q_{t+1} - Q_{t+1}`. -/
theorem lem_diff (V α : ℝ) {q : Fin (x + 1) → ℝ} (hq : IsMixed q) :
    (∀ t : Fin (x + 1),
      U V α q t = V * (1 - tail q t) + α * V * q t - ∑ j ∈ Icc 1 (t : ℕ), tail q j) ∧
    (∀ (t : ℕ) (ht : t < x), U V α q (t + 1) - U V α q t =
      (1 - α) * V * q ⟨t, by omega⟩ + α * V * q ⟨t + 1, by omega⟩ - tail q (t + 1)) :=
  ⟨lem_diff_U V α hq, lem_diff_succ V α q⟩

end War.AllModel
