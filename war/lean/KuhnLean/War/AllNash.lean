import KuhnLean.War.AllModel

/-!
# Theorem `thm:all`: all Nash equilibria of `Γ(V, x, α)` for `V > 1` and `α V ∉ ℤ`

Theorem `thm:all` of *Equilibria of the Finite War of Attrition*: for `V > 1` and `α V` not an
integer, a pair `(p, q)` of mixed strategies is a Nash equilibrium if and only if it is the
symmetric equilibrium of Theorem `thm:sym`, or `p` puts probability 1 on `0` and `q` is a
distribution on `{1, …, x}` with (`eq:deter`), or the same holds with the players exchanged.

Here "the symmetric equilibrium of Theorem `thm:sym`" is replaced by "`p = q` and `(p, p)` is an
equilibrium"; Theorem `thm:sym` (another task) shows that there is exactly one such `p`.

Main results (the hypotheses are `V > 1`, `0 ≤ α ≤ 1/2` and `α V ∉ ℤ`; every `x ≥ 0` is allowed,
the paper's `x ≥ 1` included):
* `thm_all`: the characterisation, with `IsConcession` for the second alternative.
* `thm_all_consequences`: every equilibrium is symmetric or ends at time 0 with the concession of
  one player, and the equilibrium payoffs are those of a symmetric equilibrium, `(V, 0)` and
  `(0, V)`.
* `thm_all_sym`: the same two statements with Theorem `thm:sym` entered as an explicit hypothesis
  (`pstar` is the unique symmetric equilibrium), in the words of the paper.
* `concession_exists_iff`: (an addition) for `x ≥ 1` concession equilibria exist if and only if
  `α V ≤ x`; so under the hypotheses of `thm:all` the payoffs `(V, 0)` and `(0, V)` occur exactly
  when `α V < x`.
* `reach_horizon`: the backward-induction step, for `V > 0`: if `α V ∉ ℤ`, every equilibrium in
  which both players put positive probability on the horizon is symmetric.

The proof of the "only if" direction follows the paper, written in the normal form. Let `a` and
`b` be the last times in the supports of `p` and `q`.
* If `a = b = x`, both players reach the horizon with positive probability. Backward induction
  (`reach_horizon`, by induction on the horizon, with the continuation after time 0 as the game
  with horizon `x - 1`) shows `p = q`. The induction carries the equilibrium payoff, which is
  positive and not an integer, so that every stage game has `w ≠ 0`.
* If `a = b < x`, the time `a + 1` is better than `a` for player 1: impossible.
* If `a < b`, player 2 never quits at `a`; if `a ≥ 1`, then with `V > 1` player 2 never quits at
  `a - 1`, and then `a` is worse than `a - 1` for player 1: impossible. So `a = 0`.
-/

open Finset War.AllModel

namespace War.AllNash

/-! ### The continuation after time 0 -/

section Shift

variable {n : ℕ}

theorem u_succ_succ (V α : ℝ) (t s : ℕ) : u V α (t + 1) (s + 1) = u V α t s - 1 := by
  unfold u
  split_ifs <;> first | omega | (push_cast; ring)

theorem U_zero (V α : ℝ) (q : Fin (n + 1 + 1) → ℝ) : U V α q 0 = α * V * q 0 := by
  unfold U
  rw [Fin.sum_univ_succ]
  have h : ∀ s : Fin (n + 1), u V α 0 (s.succ : ℕ) = 0 := by
    intro s
    unfold u
    rw [Fin.val_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  simp only [h, mul_zero, Finset.sum_const_zero, add_zero]
  simp [u]
  ring

theorem U_succ (V α : ℝ) (q : Fin (n + 1 + 1) → ℝ) (t : ℕ) :
    U V α q (t + 1) = V * q 0 + ∑ s : Fin (n + 1), q s.succ * (u V α t s - 1) := by
  unfold U
  rw [Fin.sum_univ_succ]
  congr 1
  · have h : u V α (t + 1) ((0 : Fin (n + 1 + 1)) : ℕ) = V := by
      simp [u]
    rw [h]
    ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.val_succ, u_succ_succ]

/-- The strategy conditional on staying beyond time 0, shifted by one period: a strategy in the
game with horizon `n`. -/
noncomputable def cont (q : Fin (n + 1 + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun s => q s.succ / ∑ r : Fin (n + 1), q r.succ

theorem U_succ_cont (V α : ℝ) (q : Fin (n + 1 + 1) → ℝ)
    (hQ : ∑ r : Fin (n + 1), q r.succ ≠ 0) (t : ℕ) :
    U V α q (t + 1) = V * q 0 + (∑ r : Fin (n + 1), q r.succ) * (U V α (cont q) t - 1) := by
  rw [U_succ]
  congr 1
  have h1 : ∑ s : Fin (n + 1), q s.succ * (u V α t s - 1) =
      ∑ s : Fin (n + 1), q s.succ * u V α t s - ∑ r : Fin (n + 1), q r.succ := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have h2 : (∑ r : Fin (n + 1), q r.succ) * U V α (cont q) t =
      ∑ s : Fin (n + 1), q s.succ * u V α t s := by
    unfold U cont
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h1, mul_sub, h2, mul_one]

theorem isMixed_cont {p : Fin (n + 1 + 1) → ℝ} (hp : IsMixed p)
    (hP : 0 < ∑ r : Fin (n + 1), p r.succ) : IsMixed (cont p) := by
  refine ⟨fun s => div_nonneg (hp.1 _) hP.le, ?_⟩
  unfold cont
  rw [← Finset.sum_div, div_self hP.ne']

theorem eq_mul_cont (p : Fin (n + 1 + 1) → ℝ) (hP : 0 < ∑ r : Fin (n + 1), p r.succ)
    (s : Fin (n + 1)) : p s.succ = (∑ r : Fin (n + 1), p r.succ) * cont p s := by
  unfold cont
  field_simp

/-- In an equilibrium in which both players stay beyond time 0 with positive probability, the
continuation is an equilibrium of the game with horizon `n`. -/
theorem bestReply_cont {V α : ℝ} {p q : Fin (n + 1 + 1) → ℝ}
    (hP : 0 < ∑ r : Fin (n + 1), p r.succ) (hQ : 0 < ∑ r : Fin (n + 1), q r.succ)
    (h : IsBestReply V α q p) : IsBestReply V α (cont q) (cont p) := by
  intro t ht t'
  have ht' : 0 < p t.succ := by
    rw [eq_mul_cont p hP t]
    exact mul_pos hP ht
  have h1 := h t.succ ht' t'.succ
  rw [Fin.val_succ, Fin.val_succ, U_succ_cont V α q hQ.ne', U_succ_cont V α q hQ.ne'] at h1
  have h2 : (∑ r : Fin (n + 1), q r.succ) * (U V α (cont q) t' - 1) ≤
      (∑ r : Fin (n + 1), q r.succ) * (U V α (cont q) t - 1) := by linarith
  have h3 := le_of_mul_le_mul_left h2 hQ
  linarith

end Shift

/-! ### Both players reach the horizon -/

theorem not_int_of_pos_of_lt_one {v : ℝ} (h0 : 0 < v) (h1 : v < 1) : ∀ z : ℤ, v ≠ z := by
  intro z hz
  rw [hz] at h0 h1
  have a : (0 : ℤ) < z := by exact_mod_cast h0
  have b : z < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Backward induction when both players reach the horizon. For `α V ∉ ℤ`, every equilibrium
`(p, q)` of the game with horizon `n` in which both players put positive probability on the
horizon `n` is symmetric, and its payoff `U_q(n)` is positive and not an integer. -/
theorem reach_horizon {V α : ℝ} (hV : 0 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hαV : ∀ z : ℤ, α * V ≠ z) :
    ∀ (n : ℕ) (p q : Fin (n + 1) → ℝ), IsMixed p → IsMixed q →
      IsBestReply V α q p → IsBestReply V α p q →
      0 < p (Fin.last n) → 0 < q (Fin.last n) →
      p = q ∧ 0 < U V α q n ∧ ∀ z : ℤ, U V α q n ≠ z := by
  have hpos : 0 < α * V := by
    rcases (mul_nonneg hα0 hV.le).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; simp) (hαV 0)
  have hαV2 : α * V ≤ V / 2 := by nlinarith
  intro n
  induction n with
  | zero =>
    intro p q hp hq _ _ _ _
    have hp0 : p 0 = 1 := by simpa using hp.2
    have hq0 : q 0 = 1 := by simpa using hq.2
    have hpq : p = q := by
      funext i
      have hi : i = 0 := Fin.ext (by simp)
      rw [hi, hp0, hq0]
    have hU : U V α q ((0 : ℕ)) = α * V := by
      simp [U, u, hq0]
    refine ⟨hpq, ?_, ?_⟩
    · rw [hU]
      exact hpos
    · rw [hU]
      exact hαV
  | succ n ih =>
    intro p q hp hq hbp hbq hpl hql
    have hP1 : ∑ r : Fin (n + 1), p r.succ = 1 - p 0 := by
      have := hp.2
      rw [Fin.sum_univ_succ] at this
      linarith
    have hQ1 : ∑ r : Fin (n + 1), q r.succ = 1 - q 0 := by
      have := hq.2
      rw [Fin.sum_univ_succ] at this
      linarith
    have hPpos : 0 < ∑ r : Fin (n + 1), p r.succ :=
      lt_of_lt_of_le hpl (Finset.single_le_sum (f := fun r : Fin (n + 1) => p r.succ)
        (fun r _ => hp.1 r.succ) (mem_univ (Fin.last n)))
    have hQpos : 0 < ∑ r : Fin (n + 1), q r.succ :=
      lt_of_lt_of_le hql (Finset.single_le_sum (f := fun r : Fin (n + 1) => q r.succ)
        (fun r _ => hq.1 r.succ) (mem_univ (Fin.last n)))
    -- the continuation after time 0 is an equilibrium of the game with horizon `n`
    have hl1 : 0 < cont p (Fin.last n) := div_pos hpl hPpos
    have hl2 : 0 < cont q (Fin.last n) := div_pos hql hQpos
    obtain ⟨h11, hWpos, hWint⟩ := ih (cont p) (cont q) (isMixed_cont hp hPpos)
      (isMixed_cont hq hQpos) (bestReply_cont hPpos hQpos hbp) (bestReply_cont hQpos hPpos hbq)
      hl1 hl2
    -- the stage game at time 0
    have hUq := U_succ_cont V α q hQpos.ne' n
    have hUp := U_succ_cont V α p hPpos.ne' n
    rw [h11] at hUp
    rw [hQ1] at hUq
    rw [hP1] at hUp
    have hUq0 := U_zero V α q
    have hUp0 := U_zero V α p
    have hx1 : U V α q 0 ≤ U V α q (n + 1) := by
      have := hbp (Fin.last (n + 1)) hpl 0
      simpa using this
    have hx2 : U V α p 0 ≤ U V α p (n + 1) := by
      have := hbq (Fin.last (n + 1)) hql 0
      simpa using this
    have hz1 : 0 < p 0 → U V α q (n + 1) ≤ U V α q 0 := fun h => by
      have := hbp 0 h (Fin.last (n + 1))
      simpa using this
    have hz2 : 0 < q 0 → U V α p (n + 1) ≤ U V α p 0 := fun h => by
      have := hbq 0 h (Fin.last (n + 1))
      simpa using this
    rw [hUq, hUq0] at hx1 hz1
    rw [hUp, hUp0] at hx2 hz2
    set W := U V α (cont q) n with hW
    have hW1 : W ≠ 1 := fun h => hWint 1 (by rw [h]; norm_num)
    have hp0 := hp.1 0
    have hq0 := hq.1 0
    have hp0' := le_one hp 0
    have hq0' := le_one hq 0
    have key : p 0 = q 0 ∧ 0 < U V α q (n + 1) ∧ ∀ z : ℤ, U V α q (n + 1) ≠ z := by
      rw [hUq]
      rcases lt_or_gt_of_ne hW1 with hlt | hgt
      · -- `w = W - 1 < 0`: both quit at time 0 with the same positive probability
        have hq0pos : 0 < q 0 := by
          rcases hq0.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h] at hx1
            linarith
        have hp0pos : 0 < p 0 := by
          rcases hp0.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h] at hx2
            linarith
        have e1 := le_antisymm (hz1 hp0pos) hx1
        have e2 := le_antisymm (hz2 hq0pos) hx2
        have hpq0 : p 0 = q 0 := by
          have h3 : ((1 - α) * V - (W - 1)) * (p 0 - q 0) = 0 := by
            linear_combination e2 - e1
          have h4 : (1 - α) * V - (W - 1) ≠ 0 := by
            have : 0 < (1 - α) * V - (W - 1) := by linarith
            exact this.ne'
          have := (mul_eq_zero.1 h3).resolve_left h4
          linarith
        have hv : V * q 0 + (1 - q 0) * (W - 1) = α * V * q 0 := e1
        have hv0 : 0 < α * V * q 0 := mul_pos hpos hq0pos
        have hv1 : α * V * q 0 < 1 := by
          have h5 : 0 ≤ (1 - q 0) * W := mul_nonneg (by linarith) hWpos.le
          have h6 : 0 ≤ (1 - 2 * α) * (V * q 0) := mul_nonneg (by linarith) (mul_nonneg hV.le hq0)
          linarith
        refine ⟨hpq0, ?_, ?_⟩
        · rw [hv]
          exact hv0
        · rw [hv]
          exact not_int_of_pos_of_lt_one hv0 hv1
      · -- `w = W - 1 > 0`: nobody quits at time 0
        have hst : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 < (1 - α) * V * r + (1 - r) * (W - 1) := by
          intro r hr0 hr1
          rcases hr0.lt_or_eq with h | h
          · have h1 : 0 < (1 - α) * V * r := mul_pos (mul_pos (by linarith) hV) h
            have h2 : 0 ≤ (1 - r) * (W - 1) := mul_nonneg (by linarith) (by linarith)
            linarith
          · rw [← h]
            linarith
        have hp00 : p 0 = 0 := by
          by_contra hne
          have := hz1 (lt_of_le_of_ne hp0 (Ne.symm hne))
          have := hst (q 0) hq0 hq0'
          linarith
        have hq00 : q 0 = 0 := by
          by_contra hne
          have := hz2 (lt_of_le_of_ne hq0 (Ne.symm hne))
          have := hst (p 0) hp0 hp0'
          linarith
        refine ⟨by rw [hp00, hq00], ?_, ?_⟩
        · rw [hq00]
          linarith
        · rw [hq00]
          intro z hz
          apply hWint (z + 1)
          push_cast
          linarith
    refine ⟨?_, key.2⟩
    funext i
    refine Fin.cases ?_ (fun s => ?_) i
    · exact key.1
    · rw [eq_mul_cont p hPpos s, eq_mul_cont q hQpos s, hP1, hQ1, key.1, h11]

/-! ### The last times in the supports -/

section Last

variable {x : ℕ}

theorem exists_last {p : Fin (x + 1) → ℝ} (hp : IsMixed p) :
    ∃ a : Fin (x + 1), 0 < p a ∧ ∀ s : Fin (x + 1), a < s → p s = 0 := by
  have hne : (univ.filter fun s : Fin (x + 1) => 0 < p s).Nonempty := by
    obtain ⟨t, ht⟩ := exists_pos hp
    exact ⟨t, Finset.mem_filter.2 ⟨mem_univ _, ht⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun s hs => ?_⟩
  by_contra hne'
  have hs' : s ∈ univ.filter fun s : Fin (x + 1) => 0 < p s :=
    Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (hp.1 s) (Ne.symm hne')⟩
  exact absurd (Finset.le_max' _ s hs') (not_le.2 hs)

/-- If the last time in the support of `q` is `a < x`, then against `q` the time `a + 1` is
strictly better than `a`. -/
theorem U_lt_succ_of_last {V α : ℝ} (hV : 0 < V) (hα1 : α ≤ 1 / 2) {q : Fin (x + 1) → ℝ}
    {a : Fin (x + 1)} (hqa : 0 < q a) (hq : ∀ s : Fin (x + 1), a < s → q s = 0)
    (ha : (a : ℕ) < x) : U V α q a < U V α q ((a : ℕ) + 1) := by
  have h := lem_diff_succ V α q a ha
  have h2 : q ⟨(a : ℕ) + 1, by omega⟩ = 0 := hq _ (by rw [Fin.lt_def]; simp)
  have h3 : tail q ((a : ℕ) + 1) = 0 :=
    tail_eq_zero fun s hs => hq s (by rw [Fin.lt_def]; omega)
  rw [h2, h3] at h
  simp only [Fin.eta] at h
  have : 0 < (1 - α) * V * q a := mul_pos (mul_pos (by linarith) hV) hqa
  linarith

/-- If the last time in the support of `p` is `a = c + 1 < x` and `V > 1`, then against `p` the
time `a + 1` is strictly better than `c = a - 1`. -/
theorem U_pred_lt_succ_of_last {V α : ℝ} (hV : 1 < V) (hα1 : α ≤ 1 / 2)
    {p : Fin (x + 1) → ℝ} (hp0 : ∀ s, 0 ≤ p s) {a c : Fin (x + 1)} (hpa : 0 < p a)
    (hp : ∀ s : Fin (x + 1), a < s → p s = 0) (ha : (a : ℕ) < x) (hc : (c : ℕ) + 1 = a) :
    U V α p c < U V α p ((a : ℕ) + 1) := by
  have hd1 := lem_diff_succ V α p c (by omega)
  have hd2 := lem_diff_succ V α p ((c : ℕ) + 1) (by omega)
  have e1 : p ⟨(c : ℕ) + 1, by omega⟩ = p a := congrArg p (Fin.ext hc)
  have e2 : p ⟨(c : ℕ) + 1 + 1, by omega⟩ = 0 := hp _ (by rw [Fin.lt_def]; simp; omega)
  have e3 : tail p ((c : ℕ) + 1 + 1) = 0 :=
    tail_eq_zero fun s hs => hp s (by rw [Fin.lt_def]; omega)
  have e4 : tail p ((c : ℕ) + 1) = p a := by
    rw [hc]
    exact tail_eq_self hp
  rw [e1, e4] at hd1
  rw [e1, e2, e3] at hd2
  simp only [Fin.eta] at hd1
  rw [← hc]
  have h5 : 0 < (V - 1) * p a := mul_pos (by linarith) hpa
  have h6 : 0 ≤ (1 - α) * V * p c :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hp0 c)
  linarith

/-- If `q` puts no mass on `c` and on `a = c + 1`, but positive mass on some `b > a`, then
against `q` the time `a` is strictly worse than `c = a - 1`. -/
theorem U_lt_pred {V α : ℝ} {q : Fin (x + 1) → ℝ} (hq0 : ∀ s, 0 ≤ q s)
    {a b c : Fin (x + 1)} (hc : (c : ℕ) + 1 = a) (hqc : q c = 0) (hqa : q a = 0)
    (hab : a < b) (hqb : 0 < q b) : U V α q a < U V α q c := by
  have hcx : (c : ℕ) < x := by
    have := b.isLt
    rw [Fin.lt_def] at hab
    omega
  have hd := lem_diff_succ V α q c hcx
  have e1 : q ⟨(c : ℕ) + 1, by omega⟩ = q a := congrArg q (Fin.ext hc)
  rw [e1, hqa] at hd
  simp only [Fin.eta] at hd
  rw [hqc] at hd
  have h1 : q b ≤ tail q ((c : ℕ) + 1) := le_tail hq0 (by rw [Fin.lt_def] at hab; omega)
  rw [← hc]
  linarith

/-- If the last time `a` in the support of `p` comes before the last time `b` in the support of
`q`, and `V > 1`, then `p` quits at `0` with probability 1 and `q` does not quit at `0`. -/
theorem concession_of_lt {V α : ℝ} (hV : 1 < V) (hα1 : α ≤ 1 / 2) {p q : Fin (x + 1) → ℝ}
    (hp : IsMixed p) (hq : IsMixed q) (hbp : IsBestReply V α q p) (hbq : IsBestReply V α p q)
    {a b : Fin (x + 1)} (hpa : 0 < p a) (hpa' : ∀ s, a < s → p s = 0) (hqb : 0 < q b)
    (hab : a < b) : p 0 = 1 ∧ q 0 = 0 := by
  have hax : (a : ℕ) < x := by
    have := b.isLt
    rw [Fin.lt_def] at hab
    omega
  -- player 2 never quits at `a`
  have hqa : q a = 0 := by
    by_contra hne
    have hpos : 0 < q a := lt_of_le_of_ne (hq.1 a) (Ne.symm hne)
    have h1 := U_lt_succ_of_last (V := V) (by linarith) hα1 hpa hpa' hax
    have h2 := hbq a hpos ⟨(a : ℕ) + 1, by omega⟩
    simp only at h2
    linarith
  -- `a = 0`
  have ha0 : (a : ℕ) = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ : ∃ c : Fin (x + 1), (c : ℕ) + 1 = a :=
      ⟨⟨(a : ℕ) - 1, by omega⟩, by show (a : ℕ) - 1 + 1 = a; omega⟩
    have h1 := U_pred_lt_succ_of_last hV hα1 hp.1 hpa hpa' hax hc
    have hqc : q c = 0 := by
      by_contra hne'
      have hpos : 0 < q c := lt_of_le_of_ne (hq.1 c) (Ne.symm hne')
      have h2 := hbq c hpos ⟨(a : ℕ) + 1, by omega⟩
      simp only at h2
      linarith
    have h3 := U_lt_pred (V := V) (α := α) hq.1 hc hqc hqa hab hqb
    have h4 := hbp a hpa c
    linarith
  have ha : a = 0 := Fin.ext ha0
  subst ha
  refine ⟨?_, hqa⟩
  have hs : ∑ s, p s = p 0 := by
    rw [Finset.sum_eq_single 0]
    · intro s _ hs
      exact hpa' s (Fin.pos_of_ne_zero hs)
    · simp
  rw [← hs, hp.2]

end Last

/-! ### Theorem `thm:all` -/

section Main

variable {x : ℕ}

/-- Condition (`eq:deter`) on `q`: `V (1 - Q_t) + α V q_t ≤ ∑_{j=1}^t Q_j` for `t = 1, …, x`. -/
def Deter (V α : ℝ) (q : Fin (x + 1) → ℝ) : Prop :=
  ∀ t : Fin (x + 1), 1 ≤ (t : ℕ) →
    V * (1 - tail q t) + α * V * q t ≤ ∑ j ∈ Icc 1 (t : ℕ), tail q j

/-- The second alternative of Theorem `thm:all`: `p` puts probability 1 on `0`, and `q` is a
distribution on `{1, …, x}` with (`eq:deter`). -/
def IsConcession (V α : ℝ) (p q : Fin (x + 1) → ℝ) : Prop :=
  IsMixed p ∧ p 0 = 1 ∧ IsMixed q ∧ q 0 = 0 ∧ Deter V α q

theorem isNash_symm {V α : ℝ} {p q : Fin (x + 1) → ℝ} (h : IsNash V α p q) :
    IsNash V α q p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem eq_pureStrat_zero {p : Fin (x + 1) → ℝ} (hp : IsMixed p) (hp0 : p 0 = 1) :
    p = pureStrat 0 := by
  have hrest : ∑ s ∈ univ.erase (0 : Fin (x + 1)), p s = 0 := by
    have := Finset.add_sum_erase univ p (mem_univ (0 : Fin (x + 1)))
    rw [hp.2, hp0] at this
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hp.1 s)).1 hrest
  funext s
  unfold pureStrat
  split_ifs with h
  · rw [h, hp0]
  · exact hz s (Finset.mem_erase.2 ⟨h, mem_univ s⟩)

/-- `U_q(0) = α V q_0`. -/
theorem U_zero' (V α : ℝ) {q : Fin (x + 1) → ℝ} (hq : IsMixed q) :
    U V α q ((0 : Fin (x + 1)) : ℕ) = α * V * q 0 := by
  rw [lem_diff_U V α hq]
  simp only [Fin.val_zero]
  rw [tail_zero hq]
  simp

/-- (`eq:deter`) says, by Lemma `lem:diff`, that no time `t ≥ 1` yields more than `0` against
`q`. -/
theorem deter_iff (V α : ℝ) {q : Fin (x + 1) → ℝ} (hq : IsMixed q) :
    Deter V α q ↔ ∀ t : Fin (x + 1), 1 ≤ (t : ℕ) → U V α q t ≤ 0 := by
  unfold Deter
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [lem_diff_U V α hq]
  constructor <;> intro h <;> linarith

/-- The pairs of the second alternative are equilibria. -/
theorem isNash_of_concession {V α : ℝ} (hV : 0 < V) (hα1 : α ≤ 1 / 2) {p q : Fin (x + 1) → ℝ}
    (h : IsConcession V α p q) : IsNash V α p q := by
  obtain ⟨hp, hp0, hq, hq0, hd⟩ := h
  have hpd : p = pureStrat 0 := eq_pureStrat_zero hp hp0
  have hU0 : U V α q ((0 : Fin (x + 1)) : ℕ) = 0 := by
    rw [U_zero' V α hq, hq0, mul_zero]
  rw [isNash_iff]
  refine ⟨hp, hq, ?_, ?_⟩
  · intro t ht t'
    have ht0 : t = 0 := by
      by_contra hne
      rw [hpd] at ht
      simp [pureStrat, hne] at ht
    subst ht0
    rw [hU0]
    by_cases ht' : (t' : ℕ) = 0
    · have : t' = 0 := Fin.ext ht'
      subst this
      rw [hU0]
    · exact (deter_iff V α hq).1 hd t' (by omega)
  · intro s hs s'
    have hs0 : (s : ℕ) ≠ 0 := by
      intro h0
      have : s = 0 := Fin.ext h0
      subst this
      linarith
    have hαV : α * V ≤ V / 2 := by nlinarith
    rw [hpd, U_pureStrat, U_pureStrat]
    simp only [Fin.val_zero]
    unfold u
    split_ifs <;> first | omega | (push_cast; linarith)

/-- An equilibrium in which `p` quits at `0` with probability 1 and `q` does not quit at `0` is
a pair of the second alternative. -/
theorem concession_of_nash {V α : ℝ} {p q : Fin (x + 1) → ℝ} (h : IsNash V α p q)
    (hp0 : p 0 = 1) (hq0 : q 0 = 0) : IsConcession V α p q := by
  obtain ⟨hp, hq, hbp, -⟩ := (isNash_iff V α p q).1 h
  refine ⟨hp, hp0, hq, hq0, (deter_iff V α hq).2 fun t _ => ?_⟩
  have h1 := hbp 0 (by rw [hp0]; norm_num) t
  rw [U_zero' V α hq, hq0, mul_zero] at h1
  exact h1

/-- Every equilibrium is symmetric or ends at time 0 with the concession of one player
(the "only if" direction of Theorem `thm:all`, before (`eq:deter`) is drawn in). -/
theorem classification {V α : ℝ} (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hαV : ∀ z : ℤ, α * V ≠ z) {p q : Fin (x + 1) → ℝ} (h : IsNash V α p q) :
    p = q ∨ (p 0 = 1 ∧ q 0 = 0) ∨ (q 0 = 1 ∧ p 0 = 0) := by
  obtain ⟨hp, hq, hbp, hbq⟩ := (isNash_iff V α p q).1 h
  obtain ⟨a, hpa, hpa'⟩ := exists_last hp
  obtain ⟨b, hqb, hqb'⟩ := exists_last hq
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact Or.inr (Or.inl (concession_of_lt hV hα1 hp hq hbp hbq hpa hpa' hqb hab))
  · by_cases hax : (a : ℕ) = x
    · left
      have hal : a = Fin.last x := Fin.ext hax
      subst hal
      exact (reach_horizon (by linarith) hα0 hα1 hαV x p q hp hq hbp hbq hpa hqb).1
    · exfalso
      have hax' : (a : ℕ) < x := by
        have := a.isLt
        omega
      have h1 := U_lt_succ_of_last (V := V) (by linarith) hα1 hqb hqb' hax'
      have h2 := hbp a hpa ⟨(a : ℕ) + 1, by omega⟩
      simp only at h2
      linarith
  · exact Or.inr (Or.inr (concession_of_lt hV hα1 hq hp hbq hbp hqb hqb' hpa hab))

/-- **Theorem `thm:all`.** Let `V > 1` and let `α V` not be an integer. A pair `(p, q)` of mixed
strategies is a Nash equilibrium of `Γ(V, x, α)` if and only if `p = q` and `(p, p)` is an
equilibrium (by Theorem `thm:sym`, the symmetric equilibrium), or `p` puts probability 1 on `0`
and `q` is a distribution on `{1, …, x}` with (`eq:deter`), or the same holds with the players
exchanged. -/
theorem thm_all {V α : ℝ} (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hαV : ∀ z : ℤ, α * V ≠ z) (p q : Fin (x + 1) → ℝ) :
    IsNash V α p q ↔
      (p = q ∧ IsNash V α p p) ∨ IsConcession V α p q ∨ IsConcession V α q p := by
  constructor
  · intro h
    rcases classification hV hα0 hα1 hαV h with hpq | ⟨hp0, hq0⟩ | ⟨hq0, hp0⟩
    · subst hpq
      exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl (concession_of_nash h hp0 hq0))
    · exact Or.inr (Or.inr (concession_of_nash (isNash_symm h) hq0 hp0))
  · rintro (⟨rfl, h⟩ | h | h)
    · exact h
    · exact isNash_of_concession (by linarith) hα1 h
    · exact isNash_symm (isNash_of_concession (by linarith) hα1 h)

/-- The payoffs of a concession: the player who quits at `0` receives `0`, the other `V`. -/
theorem payoff_concession (V α : ℝ) {p q : Fin (x + 1) → ℝ} (hp : IsMixed p) (hp0 : p 0 = 1)
    (hq : IsMixed q) (hq0 : q 0 = 0) : payoff V α p q = 0 ∧ payoff V α q p = V := by
  have hpd : p = pureStrat 0 := eq_pureStrat_zero hp hp0
  constructor
  · rw [hpd, payoff_pureStrat, U_zero' V α hq, hq0, mul_zero]
  · rw [payoff_eq]
    have e : ∀ s : Fin (x + 1), q s * U V α p s = q s * V := by
      intro s
      rw [hpd, U_pureStrat]
      by_cases hs : (s : ℕ) = 0
      · have : s = 0 := Fin.ext hs
        subst this
        rw [hq0, zero_mul, zero_mul]
      · congr 1
        have hs' : 0 < (s : ℕ) := Nat.pos_of_ne_zero hs
        simp [u, hs']
    simp_rw [e, ← Finset.sum_mul, hq.2, one_mul]

/-- **Theorem `thm:all`, last sentence.** Let `V > 1` and let `α V` not be an integer. Every Nash
equilibrium is symmetric (by Theorem `thm:sym`, the symmetric equilibrium) or ends at time 0 with
the concession of one player, who quits at `0` with probability 1 while the other does not quit
at `0`; and the equilibrium payoffs `(payoff V α p q, payoff V α q p)` are those of a symmetric
equilibrium, `(V, 0)` or `(0, V)`. -/
theorem thm_all_consequences {V α : ℝ} (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hαV : ∀ z : ℤ, α * V ≠ z) {p q : Fin (x + 1) → ℝ} (h : IsNash V α p q) :
    ((p = q ∧ IsNash V α p p) ∨ (p 0 = 1 ∧ q 0 = 0) ∨ (q 0 = 1 ∧ p 0 = 0)) ∧
      ((∃ r : Fin (x + 1) → ℝ, IsNash V α r r ∧
          payoff V α p q = payoff V α r r ∧ payoff V α q p = payoff V α r r) ∨
        (payoff V α p q = V ∧ payoff V α q p = 0) ∨
        (payoff V α p q = 0 ∧ payoff V α q p = V)) := by
  rcases classification hV hα0 hα1 hαV h with hpq | ⟨hp0, hq0⟩ | ⟨hq0, hp0⟩
  · subst hpq
    exact ⟨Or.inl ⟨rfl, h⟩, Or.inl ⟨p, h, rfl, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := payoff_concession V α h.1 hp0 h.2.1 hq0
    exact ⟨Or.inr (Or.inl ⟨hp0, hq0⟩), Or.inr (Or.inr ⟨h1, h2⟩)⟩
  · obtain ⟨h1, h2⟩ := payoff_concession V α h.2.1 hq0 h.1 hp0
    exact ⟨Or.inr (Or.inr ⟨hq0, hp0⟩), Or.inr (Or.inl ⟨h2, h1⟩)⟩

/-- Theorem `thm:all` in the words of the paper, with Theorem `thm:sym` (proved in another task)
entered as the explicit hypothesis `hsym`: `pstar` is the unique symmetric equilibrium, that is,
`(r, r)` is an equilibrium exactly for `r = pstar`. Then `(p, q)` is an equilibrium if and only if
it is `(pstar, pstar)` or a pair of the second alternative (either way round), and the equilibrium
payoffs are those of `(pstar, pstar)`, `(V, 0)` or `(0, V)`. -/
theorem thm_all_sym {V α : ℝ} (hV : 1 < V) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hαV : ∀ z : ℤ, α * V ≠ z) (pstar : Fin (x + 1) → ℝ)
    (hsym : ∀ r : Fin (x + 1) → ℝ, IsNash V α r r ↔ r = pstar) (p q : Fin (x + 1) → ℝ) :
    (IsNash V α p q ↔
      (p = pstar ∧ q = pstar) ∨ IsConcession V α p q ∨ IsConcession V α q p) ∧
    (IsNash V α p q →
      (payoff V α p q = payoff V α pstar pstar ∧ payoff V α q p = payoff V α pstar pstar) ∨
        (payoff V α p q = V ∧ payoff V α q p = 0) ∨
        (payoff V α p q = 0 ∧ payoff V α q p = V)) := by
  constructor
  · rw [thm_all hV hα0 hα1 hαV]
    constructor
    · rintro (⟨rfl, h⟩ | h | h)
      · have := (hsym p).1 h
        exact Or.inl ⟨this, this⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (⟨rfl, rfl⟩ | h | h)
      · exact Or.inl ⟨rfl, (hsym _).2 rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro h
    rcases (thm_all_consequences hV hα0 hα1 hαV h).2 with ⟨r, hr, h1, h2⟩ | h' | h'
    · have hr' := (hsym r).1 hr
      subst hr'
      exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- An addition to Theorem `thm:all`: for `x ≥ 1`, pairs of the second alternative exist if and
only if `α V ≤ x`. Under the hypotheses of Theorem `thm:all` (so `α V ≠ x`), the payoffs `(V, 0)`
and `(0, V)` therefore occur exactly when `α V < x`; for `α V > x` the only equilibria are the
symmetric ones. -/
theorem concession_exists_iff {V α : ℝ} (hV : 0 < V) (hα1 : α ≤ 1 / 2) (hx : 1 ≤ x) :
    (∃ p q : Fin (x + 1) → ℝ, IsConcession V α p q) ↔ α * V ≤ x := by
  constructor
  · rintro ⟨p, q, -, -, hq, hq0, hd⟩
    by_contra hlt
    push Not at hlt
    have hαV : α * V ≤ V / 2 := by nlinarith
    -- against `q`, the horizon `x` yields a positive payoff
    have hpos : ∀ s : Fin (x + 1), 0 < u V α x s := by
      intro s
      have hs := Nat.le_of_lt_succ s.isLt
      unfold u
      rcases Nat.lt_or_ge (s : ℕ) x with h | h
      · rw [ite_eq_left h]
        have : ((s : ℕ) : ℝ) < x := by exact_mod_cast h
        linarith
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        linarith
    have hUpos : 0 < U V α q x := by
      obtain ⟨t, ht⟩ := exists_pos hq
      unfold U
      calc (0 : ℝ) < q t * u V α x t := mul_pos ht (hpos t)
        _ ≤ ∑ s, q s * u V α x s :=
          Finset.single_le_sum (fun s _ => mul_nonneg (hq.1 s) (hpos s).le) (mem_univ t)
    have := (deter_iff V α hq).1 hd (Fin.last x) (by simpa using hx)
    simp only [Fin.val_last] at this
    linarith
  · intro hle
    refine ⟨pureStrat 0, pureStrat (Fin.last x), isMixed_pureStrat 0, by simp [pureStrat],
      isMixed_pureStrat (Fin.last x), ?_, ?_⟩
    · have : (0 : Fin (x + 1)) ≠ Fin.last x := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [pureStrat, this]
    · rw [deter_iff V α (isMixed_pureStrat _)]
      intro t ht
      rw [U_pureStrat]
      simp only [Fin.val_last]
      have htx := Nat.le_of_lt_succ t.isLt
      unfold u
      rcases Nat.lt_or_ge (t : ℕ) x with h | h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have : ((t : ℕ) : ℝ) = x := by exact_mod_cast (show (t : ℕ) = x by omega)
        linarith

end Main

end War.AllNash
