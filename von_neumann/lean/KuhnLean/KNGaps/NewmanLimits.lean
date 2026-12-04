import KuhnLean.Newman.Limits

/-!
# Newman's poker: the lower bound of Theorem `thm:limits`(a)

`n² V_b - (b+1) n ≤ n(n-1) V(n,b)`, as a guarantee of the first player: the strategy `sigBin n b`
(the paper's binned strategy) wins at least `n² V_b - (b+1) n`, summed over the deals, against
every strategy of the second player (`thm3a_lower`).  Here `V_b = aC b = 1 - u_b`.

`sigBin n b` plays the continuous strategy of Theorem `thm:cont` at a hand drawn uniformly from
`((c-1)/n, c/n)`: it checks on `(a, c)`, bets `s` on `(v_{s-1}, v_s]`, and bluffs with the bet `s`
on `[B_{s-1}, B_s)`, `B_s = β_1 + ⋯ + β_s`.  With `F_o(y)` the measure of the hands below `y` that
take the option `o` (`Fo`), the card `c` takes `o` with probability `n(F_o(c/n) - F_o((c-1)/n))`.

The proof is discrete and uses no integrals.  Against `γ`, the payoff is
`2n ∑_{c<n} (c/n - F_0(c/n)) + ∑_{s,j} γ_s(j) H_s(j)`; each `H_s(j)` is bounded below by
`n h_s((j-1)/n)` minus `n s` times the mass of `F_s` on the card `j`, where
`h_s(y) = -2(s+1)·|(v_{s-1}, v_s] ∩ [0, y]|` is the continuous loss of a call; and the sums of the
nondecreasing piecewise linear functions `F_0` and `-h_s` over the points `c/n` are bounded by `n`
times their integrals through an explicit antiderivative (`sum_seg_le`).  The integrals add up to
`1 - V_b` (`value_identity`), which is the computation of the value in Theorem `thm:cont`.
-/

namespace KNGaps.NewmanLimits

open Finset Newman

variable {b n : ℕ}

/-! ### Segments -/

/-- `|[p, p + w] ∩ (-∞, y]|` for `w ≥ 0`. -/
def seg (p w y : ℚ) : ℚ := max 0 (min w (y - p))

lemma seg_nonneg (p w y : ℚ) : 0 ≤ seg p w y := le_max_left _ _

lemma seg_le {p w : ℚ} (hw : 0 ≤ w) (y : ℚ) : seg p w y ≤ w := max_le hw (min_le_left _ _)

lemma seg_mono (p w : ℚ) {y y' : ℚ} (h : y ≤ y') : seg p w y ≤ seg p w y' :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma seg_zero {p : ℚ} (w : ℚ) (hp : 0 ≤ p) : seg p w 0 = 0 := by
  unfold seg; exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

lemma seg_one {p w : ℚ} (hw : 0 ≤ w) (hpw : p + w ≤ 1) : seg p w 1 = w := by
  unfold seg; rw [min_eq_left (by linarith), max_eq_right hw]

lemma seg_add {p w₁ w₂ : ℚ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (y : ℚ) :
    seg p w₁ y + seg (p + w₁) w₂ y = seg p (w₁ + w₂) y := by
  unfold seg
  rcases le_total (y - p) 0 with h | h
  · rw [max_eq_left (le_trans (min_le_right _ _) h),
      max_eq_left (le_trans (min_le_right _ _) (by linarith)),
      max_eq_left (le_trans (min_le_right _ _) h)]; ring
  rcases le_total (y - p) w₁ with h' | h'
  · rw [min_eq_right h', max_eq_right h,
      max_eq_left (le_trans (min_le_right _ _) (by linarith)),
      min_eq_right (by linarith), max_eq_right h]; ring
  rcases le_total (y - p) (w₁ + w₂) with h'' | h''
  · rw [min_eq_left h', max_eq_right h₁, min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right h'', max_eq_right h]; ring
  · rw [min_eq_left h', max_eq_right h₁, min_eq_left (by linarith), max_eq_right h₂,
      min_eq_left h'', max_eq_right (by linarith)]

lemma seg_full {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : seg 0 1 y = y := by
  unfold seg; rw [sub_zero, min_eq_right h1, max_eq_right h0]

/-- An antiderivative of `seg p w`. -/
def Phi (p w y : ℚ) : ℚ := ((max (y - p) 0) ^ 2 - (max (y - p - w) 0) ^ 2) / 2

lemma seg_le_Phi {p w : ℚ} (hw : 0 ≤ w) {x y : ℚ} (hxy : x ≤ y) :
    (y - x) * seg p w x ≤ Phi p w y - Phi p w x := by
  unfold seg Phi
  rcases le_total x p with h1 | h1
  · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)),
      max_eq_right (by linarith : x - p ≤ 0), max_eq_right (by linarith : x - p - w ≤ 0)]
    rcases le_total y p with h3 | h3
    · rw [max_eq_right (by linarith : y - p ≤ 0), max_eq_right (by linarith : y - p - w ≤ 0)]
      norm_num
    rcases le_total y (p + w) with h4 | h4
    · rw [max_eq_left (by linarith : 0 ≤ y - p), max_eq_right (by linarith : y - p - w ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ y - p), max_eq_left (by linarith : 0 ≤ y - p - w)]
      nlinarith
  rcases le_total x (p + w) with h2 | h2
  · rw [min_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ x - p),
      max_eq_left (by linarith : 0 ≤ x - p), max_eq_right (by linarith : x - p - w ≤ 0)]
    rcases le_total y (p + w) with h4 | h4
    · rw [max_eq_left (by linarith : 0 ≤ y - p), max_eq_right (by linarith : y - p - w ≤ 0)]
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ y - p), max_eq_left (by linarith : 0 ≤ y - p - w)]
      nlinarith
  · rw [min_eq_left (by linarith), max_eq_right hw, max_eq_left (by linarith : 0 ≤ x - p),
      max_eq_left (by linarith : 0 ≤ x - p - w), max_eq_left (by linarith : 0 ≤ y - p),
      max_eq_left (by linarith : 0 ≤ y - p - w)]
    nlinarith

/-- The left Riemann sum of `seg p w` with step `1/n` is at most `n` times its integral over
`[0, 1]`, `w²/2 + w(1 - p - w)`. -/
lemma sum_seg_le {p w : ℚ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hpw : p + w ≤ 1) (hn : 0 < n) :
    ∑ c ∈ range n, seg p w ((c : ℚ) / n) ≤ n * (w ^ 2 / 2 + w * (1 - p - w)) := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have step : ∀ c ∈ range n, seg p w ((c : ℚ) / n) ≤
      n * (Phi p w (((c + 1 : ℕ) : ℚ) / n) - Phi p w ((c : ℚ) / n)) := by
    intro c _
    have h := seg_le_Phi (p := p) hw (x := (c : ℚ) / n) (y := ((c + 1 : ℕ) : ℚ) / n)
      (by apply div_le_div_of_nonneg_right _ hn'.le; push_cast; linarith)
    have e : ((c + 1 : ℕ) : ℚ) / n - (c : ℚ) / n = 1 / n := by push_cast; field_simp; ring
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hn'.le
    rwa [← mul_assoc, mul_one_div_cancel hn'.ne', one_mul] at this
  refine (sum_le_sum step).trans (le_of_eq ?_)
  rw [← mul_sum, sum_range_sub (fun c => Phi p w ((c : ℚ) / n))]
  simp only [Nat.cast_zero, zero_div]
  rw [div_self hn'.ne']
  unfold Phi
  rw [max_eq_right (by linarith : (0 : ℚ) - p ≤ 0), max_eq_right (by linarith : (0 : ℚ) - p - w ≤ 0),
    max_eq_left (by linarith : (0 : ℚ) ≤ 1 - p), max_eq_left (by linarith : (0 : ℚ) ≤ 1 - p - w)]
  ring

/-! ### The numbers of the continuous equilibrium -/

/-- `ε_s = 1 - v_s`. -/
def eps (b s : ℕ) : ℚ := 1 - vC b s

lemma eps_zero (b : ℕ) : eps b 0 = u b / 3 := by unfold eps vC cC; simp

lemma eps_of_lt {s : ℕ} (h1 : 1 ≤ s) (h2 : s < b) :
    eps b s = 2 * u b / (((s : ℚ) + 2) * ((s : ℚ) + 3)) := by
  unfold eps vC; rw [ite_F (by omega), ite_T h2]; ring

lemma eps_self (hb : 1 ≤ b) : eps b b = 0 := by
  unfold eps vC; rw [ite_F (by omega), ite_F (lt_irrefl b)]; ring

lemma eps_prev {s : ℕ} (hs : s ∈ Icc 1 b) :
    eps b (s - 1) = 2 * u b / (((s : ℚ) + 1) * ((s : ℚ) + 2)) := by
  have hs' := mem_Icc.1 hs
  rcases Nat.lt_or_ge s 2 with h | h
  · obtain rfl : s = 1 := by omega
    rw [show 1 - 1 = 0 from rfl, eps_zero]; norm_num; ring
  · rw [eps_of_lt (by omega) (by omega)]
    rw [Nat.cast_sub (by omega)]; push_cast; ring_nf

lemma eps_cur_le {s : ℕ} (hs : s ∈ Icc 1 b) :
    0 ≤ eps b s ∧ eps b s ≤ 2 * u b / (((s : ℚ) + 2) * ((s : ℚ) + 3)) := by
  have hs' := mem_Icc.1 hs
  have hu := u_pos b
  rcases Nat.lt_or_ge s b with h | h
  · rw [eps_of_lt hs'.1 h]; exact ⟨by positivity, le_rfl⟩
  · obtain rfl : s = b := by omega
    rw [eps_self hs'.1]; exact ⟨le_rfl, by positivity⟩

lemma vC_eq (b s : ℕ) : vC b s = 1 - eps b s := by unfold eps; ring

lemma wC_eq (b s : ℕ) : wC b s = eps b (s - 1) - eps b s := by unfold wC eps; ring

lemma frac_le {s : ℕ} {x : ℚ} (hx : 0 ≤ x) :
    x / (((s : ℚ) + 2) * ((s : ℚ) + 3)) ≤ x / (((s : ℚ) + 1) * ((s : ℚ) + 2)) := by
  apply div_le_div_of_nonneg_left hx (by positivity)
  have : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  nlinarith

lemma wC_nonneg {s : ℕ} (hs : s ∈ Icc 1 b) : 0 ≤ wC b s := by
  rw [wC_eq, eps_prev hs]
  have := (eps_cur_le hs).2
  have := frac_le (s := s) (by linarith [u_pos b] : (0 : ℚ) ≤ 2 * u b)
  linarith

lemma βC_nonneg {s : ℕ} (hs : s ∈ Icc 1 b) : 0 ≤ βC b s := by
  unfold βC; have := wC_nonneg hs; positivity

lemma eps_prev_le {s : ℕ} (hs : s ∈ Icc 1 b) : eps b (s - 1) ≤ u b / 3 := by
  rw [eps_prev hs]
  have hu := u_pos b
  have : (1 : ℚ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h6 : (6 : ℚ) ≤ ((s : ℚ) + 1) * ((s : ℚ) + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 hu.le]

lemma eps_le_zero {s : ℕ} (hs : s ≤ b) : eps b s ≤ eps b 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · exact le_rfl
  · have hs : s ∈ Icc 1 b := mem_Icc.2 ⟨h, hs⟩
    have h1 := (eps_cur_le hs).2
    have h2 := eps_prev_le hs
    rw [eps_prev hs] at h2
    rw [eps_zero]
    have := frac_le (s := s) (by linarith [u_pos b] : (0 : ℚ) ≤ 2 * u b)
    linarith

lemma eps_nonneg {s : ℕ} (hs : s ≤ b) : 0 ≤ eps b s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · rw [eps_zero]; linarith [u_pos b]
  · exact (eps_cur_le (mem_Icc.2 ⟨h, hs⟩)).1

/-- `∑_s β_s = a`. -/
lemma sum_βC (hb : 1 ≤ b) : ∑ s ∈ Icc 1 b, βC b s = aC b := by
  have hIcc : Icc 1 b = Ico 1 (b + 1) := by ext s; simp only [mem_Icc, mem_Ico]; omega
  rw [hIcc, sum_Ico_succ_top hb]
  have e1 : ∀ s ∈ Ico 1 b, βC b s = u b * (4 * (s : ℚ) / ((s + 1) * (s + 2) ^ 2 * (s + 3))) := by
    intro s hs
    have hs' := mem_Ico.1 hs
    unfold βC
    rw [wC_eq, eps_prev (mem_Icc.2 ⟨hs'.1, hs'.2.le⟩), eps_of_lt hs'.1 hs'.2]
    field_simp; ring
  have e2 : βC b b = u b * (2 * (b : ℚ) / ((b + 1) * (b + 2) ^ 2)) := by
    unfold βC
    rw [wC_eq, eps_prev (mem_Icc.2 ⟨hb, le_rfl⟩), eps_self hb]
    field_simp; ring
  rw [sum_congr rfl e1, e2, ← mul_sum, ← mul_add]
  have hK := one_add_Kb hb
  unfold Kb at hK
  have huI := u_mul_uInv b
  unfold aC
  linear_combination u b * hK + huI

/-! ### The binned strategy -/

/-- `B_s = β_1 + ⋯ + β_s`. -/
def Bc (b s : ℕ) : ℚ := ∑ t ∈ Icc 1 s, βC b t

lemma Bc_succ (b s : ℕ) : Bc b (s + 1) = Bc b s + βC b (s + 1) := by
  unfold Bc; rw [Icc_succ, sum_insert (by simp)]; ring

lemma Bc_nonneg {s : ℕ} (hs : s ≤ b) : 0 ≤ Bc b s :=
  sum_nonneg fun _ ht => βC_nonneg (mem_Icc.2 ⟨(mem_Icc.1 ht).1, (mem_Icc.1 ht).2.trans hs⟩)

/-- `F_o(y)`: the measure of the hands below `y` with which the continuous strategy takes the
option `o`. -/
def Fo (b o : ℕ) (y : ℚ) : ℚ :=
  if o = 0 then seg (aC b) (cC b - aC b) y
  else seg (Bc b (o - 1)) (βC b o) y + seg (vC b (o - 1)) (wC b o) y

/-- The binned strategy: the card `c` takes the option `o` with probability
`n(F_o(c/n) - F_o((c-1)/n))`. -/
def sigBin (n b : ℕ) : ℕ → ℕ → ℚ := fun c o =>
  n * (Fo b o ((c : ℚ) / n) - Fo b o (((c - 1 : ℕ) : ℚ) / n))

lemma aC_nonneg (b : ℕ) : 0 ≤ aC b := by unfold aC; linarith [u_le_one b]

lemma aC_le_cC (b : ℕ) : aC b ≤ cC b := by unfold aC cC; linarith [u_pos b]

lemma cC_le_one (b : ℕ) : cC b ≤ 1 := by unfold cC; linarith [u_pos b]

lemma Fo_mono (b o : ℕ) {y y' : ℚ} (h : y ≤ y') : Fo b o y ≤ Fo b o y' := by
  unfold Fo; split_ifs
  · exact seg_mono _ _ h
  · exact add_le_add (seg_mono _ _ h) (seg_mono _ _ h)

lemma sum_bluff_seg (y : ℚ) {j : ℕ} (hj : j ≤ b) :
    ∑ s ∈ Icc 1 j, seg (Bc b (s - 1)) (βC b s) y = seg 0 (Bc b j) y := by
  induction j with
  | zero => simp [Bc, seg]
  | succ j ih =>
    rw [Icc_succ, sum_insert (by simp), ih (by omega), Nat.add_sub_cancel, add_comm, Bc_succ]
    have := seg_add (p := 0) (Bc_nonneg (b := b) (s := j) (by omega))
      (βC_nonneg (mem_Icc.2 ⟨by omega, hj⟩)) y
    rw [zero_add] at this
    exact this

lemma sum_value_seg (y : ℚ) {j : ℕ} (hj : j ≤ b) :
    ∑ s ∈ Icc 1 j, seg (vC b (s - 1)) (wC b s) y = seg (vC b 0) (vC b j - vC b 0) y := by
  induction j with
  | zero => simp [seg]
  | succ j ih =>
    rw [Icc_succ, sum_insert (by simp), ih (by omega), Nat.add_sub_cancel, add_comm]
    have h1 : 0 ≤ vC b j - vC b 0 := by
      rw [vC_eq, vC_eq]; linarith [eps_le_zero (b := b) (s := j) (by omega)]
    have h2 := wC_nonneg (b := b) (s := j + 1) (mem_Icc.2 ⟨by omega, hj⟩)
    have := seg_add (p := vC b 0) h1 h2 y
    have e1 : vC b 0 + (vC b j - vC b 0) = vC b j := by ring
    have e2 : vC b j - vC b 0 + wC b (j + 1) = vC b (j + 1) - vC b 0 := by
      unfold wC; rw [Nat.add_sub_cancel]; ring
    rw [e1, e2] at this
    exact this

lemma vC_zero (b : ℕ) : vC b 0 = cC b := by unfold vC; simp

lemma vC_self (hb : 1 ≤ b) : vC b b = 1 := by rw [vC_eq, eps_self hb]; ring

/-- The options add up: `∑_o F_o(y) = y` on `[0, 1]`. -/
lemma sum_Fo (hb : 1 ≤ b) {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∑ o ∈ range (b + 1), Fo b o y = y := by
  rw [range_insert, sum_insert (by simp)]
  have e : ∑ o ∈ Icc 1 b, Fo b o y =
      ∑ s ∈ Icc 1 b, seg (Bc b (s - 1)) (βC b s) y + ∑ s ∈ Icc 1 b, seg (vC b (s - 1)) (wC b s) y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun o ho => by unfold Fo; rw [ite_F (by simp at ho; omega)]
  rw [e, sum_bluff_seg y le_rfl, sum_value_seg y le_rfl]
  unfold Fo; rw [ite_T rfl]
  have hBb : Bc b b = aC b := sum_βC hb
  rw [hBb, vC_zero, vC_self hb]
  have ha := aC_nonneg b
  have hac := aC_le_cC b
  have hc1 := cC_le_one b
  have s1 := seg_add (p := 0) ha (sub_nonneg.2 hac) y
  have s2 := seg_add (p := 0) (ha.trans hac) (sub_nonneg.2 hc1) y
  rw [zero_add, add_sub_cancel] at s1
  rw [zero_add, add_sub_cancel] at s2
  linarith [seg_full h0 h1]

lemma cast_pred {c : ℕ} (hc : 1 ≤ c) : ((c - 1 : ℕ) : ℚ) = c - 1 := by
  rw [Nat.cast_sub hc]; simp

lemma sigBin_strat (hb : 1 ≤ b) (hn : 1 ≤ n) : IsStrat1 n b (sigBin n b) := by
  intro c hc
  have hc' := mem_Icc.1 hc
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨fun o _ => ?_, ?_⟩
  · unfold sigBin
    refine mul_nonneg hn'.le (sub_nonneg.2 (Fo_mono b o ?_))
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast Nat.sub_le c 1
  · unfold sigBin
    rw [← mul_sum, sum_sub_distrib]
    have hc1 : (1 : ℚ) ≤ c := by exact_mod_cast hc'.1
    have hcn : (c : ℚ) ≤ n := by exact_mod_cast hc'.2
    rw [sum_Fo hb (by positivity) (by rw [div_le_one hn']; exact hcn),
      sum_Fo hb (by positivity) (by rw [div_le_one hn', cast_pred hc'.1]; linarith),
      cast_pred hc'.1]
    field_simp; ring

/-! ### Sums over the cards -/

lemma sum_tele (f : ℕ → ℚ) (k : ℕ) : ∑ c ∈ Icc 1 k, (f c - f (c - 1)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Icc_succ, sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

lemma sum_abel (f : ℕ → ℚ) (k : ℕ) :
    ∑ c ∈ Icc 1 k, ((k - c : ℕ) : ℚ) * (f c - f (c - 1)) = ∑ c ∈ range k, f c - k * f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Icc_succ, sum_insert (by simp), Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
      sum_range_succ]
    have e : ∀ c ∈ Icc 1 k, ((k + 1 - c : ℕ) : ℚ) * (f c - f (c - 1)) =
        ((k - c : ℕ) : ℚ) * (f c - f (c - 1)) + (f c - f (c - 1)) := by
      intro c hc
      have := (mem_Icc.1 hc).2
      rw [show k + 1 - c = (k - c) + 1 by omega]; push_cast; ring
    rw [sum_congr rfl e, sum_add_distrib, ih, sum_tele]
    push_cast; ring

lemma sum_Icc_pred (g : ℕ → ℚ) (k : ℕ) : ∑ j ∈ Icc 1 k, g (j - 1) = ∑ c ∈ range k, g c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Icc_succ, sum_insert (by simp), ih, sum_range_succ, Nat.add_sub_cancel]; ring

/-- The `H`-coefficient of a call, split by the cards below and above. -/
lemma H_split (σ : ℕ → ℕ → ℚ) {s j : ℕ} (hj : j ∈ Icc 1 n) :
    H n σ s j = s * ∑ c ∈ Ioc j n, σ c s - (s + 2) * ∑ c ∈ Icc 1 (j - 1), σ c s := by
  have hj' := mem_Icc.1 hj
  unfold H
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (· < j)]
  have e1 : (Icc 1 n).filter (· < j) = Icc 1 (j - 1) := by ext c; simp; omega
  have e2 : (Icc 1 n).filter (fun c => ¬ c < j) = insert j (Ioc j n) := by ext c; simp; omega
  rw [e1, e2, sum_insert (by simp), ite_T rfl, zero_add]
  have h1 : ∀ c ∈ Icc 1 (j - 1), (if c = j then 0 else σ c s * ((1 + s) * sgn c j - 1)) =
      -((s + 2) * σ c s) := by
    intro c hc
    have := mem_Icc.1 hc
    rw [ite_F (by omega)]; unfold sgn; rw [ite_F (by omega)]; ring
  have h2 : ∀ c ∈ Ioc j n, (if c = j then 0 else σ c s * ((1 + s) * sgn c j - 1)) =
      s * σ c s := by
    intro c hc
    have := mem_Ioc.1 hc
    rw [ite_F (by omega)]; unfold sgn; rw [ite_T (by omega)]; ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib, ← mul_sum, ← mul_sum]; ring

/-! ### The value identity -/

lemma sum_abel2 (e : ℕ → ℚ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ s ∈ Icc 1 b, ((s : ℚ) + 1) * (e (s - 1) - e s) =
      2 * e 0 + ∑ s ∈ Ico 1 b, e s - ((b : ℚ) + 1) * e b := by
  induction b, hb using Nat.le_induction with
  | base => simp; ring
  | succ b hb ih =>
    rw [Icc_succ, sum_insert (by simp), ih, sum_Ico_succ_top hb, Nat.add_sub_cancel]
    push_cast; ring

/-- The integral of `seg (v_{s-1}) w_s` over `[0, 1]`. -/
def Xs (b s : ℕ) : ℚ := wC b s ^ 2 / 2 + wC b s * (1 - vC b (s - 1) - wC b s)

/-- The integral of `F_0` over `[0, 1]`. -/
def X0 (b : ℕ) : ℚ := (cC b - aC b) ^ 2 / 2 + (cC b - aC b) * (1 - aC b - (cC b - aC b))

/-- **The value of the continuous game**: `1 - 2∫F_0 - ∑_s 2(s+1)∫ seg(v_{s-1}, w_s) = V_b`. -/
lemma value_identity (hb : 1 ≤ b) :
    1 - 2 * X0 b - ∑ s ∈ Icc 1 b, 2 * ((s : ℚ) + 1) * Xs b s = aC b := by
  have e : ∀ s ∈ Icc 1 b, 2 * ((s : ℚ) + 1) * Xs b s =
      ((s : ℚ) + 1) * (eps b (s - 1) ^ 2 - eps b s ^ 2) := by
    intro s _
    unfold Xs
    rw [wC_eq, vC_eq]; ring
  rw [sum_congr rfl e, sum_abel2 (fun s => eps b s ^ 2) hb, eps_self hb, eps_zero]
  have e2 : ∑ s ∈ Ico 1 b, eps b s ^ 2 =
      4 * u b ^ 2 * ∑ s ∈ Ico 1 b, 1 / (((s : ℚ) + 2) ^ 2 * ((s : ℚ) + 3) ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [eps_of_lt (mem_Ico.1 hs).1 (mem_Ico.1 hs).2]
    field_simp; ring
  rw [e2]
  have huI := u_mul_uInv b
  unfold uInv at huI
  unfold X0 aC cC
  linear_combination (-(u b)) * huI

/-! ### The guarantee -/

lemma payoff_zero_eq {σ : ℕ → ℕ → ℚ} (hσ : IsStrat1 n b σ) :
    payoff n b σ (fun _ _ => 0) = ∑ c ∈ Icc 1 n, 2 * ((n - c : ℕ) : ℚ) * (1 - σ c 0) := by
  rw [payoff_eq_D _ hσ]
  refine sum_congr rfl fun c hc => ?_
  rw [range_insert, sum_insert (by simp), D_zero, mul_zero, zero_add]
  have e : ∀ s ∈ Icc 1 b, σ c s * D n (fun _ _ => 0) s c = σ c s * (2 * ((n - c : ℕ) : ℚ)) := by
    intro s hs
    rw [D_formula _ (mem_Icc.1 hs).1 hc]
    simp [gLo, gHi]
  rw [sum_congr rfl e, ← sum_mul]
  have h1 := (hσ c hc).2
  rw [range_insert, sum_insert (by simp)] at h1
  rw [show ∑ s ∈ Icc 1 b, σ c s = 1 - σ c 0 by linarith]
  ring

/-- **Theorem `thm:limits`(a), lower bound**: for `n ≥ 1` and `b ≥ 1`, the binned strategy of the
first player wins at least `n² V_b - (b+1) n`, summed over the deals, against every strategy of the
second player. -/
theorem thm3a_lower (hb : 1 ≤ b) (hn : 1 ≤ n) :
    IsStrat1 n b (sigBin n b) ∧ ∀ γ, IsStrat2 n b γ →
      (n : ℚ) ^ 2 * aC b - (b + 1) * n ≤ payoff n b (sigBin n b) γ := by
  have hσ := sigBin_strat hb hn
  refine ⟨hσ, fun γ hγ => ?_⟩
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hsplit := payoff_sub (n := n) (b := b) (sigBin n b) γ (fun _ _ => 0)
  simp only [sub_zero] at hsplit
  -- the payoff against `0`
  have hbase : (n : ℚ) * (n - 1) - 2 * n ^ 2 * X0 b ≤ payoff n b (sigBin n b) (fun _ _ => 0) := by
    rw [payoff_zero_eq hσ]
    set G : ℕ → ℚ := fun c => (c : ℚ) / n - Fo b 0 ((c : ℚ) / n) with hG
    have e : ∀ c ∈ Icc 1 n, 2 * ((n - c : ℕ) : ℚ) * (1 - sigBin n b c 0) =
        2 * n * (((n - c : ℕ) : ℚ) * (G c - G (c - 1))) := by
      intro c hc
      unfold sigBin
      simp only [hG]
      rw [cast_pred (mem_Icc.1 hc).1]
      field_simp; ring
    rw [sum_congr rfl e, ← mul_sum, sum_abel G n]
    have hG0 : G 0 = 0 := by
      simp only [hG, Nat.cast_zero, zero_div, Fo, ite_T, seg_zero _ (aC_nonneg b), sub_zero]
    rw [hG0, mul_zero, sub_zero]
    simp only [hG]
    rw [sum_sub_distrib, ← sum_div, sum_range_cast]
    have hF : ∑ c ∈ range n, Fo b 0 ((c : ℚ) / n) ≤ n * X0 b := by
      simp only [Fo, ite_T]
      exact sum_seg_le (aC_nonneg b) (sub_nonneg.2 (aC_le_cC b)) (by linarith [cC_le_one b]) hn
    have : (n : ℚ) * (n - 1) / 2 / n = (n - 1) / 2 := by field_simp
    rw [this]
    nlinarith
  -- the calls
  have hcall : ∀ s ∈ Icc 1 b,
      -(2 * ((s : ℚ) + 1) * n ^ 2 * Xs b s) - n * s * (βC b s + wC b s) ≤
        ∑ j ∈ Icc 1 n, γ s j * H n (sigBin n b) s j := by
    intro s hs
    have hs' := mem_Icc.1 hs
    have hs0 : s ≠ 0 := by omega
    set F : ℕ → ℚ := fun c => Fo b s ((c : ℚ) / n) with hF
    have hβ := βC_nonneg hs
    have hw := wC_nonneg hs
    have hB0 := Bc_nonneg (b := b) (s := s - 1) (by omega)
    have hBs : Bc b (s - 1) + βC b s ≤ 1 := by
      have := Bc_succ b (s - 1)
      rw [Nat.sub_add_cancel hs'.1] at this
      have hmono : Bc b s ≤ Bc b b := by
        unfold Bc
        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hs'.2)
          (fun t ht _ => βC_nonneg ht)
      rw [show Bc b b = aC b from sum_βC hb] at hmono
      have := aC_nonneg b
      unfold aC at hmono; linarith [u_pos b]
    have hv0 : 0 ≤ vC b (s - 1) := by
      rw [vC_eq]; have := eps_prev_le hs; have := u_le_one b; linarith
    have hvs : vC b (s - 1) + wC b s ≤ 1 := by
      have : vC b (s - 1) + wC b s = vC b s := by unfold wC; ring
      rw [this, vC_eq]; linarith [eps_nonneg (b := b) (s := s) hs'.2]
    have hF0 : F 0 = 0 := by
      simp only [hF, Nat.cast_zero, zero_div, Fo, ite_F hs0, seg_zero _ hB0, seg_zero _ hv0,
        add_zero]
    have hF1 : F n = βC b s + wC b s := by
      simp only [hF, Fo, ite_F hs0]
      rw [div_self hn'.ne', seg_one hβ hBs, seg_one hw hvs]
    have hsig : ∀ c, 1 ≤ c → sigBin n b c s = n * (F c - F (c - 1)) := fun c _ => rfl
    -- the lower bound for each call
    have hj : ∀ j ∈ Icc 1 n, n * (-(2 * ((s : ℚ) + 1)) * seg (vC b (s - 1)) (wC b s)
        (((j - 1 : ℕ) : ℚ) / n)) - n * s * (F j - F (j - 1)) ≤ γ s j * H n (sigBin n b) s j := by
      intro j hjn
      have hj' := mem_Icc.1 hjn
      rw [H_split _ hjn]
      have eHi : ∑ c ∈ Ioc j n, sigBin n b c s = n * (F n - F j) := by
        have hu : Icc 1 n = Icc 1 j ∪ Ioc j n := by ext c; simp; omega
        have hd : Disjoint (Icc 1 j) (Ioc j n) := by
          rw [disjoint_left]; intro c h1 h2; simp at h1 h2; omega
        have := sum_union hd (f := fun c => sigBin n b c s)
        rw [← hu] at this
        have t1 : ∑ c ∈ Icc 1 n, sigBin n b c s = n * (F n - F 0) := by
          rw [sum_congr rfl fun c hc => hsig c (mem_Icc.1 hc).1, ← mul_sum, sum_tele]
        have t2 : ∑ c ∈ Icc 1 j, sigBin n b c s = n * (F j - F 0) := by
          rw [sum_congr rfl fun c hc => hsig c (mem_Icc.1 hc).1, ← mul_sum, sum_tele]
        linarith
      have eLo : ∑ c ∈ Icc 1 (j - 1), sigBin n b c s = n * F (j - 1) := by
        rw [sum_congr rfl fun c hc => hsig c (mem_Icc.1 hc).1, ← mul_sum, sum_tele, hF0, sub_zero]
      rw [eHi, eLo, hF1]
      -- `F(y) ≤ β_s + seg(v_{s-1}, w_s, y)`
      have hFy : F (j - 1) ≤ βC b s + seg (vC b (s - 1)) (wC b s) (((j - 1 : ℕ) : ℚ) / n) := by
        simp only [hF, Fo, ite_F hs0]
        linarith [seg_le hβ (p := Bc b (s - 1)) (((j - 1 : ℕ) : ℚ) / n)]
      have hβw : ((s : ℚ) + 2) * βC b s = s * wC b s := by
        unfold βC; field_simp
      have hmono : F (j - 1) ≤ F j := by
        simp only [hF]; exact Fo_mono b s (by
          apply div_le_div_of_nonneg_right _ hn'.le; exact_mod_cast Nat.sub_le j 1)
      have hsq := seg_nonneg (vC b (s - 1)) (wC b s) (((j - 1 : ℕ) : ℚ) / n)
      have hg := hγ s hs j hjn
      set X := n * (-(2 * ((s : ℚ) + 1)) * seg (vC b (s - 1)) (wC b s)
        (((j - 1 : ℕ) : ℚ) / n)) - n * s * (F j - F (j - 1)) with hX
      have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast hs'.1
      have hXn : X ≤ 0 := by
        have h0 : 0 ≤ F j - F (j - 1) := by linarith
        have h1 : 0 ≤ (n : ℚ) * (2 * ((s : ℚ) + 1)) *
            seg (vC b (s - 1)) (wC b s) (((j - 1 : ℕ) : ℚ) / n) := by positivity
        have h2 : 0 ≤ (n : ℚ) * s * (F j - F (j - 1)) := mul_nonneg (by positivity) h0
        rw [hX]; linarith
      have hHX : X ≤ s * (n * (βC b s + wC b s - F j)) - (s + 2) * (n * F (j - 1)) := by
        have k1 := mul_le_mul_of_nonneg_left hFy
          (show 0 ≤ (n : ℚ) * (2 * ((s : ℚ) + 1)) by positivity)
        have k2 : (n : ℚ) * (((s : ℚ) + 2) * βC b s) = n * (s * wC b s) := by rw [hβw]
        rw [hX]; linarith
      nlinarith [mul_nonneg hg.1 (sub_nonneg.2 hHX), mul_nonneg (sub_nonneg.2 hg.2) (neg_nonneg.2 hXn)]
    refine le_trans ?_ (sum_le_sum hj)
    have eA : ∑ j ∈ Icc 1 n, (n : ℚ) * (-(2 * ((s : ℚ) + 1)) *
        seg (vC b (s - 1)) (wC b s) (((j - 1 : ℕ) : ℚ) / n)) =
        n * (-(2 * ((s : ℚ) + 1))) *
          ∑ c ∈ range n, seg (vC b (s - 1)) (wC b s) ((c : ℚ) / n) := by
      have := sum_Icc_pred (fun c => seg (vC b (s - 1)) (wC b s) ((c : ℚ) / n)) n
      rw [← mul_sum, ← mul_sum, this]; ring
    have eB : ∑ j ∈ Icc 1 n, (n : ℚ) * s * (F j - F (j - 1)) = n * s * (F n - F 0) := by
      rw [← mul_sum, sum_tele]
    rw [sum_sub_distrib, eA, eB, hF0, hF1, sub_zero]
    have hR := sum_seg_le hv0 hw hvs hn
    have hR' := mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (n : ℚ) * (2 * ((s : ℚ) + 1)) by positivity)
    unfold Xs
    nlinarith
  -- adding up
  have hsum := sum_le_sum hcall
  rw [sum_sub_distrib] at hsum
  have hV := value_identity hb
  have hbw : ∑ s ∈ Icc 1 b, (n : ℚ) * s * (βC b s + wC b s) ≤ n * b := by
    have h1 : ∑ s ∈ Icc 1 b, (n : ℚ) * s * (βC b s + wC b s) ≤
        ∑ s ∈ Icc 1 b, (n : ℚ) * b * (βC b s + wC b s) := by
      refine sum_le_sum fun s hs => ?_
      have h1 : (s : ℚ) ≤ b := by exact_mod_cast (mem_Icc.1 hs).2
      have h2 := add_nonneg (βC_nonneg hs) (wC_nonneg hs)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) h2
    have h2 : ∑ s ∈ Icc 1 b, (βC b s + wC b s) ≤ 1 := by
      rw [sum_add_distrib, sum_βC hb]
      have hw : ∑ s ∈ Icc 1 b, wC b s = vC b b - vC b 0 := by
        unfold wC; exact sum_tele (vC b) b
      rw [hw, vC_self hb, vC_zero]; unfold aC cC; linarith [u_pos b]
    rw [← mul_sum] at h1
    have : (0 : ℚ) ≤ n * b := by positivity
    nlinarith
  have hXs : ∑ s ∈ Icc 1 b, -(2 * ((s : ℚ) + 1) * n ^ 2 * Xs b s) =
      -(n : ℚ) ^ 2 * ∑ s ∈ Icc 1 b, 2 * ((s : ℚ) + 1) * Xs b s := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  rw [hXs] at hsum
  have hcalls : ∑ s ∈ Icc 1 b, ∑ j ∈ Icc 1 n, γ s j * H n (sigBin n b) s j =
      payoff n b (sigBin n b) γ - payoff n b (sigBin n b) (fun _ _ => 0) := hsplit.symm
  rw [hcalls] at hsum
  nlinarith

/-- With `thm3a_upper`: **Theorem `thm:limits`(a)** as a certificate.  The first player can
guarantee `n² V_b - (b+1) n` and the second player can hold the first player to `n² V_b + b(b+3)/8`, summed over
the deals; so every value of the game, and the least amount to which the second player can hold
the first, lies between the two. -/
theorem thm3a (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (∃ σ, IsStrat1 n b σ ∧ ∀ γ, IsStrat2 n b γ → (n : ℚ) ^ 2 * aC b - (b + 1) * n ≤ payoff n b σ γ) ∧
    (∃ γ, IsStrat2 n b γ ∧ ∀ σ, IsStrat1 n b σ → payoff n b σ γ ≤ n ^ 2 * aC b + b * (b + 3) / 8) ∧
    (∀ v, IsLeast (brValues n b) v → (n : ℚ) ^ 2 * aC b - (b + 1) * n ≤ v ∧
      v ≤ n ^ 2 * aC b + b * (b + 3) / 8) := by
  obtain ⟨hσ, hlow⟩ := thm3a_lower hb hn
  obtain ⟨γ, hγ, -, hup⟩ := thm3a_upper hb hn
  refine ⟨⟨_, hσ, hlow⟩, ⟨γ, hγ, fun σ hσ' => (payoff_le_BR γ hσ').trans hup⟩, fun v hv => ?_⟩
  refine ⟨?_, (thm3a_upper_least hb hn hv).2⟩
  obtain ⟨⟨γ', hγ', rfl⟩, -⟩ := hv
  exact (hlow γ' hγ').trans (payoff_le_BR γ' hσ)

end KNGaps.NewmanLimits
