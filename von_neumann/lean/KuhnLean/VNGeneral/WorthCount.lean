import Mathlib

/-!
# Counting and Diophantine tools for Theorem `thm:worth` (c)-(e)

Nothing here is about the game.  The file provides
* `HasDensityZero`: natural density zero of a set of naturals (Mathlib has no ready notion of
  natural density; it is defined here as the limit of `#(S ∩ [0, N))/N`);
* `card_le_of_abs_sub_le`, `card_le_of_sep`, `card_le_pairs`: the counting used in the proofs of
  (d) and (e): deck sizes served by pairs `(p, t)` whose `t` are far apart;
* `exists_pos_sep`: for irrational `α` the numbers `‖qα‖`, `1 ≤ q < G`, are bounded away from 0;
* `exists_one_sided`: for irrational `α` there are arbitrarily good approximations from below,
  `0 < qα - p < 1/q` (proved from the Farey brackets of Mathlib's proof of Hurwitz's theorem);
* `BadlyApprox`: the form `‖qξ‖ ≥ c/q` of "bounded partial quotients", `badlyApprox_alpha`
  (it passes from `2/b` to `α = b/(b+2)`) and `exists_near` (every window of `H` consecutive
  whole numbers contains a `t` with `‖tα‖ = O(1/H)`).
-/

namespace VNGeneral.WorthCount

open Finset Filter Topology

/-! ### Natural density zero -/

open scoped Classical in
/-- `S ⊆ ℕ` has natural density zero: `#(S ∩ [0, N))/N → 0`. -/
def HasDensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => (((range N).filter (· ∈ S)).card : ℝ) / N) atTop (𝓝 0)

/-! ### Counting -/

/-- Naturals within `E` of a real `x` number at most `⌊2E⌋ + 1`. -/
lemma card_le_of_abs_sub_le (A : Finset ℕ) (x E : ℝ) (h : ∀ n ∈ A, |(n : ℝ) - x| ≤ E) :
    A.card ≤ ⌊2 * E⌋₊ + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  set a := A.min' hA
  have hsub : A ⊆ Icc a (a + ⌊2 * E⌋₊) := by
    intro n hn
    have han : a ≤ n := A.min'_le n hn
    have h1 := h n hn
    have h2 := h a (A.min'_mem hA)
    rw [abs_le] at h1 h2
    have : ((n - a : ℕ) : ℝ) ≤ 2 * E := by push_cast [han]; linarith
    have := Nat.le_floor this
    rw [mem_Icc]; omega
  calc A.card ≤ (Icc a (a + ⌊2 * E⌋₊)).card := card_le_card hsub
    _ = ⌊2 * E⌋₊ + 1 := by rw [Nat.card_Icc]; omega

/-- Naturals `≤ N` that are pairwise at least `G` apart number at most `N/G + 1`. -/
lemma card_le_of_sep (T : Finset ℕ) (N G : ℕ) (hG : 0 < G) (hT : ∀ t ∈ T, t ≤ N)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t < t' → G ≤ t' - t) : T.card ≤ N / G + 1 := by
  have hinj : Set.InjOn (fun t => t / G) T := by
    intro t ht t' ht' he
    simp only at he
    by_contra hne
    have h1 := Nat.div_add_mod t G
    have h2 := Nat.div_add_mod t' G
    have h3 := Nat.mod_lt t hG
    have h4 := Nat.mod_lt t' hG
    rw [he] at h1
    generalize G * (t' / G) = X at h1 h2
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hsep t ht t' ht' hl; omega
    · have := hsep t' ht' t ht hl; omega
  rw [← card_image_of_injOn hinj]
  calc (T.image fun t => t / G).card ≤ (range (N / G + 1)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
        rw [mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (hT t ht))
    _ = N / G + 1 := card_range _

/-- **The counting lemma.**  Let every `n ∈ S` be served by a pair `(p, t)`, `t ≤ N`, with
`|tα - p| ≤ δ` and `|n - f(p,t)| ≤ E`, and let `‖qα‖ > 2δ` for `1 ≤ q < G`.  Then
`#S ≤ (⌊2E⌋ + 1)(N/G + 1)`. -/
theorem card_le_pairs (S : Finset ℕ) (α δ E : ℝ) (f : ℤ → ℕ → ℝ) (N G : ℕ) (hG : 0 < G)
    (hδ : 2 * δ < 1) (hsep : ∀ q : ℕ, 0 < q → q < G → ∀ r : ℤ, 2 * δ < |(q : ℝ) * α - r|)
    (h : ∀ n ∈ S, ∃ x : ℤ × ℕ, x.2 ≤ N ∧ |(x.2 : ℝ) * α - x.1| ≤ δ ∧ |(n : ℝ) - f x.1 x.2| ≤ E) :
    S.card ≤ (⌊2 * E⌋₊ + 1) * (N / G + 1) := by
  classical
  let π : ℕ → ℤ × ℕ := fun n => if hn : n ∈ S then Classical.choose (h n hn) else (0, 0)
  have hπ : ∀ n ∈ S, (π n).2 ≤ N ∧ |((π n).2 : ℝ) * α - (π n).1| ≤ δ ∧
      |(n : ℝ) - f (π n).1 (π n).2| ≤ E := by
    intro n hn
    simp only [π, hn, ↓reduceDIte]
    exact Classical.choose_spec (h n hn)
  have h1 := card_le_mul_card_image (f := π) S (⌊2 * E⌋₊ + 1) (by
    intro x _
    apply card_le_of_abs_sub_le _ (f x.1 x.2) E
    intro n hn
    rw [mem_filter] at hn
    have := (hπ n hn.1).2.2
    rwa [hn.2] at this)
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have hinj : Set.InjOn Prod.snd (S.image π : Set (ℤ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    have a1 := (hπ n hn).2.1
    have a2 := (hπ m hm).2.1
    rw [hxy] at a1
    have : |(((π n).1 - (π m).1 : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |((π n).1 : ℝ) - (π m).1|
          = |(((π m).2 : ℝ) * α - (π m).1) - (((π m).2 : ℝ) * α - (π n).1)| := by ring_nf
        _ ≤ |((π m).2 : ℝ) * α - (π m).1| + |((π m).2 : ℝ) * α - (π n).1| := abs_sub _ _
        _ < 1 := by linarith
    have h2 : |(π n).1 - (π m).1| < 1 := by exact_mod_cast this
    rw [abs_lt] at h2
    exact Prod.ext (by omega) hxy
  rw [← card_image_of_injOn hinj]
  apply card_le_of_sep _ N G hG
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    exact (hπ n hn).1
  · intro t ht t' ht' hlt
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ht'
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    by_contra hcon
    push Not at hcon
    have a1 := (hπ n hn).2.1
    have a2 := (hπ m hm).2.1
    have := hsep ((π m).2 - (π n).2) (by omega) hcon ((π m).1 - (π n).1)
    have hc : (((π m).2 - (π n).2 : ℕ) : ℝ) = ((π m).2 : ℝ) - (π n).2 := by
      push_cast [hlt.le]; ring
    rw [hc] at this
    have : |(((π m).2 : ℝ) - (π n).2) * α - (((π m).1 - (π n).1 : ℤ) : ℝ)| ≤ 2 * δ := by
      push_cast
      calc |(((π m).2 : ℝ) - (π n).2) * α - ((π m).1 - (π n).1)|
          = |(((π m).2 : ℝ) * α - (π m).1) - (((π n).2 : ℝ) * α - (π n).1)| := by ring_nf
        _ ≤ |((π m).2 : ℝ) * α - (π m).1| + |((π n).2 : ℝ) * α - (π n).1| := abs_sub _ _
        _ ≤ 2 * δ := by linarith
    linarith

/-! ### Irrational numbers -/

/-- For irrational `α` and every `G`, the numbers `|qα - r|` (`1 ≤ q < G`, `r ∈ ℤ`) have a
positive lower bound. -/
lemma exists_pos_sep {α : ℝ} (hα : Irrational α) (G : ℕ) :
    ∃ μ > 0, ∀ q : ℕ, 0 < q → q < G → ∀ r : ℤ, μ ≤ |(q : ℝ) * α - r| := by
  induction G with
  | zero => exact ⟨1, one_pos, fun q _ hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ G ih =>
    obtain ⟨μ, hμ, h⟩ := ih
    rcases Nat.eq_zero_or_pos G with rfl | hG
    · exact ⟨1, one_pos, fun q h0 hq => by omega⟩
    have hne : (G : ℝ) * α - round ((G : ℝ) * α) ≠ 0 := by
      intro h0
      apply hα.ne_rat ((round ((G : ℝ) * α) : ℚ) / G)
      have : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
      push_cast
      rw [eq_div_iff this]
      linarith
    refine ⟨min μ |(G : ℝ) * α - round ((G : ℝ) * α)|, lt_min hμ (abs_pos.2 hne), ?_⟩
    intro q h0 hq r
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · exact (min_le_left _ _).trans (h q h0 hq r)
    · exact (min_le_right _ _).trans (round_le _ r)

/-- **Approximations from below.**  For irrational `ξ` and every `n` there are whole numbers
`p, q` with `q > 0`, `0 < qξ - p`, `(qξ - p) q < 1` and `(qξ - p) n < 1`.  (These are the
convergents of even index; the proof uses Farey brackets `p/q < ξ < r/s`, `qr - ps = 1`, and moves
the left end towards `ξ` until the right end moves.) -/
theorem exists_one_sided {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ∃ p q : ℤ, 0 < q ∧ 0 < (q : ℝ) * ξ - p ∧ ((q : ℝ) * ξ - p) * q < 1 ∧
      ((q : ℝ) * ξ - p) * n < 1 := by
  obtain ⟨p, q, r, s, hF, hn⟩ := Real.Hurwitz.exists_isFarey_large hξ n
  have hq : (0 : ℝ) < q := by exact_mod_cast hF.q_pos
  have hs : (0 : ℝ) < s := by exact_mod_cast hF.s_pos
  have hl : (p : ℝ) < ξ * q := by have := hF.left; rw [div_lt_iff₀ hq] at this; linarith
  have hr : ξ * s < r := by have := hF.right; rw [lt_div_iff₀ hs] at this; linarith
  have hdet : (q : ℝ) * r - p * s = 1 := by exact_mod_cast hF.det
  -- the first `k` for which `ξ` lies left of the mediant of `(p + kr)/(q + ks)` and `r/s`
  have hex : ∃ k : ℕ, ξ * (q + (k + 1) * s) < p + (k + 1) * r := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((ξ * q - p) / (r - ξ * s))
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hk
    nlinarith
  classical
  let k := Nat.find hex
  have hk : ξ * (q + (k + 1) * s) < p + (k + 1) * r := Nat.find_spec hex
  have hpos : (p : ℝ) + k * r < ξ * (q + k * s) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; simpa using hl
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc] at hmin
      refine lt_of_le_of_ne hmin fun heq => ?_
      have hq' : (q : ℝ) + k * s ≠ 0 := by positivity
      apply hξ.ne_rat (((p + k * r : ℤ) : ℚ) / ((q + k * s : ℤ) : ℚ))
      push_cast
      field_simp
      linarith
  have hq' : (0 : ℝ) < q + k * s := by positivity
  have hmul := mul_lt_mul_of_pos_left hk hq'
  refine ⟨p + k * r, q + k * s, add_pos_of_pos_of_nonneg hF.q_pos
    (mul_nonneg (by positivity) hF.s_pos.le), ?_, ?_, ?_⟩ <;> push_cast
  · linarith
  · -- `(q'ξ - p') s' < 1` with `s' = q + (k+1)s ≥ q'`
    have hdet' : ((q : ℝ) + k * s) * (p + (k + 1) * r) - (p + k * r) * (q + (k + 1) * s) = 1 := by
      linear_combination hdet
    have h1 : (((q : ℝ) + k * s) * ξ - (p + k * r)) * (q + (k + 1) * s) < 1 := by
      linear_combination hmul + hdet'
    have h2 : ((q : ℝ) + k * s) * ξ - (p + k * r) > 0 := by linarith
    nlinarith
  · have hdet' : ((q : ℝ) + k * s) * (p + (k + 1) * r) - (p + k * r) * (q + (k + 1) * s) = 1 := by
      linear_combination hdet
    have h1 : (((q : ℝ) + k * s) * ξ - (p + k * r)) * (q + (k + 1) * s) < 1 := by
      linear_combination hmul + hdet'
    have h2 : ((q : ℝ) + k * s) * ξ - (p + k * r) > 0 := by linarith
    have hn' : (n : ℝ) ≤ q + s := by exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn2 : (n : ℝ) ≤ q + (k + 1) * s := by nlinarith [mul_nonneg hk0 hs.le]
    nlinarith [mul_le_mul_of_nonneg_left hn2 h2.le]

/-! ### Badly approximable numbers -/

/-- `ξ` is badly approximable: `|qξ - r| ≥ c/q` for some `c > 0`, every whole `q ≥ 1` and every
integer `r`.  For irrational `ξ` this is equivalent to bounded partial quotients of the
continued fraction of `ξ` (Hardy and Wright, Chapters 10 and 11); here it stands for that
hypothesis of Theorem `thm:worth`(e) (see `H_boundedPQ_badlyApprox`). -/
def BadlyApprox (ξ : ℝ) : Prop :=
  ∃ c > 0, ∀ q : ℕ, 0 < q → ∀ r : ℤ, c / q ≤ |(q : ℝ) * ξ - r|

/-- The classical half of the equivalence that is used: bounded partial quotients make an
irrational number badly approximable (Hardy and Wright, Theorems 164 and 171).  Mathlib does not
have it; it is stated as a hypothesis, to be used only in `WorthE.worth_e_pq`. -/
def H_boundedPQ_badlyApprox : Prop :=
  ∀ ξ : ℝ, Irrational ξ →
    (∃ M : ℝ, ∀ (k : ℕ) (a : ℝ), (GenContFract.of ξ).partDens.get? k = some a → a ≤ M) →
    BadlyApprox ξ

/-- If `2/b` is badly approximable, so is `α = b/(b+2) = 1/(1 + 2/b)`. -/
theorem badlyApprox_alpha {b : ℝ} (hb : 0 < b) (h : BadlyApprox (2 / b)) :
    BadlyApprox (b / (b + 2)) := by
  obtain ⟨c, hc, h⟩ := h
  set α := b / (b + 2)
  set β := 2 / b
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hαβ : (1 + β) * α = 1 := by simp only [α, β]; field_simp
  refine ⟨min (min α 1) (c / (2 * (1 + β))), by positivity, fun q hq r => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set c' := min (min α 1) (c / (2 * (1 + β)))
  have hc1 : c' ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c' ≤ c / (2 * (1 + β)) := min_le_right _ _
  have hdq : c' / q ≤ c' := div_le_self (by positivity) hq1
  rcases le_or_gt r 0 with hr | hr
  · have : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    have hle : α ≤ q * α := by nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    linarith
  rcases lt_or_ge (2 * (q : ℤ)) r with hr2 | hr2
  · have : 2 * (q : ℝ) < r := by exact_mod_cast hr2
    have hα1 : α < 1 := by simp only [α]; rw [div_lt_one (by linarith)]; linarith
    rw [abs_of_neg (by nlinarith)]
    have : c' / q ≤ 1 := hdq.trans hc2
    nlinarith
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr2' : (r : ℝ) ≤ 2 * q := by exact_mod_cast hr2
    have := h r.toNat (by omega) (q - r)
    have hcast : ((r.toNat : ℕ) : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg hr.le
    rw [hcast] at this
    have hid : (r : ℝ) * β - ((q - r : ℤ) : ℝ) = -((1 + β) * ((q : ℝ) * α - r)) := by
      push_cast; linear_combination (q : ℝ) * hαβ
    rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + β)] at this
    -- `c/r ≤ (1+β)|qα - r|`, `r ≤ 2q`
    have h1 : c / (2 * q) ≤ c / r := div_le_div_of_nonneg_left hc.le (by linarith) hr2'
    have h2 : c' / q ≤ c / (2 * (1 + β)) / q := div_le_div_of_nonneg_right hc3 hq0.le
    have h3 : c / (2 * (1 + β)) / q = c / (2 * q) / (1 + β) := by field_simp
    rw [h3] at h2
    have h4 : c / (2 * q) / (1 + β) ≤ |(q : ℝ) * α - r| := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- **Windows.**  If `|qα - r| ≥ c₀/q` for all whole `q ≥ 1`, then every `H ≥ 1` consecutive
whole numbers `t0 + 1, …, t0 + H` contain a `t` with `|tα - p| ≤ (1/(2c₀) + 1)/(H + 1)` for some
integer `p`.  (Dirichlet gives `q ≤ H` with `|qα - p| ≤ 1/(H+1)`, coprime after division by
the gcd; then `q ≥ c₀(H+1)`, and `t ↦ tp mod q` meets every residue on `q` consecutive `t`.) -/
theorem exists_near {α c0 : ℝ} (hc0 : 0 < c0)
    (hbad : ∀ q : ℕ, 0 < q → ∀ r : ℤ, c0 / q ≤ |(q : ℝ) * α - r|) (H : ℕ) (hH : 0 < H)
    (t0 : ℤ) : ∃ t p : ℤ, t0 < t ∧ t ≤ t0 + H ∧ |(t : ℝ) * α - p| ≤ (1 / (2 * c0) + 1) / (H + 1) := by
  obtain ⟨j, k, hk0, hkH, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hH
  set g := Int.gcd j k
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  set p := j / g
  set q := k / g
  have hj : p * g = j := Int.ediv_mul_cancel (Int.gcd_dvd_left j k)
  have hk : q * g = k := Int.ediv_mul_cancel (Int.gcd_dvd_right j k)
  have hq0 : 0 < q := by nlinarith
  have hqH : q ≤ H := by nlinarith
  have hbez : (g : ℤ) = j * Int.gcdA j k + k * Int.gcdB j k := Int.gcd_eq_gcd_ab j k
  set A := Int.gcdA j k
  set B := Int.gcdB j k
  have hpq : p * A + q * B = 1 := by
    have : (g : ℤ) * (p * A + q * B - 1) = 0 := by linear_combination A * hj + B * hk - hbez
    rcases mul_eq_zero.1 this with h | h
    · omega
    · omega
  -- `|qα - p| ≤ 1/(H+1)`
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hqp : |(q : ℝ) * α - p| ≤ 1 / (H + 1) := by
    have e : (k : ℝ) * α - j = g * ((q : ℝ) * α - p) := by
      rw [← hj, ← hk]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by linarith)] at hjk
    nlinarith [abs_nonneg ((q : ℝ) * α - p)]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hlow : c0 / q ≤ |(q : ℝ) * α - p| := by
    have := hbad q.toNat (by omega) p
    have hc : ((q.toNat : ℕ) : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq0.le
    rwa [hc] at this
  have hinv : 1 / (q : ℝ) ≤ 1 / (c0 * (H + 1)) := by
    rw [div_le_div_iff₀ hqR (by positivity)]
    have := hlow.trans hqp
    rw [div_le_div_iff₀ hqR (by positivity)] at this
    linarith
  -- the residue argument
  set x : ℝ := ((t0 + 1 : ℤ) : ℝ) * α
  set ρ := round ((q : ℝ) * x)
  set i := (-ρ * A) % q
  have hi0 : 0 ≤ i := Int.emod_nonneg _ hq0.ne'
  have hiq : i < q := Int.emod_lt_of_pos _ hq0
  set w := ρ * B - ((-ρ * A) / q) * p
  have hw : i * p + ρ = q * w := by
    have : i = -ρ * A - q * ((-ρ * A) / q) := Int.emod_def _ _
    rw [this]; linear_combination (-ρ) * hpq
  refine ⟨t0 + 1 + i, w, by omega, by omega, ?_⟩
  have hwR : (i : ℝ) * p + ρ = q * w := by exact_mod_cast hw
  have key : (q : ℝ) * (((t0 + 1 + i : ℤ) : ℝ) * α - w) = ((q : ℝ) * x - ρ) + i * ((q : ℝ) * α - p) := by
    simp only [x]; push_cast; linear_combination hwR
  have hr := abs_sub_round ((q : ℝ) * x)
  have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi0
  have hiqR : (i : ℝ) ≤ q := by exact_mod_cast hiq.le
  have hb1 : |(q : ℝ) * (((t0 + 1 + i : ℤ) : ℝ) * α - w)| ≤ 1 / 2 + q * (1 / (H + 1)) := by
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hiR]
    have := mul_le_mul hiqR hqp (abs_nonneg _) hqR.le
    linarith
  rw [abs_mul, abs_of_pos hqR] at hb1
  set y := |((t0 + 1 + i : ℤ) : ℝ) * α - w|
  have hy : y ≤ 1 / (2 * q) + 1 / (H + 1) := by
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have : y * q ≤ 1 / 2 + q * (1 / (H + 1)) := by linarith
    have hH1 : (0 : ℝ) < H + 1 := by positivity
    field_simp at this ⊢
    nlinarith
  calc y ≤ 1 / (2 * q) + 1 / (H + 1) := hy
    _ = (1 / 2) * (1 / q) + 1 / (H + 1) := by ring
    _ ≤ (1 / 2) * (1 / (c0 * (H + 1))) + 1 / (H + 1) := by gcongr
    _ = (1 / (2 * c0) + 1) / (H + 1) := by field_simp

end VNGeneral.WorthCount
