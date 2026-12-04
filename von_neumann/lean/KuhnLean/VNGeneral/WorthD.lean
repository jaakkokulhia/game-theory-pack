import KuhnLean.VNGeneral.WorthC
import KuhnLean.VNGeneral.WorthCount

/-!
# Theorem `thm:worth`(d), and the "only if" half of (c)

For an irrational bet `b > 0`:
* `worth_d_density`: for every `K`, the deck sizes `n` with `W₁(n) ≤ K` have natural density
  zero (`WorthCount.HasDensityZero`);
* `worth_d_infinite`: `W₁(n) < b + 3` for infinitely many `n`;
* `worth_c`: `W₁(n)` is bounded (over `n ≥ 2`) if and only if `b` is rational.

The proof of the density statement follows the paper (a deck size with `W₁(n) ≤ K` is served
by an admissible pair with `|σ| = O(1/n)` and `|e| = O(1)`, and the `t` of two such pairs differ
by at least the least `q` with `‖qα‖` small, `α = b/(b+2)`), counting directly over `[M, N)`
instead of over dyadic blocks.  The second statement uses approximations `0 < tα - p < 1/t` from
below (`WorthCount.exists_one_sided`), the convergents of even index in the paper.
-/

namespace VNGeneral.WorthD

open Finset Filter Topology VonNeumann VNGeneral.Strip VNGeneral.StripCommon VNGeneral.WorthC
  VNGeneral.WorthCount

variable {b : ℝ}

/-- `σ = (b+2)(tα - p)` with `α = b/(b+2)`. -/
lemma sig_eq (hb : 0 < b) (p t : ℕ) : sig b p t = (b + 2) * ((t : ℝ) * (b / (b + 2)) - p) := by
  unfold sig; field_simp

/-- `α = b/(b+2)` is irrational with `b`. -/
lemma irrational_alpha (hb : 0 < b) (hirr : Irrational b) : Irrational (b / (b + 2)) := by
  rintro ⟨q, hq⟩
  apply hirr
  have hb2 : b + 2 ≠ 0 := by linarith
  have hq1 : (q : ℝ) ≠ 1 := by
    intro h; rw [h, eq_comm, div_eq_one_iff_eq hb2] at hq; linarith
  refine ⟨2 * q / (1 - q), ?_⟩
  push_cast
  have : (1 : ℝ) - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  rw [div_eq_iff this, hq]; field_simp; ring

/-- `|e| ≤ (b+2)/2 + R` once `b((|e| - (b+2)/2)⁺)² ≤ K₁`, for `R = K₁/b + 1`. -/
lemma abs_e_le (hb : 0 < b) {e K1 : ℝ} (hK1 : 0 ≤ K1)
    (h : b * (max (|e| - (b + 2) / 2) 0) ^ 2 ≤ K1) : |e| ≤ (b + 2) / 2 + (K1 / b + 1) := by
  by_contra hcon
  push Not at hcon
  set x := max (|e| - (b + 2) / 2) 0
  have hx : K1 / b + 1 < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR : 1 ≤ K1 / b + 1 := by have := div_nonneg hK1 hb.le; linarith
  have h1 : (K1 / b + 1) ≤ x ^ 2 := by nlinarith
  have h2 : K1 < b * (K1 / b + 1) := by rw [mul_add, mul_div_cancel₀ _ hb.ne']; linarith
  nlinarith

/-- **Theorem `thm:worth`(d)**, first part: for irrational `b > 0` and every `K`, the deck sizes
with `W₁(n) ≤ K` have natural density zero. -/
theorem worth_d_density (hb : 0 < b) (hirr : Irrational b) (K : ℝ) :
    HasDensityZero {n | W1 n b ≤ K} := by
  classical
  set α := b / (b + 2)
  have hα := irrational_alpha hb hirr
  have hD := DD_pos hb
  have hω := omega_pos hb
  have hΔ : 0 ≤ Delta b := by unfold Delta; positivity
  set K' := max K 0
  set K1 := DD b * (K' + Delta b)
  have hK1 : 0 ≤ K1 := by positivity
  set E := (b + 2) / 2 + (K1 / b + 1)
  set F := ⌊2 * E⌋₊ + 1
  rw [HasDensityZero, Metric.tendsto_atTop]
  intro η hη
  set G := ⌈3 * F / η⌉₊ + 1
  have hG : 0 < G := by omega
  have hFG : (F : ℝ) / G < η / 3 := by
    have h1 : 3 * F / η < G := by
      have := Nat.le_ceil (3 * F / η); simp only [G]; push_cast; linarith
    rw [div_lt_iff₀ hη] at h1
    rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨μ, hμ, hsepμ⟩ := exists_pos_sep hα G
  set δ := min (μ / 3) (1 / 3)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδμ : δ ≤ μ / 3 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 3 := min_le_right _ _
  set X := max (3 + b / 2) (max (4 * K1 / b + 2) (K1 / (omega b * (b + 2) * δ) + 2))
  set M := ⌈X⌉₊
  -- every deck size `n ≥ M` with `W₁(n) ≤ K` is served by a pair
  have hserve : ∀ n : ℕ, M ≤ n → W1 n b ≤ K → ∃ x ∈ Adm n b,
      |(x.2 : ℝ) * α - x.1| ≤ δ ∧ |(n : ℝ) - (x.1 + (b + 2) * x.2 + 1 / 2)| ≤ E := by
    intro n hn hW
    have hnX : X ≤ n := (Nat.ceil_le).1 hn
    have h1 : 3 + b / 2 ≤ (n : ℝ) := (le_max_left _ _).trans hnX
    have h2 : 4 * K1 / b + 2 ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hnX
    have h3 : K1 / (omega b * (b + 2) * δ) + 2 ≤ (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hnX
    have hc1 : (1 : ℝ) ≤ cc n := by unfold cc; linarith
    have hK1c : K1 < b * cc n ^ 2 / 4 := by
      have : 4 * K1 / b < cc n := by unfold cc; linarith
      rw [div_lt_iff₀ hb] at this
      nlinarith
    obtain ⟨x, hx, hσ, he⟩ := exists_pair_of_W1_le hb (by linarith) (hW.trans (le_max_left _ _))
      hK1c
    refine ⟨x, hx, ?_, ?_⟩
    · have hs := sig_eq hb x.1 x.2
      rw [hs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < b + 2)] at hσ
      set y := |(x.2 : ℝ) * α - x.1|
      have hc : K1 / (omega b * (b + 2) * δ) ≤ cc n - 1 := by unfold cc; linarith
      rw [div_le_iff₀ (by positivity)] at hc
      have hc2 : (0 : ℝ) < cc n - 1 := by
        have := div_nonneg hK1 (le_of_lt (by positivity : 0 < omega b * (b + 2) * δ))
        unfold cc; linarith
      by_contra hcon
      push Not at hcon
      have : omega b * ((b + 2) * δ) * (cc n - 1) < omega b * ((b + 2) * y) * (cc n - 1) := by
        apply mul_lt_mul_of_pos_right _ hc2
        apply mul_lt_mul_of_pos_left _ hω
        exact mul_lt_mul_of_pos_left hcon (by linarith)
      nlinarith
    · have := abs_e_le hb hK1 he
      have heq : (n : ℝ) - (x.1 + (b + 2) * x.2 + 1 / 2) = ee n b x.1 x.2 := by
        unfold ee cc mm; ring
      rw [heq]; exact this
  set N1 := max M (⌈3 * (M + F) / η⌉₊ + 1)
  refine ⟨N1, fun N hN => ?_⟩
  have hNM : M ≤ N := (le_max_left _ _).trans hN
  have hN0 : 3 * (M + F) / η < N := by
    have := Nat.le_ceil (3 * (M + F) / η)
    have h' : ((⌈3 * (M + F) / η⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    push_cast at h'; linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN0
  set S := (range N).filter (· ∈ {n | W1 n b ≤ K})
  set S' := S.filter (M ≤ ·)
  have hsub : S ⊆ range M ∪ S' := by
    intro n hn
    rcases lt_or_ge n M with h | h
    · exact mem_union_left _ (mem_range.2 h)
    · exact mem_union_right _ (mem_filter.2 ⟨hn, h⟩)
  have hS' : S'.card ≤ F * (N / G + 1) := by
    apply card_le_pairs S' α δ E (fun p t => p + (b + 2) * t + 1 / 2) N G hG (by linarith)
    · intro q hq0 hqG r
      have := hsepμ q hq0 hqG r; linarith
    · intro n hn
      simp only [S', S, mem_filter, mem_range, Set.mem_ofPred_eq] at hn
      obtain ⟨x, hx, h1, h2⟩ := hserve n hn.2 hn.1.2
      refine ⟨((x.1 : ℤ), x.2), ?_, by push_cast; exact h1, by push_cast; exact h2⟩
      have := hx.2.2.1
      simp only; omega
  have hcard : (S.card : ℝ) ≤ M + F * (((N / G : ℕ) : ℝ) + 1) := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at this
    have h' := this.trans (Nat.add_le_add_left hS' M)
    have : (S.card : ℝ) ≤ ((M + F * (N / G + 1) : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at this ⊢; linarith
  have hdiv : ((N / G : ℕ) : ℝ) ≤ N / G := Nat.cast_div_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have hFN : (F : ℝ) * (N / G) < η / 3 * N := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hFG
    nlinarith
  have hMF : (M + F : ℝ) < η / 3 * N := by
    rw [div_lt_iff₀ hη] at hN0; linarith
  have hF0 : (0 : ℝ) ≤ F := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hdiv hF0]

/-- **Theorem `thm:worth`(d)**, second part: for irrational `b > 0`, `W₁(n) < b + 3` for deck
sizes `n` beyond every bound. -/
theorem worth_d_infinite' (hb : 0 < b) (hirr : Irrational b) (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ 2 ≤ n ∧ W1 n b < b + 3 := by
  set α := b / (b + 2)
  have hα := irrational_alpha hb hirr
  have hα0 : 0 < α := by positivity
  have hD := DD_pos hb
  set T := max N0 (max ⌈2 * (b + 2) ^ 2 / DD b⌉₊ (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊)) + 1
  obtain ⟨μ, hμ, hsep⟩ := exists_pos_sep hα (T + 1)
  obtain ⟨p, q, hq0, hd0, hdq, hdk⟩ := exists_one_sided hα (⌈1 / μ⌉₊ + 1)
  set d := (q : ℝ) * α - p
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  -- `q > T`
  have hqT : T < q := by
    by_contra hcon
    push Not at hcon
    have := hsep q.toNat (by omega) (by omega) p
    have hc : ((q.toNat : ℕ) : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq0.le
    rw [hc, abs_of_pos hd0] at this
    have hk := Nat.le_ceil (1 / μ)
    push_cast at hdk
    rw [div_le_iff₀ hμ] at hk
    nlinarith
  have hTR : ((T : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast hqT
  push_cast at hTR
  have hT1 : (⌈2 * (b + 2) ^ 2 / DD b⌉₊ : ℝ) + 1 ≤ T := by
    simp only [T]; push_cast
    have := le_max_left (⌈2 * (b + 2) ^ 2 / DD b⌉₊ : ℝ) (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊)
    have := le_max_right (N0 : ℝ) (max ⌈2 * (b + 2) ^ 2 / DD b⌉₊ (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊))
    linarith
  have hT2 : (⌈(b + 2) / b⌉₊ : ℝ) + 1 ≤ T := by
    simp only [T]; push_cast
    have := le_max_left (⌈(b + 2) / b⌉₊ : ℝ) ⌈2 / α⌉₊
    have := le_max_right (⌈2 * (b + 2) ^ 2 / DD b⌉₊ : ℝ) (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊)
    have := le_max_right (N0 : ℝ) (max ⌈2 * (b + 2) ^ 2 / DD b⌉₊ (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊))
    linarith
  have hT3 : (⌈2 / α⌉₊ : ℝ) + 1 ≤ T := by
    simp only [T]; push_cast
    have := le_max_right (⌈(b + 2) / b⌉₊ : ℝ) ⌈2 / α⌉₊
    have := le_max_right (⌈2 * (b + 2) ^ 2 / DD b⌉₊ : ℝ) (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊)
    have := le_max_right (N0 : ℝ) (max ⌈2 * (b + 2) ^ 2 / DD b⌉₊ (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊))
    linarith
  have hT4 : (N0 : ℝ) + 1 ≤ T := by
    simp only [T]; push_cast
    have := le_max_left (N0 : ℝ) (max ⌈2 * (b + 2) ^ 2 / DD b⌉₊ (max ⌈(b + 2) / b⌉₊ ⌈2 / α⌉₊))
    linarith
  have hq1 : 2 * (b + 2) ^ 2 / DD b ≤ q := by linarith [Nat.le_ceil (2 * (b + 2) ^ 2 / DD b)]
  have hq2 : (b + 2) / b ≤ q := by linarith [Nat.le_ceil ((b + 2) / b)]
  have hq3 : 2 / α ≤ q := by linarith [Nat.le_ceil (2 / α)]
  have hq4 : (N0 : ℝ) ≤ q := by linarith
  have hq5 : (1 : ℝ) ≤ q := by
    linarith [Nat.le_ceil ((b + 2) / b), div_pos (by linarith : (0:ℝ) < b + 2) hb]
  clear_value T
  clear hT1 hT2 hT3 hT4 hTR hsep hdk hqT
  have hd1 : d < 1 := by
    have : (1 : ℝ) ≤ q := by linarith [Nat.le_ceil ((b + 2) / b), div_pos (by linarith : (0:ℝ) < b + 2) hb]
    nlinarith
  have hqα : 2 ≤ q * α := by rw [div_le_iff₀ hα0] at hq3; linarith
  have hp1 : (1 : ℝ) ≤ p := by have : d = q * α - p := rfl; linarith
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℝ) = q := ⟨q.toNat, by exact_mod_cast Int.toNat_of_nonneg hq0.le⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : ℕ, (pp : ℝ) = p :=
    ⟨p.toNat, by exact_mod_cast Int.toNat_of_nonneg hp0.le⟩
  have hσ : sig b pp t = (b + 2) * d := by rw [sig_eq hb, ht, hpp]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = pp + (b + 2) * t := ⟨_, rfl⟩
  have hmm : mm b pp t = m := by rw [hm]; rfl
  have hmσ : (b + 2) * m = DD b * t - sig b pp t := by rw [hm]; unfold DD sig; ring
  have hm0 : 0 < m := by rw [hm, ht, hpp]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈m⌉₊ := ⟨_, rfl⟩
  have hn1 : m ≤ n := hn ▸ Nat.le_ceil m
  have hn2 : (n : ℝ) < m + 1 := hn ▸ Nat.ceil_lt_add_one hm0.le
  have hmpt : (pp : ℝ) + t ≤ m := by rw [hm]; nlinarith [ht ▸ hqR]
  have hσ0 : 0 < sig b pp t := by rw [hσ]; positivity
  have hσt : sig b pp t * t < b + 2 := by rw [hσ, ht]; nlinarith
  have hσb : sig b pp t ≤ b := by
    rw [div_le_iff₀ hb] at hq2
    rw [← ht] at hq2
    nlinarith
  have hpt_le : pp + t ≤ n := by
    have : ((pp + t : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hadm : (pp, t) ∈ Adm n b := by
    refine ⟨by have : (1 : ℝ) ≤ pp := by rw [hpp]; exact hp1
               exact_mod_cast this, ?_, hpt_le, by simp only; linarith, hσb⟩
    have : (1 : ℝ) ≤ t := by rw [ht]; linarith [Nat.le_ceil ((b + 2) / b), div_pos (by linarith : (0:ℝ) < b + 2) hb]
    exact_mod_cast this
  have hn2' : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ pp := by rw [hpp]; exact hp1
      have : (1 : ℝ) ≤ t := by rw [ht]; linarith [Nat.le_ceil ((b + 2) / b), div_pos (by linarith : (0:ℝ) < b + 2) hb]
      linarith
    exact_mod_cast this
  refine ⟨n, ?_, hn2', ?_⟩
  · have : (N0 : ℝ) ≤ n := by
      have : (t : ℝ) ≤ m := by rw [hm]; nlinarith [Nat.cast_nonneg (α := ℝ) pp, Nat.cast_nonneg (α := ℝ) t]
      linarith
    exact_mod_cast this
  refine lt_of_le_of_lt (W1_le_Q hb hn2' hadm) ?_
  simp only
  rw [Q_of_nonneg hσ0.le, div_lt_iff₀ hD]
  obtain ⟨e, he0⟩ : ∃ e : ℝ, ee n b pp t = e := ⟨_, rfl⟩
  have he : e = n - 1 / 2 - m := by rw [← he0, ← hmm]; rfl
  rw [he0]
  have he2 : e ^ 2 ≤ 1 / 4 := by
    have h1 : -1 / 2 ≤ e := by rw [he]; linarith
    have h2 : e ≤ 1 / 2 := by rw [he]; linarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ e + 1 / 2) (by linarith : (0:ℝ) ≤ 1 / 2 - e)]
  have hce : cc n + e ≤ m + 1 := by unfold cc; rw [he]; linarith
  have ht1 : 2 * (b + 2) ^ 2 ≤ DD b * t := by rw [div_le_iff₀ hD, ← ht] at hq1; linarith
  have htpos : (0 : ℝ) < t := by rw [ht]; exact hqR
  have hbD : b ≤ DD b := by unfold DD; nlinarith
  -- `(b+2)σ(c+e) ≤ (b+2)σ(m+1) = σ(Dt - σ) + (b+2)σ < (b+2)D + D/2`
  have hσ0' := hσ0
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, sig b pp t = σ := ⟨_, rfl⟩
  rw [hσdef] at hσ0' hσt hmσ ⊢
  have h1 : (b + 2) * σ * (cc n + e) ≤ (b + 2) * σ * (m + 1) :=
    mul_le_mul_of_nonneg_left hce (by positivity)
  have h2 : (b + 2) * σ * (m + 1) ≤ σ * (DD b * t) + (b + 2) * σ := by
    have : (b + 2) * σ * (m + 1) = σ * ((b + 2) * m) + (b + 2) * σ := by ring
    rw [this, hmσ]
    have : 0 ≤ σ * σ := mul_self_nonneg σ
    have : σ * (DD b * t - σ) = σ * (DD b * t) - σ * σ := by ring
    linarith
  have h3 : σ * (DD b * t) < (b + 2) * DD b := by
    have := mul_lt_mul_of_pos_right hσt hD
    have e1 : σ * (DD b * t) = σ * t * DD b := by ring
    linarith
  have h4 : 2 * ((b + 2) * σ) ≤ DD b := by
    have h5 : 2 * ((b + 2) * σ) * t < DD b * t := by
      have := mul_lt_mul_of_pos_left hσt (by positivity : (0 : ℝ) < 2 * (b + 2))
      have e1 : 2 * ((b + 2) * σ) * t = 2 * (b + 2) * (σ * t) := by ring
      nlinarith
    exact (lt_of_mul_lt_mul_right h5 htpos.le).le
  have h6 : b * e ^ 2 ≤ b * (1 / 4) := mul_le_mul_of_nonneg_left he2 hb.le
  linarith

/-- **Theorem `thm:worth`(d)**, second part, as a set: `{n | W₁(n) < b + 3}` is infinite. -/
theorem worth_d_infinite (hb : 0 < b) (hirr : Irrational b) :
    {n : ℕ | 2 ≤ n ∧ W1 n b < b + 3}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, h1, h2, h3⟩ := worth_d_infinite' hb hirr (a + 1)
  exact ⟨n, ⟨h2, h3⟩, by omega⟩

/-- **Theorem `thm:worth`(c)**: `W₁(n)` (`n ≥ 2`) is bounded if and only if `b` is rational. -/
theorem worth_c (hb : 0 < b) :
    (∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → |W1 n b| ≤ K) ↔ ¬ Irrational b := by
  refine ⟨fun ⟨K, hK⟩ hirr => ?_, worth_c_rat hb⟩
  classical
  have h := worth_d_density hb hirr K
  rw [HasDensityZero, Metric.tendsto_atTop] at h
  obtain ⟨N1, hN1⟩ := h (1 / 2) (by norm_num)
  set N := max N1 4
  have := hN1 N (le_max_left _ _)
  have hN4 : 4 ≤ N := le_max_right _ _
  have hsub : Ico 2 N ⊆ (range N).filter (· ∈ {n | W1 n b ≤ K}) := by
    intro n hn
    rw [mem_Ico] at hn
    simp only [mem_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨hn.2, (le_abs_self _).trans (hK n hn.1)⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hc' : (N : ℝ) - 2 ≤ (((range N).filter (· ∈ {n | W1 n b ≤ K})).card : ℝ) := by
    have : ((N - 2 : ℕ) : ℝ) = N - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← this]; exact_mod_cast hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by linarith)] at this
  linarith

end VNGeneral.WorthD
