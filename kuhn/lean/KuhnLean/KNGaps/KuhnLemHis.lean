import KuhnLean.KNGaps.KuhnLemMasses
import KuhnLean.Kuhn.Second

/-!
# Kuhn poker with `n` cards and any bet: Lemma `lem:his`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Lemma `lem:his` (Lemma 14 of the amsart
version): let `μ ≥ 1`.  Then `d₁ < d₀ < d₂`, and against `y_n`:

(a) for `c ≤ d₁`, `W_B(c) = W_F(c) = 1 - n`; `W_K(c) < W_F(c)` for `c < d₁`, and
    `W_K(d₁) - W_F(d₁) = -(2+β)φ`;
(b) for `d₁ < c < d₂`, `W_K(c) = W_F(c) > W_B(c)`;
(c) `W_K(d₂) - W_F(d₂) = βψ`, and `W_K(d₂) > W_B(d₂)`;
(d) for `c > d₂`, `W_B(c) = W_K(c) > W_F(c)`.

`Kuhn.his` and `Kuhn.his_a` to `Kuhn.his_d` prove the equalities and the non-strict inequalities
under the structure `Kuhn.Hyp`, which also contains the conditions of Lemma `lem:masses` on `σ`,
`θ` and `π`; those hold for `n ≥ n₀(β)` but not under `μ ≥ 1` alone (for a large bet, `μ ≥ 1`
allows smaller `n` than `n₀(β)`: for `β = 8` and `n = 18`, `μ = 68/45` but `π < 0` and `θ > n`).
Here the computations are redone under the structure `HH`,
which keeps only what `y_n` needs, and `HH` is derived from `β > 0` and `μ ≥ 1` (`hh_of`).

The cards `d₀`, `d₁`, `d₂` are the natural numbers `dc0`, `dc1`, `dc2`; `lemma_his` also says that
they are the numbers `d0`, `Kuhn.d1`, `Kuhn.d2` of `KuhnLemMasses` and `Kuhn.Defs`.
-/

namespace KNGaps.KuhnLemHis

open Kuhn Finset KNGaps.KuhnLemMasses

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- What the computations against `y_n` use about `μ`, `ν`, `λ` and `X = ⌊μ⌋`, `Y = ⌊ν⌋`,
`L = ⌊λ⌋`: the fields of `Kuhn.Hyp` that do not concern `x_n`. -/
structure HH (n : ℕ) (β μ ν la : K) (X Y L : ℕ) : Prop where
  hβ : 0 < β
  hla : la = μ + ν
  hμν : (2 + β) * μ = β * ν
  hlan : (2 + β) * la = 2 * ((n : K) - 1)
  hX : (X : K) ≤ μ
  hX' : μ < X + 1
  hY : (Y : K) ≤ ν
  hY' : ν < Y + 1
  hL : (L : K) ≤ la
  hL' : la < L + 1
  hμ1 : 1 ≤ μ
  hXL : X + L + 2 ≤ n
  hXY : X + Y + 2 ≤ n

namespace HH

variable {n : ℕ} {β μ ν la : K} {X Y L : ℕ}

lemma la_lt (h : HH n β μ ν la X Y L) : la < n := by
  have : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  linarith [h.hla, h.hX', h.hY']

lemma nu_lt (h : HH n β μ ν la X Y L) : ν < n := by
  linarith [h.la_lt, h.hla, h.hμ1]

lemma βla (h : HH n β μ ν la X Y L) : β * la = 2 * μ + 2 * β * μ := by
  rw [h.hla]; linear_combination -h.hμν

/-- `d₀ < d₂`: `L ≥ Y + 1`, as `λ = μ + ν ≥ ν + 1`. -/
lemma YL (h : HH n β μ ν la X Y L) : Y + 1 ≤ L := by
  have h1 : ((Y + 1 : ℕ) : K) < ((L + 1 : ℕ) : K) := by
    push_cast; linarith [h.hla, h.hμ1, h.hY, h.hL']
  have := (Nat.cast_lt (α := K)).1 h1
  omega

end HH

section his

variable {n : ℕ} {β μ ν la : K} {X Y L : ℕ}

/-- (a), the equalities: for `1 ≤ c ≤ d₁`, `W_B(c) = W_F(c) = 1 - n`. -/
lemma his_a_eq (h : HH n β μ ν la X Y L) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ X + 1) :
    WB n β (yS n μ ν la) c = 1 - n ∧ WF n β (yS n μ ν la) c = 1 - n := by
  have hcn : c ≤ n := by have := h.hXY; omega
  have c1 : (1 : K) ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) ≤ X + 1 := by exact_mod_cast hc
  have c3 : (X : K) + L + 2 ≤ n := by exact_mod_cast h.hXL
  have hL' := h.hL'; have hX := h.hX
  have := h.la_lt
  have e1 : lo (yS n μ ν la).call c = 0 := by
    rw [yS_call, lo_ov _ _ hc1, len_left]; linarith
  have e2 : hi n (yS n μ ν la).call c = la := by
    rw [yS_call, hi_ov _ _ hcn, len_inner] <;> linarith [h.hL]
  have e3 : lo (yS n μ ν la).bet c = (c : K) - 1 := by
    have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
    have hY' := h.hY'
    rw [lo_ySbet hc1, len_outer (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  refine ⟨?_, ?_⟩
  · rw [WB, e1, e2]; linear_combination -h.hlan
  · rw [WF, e3]; ring

/-- (a), the strict inequality: for `1 ≤ c < d₁`, `W_K(c) < W_F(c)`. -/
lemma his_a_lt (h : HH n β μ ν la X Y L) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ X) :
    WK n β (yS n μ ν la) c < WF n β (yS n μ ν la) c := by
  have hcn : c ≤ n := by have := h.hXY; omega
  have c1 : (1 : K) ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) ≤ X := by exact_mod_cast hc
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX; have hβ := h.hβ; have hY := h.hY
  have hX' := h.hX'
  have e3 : lo (yS n μ ν la).bet c = (c : K) - 1 := by
    rw [lo_ySbet hc1, len_outer (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet c = (μ - c) + ν := by
    rw [hi_ySbet hcn, len_low (by positivity) (by linarith) (by linarith),
      len_inner (by linarith) (by linarith) le_rfl]
    ring
  rw [← sub_neg, WK_sub_WF, e3, e4]
  have := mul_le_mul_of_nonneg_left (c2.trans hX) (by linarith : (0 : K) ≤ 2 + 2 * β)
  linarith [h.hμν]

/-- (a), the card `d₁`: `W_K(d₁) - W_F(d₁) = -(2+β)(μ - ⌊μ⌋)`. -/
lemma his_a_d1 (h : HH n β μ ν la X Y L) :
    WK n β (yS n μ ν la) (X + 1) - WF n β (yS n μ ν la) (X + 1) = -(2 + β) * (μ - X) := by
  have hcn : X + 1 ≤ n := by have := h.hXY; omega
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hY' := h.hY'; have hX := h.hX; have hX' := h.hX'
  have hν0 : 0 ≤ ν := le_trans (Nat.cast_nonneg Y) h.hY
  have e0 : ((X + 1 : ℕ) : K) - 1 = X := by push_cast; ring
  have e3 : lo (yS n μ ν la).bet (X + 1) = X := by
    rw [lo_ySbet (by omega), e0, len_outer (le_refl _) (by positivity) hX,
      len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet (X + 1) = ν := by
    rw [hi_ySbet hcn, len_right (by push_cast; linarith),
      len_inner (by push_cast; linarith) (by linarith) le_rfl]
    ring
  rw [WK_sub_WF, e3, e4]
  linear_combination h.hμν

/-- (b): for `d₁ < c < d₂`, `W_K(c) = W_F(c)` and `W_B(c) < W_F(c)`. -/
lemma his_b (h : HH n β μ ν la X Y L) {c : ℕ} (hc1 : X + 2 ≤ c) (hc : c + Y + 1 ≤ n) :
    WK n β (yS n μ ν la) c = WF n β (yS n μ ν la) c ∧
      WB n β (yS n μ ν la) c < WF n β (yS n μ ν la) c := by
  have hcn : c ≤ n := by omega
  have hc0 : 1 ≤ c := by omega
  have c3 : (c : K) ≤ n := by exact_mod_cast hcn
  have c1 : (X : K) + 2 ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) + Y + 1 ≤ n := by exact_mod_cast hc
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have e3 : lo (yS n μ ν la).bet c = μ := by
    rw [lo_ySbet hc0, len_inner (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet c = ν := by
    rw [hi_ySbet hcn, len_right (by linarith), len_inner (by linarith) (by linarith) le_rfl]
    ring
  have kf : WF n β (yS n μ ν la) c = 2 * (c : K) - n - 1 - 2 * μ := by rw [WF, e3]
  refine ⟨?_, ?_⟩
  · rw [WK, e3, e4, kf]; linear_combination h.hμν
  · rw [kf]
    rcases lt_trichotomy (c + L) n with hcL | hcL | hcL
    · have c5 : (c : K) + L + 1 ≤ n := by exact_mod_cast hcL
      have e1 : lo (yS n μ ν la).call c = 0 := by
        rw [yS_call, lo_ov _ _ hc0, len_left]; linarith
      have e2 : hi n (yS n μ ν la).call c = la := by
        rw [yS_call, hi_ov _ _ hcn, len_inner] <;> linarith
      rw [WB, e1, e2]
      linarith [h.hlan]
    · have c5 : (c : K) + L = n := by exact_mod_cast hcL
      have e1 : lo (yS n μ ν la).call c = 0 := by
        rw [yS_call, lo_ov _ _ hc0, len_left]; linarith
      have e2 : hi n (yS n μ ν la).call c = L := by
        rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
      rw [WB, e1, e2]
      have := mul_pos hβ (by linarith : (0 : K) < L - la + 1)
      have := mul_nonneg hβ.le (by linarith [h.hμ1] : (0 : K) ≤ 2 * μ - 1)
      linarith [h.hμν, h.hla]
    · have c5 : (n : K) + 1 ≤ c + L := by exact_mod_cast hcL
      have e1 : lo (yS n μ ν la).call c = (c : K) - 1 - (n - la) := by
        rw [yS_call, lo_ov _ _ hc0, len_high] <;> linarith
      have e2 : hi n (yS n μ ν la).call c = (n : K) - c := by
        rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
      rw [WB, e1, e2]
      have := mul_le_mul_of_nonneg_left (by linarith : ν ≤ (n : K) - c) hβ.le
      linarith [h.hμν, h.hla]

/-- (c): `W_K(d₂) - W_F(d₂) = β(ν - ⌊ν⌋)` and `W_B(d₂) < W_K(d₂)`. -/
lemma his_c (h : HH n β μ ν la X Y L) {c : ℕ} (hc : c + Y = n) :
    WK n β (yS n μ ν la) c - WF n β (yS n μ ν la) c = β * (ν - Y) ∧
      WB n β (yS n μ ν la) c < WK n β (yS n μ ν la) c := by
  have hXY := h.hXY
  have hcn : c ≤ n := by omega
  have hc0 : 1 ≤ c := by omega
  have c1 : (X : K) + 2 ≤ c := by
    have : X + 2 ≤ c := by omega
    exact_mod_cast this
  have c2 : (c : K) + Y = n := by exact_mod_cast hc
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have hμ1 := h.hμ1; have hla := h.hla
  have e3 : lo (yS n μ ν la).bet c = μ := by
    rw [lo_ySbet hc0, len_inner (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : hi n (yS n μ ν la).bet c = Y := by
    rw [hi_ySbet hcn, len_right (by linarith), len_outer (by linarith) (by linarith) le_rfl]
    linarith
  have e1 : lo (yS n μ ν la).call c = (c : K) - 1 - (n - la) := by
    rw [yS_call, lo_ov _ _ hc0, len_high] <;> linarith
  have e2 : hi n (yS n μ ν la).call c = (n : K) - c := by
    rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
  refine ⟨?_, ?_⟩
  · rw [WK_sub_WF, e3, e4]; linear_combination h.hμν
  · rw [WB, WK, e1, e2, e3, e4]
    have := mul_pos hβ (by linarith : (0 : K) < Y + 1 - ν)
    have hβc : β * c + β * Y = β * n := by rw [← mul_add, c2]
    linarith [h.hμν]

/-- (d): for `c > d₂`, `W_B(c) = W_K(c)` and `W_F(c) < W_K(c)`. -/
lemma his_d (h : HH n β μ ν la X Y L) {c : ℕ} (hc : n < c + Y) (hcn : c ≤ n) :
    WB n β (yS n μ ν la) c = WK n β (yS n μ ν la) c ∧
      WF n β (yS n μ ν la) c < WK n β (yS n μ ν la) c := by
  have hXY := h.hXY
  have hc0 : 1 ≤ c := by omega
  have c1 : (X : K) + 3 ≤ c := by
    have : X + 3 ≤ c := by omega
    exact_mod_cast this
  have c2 : (n : K) + 1 ≤ c + Y := by exact_mod_cast hc
  have c3 : (c : K) ≤ n := by exact_mod_cast hcn
  have hL' := h.hL'; have hL := h.hL; have hY' := h.hY'; have hY := h.hY; have hX := h.hX
  have hX' := h.hX'; have hβ := h.hβ; have := h.la_lt; have := h.nu_lt; have := h.βla
  have hμ1 := h.hμ1; have hla := h.hla
  have e3 : lo (yS n μ ν la).bet c = μ + ((c : K) - 1 - (n - ν)) := by
    rw [lo_ySbet hc0, len_inner (le_refl _) (by linarith) (by linarith), len_high] <;> linarith
  have e4 : hi n (yS n μ ν la).bet c = (n : K) - c := by
    rw [hi_ySbet hcn, len_right (by linarith), len_outer (by linarith) (by linarith) le_rfl]
    ring
  have e1 : lo (yS n μ ν la).call c = (c : K) - 1 - (n - la) := by
    rw [yS_call, lo_ov _ _ hc0, len_high] <;> linarith
  have e2 : hi n (yS n μ ν la).call c = (n : K) - c := by
    rw [yS_call, hi_ov _ _ hcn, len_outer] <;> linarith
  refine ⟨?_, ?_⟩
  · rw [WB, WK, e1, e2, e3, e4, hla]; ring
  · rw [← sub_pos, WK_sub_WF, e3, e4]
    have := mul_le_mul_of_nonneg_left (by linarith : (n : K) - c ≤ ν - 1)
      (by linarith : (0 : K) ≤ 2 + 2 * β)
    linarith [h.hμν]

end his

section cards

variable [FloorRing K]

/-- The card `d₀ = n - ⌊λ⌋` as a natural number. -/
def dc0 (n : ℕ) (β : K) : ℕ := n - ⌊lam n β⌋₊

/-- The card `d₁ = ⌊μ⌋ + 1` as a natural number. -/
def dc1 (n : ℕ) (β : K) : ℕ := ⌊mu n β⌋₊ + 1

/-- The card `d₂ = n - ⌊ν⌋` as a natural number. -/
def dc2 (n : ℕ) (β : K) : ℕ := n - ⌊nu n β⌋₊

variable {n : ℕ} {β : K}

/-- For `β > 0` and `n ≥ 1`, the natural numbers `dc0`, `dc1`, `dc2` are the numbers `d₀`, `d₁`,
`d₂` (`d0`, `Kuhn.d1`, `Kuhn.d2`). -/
lemma dc_cast (hβ : 0 < β) (hn : 1 ≤ n) :
    ((dc0 n β : ℕ) : K) = d0 n β ∧ ((dc1 n β : ℕ) : K) = d1 n β ∧
      ((dc2 n β : ℕ) : K) = d2 n β := by
  have hm : (0 : K) ≤ n - 1 := by
    have : (1 : K) ≤ n := by exact_mod_cast hn
    linarith
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hμ0 : 0 ≤ mu n β := by unfold mu; positivity
  have hν0 : 0 ≤ nu n β := by unfold nu; positivity
  have hla0 : 0 ≤ lam n β := by unfold lam; positivity
  have hlan : lam n β ≤ n := by
    unfold lam
    rw [div_le_iff₀ h2β]
    nlinarith
  have hνn : nu n β ≤ n := by
    unfold nu
    rw [div_le_iff₀ h1β]
    nlinarith
  have hL : ⌊lam n β⌋₊ ≤ n := Nat.floor_le_of_le hlan
  have hY : ⌊nu n β⌋₊ ≤ n := Nat.floor_le_of_le hνn
  unfold dc0 dc1 dc2
  refine ⟨?_, ?_, ?_⟩
  · rw [d0, floor_cast hla0, Nat.cast_sub hL]
  · rw [d1, floor_cast hμ0]; push_cast; ring
  · rw [d2, floor_cast hν0, Nat.cast_sub hY]

/-- `β > 0` and `μ ≥ 1` give the hypotheses `HH` for the numbers behind `y_n`. -/
lemma hh_of (hβ : 0 < β) (hμ : 1 ≤ mu n β) :
    HH n β (mu n β) (nu n β) (lam n β) ⌊mu n β⌋₊ ⌊nu n β⌋₊ ⌊lam n β⌋₊ := by
  have hD : 0 < (1 + β) * (2 + β) := by positivity
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β' : (0 : K) < 2 + β := by linarith
  have h1 : (1 + β) * (2 + β) ≤ β * ((n : K) - 1) := by
    unfold mu at hμ; rw [le_div_iff₀ hD, one_mul] at hμ; exact hμ
  have hm : (0 : K) < n - 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hμ0 : 0 ≤ mu n β := by linarith
  have hν0 : 0 ≤ nu n β := by unfold nu; exact div_nonneg hm.le h1β.le
  have hla0 : 0 ≤ lam n β := by unfold lam; exact div_nonneg (by linarith) h2β'.le
  have hla : lam n β = mu n β + nu n β := by unfold lam mu nu; field_simp; ring
  have hμν : (2 + β) * mu n β = β * nu n β := by unfold mu nu; field_simp
  have hlan : (2 + β) * lam n β = 2 * ((n : K) - 1) := by unfold lam; field_simp
  have hX := Nat.floor_le hμ0
  have hX' := Nat.lt_floor_add_one (mu n β)
  have hY := Nat.floor_le hν0
  have hY' := Nat.lt_floor_add_one (nu n β)
  have hL := Nat.floor_le hla0
  have hL' := Nat.lt_floor_add_one (lam n β)
  refine
    { hβ := hβ, hla := hla, hμν := hμν, hlan := hlan, hX := hX, hX' := hX', hY := hY,
      hY' := hY', hL := hL, hL' := hL', hμ1 := hμ, hXL := ?_, hXY := ?_ }
  · have e : mu n β + lam n β = ((n : K) - 1) - ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by
      unfold mu lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by positivity
    have : ((⌊mu n β⌋₊ + ⌊lam n β⌋₊ + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  · have e : lam n β = ((n : K) - 1) - ((n : K) - 1) * β / (2 + β) := by
      unfold lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β / (2 + β) := by positivity
    have : ((⌊mu n β⌋₊ + ⌊nu n β⌋₊ + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega

end cards

/-- **Lemma `lem:his`** (Lemma 14).  Let `β > 0` and `μ ≥ 1`.  Then the cards `d₀ = n - ⌊λ⌋`,
`d₁ = ⌊μ⌋ + 1` and `d₂ = n - ⌊ν⌋` (the natural numbers `dc0`, `dc1`, `dc2`, equal to `d0`,
`Kuhn.d1`, `Kuhn.d2`) satisfy `d₁ < d₀ < d₂`, and against `y_n`, with `φ` and `ψ` the fractional
parts of `μ` and `ν`:

(a) for `1 ≤ c ≤ d₁`, `W_B(c) = W_F(c) = 1 - n`; `W_K(c) < W_F(c)` for `1 ≤ c < d₁`, and
    `W_K(d₁) - W_F(d₁) = -(2+β)φ`;
(b) for `d₁ < c < d₂`, `W_K(c) = W_F(c) > W_B(c)`;
(c) `W_K(d₂) - W_F(d₂) = βψ`, and `W_K(d₂) > W_B(d₂)`;
(d) for `d₂ < c ≤ n`, `W_B(c) = W_K(c) > W_F(c)`.

Hypotheses: `β > 0` (the paper's standing assumption) and `μ ≥ 1`, as in the paper; `n ≥ 3` is
not assumed (it follows from `μ ≥ 1`). -/
theorem lemma_his [FloorRing K] {n : ℕ} {β : K} (hβ : 0 < β) (hμ : 1 ≤ mu n β) :
    ((dc0 n β : ℕ) : K) = d0 n β ∧ ((dc1 n β : ℕ) : K) = d1 n β ∧
    ((dc2 n β : ℕ) : K) = d2 n β ∧
    dc1 n β < dc0 n β ∧ dc0 n β < dc2 n β ∧
    -- (a)
    (∀ c, 1 ≤ c → c ≤ dc1 n β →
      WB n β (yn n β) c = 1 - n ∧ WF n β (yn n β) c = 1 - n) ∧
    (∀ c, 1 ≤ c → c < dc1 n β → WK n β (yn n β) c < WF n β (yn n β) c) ∧
    WK n β (yn n β) (dc1 n β) - WF n β (yn n β) (dc1 n β) = -(2 + β) * Int.fract (mu n β) ∧
    -- (b)
    (∀ c, dc1 n β < c → c < dc2 n β →
      WK n β (yn n β) c = WF n β (yn n β) c ∧ WB n β (yn n β) c < WF n β (yn n β) c) ∧
    -- (c)
    WK n β (yn n β) (dc2 n β) - WF n β (yn n β) (dc2 n β) = β * Int.fract (nu n β) ∧
    WB n β (yn n β) (dc2 n β) < WK n β (yn n β) (dc2 n β) ∧
    -- (d)
    (∀ c, dc2 n β < c → c ≤ n →
      WB n β (yn n β) c = WK n β (yn n β) c ∧ WF n β (yn n β) c < WK n β (yn n β) c) := by
  have h := hh_of hβ hμ
  have ey : yn n β = yS n (mu n β) (nu n β) (lam n β) := by simp only [yn, yS]
  have hμ0 : 0 ≤ mu n β := by linarith
  have hν0 : 0 ≤ nu n β := le_trans (Nat.cast_nonneg _) h.hY
  have hla0 : 0 ≤ lam n β := le_trans (Nat.cast_nonneg _) h.hL
  have hφ : Int.fract (mu n β) = mu n β - ⌊mu n β⌋₊ := by
    rw [← Int.self_sub_floor, floor_cast hμ0]
  have hψ : Int.fract (nu n β) = nu n β - ⌊nu n β⌋₊ := by
    rw [← Int.self_sub_floor, floor_cast hν0]
  have hXY := h.hXY
  have hXL := h.hXL
  have hYL := h.YL
  rw [ey]
  unfold dc0 dc1 dc2
  refine ⟨?_, ?_, ?_, by omega, by omega, fun c hc1 hc => his_a_eq h hc1 hc,
    fun c hc1 hc => his_a_lt h hc1 (by omega), ?_,
    fun c hc1 hc => his_b h (by omega) (by omega), ?_, ?_, fun c hc hcn => his_d h (by omega) hcn⟩
  · rw [d0, floor_cast hla0, Nat.cast_sub (by omega)]
  · rw [d1, floor_cast hμ0]; push_cast; ring
  · rw [d2, floor_cast hν0, Nat.cast_sub (by omega)]
  · rw [his_a_d1 h, hφ]
  · rw [(his_c h (by omega)).1, hψ]
  · exact (his_c h (by omega)).2

end KNGaps.KuhnLemHis
