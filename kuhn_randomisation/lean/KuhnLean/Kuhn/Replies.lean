import KuhnLean.Kuhn.Overlap

/-!
# Lemmas 2 and 4: the strategies `x_n` and `y_n` are best replies to each other

The strategies are written here through the numbers that define them: `y_n` calls with the part
of the cards in `[n-λ, n]` and bets after a check with the part in `[0, μ] ∪ [n-ν, n]`; `x_n` bets
with the part in `[0, π] ∪ [θ, n]`, checks and folds with the part in `[π, σ]` and checks and calls
with the part in `[σ, θ]`.  The hypotheses `Hyp` collect what the proofs use about these numbers:
the relations between `λ`, `μ` and `ν`, the whole numbers `X = ⌊μ⌋`, `Y = ⌊ν⌋` and `L = ⌊λ⌋`, the
definitions of `σ`, `θ` and `π` (with `d₁ = X + 1` and `d₂ = n - Y`), and the inequalities of
Lemma 3.

* Lemma 2 (`his`): against `y_n`, the best that the first player can do with card `c` is `vY c`,
  and each action that `x_n` uses at `c` attains it.
* Lemma 4 (`her`): against `x_n`, `y_n` calls only where `z ≤ 0`, folds only where `z ≥ 0`, bets
  only where `w ≤ 0` and checks only where `w ≥ 0`.
-/

namespace Kuhn

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The numbers behind `x_n` and `y_n`, and what the proofs use about them. -/
structure Hyp (n : ℕ) (β μ ν la π σ θ : K) (X Y L : ℕ) : Prop where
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
  hσ : (2 + 2 * β) * σ = 2 * β * ((n : K) - Y) + 2 * ((X : K) + 1) - β
  hθ : θ = 2 * ((n : K) - Y) - 1 - σ
  hπ : (2 + β) * π = β * ((n : K) - θ)
  hπ0 : 0 ≤ π
  hπX : π ≤ X + 1
  hXσ : (X : K) + 1 ≤ σ
  hσY : σ ≤ (n : K) - Y - 1
  hLθ : (n : K) - L ≤ θ
  hθn : θ ≤ n

/-- The second player's strategy `y_n`, through `μ`, `ν` and `λ`. -/
def yS (n : ℕ) (μ ν la : K) : Second K :=
  ⟨ov ((n : K) - la) n, fun d => ov 0 μ d + ov ((n : K) - ν) n d⟩

/-- The first player's strategy `x_n`, through `π`, `σ` and `θ`. -/
def xS (n : ℕ) (π σ θ : K) : First K :=
  ⟨fun c => ov 0 π c + ov θ n c, ov σ θ, ov π σ⟩

/-- The best the first player can do with card `c` against `y_n`. -/
def vY (n : ℕ) (β μ la : K) (X Y : ℕ) (c : ℕ) : K :=
  if c ≤ X + 1 then 1 - n
  else if c + Y < n then 2 * (c : K) - n - 1 - 2 * μ
  else if c + Y = n then (n : K) - 2 * Y - 1 + β * (μ - Y)
  else 2 * (c : K) - n - 1 + β * (la + 2 * c - 1 - 2 * n)

namespace Hyp

variable {n : ℕ} {β μ ν la π σ θ : K} {X Y L : ℕ}

lemma la_lt (h : Hyp n β μ ν la π σ θ X Y L) : la < n := by
  have : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  linarith [h.hla, h.hX', h.hY']

lemma nu_lt (h : Hyp n β μ ν la π σ θ X Y L) : ν < n := by
  linarith [h.la_lt, h.hla, h.hμ1]

lemma βla (h : Hyp n β μ ν la π σ θ X Y L) : β * la = 2 * μ + 2 * β * μ := by
  rw [h.hla]; linear_combination -h.hμν

lemma Yθ (h : Hyp n β μ ν la π σ θ X Y L) : (n : K) - Y ≤ θ := by
  linarith [h.hθ, h.hσY]

end Hyp

section his

variable {n : ℕ} {β μ ν la π σ θ : K} {X Y L : ℕ}

omit [IsStrictOrderedRing K] in
lemma yS_call (n : ℕ) (μ ν la : K) : (yS n μ ν la).call = ov ((n : K) - la) n := rfl

lemma lo_ySbet {c : ℕ} (hc : 1 ≤ c) :
    lo (yS n μ ν la).bet c = len 0 ((c : K) - 1) 0 μ + len 0 ((c : K) - 1) ((n : K) - ν) n := by
  rw [yS, lo_add, lo_ov _ _ hc, lo_ov _ _ hc]

lemma hi_ySbet {c : ℕ} (hc : c ≤ n) :
    hi n (yS n μ ν la).bet c = len (c : K) n 0 μ + len (c : K) n ((n : K) - ν) n := by
  rw [yS, hi_add, hi_ov _ _ hc, hi_ov _ _ hc]

/-- Lemma 2(a): cards up to `d₁`. -/
lemma his_a (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ X + 1) :
    WB n β (yS n μ ν la) c = 1 - n ∧ WF n β (yS n μ ν la) c = 1 - n ∧
      WK n β (yS n μ ν la) c ≤ 1 - n := by
  have hcn : c ≤ n := by have := h.hXY; omega
  have c1 : (1 : K) ≤ c := by exact_mod_cast hc1
  have c2 : (c : K) ≤ X + 1 := by exact_mod_cast hc
  have c3 : (X : K) + L + 2 ≤ n := by exact_mod_cast h.hXL
  have c4 : (X : K) + Y + 2 ≤ n := by exact_mod_cast h.hXY
  have hL' := h.hL'; have hY' := h.hY'; have hX := h.hX; have hβ := h.hβ
  have := h.la_lt; have := h.nu_lt; have := h.βla
  have e1 : lo (yS n μ ν la).call c = 0 := by
    rw [yS_call, lo_ov _ _ hc1, len_left]; linarith
  have e2 : hi n (yS n μ ν la).call c = la := by
    rw [yS_call, hi_ov _ _ hcn, len_inner] <;> linarith [h.hL]
  have e3 : lo (yS n μ ν la).bet c = (c : K) - 1 := by
    rw [lo_ySbet hc1, len_outer (le_refl _) (by linarith) (by linarith), len_left (by linarith)]
    ring
  have e4 : len (c : K) n ((n : K) - ν) n = ν := by
    rw [len_inner] <;> linarith [h.hY]
  have e5 := len_nonneg (c : K) n 0 μ
  have hbet := hi_ySbet (n := n) (μ := μ) (ν := ν) (la := la) hcn
  refine ⟨?_, ?_, ?_⟩
  · rw [WB, e1, e2]; linear_combination -h.hlan
  · rw [WF, e3]; ring
  · rw [WK, e3, hbet, e4]
    have := mul_le_mul_of_nonneg_left c2 hβ.le
    have := mul_le_mul_of_nonneg_left hX hβ.le
    have := mul_nonneg hβ.le e5
    linarith [h.hμν]

/-- Lemma 2(b): cards strictly between `d₁` and `d₂`. -/
lemma his_b (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc1 : X + 2 ≤ c) (hc : c + Y + 1 ≤ n) :
    WK n β (yS n μ ν la) c = 2 * (c : K) - n - 1 - 2 * μ ∧
      WF n β (yS n μ ν la) c = 2 * (c : K) - n - 1 - 2 * μ ∧
      WB n β (yS n μ ν la) c ≤ 2 * (c : K) - n - 1 - 2 * μ := by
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
  refine ⟨?_, kf, ?_⟩
  · rw [WK, e3, e4]; linear_combination h.hμν
  · rcases lt_trichotomy (c + L) n with hcL | hcL | hcL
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

/-- Lemma 2(c): the card `d₂`. -/
lemma his_c (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : c + Y = n) :
    WK n β (yS n μ ν la) c = (n : K) - 2 * Y - 1 + β * (μ - Y) ∧
      WB n β (yS n μ ν la) c ≤ (n : K) - 2 * Y - 1 + β * (μ - Y) ∧
      WF n β (yS n μ ν la) c ≤ (n : K) - 2 * Y - 1 + β * (μ - Y) := by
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
  have kk : WK n β (yS n μ ν la) c = (n : K) - 2 * Y - 1 + β * (μ - Y) := by
    rw [WK, e3, e4]; linear_combination 2 * c2
  refine ⟨kk, ?_, ?_⟩
  · rw [WB, e1, e2]
    have := mul_le_mul_of_nonneg_left hY'.le hβ.le
    have hβc : β * c + β * Y = β * n := by rw [← mul_add, c2]
    linarith [h.hμν]
  · rw [WF, e3]
    have := mul_le_mul_of_nonneg_left hY hβ.le
    linarith [h.hμν]

/-- Lemma 2(d): cards above `d₂`. -/
lemma his_d (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : n < c + Y) (hcn : c ≤ n) :
    WB n β (yS n μ ν la) c = 2 * (c : K) - n - 1 + β * (la + 2 * c - 1 - 2 * n) ∧
      WK n β (yS n μ ν la) c = 2 * (c : K) - n - 1 + β * (la + 2 * c - 1 - 2 * n) ∧
      WF n β (yS n μ ν la) c ≤ 2 * (c : K) - n - 1 + β * (la + 2 * c - 1 - 2 * n) := by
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
  refine ⟨?_, ?_, ?_⟩
  · rw [WB, e1, e2]; ring
  · rw [WK, e3, e4, hla]; ring
  · rw [WF, e3]
    have := mul_le_mul_of_nonneg_left (by linarith : (n : K) - c ≤ ν - 1) hβ.le
    linarith [h.hμν]

omit [Field K] [IsStrictOrderedRing K] in
lemma max3_eq {a b e v : K} (ha : a ≤ v) (hb : b ≤ v) (he : e ≤ v) (h : a = v ∨ b = v ∨ e = v) :
    max a (max b e) = v := by
  refine le_antisymm (max_le ha (max_le hb he)) ?_
  rcases h with h | h | h
  · rw [← h]; exact le_max_left _ _
  · rw [← h]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [← h]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- Lemma 2: against `y_n` the first player's best with card `c` is `vY c`; betting attains it for
`c ≤ d₁` and `c > d₂`, checking and calling for `c > d₁`, and checking and folding for `c < d₂`. -/
lemma his (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : c ∈ Icc 1 n) :
    Mx n β (yS n μ ν la) c = vY n β μ la X Y c ∧
      (c ≤ X + 1 ∨ n < c + Y → WB n β (yS n μ ν la) c = vY n β μ la X Y c) ∧
      (X + 2 ≤ c → WK n β (yS n μ ν la) c = vY n β μ la X Y c) ∧
      (c + Y < n → WF n β (yS n μ ν la) c = vY n β μ la X Y c) := by
  rw [mem_Icc] at hc
  have hXY := h.hXY
  by_cases ha : c ≤ X + 1
  · obtain ⟨k1, k2, k3⟩ := his_a h hc.1 ha
    have hv : vY n β μ la X Y c = 1 - n := by simp [vY, ha]
    rw [hv]
    exact ⟨max3_eq k1.le k3 k2.le (Or.inl k1), fun _ => k1, fun h' => by omega,
      fun _ => k2⟩
  by_cases hb : c + Y < n
  · obtain ⟨k1, k2, k3⟩ := his_b h (c := c) (by omega) (by omega)
    have hv : vY n β μ la X Y c = 2 * (c : K) - n - 1 - 2 * μ := by simp [vY, ha, hb]
    rw [hv]
    exact ⟨max3_eq k3 k1.le k2.le (Or.inr (Or.inl k1)), fun h' => by omega, fun _ => k1,
      fun _ => k2⟩
  by_cases hc' : c + Y = n
  · obtain ⟨k1, k2, k3⟩ := his_c h hc'
    have hv : vY n β μ la X Y c = (n : K) - 2 * Y - 1 + β * (μ - Y) := by simp [vY, ha, hc']
    rw [hv]
    exact ⟨max3_eq k2 k1.le k3 (Or.inr (Or.inl k1)), fun h' => by omega, fun _ => k1,
      fun h' => by omega⟩
  · obtain ⟨k1, k2, k3⟩ := his_d h (c := c) (by omega) hc.2
    have hv : vY n β μ la X Y c = 2 * (c : K) - n - 1 + β * (la + 2 * c - 1 - 2 * n) := by
      simp [vY, ha, hb, hc']
    rw [hv]
    exact ⟨max3_eq k1.le k2.le k3 (Or.inl k1), fun _ => k1, fun _ => k2, fun h' => by omega⟩

end his

section her

variable {n : ℕ} {β μ ν la π σ θ : K} {X Y L : ℕ}

lemma lo_xSbet {d : ℕ} (hd : 1 ≤ d) :
    lo (xS n π σ θ).bet d = len 0 ((d : K) - 1) 0 π + len 0 ((d : K) - 1) θ n := by
  rw [xS, lo_add, lo_ov _ _ hd, lo_ov _ _ hd]

lemma hi_xSbet {d : ℕ} (hd : d ≤ n) :
    hi n (xS n π σ θ).bet d = len (d : K) n 0 π + len (d : K) n θ n := by
  rw [xS, hi_add, hi_ov _ _ hd, hi_ov _ _ hd]

omit [IsStrictOrderedRing K] in
lemma xS_call (n : ℕ) (π σ θ : K) : (xS n π σ θ).call = ov σ θ := rfl

omit [IsStrictOrderedRing K] in
lemma xS_fold (n : ℕ) (π σ θ : K) : (xS n π σ θ).fold = ov π σ := rfl

/-- Lemma 4, calls: `z ≤ 0` from `d₀` on. -/
lemma her_z_le (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : n ≤ d + L) (hdn : d ≤ n) :
    zz n β (xS n π σ θ) d ≤ 0 := by
  have hXL := h.hXL
  have hd1 : 1 ≤ d := by omega
  have c1 : (n : K) ≤ d + L := by exact_mod_cast hd
  have c2 : (X : K) + L + 2 ≤ n := by exact_mod_cast hXL
  have hπX := h.hπX; have hπ0 := h.hπ0; have hβ := h.hβ
  have e1 : len (d : K) n 0 π = 0 := len_right (by linarith)
  have e2 : len 0 ((d : K) - 1) 0 π = π := by rw [len_inner (le_refl _) hπ0 (by linarith)]; ring
  rw [zz, hi_xSbet hdn, lo_xSbet hd1, e1, e2]
  have k1 := len_le_right (s := (d : K)) (t := n) h.hθn
  have k2 := len_nonneg 0 ((d : K) - 1) θ n
  have := mul_le_mul_of_nonneg_left k1 hβ.le
  have := mul_nonneg (by linarith : (0 : K) ≤ 2 + β) k2
  linarith [h.hπ]

/-- Lemma 4, folds: `z ≥ 0` up to `d₀`. -/
lemma her_z_ge (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d + L ≤ n) :
    0 ≤ zz n β (xS n π σ θ) d := by
  have hdn : d ≤ n := by omega
  have c1 : (d : K) + L ≤ n := by exact_mod_cast hd
  have hLθ := h.hLθ; have hπ0 := h.hπ0; have hβ := h.hβ
  have e1 : len 0 ((d : K) - 1) θ n = 0 := len_left (by linarith)
  have e2 : len (d : K) n θ n = n - θ := len_inner (by linarith) h.hθn le_rfl
  rw [zz, hi_xSbet hdn, lo_xSbet hd1, e1, e2]
  have k1 := len_le_right (s := (0 : K)) (t := (d : K) - 1) hπ0
  have k2 := len_nonneg (d : K) n 0 π
  have := mul_le_mul_of_nonneg_left k1 (by linarith : (0 : K) ≤ 2 + β)
  have := mul_nonneg hβ.le k2
  linarith [h.hπ]

/-- Lemma 4, bets after a check: `w ≤ 0` up to `d₁`. -/
lemma her_w_low (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X + 1) :
    ww n β (xS n π σ θ) d ≤ 0 := by
  have hXY := h.hXY
  have hdn : d ≤ n := by omega
  have c1 : (d : K) ≤ X + 1 := by exact_mod_cast hd
  have hXσ := h.hXσ; have hσY := h.hσY; have hθ := h.hθ; have hθn := h.hθn; have hπX := h.hπX
  have hβ := h.hβ
  have e1 : len 0 ((d : K) - 1) σ θ = 0 := len_left (by linarith)
  have e2 : len (d : K) n σ θ = θ - σ := len_inner (by linarith) (by linarith) hθn
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd1, hi_ov _ _ hdn, e1, e2]
  have k : σ - (X + 1) ≤ len (d : K) n π σ := by
    rcases le_total (d : K) π with h' | h'
    · rw [len_inner h' (by linarith) (by linarith)]; linarith
    · rw [len_low h' (by linarith) (by linarith)]; linarith
  have : β * θ = β * (2 * ((n : K) - Y) - 1 - σ) := by rw [hθ]
  linarith [h.hσ]

/-- Lemma 4, checks: `w ≥ 0` from `d₁` to `d₂`. -/
lemma her_w_mid (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd1 : X + 1 ≤ d) (hd : d + Y ≤ n) :
    0 ≤ ww n β (xS n π σ θ) d := by
  have hdn : d ≤ n := by omega
  have hd0 : 1 ≤ d := by omega
  have c1 : (X : K) + 1 ≤ d := by exact_mod_cast hd1
  have c2 : (d : K) + Y ≤ n := by exact_mod_cast hd
  have hXσ := h.hXσ; have hσY := h.hσY; have hθ := h.hθ; have hθn := h.hθn; have hπX := h.hπX
  have hβ := h.hβ; have hYθ := h.Yθ
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd0, hi_ov _ _ hdn]
  rcases le_total (d : K) σ with h1 | h1
  · have e1 : len 0 ((d : K) - 1) σ θ = 0 := len_left (by linarith)
    have e2 : len (d : K) n σ θ = θ - σ := len_inner h1 (by linarith) hθn
    have e3 : len (d : K) n π σ = σ - d := len_low (by linarith) h1 (by linarith)
    rw [e1, e2, e3]
    have : β * θ = β * (2 * ((n : K) - Y) - 1 - σ) := by rw [hθ]
    linarith [h.hσ]
  have e1 : len (d : K) n π σ = 0 := len_right h1
  have e2 : len (d : K) n σ θ = θ - d := len_low h1 (by linarith) hθn
  rw [e1, e2]
  rcases le_total ((d : K) - 1) σ with h2 | h2
  · rw [len_left (s := 0) h2]
    have := mul_nonneg hβ.le (by linarith : (0 : K) ≤ θ - d)
    linarith
  · rw [len_high (s := 0) (by linarith) h2 (by linarith)]
    have := mul_nonneg hβ.le (by linarith : (0 : K) ≤ θ + σ + 1 - 2 * d)
    linarith

/-- Lemma 4, bets after a check: `w ≤ 0` from `d₂` on. -/
lemma her_w_high (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : n ≤ d + Y) (hdn : d ≤ n) :
    ww n β (xS n π σ θ) d ≤ 0 := by
  have hXY := h.hXY
  have hd0 : 1 ≤ d := by omega
  have c1 : (n : K) ≤ d + Y := by exact_mod_cast hd
  have hXσ := h.hXσ; have hσY := h.hσY; have hθ := h.hθ; have hθn := h.hθn
  have hβ := h.hβ; have hYθ := h.Yθ
  have hX0 : (0 : K) ≤ X := Nat.cast_nonneg X
  have e0 : len (d : K) n π σ = 0 := len_right (by linarith)
  rw [ww, xS_call, xS_fold, hi_ov _ _ hdn, lo_ov _ _ hd0, hi_ov _ _ hdn, e0]
  rcases le_total (d : K) θ with h1 | h1
  · have e1 : len (d : K) n σ θ = θ - d := len_low (by linarith) h1 hθn
    have e2 : len 0 ((d : K) - 1) σ θ = d - 1 - σ := len_high (by linarith) (by linarith)
      (by linarith)
    rw [e1, e2]
    have := mul_nonneg hβ.le (by linarith : (0 : K) ≤ 2 * d - θ - σ - 1)
    linarith
  rw [len_right (s := (d : K)) h1]
  rcases le_total ((d : K) - 1) θ with h2 | h2
  · rw [len_high (s := 0) (by linarith) (by linarith) h2]
    have := mul_nonneg hβ.le (by linarith : (0 : K) ≤ d - 1 - σ)
    linarith
  · rw [len_inner (s := 0) (by linarith) (by linarith) h2]
    have := mul_nonneg hβ.le (by linarith : (0 : K) ≤ θ - σ)
    linarith

/-- Lemma 4: `y_n` is a best reply to `x_n`. -/
lemma her (h : Hyp n β μ ν la π σ θ X Y L) {d : ℕ} (hd : d ∈ Icc 1 n) :
    (0 < (yS n μ ν la).call d → zz n β (xS n π σ θ) d ≤ 0) ∧
      ((yS n μ ν la).call d < 1 → 0 ≤ zz n β (xS n π σ θ) d) ∧
      (0 < (yS n μ ν la).bet d → ww n β (xS n π σ θ) d ≤ 0) ∧
      ((yS n μ ν la).bet d < 1 → 0 ≤ ww n β (xS n π σ θ) d) := by
  rw [mem_Icc] at hd
  have c0 : (1 : K) ≤ d := by exact_mod_cast hd.1
  have c1 : (d : K) ≤ n := by exact_mod_cast hd.2
  have hL' := h.hL'; have hL := h.hL; have hX' := h.hX'; have hY := h.hY; have hY' := h.hY'
  have hX := h.hX
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · have k := (ov_pos h').1
    have : (n : K) < d + L + 1 := by linarith
    exact her_z_le h (by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)) hd.2
  · rcases ov_lt_one h' with k | k
    · have : (d : K) + L < n + 1 := by linarith
      exact her_z_ge h hd.1 (Nat.lt_succ_iff.1 (by exact_mod_cast this))
    · linarith
  · change 0 < ov 0 μ d + ov ((n : K) - ν) n d at h'
    by_cases k : 0 < ov 0 μ d
    · have k' := (ov_pos k).2
      have : (d : K) < X + 1 + 1 := by linarith
      exact her_w_low h hd.1 (Nat.lt_succ_iff.1 (by exact_mod_cast this))
    · have k' := (ov_pos (by linarith : 0 < ov ((n : K) - ν) n d)).1
      have : (n : K) < d + Y + 1 := by linarith
      exact her_w_high h (Nat.lt_succ_iff.1 (by exact_mod_cast this)) hd.2
  · change ov 0 μ d + ov ((n : K) - ν) n d < 1 at h'
    have k1 := ov_lt_one (by linarith [ov_nonneg ((n : K) - ν) n d] : ov 0 μ d < 1)
    have k2 := ov_lt_one (by linarith [ov_nonneg (0 : K) μ d] : ov ((n : K) - ν) n d < 1)
    have e1 : X + 1 ≤ d := by
      rcases k1 with k1 | k1
      · linarith
      · have : (X : K) < d := by linarith
        exact_mod_cast this
    have e2 : d + Y ≤ n := by
      rcases k2 with k2 | k2
      · have : (d : K) + Y < n + 1 := by linarith
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      · linarith
    exact her_w_mid h e1 e2

/-- Lemma 2, read for `x_n`: every action that `x_n` uses is a best one against `y_n`. -/
lemma his_support (h : Hyp n β μ ν la π σ θ X Y L) {c : ℕ} (hc : c ∈ Icc 1 n) :
    (0 < (xS n π σ θ).bet c → Mx n β (yS n μ ν la) c ≤ WB n β (yS n μ ν la) c) ∧
      (0 < (xS n π σ θ).call c → Mx n β (yS n μ ν la) c ≤ WK n β (yS n μ ν la) c) ∧
      (0 < (xS n π σ θ).fold c → Mx n β (yS n μ ν la) c ≤ WF n β (yS n μ ν la) c) := by
  obtain ⟨k0, kB, kK, kF⟩ := his h hc
  have hπX := h.hπX; have hXσ := h.hXσ; have hσY := h.hσY; have hYθ := h.Yθ
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · rw [k0, kB]
    change 0 < ov 0 π c + ov θ n c at h'
    by_cases k : 0 < ov 0 π c
    · have k' := (ov_pos k).2
      have : (c : K) < X + 1 + 1 := by linarith
      exact Or.inl (Nat.lt_succ_iff.1 (by exact_mod_cast this))
    · have k' := (ov_pos (by linarith [ov_nonneg (0 : K) π c] : 0 < ov θ n c)).1
      have : (n : K) < c + Y := by linarith
      exact Or.inr (by exact_mod_cast this)
  · rw [k0, kK]
    have k' := (ov_pos h').1
    have : (X : K) + 1 < c := by linarith
    have : X + 1 < c := by exact_mod_cast this
    omega
  · rw [k0, kF]
    have k' := (ov_pos h').2
    have : (c : K) + Y < n := by linarith
    exact_mod_cast this

lemma xS_isFirst (h : Hyp n β μ ν la π σ θ X Y L) : IsFirst n (xS n π σ θ) := by
  intro c hc
  rw [mem_Icc] at hc
  have c0 : (1 : K) ≤ c := by exact_mod_cast hc.1
  have c1 : (c : K) ≤ n := by exact_mod_cast hc.2
  have hσθ : σ ≤ θ := by linarith [h.hθ, h.hσY]
  have hπσ : π ≤ σ := by linarith [h.hπX, h.hXσ]
  refine ⟨add_nonneg (ov_nonneg _ _ _) (ov_nonneg _ _ _), ov_nonneg _ _ _, ov_nonneg _ _ _, ?_⟩
  change ov 0 π c + ov θ (n : K) c + ov σ θ c + ov π σ c = 1
  have e : ov 0 π c + ov θ (n : K) c + ov σ θ c + ov π σ c = ov 0 (n : K) c := by
    rw [← ov_add h.hπ0 (hπσ.trans (hσθ.trans h.hθn)), ← ov_add hπσ (hσθ.trans h.hθn),
      ← ov_add hσθ h.hθn]
    ring
  rw [e, ov_eq_len, len_outer (by linarith) (by linarith) c1]
  ring

lemma yS_isSecond (h : Hyp n β μ ν la π σ θ X Y L) : IsSecond n (yS n μ ν la) := by
  intro d _
  have hμ0 : (0 : K) ≤ μ := by linarith [h.hμ1]
  have hμν : μ ≤ (n : K) - ν := by linarith [h.la_lt, h.hla]
  have hν : (n : K) - ν ≤ n := by linarith [h.hY, Nat.cast_nonneg (α := K) Y]
  refine ⟨ov_nonneg _ _ _, ov_le_one _ _ _, add_nonneg (ov_nonneg _ _ _) (ov_nonneg _ _ _), ?_⟩
  change ov 0 μ d + ov ((n : K) - ν) n d ≤ 1
  have := ov_add hμ0 hμν d
  have := ov_add (hμ0.trans hμν) hν d
  linarith [ov_nonneg μ ((n : K) - ν) d, ov_le_one (0 : K) n d]

end her

end Kuhn
