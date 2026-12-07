import KuhnLean.KNGaps.KuhnLemHis

/-!
# Kuhn poker with `n` cards and any bet: Lemma `lem:her`

The paper *Kuhn Poker with n Cards and Any Bet Size*, Lemma `lem:her` (Lemma 16 of the amsart
version): if `μ ≥ 1`, `π > 0`, `π ≤ d₁ ≤ σ ≤ d₂ - 1` and `d₀ ≤ θ`, then against `x_n`:
`z(d₀) = 0`; `w(d₁) = w(d₂) = 0`; `w` does not decrease on the cards up to `d₁` and does not
increase on the cards from `d₂` on; and `w ≥ 0` between `d₁` and `d₂`.

`Kuhn.her` and `Kuhn.her_z_le` to `Kuhn.her_w_high` prove the signs of `z` and `w` that make `y_n`
a best reply to `x_n`, under the structure `Kuhn.Hyp`, which also contains the conditions on
`μ`, `ν`, `λ` used for `y_n` (among them `μ ≥ 1`).  Here the computations are redone under the
structure `XH`, which keeps only what `x_n` needs; `XH` follows from `β > 0`, `n ≥ 2` and the
conditions on `π`, `σ`, `θ` (`xh_of`).  So the lemma holds without `μ ≥ 1` (`her_general`, for
`n ≥ 2`), and `π > 0` is used only as `π ≥ 0`.
-/

namespace KNGaps.KuhnLemHer

open Kuhn Finset KNGaps.KuhnLemMasses KNGaps.KuhnLemHis

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- What the computations against `x_n` use about `π`, `σ`, `θ` and `X = ⌊μ⌋`, `Y = ⌊ν⌋`,
`L = ⌊λ⌋`: the fields of `Kuhn.Hyp` that do not concern `y_n`. -/
structure XH (n : ℕ) (β π σ θ : K) (X Y L : ℕ) : Prop where
  hβ : 0 < β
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

namespace XH

variable {n : ℕ} {β π σ θ : K} {X Y L : ℕ}

lemma Yθ (h : XH n β π σ θ X Y L) : (n : K) - Y ≤ θ := by
  linarith [h.hθ, h.hσY]

end XH

section her

variable {n : ℕ} {β π σ θ : K} {X Y L : ℕ}

/-- Calls: `z ≤ 0` from `d₀` on. -/
lemma z_le (h : XH n β π σ θ X Y L) {d : ℕ} (hd : n ≤ d + L) (hdn : d ≤ n) :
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

/-- Folds: `z ≥ 0` up to `d₀`. -/
lemma z_ge (h : XH n β π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d + L ≤ n) :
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

/-- Bets after a check: `w ≤ 0` up to `d₁`. -/
lemma w_low (h : XH n β π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ X + 1) :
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

/-- Checks: `w ≥ 0` from `d₁` to `d₂`. -/
lemma w_mid (h : XH n β π σ θ X Y L) {d : ℕ} (hd1 : X + 1 ≤ d) (hd : d + Y ≤ n) :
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

/-- Bets after a check: `w ≤ 0` from `d₂` on. -/
lemma w_high (h : XH n β π σ θ X Y L) {d : ℕ} (hd : n ≤ d + Y) (hdn : d ≤ n) :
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

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `w(d+1) - w(d) = 2F(d+1) - β(K(d) + K(d+1))`, for every strategy of the first player. -/
lemma ww_succ (β : K) (x : First K) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    ww n β x (d + 1) - ww n β x d = 2 * x.fold (d + 1) - β * (x.call d + x.call (d + 1)) := by
  unfold ww
  rw [hi_pred x.call hdn, hi_pred x.fold hdn, lo_succ x.call hd1]
  ring

/-- `w` does not decrease on the cards up to `d₁`: no card there checks and calls. -/
lemma w_step_low (h : XH n β π σ θ X Y L) {d : ℕ} (hd1 : 1 ≤ d) (hd : d + 1 ≤ X + 1) :
    ww n β (xS n π σ θ) d ≤ ww n β (xS n π σ θ) (d + 1) := by
  have hdn : d < n := by have := h.hXY; omega
  have c1 : ((d + 1 : ℕ) : K) ≤ X + 1 := by exact_mod_cast hd
  have hXσ := h.hXσ
  have k1 : (xS n π σ θ).call d = 0 := by
    rw [xS_call, ov_eq_len, len_left]; push_cast at c1; linarith
  have k2 : (xS n π σ θ).call (d + 1) = 0 := by
    rw [xS_call, ov_eq_len, len_left]; linarith
  have k3 : 0 ≤ (xS n π σ θ).fold (d + 1) := by rw [xS_fold]; exact ov_nonneg _ _ _
  have := ww_succ (n := n) β (xS n π σ θ) hd1 hdn
  rw [k1, k2] at this
  linarith

/-- `w` does not increase on the cards from `d₂` on: no card there checks and folds. -/
lemma w_step_high (h : XH n β π σ θ X Y L) {d : ℕ} (hd : n ≤ d + Y) (hdn : d < n) :
    ww n β (xS n π σ θ) (d + 1) ≤ ww n β (xS n π σ θ) d := by
  have hd1 : 1 ≤ d := by have := h.hXY; omega
  have c1 : (n : K) ≤ d + Y := by exact_mod_cast hd
  have hσY := h.hσY; have hβ := h.hβ
  have k1 : (xS n π σ θ).fold (d + 1) = 0 := by
    rw [xS_fold, ov_eq_len, len_right]; push_cast; linarith
  have k2 : 0 ≤ (xS n π σ θ).call d := by rw [xS_call]; exact ov_nonneg _ _ _
  have k3 : 0 ≤ (xS n π σ θ).call (d + 1) := by rw [xS_call]; exact ov_nonneg _ _ _
  have := ww_succ (n := n) β (xS n π σ θ) hd1 hdn
  rw [k1] at this
  have := mul_nonneg hβ.le (add_nonneg k2 k3)
  linarith

end her

omit [Field K] [IsStrictOrderedRing K] in
/-- A function on the natural numbers that does not decrease from each number to the next on
`[a, b]` is monotone there. -/
lemma monotoneOn_of_step {f : ℕ → K} {a b : ℕ} (h : ∀ d, a ≤ d → d + 1 ≤ b → f d ≤ f (d + 1)) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have hy2 : y + 1 ≤ b := hy.2
    exact (ih ⟨hx.1.trans hxy, by omega⟩).trans (h y (hx.1.trans hxy) hy2)

omit [Field K] [IsStrictOrderedRing K] in
lemma antitoneOn_of_step {f : ℕ → K} {a b : ℕ} (h : ∀ d, a ≤ d → d + 1 ≤ b → f (d + 1) ≤ f d) :
    AntitoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have hy2 : y + 1 ≤ b := hy.2
    exact (h y (hx.1.trans hxy) hy2).trans (ih ⟨hx.1.trans hxy, by omega⟩)

section main

variable [FloorRing K] {n : ℕ} {β : K}

/-- `β > 0`, `n ≥ 2` and the conditions of the lemma on `π`, `σ`, `θ` give `XH` for the numbers
behind `x_n` (here `π ≥ 0` suffices). -/
lemma xh_of (hβ : 0 < β) (hn : 2 ≤ n) (hπ0 : 0 ≤ piK n β) (hπd1 : piK n β ≤ d1 n β)
    (hd1σ : d1 n β ≤ sig n β) (hσd2 : sig n β ≤ d2 n β - 1) (hd0θ : d0 n β ≤ tht n β) :
    XH n β (piK n β) (sig n β) (tht n β) ⌊mu n β⌋₊ ⌊nu n β⌋₊ ⌊lam n β⌋₊ := by
  have hD : 0 < (1 + β) * (2 + β) := by positivity
  have h1β : (0 : K) < 1 + β := by linarith
  have h2β : (0 : K) < 2 + β := by linarith
  have hm : (0 : K) < n - 1 := by
    have : (2 : K) ≤ n := by exact_mod_cast hn
    linarith
  have hμ0 : 0 ≤ mu n β := by unfold mu; positivity
  have hν0 : 0 ≤ nu n β := by unfold nu; positivity
  have hla0 : 0 ≤ lam n β := by unfold lam; positivity
  obtain ⟨c0, c1, c2⟩ := dc_cast (n := n) hβ (by omega)
  unfold dc0 at c0
  unfold dc1 at c1
  unfold dc2 at c2
  have hLn : ⌊lam n β⌋₊ ≤ n := by
    have : (⌊lam n β⌋₊ : K) ≤ lam n β := Nat.floor_le hla0
    have e : lam n β = ((n : K) - 1) - ((n : K) - 1) * β / (2 + β) := by
      unfold lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β / (2 + β) := by positivity
    have : (⌊lam n β⌋₊ : K) ≤ n := by linarith
    exact_mod_cast this
  have hYn : ⌊nu n β⌋₊ ≤ n := by
    have : (⌊nu n β⌋₊ : K) ≤ nu n β := Nat.floor_le hν0
    have : nu n β ≤ n := by
      unfold nu; rw [div_le_iff₀ h1β]; nlinarith
    have : (⌊nu n β⌋₊ : K) ≤ n := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub hLn] at c0
  rw [Nat.cast_sub hYn] at c2
  push_cast at c1
  rw [← c1] at hπd1 hd1σ
  rw [← c2] at hσd2
  rw [← c0] at hd0θ
  have eσ : sig n β = (2 * β * ((n : K) - ⌊nu n β⌋₊) + 2 * ((⌊mu n β⌋₊ : K) + 1) - β) /
      (2 + 2 * β) := by rw [sig, ← c1, ← c2]
  have eθ : tht n β = 2 * ((n : K) - ⌊nu n β⌋₊) - 1 - sig n β := by rw [tht, ← c2]
  have eπ : piK n β = β * ((n : K) - tht n β) / (2 + β) := rfl
  have hθn : tht n β ≤ n := by
    have : 0 ≤ β * ((n : K) - tht n β) := by
      have := mul_nonneg h2β.le hπ0
      rw [eπ, mul_div_cancel₀ _ h2β.ne'] at this
      exact this
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith
  refine
    { hβ := hβ, hXL := ?_, hXY := ?_, hσ := ?_, hθ := eθ, hπ := ?_, hπ0 := hπ0,
      hπX := hπd1, hXσ := hd1σ, hσY := hσd2, hLθ := hd0θ, hθn := hθn }
  · have e : mu n β + lam n β = ((n : K) - 1) - ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by
      unfold mu lam; field_simp; ring
    have : 0 < ((n : K) - 1) * β ^ 2 / ((1 + β) * (2 + β)) := by positivity
    have hX := Nat.floor_le hμ0
    have hL := Nat.floor_le hla0
    have : ((⌊mu n β⌋₊ + ⌊lam n β⌋₊ + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  · have e : mu n β + nu n β = ((n : K) - 1) - ((n : K) - 1) * β / (2 + β) := by
      unfold mu nu; field_simp; ring
    have : 0 < ((n : K) - 1) * β / (2 + β) := by positivity
    have hX := Nat.floor_le hμ0
    have hY := Nat.floor_le hν0
    have : ((⌊mu n β⌋₊ + ⌊nu n β⌋₊ + 1 : ℕ) : K) < n := by push_cast; linarith
    have := (Nat.cast_lt (α := K)).1 this
    omega
  · rw [eσ]; field_simp
  · rw [eπ]; field_simp

/-- Lemma `lem:her` without `μ ≥ 1`: for `β > 0`, `n ≥ 2`, `π ≥ 0`, `π ≤ d₁ ≤ σ ≤ d₂ - 1` and
`d₀ ≤ θ`, against `x_n`: `z(d₀) = 0`; `w(d₁) = w(d₂) = 0`; `w` does not decrease on the cards
`1, …, d₁` and does not increase on the cards `d₂, …, n`; and `w ≥ 0` on the cards
`d₁, …, d₂`. -/
theorem her_general (hβ : 0 < β) (hn : 2 ≤ n) (hπ0 : 0 ≤ piK n β) (hπd1 : piK n β ≤ d1 n β)
    (hd1σ : d1 n β ≤ sig n β) (hσd2 : sig n β ≤ d2 n β - 1) (hd0θ : d0 n β ≤ tht n β) :
    zz n β (xn n β) (dc0 n β) = 0 ∧
    ww n β (xn n β) (dc1 n β) = 0 ∧ ww n β (xn n β) (dc2 n β) = 0 ∧
    MonotoneOn (ww n β (xn n β)) (Set.Icc 1 (dc1 n β)) ∧
    AntitoneOn (ww n β (xn n β)) (Set.Icc (dc2 n β) n) ∧
    (∀ d, dc1 n β ≤ d → d ≤ dc2 n β → 0 ≤ ww n β (xn n β) d) := by
  have h := xh_of hβ hn hπ0 hπd1 hd1σ hσd2 hd0θ
  have ex : xn n β = xS n (piK n β) (sig n β) (tht n β) := rfl
  have hXL := h.hXL
  have hXY := h.hXY
  rw [ex]
  unfold dc0 dc1 dc2
  refine ⟨le_antisymm (z_le h (by omega) (by omega)) (z_ge h (by omega) (by omega)),
    le_antisymm (w_low h (by omega) le_rfl) (w_mid h le_rfl (by omega)),
    le_antisymm (w_high h (by omega) (by omega)) (w_mid h (by omega) (by omega)),
    monotoneOn_of_step fun d hd1 hd => w_step_low h hd1 hd,
    antitoneOn_of_step fun d hd1 hd => w_step_high h (by omega) (by omega),
    fun d hd1 hd2 => w_mid h hd1 (by omega)⟩

/-- **Lemma `lem:her`** (Lemma 16).  If `μ ≥ 1`, `π > 0`, `π ≤ d₁ ≤ σ ≤ d₂ - 1` and `d₀ ≤ θ`, then
against `x_n`: `z(d₀) = 0`; `w(d₁) = w(d₂) = 0`; `w` does not decrease on the cards up to `d₁`
(`1, …, d₁`) and does not increase on the cards from `d₂` on (`d₂, …, n`); and `w ≥ 0` between
`d₁` and `d₂` (on the cards `d₁, …, d₂`).  The cards `d₀`, `d₁`, `d₂` are `dc0`, `dc1`, `dc2`,
equal to `d0`, `Kuhn.d1`, `Kuhn.d2` (`dc_cast`).

Hypotheses: those of the paper, with `β > 0` (the standing assumption).  `μ ≥ 1` is used only to
get `n ≥ 2`, and `π > 0` only as `π ≥ 0` (`her_general`). -/
theorem lemma_her (hβ : 0 < β) (hμ : 1 ≤ mu n β) (hπ : 0 < piK n β) (hπd1 : piK n β ≤ d1 n β)
    (hd1σ : d1 n β ≤ sig n β) (hσd2 : sig n β ≤ d2 n β - 1) (hd0θ : d0 n β ≤ tht n β) :
    zz n β (xn n β) (dc0 n β) = 0 ∧
    ww n β (xn n β) (dc1 n β) = 0 ∧ ww n β (xn n β) (dc2 n β) = 0 ∧
    MonotoneOn (ww n β (xn n β)) (Set.Icc 1 (dc1 n β)) ∧
    AntitoneOn (ww n β (xn n β)) (Set.Icc (dc2 n β) n) ∧
    (∀ d, dc1 n β ≤ d → d ≤ dc2 n β → 0 ≤ ww n β (xn n β) d) := by
  have hn : 2 ≤ n := by
    have := (hh_of hβ hμ).hXY
    omega
  exact her_general hβ hn hπ.le hπd1 hd1σ hσd2 hd0θ

end main

end KNGaps.KuhnLemHer
