import KuhnLean.LimRand.ExactB

/-!
# Proposition `prop:exact`(a): the first player with `k` outcomes, `n = 3`

For the bet 1, `n = 3` and every `k` not divisible by 3, the loss `n(n-1)(V(n) - V₁(n;k))` is
`(3⌈k/3⌉ - 1)/(3k²)`, that is `T/(3k²)` with `T = k` for `k ≡ 2` and `T = k + 1` for
`k ≡ 1 (mod 3)`.

The proof follows the paper, for every `k` at once.

* `payoff3`: the winnings against the four replies `yy g h` (calling with the cards `(0, g, 1)`,
  betting after a check with `(h, 0, 1)`). Folding with card 1 and calling with card 3 after a check
  and a bet only raise them (`three_k2_payoff`, the terms `3(k - i₁)j₁` and `9h(k - i₃)(k - j₃)`),
  so with `b_c = β_c/k` and `t₂ = τ/k`, `3k²·n(n-1)g(x) ≤ P₀₀ + g D_g + h D_h` for each
  `g, h ∈ {0, 1}`.
* `core`: `-k² - P₀₀ - min(0, D_g) - min(0, D_h) = kβ₂ + max(X, -2X) + k max(2Y, -Y)` with
  `X = 3k²u - k² - kβ₂ - kβ₃` and `Y = 3β₁ - β₃`, and the case analysis modulo 3 of the paper
  shows that this is at least `T` (`four`).
* `xA`: the strategies that attain the bound (`guar_xA`).
-/

namespace LimRand.ExactA

open Kuhn Finset KNGaps.KuhnWorthBets LimRand.Integrality LimRand.ExactB

/-! ## The game with three cards -/

lemma zz3 (x : First ℝ) : zz 3 1 x 1 = x.bet 2 + x.bet 3 ∧ zz 3 1 x 2 = x.bet 3 - 3 * x.bet 1 ∧
    zz 3 1 x 3 = -3 * (x.bet 1 + x.bet 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [zz, hi, lo, Finset.sum_Ioc_succ_top, Finset.sum_Ico_succ_top] <;>
    ring_nf <;> simp

lemma ww3 (x : First ℝ) : ww 3 1 x 1 = x.call 2 + x.call 3 - 2 * (x.fold 2 + x.fold 3) ∧
    ww 3 1 x 2 = x.call 3 - x.call 1 - 2 * x.fold 3 ∧ ww 3 1 x 3 = -(x.call 1 + x.call 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ww, hi, lo, Finset.sum_Ioc_succ_top, Finset.sum_Ico_succ_top]

lemma never3 (x : First ℝ) : payoff 3 1 x never = 2 * (x.bet 1 + x.bet 2 + x.bet 3)
    - 2 * (x.call 1 + x.fold 1) + 2 * (x.call 3 + x.fold 3) := by
  simp [payoff, dealPayoff, showdown, never, Finset.sum_Icc_succ_top]; ring

lemma guar3 (x : First ℝ) :
    guar 3 1 x = payoff 3 1 x never + (Mn 3 1 x 1 + Mn 3 1 x 2 + Mn 3 1 x 3) := by
  simp [guar, Finset.sum_Icc_succ_top]

/-- The reply that folds to a bet with card 1, calls with card 2 with probability `g` and with
card 3; after a check bets with card 1 with probability `h`, checks with card 2 and bets with
card 3. -/
def yy (g h : ℝ) : Second ℝ :=
  ⟨fun d => if d = 2 then g else if d = 3 then 1 else 0,
    fun d => if d = 1 then h else if d = 3 then 1 else 0⟩

lemma yy_isSecond {g h : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1) : IsSecond 3 (yy g h) := by
  intro d _
  simp only [yy]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> linarith

lemma payoff3 (x : First ℝ) (g h : ℝ) : payoff 3 1 x (yy g h) =
    x.bet 1 * (-1 - 3 * g) + x.call 1 * (-3) + x.fold 1 * (-2) + x.bet 2 * (-1) +
    x.call 2 * (h - 1) + x.fold 2 * (-2 * h) + x.bet 3 * (2 + g) + x.call 3 * (2 + h) +
    x.fold 3 * (2 - 2 * h) := by
  rw [payoff_eq_W]
  simp [WB, WK, WF, lo, hi, yy, Finset.sum_Icc_succ_top, Finset.sum_Ioc_succ_top,
    Finset.sum_Ico_succ_top]
  ring

/-! ## The bound for every strategy with `k` outcomes -/

/-- `3k²` times the winnings of the strategy with numerators `i_c` (betting) and `j_c` (calling
after a check and a bet) against `yy g h`. -/
lemma three_k2_payoff {k : ℕ} (hk : 1 ≤ k) (g h : ℝ) {x : First ℝ} {i1 i2 i3 j1 j2 j3 : ℝ}
    (hx : ∀ c (i j : ℝ), (c = 1 ∧ i = i1 ∧ j = j1) ∨ (c = 2 ∧ i = i2 ∧ j = j2) ∨
      (c = 3 ∧ i = i3 ∧ j = j3) → x.bet c = i / k ∧ x.call c = (1 - i / k) * (j / k) ∧
        x.fold c = (1 - i / k) * (1 - j / k)) :
    3 * (k : ℝ) ^ 2 * payoff 3 1 x (yy g h) =
      (3 * k * i1 - 3 * k * i2 - 3 * (k - i2) * j2) + g * (3 * k * (i3 - 3 * i1)) +
        h * (3 * (2 * k * i2 + 3 * (k - i2) * j2 - k ^ 2 - k * i3)) -
        3 * (k - i1) * j1 - 9 * h * (k - i3) * (k - j3) := by
  obtain ⟨a1, a2, a3⟩ := hx 1 i1 j1 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨b1, b2, b3⟩ := hx 2 i2 j2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  obtain ⟨c1, c2, c3⟩ := hx 3 i3 j3 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [payoff3, a1, a2, a3, b1, b2, b3, c1, c2, c3]
  field_simp
  ring

/-- The case analysis of the paper: `kβ₂ + max(X, -2X) + k max(2Y, -Y) ≥ T`. -/
lemma core {k b1 b2 b3 τ X Y : ℤ} (hk : 1 ≤ k) (hk3 : k % 3 = 1 ∨ k % 3 = 2) (hb2 : 0 ≤ b2)
    (hX : X = 2 * k * b2 + 3 * (k - b2) * τ - k ^ 2 - k * b3) (hY : Y = 3 * b1 - b3) :
    (if k % 3 = 2 then k else k + 1) ≤ k * b2 + max X (-2 * X) + k * max (2 * Y) (-Y) := by
  set F := max X (-2 * X) with hF
  set E := max (2 * Y) (-Y) with hE
  have f1 : X ≤ F := le_max_left _ _
  have f2 : -2 * X ≤ F := le_max_right _ _
  have e1 : 2 * Y ≤ E := le_max_left _ _
  have e2 : -Y ≤ E := le_max_right _ _
  have hF0 : 0 ≤ F := by omega
  have hE0 : 0 ≤ E := by omega
  have hkE : 0 ≤ k * E := mul_nonneg (by omega) hE0
  have hT : (if k % 3 = 2 then k else k + 1) ≤ k + 1 := by split_ifs <;> omega
  rcases lt_trichotomy b2 1 with h | rfl | h
  · -- `β₂ = 0`: `X = k x` with `x = 3τ - k - β₃`
    have h0 : b2 = 0 := by omega
    subst h0
    set f := max (3 * τ - k - b3) (-2 * (3 * τ - k - b3)) with hf
    have g1 : 3 * τ - k - b3 ≤ f := le_max_left _ _
    have g2 : -2 * (3 * τ - k - b3) ≤ f := le_max_right _ _
    have hXk : X = k * (3 * τ - k - b3) := by rw [hX]; ring
    have hFk : k * f ≤ F := by
      rcases max_choice (3 * τ - k - b3) (-2 * (3 * τ - k - b3)) with e | e
      · rw [← hf] at e; rw [e, ← hXk]; exact f1
      · rw [← hf] at e; rw [e]; nlinarith
    rcases hk3 with h3 | h3
    · have : 2 ≤ f + E := by omega
      simp only [show ¬ (k % 3 = 2) by omega, ↓reduceIte]
      nlinarith
    · have : 1 ≤ f + E := by omega
      simp only [h3, ↓reduceIte]
      nlinarith
  · -- `β₂ = 1`
    rcases hk3 with h3 | h3
    · simp only [show ¬ (k % 3 = 2) by omega, ↓reduceIte]
      rcases eq_or_ne Y 0 with hY0 | hY0
      · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 1 := ⟨k / 3, by omega⟩
        have hb3 : b3 = 3 * b1 := by omega
        have hZ : X = 1 + 3 * (3 * m * τ - 3 * m ^ 2 - 3 * m * b1 - b1) := by
          rw [hX, hb3]; ring
        generalize 3 * m * τ - 3 * m ^ 2 - 3 * m * b1 - b1 = Z at hZ
        have : 1 ≤ F := by omega
        linarith
      · have : 1 ≤ E := by omega
        nlinarith
    · simp only [h3, ↓reduceIte]
      linarith
  · -- `β₂ ≥ 2`
    nlinarith

/-- For each strategy with `k` outcomes one of the four replies `yy g h` holds `3k²` times the
winnings to at most `-k² - T`. -/
lemma four {k b1 b2 b3 τ : ℤ} (hk : 1 ≤ k) (hk3 : k % 3 = 1 ∨ k % 3 = 2) (hb2 : 0 ≤ b2) :
    ∃ g h : ℤ, (g = 0 ∨ g = 1) ∧ (h = 0 ∨ h = 1) ∧
      (3 * k * b1 - 3 * k * b2 - 3 * (k - b2) * τ) + g * (3 * k * (b3 - 3 * b1)) +
        h * (3 * (2 * k * b2 + 3 * (k - b2) * τ - k ^ 2 - k * b3)) ≤
        -k ^ 2 - (if k % 3 = 2 then k else k + 1) := by
  have hc := core (b1 := b1) (b3 := b3) (τ := τ) hk hk3 hb2 rfl rfl
  set X := 2 * k * b2 + 3 * (k - b2) * τ - k ^ 2 - k * b3 with hX
  set Y := 3 * b1 - b3 with hY
  have hDg : 3 * k * (b3 - 3 * b1) = -(3 * k * Y) := by rw [hY]; ring
  have hP : 3 * k * b1 - 3 * k * b2 - 3 * (k - b2) * τ = -k ^ 2 - (k * b2 + X - k * Y) := by
    rw [hX, hY]; ring
  rw [hDg, hP]
  have hk0 : 0 ≤ k := by omega
  refine ⟨if 0 < Y then 1 else 0, if X < 0 then 1 else 0, by split_ifs <;> simp,
    by split_ifs <;> simp, ?_⟩
  rcases lt_or_ge 0 Y with hy | hy <;> rcases lt_or_ge X 0 with hx | hx <;>
    simp only [hy, hx, ↓reduceIte, not_lt.2, one_mul, zero_mul, add_zero] at hc ⊢
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hc
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hc
    linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)] at hc
    nlinarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hc
    nlinarith

lemma N1_three : (N1 3 : ℝ) = -1 / 3 := by norm_num [N1, kappa1]

/-- The number `T` of the bound: `k` for `k ≡ 2` and `k + 1` for `k ≡ 1 (mod 3)`. -/
def T (k : ℕ) : ℕ := if k % 3 = 2 then k else k + 1

/-- **The bound.** For `n = 3` and `k` not divisible by 3, every strategy with `k` outcomes
guarantees at most `N(3) - T/(3k²)` summed over the deals. -/
theorem guar_le3 {k : ℕ} (hk : 1 ≤ k) (hk3 : k % 3 = 1 ∨ k % 3 = 2) {x : First ℝ}
    (hb : Behav1 3 (grid k) x) : guar 3 1 x ≤ N1 3 - (T k : ℝ) / (3 * k ^ 2) := by
  obtain ⟨_, ⟨i1, hi1, rfl⟩, _, ⟨j1, hj1, rfl⟩, a1, a2, a3⟩ := hb 1 (by simp)
  obtain ⟨_, ⟨i2, hi2, rfl⟩, _, ⟨j2, hj2, rfl⟩, b1, b2, b3⟩ := hb 2 (by simp)
  obtain ⟨_, ⟨i3, hi3, rfl⟩, _, ⟨j3, hj3, rfl⟩, c1, c2, c3⟩ := hb 3 (by simp)
  have hx : ∀ c (i j : ℝ), (c = 1 ∧ i = i1 ∧ j = j1) ∨ (c = 2 ∧ i = i2 ∧ j = j2) ∨
      (c = 3 ∧ i = i3 ∧ j = j3) → x.bet c = i / k ∧ x.call c = (1 - i / k) * (j / k) ∧
        x.fold c = (1 - i / k) * (1 - j / k) := by
    rintro c i j (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨a1, a2, a3⟩
    · exact ⟨b1, b2, b3⟩
    · exact ⟨c1, c2, c3⟩
  obtain ⟨g, h, hg, hh, hgh⟩ := four (k := k) (b1 := i1) (b2 := i2) (b3 := i3) (τ := j2)
    (by exact_mod_cast hk) (by omega) (by positivity)
  have hgR : (0 : ℝ) ≤ g ∧ (g : ℝ) ≤ 1 := by rcases hg with rfl | rfl <;> norm_num
  have hhR : (0 : ℝ) ≤ h ∧ (h : ℝ) ≤ 1 := by rcases hh with rfl | rfl <;> norm_num
  have hle := guar_le (n := 3) (β := (1 : ℝ)) x (yy_isSecond hgR hhR)
  have hid := three_k2_payoff hk (g : ℝ) (h : ℝ) hx
  have hgh' : ((3 * k * i1 - 3 * k * i2 - 3 * (k - i2) * j2 : ℤ) : ℝ) +
      (g : ℝ) * ((3 * k * (i3 - 3 * i1) : ℤ) : ℝ) +
      (h : ℝ) * ((3 * (2 * k * i2 + 3 * (k - i2) * j2 - k ^ 2 - k * i3) : ℤ) : ℝ) ≤
      ((-k ^ 2 - (if (k : ℤ) % 3 = 2 then (k : ℤ) else k + 1) : ℤ) : ℝ) := by
    exact_mod_cast hgh
  have hT : ((-k ^ 2 - (if (k : ℤ) % 3 = 2 then (k : ℤ) else k + 1) : ℤ) : ℝ) =
      -(k : ℝ) ^ 2 - T k := by
    simp only [T]
    split_ifs with h1 h2 h2 <;> push_cast <;> first | (exfalso; omega) | ring
  rw [hT] at hgh'
  push_cast at hgh'
  have n1 : (0 : ℝ) ≤ 3 * ((k : ℝ) - i1) * j1 := by
    have : (i1 : ℝ) ≤ k := by exact_mod_cast hi1
    have : (0 : ℝ) ≤ j1 := by positivity
    have : (0 : ℝ) ≤ (k : ℝ) - i1 := by linarith
    positivity
  have n2 : (0 : ℝ) ≤ 9 * (h : ℝ) * ((k : ℝ) - i3) * ((k : ℝ) - j3) := by
    have : (i3 : ℝ) ≤ k := by exact_mod_cast hi3
    have : (j3 : ℝ) ≤ k := by exact_mod_cast hj3
    have : (0 : ℝ) ≤ (k : ℝ) - i3 := by linarith
    have : (0 : ℝ) ≤ (k : ℝ) - j3 := by linarith
    have := hhR.1
    positivity
  have hk' : (0 : ℝ) < 3 * (k : ℝ) ^ 2 := by positivity
  have key : 3 * (k : ℝ) ^ 2 * guar 3 1 x ≤ -(k : ℝ) ^ 2 - T k := by
    have := mul_le_mul_of_nonneg_left hle hk'.le
    linarith
  rw [N1_three]
  have e : -1 / 3 - (T k : ℝ) / (3 * k ^ 2) = (-(k : ℝ) ^ 2 - T k) / (3 * k ^ 2) := by
    field_simp
  rw [e, le_div_iff₀ hk']
  linarith

/-! ## The strategies that attain the bound -/

/-- The first player bets with card 2 with probability `a/k` and otherwise checks, and after a
check and a bet calls with probability `τ/k`; with card 1 checks and folds; with card 3 checks
and calls. -/
noncomputable def xA (k a τ : ℕ) : First ℝ where
  bet c := if c = 2 then (a : ℝ) / k else 0
  call c := if c = 1 then 0 else if c = 2 then (1 - (a : ℝ) / k) * ((τ : ℝ) / k) else 1
  fold c := if c = 1 then 1 else if c = 2 then (1 - (a : ℝ) / k) * (1 - (τ : ℝ) / k) else 0

lemma behav_xA {k a τ : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) (hτ : τ ≤ k) :
    Behav1 3 (grid k) (xA k a τ) := by
  intro c hc
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h3 : c = 1 ∨ c = 2 ∨ c = 3 := by simp at hc; omega
  rcases h3 with rfl | rfl | rfl
  · exact ⟨0, zero_mem_grid k, 0, zero_mem_grid k, by simp [xA]⟩
  · exact ⟨(a : ℝ) / k, ⟨a, ha, rfl⟩, (τ : ℝ) / k, ⟨τ, hτ, rfl⟩, by simp [xA]⟩
  · exact ⟨0, zero_mem_grid k, 1, one_mem_grid hk, by simp [xA]⟩

/-- The guarantee of `xA`, summed over the deals, when `w(1) ≥ 0`. -/
lemma guar_xA {k a τ : ℕ} (hk : 1 ≤ k) (ha : a ≤ k)
    (hw : 0 ≤ (1 - (a : ℝ) / k) * ((τ : ℝ) / k) + 1 - 2 * ((1 - (a : ℝ) / k) * (1 - (τ : ℝ) / k))) :
    guar 3 1 (xA k a τ) = -((a : ℝ) / k) - (1 - (a : ℝ) / k) * ((τ : ℝ) / k) := by
  obtain ⟨z1, z2, z3⟩ := zz3 (xA k a τ)
  obtain ⟨w1, w2, w3⟩ := ww3 (xA k a τ)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 ≤ (a : ℝ) / k := by positivity
  have hp1 : (a : ℝ) / k ≤ 1 := by rw [div_le_one hk']; exact_mod_cast ha
  have ht0 : 0 ≤ (τ : ℝ) / k := by positivity
  have hq : 0 ≤ (1 - (a : ℝ) / k) * ((τ : ℝ) / k) := mul_nonneg (by linarith) ht0
  rw [guar3, never3]
  simp only [Mn, z1, z2, z3, w1, w2, w3]
  simp only [xA, ite_true, show (1 : ℕ) ≠ 2 by norm_num, show (3 : ℕ) ≠ 2 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 1 by norm_num, ite_false, add_zero, zero_add,
    mul_zero, sub_zero, min_def]
  split_ifs <;> linarith

/-- **The bound is attained.** -/
theorem attained {k : ℕ} (hk : 1 ≤ k) (hk3 : k % 3 = 1 ∨ k % 3 = 2) :
    ∃ x, Behav1 3 (grid k) x ∧ N1 3 - (T k : ℝ) / (3 * k ^ 2) ≤ guar 3 1 x := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [N1_three]
  rcases hk3 with h | h
  · -- `k ≡ 1`: `b₂ = 1/k`, `t₂ = (k - 1)/(3k)`
    have e : (3 * ((k - 1) / 3) : ℕ) = k - 1 := by omega
    have e' : 3 * (((k - 1) / 3 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : ((3 * ((k - 1) / 3) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by rw [e]
      push_cast [Nat.cast_sub hk] at this
      linarith
    have hT : (T k : ℝ) = k + 1 := by simp [T, show k % 3 ≠ 2 by omega]
    refine ⟨xA k 1 ((k - 1) / 3), behav_xA hk hk (by omega), ?_⟩
    have hw : 0 ≤ (1 - ((1 : ℕ) : ℝ) / k) * ((((k - 1) / 3 : ℕ) : ℝ) / k) + 1 -
        2 * ((1 - ((1 : ℕ) : ℝ) / k) * (1 - (((k - 1) / 3 : ℕ) : ℝ) / k)) := by
      have : (1 - ((1 : ℕ) : ℝ) / k) * ((((k - 1) / 3 : ℕ) : ℝ) / k) + 1 -
          2 * ((1 - ((1 : ℕ) : ℝ) / k) * (1 - (((k - 1) / 3 : ℕ) : ℝ) / k)) = 1 / k ^ 2 := by
        field_simp
        linear_combination (k - 1 : ℝ) * e'
      rw [this]; positivity
    rw [guar_xA hk hk hw, hT]
    apply le_of_eq
    field_simp
    linear_combination ((k : ℝ) - 1) * e'
  · -- `k ≡ 2`: `b = 0`, `t₂ = (k + 1)/(3k)`
    have e : (3 * ((k + 1) / 3) : ℕ) = k + 1 := by omega
    have e' : 3 * (((k + 1) / 3 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast e
    have hT : (T k : ℝ) = k := by simp [T, h]
    refine ⟨xA k 0 ((k + 1) / 3), behav_xA hk (by omega) (by omega), ?_⟩
    have hw : 0 ≤ (1 - ((0 : ℕ) : ℝ) / k) * ((((k + 1) / 3 : ℕ) : ℝ) / k) + 1 -
        2 * ((1 - ((0 : ℕ) : ℝ) / k) * (1 - (((k + 1) / 3 : ℕ) : ℝ) / k)) := by
      have : (1 - ((0 : ℕ) : ℝ) / k) * ((((k + 1) / 3 : ℕ) : ℝ) / k) + 1 -
          2 * ((1 - ((0 : ℕ) : ℝ) / k) * (1 - (((k + 1) / 3 : ℕ) : ℝ) / k)) = 1 / k := by
        field_simp
        linear_combination (k : ℝ) * e'
      rw [this]; positivity
    rw [guar_xA hk (by omega) hw, hT]
    apply le_of_eq
    field_simp
    linear_combination (k : ℝ) * e'

/-! ## The proposition -/

/-- **Proposition `prop:exact`(a).** For the bet 1, `n = 3` and every `k` not divisible by 3,
`n(n-1)(V(n) - V₁(n;k)) = (3⌈k/3⌉ - 1)/(3k²)`. -/
theorem prop_exact_a : PropExactA := by
  intro k hk hk3
  have hk3' : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have eT : (3 * (((k + 2) / 3 : ℕ) : ℝ) - 1) = (T k : ℝ) := by
    have e : 3 * ((k + 2) / 3) = T k + 1 := by simp only [T]; split_ifs <;> omega
    have e' : ((3 * ((k + 2) / 3) : ℕ) : ℝ) = ((T k + 1 : ℕ) : ℝ) := by rw [e]
    push_cast at e'
    linarith
  rw [eT]
  have lo : (T k : ℝ) / (3 * k ^ 2) ≤ (3 : ℕ) * ((3 : ℕ) - 1 : ℝ) * (V 3 1 - V1k 3 1 k) :=
    loss_ge (by norm_num) fun x _ hb => guar_le3 hk hk3' hb
  obtain ⟨x, hb, hx⟩ := attained hk hk3'
  have up := loss_le (n := 3) (by norm_num) hb hx
  push_cast at lo up
  exact le_antisymm up lo

end LimRand.ExactA
