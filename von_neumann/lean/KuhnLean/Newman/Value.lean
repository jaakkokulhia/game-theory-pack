import KuhnLean.Newman.Threshold

/-!
# Newman's poker: Theorem 1, the value for every deck size (upper-value form)

`Wn n b m = ∑_{k<n} max{0, 2k - m, max_{1≤s≤b} (s m/(s+2) - s(2k+1))}`; the inner maximum
together with `0` is `(Icc 1 b).fold max 0 (valT m · k)`.  `gamM n m` calls each bet `s` with
her `m/(s+2)` highest cards, the highest of the remaining cards with probability the fractional
part of `m/(s+2)`.  `brValues n b` is the set of the most that the first player can win against
the strategies of the second player, summed over the deals.

* `BR_gamM`: against `gamM n m`, `0 ≤ m ≤ 3n`, the first player wins at most `W_{n,b}(m)`, and
  this is attained.
* `exists_le_BR`: against any strategy he can win at least `W_{n,b}(m)` for some `m ∈ [0, 3n]`.
* `thm1`: the least value of `BR` over the second player's strategies exists, equals the least
  value of `W_{n,b}` on `[0, 3n]`, and is attained by `gamM n m` at every minimiser `m`.
* `Wn_eq_hinge`, `thm1_convex`: `W_{n,b}` is a sum of hinge functions `w · max(e(m - p), 0)` with
  `w ≥ 0`, so it is convex and piecewise linear.
* `best_bet`: the inner maximum is attained at the largest `s ≤ b` with
  `(s+1)(s+2)(2k+1) < 2m`, or at `s = 1` if there is none.
-/

namespace Newman

open Finset

variable {n b : ℕ}

/-- The value term `s m/(s+2) - s(2k+1)` of the bet `s` for a card with `k` higher cards. -/
def valT (m : ℚ) (s k : ℕ) : ℚ := s * m / (s + 2) - s * (2 * k + 1)

/-- `W_{n,b}(m) = ∑_{k<n} max{0, 2k - m, max_{1≤s≤b} (s m/(s+2) - s(2k+1))}`. -/
def Wn (n b : ℕ) (m : ℚ) : ℚ :=
  ∑ k ∈ range n, max (2 * (k : ℚ) - m) ((Icc 1 b).fold max 0 fun s => valT m s k)

/-- `max(0, min(1, x))`. -/
def clampC (x : ℚ) : ℚ := max 0 (min 1 x)

/-- Call the bet `s` with the card `j` with probability `clamp(m/(s+2) - (n - j))`: with the
`⌊m/(s+2)⌋` highest cards, and with the next one with probability the fractional part. -/
def gamM (n : ℕ) (m : ℚ) : ℕ → ℕ → ℚ := fun s j => clampC (m / (s + 2) - (n - j : ℕ))

/-- The most that the first player can win, over the strategies of the second player. -/
def brValues (n b : ℕ) : Set ℚ := {v | ∃ γ, IsStrat2 n b γ ∧ BR n b γ = v}

/-! ### Against `gamM` -/

lemma gamM_strat (m : ℚ) : IsStrat2 n b (gamM n m) := fun s _ j _ => by
  unfold gamM clampC
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma sum_clamp {C : ℚ} (hC : 0 ≤ C) (K : ℕ) :
    ∑ r ∈ range K, clampC (C - r) = min C K := by
  induction K with
  | zero => simp [min_eq_right hC]
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold clampC
    simp only [min_def, max_def]
    split_ifs <;> linarith

lemma sum_rev (F : ℕ → ℚ) : ∑ c ∈ Icc 1 n, F (n - c) = ∑ k ∈ range n, F k := by
  refine sum_nbij' (fun c => n - c) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp at hc ⊢; omega
  · intro k hk; simp at hk ⊢; omega
  · intro c hc; simp at hc; omega
  · intro k hk; simp at hk; omega
  · intro c _; rfl

lemma gHi_gamM {m : ℚ} {s c : ℕ} (hc : c ∈ Icc 1 n) (hC : 0 ≤ m / (s + 2)) :
    gHi n (gamM n m) s c = min (m / (s + 2)) ((n - c : ℕ) : ℚ) := by
  unfold gHi gamM
  rw [← sum_clamp hC]
  refine sum_nbij' (fun j => n - j) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp at hj hc ⊢; omega
  · intro r hr; simp at hr hc ⊢; omega
  · intro j hj; simp at hj; omega
  · intro r hr; simp at hr; omega
  · intro j _; rfl

lemma gLo_gamM {m : ℚ} {s c : ℕ} (hc : c ∈ Icc 1 n) (hC : 0 ≤ m / (s + 2)) :
    gLo n (gamM n m) s c = min (m / (s + 2)) n - min (m / (s + 2)) ((n - c : ℕ) + 1 : ℚ) := by
  unfold gLo gamM
  have hc' := mem_Icc.1 hc
  have e : ∑ j ∈ (Icc 1 n).filter (· < c), clampC (m / (s + 2) - ((n - j : ℕ) : ℚ)) =
      ∑ r ∈ Ico (n - c + 1) n, clampC (m / (s + 2) - r) := by
    refine sum_nbij' (fun j => n - j) (fun r => n - r) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; omega
    · intro r hr; simp at hr ⊢; omega
    · intro j hj; simp at hj; omega
    · intro r hr; simp at hr; omega
    · intro j _; rfl
  rw [e, sum_Ico_eq_sub _ (by omega), sum_clamp hC, sum_clamp hC]
  push_cast; ring

/-- The three cases of Lemma 2, as one identity. -/
lemma three_cases {s K C : ℚ} (hs : 1 ≤ s) (_hK : 0 ≤ K) :
    2 * K + s * (C - min C (K + 1)) - (s + 2) * min C K =
      max (2 * K - (s + 2) * C) (max (-(s * K)) (s * (C - 1 - 2 * K))) := by
  rcases le_total C K with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    have e1 : -(s * K) ≤ 2 * K - (s + 2) * C := by nlinarith
    have e2 : s * (C - 1 - 2 * K) ≤ 2 * K - (s + 2) * C := by nlinarith
    rw [max_eq_left (max_le e1 e2)]; ring
  · rcases le_total C (K + 1) with h' | h'
    · rw [min_eq_left h', min_eq_right h]
      have e1 : 2 * K - (s + 2) * C ≤ -(s * K) := by nlinarith
      have e2 : s * (C - 1 - 2 * K) ≤ -(s * K) := by nlinarith
      rw [max_eq_left e2, max_eq_right e1]; ring
    · rw [min_eq_right h', min_eq_right h]
      have e1 : -(s * K) ≤ s * (C - 1 - 2 * K) := by nlinarith
      have e2 : 2 * K - (s + 2) * C ≤ s * (C - 1 - 2 * K) := by nlinarith
      rw [max_eq_right e1, max_eq_right e2]; ring

/-- Lemma 2 for `gamM`: betting `s` gains `max{2k - m, -sk, s m/(s+2) - s(2k+1)}`. -/
lemma D_gamM {m : ℚ} {s c : ℕ} (hs : 1 ≤ s) (hc : c ∈ Icc 1 n) (hm0 : 0 ≤ m)
    (hm : m ≤ 3 * n) :
    D n (gamM n m) s c =
      max (2 * ((n - c : ℕ) : ℚ) - m) (max (-(s * ((n - c : ℕ) : ℚ))) (valT m s (n - c))) := by
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hs2 : (0 : ℚ) < s + 2 := by linarith
  have hC : 0 ≤ m / (s + 2) := div_nonneg hm0 hs2.le
  have hCn : m / (s + 2) ≤ n := by rw [div_le_iff₀ hs2]; nlinarith
  rw [D_formula _ hs hc, gHi_gamM hc hC, gLo_gamM hc hC, min_eq_left hCn,
    three_cases hs' (Nat.cast_nonneg _), mul_div_cancel₀ _ hs2.ne']
  congr 2
  unfold valT; field_simp; ring

/-- Against `gamM n m`, the largest gain with the card `c`. -/
lemma Mx_gamM (hb : 1 ≤ b) {m : ℚ} {c : ℕ} (hc : c ∈ Icc 1 n) (hm0 : 0 ≤ m) (hm : m ≤ 3 * n) :
    Mx n b (gamM n m) c =
      max (2 * ((n - c : ℕ) : ℚ) - m) ((Icc 1 b).fold max 0 fun s => valT m s (n - c)) := by
  refine le_antisymm (sup'_le _ _ fun o ho => ?_) (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos o with rfl | ho0
    · rw [D_zero]; exact le_max_of_le_right ((le_fold_max _).2 (Or.inl le_rfl))
    · have hs : o ∈ Icc 1 b := by simp at ho ⊢; omega
      rw [D_gamM ho0 hc hm0 hm]
      refine max_le (le_max_left _ _) (max_le ?_ ?_)
      · refine le_max_of_le_right (le_trans ?_ ((le_fold_max _).2 (Or.inl le_rfl)))
        have : (0 : ℚ) ≤ o * ((n - c : ℕ) : ℚ) := by positivity
        linarith
      · exact le_max_of_le_right ((le_fold_max _).2 (Or.inr ⟨o, hs, le_rfl⟩))
  · refine le_trans ?_ (D_le_Mx _ (o := 1) (by simp; omega) c)
    rw [D_gamM le_rfl hc hm0 hm]; exact le_max_left _ _
  · refine (fold_max_le _).2 ⟨Mx_nonneg _ c, fun s hs => le_trans ?_ (D_le_Mx _ (o := s)
      (by simp at hs ⊢; omega) c)⟩
    rw [D_gamM (mem_Icc.1 hs).1 hc hm0 hm]
    exact le_max_of_le_right (le_max_right _ _)

/-- Against `gamM n m`, `0 ≤ m ≤ 3n`, the most that the first player can win is `W_{n,b}(m)`. -/
theorem BR_gamM (hb : 1 ≤ b) {m : ℚ} (hm0 : 0 ≤ m) (hm : m ≤ 3 * n) :
    BR n b (gamM n m) = Wn n b m := by
  unfold BR Wn
  rw [sum_congr rfl fun c hc => Mx_gamM hb hc hm0 hm]
  exact sum_rev (fun k => max (2 * (k : ℚ) - m) ((Icc 1 b).fold max 0 fun s => valT m s k))

/-! ### Against any strategy -/

lemma total_split (γ : ℕ → ℕ → ℚ) (s : ℕ) {c : ℕ} (hc : c ∈ Icc 1 n) :
    ∑ j ∈ Icc 1 n, γ s j = gLo n γ s c + γ s c + gHi n γ s c := by
  unfold gLo gHi
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (· < c)]
  rw [← sum_filter_add_sum_filter_not ((Icc 1 n).filter fun j => ¬ j < c) (c < ·), filter_filter,
    filter_filter]
  have e1 : (Icc 1 n).filter (fun j => ¬ j < c ∧ c < j) = (Icc 1 n).filter (c < ·) := by
    ext j; simp; omega
  have e2 : (Icc 1 n).filter (fun j => ¬ j < c ∧ ¬ c < j) = {c} := by
    ext j; simp at hc ⊢; omega
  rw [e1, e2, sum_singleton]; ring

/-- Against any strategy `γ` the first player can win at least `W_{n,b}(m)`, where
`m = min_s (s+2)C_s ∈ [0, 3n]` and `C_s` is the expected number of cards that call `s`. -/
theorem exists_le_BR (hb : 1 ≤ b) {γ : ℕ → ℕ → ℚ} (hγ : IsStrat2 n b γ) :
    ∃ m ∈ Set.Icc (0 : ℚ) (3 * n), Wn n b m ≤ BR n b γ := by
  set Ct : ℕ → ℚ := fun s => ∑ j ∈ Icc 1 n, γ s j
  have Ct0 : ∀ s ∈ Icc 1 b, 0 ≤ Ct s := fun s hs => sum_nonneg fun j hj => (hγ s hs j hj).1
  have Ctn : ∀ s ∈ Icc 1 b, Ct s ≤ n := fun s hs => by
    calc Ct s ≤ ∑ _j ∈ Icc 1 n, (1 : ℚ) := sum_le_sum fun j hj => (hγ s hs j hj).2
      _ = n := by simp
  obtain ⟨s₀, hs₀, hmin⟩ := exists_min_image (Icc 1 b) (fun s => ((s : ℚ) + 2) * Ct s)
    ⟨1, by simp; omega⟩
  set m := ((s₀ : ℚ) + 2) * Ct s₀
  have h1 : (1 : ℕ) ∈ Icc 1 b := by simp; omega
  refine ⟨m, ⟨by have := Ct0 s₀ hs₀; positivity, ?_⟩, ?_⟩
  · have := hmin 1 h1; have := Ctn 1 h1; push_cast at *; linarith
  unfold BR Wn
  rw [← sum_rev (fun k => max (2 * (k : ℚ) - m) ((Icc 1 b).fold max 0 fun s => valT m s k))]
  refine sum_le_sum fun c hc => ?_
  have hc' := mem_Icc.1 hc
  set K : ℚ := ((n - c : ℕ) : ℚ)
  -- the bounds on `γ⁺`, `γ(c)` and `γ⁻` for each bet
  have bounds : ∀ s ∈ Icc 1 b, 0 ≤ gLo n γ s c ∧ 0 ≤ γ s c ∧ γ s c ≤ 1 ∧ gHi n γ s c ≤ K := by
    intro s hs
    refine ⟨sum_nonneg fun j hj => (hγ s hs j (mem_filter.1 hj).1).1, (hγ s hs c hc).1,
      (hγ s hs c hc).2, ?_⟩
    unfold gHi
    calc ∑ j ∈ (Icc 1 n).filter (c < ·), γ s j ≤ ∑ j ∈ (Icc 1 n).filter (c < ·), (1 : ℚ) :=
          sum_le_sum fun j hj => (hγ s hs j (mem_filter.1 hj).1).2
      _ = K := by rw [sum_const, card_hi hc]; simp [K]
  refine max_le ?_ ((fold_max_le _).2 ⟨Mx_nonneg _ c, fun s hs => ?_⟩)
  · refine le_trans ?_ (D_le_Mx _ (o := s₀) (by simp at hs₀ ⊢; omega) c)
    obtain ⟨b1, b2, -, -⟩ := bounds s₀ hs₀
    have hs1 : (1 : ℚ) ≤ s₀ := by exact_mod_cast (mem_Icc.1 hs₀).1
    rw [D_formula _ (mem_Icc.1 hs₀).1 hc]
    have := total_split γ s₀ hc
    simp only [m, Ct] at this ⊢
    nlinarith
  · refine le_trans ?_ (D_le_Mx _ (o := s) (by simp at hs ⊢; omega) c)
    obtain ⟨-, -, b3, b4⟩ := bounds s hs
    have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast (mem_Icc.1 hs).1
    have hs2 : (0 : ℚ) < s + 2 := by linarith
    rw [D_formula _ (mem_Icc.1 hs).1 hc]
    have ht := total_split γ s hc
    have hm : m ≤ ((s : ℚ) + 2) * Ct s := hmin s hs
    have hdiv : (s : ℚ) * m / (s + 2) ≤ s * Ct s := by
      rw [div_le_iff₀ hs2]; nlinarith
    unfold valT
    simp only [Ct] at ht hdiv
    have hK : (K : ℚ) = ((n - c : ℕ) : ℚ) := rfl
    nlinarith

/-! ### Hinge functions: convexity and the existence of a minimiser -/

lemma hinge_affine {a a' C p s : ℚ} (haC : a ≤ C) (hCa : C ≤ a') (hp : p ≤ a ∨ a' ≤ p) :
    (a' - a) * max (s * (C - p)) 0 =
      (a' - C) * max (s * (a - p)) 0 + (C - a) * max (s * (a' - p)) 0 := by
  rcases le_total 0 s with hs | hs <;> rcases hp with hp | hp
  · rw [max_eq_left (mul_nonneg hs (by linarith)), max_eq_left (mul_nonneg hs (by linarith)),
      max_eq_left (mul_nonneg hs (by linarith))]; ring
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))]; ring
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)),
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs (by linarith))]; ring
  · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith)),
      max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith)),
      max_eq_left (mul_nonneg_of_nonpos_of_nonpos hs (by linarith))]; ring

/-- A finite sum of hinge functions attains its least value on `[lo, hi]`, at `lo`, at `hi` or at
one of the hinges. -/
theorem exists_min_hinge {ι : Type*} (S : Finset ι) (w e p : ι → ℚ) {lo hi : ℚ} (h : lo ≤ hi) :
    ∃ x₀ ∈ Set.Icc lo hi, ∀ x ∈ Set.Icc lo hi,
      ∑ i ∈ S, w i * max (e i * (x₀ - p i)) 0 ≤ ∑ i ∈ S, w i * max (e i * (x - p i)) 0 := by
  classical
  set f : ℚ → ℚ := fun x => ∑ i ∈ S, w i * max (e i * (x - p i)) 0 with hf
  let P : Finset ℚ := insert lo (insert hi ((S.image p).filter (fun q => lo ≤ q ∧ q ≤ hi)))
  have hP : ∀ q ∈ P, lo ≤ q ∧ q ≤ hi := by
    intro q hq
    simp only [P, mem_insert, mem_filter] at hq
    rcases hq with rfl | rfl | ⟨-, hq⟩
    · exact ⟨le_rfl, h⟩
    · exact ⟨h, le_rfl⟩
    · exact hq
  have memlo : lo ∈ P := mem_insert_self _ _
  have memhi : hi ∈ P := mem_insert_of_mem (mem_insert_self _ _)
  have memp : ∀ i ∈ S, lo ≤ p i → p i ≤ hi → p i ∈ P := fun i hi' h1 h2 =>
    mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨mem_image_of_mem p hi', h1, h2⟩))
  obtain ⟨x₀, hx₀, hmin⟩ := P.exists_min_image f ⟨lo, memlo⟩
  refine ⟨x₀, hP x₀ hx₀, fun x ⟨hx0, hx1⟩ => ?_⟩
  show f x₀ ≤ f x
  have hA : (P.filter (· ≤ x)).Nonempty := ⟨lo, mem_filter.2 ⟨memlo, hx0⟩⟩
  have hB : (P.filter (x ≤ ·)).Nonempty := ⟨hi, mem_filter.2 ⟨memhi, hx1⟩⟩
  obtain ⟨a, haP, hax, hamax⟩ : ∃ a ∈ P, a ≤ x ∧ ∀ q ∈ P, q ≤ x → q ≤ a :=
    ⟨_, (mem_filter.1 (max'_mem _ hA)).1, (mem_filter.1 (max'_mem _ hA)).2,
      fun q hq hqx => le_max' _ q (mem_filter.2 ⟨hq, hqx⟩)⟩
  obtain ⟨a', haP', hax', hamin⟩ : ∃ a' ∈ P, x ≤ a' ∧ ∀ q ∈ P, x ≤ q → a' ≤ q :=
    ⟨_, (mem_filter.1 (min'_mem _ hB)).1, (mem_filter.1 (min'_mem _ hB)).2,
      fun q hq hqx => min'_le _ q (mem_filter.2 ⟨hq, hqx⟩)⟩
  have ha : a ∈ P ∧ a ≤ x := ⟨haP, hax⟩
  have ha' : a' ∈ P ∧ x ≤ a' := ⟨haP', hax'⟩
  have hroot : ∀ i ∈ S, p i ≤ a ∨ a' ≤ p i := by
    intro i hi'
    by_cases h1 : lo ≤ p i
    · by_cases h2 : p i ≤ hi
      · rcases le_total (p i) x with h3 | h3
        · exact Or.inl (hamax _ (memp i hi' h1 h2) h3)
        · exact Or.inr (hamin _ (memp i hi' h1 h2) h3)
      · exact Or.inr (by linarith [(hP a' ha'.1).2])
    · exact Or.inl (by linarith [(hP a ha.1).1])
  have aff : (a' - a) * f x = (a' - x) * f a + (x - a) * f a' := by
    simp only [hf, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi' => ?_
    have := hinge_affine (s := e i) ha.2 ha'.2 (hroot i hi')
    linear_combination w i * this
  have m1 := hmin a ha.1
  have m2 := hmin a' ha'.1
  rcases eq_or_lt_of_le (ha.2.trans ha'.2) with h4 | h4
  · have : x = a := le_antisymm (by rw [h4]; exact ha'.2) ha.2
    rw [this]; exact m1
  · nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 ha'.2),
      mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 ha.2)]

/-- A finite sum of hinge functions with non-negative weights is convex. -/
theorem convexOn_hinge {ι : Type*} (S : Finset ι) (w e p : ι → ℚ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ConvexOn ℚ Set.univ (fun x => ∑ i ∈ S, w i * max (e i * (x - p i)) 0) := by
  refine ⟨convex_univ, fun x _ y _ a a' ha ha' haa => ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have e1 : e i * (a * x + a' * y - p i) = a * (e i * (x - p i)) + a' * (e i * (y - p i)) := by
    linear_combination (e i * p i) * haa
  have key : max (e i * (a * x + a' * y - p i)) 0 ≤
      a * max (e i * (x - p i)) 0 + a' * max (e i * (y - p i)) 0 := by
    refine max_le ?_ (by positivity)
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (e i * (x - p i)) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (e i * (y - p i)) 0) ha']
  nlinarith [mul_le_mul_of_nonneg_left key (hw i hi)]

/-! ### `W_{n,b}` as a sum of hinge functions -/

/-- The hinges of the value terms: `q_1 = 3` and `q_s = (s+1)(s+2)/2` for `s ≥ 2`. -/
def qH (s : ℕ) : ℚ := if s = 1 then 3 else ((s : ℚ) + 1) * ((s : ℚ) + 2) / 2

/-- The slope increments: `c_1 = 1/3` and `c_s = 2/((s+1)(s+2))` for `s ≥ 2`. -/
def cH (s : ℕ) : ℚ := if s = 1 then 1 / 3 else 2 / (((s : ℚ) + 1) * ((s : ℚ) + 2))

lemma cH_pos (s : ℕ) : 0 < cH s := by unfold cH; split_ifs <;> positivity

lemma qH_ge_three {s : ℕ} (hs : 1 ≤ s) : 3 ≤ qH s := by
  unfold qH
  split_ifs with h
  · exact le_rfl
  · have : (2 : ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    rw [le_div_iff₀ two_pos]; nlinarith

lemma qH_succ {s : ℕ} : qH (s + 1) = ((s : ℚ) + 2) * ((s : ℚ) + 3) / 2 := by
  unfold qH
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · norm_num
  · rw [ite_F (by omega)]; push_cast; ring

lemma qH_le_succ {s : ℕ} (hs : 1 ≤ s) : qH s ≤ qH (s + 1) := by
  rw [qH_succ]
  unfold qH
  split_ifs with h
  · subst h; norm_num
  · have : (0 : ℚ) ≤ s := Nat.cast_nonneg s
    apply div_le_div_of_nonneg_right _ zero_le_two; nlinarith

lemma valT_one (m : ℚ) (k : ℕ) : valT m 1 k = cH 1 * (m - (2 * k + 1) * qH 1) := by
  unfold valT cH qH; simp; ring

lemma valT_succ {s : ℕ} (hs : 1 ≤ s) (m : ℚ) (k : ℕ) :
    valT m (s + 1) k = valT m s k + cH (s + 1) * (m - (2 * k + 1) * qH (s + 1)) := by
  unfold valT cH qH
  rw [ite_F (by omega), ite_F (by omega)]
  push_cast
  field_simp
  ring

lemma Icc_succ (b : ℕ) : Icc 1 (b + 1) = insert (b + 1) (Icc 1 b) := by
  ext s; simp; omega

/-- The inner maximum, with `0`, is a sum of hinges; for `m` beyond the last hinge it is the value
term of the bet `b`. -/
lemma fold_hinge (m : ℚ) (k : ℕ) : ∀ b : ℕ,
    (Icc 1 b).fold max 0 (fun s => valT m s k) =
        ∑ s ∈ Icc 1 b, cH s * max (m - (2 * k + 1) * qH s) 0 ∧
      (1 ≤ b → (2 * k + 1) * qH b ≤ m → (Icc 1 b).fold max 0 (fun s => valT m s k) = valT m b k)
  | 0 => by simp
  | b + 1 => by
    obtain ⟨ih1, ih2⟩ := fold_hinge m k b
    have hnot : b + 1 ∉ Icc 1 b := by simp
    rw [Icc_succ, fold_insert hnot, sum_insert hnot, ih1]
    have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
    have hc := cH_pos (b + 1)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have e0 : ∑ s ∈ Icc 1 0, cH s * max (m - (2 * k + 1) * qH s) 0 = 0 := by simp
      have hc1 : 0 < cH 1 := cH_pos 1
      simp only [zero_add, e0, add_zero]
      rw [valT_one, mul_max_of_nonneg _ _ hc1.le, mul_zero]
      exact ⟨rfl, fun _ h => max_eq_left (mul_nonneg hc1.le (by linarith))⟩
    · rw [valT_succ hb]
      have hle : valT m b k ≤ ∑ s ∈ Icc 1 b, cH s * max (m - (2 * k + 1) * qH s) 0 := by
        rw [← ih1]; exact (le_fold_max _).2 (Or.inr ⟨b, by simp; omega, le_rfl⟩)
      have hq := mul_le_mul_of_nonneg_left (qH_le_succ hb) hk
      rcases le_total m ((2 * k + 1) * qH (b + 1)) with h | h
      · have hneg : cH (b + 1) * (m - (2 * k + 1) * qH (b + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
        rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, zero_add]
        exact ⟨rfl, fun _ h' => by
          have := ih2 hb (by linarith)
          rw [ih1] at this; rw [this]; nlinarith⟩
      · have e := ih2 hb (by linarith)
        rw [ih1] at e
        have hpos : 0 ≤ cH (b + 1) * (m - (2 * k + 1) * qH (b + 1)) :=
          mul_nonneg hc.le (by linarith)
        rw [e, max_eq_left (by linarith), max_eq_left (by linarith)]
        exact ⟨by ring, fun _ _ => rfl⟩

/-- `W_{n,b}(m) = ∑_k ((2k - m)⁺ + ∑_s c_s (m - (2k+1)q_s)⁺)`. -/
lemma Wn_eq_sum_hinge (n b : ℕ) (m : ℚ) :
    Wn n b m = ∑ k ∈ range n, (max (2 * (k : ℚ) - m) 0 +
      ∑ s ∈ Icc 1 b, cH s * max (m - (2 * k + 1) * qH s) 0) := by
  unfold Wn
  refine sum_congr rfl fun k _ => ?_
  rw [(fold_hinge m k b).1]
  have hR : 0 ≤ ∑ s ∈ Icc 1 b, cH s * max (m - (2 * k + 1) * qH s) 0 :=
    sum_nonneg fun s _ => mul_nonneg (cH_pos s).le (le_max_right _ _)
  rcases le_total (2 * (k : ℚ) - m) 0 with h | h
  · rw [max_eq_right (h.trans hR), max_eq_right h, zero_add]
  · have hz : ∑ s ∈ Icc 1 b, cH s * max (m - (2 * k + 1) * qH s) 0 = 0 := by
      refine sum_eq_zero fun s hs => ?_
      have := qH_ge_three (mem_Icc.1 hs).1
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      rw [max_eq_right (by nlinarith), mul_zero]
    rw [hz, max_eq_left h, add_zero]

/-- The weights, slopes and hinges of `W_{n,b}`, indexed by `(k, s)`, with `s = 0` the bluff. -/
def hw (x : ℕ × ℕ) : ℚ := if x.2 = 0 then 1 else cH x.2
/-- The slopes of the hinges. -/
def he (x : ℕ × ℕ) : ℚ := if x.2 = 0 then -1 else 1
/-- The hinges. -/
def hp (x : ℕ × ℕ) : ℚ := if x.2 = 0 then 2 * x.1 else (2 * x.1 + 1) * qH x.2

/-- **`W_{n,b}` is piecewise linear**: a sum of hinge functions `w · max(e(m - p), 0)`, `w ≥ 0`. -/
theorem Wn_eq_hinge (n b : ℕ) (m : ℚ) :
    Wn n b m = ∑ x ∈ range n ×ˢ range (b + 1), hw x * max (he x * (m - hp x)) 0 := by
  rw [Wn_eq_sum_hinge, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [range_insert, sum_insert (by simp)]
  have e0 : hw (k, 0) * max (he (k, 0) * (m - hp (k, 0))) 0 = max (2 * (k : ℚ) - m) 0 := by
    simp only [hw, he, hp, ite_true, one_mul]; congr 1; ring
  rw [e0]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hs0 : s ≠ 0 := by simp at hs; omega
  simp only [hw, he, hp, hs0, ite_false, one_mul]

lemma hw_nonneg (x : ℕ × ℕ) : 0 ≤ hw x := by
  unfold hw; split_ifs
  · exact zero_le_one
  · exact (cH_pos _).le

/-- **Theorem 1**: `W_{n,b}` is convex. -/
theorem thm1_convex (n b : ℕ) : ConvexOn ℚ Set.univ (Wn n b) := by
  have h := convexOn_hinge (range n ×ˢ range (b + 1)) hw he hp (fun x _ => hw_nonneg x)
  convert h using 1
  funext m; exact Wn_eq_hinge n b m

lemma exists_min_Wn (n b : ℕ) :
    ∃ m₀ ∈ Set.Icc (0 : ℚ) (3 * n), IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m₀) := by
  obtain ⟨m₀, hm₀, hmin⟩ := exists_min_hinge (range n ×ˢ range (b + 1)) hw he hp
    (lo := 0) (hi := 3 * n) (by positivity)
  refine ⟨m₀, hm₀, ⟨m₀, hm₀, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  rw [Wn_eq_hinge, Wn_eq_hinge]
  exact hmin m hm

/-! ### Theorem 1 -/

/-- The least value of `BR` over the second player's strategies is the least value of `W_{n,b}`
on `[0, 3n]`. -/
theorem isLeast_brValues_iff (hb : 1 ≤ b) (v : ℚ) :
    IsLeast (brValues n b) v ↔ IsLeast (Wn n b '' Set.Icc 0 (3 * n)) v := by
  constructor
  · rintro ⟨⟨γ, hγ, rfl⟩, hlow⟩
    have up : ∀ m ∈ Set.Icc (0 : ℚ) (3 * n), BR n b γ ≤ Wn n b m := fun m hm => by
      rw [← BR_gamM hb hm.1 hm.2]; exact hlow ⟨_, gamM_strat m, rfl⟩
    obtain ⟨m, hm, hle⟩ := exists_le_BR hb hγ
    refine ⟨⟨m, hm, le_antisymm hle (up m hm)⟩, ?_⟩
    rintro _ ⟨m', hm', rfl⟩; exact up m' hm'
  · rintro ⟨⟨m, hm, rfl⟩, hlow⟩
    refine ⟨⟨gamM n m, gamM_strat m, BR_gamM hb hm.1 hm.2⟩, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨m', hm', hle⟩ := exists_le_BR hb hγ
    exact (hlow ⟨m', hm', rfl⟩).trans hle

/-- **Theorem 1** (upper-value form): the least amount to which the second player can hold the
first, summed over the deals, exists and is the least value of `W_{n,b}` on `[0, 3n]`; at every
minimiser `m`, the strategy `gamM n m` attains it. -/
theorem thm1 (hb : 1 ≤ b) :
    ∃ m₀ ∈ Set.Icc (0 : ℚ) (3 * n), IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m₀) ∧
      IsLeast (brValues n b) (Wn n b m₀) ∧
      ∀ m ∈ Set.Icc (0 : ℚ) (3 * n), IsLeast (Wn n b '' Set.Icc 0 (3 * n)) (Wn n b m) →
        IsStrat2 n b (gamM n m) ∧ IsLeast (brValues n b) (BR n b (gamM n m)) := by
  obtain ⟨m₀, hm₀, hmin⟩ := exists_min_Wn n b
  refine ⟨m₀, hm₀, hmin, (isLeast_brValues_iff hb _).2 hmin, fun m hm hl => ⟨gamM_strat m, ?_⟩⟩
  rw [BR_gamM hb hm.1 hm.2]
  exact (isLeast_brValues_iff hb _).2 hl

/-! ### The best bet -/

lemma chain_le (f : ℕ → ℚ) {a c : ℕ} (hac : a ≤ c) (h : ∀ t, a ≤ t → t < c → f t ≤ f (t + 1)) :
    f a ≤ f c := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc ih => exact (ih fun t h1 h2 => h t h1 (by omega)).trans (h c hc (by omega))

/-- The condition `(s+1)(s+2)(2k+1) < 2m` of the best bet. -/
def BetCond (m : ℚ) (s k : ℕ) : Prop := ((s : ℚ) + 1) * ((s : ℚ) + 2) * (2 * k + 1) < 2 * m

lemma betCond_succ_iff (m : ℚ) (s k : ℕ) :
    BetCond m (s + 1) k ↔ (2 * (k : ℚ) + 1) * qH (s + 1) < m := by
  rw [BetCond, qH_succ]; push_cast
  constructor <;> intro h <;> nlinarith

lemma betCond_anti {m : ℚ} {s s' k : ℕ} (h : BetCond m s' k) (hss : s ≤ s') : BetCond m s k := by
  unfold BetCond at *
  have : (s : ℚ) ≤ s' := by exact_mod_cast hss
  have hk : (0 : ℚ) ≤ 2 * k + 1 := by positivity
  have h0 : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have : ((s : ℚ) + 1) * ((s : ℚ) + 2) ≤ ((s' : ℚ) + 1) * ((s' : ℚ) + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hk]

/-- **Theorem 1**, the best bet: in the inner maximum, the best bet is the largest `s ≤ b` with
`(s+1)(s+2)(2k+1) < 2m`, or `s = 1` if there is none. -/
theorem best_bet {m : ℚ} {k s₀ : ℕ} (hs₀ : s₀ ∈ Icc 1 b)
    (hbest : (BetCond m s₀ k ∧ ∀ s ∈ Icc 1 b, BetCond m s k → s ≤ s₀) ∨
      (s₀ = 1 ∧ ∀ s ∈ Icc 1 b, ¬ BetCond m s k)) :
    ∀ s ∈ Icc 1 b, valT m s k ≤ valT m s₀ k := by
  have up : ∀ t, 1 ≤ t → BetCond m (t + 1) k → valT m t k ≤ valT m (t + 1) k := by
    intro t ht hc
    rw [betCond_succ_iff] at hc
    rw [valT_succ ht]
    nlinarith [cH_pos (t + 1)]
  have down : ∀ t, 1 ≤ t → ¬ BetCond m (t + 1) k → valT m (t + 1) k ≤ valT m t k := by
    intro t ht hn
    rw [betCond_succ_iff, not_lt] at hn
    rw [valT_succ ht]
    nlinarith [cH_pos (t + 1)]
  intro s hs
  have hs1 := (mem_Icc.1 hs).1
  have hs01 := (mem_Icc.1 hs₀).1
  rcases le_total s s₀ with h | h
  · -- going up to `s₀`, every step satisfies the condition
    rcases hbest with ⟨hc, -⟩ | ⟨rfl, -⟩
    · exact chain_le (fun t => valT m t k) h fun t h1 h2 =>
        up t (by omega) (betCond_anti hc (by omega))
    · have : s = 1 := by omega
      rw [this]
  · -- going down from `s`, no step satisfies the condition
    have hnot : ∀ t, s₀ ≤ t → t < s → ¬ BetCond m (t + 1) k := by
      intro t h1 h2 hc
      rcases hbest with ⟨-, hmax⟩ | ⟨-, hnone⟩
      · have := hmax (t + 1) (by simp at hs ⊢; omega) hc; omega
      · exact hnone (t + 1) (by simp at hs ⊢; omega) hc
    have := chain_le (fun t => -valT m t k) h (fun t h1 h2 => by
      have := down t (by omega) (hnot t h1 h2)
      show -valT m t k ≤ -valT m (t + 1) k
      linarith)
    exact neg_le_neg_iff.1 this

end Newman
