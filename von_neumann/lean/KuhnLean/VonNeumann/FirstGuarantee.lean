import KuhnLean.VonNeumann.Value

/-!
# The first player's best guarantee without randomisation (Lemmas 8, 9 and Theorem 6)

`callTop n K` calls with the `K` highest cards.  `guarantee n b β` is the least of the payoffs
of `β` against these replies; for a pure `β` it is the least payoff against every strategy of
the second player (Lemma 1(c)).  `V1 n b = n(n-1)V₁(n)` is the most that the first player can
guarantee with a pure strategy.  All amounts are summed over the deals.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The reply that calls with the `K` highest cards `n-K+1, …, n` (the two-block shape with no
low block). -/
def callTop (n k : ℕ) : ℕ → K := block n 0 k

/-- The least, over `0 ≤ K ≤ n`, of what `β` wins against the reply that calls with the `K`
highest cards, summed over the deals. -/
def guarantee (n : ℕ) (b : K) (β : ℕ → K) : K :=
  (range (n + 1)).inf' (by simp) fun k => payoff n b β (callTop n k)

/-- The pure strategy that bets with the cards in `S`. -/
def pureOf (S : Finset ℕ) : ℕ → K := fun c => if c ∈ S then 1 else 0

/-- `n(n-1)V₁(n)`: the most that the first player can guarantee with a pure strategy. -/
def V1 (n : ℕ) (b : K) : K :=
  (Icc 1 n).powerset.sup' ⟨∅, empty_mem_powerset _⟩ fun S => guarantee n b (pureOf S)

/-- `min_{0 ≤ u ≤ T} (A u² - B u)` over whole numbers `u`. -/
def minQuad (A B : K) (T : ℕ) : K :=
  (range (T + 1)).inf' (by simp) fun u => A * (u : K) ^ 2 - B * u

/-- The guarantee of the two-block strategy `(p, t)` by Lemma 9, `σ = bt - (b+2)p`. -/
def blockGuarantee (n : ℕ) (b : K) (p t : ℕ) : K :=
  let σ : K := b * t - (b + 2) * p
  if 0 ≤ σ then
    p * (2 * n - 1 - p) - (b + 2) * p * t + minQuad (b + 1) (σ + 1) t
  else
    p * (2 * n - 1 - p) - b * t ^ 2 + σ * (n - p) + minQuad (b + 1) (-(σ + 1)) p

/-! ### Lemma 1(c): a best reply calls with the highest cards -/

section bestReply

variable {n : ℕ} {b : K}

lemma callTop_isPure (k : ℕ) : IsPure n (callTop (K := K) n k) := block_isPure

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma callTop_card {k d : ℕ} (hd : 1 ≤ d) :
    callTop (K := K) n k d = if n - k < d then 1 else 0 := by
  unfold callTop block
  by_cases h : n - k < d
  · rw [ite_eq_left (Or.inr h), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

lemma pureOf_isPure (S : Finset ℕ) : IsPure n (pureOf (K := K) S) := by
  intro c _; unfold pureOf; split_ifs <;> simp

/-- An upward-closed set of cards consists of the `|T|` highest cards. -/
lemma mem_iff_of_upward {T : Finset ℕ} (hT : T ⊆ Icc 1 n)
    (hup : ∀ d ∈ T, ∀ e ∈ Icc 1 n, d ≤ e → e ∈ T) :
    ∀ d ∈ Icc 1 n, d ∈ T ↔ n - T.card < d := by
  intro d hd
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h; have := (mem_Icc.1 hd).2; simp only [card_empty]; simp; omega
  · set m := T.min' hne
    have hm : m ∈ T := min'_mem T hne
    have hm1 := mem_Icc.1 (hT hm)
    have hTeq : T = Icc m n := by
      ext x; constructor
      · intro hx; exact mem_Icc.2 ⟨min'_le T x hx, (mem_Icc.1 (hT hx)).2⟩
      · intro hx; rw [mem_Icc] at hx
        exact hup m hm x (mem_Icc.2 ⟨by omega, hx.2⟩) hx.1
    rw [hTeq, Nat.card_Icc, mem_Icc]
    have := mem_Icc.1 hd
    omega

/-- **Lemma 1(c)**: against a pure strategy of the first player, `z` does not increase, so the
second player has a best reply (against all her mixed strategies) that calls with her `K`
highest cards for some `K ≤ n`. -/
theorem exists_callTop_le (hb : 0 < b) {β : ℕ → K} (hβ : IsPure n β) :
    ∃ k ≤ n, ∀ γ, IsStrategy n γ → payoff n b β (callTop n k) ≤ payoff n b β γ := by
  set T := (Icc 1 n).filter (fun d => callGain n b β d < 0) with hTdef
  have hTsub : T ⊆ Icc 1 n := filter_subset _ _
  have hup : ∀ d ∈ T, ∀ e ∈ Icc 1 n, d ≤ e → e ∈ T := by
    intro d hd e he hde
    rw [hTdef, mem_filter] at hd ⊢
    refine ⟨he, lt_of_le_of_lt ?_ hd.2⟩
    exact callGain_anti hb hβ (mem_Icc.1 hd.1).1 hde (mem_Icc.1 he).2
  have key := mem_iff_of_upward hTsub hup
  refine ⟨T.card, (card_le_card hTsub).trans (by simp), fun γ hγ => ?_⟩
  rw [payoff_eq_callGain, payoff_eq_callGain]
  refine add_le_add_right (sum_le_sum fun d hd => ?_) _
  obtain ⟨g0, g1⟩ := hγ d hd
  rw [callTop_card (mem_Icc.1 hd).1]
  by_cases hz : callGain n b β d < 0
  · have : d ∈ T := by rw [hTdef, mem_filter]; exact ⟨hd, hz⟩
    rw [ite_eq_left ((key d hd).1 this)]; nlinarith
  · have : d ∉ T := by rw [hTdef, mem_filter]; tauto
    rw [ite_eq_right (fun h => this ((key d hd).2 h))]; push Not at hz; nlinarith

/-- The payoffs of `β` against the strategies of the second player. -/
def payoffs (n : ℕ) (b : K) (β : ℕ → K) : Set K := {v | ∃ γ, IsStrategy n γ ∧ payoff n b β γ = v}

/-- For a pure `β`, `guarantee n b β` is the least payoff of `β` against every (mixed) strategy
of the second player: what `β` guarantees. -/
theorem isLeast_guarantee (hb : 0 < b) {β : ℕ → K} (hβ : IsPure n β) :
    IsLeast (payoffs n b β) (guarantee n b β) := by
  constructor
  · obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (s := range (n + 1)) (by simp)
      (fun k => payoff n b β (callTop n k))
    exact ⟨callTop n k, (callTop_isPure k).isStrategy, by rw [guarantee, hk]⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨k, hk, h⟩ := exists_callTop_le hb hβ
    exact (inf'_le _ (mem_range.2 (by omega))).trans (h γ hγ)

omit [IsStrictOrderedRing K] in
lemma guarantee_congr {β β' : ℕ → K} (h : ∀ c ∈ Icc 1 n, β c = β' c) :
    guarantee n b β = guarantee n b β' := by
  unfold guarantee; congr 1; ext k; exact payoff_congr_left h

lemma guarantee_le_V1 {β : ℕ → K} (hβ : IsPure n β) : guarantee n b β ≤ V1 n b := by
  rw [guarantee_congr (β' := pureOf ((Icc 1 n).filter fun c => β c = 1)) fun c hc => by
    unfold pureOf
    rcases hβ c hc with h | h <;> simp [h, hc]]
  exact le_sup' (fun S => guarantee n b (pureOf S)) (mem_powerset.2 (filter_subset _ _))

/-- **`V₁`**: `V1 n b = n(n-1)V₁(n)` is the greatest value that a pure strategy of the first
player guarantees against every strategy of the second player. -/
theorem isGreatest_V1 (hb : 0 < b) :
    IsGreatest {v | ∃ β, IsPure n β ∧ IsLeast (payoffs n b β) v} (V1 n b) := by
  constructor
  · obtain ⟨S, -, hS⟩ := exists_mem_eq_sup' (s := (Icc 1 n).powerset) ⟨∅, empty_mem_powerset _⟩
      (fun S => guarantee n b (pureOf (K := K) S))
    exact ⟨pureOf S, pureOf_isPure S, by rw [V1, hS]; exact isLeast_guarantee hb (pureOf_isPure S)⟩
  · rintro _ ⟨β, hβ, hv⟩
    rw [hv.unique (isLeast_guarantee hb hβ)]
    exact guarantee_le_V1 hβ

end bestReply

/-! ### `Δ` against the reply that calls with the `K` highest cards -/

section rho

variable {n : ℕ} {b : K}

/-- `ρ(u) = 2u` for `u ≥ 0` and `ρ(u) = -b(2u+1)` for `u ≤ -1`. -/
def rho (b : K) (u : ℤ) : K := if 0 ≤ u then 2 * u else -(b * (2 * u + 1))

lemma lo_block_high {p t : ℕ} (hpt : p + t ≤ n) {d : ℕ} (hd : n - t + 1 ≤ d) :
    lo (block (K := K) n p t) d = p + ((d : K) - 1 - ((n - t : ℕ) : K)) := by
  have e := lo_sub (f := block (K := K) n p t) (a := n - t + 1) (c := d) (by omega) hd
  rw [sum_Ico_const (k := 1) (fun x hx => by
    simp only [mem_Ico] at hx; unfold block; rw [ite_eq_left (Or.inr (by omega))]) hd,
    lo_block_mid (by omega) le_rfl] at e
  push_cast at e; linarith

/-- `Δ_K(c) = -bK + ρ(n - c - K)` against the reply that calls with the `K` highest cards. -/
lemma betGain_callTop {k c : ℕ} (hk : k ≤ n) (hc : c ∈ Icc 1 n) :
    betGain n b (callTop n k) c = rho b ((n : ℤ) - c - k) - b * k := by
  rw [mem_Icc] at hc
  unfold betGain callTop rho
  by_cases h : c ≤ n - k
  · rw [lo_block_mid (by omega) (by omega), hi_block_mid (by omega) (by omega) h,
      ite_eq_left (by omega)]
    push_cast; ring
  · rw [lo_block_high (by omega) (by omega), hi_block_high (by omega) hc.2,
      ite_eq_right (by omega), Nat.cast_sub hk]
    push_cast; ring

/-- What the pure strategy betting with `S` wins against the reply that calls with the `K`
highest cards: `∑_{c ∈ S} Δ_K(c)`. -/
lemma payoff_pureOf_callTop {S : Finset ℕ} (hS : S ⊆ Icc 1 n) {k : ℕ} (hk : k ≤ n) :
    payoff n b (pureOf S) (callTop n k) =
      ∑ c ∈ S, (rho b ((n : ℤ) - c - k) - b * k) := by
  rw [payoff_eq_sum]
  have : ∀ c ∈ Icc 1 n, pureOf S c * betGain n b (callTop n k) c =
      if c ∈ S then rho b ((n : ℤ) - c - k) - b * k else 0 := fun c hc => by
    unfold pureOf; split_ifs <;> simp [betGain_callTop hk hc]
  rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]

/-- `F(J, K) = ∑_{j ∈ J} (ρ(j - K) - bK)`, in the coordinates `j = n - c`. -/
def F (b : K) (J : Finset ℕ) (k : ℤ) : K := ∑ j ∈ J, (rho b ((j : ℤ) - k) - b * k)

/-- The guarantee in the coordinates `j = n - c`: `min_{0 ≤ K ≤ n} F(J, K)`. -/
def G (n : ℕ) (b : K) (J : Finset ℕ) : K := (range (n + 1)).inf' (by simp) fun k => F b J k

lemma guarantee_pureOf {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    guarantee n b (pureOf S) = G n b (S.image (n - ·)) := by
  unfold guarantee G
  refine inf'_congr _ rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [payoff_pureOf_callTop hS (by omega), F, sum_image (fun x hx y hy h => by
    have := mem_Icc.1 (hS hx); have := mem_Icc.1 (hS hy); omega)]
  refine sum_congr rfl fun c hc => ?_
  rw [Nat.cast_sub (mem_Icc.1 (hS hc)).2]; push_cast; ring

end rho

/-! ### Lemma 9: what a two-block strategy wins against each reply -/

section lemma9

variable {n : ℕ} {b : K}

/-- `∑_{0 ≤ j < t} ρ(j - K)` in closed form. -/
def R (b : K) (t k : ℕ) : K :=
  if t ≤ k then b * t * (2 * k - t) else b * k ^ 2 + ((t : K) - k) * ((t : K) - k - 1)

lemma sum_range_rho (t k : ℕ) : ∑ j ∈ range t, rho b ((j : ℤ) - k) = R b t k := by
  induction t with
  | zero => simp [R]
  | succ t ih =>
    rw [sum_range_succ, ih]
    unfold R rho
    split_ifs <;> first
      | omega
      | (push_cast; ring1)
      | (have e : k = t := by omega
         subst e; push_cast; ring1)

/-- The two-block strategy in the coordinates `j = n - c`. -/
lemma image_block {p t : ℕ} (hpt : p + t ≤ n) :
    ((Icc 1 n).filter fun c => c ≤ p ∨ n - t < c).image (n - ·) = range t ∪ Ico (n - p) n := by
  ext j
  simp only [mem_image, mem_filter, mem_Icc, mem_union, mem_range, mem_Ico]
  constructor
  · rintro ⟨c, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; omega
  · intro h; exact ⟨n - j, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

lemma guarantee_block {p t : ℕ} (hpt : p + t ≤ n) :
    guarantee n b (block n p t) = G n b (range t ∪ Ico (n - p) n) := by
  rw [← image_block hpt, ← guarantee_pureOf (filter_subset _ _)]
  refine guarantee_congr fun c hc => ?_
  unfold block pureOf
  simp only [mem_filter, hc, true_and]

/-- What the two-block strategy wins against the reply calling with the `K` highest cards, in
closed form: `E(K) = ∑_{j<t} ρ(j-K) + ∑_{n-p ≤ j < n} ρ(j-K) - bK(t+p)`. -/
def E (n : ℕ) (b : K) (p t k : ℕ) : K := R b t k + (R b n k - R b (n - p) k) - b * k * (t + p)

lemma F_block {p t : ℕ} (hpt : p + t ≤ n) (k : ℕ) :
    F b (range t ∪ Ico (n - p) n) k = E n b p t k := by
  unfold F E
  rw [sum_union (by
    rw [disjoint_left]; intro a ha hb; simp only [mem_range, mem_Ico] at ha hb; omega),
    sum_sub_distrib, sum_sub_distrib, sum_Ico_eq_sub _ (by omega : n - p ≤ n), sum_range_rho,
    sum_range_rho, sum_range_rho, sum_const, sum_const, card_range, Nat.card_Ico]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : n - p ≤ n), Nat.cast_sub (by omega : p ≤ n)]
  push_cast; ring

/-- `E(K)` is what the two-block strategy wins against the reply that calls with the `K` highest
cards, summed over the deals. -/
theorem payoff_block_callTop {p t k : ℕ} (hpt : p + t ≤ n) (hk : k ≤ n) :
    payoff n b (block n p t) (callTop n k) = E n b p t k := by
  have h := guarantee_block (b := b) hpt
  rw [← F_block hpt]
  have e := payoff_pureOf_callTop (b := b) (S := (Icc 1 n).filter fun c => c ≤ p ∨ n - t < c)
    (filter_subset _ _) hk
  rw [payoff_congr_left (β' := pureOf ((Icc 1 n).filter fun c => c ≤ p ∨ n - t < c))
    fun c hc => by unfold block pureOf; simp only [mem_filter, hc, true_and], e, ← image_block hpt,
    F, sum_image (fun x hx y hy h => by
      have := mem_Icc.1 (mem_filter.1 hx).1; have := mem_Icc.1 (mem_filter.1 hy).1; omega)]
  refine sum_congr rfl fun c hc => ?_
  rw [Nat.cast_sub (mem_Icc.1 (mem_filter.1 hc).1).2]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma R_of_le {t k : ℕ} (h : t ≤ k) : R b t k = b * t * (2 * k - t) := by
  unfold R; rw [ite_eq_left h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma R_of_ge {t k : ℕ} (h : k ≤ t) : R b t k = b * k ^ 2 + ((t : K) - k) * ((t : K) - k - 1) := by
  unfold R; split_ifs with h'
  · obtain rfl : t = k := by omega
    ring
  · rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lemma 9, middle: `E(K) = p(2n-1-p) - bt² + σK` for `t ≤ K ≤ n-p`. -/
lemma E_mid {p t k : ℕ} (htk : t ≤ k) (hkp : k + p ≤ n) :
    E n b p t k = p * (2 * n - 1 - p) - b * t ^ 2 + (b * t - (b + 2) * p) * k := by
  obtain ⟨q, rfl⟩ : ∃ q, n = k + p + q := ⟨n - p - k, by omega⟩
  unfold E
  rw [show k + p + q - p = k + q by omega, R_of_le htk, R_of_ge (show k ≤ k + p + q by omega),
    R_of_ge (show k ≤ k + q by omega)]
  push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lemma 9, low: `E(t-u) = E(t) + (b+1)u² - (σ+1)u` for `0 ≤ u ≤ t`. -/
lemma E_low {p t u : ℕ} (hpt : p + t ≤ n) (hu : u ≤ t) :
    E n b p t (t - u) = E n b p t t + (b + 1) * u ^ 2 - ((b * t - (b + 2) * p) + 1) * u := by
  obtain ⟨w, rfl⟩ : ∃ w, t = w + u := ⟨t - u, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = w + u + p + q := ⟨n - p - (w + u), by omega⟩
  unfold E
  rw [show w + u - u = w by omega, show w + u + p + q - p = w + u + q by omega,
    R_of_ge (show w ≤ w + u by omega), R_of_ge (show w ≤ w + u + p + q by omega),
    R_of_ge (show w ≤ w + u + q by omega), R_of_ge (show w + u ≤ w + u by omega),
    R_of_ge (show w + u ≤ w + u + p + q by omega), R_of_ge (show w + u ≤ w + u + q by omega)]
  push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lemma 9, high: `E(n-p+v) = E(n-p) + (b+1)v² + (σ+1)v` for `0 ≤ v ≤ p`. -/
lemma E_high {p t v : ℕ} (hpt : p + t ≤ n) (hv : v ≤ p) :
    E n b p t (n - p + v) = E n b p t (n - p) + (b + 1) * v ^ 2 +
      ((b * t - (b + 2) * p) + 1) * v := by
  obtain ⟨w, rfl⟩ : ∃ w, p = v + w := ⟨p - v, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = v + w + t + q := ⟨n - (v + w) - t, by omega⟩
  unfold E
  rw [show v + w + t + q - (v + w) = t + q by omega,
    R_of_le (show t ≤ t + q + v by omega), R_of_ge (show t + q + v ≤ v + w + t + q by omega),
    R_of_le (show t + q ≤ t + q + v by omega), R_of_le (show t ≤ t + q by omega),
    R_of_ge (show t + q ≤ v + w + t + q by omega), R_of_le (show t + q ≤ t + q by omega)]
  push_cast; ring

omit [IsStrictOrderedRing K] in
lemma minQuad_le (A B : K) {T u : ℕ} (hu : u ≤ T) : minQuad A B T ≤ A * (u : K) ^ 2 - B * u :=
  inf'_le _ (mem_range.2 (by omega))

lemma minQuad_le_zero (A B : K) (T : ℕ) : minQuad A B T ≤ 0 := by
  simpa using minQuad_le A B (T := T) (u := 0) (Nat.zero_le _)

omit [IsStrictOrderedRing K] in
lemma exists_minQuad (A B : K) (T : ℕ) : ∃ u ≤ T, minQuad A B T = A * (u : K) ^ 2 - B * u := by
  obtain ⟨u, hu, h⟩ := exists_mem_eq_inf' (s := range (T + 1)) (by simp)
    (fun u => A * (u : K) ^ 2 - B * u)
  exact ⟨u, by rw [mem_range] at hu; omega, h⟩

lemma guarantee_eq_inf {p t : ℕ} (hpt : p + t ≤ n) :
    guarantee n b (block n p t) = (range (n + 1)).inf' (by simp) fun k => E n b p t k :=
  inf'_congr _ rfl fun k hk => payoff_block_callTop hpt (by rw [mem_range] at hk; omega)

/-- **Lemma 9**, case `σ ≥ 0`. -/
theorem guarantee_block_of_nonneg (hb : 0 < b) {p t : ℕ} (hpt : p + t ≤ n)
    (hσ : 0 ≤ b * t - (b + 2) * p) :
    guarantee n b (block n p t) =
      p * (2 * n - 1 - p) - (b + 2) * p * t + minQuad (b + 1) (b * t - (b + 2) * p + 1) t := by
  have hEt : E n b p t t = p * (2 * n - 1 - p) - (b + 2) * p * t := by
    rw [E_mid (k := t) le_rfl (by omega)]; ring
  rw [guarantee_eq_inf hpt, ← hEt]
  apply le_antisymm
  · obtain ⟨u, hu, h⟩ := exists_minQuad (b + 1) (b * t - (b + 2) * p + 1) t
    rw [h, ← add_sub_assoc, ← E_low hpt hu]
    exact inf'_le _ (mem_range.2 (by omega))
  · refine le_inf' _ _ fun k hk => ?_
    rw [mem_range] at hk
    have h0 := minQuad_le_zero (b + 1) (b * t - (b + 2) * p + 1) t
    by_cases h1 : k ≤ t
    · have := E_low (b := b) hpt (Nat.sub_le t k)
      rw [Nat.sub_sub_self h1] at this
      rw [this]
      have := minQuad_le (b + 1) (b * t - (b + 2) * p + 1) (Nat.sub_le t k)
      linarith
    · by_cases h2 : k ≤ n - p
      · rw [E_mid (k := k) (by omega) (by omega), E_mid (k := t) le_rfl (by omega)]
        have : (t : K) ≤ k := by exact_mod_cast (show t ≤ k by omega)
        nlinarith
      · have := E_high (b := b) hpt (show k - (n - p) ≤ p by omega)
        rw [show n - p + (k - (n - p)) = k by omega] at this
        rw [this, E_mid (k := n - p) (by omega) (by omega), E_mid (k := t) le_rfl (by omega)]
        have : (t : K) ≤ ((n - p : ℕ) : K) := by exact_mod_cast (show t ≤ n - p by omega)
        have : (0 : K) ≤ ((k - (n - p) : ℕ) : K) := by positivity
        nlinarith

/-- **Lemma 9**, case `σ ≤ 0`. -/
theorem guarantee_block_of_nonpos (hb : 0 < b) {p t : ℕ} (hpt : p + t ≤ n)
    (hσ : b * t - (b + 2) * p ≤ 0) :
    guarantee n b (block n p t) =
      p * (2 * n - 1 - p) - b * t ^ 2 + (b * t - (b + 2) * p) * (n - p) +
        minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p := by
  have hEp : E n b p t (n - p) =
      p * (2 * n - 1 - p) - b * t ^ 2 + (b * t - (b + 2) * p) * (n - p) := by
    rw [E_mid (k := n - p) (by omega) (by omega), Nat.cast_sub (by omega : p ≤ n)]
  rw [guarantee_eq_inf hpt, ← hEp]
  apply le_antisymm
  · obtain ⟨v, hv, h⟩ := exists_minQuad (b + 1) (-(b * t - (b + 2) * p + 1)) p
    have := E_high (b := b) hpt hv
    rw [h, show E n b p t (n - p) + ((b + 1) * (v : K) ^ 2 - -(b * t - (b + 2) * p + 1) * v) =
      E n b p t (n - p + v) by rw [this]; ring]
    exact inf'_le _ (mem_range.2 (by omega))
  · refine le_inf' _ _ fun k hk => ?_
    rw [mem_range] at hk
    have h0 := minQuad_le_zero (b + 1) (-(b * t - (b + 2) * p + 1)) p
    by_cases h1 : n - p ≤ k
    · have := E_high (b := b) hpt (show k - (n - p) ≤ p by omega)
      rw [show n - p + (k - (n - p)) = k by omega] at this
      rw [this]
      have := minQuad_le (b + 1) (-(b * t - (b + 2) * p + 1)) (show k - (n - p) ≤ p by omega)
      linarith
    · by_cases h2 : t ≤ k
      · rw [E_mid (k := k) h2 (by omega), E_mid (k := n - p) (by omega) (by omega)]
        have : (k : K) ≤ ((n - p : ℕ) : K) := by exact_mod_cast (show k ≤ n - p by omega)
        nlinarith
      · have := E_low (b := b) hpt (Nat.sub_le t k)
        rw [Nat.sub_sub_self (by omega)] at this
        rw [this, E_mid (k := t) le_rfl (by omega), E_mid (k := n - p) (by omega) (by omega)]
        have : (t : K) ≤ ((n - p : ℕ) : K) := by exact_mod_cast (show t ≤ n - p by omega)
        have hu : (1 : K) ≤ ((t - k : ℕ) : K) := by exact_mod_cast (show 1 ≤ t - k by omega)
        nlinarith

/-- **Lemma 9**: the guarantee of the two-block strategy `(p, t)` is `blockGuarantee n b p t`. -/
theorem guarantee_block_eq (hb : 0 < b) {p t : ℕ} (hpt : p + t ≤ n) :
    guarantee n b (block n p t) = blockGuarantee n b p t := by
  unfold blockGuarantee
  dsimp only
  split_ifs with h
  · exact guarantee_block_of_nonneg hb hpt h
  · exact guarantee_block_of_nonpos hb hpt (le_of_lt (not_le.1 h))

end lemma9

/-! ### Lemma 8: some two-block strategy guarantees `V₁(n)` -/

section lemma8

variable {n : ℕ} {b : K}

/-- A convex sequence on `ℤ`: its increments do not decrease. -/
def ConvexSeq (f : ℤ → K) : Prop := ∀ i, f (i + 1) - f i ≤ f (i + 2) - f (i + 1)

lemma ConvexSeq.incr_mono {f : ℤ → K} (hf : ConvexSeq f) {i j : ℤ} (hij : i ≤ j) :
    f (i + 1) - f i ≤ f (j + 1) - f j := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d := ⟨(j - i).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have := hf (i + d)
    push_cast
    rw [show i + ((d : ℤ) + 1) + 1 = i + d + 2 by ring, show i + ((d : ℤ) + 1) = i + d + 1 by ring]
    linarith [ih (by omega)]

lemma ConvexSeq.balance_aux {f : ℤ → K} (hf : ConvexSeq f) :
    ∀ d : ℕ, ∀ a c m m' : ℤ, c - a = d → m + m' = a + c → m ≤ m' + 1 → m' ≤ m + 1 →
      f m + f m' ≤ f a + f c := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a c m m' hd hs h1 h2
  by_cases hsmall : d ≤ 1
  · have : (m = a ∧ m' = c) ∨ (m = c ∧ m' = a) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [add_comm]
  · have h3 := hf.incr_mono (show a ≤ c - 1 by omega)
    rw [show c - 1 + 1 = c by ring] at h3
    have h4 := ih (d - 2) (by omega) (a + 1) (c - 1) m m' (by omega) (by omega) h1 h2
    linarith

/-- A convex sequence is smallest, for a given sum `m + m' = a + c`, at the most balanced pair. -/
lemma ConvexSeq.balance {f : ℤ → K} (hf : ConvexSeq f) {a c m m' : ℤ} (hs : m + m' = a + c)
    (h1 : m ≤ m' + 1) (h2 : m' ≤ m + 1) : f m + f m' ≤ f a + f c := by
  rcases le_total a c with h | h
  · exact hf.balance_aux (c - a).toNat a c m m' (by omega) hs h1 h2
  · rw [add_comm (f a)]
    exact hf.balance_aux (a - c).toNat c a m m' (by omega) (by omega) h1 h2

/-- `ρ` is convex: its increments are `-2b`, `-b` and `2`. -/
lemma rho_convex (hb : 0 < b) : ConvexSeq (rho b) := by
  intro i; unfold rho
  rcases (by omega : i ≤ -3 ∨ i = -2 ∨ i = -1 ∨ 0 ≤ i) with h | rfl | rfl | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast; linarith
  · norm_num; linarith
  · norm_num; linarith
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    push_cast; linarith

/-- `F(J, ·)` is convex in `K`. -/
lemma F_convex (hb : 0 < b) (J : Finset ℕ) : ConvexSeq (F b J) := by
  intro i; unfold F
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have := (rho_convex hb) ((j : ℤ) - i - 2)
  rw [show (j : ℤ) - i - 2 + 1 = j - (i + 1) by ring, show (j : ℤ) - i - 2 + 2 = j - i by ring]
    at this
  rw [show (j : ℤ) - (i + 2) = j - i - 2 by ring]
  push_cast; linarith

omit [IsStrictOrderedRing K] in
lemma G_mono {J J' : Finset ℕ} (h : ∀ k : ℕ, k ≤ n → F b J k ≤ F b J' k) :
    G n b J ≤ G n b J' :=
  le_inf' _ _ fun k hk => (inf'_le _ hk).trans (h k (by rw [mem_range] at hk; omega))

/-- The infimal convolution step: `y ↦ G(J₀ ∪ {y})` is midpoint convex where `J₀` has a gap. -/
lemma G_insert_midpoint (hb : 0 < b) {J₀ : Finset ℕ} {y : ℕ} (hy : 1 ≤ y)
    (h0 : y - 1 ∉ J₀) (h1 : y ∉ J₀) (h2 : y + 1 ∉ J₀) :
    2 * G n b (insert y J₀) ≤ G n b (insert (y - 1) J₀) + G n b (insert (y + 1) J₀) := by
  have hF : ∀ z ∉ J₀, ∀ k : ℤ, F b (insert z J₀) k = (F b J₀ k - b * k) + rho b ((z : ℤ) - k) := by
    intro z hz k; unfold F; rw [sum_insert hz]; ring
  obtain ⟨k1, hk1, e1⟩ := exists_mem_eq_inf' (s := range (n + 1)) (by simp)
    (fun k : ℕ => F b (insert (y - 1) J₀) k)
  obtain ⟨k2, hk2, e2⟩ := exists_mem_eq_inf' (s := range (n + 1)) (by simp)
    (fun k : ℕ => F b (insert (y + 1) J₀) k)
  rw [mem_range] at hk1 hk2
  have hA : ConvexSeq (fun k : ℤ => F b J₀ k - b * k) := by
    intro i; have := F_convex hb J₀ i; push_cast; linarith
  set K1 := (k1 + k2) / 2
  set K2 := k1 + k2 - K1
  have hK1 : G n b (insert y J₀) ≤ (F b J₀ K1 - b * (K1 : ℤ)) + rho b ((y : ℤ) - K1) := by
    rw [← hF y h1]; exact inf'_le _ (mem_range.2 (by omega))
  have hK2 : G n b (insert y J₀) ≤ (F b J₀ K2 - b * (K2 : ℤ)) + rho b ((y : ℤ) - K2) := by
    rw [← hF y h1]; exact inf'_le _ (mem_range.2 (by omega))
  have bA := hA.balance (a := k1) (c := k2) (m := K1) (m' := K2) (by omega) (by omega) (by omega)
  have bR := (rho_convex hb).balance (a := (y : ℤ) - 1 - k1) (c := (y : ℤ) + 1 - k2)
    (m := (y : ℤ) - K1) (m' := (y : ℤ) - K2) (by omega) (by omega) (by omega)
  have g1 : G n b (insert (y - 1) J₀) =
      (F b J₀ k1 - b * (k1 : ℤ)) + rho b ((y : ℤ) - 1 - k1) := by
    unfold G; rw [e1, hF _ h0]; rw [Nat.cast_sub hy]; rfl
  have g2 : G n b (insert (y + 1) J₀) =
      (F b J₀ k2 - b * (k2 : ℤ)) + rho b ((y : ℤ) + 1 - k2) := by
    unfold G; rw [e2, hF _ h2]; push_cast; rfl
  rw [g1, g2]
  linarith

/-- A midpoint-convex sequence on `[a, c]` is at most the larger of its end values. -/
lemma le_max_of_midpoint {h : ℕ → K} {a c : ℕ} (hac : a ≤ c)
    (hmid : ∀ y, a < y → y < c → 2 * h y ≤ h (y - 1) + h (y + 1)) :
    ∀ x, a ≤ x → x ≤ c → h x ≤ max (h a) (h c) := by
  obtain ⟨x0, hx0, hmax⟩ := exists_max_image (Icc a c) h ⟨a, mem_Icc.2 ⟨le_rfl, hac⟩⟩
  set T := (Icc a c).filter (fun y => h y = h x0)
  have hT : T.Nonempty := ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
  set m := T.min' hT
  have hm := mem_filter.1 (min'_mem T hT)
  have hmax' : ∀ x, a ≤ x → x ≤ c → h x ≤ h m := fun x h1 h2 =>
    (hmax x (mem_Icc.2 ⟨h1, h2⟩)).trans hm.2.symm.le
  intro x h1 h2
  refine (hmax' x h1 h2).trans ?_
  have hmI := mem_Icc.1 hm.1
  by_cases ha : m = a
  · rw [ha]; exact le_max_left _ _
  by_cases hc : m = c
  · rw [hc]; exact le_max_right _ _
  exfalso
  have hlt : h (m - 1) < h m := by
    rcases (hmax' (m - 1) (by omega) (by omega)).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hmT : m - 1 ∈ T := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h'.trans hm.2⟩
      have := min'_le T _ hmT
      omega
  have := hmax' (m + 1) (by omega) (by omega)
  have := hmid m (by omega) (by omega)
  linarith

/-- The elements of `J` (in the coordinates `j = n - c`) with a non-member of `J` both below
and above them in `0, …, n-1`. -/
def middle (n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.filter fun x => (∃ a ∈ range x, a ∉ J) ∧ (∃ c ∈ Ioo x n, c ∉ J)

/-- A set with no such element consists of an initial and a final segment. -/
lemma twoBlock_of_middle_empty {J : Finset ℕ} (hJ : J ⊆ range n) (hM : middle n J = ∅) :
    ∃ t p, t + p ≤ n ∧ J = range t ∪ Ico (n - p) n := by
  set C := range n \ J with hCdef
  rcases C.eq_empty_or_nonempty with hC | hC
  · refine ⟨n, 0, by omega, ?_⟩
    ext x; simp only [mem_union, mem_range, mem_Ico]
    constructor
    · intro hx; exact Or.inl (mem_range.1 (hJ hx))
    · intro hx
      by_contra hxJ
      have : x ∈ C := mem_sdiff.2 ⟨mem_range.2 (by omega), hxJ⟩
      rw [hC] at this; simp at this
  · have ht := mem_sdiff.1 (min'_mem C hC)
    have hu := mem_sdiff.1 (max'_mem C hC)
    have htu := min'_le C _ (max'_mem C hC)
    have hun := mem_range.1 hu.1
    refine ⟨C.min' hC, n - 1 - C.max' hC, by omega, ?_⟩
    ext x; simp only [mem_union, mem_range, mem_Ico]
    constructor
    · intro hx
      have hxn := mem_range.1 (hJ hx)
      by_contra hcon
      have hxt : x ≠ C.min' hC := fun e => ht.2 (e ▸ hx)
      have hxu : x ≠ C.max' hC := fun e => hu.2 (e ▸ hx)
      have : x ∈ middle n J := mem_filter.2 ⟨hx, ⟨C.min' hC, mem_range.2 (by omega), ht.2⟩,
        ⟨C.max' hC, mem_Ioo.2 ⟨by omega, hun⟩, hu.2⟩⟩
      rw [hM] at this; simp at this
    · intro hx
      by_contra hxJ
      have hxn : x < n := by have := mem_range.1 ht.1; omega
      have hxC : x ∈ C := mem_sdiff.2 ⟨mem_range.2 hxn, hxJ⟩
      have := min'_le C x hxC
      have := le_max' C x hxC
      omega

lemma sum_pair {M : Type*} [AddCommMonoid M] {g : ℕ → M} {x y : ℕ} {R : Finset ℕ} (hx : x ∉ insert y R) (hy : y ∉ R) :
    ∑ j ∈ insert x (insert y R), g j = g x + (g y + ∑ j ∈ R, g j) := by
  rw [sum_insert hx, sum_insert hy]

lemma sum_sq_le (J : Finset ℕ) (hJ : J ⊆ range n) : ∑ j ∈ J, j ^ 2 ≤ n ^ 3 := by
  calc ∑ j ∈ J, j ^ 2 ≤ ∑ j ∈ J, n ^ 2 :=
        sum_le_sum fun j hj => Nat.pow_le_pow_left (mem_range.1 (hJ hj)).le 2
    _ = J.card * n ^ 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ ((card_le_card hJ).trans (card_range n).le)
    _ = n ^ 3 := by ring

/-- The exchange argument and the infimal convolution: for every set `J` of cards (in the
coordinates `j = n - c`) some two-block set guarantees at least as much. -/
lemma exists_twoBlock_ge (hb : 0 < b) :
    ∀ N : ℕ, ∀ J : Finset ℕ, J ⊆ range n → n ^ 3 - ∑ j ∈ J, j ^ 2 = N →
      ∃ t p, t + p ≤ n ∧ G n b J ≤ G n b (range t ∪ Ico (n - p) n) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro J hJ hN
  by_cases hM : middle n J = ∅
  · obtain ⟨t, p, hpt, rfl⟩ := twoBlock_of_middle_empty hJ hM
    exact ⟨t, p, hpt, le_rfl⟩
  have hMne : (middle n J).Nonempty := ne_empty_iff_nonempty.1 hM
  have hj1 := mem_filter.1 (min'_mem _ hMne)
  have hj2 := mem_filter.1 (max'_mem _ hMne)
  have h12 := min'_le_max' (middle n J) hMne
  set j1 := (middle n J).min' hMne
  set j2 := (middle n J).max' hMne
  obtain ⟨hj1J, ⟨a1, ha1, ha1J⟩, ⟨c1, hc1, hc1J⟩⟩ := hj1
  obtain ⟨hj2J, ⟨a2, ha2, ha2J⟩, ⟨c2, hc2, hc2J⟩⟩ := hj2
  rw [mem_range] at ha1 ha2
  rw [mem_Ioo] at hc1 hc2
  rcases lt_or_eq_of_le h12 with hlt | heq
  · -- two elements: move `j1` down and `j2` up
    have hd : j1 - 1 ∉ J := by
      intro h
      have ha1' : a1 < j1 - 1 := by
        rcases Nat.lt_or_ge a1 (j1 - 1) with h' | h'
        · exact h'
        · exfalso; exact ha1J (by rwa [show a1 = j1 - 1 by omega])
      have hmem : j1 - 1 ∈ middle n J := mem_filter.2 ⟨h,
        ⟨a1, mem_range.2 ha1', ha1J⟩, ⟨c1, mem_Ioo.2 ⟨by omega, hc1.2⟩, hc1J⟩⟩
      have := min'_le _ _ hmem
      omega
    have hu : j2 + 1 ∉ J := by
      intro h
      have hc2' : j2 + 1 < c2 := by
        rcases Nat.lt_or_ge (j2 + 1) c2 with h' | h'
        · exact h'
        · exfalso; exact hc2J (by rwa [show c2 = j2 + 1 by omega])
      have hmem : j2 + 1 ∈ middle n J := mem_filter.2 ⟨h, ⟨a2, mem_range.2 (by omega), ha2J⟩,
        ⟨c2, mem_Ioo.2 ⟨hc2', hc2.2⟩, hc2J⟩⟩
      have := le_max' _ _ hmem
      omega
    have hun : j2 + 1 < n := by omega
    have hj1pos : 1 ≤ j1 := by omega
    set R := (J.erase j1).erase j2
    have hRJ : R ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
    have hJeq : J = insert j1 (insert j2 R) := by
      rw [insert_erase (mem_erase.2 ⟨by omega, hj2J⟩), insert_erase hj1J]
    set J' := insert (j1 - 1) (insert (j2 + 1) R)
    have m1 : j1 ∉ insert j2 R := by
      rw [mem_insert]; rintro (h | h)
      · omega
      · exact (mem_erase.1 (mem_erase.1 h).2).1 rfl
    have m2 : j2 ∉ R := fun h => (mem_erase.1 h).1 rfl
    have m3 : j1 - 1 ∉ insert (j2 + 1) R := by
      rw [mem_insert]; rintro (h | h)
      · omega
      · exact hd (hRJ h)
    have m4 : j2 + 1 ∉ R := fun h => hu (hRJ h)
    have hJ' : J' ⊆ range n := by
      intro x hx
      rw [mem_insert, mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact mem_range.2 (by have := mem_range.1 (hJ hj1J); omega)
      · exact mem_range.2 hun
      · exact hJ (hRJ hx)
    have hsq : ∑ j ∈ J, j ^ 2 < ∑ j ∈ J', j ^ 2 := by
      rw [hJeq, sum_pair m1 m2, sum_pair m3 m4]
      obtain ⟨i, hi⟩ : ∃ i, j1 = i + 1 := ⟨j1 - 1, by omega⟩
      rw [hi, show i + 1 - 1 = i by omega]
      have : i + 1 < j2 := by omega
      nlinarith
    obtain ⟨t, p, hpt, hle⟩ := ih (n ^ 3 - ∑ j ∈ J', j ^ 2)
      (by have := sum_sq_le J' hJ'; omega) J' hJ' rfl
    refine ⟨t, p, hpt, le_trans (G_mono fun k _ => ?_) hle⟩
    unfold F
    rw [hJeq, sum_pair m1 m2, sum_pair m3 m4]
    have := (rho_convex hb).incr_mono (i := ((j1 - 1 : ℕ) : ℤ) - k) (j := (j2 : ℤ) - k)
      (by push_cast [Nat.cast_sub hj1pos]; omega)
    rw [show ((j1 - 1 : ℕ) : ℤ) - k + 1 = j1 - k by push_cast [Nat.cast_sub hj1pos]; ring,
      show (j2 : ℤ) - k + 1 = ((j2 + 1 : ℕ) : ℤ) - k by push_cast; ring] at this
    linarith
  · -- one element `x`: the infimal convolution
    set x := j1
    have hMx : ∀ y ∈ middle n J, y = x := fun y hy => by
      have := min'_le _ _ hy; have := le_max' _ _ hy; omega
    set J₀ := J.erase x
    have hJ₀ : J₀ ⊆ range n := (erase_subset _ _).trans hJ
    have hM₀ : middle n J₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hyJ₀, ⟨a, ha, haJ₀⟩, ⟨c, hc, hcJ₀⟩⟩ := mem_filter.1 hy
      obtain ⟨hyx, hyJ⟩ := mem_erase.1 hyJ₀
      rw [mem_range] at ha; rw [mem_Ioo] at hc
      have hmem : y ∈ middle n J := by
        refine mem_filter.2 ⟨hyJ, ?_, ?_⟩
        · by_cases hax : a = x
          · exact ⟨a1, mem_range.2 (by omega), ha1J⟩
          · exact ⟨a, mem_range.2 ha, fun h => haJ₀ (mem_erase.2 ⟨hax, h⟩)⟩
        · by_cases hcx : c = x
          · exact ⟨c2, mem_Ioo.2 ⟨by omega, hc2.2⟩, hc2J⟩
          · exact ⟨c, mem_Ioo.2 hc, fun h => hcJ₀ (mem_erase.2 ⟨hcx, h⟩)⟩
      exact hyx (hMx y hmem)
    obtain ⟨t, p, hpt, hJ₀eq⟩ := twoBlock_of_middle_empty hJ₀ hM₀
    have hxJ₀ : x ∉ J₀ := fun h => (mem_erase.1 h).1 rfl
    have hxn := mem_range.1 (hJ hj1J)
    have hxtp : t ≤ x ∧ x < n - p := by
      rw [hJ₀eq, mem_union, mem_range, mem_Ico] at hxJ₀; omega
    have hJx : J = insert x J₀ := (insert_erase hj1J).symm
    have hmid : ∀ y, t < y → y < n - p - 1 →
        2 * G n b (insert y J₀) ≤ G n b (insert (y - 1) J₀) + G n b (insert (y + 1) J₀) := by
      intro y h1 h2
      refine G_insert_midpoint hb (by omega) ?_ ?_ ?_ <;>
        rw [hJ₀eq, mem_union, mem_range, mem_Ico] <;> omega
    have hmax := le_max_of_midpoint (h := fun y => G n b (insert y J₀)) (a := t) (c := n - p - 1)
      (by omega) hmid x hxtp.1 (by omega)
    have e1 : insert t J₀ = range (t + 1) ∪ Ico (n - p) n := by
      rw [hJ₀eq]; ext z; simp only [mem_insert, mem_union, mem_range, mem_Ico]; omega
    have e2 : insert (n - p - 1) J₀ = range t ∪ Ico (n - (p + 1)) n := by
      rw [hJ₀eq]; ext z; simp only [mem_insert, mem_union, mem_range, mem_Ico]; omega
    rw [hJx]
    rcases le_total (G n b (insert t J₀)) (G n b (insert (n - p - 1) J₀)) with h | h
    · rw [max_eq_right h, e2] at hmax
      exact ⟨t, p + 1, by omega, hmax⟩
    · rw [max_eq_left h, e1] at hmax
      exact ⟨t + 1, p, by omega, hmax⟩

/-- **Lemma 8**: for every bet `b > 0` and every `n` some two-block strategy, betting with the
cards `1, …, p` and `n-t+1, …, n` with `p + t ≤ n`, guarantees `V₁(n)`. -/
theorem exists_block_eq_V1 (hb : 0 < b) :
    ∃ p t, p + t ≤ n ∧ guarantee n b (block n p t) = V1 n b := by
  obtain ⟨S, hS, hSeq⟩ := exists_mem_eq_sup' (s := (Icc 1 n).powerset) ⟨∅, empty_mem_powerset _⟩
    (fun S => guarantee n b (pureOf (K := K) S))
  rw [mem_powerset] at hS
  have himg : S.image (n - ·) ⊆ range n := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hj
    have := mem_Icc.1 (hS hc); exact mem_range.2 (by omega)
  obtain ⟨t, p, hpt, hle⟩ := exists_twoBlock_ge (b := b) hb _ (S.image (n - ·)) himg rfl
  refine ⟨p, t, by omega, le_antisymm (guarantee_le_V1 block_isPure) ?_⟩
  rw [V1, hSeq, guarantee_pureOf hS, guarantee_block (by omega)]
  exact hle

end lemma8

/-! ### Theorem 6 -/

section theorem6

variable {n : ℕ}

/-- **Theorem 6**, first sentence: for every bet `b > 0` and every `n` a two-block strategy
`(p, t)` (bet with `1, …, p` and `n-t+1, …, n`) guarantees `V₁(n)`, and that guarantee is the
formula `blockGuarantee n b p t` of Lemma 9. -/
theorem theorem6_blocks {b : K} (hb : 0 < b) :
    ∃ p t, p + t ≤ n ∧ IsLeast (payoffs n b (block n p t)) (V1 n b) ∧
      V1 n b = blockGuarantee n b p t := by
  obtain ⟨p, t, hpt, h⟩ := exists_block_eq_V1 (n := n) hb
  exact ⟨p, t, hpt, h ▸ isLeast_guarantee hb block_isPure, h ▸ guarantee_block_eq hb hpt⟩

lemma guarantee_le_E {b : K} {p t k : ℕ} (hpt : p + t ≤ n) (hk : k ≤ n) :
    guarantee n b (block n p t) ≤ E n b p t k := by
  rw [guarantee_eq_inf hpt]; exact inf'_le _ (mem_range.2 (by omega))

variable {b : ℕ}

/-- `Λ(s) = (b/D)(c² - (c - sL)²)` with `c = n - 1/2`, `D = (b+1)(b+4)` and `L` the period;
`Λ_n` of Theorem 6 is `Λ(s₀)` for a multiple `s₀L` of `L` nearest to `c`, the greatest `Λ(s)`. -/
def lam (n b : ℕ) (s : ℤ) : K :=
  (b : K) / ((b + 1) * (b + 4)) *
    (((n : K) - 1 / 2) ^ 2 - ((n : K) - 1 / 2 - s * (kappaPeriod b : K)) ^ 2)

lemma one_le_dt (b : ℕ) : 1 ≤ dt b := by
  unfold dt
  have : Nat.gcd b 2 ≤ 2 := Nat.le_of_dvd two_pos (Nat.gcd_dvd_right b 2)
  exact (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right _ two_pos)).2 (by omega)

/-- The strategy `(s δp, s δt)` with `σ = 0` guarantees `Λ(s)`, if it is admissible. -/
lemma guarantee_multiple (hb : 1 ≤ b) (s : ℕ) (hpt : s * dp b + s * dt b ≤ n) :
    guarantee n (b : K) (block n (s * dp b) (s * dt b)) = lam n b s := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have h := cast_dp_dt (K := K) (b := b)
  have hσ : (b : K) * ((s * dt b : ℕ) : K) - (b + 2) * ((s * dp b : ℕ) : K) = 0 := by
    push_cast; linear_combination (-(s : K)) * h
  rw [guarantee_block_of_nonneg hb' hpt hσ.ge, hσ, zero_add]
  have hq : minQuad ((b : K) + 1) 1 (s * dt b) = 0 := by
    refine le_antisymm (minQuad_le_zero _ _ _) (le_inf' _ _ fun u _ => ?_)
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · have : (1 : K) ≤ u := by exact_mod_cast hu
      nlinarith
  rw [hq, add_zero]
  have hD : ((b : K) + 1) * (b + 4) ≠ 0 := by positivity
  unfold lam
  rw [div_mul_eq_mul_div, eq_div_iff hD]
  unfold kappaPeriod
  push_cast
  linear_combination ((2 * ((n : K) - 1 / 2) - (s * dp b + (b + 2) * (s * dt b))) * (b + 2) * s) * h

/-- **Theorem 6**, lower bound: for a whole-number bet `b ≥ 1` and every `n ≥ 1`,
`n(n-1)V₁(n) ≥ (b/D)(c² - (c - sL)²)` for every whole number `s`; the greatest right-hand side
is `Λ_n = (b/D)(c² - dist(c, Lℤ)²)`. -/
theorem theorem6_lower (hb : 1 ≤ b) (hn : 1 ≤ n) (s : ℤ) : lam n b s ≤ V1 n (b : K) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hD : (0 : K) < ((b : K) + 1) * (b + 4) := by positivity
  have hL : (1 : K) ≤ (kappaPeriod b : K) := by
    have := one_le_dt b; exact_mod_cast (show 1 ≤ kappaPeriod b by unfold kappaPeriod; nlinarith)
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  by_cases hs : 0 < s ∧ (s : K) * kappaPeriod b < 2 * ((n : K) - 1 / 2)
  · obtain ⟨s', rfl⟩ : ∃ s' : ℕ, s = s' := ⟨s.toNat, by omega⟩
    have h1 : s' * kappaPeriod b + 1 < 2 * n := by
      have := hs.2; push_cast at this
      have : ((s' * kappaPeriod b + 1 : ℕ) : K) < ((2 * n : ℕ) : K) := by push_cast; linarith
      exact_mod_cast this
    have h2 : 2 * (dp b + dt b) ≤ kappaPeriod b := by
      have := (dp_dt b).1; unfold kappaPeriod; nlinarith
    have hpt : s' * dp b + s' * dt b ≤ n := by nlinarith
    rw [← guarantee_multiple hb s' hpt]
    exact guarantee_le_V1 block_isPure
  · have h0 : guarantee n (b : K) (block n 0 0) = 0 := by
      rw [guarantee_block_of_nonneg hb' (by omega) (by simp)]; simp [minQuad]
    refine le_trans ?_ (h0 ▸ guarantee_le_V1 block_isPure)
    unfold lam
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have e : ((n : K) - 1 / 2) ^ 2 - ((n : K) - 1 / 2 - s * kappaPeriod b) ^ 2 =
        (s * kappaPeriod b) * (2 * ((n : K) - 1 / 2) - s * kappaPeriod b) := by ring
    rw [e]
    rcases le_or_gt s 0 with h | h
    · have : (s : K) ≤ 0 := by exact_mod_cast h
      apply mul_nonpos_of_nonpos_of_nonneg <;> nlinarith
    · have : (0 : K) < s := by exact_mod_cast h
      have h3 : 2 * ((n : K) - 1 / 2) ≤ s * kappaPeriod b := by
        by_contra hc; exact hs ⟨h, by linarith⟩
      apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith

lemma dp_dt_coprime (b : ℕ) : Nat.Coprime (dp b) (dt b) := by
  unfold dp dt
  have : Nat.gcd b 2 = Nat.gcd b (b + 2) := by
    rw [show b + 2 = 2 + b by ring, Nat.gcd_add_self_right]
  rw [this]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))

lemma one_le_dp (hb : 1 ≤ b) : 1 ≤ dp b := by
  unfold dp
  have h2 : Nat.gcd b 2 ≤ b := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left b 2)
  exact (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right _ two_pos)).2 (by omega)

/-- `σ = 0` only for the multiples `(s δp, s δt)`. -/
lemma multiple_of_sigma_zero (hb : 1 ≤ b) {p t : ℕ} (h : (b + 2) * p = b * t) :
    ∃ s, p = s * dp b ∧ t = s * dt b := by
  have hg : 0 < Nat.gcd b 2 := Nat.gcd_pos_of_pos_right _ two_pos
  have e1 : b = Nat.gcd b 2 * dp b := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b 2)).symm
  have e2 : b + 2 = Nat.gcd b 2 * dt b :=
    (Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left b 2) (Nat.gcd_dvd_right b 2))).symm
  have h' : dt b * p = dp b * t := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc Nat.gcd b 2 * (dt b * p) = (b + 2) * p := by rw [← mul_assoc, ← e2]
      _ = b * t := h
      _ = Nat.gcd b 2 * (dp b * t) := by rw [← mul_assoc, ← e1]
  have hd : dp b ∣ p := (dp_dt_coprime b).dvd_of_dvd_mul_left ⟨t, h'⟩
  obtain ⟨s, rfl⟩ := hd
  have hdp := one_le_dp hb
  refine ⟨s, by ring, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < dp b by omega)
  rw [← h']; ring

variable {s₀ : ℤ}

lemma nearest_sq (hL : (0 : K) < kappaPeriod b)
    (h0 : |(n : K) - 1 / 2 - s₀ * kappaPeriod b| ≤ kappaPeriod b / 2) (s : ℤ) :
    ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 ≤ ((n : K) - 1 / 2 - s * kappaPeriod b) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h0
  set L : K := (kappaPeriod b : K)
  set x : K := (n : K) - 1 / 2 - s₀ * L
  have e : ((n : K) - 1 / 2 - s * L) ^ 2 - x ^ 2 =
      ((s₀ - s) * L) * ((s₀ - s) * L + 2 * x) := by ring
  rcases lt_trichotomy s s₀ with h | rfl | h
  · have : (s : K) + 1 ≤ s₀ := by exact_mod_cast h
    have h3 : L ≤ (s₀ - s) * L := by nlinarith
    nlinarith [mul_nonneg (show (0 : K) ≤ (s₀ - s) * L by linarith)
      (show (0 : K) ≤ (s₀ - s) * L + 2 * x by linarith)]
  · exact le_rfl
  · have : (s₀ : K) + 1 ≤ s := by exact_mod_cast h
    have h3 : L ≤ (s - s₀) * L := by nlinarith
    nlinarith [mul_nonneg (show (0 : K) ≤ (s - s₀) * L by linarith)
      (show (0 : K) ≤ (s - s₀) * L - 2 * x by linarith)]

lemma lam_le_lam (hb : 1 ≤ b) (h0 : |(n : K) - 1 / 2 - s₀ * kappaPeriod b| ≤ kappaPeriod b / 2)
    (s : ℤ) : lam (K := K) n b s ≤ lam n b s₀ := by
  have hL : (1 : K) ≤ (kappaPeriod b : K) := by
    have := one_le_dt b; exact_mod_cast (show 1 ≤ kappaPeriod b by unfold kappaPeriod; nlinarith)
  unfold lam
  have := nearest_sq (by linarith) h0 s
  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma lam_nonneg (hn : 1 ≤ n) (h0 : |(n : K) - 1 / 2 - s₀ * kappaPeriod b| ≤ kappaPeriod b / 2) :
    0 ≤ lam (K := K) n b s₀ := by
  have hL : (0 : K) ≤ (kappaPeriod b : K) := by positivity
  have hn' : (1 : K) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.1 h0
  unfold lam
  refine mul_nonneg (by positivity) ?_
  have e : ((n : K) - 1 / 2) ^ 2 - ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 =
      (s₀ * kappaPeriod b) * (2 * ((n : K) - 1 / 2) - s₀ * kappaPeriod b) := by ring
  rw [e]
  rcases lt_trichotomy s₀ 0 with h | rfl | h
  · have : (s₀ : K) ≤ -1 := by exact_mod_cast (show s₀ ≤ -1 by omega)
    nlinarith
  · simp
  · have : (1 : K) ≤ s₀ := by exact_mod_cast h
    apply mul_nonneg <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- **Theorem 6**, equality: for a whole-number bet `b ≥ 1`, if
`(b+2)(2n-1) ≥ bL²/2 + (b+2)²/(2b)` then `n(n-1)V₁(n) = Λ_n = (b/D)(c² - (c - s₀L)²)` for a
multiple `s₀L` of `L` nearest to `c = n - 1/2`. -/
theorem theorem6_eq (hb : 1 ≤ b) (hn : 1 ≤ n)
    (h0 : |(n : K) - 1 / 2 - s₀ * kappaPeriod b| ≤ kappaPeriod b / 2)
    (hcond : (b : K) * (kappaPeriod b : K) ^ 2 / 2 + ((b : K) + 2) ^ 2 / (2 * b) ≤
      ((b : K) + 2) * (2 * n - 1)) :
    V1 n (b : K) = lam n b s₀ := by
  refine le_antisymm ?_ (theorem6_lower hb hn s₀)
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hb1 : (1 : K) ≤ b := by exact_mod_cast hb
  have hD : (0 : K) < ((b : K) + 1) * (b + 4) := by positivity
  obtain ⟨p, t, hpt, hV⟩ := exists_block_eq_V1 (n := n) hb'
  rw [← hV]
  have hLb : (b : K) + 2 ≤ (kappaPeriod b : K) := by
    have := one_le_dt b
    exact_mod_cast (show b + 2 ≤ kappaPeriod b by unfold kappaPeriod; nlinarith)
  have he0 : ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 ≤ (kappaPeriod b : K) ^ 2 / 4 := by
    obtain ⟨h1, h2⟩ := abs_le.1 h0; nlinarith
  -- it suffices to bound `D` times a payoff
  have ofD : ∀ x : K, ((b : K) + 1) * (b + 4) * x ≤
      b * (((n : K) - 1 / 2) ^ 2 - ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2) →
      x ≤ lam n b s₀ := fun x hx => by
    unfold lam; rw [div_mul_eq_mul_div, le_div_iff₀ hD]; linarith
  have hhalf : ((b : K) + 2) ^ 2 / (2 * b) = 2 * (((b : K) + 2) ^ 2 / (4 * b)) := by
    field_simp; ring
  have hp0 : (0 : K) ≤ p := by positivity
  have ht0 : (0 : K) ≤ t := by positivity
  have hpn : (p : K) ≤ n := by exact_mod_cast (show p ≤ n by omega)
  rcases lt_trichotomy ((b : ℤ) * t - (b + 2) * p) 0 with hσ | hσ | hσ
  · -- `σ ≤ -1`
    have hlt : b * t < (b + 2) * p := by
      have : (b : ℤ) * t < (b + 2) * p := by linarith
      exact_mod_cast this
    set sN := (b + 2) * p - b * t with hsN
    have hsN1 : 1 ≤ sN := by omega
    have hsK : (sN : K) = (b + 2) * p - b * t := by
      rw [hsN, Nat.cast_sub hlt.le]; push_cast; ring
    have hp1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp at hlt
      · exact h
    set v := (sN - 1 + (b + 1)) / (2 * (b + 1)) with hvdef
    have hv1 : v * (2 * (b + 1)) ≤ sN - 1 + (b + 1) := Nat.div_mul_le_self _ _
    have hv2 : sN - 1 + (b + 1) < 2 * (b + 1) * (v + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hsb : sN - 1 + (b + 1) = sN + b := by omega
    have hvp : v ≤ p := by
      have h1 : sN ≤ (b + 2) * p := by omega
      have h2 : b ≤ b * p := Nat.le_mul_of_pos_right b hp1
      have : v * (2 * (b + 1)) ≤ p * (2 * (b + 1)) := by rw [hsb] at hv1; nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hg := guarantee_le_E (b := (b : K)) (k := n - p + v) hpt (by omega)
    rw [E_high hpt hvp, E_mid (k := n - p) (by omega) (by omega),
      Nat.cast_sub (show p ≤ n by omega)] at hg
    refine hg.trans (ofD _ ?_)
    -- the nearest-integer bound for `v`
    have hv1K : 2 * ((b : K) + 1) * v ≤ (sN : K) + b := by
      rw [hsb] at hv1
      have : ((v * (2 * (b + 1)) : ℕ) : K) ≤ ((sN + b : ℕ) : K) := by exact_mod_cast hv1
      push_cast at this; linarith
    have hv2K : (sN : K) + b < 2 * ((b : K) + 1) * (v + 1) := by
      rw [hsb] at hv2
      have : ((sN + b : ℕ) : K) < ((2 * (b + 1) * (v + 1) : ℕ) : K) := by exact_mod_cast hv2
      push_cast at this; linarith
    have hsq := sq_le_sq' (show -((b : K) + 1) ≤ 2 * (b + 1) * v - ((sN : K) - 1) by linarith)
      (show 2 * ((b : K) + 1) * v - ((sN : K) - 1) ≤ b + 1 by linarith)
    have hq : 4 * ((b : K) + 1) * ((b + 1) * (v : K) ^ 2 - ((sN : K) - 1) * v) ≤
        ((b : K) + 1) ^ 2 - ((sN : K) - 1) ^ 2 := by
      have : 4 * ((b : K) + 1) * ((b + 1) * (v : K) ^ 2 - ((sN : K) - 1) * v) =
          (2 * (b + 1) * v - ((sN : K) - 1)) ^ 2 - ((sN : K) - 1) ^ 2 := by ring
      linarith
    have hsle : (sN : K) ≤ (b + 2) * n := by rw [hsK]; nlinarith
    have hs1 : (1 : K) ≤ sN := by exact_mod_cast hsN1
    have hL2 : ((b : K) + 2) ^ 2 ≤ (kappaPeriod b : K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLb 2
    have hfrac3 : ((b : K) + 2) ^ 2 / b ≤ (kappaPeriod b : K) ^ 2 := by
      rw [div_le_iff₀ hb']
      linarith [mul_nonneg (show (0 : K) ≤ b - 1 by linarith) (sq_nonneg (kappaPeriod b : K))]
    have hmain : ((b : K) + 2) * n - (b + 2) * (b + 4) / 4 ≥ (kappaPeriod b : K) ^ 2 / 4 := by
      have e1 : ((b : K) + 2) ^ 2 / (2 * b) = (((b : K) + 2) ^ 2 / b) / 2 := by field_simp
      have hQ : (b : K) * (((b : K) + 2) ^ 2 / b) = (b + 2) ^ 2 := by field_simp
      rw [e1] at hcond
      linarith [mul_le_mul_of_nonneg_left hfrac3 (show (0 : K) ≤ b - 1 by linarith)]
    have hσK : (b : K) * t - (b + 2) * p = -(sN : K) := by rw [hsK]; ring
    rw [hσK]
    set S : K := (sN : K)
    have key : ((b : K) + 1) * (b + 4) * (p * (2 * n - 1 - p) - b * t ^ 2 + -S * (n - p) +
        (b + 1) * v ^ 2 + (-S + 1) * v) =
        b * ((n : K) - 1 / 2) ^ 2 - b * ((((n : K) - 1 / 2) - (p + (b + 2) * t) + S / 2) ^ 2 +
          (S - 1) * ((b + 2) * n - S) + ((b + 2) * n - (b + 2) * (b + 4) / 4)) +
        (b + 4) / 4 * (4 * (b + 1) * ((b + 1) * (v : K) ^ 2 - (S - 1) * v) -
          ((b + 1) ^ 2 - (S - 1) ^ 2)) := by
      rw [hsK]; ring
    rw [key]
    have t1 : (b + 4) / 4 * (4 * ((b : K) + 1) * ((b + 1) * (v : K) ^ 2 - (S - 1) * v) -
        ((b + 1) ^ 2 - (S - 1) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have t2 : 0 ≤ (((n : K) - 1 / 2) - (p + (b + 2) * t) + S / 2) ^ 2 := sq_nonneg _
    have t3 : 0 ≤ (S - 1) * ((b + 2) * n - S) := mul_nonneg (by linarith) (by linarith)
    have t4 : ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 ≤
        (((n : K) - 1 / 2) - (p + (b + 2) * t) + S / 2) ^ 2 + (S - 1) * ((b + 2) * n - S) +
          ((b + 2) * n - (b + 2) * (b + 4) / 4) := by linarith
    have := mul_le_mul_of_nonneg_left t4 hb'.le
    linarith
  · -- `σ = 0`
    have h : (b + 2) * p = b * t := by
      have : ((b + 2) * p : ℤ) = b * t := by linarith
      exact_mod_cast this
    obtain ⟨s, rfl, rfl⟩ := multiple_of_sigma_zero hb h
    rw [guarantee_multiple hb s (by omega)]
    exact lam_le_lam hb h0 s
  · -- `σ ≥ 1`
    have hσ1 : (1 : K) ≤ (b : K) * t - (b + 2) * p := by
      have : (1 : ℤ) ≤ (b : ℤ) * t - (b + 2) * p := hσ
      exact_mod_cast this
    have hg := guarantee_le_E (b := (b : K)) (k := t) hpt (by omega)
    rw [E_mid (k := t) le_rfl (by omega)] at hg
    refine hg.trans ?_
    have hE : p * (2 * n - 1 - p) - b * t ^ 2 + ((b : K) * t - (b + 2) * p) * t =
        p * (2 * ((n : K) - 1 / 2) - (p + (b + 2) * t)) := by ring
    rw [hE]
    by_cases hm : 2 * ((n : K) - 1 / 2) < p + (b + 2) * t
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)) (lam_nonneg hn h0)
    · push Not at hm
      apply ofD
      obtain ⟨e, he⟩ : ∃ e : K, e = (n : K) - 1 / 2 - (p + (b + 2) * t) := ⟨_, rfl⟩
      obtain ⟨σ, hσd⟩ : ∃ σ : K, σ = (b : K) * t - (b + 2) * p := ⟨_, rfl⟩
      rw [← hσd] at hσ1
      have key : ((b : K) + 1) * (b + 4) * (p * (2 * ((n : K) - 1 / 2) - (p + (b + 2) * t))) =
          b * ((n : K) - 1 / 2) ^ 2 - b * e ^ 2 -
            (b + 2) * σ * (2 * ((n : K) - 1 / 2) - (p + (b + 2) * t)) := by
        rw [he, hσd]; ring
      have hnn : (0 : K) ≤ 2 * ((n : K) - 1 / 2) - (p + (b + 2) * t) := by linarith
      have f1 := mul_le_mul_of_nonneg_right hσ1
        (mul_nonneg (show (0 : K) ≤ (b : K) + 2 by positivity) hnn)
      have hsq : -((b : K) * e ^ 2 + (b + 2) * e) ≤ ((b : K) + 2) ^ 2 / (4 * b) := by
        rw [le_div_iff₀ (by positivity)]
        have : 4 * (b : K) * (b * e ^ 2 + (b + 2) * e) + (b + 2) ^ 2 =
            (2 * b * e + (b + 2)) ^ 2 := by ring
        nlinarith [sq_nonneg (2 * (b : K) * e + (b + 2))]
      have f4 := mul_le_mul_of_nonneg_left he0 hb'.le
      rw [hhalf] at hcond
      have hce : 2 * ((n : K) - 1 / 2) - (p + (b + 2) * t) = ((n : K) - 1 / 2) + e := by
        rw [he]; ring
      rw [key]
      rw [hce] at f1 ⊢
      linarith

end theorem6

/-! ### `κ_b ≤ 0`: the value is at most `b n(n-1)/D` -/

section kappa

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sum_range_lin (m : ℕ) (z : K) :
    ∑ j ∈ range m, (2 * (z - j) - 1) = 2 * m * z - m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Lemma 10 (`lem:lattice`), first part: `∑_{j<N} (2(z-j) - 1)⁺ = z² - (z-m)²` when `m ≤ N` is a
whole number nearest to `z`. -/
lemma sum_range_max {N m : ℕ} {z : K} (hm : m ≤ N) (h1 : (m : K) - 1 / 2 ≤ z)
    (h2 : z ≤ (m : K) + 1 / 2) :
    ∑ j ∈ range N, max (2 * (z - j) - 1) 0 = z ^ 2 - (z - m) ^ 2 := by
  rw [← sum_range_add_sum_Ico _ hm]
  have e1 : ∑ j ∈ range m, max (2 * (z - j) - 1) 0 = ∑ j ∈ range m, (2 * (z - j) - 1) :=
    sum_congr rfl fun j hj => by
      have : (j : K) + 1 ≤ m := by exact_mod_cast (mem_range.1 hj)
      exact max_eq_left (by linarith)
  have e2 : ∑ j ∈ Ico m N, max (2 * (z - j) - 1) (0 : K) = 0 :=
    sum_eq_zero fun j hj => by
      have : (m : K) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
      exact max_eq_right (by linarith)
  rw [e1, e2, sum_range_lin]; ring

lemma int_mul_pred_nonneg (k : ℤ) : (0 : K) ≤ (k : K) * ((k : K) - 1) := by
  have : (0 : ℤ) ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h <;> nlinarith
  exact_mod_cast this

variable {n b : ℕ}

set_option maxHeartbeats 1000000 in
/-- `κ_b ≤ 0` for a whole-number bet: `U_n(C_n) ≤ b n(n-1)/D` at `C_n = (b+2)(2n-1)/D`, so the
least value of `U_n` on `[0, n]`, which is `n(n-1)V(n)`, is at most `b n(n-1)/((b+1)(b+4))`. -/
theorem Un_le_mainTerm (hn : 1 ≤ n) :
    ∃ C : K, C ∈ Set.Icc 0 (n : K) ∧ Un n (b : K) C ≤ mainTerm n (b : K) := by
  set D : ℕ := (b + 1) * (b + 4) with hDdef
  have hD0 : 0 < D := by positivity
  have hDK : (0 : K) < (D : K) := by exact_mod_cast hD0
  have hDK' : (D : K) = ((b : K) + 1) * (b + 4) := by rw [hDdef]; push_cast; ring
  set m₁ := (b * (2 * n - 1) + D) / (2 * D)
  set m₂ := ((b + 2) * (2 * n - 1) + D) / (2 * D)
  have a1 : m₁ * (2 * D) ≤ b * (2 * n - 1) + D := Nat.div_mul_le_self _ _
  have a2 : b * (2 * n - 1) + D < 2 * D * (m₁ + 1) := Nat.lt_mul_div_succ _ (by omega)
  have a3 : m₂ * (2 * D) ≤ (b + 2) * (2 * n - 1) + D := Nat.div_mul_le_self _ _
  have a4 : (b + 2) * (2 * n - 1) + D < 2 * D * (m₂ + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hbD : b + 2 ≤ D := by rw [hDdef]; nlinarith
  have hn1 : 1 ≤ 2 * n - 1 := by omega
  have hm₁ : m₁ ≤ n - 1 := by
    have : b * (2 * n - 1) + D < (2 * n - 1) * D + D := by nlinarith
    have : m₁ * (2 * D) < n * (2 * D) := by
      have e : (2 * n - 1) * D + D = n * (2 * D) := by
        zify [show 1 ≤ 2 * n by omega]; ring
      omega
    have := Nat.lt_of_mul_lt_mul_right this; omega
  have hm₂ : m₂ ≤ n := by
    have : (b + 2) * (2 * n - 1) + D ≤ n * (2 * D) := by
      have e : (2 * n - 1) * D + D = n * (2 * D) := by
        zify [show 1 ≤ 2 * n by omega]; ring
      nlinarith
    exact Nat.le_of_mul_le_mul_right (a3.trans this) (by omega)
  have c2n : ((2 * n - 1 : ℕ) : K) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- casts of the nearest-integer bounds
  have b1 : (m₁ : K) * (2 * D) ≤ b * (2 * n - 1) + D := by
    rw [← c2n]; exact_mod_cast a1
  have b2 : (b : K) * (2 * n - 1) + D < 2 * D * (m₁ + 1) := by
    rw [← c2n]; exact_mod_cast a2
  have b3 : (m₂ : K) * (2 * D) ≤ (b + 2) * (2 * n - 1) + D := by
    rw [← c2n]; exact_mod_cast a3
  have b4 : ((b : K) + 2) * (2 * n - 1) + D < 2 * D * (m₂ + 1) := by
    rw [← c2n]; exact_mod_cast a4
  set x : K := b * (2 * n - 1) / (2 * D)
  set y : K := (b + 2) * (2 * n - 1) / (2 * D)
  have hx1 : (m₁ : K) - 1 / 2 ≤ x := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hx2 : x ≤ (m₁ : K) + 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hy1 : (m₂ : K) - 1 / 2 ≤ y := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy2 : y ≤ (m₂ : K) + 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hb0 : (0 : K) ≤ b := by positivity
  have hnK : (1 : K) ≤ n := by exact_mod_cast hn
  refine ⟨2 * y, ⟨mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by positivity)
    (by linarith)) (by positivity)), ?_⟩, ?_⟩
  · have : ((b : K) + 2) * (2 * n - 1) ≤ n * D := by
      have : 2 * ((b : K) + 2) ≤ D := by rw [hDK']; nlinarith
      nlinarith
    rw [show (2 : K) * y = (b + 2) * (2 * n - 1) / D by simp only [y]; field_simp,
      div_le_iff₀ hDK]
    linarith
  -- the first sum of `U_n`, reflected
  have hs1 : ∑ i ∈ Icc 1 (n - 1), max (2 * (i : K) - (b + 2) * (2 * y)) 0 =
      ∑ j ∈ range (n - 1), max (2 * (x - j) - 1) 0 := by
    refine sum_nbij' (fun i => n - 1 - i) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro i hi; simp only [mem_Icc] at hi; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro i hi
      simp only [mem_Icc] at hi
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [x, y]
      field_simp
      rw [hDK']
      push_cast
      ring
  have hs2 : ∑ j ∈ range n, max (2 * y - 1 - 2 * (j : K)) 0 =
      ∑ j ∈ range n, max (2 * (y - j) - 1) 0 :=
    sum_congr rfl fun j _ => by ring_nf
  unfold Un
  rw [hs1, hs2, sum_range_max hm₁ hx1 hx2, sum_range_max hm₂ hy1 hy2]
  -- `(x - m₁)² + b (y - m₂)² ≥ b/(4D)`, by the decomposition of the lattice point
  set mm : ℤ := m₁ + (b + 2) * m₂
  have hk : (0 : K) ≤ ((n : K) - mm) * ((n : K) - mm - 1) := by
    have := int_mul_pred_nonneg (K := K) ((n : ℤ) - mm); push_cast at this; exact this
  have hmm : (mm : K) = m₁ + (b + 2) * m₂ := by simp only [mm]; push_cast; ring
  have hdec : (D : K) * ((x - m₁) ^ 2 + b * (y - m₂) ^ 2) =
      b * ((n : K) - 1 / 2 - mm) ^ 2 + (b * m₂ - (b + 2) * m₁) ^ 2 := by
    rw [hmm]; simp only [x, y]; field_simp; rw [hDK']; ring
  have hq : (D : K) * (x ^ 2 + b * y ^ 2) = b * ((n : K) - 1 / 2) ^ 2 := by
    simp only [x, y]; field_simp; rw [hDK']; ring
  unfold mainTerm
  rw [← hDK', le_div_iff₀ hDK]
  nlinarith [sq_nonneg ((b : K) * m₂ - (b + 2) * m₁), mul_nonneg hb0 hk]

end kappa

/-! ### Theorem 6: what randomisation is worth to the first player -/

section worth

variable {n b : ℕ} {s₀ : ℤ}

/-- **Theorem 6**, worth of randomisation: for a whole-number bet `b ≥ 1`, under the condition
`(b+2)(2n-1) ≥ bL²/2 + (b+2)²/(2b)` and with `s₀L` a multiple of `L` nearest to `c = n - 1/2`,
let `v = n(n-1)V(n)` be the least value of `U_n` on `[0, n]` (the value, by `theorem2`). Then
`n(n-1)(V - V₁) = κ - b/(4D) + (b/D) dist(c, Lℤ)²`, where `κ = v - b n(n-1)/D` is `κ_b(n mod L)`
(`kappa_periodic`), and this is at most `b(L² - 1)/(4D)`. -/
theorem theorem6_worth (hb : 1 ≤ b) (hn : 1 ≤ n)
    (h0 : |(n : K) - 1 / 2 - s₀ * kappaPeriod b| ≤ kappaPeriod b / 2)
    (hcond : (b : K) * (kappaPeriod b : K) ^ 2 / 2 + ((b : K) + 2) ^ 2 / (2 * b) ≤
      ((b : K) + 2) * (2 * n - 1))
    {v : K} (hv : IsLeast (Un n (b : K) '' Set.Icc 0 (n : K)) v) :
    v - V1 n (b : K) = (v - mainTerm n (b : K)) - b / (4 * ((b + 1) * (b + 4))) +
        b / ((b + 1) * (b + 4)) * ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 ∧
      v - V1 n (b : K) ≤ b * ((kappaPeriod b : K) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))) := by
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hD : (0 : K) < ((b : K) + 1) * (b + 4) := by positivity
  rw [theorem6_eq hb hn h0 hcond]
  have e : v - lam n b s₀ = (v - mainTerm n (b : K)) - b / (4 * ((b + 1) * (b + 4))) +
      b / ((b + 1) * (b + 4)) * ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 := by
    unfold lam mainTerm; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  obtain ⟨C, hC, hU⟩ := Un_le_mainTerm (K := K) (b := b) hn
  have hvm : v ≤ mainTerm n (b : K) := (hv.2 ⟨C, hC, rfl⟩).trans hU
  have he0 : ((n : K) - 1 / 2 - s₀ * kappaPeriod b) ^ 2 ≤ (kappaPeriod b : K) ^ 2 / 4 := by
    obtain ⟨h1, h2⟩ := abs_le.1 h0; nlinarith
  have h3 := mul_le_mul_of_nonneg_left he0 (show (0 : K) ≤ b / ((b + 1) * (b + 4)) by positivity)
  have e2 : (b : K) / ((b + 1) * (b + 4)) * ((kappaPeriod b : K) ^ 2 / 4) -
      b / (4 * ((b + 1) * (b + 4))) =
      b * ((kappaPeriod b : K) ^ 2 - 1) / (4 * ((b + 1) * (b + 4))) := by
    field_simp
  linarith

end worth

end VonNeumann
