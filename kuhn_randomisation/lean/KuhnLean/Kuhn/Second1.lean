import KuhnLean.Kuhn.Pure

/-!
# Kuhn poker with the bet 1: Theorem 6 (the second player without randomisation)

* `lemma5` (Lemma 5 with the bet 1): if an optimal strategy `x` of the first player bets with
  card `P`, checks and folds with card `P + 1` with positive probability, and `z > 0`, `w < 0` at
  the cards up to `P`, then every optimal strategy of the second player calls with total
  probability `2(n-1)/3`.
* `xn_lemma5`: for `n ≡ 11` or `15 (mod 18)` the strategy `x_n` of Theorem 1 meets these
  conditions with `P = 2ℓ + 1`, `n = 18ℓ + r`.
* `theorem6`: the second player has an optimal strategy without randomisation if and only if
  `n ≡ 1 (mod 6)`; `theorem6_yn`: then `y_n` is one.
-/

namespace Kuhn

open Finset

lemma sum_Icc_eq (f : ℕ → ℚ) {c n : ℕ} (hc : c ∈ Icc 1 n) :
    ∑ d ∈ Icc 1 n, f d = lo f c + f c + hi n f c := by
  rw [mem_Icc] at hc
  unfold lo hi
  have h1 : Icc 1 n = Ico 1 (n + 1) := by ext d; simp only [mem_Icc, mem_Ico]; omega
  have h2 : Ioc c n = Ico (c + 1) (n + 1) := by ext d; simp only [mem_Ioc, mem_Ico]; omega
  rw [h1, h2, ← sum_Ico_consecutive _ hc.1 (by omega : c ≤ n + 1),
    ← sum_Ico_consecutive _ (Nat.le_succ c) (by omega : c + 1 ≤ n + 1), Nat.Ico_succ_singleton,
    sum_singleton, add_assoc]

lemma sum_01 {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    ∃ m : ℕ, ∑ i ∈ s, f i = m := by
  refine ⟨(s.filter (fun i => f i = 1)).card, ?_⟩
  rw [natCast_card_filter]
  refine sum_congr rfl fun i hi => ?_
  rcases h i hi with h | h <;> simp [h]

/-- Lemma 5 for the bet 1. -/
theorem lemma5 {n : ℕ} {x : First ℚ} {y : Second ℚ} (hx : IsOpt1 n x) (hy : IsOpt2 n y) {P : ℕ}
    (hP1 : 1 ≤ P) (hPn : P + 1 ≤ n) (hB : 0 < x.bet P) (hF : 0 < x.fold (P + 1))
    (hz : ∀ d ∈ Icc 1 P, 0 < zz n 1 x d) (hw : ∀ d ∈ Icc 1 P, ww n 1 x d < 0) :
    3 * ∑ d ∈ Icc 1 n, y.call d = 2 * ((n : ℚ) - 1) := by
  obtain ⟨hs, hr⟩ := support_of_opt hx hy
  have hc0 : ∀ d ∈ Icc 1 P, y.call d = 0 := fun d hd => by
    have hdn : d ∈ Icc 1 n := by simp only [mem_Icc] at hd ⊢; omega
    obtain ⟨g1, -, -, -⟩ := hy.1 d hdn
    obtain ⟨r1, -, -, -⟩ := hr d hdn
    by_contra h
    exact absurd (r1 (lt_of_le_of_ne g1 (Ne.symm h))) (not_le.2 (hz d hd))
  have hb1 : ∀ d ∈ Icc 1 P, y.bet d = 1 := fun d hd => by
    have hdn : d ∈ Icc 1 n := by simp only [mem_Icc] at hd ⊢; omega
    obtain ⟨-, -, -, g4⟩ := hy.1 d hdn
    obtain ⟨-, -, -, r4⟩ := hr d hdn
    by_contra h
    exact absurd (r4 (lt_of_le_of_ne g4 h)) (not_le.2 (hw d hd))
  have hP : P ∈ Icc 1 n := by simp only [mem_Icc]; omega
  have hP' : P + 1 ∈ Icc 1 n := by simp only [mem_Icc]; omega
  set C := ∑ d ∈ Icc 1 n, y.call d
  have loc1 : lo y.call P = 0 := by
    unfold lo
    exact sum_eq_zero fun d hd => hc0 d (by simp only [mem_Ico, mem_Icc] at hd ⊢; omega)
  have loc2 : lo y.call (P + 1) = 0 := by
    unfold lo
    exact sum_eq_zero fun d hd => hc0 d (by simp only [mem_Ico, mem_Icc] at hd ⊢; omega)
  have hic1 : hi n y.call P = C := by
    have := sum_Icc_eq y.call hP
    rw [loc1, hc0 P (by simp only [mem_Icc]; omega)] at this
    simp only [C]; linarith
  have hic2 : hi n y.call (P + 1) = C - y.call (P + 1) := by
    have := sum_Icc_eq y.call hP'
    rw [loc2] at this
    simp only [C]; linarith
  have lob1 : lo y.bet P = (P : ℚ) - 1 := by
    unfold lo
    rw [sum_congr rfl fun d hd => hb1 d (by simp only [mem_Ico, mem_Icc] at hd ⊢; omega)]
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hP1]; simp
  have lob2 : lo y.bet (P + 1) = (P : ℚ) := by
    unfold lo
    rw [sum_congr rfl fun d hd => hb1 d (by simp only [mem_Ico, mem_Icc] at hd ⊢; omega)]
    simp
  obtain ⟨s1, -, -⟩ := hs P hP
  obtain ⟨-, -, s3⟩ := hs (P + 1) hP'
  have m1 := s1 hB
  have m2 := s3 hF
  have f1 : WF n 1 y P ≤ Mx n 1 y P := (le_max_right _ _).trans (le_max_right _ _)
  have f2 : WB n 1 y (P + 1) ≤ Mx n 1 y (P + 1) := le_max_left _ _
  have g0 := (hy.1 (P + 1) hP').1
  unfold WB WF at *
  rw [loc1, hic1, lob1] at *
  rw [loc2, hic2, lob2] at *
  push_cast at *
  linarith

section xn

variable {ℓ : ℕ}

macro "len_eval" : tactic =>
  `(tactic| (simp only [len, max_def, min_def]; split_ifs <;> linarith))

/-- The strategy `x_n` for `n = 18ℓ + 11` and `n = 18ℓ + 15`: the numbers `π`, `σ`, `θ`. -/
lemma xn_nums {n : ℕ} {a b e : ℚ} (k : ℤ)
    (hmu : (k : ℚ) ≤ mu n (1 : ℚ) ∧ mu n (1 : ℚ) < k + 1)
    (hσ : (2 * ((n : ℚ) - ⌊nu n (1 : ℚ)⌋) + 2 * ((k : ℚ) + 1) - 1) / 4 = a)
    (hθ : 2 * ((n : ℚ) - ⌊nu n (1 : ℚ)⌋) - 1 - a = b) (hπ : ((n : ℚ) - b) / 3 = e) :
    sig n (1 : ℚ) = a ∧ tht n (1 : ℚ) = b ∧ piK n (1 : ℚ) = e := by
  have hf : ⌊mu n (1 : ℚ)⌋ = k := Int.floor_eq_iff.2 hmu
  have hs : sig n (1 : ℚ) = a := by
    rw [← hσ, sig, d1, d2, hf]; ring
  refine ⟨hs, ?_, ?_⟩
  · rw [← hθ, tht, d2, hs]
  · rw [← hπ, piK, show tht n (1 : ℚ) = b by rw [← hθ, tht, d2, hs]]; ring

/-- The facts about `x_n` that Lemma 5 needs, from the numbers `π`, `σ`, `θ`. -/
lemma xn_facts {n P : ℕ} {π σ θ : ℚ} (hπ : piK n (1 : ℚ) = π) (hσ : sig n (1 : ℚ) = σ)
    (hθ : tht n (1 : ℚ) = θ) (hPπ : (P : ℚ) + 1 / 4 ≤ π) (hπP : π < P + 1) (hπσ : π + 1 ≤ σ)
    (hσθ : σ ≤ θ) (hθn : θ ≤ n) (hPn : P + 1 ≤ n) (hP1 : 1 ≤ P)
    (hz : ∀ d : ℚ, 1 ≤ d → d ≤ P → 0 < (π - d) + (n - θ) - 3 * (d - 1))
    (hw : θ - σ - 2 * (σ - π) < 0) :
    0 < (xn n (1 : ℚ)).bet P ∧ 0 < (xn n (1 : ℚ)).fold (P + 1) ∧
      (∀ d ∈ Icc 1 P, 0 < zz n (1 : ℚ) (xn n 1) d) ∧ (∀ d ∈ Icc 1 P, ww n (1 : ℚ) (xn n 1) d < 0) := by
  have hP1' : (1 : ℚ) ≤ P := by exact_mod_cast hP1
  have hPn' : (P : ℚ) + 1 ≤ n := by exact_mod_cast hPn
  refine ⟨?_, ?_, fun d hd => ?_, fun d hd => ?_⟩
  · change 0 < ov 0 (piK n (1 : ℚ)) P + ov (tht n (1 : ℚ)) n P
    rw [hπ, hθ]
    have : ov 0 π P = 1 := by rw [ov_eq_len]; len_eval
    linarith [ov_nonneg θ (n : ℚ) P]
  · change 0 < ov (piK n (1 : ℚ)) (sig n (1 : ℚ)) (P + 1)
    rw [hπ, hσ, ov_eq_len]
    push_cast
    have : len ((P : ℚ) + 1 - 1) (P + 1) π σ = P + 1 - π := by len_eval
    rw [this]; linarith
  · rw [mem_Icc] at hd
    have d1 : (1 : ℚ) ≤ d := by exact_mod_cast hd.1
    have d2 : (d : ℚ) ≤ P := by exact_mod_cast hd.2
    have dn : d ≤ n := by omega
    unfold zz
    change 0 < 1 * hi n (fun c => ov 0 (piK n (1 : ℚ)) c + ov (tht n (1 : ℚ)) n c) d -
      (2 + 1) * lo (fun c => ov 0 (piK n (1 : ℚ)) c + ov (tht n (1 : ℚ)) n c) d
    rw [hi_add, lo_add, hi_ov _ _ dn, hi_ov _ _ dn, lo_ov _ _ hd.1, lo_ov _ _ hd.1, hπ, hθ]
    have e1 : len (d : ℚ) n 0 π = π - d := by len_eval
    have e2 : len (d : ℚ) n θ n = n - θ := by len_eval
    have e3 : len 0 ((d : ℚ) - 1) 0 π = d - 1 := by len_eval
    have e4 : len 0 ((d : ℚ) - 1) θ n = 0 := by len_eval
    rw [e1, e2, e3, e4]
    linarith [hz d d1 d2]
  · rw [mem_Icc] at hd
    have d1 : (1 : ℚ) ≤ d := by exact_mod_cast hd.1
    have d2 : (d : ℚ) ≤ P := by exact_mod_cast hd.2
    have dn : d ≤ n := by omega
    unfold ww
    change 1 * (hi n (ov (sig n (1 : ℚ)) (tht n (1 : ℚ))) d - lo (ov (sig n (1 : ℚ)) (tht n (1 : ℚ))) d) -
      2 * hi n (ov (piK n (1 : ℚ)) (sig n (1 : ℚ))) d < 0
    rw [hi_ov _ _ dn, hi_ov _ _ dn, lo_ov _ _ hd.1, hπ, hσ, hθ]
    have e1 : len (d : ℚ) n σ θ = θ - σ := by len_eval
    have e2 : len 0 ((d : ℚ) - 1) σ θ = 0 := by len_eval
    have e3 : len (d : ℚ) n π σ = σ - π := by len_eval
    rw [e1, e2, e3]
    linarith

/-- `x_n` is optimal for `n ≥ 7`. -/
lemma xn_opt {n : ℕ} (hn : 7 ≤ n) : IsOpt1 n (xn n 1) := by
  have hn0 : n0 (1 : ℚ) ≤ n := by
    have : (7 : ℚ) ≤ n := by exact_mod_cast hn
    unfold n0
    rw [max_le_iff]
    constructor <;> norm_num <;> linarith
  obtain ⟨hx, -, -, s2, hv⟩ := theorem1 (one_pos (α := ℚ)) hn0
  rw [valueSum_one (by omega)] at hv
  exact ⟨hx, fun y hy => hv ▸ s2 y hy⟩

/-- For `n ≡ 11` or `15 (mod 18)`, `x_n` meets the conditions of Lemma 5 with `P = 2ℓ + 1`. -/
lemma xn_lemma5 {n : ℕ} (h : n % 18 = 11 ∨ n % 18 = 15) :
    0 < (xn n (1 : ℚ)).bet (2 * (n / 18) + 1) ∧
      0 < (xn n (1 : ℚ)).fold (2 * (n / 18) + 1 + 1) ∧
      (∀ d ∈ Icc 1 (2 * (n / 18) + 1), 0 < zz n (1 : ℚ) (xn n 1) d) ∧
      (∀ d ∈ Icc 1 (2 * (n / 18) + 1), ww n (1 : ℚ) (xn n 1) d < 0) := by
  set ℓ := n / 18 with hℓ
  have hl : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg _
  rcases h with h | h
  · have hn : n = 18 * ℓ + 11 := by omega
    have hnq : (n : ℚ) = 18 * ℓ + 11 := by rw [hn]; push_cast; ring
    have hnu : ⌊nu n (1 : ℚ)⌋ = 9 * ℓ + 5 := by
      rw [Int.floor_eq_iff]; unfold nu; rw [hnq]; push_cast; constructor <;> linarith
    obtain ⟨hs, ht, hp⟩ := xn_nums (n := n) (3 * ℓ + 1)
      (by unfold mu; rw [hnq]; push_cast; constructor <;> linarith)
      (a := 6 * ℓ + 15 / 4) (by rw [hnu, hnq]; push_cast; ring)
      (b := 12 * ℓ + 29 / 4) (by rw [hnu, hnq]; push_cast; ring)
      (e := 2 * ℓ + 5 / 4) (by rw [hnq]; ring)
    exact xn_facts hp hs ht (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (by linarith) (by rw [hnq]; linarith) (by omega) (by omega)
      (fun d d1 d2 => by rw [hnq]; push_cast at d2; linarith) (by linarith)
  · have hn : n = 18 * ℓ + 15 := by omega
    have hnq : (n : ℚ) = 18 * ℓ + 15 := by rw [hn]; push_cast; ring
    have hnu : ⌊nu n (1 : ℚ)⌋ = 9 * ℓ + 7 := by
      rw [Int.floor_eq_iff]; unfold nu; rw [hnq]; push_cast; constructor <;> linarith
    obtain ⟨hs, ht, hp⟩ := xn_nums (n := n) (3 * ℓ + 2)
      (by unfold mu; rw [hnq]; push_cast; constructor <;> linarith)
      (a := 6 * ℓ + 21 / 4) (by rw [hnu, hnq]; push_cast; ring)
      (b := 12 * ℓ + 39 / 4) (by rw [hnu, hnq]; push_cast; ring)
      (e := 2 * ℓ + 7 / 4) (by rw [hnq]; ring)
    exact xn_facts hp hs ht (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (by linarith) (by rw [hnq]; linarith) (by omega) (by omega)
      (fun d d1 d2 => by rw [hnq]; push_cast at d2; linarith) (by linarith)

end xn

/-- `y_n` is optimal for every `n ≥ 3` (Theorem 4). -/
lemma yn_opt {n : ℕ} (hn : 3 ≤ n) : IsOpt2 n (yn n 1) :=
  let ⟨h1, h2, _⟩ := theorem4 (K := ℚ) hn; ⟨h1, h2⟩

/-- For `n ≡ 1 (mod 6)`, `y_n` does not randomise. -/
lemma yn_pure {n : ℕ} (h : n % 6 = 1) : IsPure2 n (yn n (1 : ℚ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
  have e1 : ((6 * k + 1 : ℕ) : ℚ) - lam (6 * k + 1) 1 = ((2 * k + 1 : ℕ) : ℚ) := by
    unfold lam; push_cast; ring
  have e2 : mu (6 * k + 1) (1 : ℚ) = ((k : ℕ) : ℚ) := by unfold mu; push_cast; ring
  have e3 : ((6 * k + 1 : ℕ) : ℚ) - nu (6 * k + 1) 1 = ((3 * k + 1 : ℕ) : ℚ) := by
    unfold nu; push_cast; ring
  intro d _
  have hc : (yn (6 * k + 1) (1 : ℚ)).call d = ind (2 * k + 1) (6 * k + 1) d := by
    change ov (((6 * k + 1 : ℕ) : ℚ) - lam (6 * k + 1) 1) ((6 * k + 1 : ℕ) : ℚ) d = _
    rw [e1, ov_nat]
  have hb : (yn (6 * k + 1) (1 : ℚ)).bet d = ind 0 k d + ind (3 * k + 1) (6 * k + 1) d := by
    change ov 0 (mu (6 * k + 1) 1) d +
      ov (((6 * k + 1 : ℕ) : ℚ) - nu (6 * k + 1) 1) ((6 * k + 1 : ℕ) : ℚ) d = _
    rw [e2, e3, ov_nat]
    congr 1
    simpa using ov_nat 0 k d
  rw [hc, hb]
  refine ⟨ind_01 _ _ _, ?_⟩
  unfold ind
  split_ifs <;> first | omega | norm_num

/-- Theorem 6, for `n ≡ 1 (mod 6)`: `y_n` is optimal and does not randomise. -/
theorem theorem6_yn {n : ℕ} (hn : 3 ≤ n) (h : n % 6 = 1) :
    IsPure2 n (yn n (1 : ℚ)) ∧ IsOpt2 n (yn n 1) :=
  ⟨yn_pure h, yn_opt hn⟩

/-- Theorem 6: the second player has an optimal strategy without randomisation if and only if
`n ≡ 1 (mod 6)`. -/
theorem theorem6 {n : ℕ} (hn : 3 ≤ n) : (∃ y, IsPure2 n y ∧ IsOpt2 n y) ↔ n % 6 = 1 := by
  refine ⟨fun ⟨y, hp, hy⟩ => ?_, fun h => ⟨_, theorem6_yn hn h⟩⟩
  rcases mod18_of_pure2 hn hp hy with h | h | h | h | h
  · omega
  · omega
  · exfalso
    obtain ⟨b, f, z, w⟩ := xn_lemma5 (Or.inl h)
    have := lemma5 (xn_opt (by omega)) hy (by omega) (by omega) b f z w
    obtain ⟨m, hm⟩ := sum_01 fun d hd => (hp d hd).1
    rw [hm] at this
    have : 3 * m + 2 = 2 * n := by
      have : ((3 * m + 2 : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · omega
  · exfalso
    obtain ⟨b, f, z, w⟩ := xn_lemma5 (Or.inr h)
    have := lemma5 (xn_opt (by omega)) hy (by omega) (by omega) b f z w
    obtain ⟨m, hm⟩ := sum_01 fun d hd => (hp d hd).1
    rw [hm] at this
    have : 3 * m + 2 = 2 * n := by
      have : ((3 * m + 2 : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega

end Kuhn
