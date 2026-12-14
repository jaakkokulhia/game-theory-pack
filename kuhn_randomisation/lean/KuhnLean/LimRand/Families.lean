import KuhnLean.LimRand.Statements

/-!
# The family `x(u)` (Lemma `lem:families`)

For the bet 1 the strategy `x(u)` of the first player (`LimRand.xu`) is optimal for
`n ≡ 15 (mod 18)`, and for `n ≡ 7 (mod 18)` with `n ≥ 25`, exactly when `1/4 ≤ u ≤ 3/4`, and for
`n = 7` exactly when `1/3 ≤ u ≤ 3/4`.

The proof follows the paper: by Lemma `lem:optimal` (for these decks the theorem
`KNGaps.KuhnAll.BAux.optX_iff` of the earlier paper, as `n₀(1) = 7`), `x(u)` is optimal if and
only if it satisfies the conditions `CondB`. For the general strategy `xfam P F Q u` with cards
`P < d₁ < F < d₂ < Q`, the function `w` is computed in closed form between `P` and `Q`
(`ww_PF`, `ww_FQ`), and by the step `w(d+1) - w(d) = 2F(d+1) - K(d) - K(d+1)` (`ww_step`) it does
not decrease up to `d₁` and does not increase from `d₂ + 1` on. So `CondB` reduces to
`w(d₂) ≥ 0 ≥ w(d₂ + 1)` (`condB_xfam_iff`).

Main results:
* `lem_families : LemFamilies`;
* `xuCoin_play`: the coin strategy `xuCoin n` plays `x(p)` at the bias `p`;
* `xu_isFirst`: `x(u)` is a strategy for `0 ≤ u ≤ 1`.
-/

namespace LimRand.Families

open Kuhn Finset KNGaps.KuhnAll KNGaps.KuhnLemHis

/-! ## Sums of functions that are constant on blocks of cards -/

lemma sum_piece (f : ℕ → ℝ) {a b : ℕ} (v : ℝ) (hab : a ≤ b)
    (h : ∀ c, a < c → c ≤ b → f c = v) : ∑ c ∈ Ioc a b, f c = ((b : ℝ) - a) * v := by
  rw [sum_congr rfl (fun c hc => h c (mem_Ioc.1 hc).1 (mem_Ioc.1 hc).2), sum_const,
    Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hab]

lemma sum_split (f : ℕ → ℝ) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ i ∈ Ioc a c, f i = ∑ i ∈ Ioc a b, f i + ∑ i ∈ Ioc b c, f i :=
  (sum_Ioc_consecutive f h1 h2).symm

lemma lo_eq (f : ℕ → ℝ) (d : ℕ) : lo f d = ∑ c ∈ Ioc 0 (d - 1), f c := by
  unfold lo
  rw [show Ico 1 d = Ioc 0 (d - 1) by ext c; simp only [mem_Ico, mem_Ioc]; omega]

lemma Icc_eq (d : ℕ) : Icc 1 d = Ioc 0 d := by
  ext c
  simp only [mem_Icc, mem_Ioc]
  omega

/-! ## The step of `w` -/

/-- `w(d+1) - w(d) = 2F(d+1) - K(d) - K(d+1)` for the bet 1 (`eq:wstep`). -/
lemma ww_step (n : ℕ) (x : First ℝ) {d : ℕ} (h1 : 1 ≤ d) (h2 : d < n) :
    ww n 1 x (d + 1) = ww n 1 x d + 2 * x.fold (d + 1) - x.call d - x.call (d + 1) := by
  have hhi : ∀ f : ℕ → ℝ, hi n f d = f (d + 1) + hi n f (d + 1) := by
    intro f
    unfold hi
    rw [sum_split f (Nat.le_succ d) h2, Nat.Ioc_succ_singleton, sum_singleton]
  have hlo : ∀ f : ℕ → ℝ, lo f (d + 1) = lo f d + f d := by
    intro f
    unfold lo
    exact sum_Ico_succ_top h1 f
  unfold ww
  rw [hhi x.call, hhi x.fold, hlo x.call]
  ring

lemma le_of_steps_up (w : ℕ → ℝ) {a b : ℕ} (h : ∀ d, a ≤ d → d < b → w d ≤ w (d + 1)) :
    ∀ d, a ≤ d → d ≤ b → w d ≤ w b := by
  intro d hd hdb
  have key : ∀ k, d + k ≤ b → w d ≤ w (d + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (h (d + k) (by omega) (by omega))
  have := key (b - d) (by omega)
  rwa [Nat.add_sub_cancel' hdb] at this

lemma le_of_steps_down (w : ℕ → ℝ) {a b : ℕ} (h : ∀ d, a ≤ d → d < b → w (d + 1) ≤ w d) :
    ∀ d, a ≤ d → d ≤ b → w d ≤ w a := by
  intro d hd hdb
  have key : ∀ k, a + k ≤ b → w (a + k) ≤ w a := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      exact (h (a + k) (by omega) (by omega)).trans (ih (by omega))
  have := key (d - a) (by omega)
  rwa [Nat.add_sub_cancel' hd] at this

/-! ## The strategy `xfam P F Q u` card by card -/

section xfam

variable {P F Q : ℕ} {u : ℝ}

lemma xfam_lt_P {c : ℕ} (hc : c < P) (hPF : P < F) :
    (xfam P F Q u).bet c = 1 ∧ (xfam P F Q u).call c = 0 ∧ (xfam P F Q u).fold c = 0 := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_P (hPF : P < F) :
    (xfam P F Q u).bet P = u ∧ (xfam P F Q u).call P = 0 ∧ (xfam P F Q u).fold P = 1 - u := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_PF {c : ℕ} (h1 : P < c) (h2 : c < F) (hFQ : F < Q) :
    (xfam P F Q u).bet c = 0 ∧ (xfam P F Q u).call c = 0 ∧ (xfam P F Q u).fold c = 1 := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_F (hPF : P < F) (hFQ : F < Q) :
    (xfam P F Q u).bet F = 0 ∧ (xfam P F Q u).call F = u ∧ (xfam P F Q u).fold F = 1 - u := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_FQ {c : ℕ} (hPF : P < F) (h1 : F < c) (h2 : c < Q) :
    (xfam P F Q u).bet c = 0 ∧ (xfam P F Q u).call c = 1 ∧ (xfam P F Q u).fold c = 0 := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_Q {c : ℕ} (hPF : P < F) (hFQ : F < Q) (h1 : Q ≤ c) (h2 : c ≤ Q + 2) :
    (xfam P F Q u).bet c = u ∧ (xfam P F Q u).call c = 1 - u ∧ (xfam P F Q u).fold c = 0 := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_gt_Q {c : ℕ} (hPF : P < F) (hFQ : F < Q) (h1 : Q + 2 < c) :
    (xfam P F Q u).bet c = 1 ∧ (xfam P F Q u).call c = 0 ∧ (xfam P F Q u).fold c = 0 := by
  simp only [xfam]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega

lemma xfam_call_lt {c : ℕ} (hc : c < F) : (xfam P F Q u).call c = 0 := by
  simp only [xfam]; split_ifs; rfl

lemma xfam_fold_gt {c : ℕ} (hc : F < c) (hPF : P < F) : (xfam P F Q u).fold c = 0 := by
  simp only [xfam]; split_ifs <;> first | rfl | omega

lemma xfam_bet_mid {c : ℕ} (h1 : P < c) (h2 : c < Q) : (xfam P F Q u).bet c = 0 := by
  simp only [xfam]; split_ifs <;> first | rfl | omega

/-- `xfam P F Q u` is a strategy for `0 ≤ u ≤ 1`. -/
lemma xfam_isFirst (n : ℕ) (hPF : P < F) (hFQ : F < Q) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsFirst n (xfam P F Q u) := by
  intro c _
  simp only [xfam]
  split_ifs <;> first | omega | (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

end xfam

/-! ## `w` in closed form between `P` and `Q` -/

section region

variable {n P F Q : ℕ} {u : ℝ}

/-- For `P < d < F`: `w(d) = Q - 3F + 2d + 2`. -/
lemma ww_PF (hPF : P < F) (hFQ : F < Q) (hQn : Q + 2 ≤ n) {d : ℕ} (h1 : P < d) (h2 : d < F) :
    ww n 1 (xfam P F Q u) d = (Q : ℝ) - 3 * F + 2 * d + 2 := by
  have hK : hi n (xfam P F Q u).call d = u + ((Q - 1 - F : ℕ) : ℝ) + 3 * (1 - u) := by
    unfold hi
    rw [sum_split _ (show d ≤ F - 1 by omega) (show F - 1 ≤ n by omega),
      sum_split _ (show F - 1 ≤ F by omega) (show F ≤ n by omega),
      sum_split _ (show F ≤ Q - 1 by omega) (show Q - 1 ≤ n by omega),
      sum_split _ (show Q - 1 ≤ Q + 2 by omega) hQn,
      sum_piece (xfam P F Q u).call 0 (show d ≤ F - 1 by omega)
        (fun c h1 h2 => xfam_call_lt (by omega)),
      sum_piece (xfam P F Q u).call u (show F - 1 ≤ F by omega)
        (fun c h1 h2 => by rw [show c = F by omega]; exact (xfam_F hPF hFQ).2.1),
      sum_piece (xfam P F Q u).call 1 (show F ≤ Q - 1 by omega)
        (fun c h1 h2 => (xfam_FQ hPF (by omega) (by omega)).2.1),
      sum_piece (xfam P F Q u).call (1 - u) (show Q - 1 ≤ Q + 2 by omega)
        (fun c h1 h2 => (xfam_Q hPF hFQ (by omega) (by omega)).2.1),
      sum_piece (xfam P F Q u).call 0 hQn
        (fun c h1 h2 => (xfam_gt_Q hPF hFQ (by omega)).2.1)]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hL : lo (xfam P F Q u).call d = 0 := by
    rw [lo_eq, sum_piece (xfam P F Q u).call 0 (Nat.zero_le _)
      (fun c h1 h2 => xfam_call_lt (by omega))]
    ring
  have hF : hi n (xfam P F Q u).fold d = ((F - 1 - d : ℕ) : ℝ) + (1 - u) := by
    unfold hi
    rw [sum_split _ (show d ≤ F - 1 by omega) (show F - 1 ≤ n by omega),
      sum_split _ (show F - 1 ≤ F by omega) (show F ≤ n by omega),
      sum_piece (xfam P F Q u).fold 1 (show d ≤ F - 1 by omega)
        (fun c h1 h2 => (xfam_PF (by omega) (by omega) hFQ).2.2),
      sum_piece (xfam P F Q u).fold (1 - u) (show F - 1 ≤ F by omega)
        (fun c h1 h2 => by rw [show c = F by omega]; exact (xfam_F hPF hFQ).2.2),
      sum_piece (xfam P F Q u).fold 0 (show F ≤ n by omega)
        (fun c h1 h2 => xfam_fold_gt (by omega) hPF)]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
    ring
  unfold ww
  rw [hK, hL, hF]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
  ring

/-- For `F < d < Q`: `w(d) = Q + F - 2d + 3 - 4u`. -/
lemma ww_FQ (hPF : P < F) (hFQ : F < Q) (hQn : Q + 2 ≤ n) {d : ℕ} (h1 : F < d) (h2 : d < Q) :
    ww n 1 (xfam P F Q u) d = (Q : ℝ) + F - 2 * d + 3 - 4 * u := by
  have hK : hi n (xfam P F Q u).call d = ((Q - 1 - d : ℕ) : ℝ) + 3 * (1 - u) := by
    unfold hi
    rw [sum_split _ (show d ≤ Q - 1 by omega) (show Q - 1 ≤ n by omega),
      sum_split _ (show Q - 1 ≤ Q + 2 by omega) hQn,
      sum_piece (xfam P F Q u).call 1 (show d ≤ Q - 1 by omega)
        (fun c h1 h2 => (xfam_FQ hPF (by omega) (by omega)).2.1),
      sum_piece (xfam P F Q u).call (1 - u) (show Q - 1 ≤ Q + 2 by omega)
        (fun c h1 h2 => (xfam_Q hPF hFQ (by omega) (by omega)).2.1),
      sum_piece (xfam P F Q u).call 0 hQn
        (fun c h1 h2 => (xfam_gt_Q hPF hFQ (by omega)).2.1)]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hL : lo (xfam P F Q u).call d = u + ((d - 1 - F : ℕ) : ℝ) := by
    rw [lo_eq, sum_split _ (show 0 ≤ F - 1 by omega) (show F - 1 ≤ d - 1 by omega),
      sum_split _ (show F - 1 ≤ F by omega) (show F ≤ d - 1 by omega),
      sum_piece (xfam P F Q u).call 0 (show 0 ≤ F - 1 by omega)
        (fun c h1 h2 => xfam_call_lt (by omega)),
      sum_piece (xfam P F Q u).call u (show F - 1 ≤ F by omega)
        (fun c h1 h2 => by rw [show c = F by omega]; exact (xfam_F hPF hFQ).2.1),
      sum_piece (xfam P F Q u).call 1 (show F ≤ d - 1 by omega)
        (fun c h1 h2 => (xfam_FQ hPF (by omega) (by omega)).2.1)]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
    ring
  have hF : hi n (xfam P F Q u).fold d = 0 := by
    unfold hi
    rw [sum_piece (xfam P F Q u).fold 0 (show d ≤ n by omega)
      (fun c h1 h2 => xfam_fold_gt (by omega) hPF)]
    ring
  unfold ww
  rw [hK, hL, hF]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
  ring

/-- The bets up to a card `d` with `P < d < Q` sum to `P - 1 + u`. -/
lemma bets_low (hPF : P < F) (hP : 1 ≤ P) {d : ℕ} (h1 : P < d) (h2 : d < Q) :
    ∑ c ∈ Icc 1 d, (xfam P F Q u).bet c = ((P : ℝ) - 1) + u := by
  rw [Icc_eq, sum_split _ (show 0 ≤ P - 1 by omega) (show P - 1 ≤ d by omega),
    sum_split _ (show P - 1 ≤ P by omega) (show P ≤ d by omega),
    sum_piece (xfam P F Q u).bet 1 (show 0 ≤ P - 1 by omega)
      (fun c h1 h2 => (xfam_lt_P (by omega) hPF).1),
    sum_piece (xfam P F Q u).bet u (show P - 1 ≤ P by omega)
      (fun c h1 h2 => by rw [show c = P by omega]; exact (xfam_P hPF).1),
    sum_piece (xfam P F Q u).bet 0 (show P ≤ d by omega)
      (fun c h1 h2 => xfam_bet_mid (by omega) (by omega))]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_one]
  ring

/-- The bets above a card `d` with `P < d < Q` sum to `3u + n - Q - 2`. -/
lemma bets_high (hPF : P < F) (hFQ : F < Q) (hQn : Q + 2 ≤ n) {d : ℕ} (h1 : P < d)
    (h2 : d < Q) : ∑ c ∈ Ioc d n, (xfam P F Q u).bet c = 3 * u + ((n : ℝ) - Q - 2) := by
  rw [sum_split _ (show d ≤ Q - 1 by omega) (show Q - 1 ≤ n by omega),
    sum_split _ (show Q - 1 ≤ Q + 2 by omega) hQn,
    sum_piece (xfam P F Q u).bet 0 (show d ≤ Q - 1 by omega)
      (fun c h1 h2 => xfam_bet_mid (by omega) (by omega)),
    sum_piece (xfam P F Q u).bet u (show Q - 1 ≤ Q + 2 by omega)
      (fun c h1 h2 => (xfam_Q hPF hFQ (by omega) (by omega)).1),
    sum_piece (xfam P F Q u).bet 1 hQn
      (fun c h1 h2 => (xfam_gt_Q hPF hFQ (by omega)).1)]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

end region

/-! ## The conditions `CondB` for `xfam P F Q u` -/

/-- For cards `1 ≤ P < d₁ < F < d₂ < Q` with `Q + 2 ≤ n`, `n + 1 = Q + 3P` (so that the value bets
are three times the bluffs), `Q + F = 2d₂` and `0 ≤ w(d₁) = Q - 3F + 2d₁ + 2 ≤ 2` (zero if
`φ > 0`), and with `ψ = 0`, the strategy `xfam P F Q u` satisfies the conditions `CondB` of
Lemma `lem:optimal` if and only if `w(d₂) = 3 - 4u ≥ 0 ≥ w(d₂ + 1) = 2 - 4u - K(d₂ + 1)`. -/
theorem condB_xfam_iff {n P F Q : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h1 : 1 ≤ P)
    (hP : P < dc1 n (1 : ℝ)) (hF1 : dc1 n (1 : ℝ) < F) (hF2 : F < dc2 n (1 : ℝ))
    (hQ : dc2 n (1 : ℝ) < Q) (hn : Q + 2 ≤ n) (hcount : n + 1 = Q + 3 * P)
    (hA1 : 3 * F ≤ Q + 2 * dc1 n (1 : ℝ) + 2) (hA2 : Q + 2 * dc1 n (1 : ℝ) ≤ 3 * F)
    (hphi : Int.fract (mu n (1 : ℝ)) ≠ 0 → Q + 2 * dc1 n (1 : ℝ) + 2 = 3 * F)
    (hpsi : Int.fract (nu n (1 : ℝ)) = 0) (hd2 : Q + F = 2 * dc2 n (1 : ℝ)) :
    CondB n 1 (xfam P F Q u) ↔
      0 ≤ 3 - 4 * u ∧ 2 - 4 * u - (xfam P F Q u).call (dc2 n (1 : ℝ) + 1) ≤ 0 := by
  set d1 := dc1 n (1 : ℝ) with hd1
  set d2 := dc2 n (1 : ℝ) with hd2'
  have hPF : P < F := by omega
  have hFQ : F < Q := by omega
  have hx := xfam_isFirst (u := u) n hPF hFQ hu0 hu1
  have hd2r : (Q : ℝ) + F = 2 * d2 := by exact_mod_cast hd2
  have hw2 : ww n 1 (xfam P F Q u) d2 = 3 - 4 * u := by
    rw [ww_FQ hPF hFQ hn hF2 hQ]; linarith
  have hw21 : ww n 1 (xfam P F Q u) (d2 + 1) =
      2 - 4 * u - (xfam P F Q u).call (d2 + 1) := by
    rw [ww_step n _ (by omega) (by omega), hw2, xfam_fold_gt (by omega) hPF,
      (xfam_FQ hPF hF2 hQ).2.1]
    ring
  constructor
  · intro hB
    refine ⟨hw2 ▸ hB.w_mid d2 (by omega) le_rfl, hw21 ▸ hB.w_high (d2 + 1) (by omega) (by omega)⟩
  · rintro ⟨h2a, h2b⟩
    have hw1 : ww n 1 (xfam P F Q u) d1 = (Q : ℝ) - 3 * F + 2 * d1 + 2 := ww_PF hPF hFQ hn hP hF1
    have hA1r : (3 * F : ℝ) ≤ Q + 2 * d1 + 2 := by exact_mod_cast hA1
    have hA2r : (Q : ℝ) + 2 * d1 ≤ 3 * F := by exact_mod_cast hA2
    refine ⟨fun c _ hc => xfam_call_lt (by omega), fun _ => xfam_call_lt (by omega),
      fun c h1 h2 => xfam_bet_mid (by omega) (by omega), xfam_bet_mid (by omega) (by omega),
      fun _ => xfam_fold_gt (by omega) hPF, fun c h1 _ => xfam_fold_gt (by omega) hPF, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · -- the value bets are three times the bluffs
      unfold bH bL
      rw [bets_high hPF hFQ hn (by omega) hQ, bets_low hPF h1 hP (by omega)]
      have : (n : ℝ) + 1 = Q + 3 * P := by exact_mod_cast hcount
      linarith
    · -- `w ≤ 0` below `d₁`
      intro d hd1' hdd
      have hstep : ww n 1 (xfam P F Q u) d1 = ww n 1 (xfam P F Q u) (d1 - 1) + 2 := by
        have := ww_step n (xfam P F Q u) (d := d1 - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ d1)] at this
        rw [this, xfam_call_lt (by omega), xfam_call_lt (by omega),
          (xfam_PF hP hF1 hFQ).2.2]
        ring
      refine (le_of_steps_up (ww n 1 (xfam P F Q u)) (a := 1) (b := d1 - 1) (fun e he1 he2 => ?_)
        d hd1' (by omega)).trans (by linarith)
      rw [ww_step n _ he1 (by omega), xfam_call_lt (by omega), xfam_call_lt (by omega)]
      linarith [(hx (e + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).2.2.1]
    · -- `w ≥ 0` from `d₁` to `d₂`
      intro d hd1' hd2''
      have hd2le : (d2 : ℝ) ≤ d2 := le_rfl
      rcases lt_trichotomy d F with h | h | h
      · rw [ww_PF hPF hFQ hn (by omega) h]
        have : (d1 : ℝ) ≤ d := by exact_mod_cast hd1'
        linarith
      · rw [h]
        have hs := ww_step n (xfam P F Q u) (d := F) (by omega) (by omega)
        rw [ww_FQ hPF hFQ hn (by omega) (by omega), xfam_fold_gt (by omega) hPF,
          (xfam_F hPF hFQ).2.1, (xfam_FQ hPF (by omega) (by omega)).2.1] at hs
        have : ((F + 1 : ℕ) : ℝ) ≤ d2 := by exact_mod_cast hF2
        push_cast at hs this
        linarith
      · rw [ww_FQ hPF hFQ hn h (by omega)]
        have : (d : ℝ) ≤ d2 := by exact_mod_cast hd2''
        linarith
    · -- `w ≤ 0` above `d₂`
      intro d hd hdn
      refine (le_of_steps_down (ww n 1 (xfam P F Q u)) (a := d2 + 1) (b := n)
        (fun e he1 he2 => ?_) d (by omega) hdn).trans (hw21 ▸ h2b)
      rw [ww_step n _ (by omega) he2, xfam_fold_gt (by omega) hPF]
      linarith [(hx e (mem_Icc.2 ⟨by omega, by omega⟩)).2.1,
        (hx (e + 1) (mem_Icc.2 ⟨by omega, by omega⟩)).2.1]
    · intro hm
      rw [hw1]
      have : (Q : ℝ) + 2 * d1 + 2 = 3 * F := by exact_mod_cast hphi hm.ne'
      linarith
    · intro hm
      exact absurd hpsi hm.ne'

/-! ## The decks `n ≡ 15` and `n ≡ 7 (mod 18)` -/

lemma n0_one : n0 (1 : ℝ) = 7 := by norm_num [n0]

lemma mu_one (n : ℕ) : mu n (1 : ℝ) = ((n : ℝ) - 1) / 6 := by unfold mu; ring

lemma nu_one (n : ℕ) : nu n (1 : ℝ) = ((n : ℝ) - 1) / 2 := by unfold nu; ring

/-- For `n = 18ℓ + 15`: `d₁ = 3ℓ + 3`, `d₂ = 9ℓ + 8`, `φ = 1/3` and `ψ = 0`. -/
lemma cards15 {n : ℕ} (h : n % 18 = 15) :
    dc1 n (1 : ℝ) = 3 * (n / 18) + 3 ∧ dc2 n (1 : ℝ) = 9 * (n / 18) + 8 ∧
      Int.fract (mu n (1 : ℝ)) = 1 / 3 ∧ Int.fract (nu n (1 : ℝ)) = 0 := by
  set ℓ := n / 18 with hℓ
  have hn : n = 18 * ℓ + 15 := by omega
  have hnr : (n : ℝ) = 18 * ℓ + 15 := by rw [hn]; push_cast; ring
  have hmu : mu n (1 : ℝ) = ((3 * ℓ + 2 : ℕ) : ℝ) + 1 / 3 := by
    rw [mu_one, hnr]; push_cast; ring
  have hnu : nu n (1 : ℝ) = ((9 * ℓ + 7 : ℕ) : ℝ) := by rw [nu_one, hnr]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ⌊mu n (1 : ℝ)⌋₊ = 3 * ℓ + 2 := by
      rw [hmu, Nat.floor_eq_iff (by positivity)]; constructor <;> push_cast <;> linarith
    unfold dc1; omega
  · unfold dc2; rw [hnu, Nat.floor_natCast]; omega
  · rw [hmu, Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, (3 * ℓ + 2 : ℕ), by push_cast; ring⟩
  · rw [hnu, Int.fract_natCast]

/-- For `n = 18ℓ + 7`: `d₁ = 3ℓ + 2`, `d₂ = 9ℓ + 4` and `φ = ψ = 0`. -/
lemma cards7 {n : ℕ} (h : n % 18 = 7) :
    dc1 n (1 : ℝ) = 3 * (n / 18) + 2 ∧ dc2 n (1 : ℝ) = 9 * (n / 18) + 4 ∧
      Int.fract (mu n (1 : ℝ)) = 0 ∧ Int.fract (nu n (1 : ℝ)) = 0 := by
  set ℓ := n / 18 with hℓ
  have hn : n = 18 * ℓ + 7 := by omega
  have hnr : (n : ℝ) = 18 * ℓ + 7 := by rw [hn]; push_cast; ring
  have hmu : mu n (1 : ℝ) = ((3 * ℓ + 1 : ℕ) : ℝ) := by rw [mu_one, hnr]; push_cast; ring
  have hnu : nu n (1 : ℝ) = ((9 * ℓ + 3 : ℕ) : ℝ) := by rw [nu_one, hnr]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dc1; rw [hmu, Nat.floor_natCast]
  · unfold dc2; rw [hnu, Nat.floor_natCast]; omega
  · rw [hmu, Int.fract_natCast]
  · rw [hnu, Int.fract_natCast]

/-- `x(u)` is a strategy of the first player for `0 ≤ u ≤ 1`, for every `n`. -/
theorem xu_isFirst (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : IsFirst n (xu n u) := by
  unfold xu
  split_ifs
  · exact xfam_isFirst n (by omega) (by omega) hu0 hu1
  · exact xfam_isFirst n (by omega) (by omega) hu0 hu1

lemma coinFam_play {K : Type*} [Field K] {P F Q : ℕ} (hPF : P < F) (hFQ : F < Q) (p : K) :
    (coinFam P F Q).play p = xfam P F Q p := by
  simp only [CoinFirst.play, coinFam, xfam, First.mk.injEq]
  refine ⟨funext fun c => ?_, funext fun c => ?_, funext fun c => ?_⟩ <;>
    split_ifs <;> simp only [Coin.val] <;> first | omega | ring

/-- The coin strategy `xuCoin n` plays `x(p)` when the coin lands heads with probability `p`. -/
theorem xuCoin_play {K : Type*} [Field K] (n : ℕ) (p : K) : (xuCoin n).play p = xu n p := by
  unfold xuCoin xu
  split_ifs
  · exact coinFam_play (by omega) (by omega) p
  · exact coinFam_play (by omega) (by omega) p

/-- For `n ≡ 7, 15 (mod 18)` and `n ≥ 7`, `x(u)` is optimal if and only if
`w(d₂) = 3 - 4u ≥ 0 ≥ w(d₂ + 1) = 2 - 4u - K(d₂ + 1)`. -/
theorem optX_xu_iff {n : ℕ} (h : n % 18 = 15 ∨ n % 18 = 7) (h7 : 7 ≤ n) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    OptX n 1 (xu n u) ↔ 0 ≤ 3 - 4 * u ∧ 2 - 4 * u - (xu n u).call (dc2 n (1 : ℝ) + 1) ≤ 0 := by
  rw [KNGaps.KuhnAll.BAux.optX_iff one_pos (by rw [n0_one]; exact_mod_cast h7)
    (xu_isFirst n hu0 hu1)]
  rcases h with h | h
  · obtain ⟨c1, c2, f1, f2⟩ := cards15 h
    simp only [xu, h, ↓reduceIte]
    exact condB_xfam_iff hu0 hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) f2 (by omega)
  · obtain ⟨c1, c2, f1, f2⟩ := cards7 h
    simp only [xu, show n % 18 ≠ 15 by omega, ↓reduceIte]
    exact condB_xfam_iff hu0 hu1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun h' => absurd f1 h') f2 (by omega)

/-- **Lemma `lem:families`.** For the bet 1: if `n ≡ 15 (mod 18)`, or `n ≡ 7 (mod 18)` and
`n ≥ 25`, the strategy `x(u)` is optimal if and only if `1/4 ≤ u ≤ 3/4`; for `n = 7`, if and only
if `1/3 ≤ u ≤ 3/4`. -/
theorem lem_families : LemFamilies := by
  refine ⟨fun n hn u hu0 hu1 => ?_, fun u hu0 hu1 => ?_⟩
  · have h7 : 7 ≤ n := by omega
    rw [optX_xu_iff (by omega) h7 hu0 hu1]
    have hc : (xu n u).call (dc2 n (1 : ℝ) + 1) = 1 := by
      rcases hn with h | ⟨h, h25⟩
      · rw [(cards15 h).2.1]; simp only [xu, h, ↓reduceIte]
        exact (xfam_FQ (by omega) (by omega) (by omega)).2.1
      · rw [(cards7 h).2.1]; simp only [xu, show n % 18 ≠ 15 by omega, ↓reduceIte]
        exact (xfam_FQ (by omega) (by omega) (by omega)).2.1
    rw [hc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [optX_xu_iff (by norm_num) le_rfl hu0 hu1]
    have hc : (xu 7 u).call (dc2 7 (1 : ℝ) + 1) = 1 - u := by
      rw [(cards7 (n := 7) (by norm_num)).2.1]; simp only [xu]; norm_num
      exact (xfam_Q (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    rw [hc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end LimRand.Families

#print axioms LimRand.Families.lem_families
#print axioms LimRand.Families.xuCoin_play
#print axioms LimRand.Families.xu_isFirst
