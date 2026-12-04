import KuhnLean.VNOpen.ScanA

/-!
# The largest probability with which a good strategy bids low and then sees

Proposition `oq:prop:scan` and Table `oq:tab:scan` of the paper, in the chapters on the game with
simultaneous bids and `S` hands: for `a / b ∈ {3, 2, 3/2, 5/2, 4}` some good strategy bids low and
then sees with positive probability, and the largest such probability is, from `S = 2` on, periodic
in `S`, with the periods and values of the table. This is proved for every `S ≥ 1`, as the paper
states it, and for all real bids with one of these ratios. (The file `ScanB.lean` proves the first
statement, that some good strategy sees with positive probability, for all bids `a > b > 0` and all
`S ≥ 1`.)

* `scanRows`: the table; `ScanRow.value`: its value for `S ≥ 2` hands.
* `prop_scan`: the proposition, with the largest probability as an `IsGreatest`.
* `largestSee`, `prop_scan_period`: the largest probability as a function of the bids and `S`;
  from `S = 2` on the numbers of values in the rows of the table are its least periods.

The proof is by duality of linear programmes. For each residue class of `S` modulo the period the
lists of `ScanAux` below give a good strategy that sees with the probability of the table (checked
with `Cert.Ok.isGood`) and, if this probability is less than `1`, weights on the hands and actions
which show that every good strategy sees with at most this probability (`Cert.Ok.sum_see_le`).
Both consist of `p` pairs of hands at the bottom, some special hands, and `N` hands at the top
that always bid high, and their conditions depend on `p` and `N` only through `2 b p - (a - b) N`.
So they remain valid when `kp` pairs and `np` hands at the top are added, if
`2 b kp = (a - b) np`: this is the reason for the period, which is `2 kp + np`, and the conditions
are checked once for each residue class.
-/

open Finset

namespace VNOpen.Sim

/-- A row of Table `oq:tab:scan`: the ratio `a / b` in lowest terms, and the largest probability
with which a good strategy bids low and then sees, for `S = 2, 3, …` hands over one period. The
period is the number of values. -/
structure ScanRow where
  /-- the numerator of the ratio -/
  a : ℕ
  /-- the denominator of the ratio -/
  b : ℕ
  /-- the values from `S = 2` on -/
  vals : List ℚ

/-- Table `oq:tab:scan`. -/
def scanRows : List ScanRow :=
  [⟨3, 1, [1, 3/8, 1/8]⟩,
   ⟨2, 1, [1, 1/3, 2/3, 1]⟩,
   ⟨3, 2, [1/2, 1, 2/5, 4/5, 1, 1]⟩,
   ⟨5, 2, [1, 8/21, 1, 2/3, 2/7, 4/7, 4/21, 1/2, 10/21, 2/21]⟩,
   ⟨4, 1, [1, 1, 1/3, 1/5, 1/15, 2/3, 4/15, 2/15]⟩]

/-- The value that a row of the table gives for `S ≥ 2` hands. -/
def ScanRow.value (r : ScanRow) (S : ℕ) : ℚ := r.vals.getD ((S - 2) % r.vals.length) 0

/-- The probabilities with which a good strategy bids low and then sees with some hand. -/
def seeProbs (a b : ℝ) (S : ℕ) : Set ℝ :=
  {x | ∃ ρ s, IsGood a b S ρ ∧ s < S ∧ x = ρ s .see}

/-- The largest probability with which a good strategy bids low and then sees. -/
noncomputable def largestSee (a b : ℝ) (S : ℕ) : ℝ := sSup (seeProbs a b S)

namespace ScanAux

/-! ## Residue classes -/

/-- Weights for a residue class of numbers of hands: those of a good strategy, the last of whose
special hands bids low and sees with the largest probability, and those that show that no good
strategy does so with a larger probability, with the constant `c` of `Cert.Ok` (none if the
probability is `1`). -/
structure Cls where
  /-- the good strategy -/
  pri : Cert
  /-- the bound for all good strategies -/
  dual : Option (ℤ × Cert)
  deriving Inhabited

/-- The bound `v` holds for the class of the number `S₀` of hands. -/
def DualOk (A B : ℤ) (S₀ : ℕ) (v : ℚ) : Option (ℤ × Cert) → Prop
  | none => v = 1
  | some (c, D) => 0 < c ∧ D.size = S₀ ∧ D.Ok A B c v

instance (A B : ℤ) (S₀ : ℕ) (v : ℚ) : (o : Option (ℤ × Cert)) → Decidable (DualOk A B S₀ v o)
  | none => inferInstanceAs (Decidable (v = 1))
  | some (c, D) => inferInstanceAs (Decidable (0 < c ∧ D.size = S₀ ∧ D.Ok A B c v))

/-- The weights are those of a good strategy that sees with probability `v`, and of a bound `v`,
for the class of the number `S₀` of hands. -/
def Cls.Ok (A B : ℤ) (S₀ : ℕ) (v : ℚ) (x : Cls) : Prop :=
  x.pri.Ok A B 0 0 ∧ x.pri.size = S₀ ∧ 0 < x.pri.sp.length ∧
  (x.pri.get (x.pri.sp.length - 1)).2.1 * v.den = x.pri.M * v.num ∧ DualOk A B S₀ v x.dual

instance (A B : ℤ) (S₀ : ℕ) (v : ℚ) (x : Cls) : Decidable (x.Ok A B S₀ v) := by
  unfold Cls.Ok; infer_instance

/-- **One finite check settles a residue class**, whose modulus is `2 kp + np` with
`2 b kp = (a - b) np`. -/
theorem Cls.sound {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) {S₀ : ℕ} {v : ℚ} {x : Cls}
    (h : x.Ok A B S₀ v) {kp np : ℕ} (hk : 2 * B * kp = (A - B) * np) (k : ℕ) {S : ℕ}
    (hS : S = S₀ + (2 * kp + np) * k) : IsGreatest (seeProbs A B S) (v : ℝ) := by
  obtain ⟨hp, hsize, hlen, hv, hd⟩ := h
  have hden : (0 : ℝ) < v.den := by exact_mod_cast v.den_pos
  have hvr : (v : ℝ) = v.num / v.den := Rat.cast_def v
  have key : ∀ C : Cert, C.size = S₀ →
      2 * B * ((C.p + kp * k : ℕ) : ℤ) - (A - B) * ((C.N + np * k : ℕ) : ℤ) =
        2 * B * C.p - (A - B) * C.N ∧
      S = 2 * (C.p + kp * k) + (C.sp.length + (C.N + np * k)) := by
    intro C hC
    refine ⟨by push_cast; linear_combination (k : ℤ) * hk, ?_⟩
    rw [hS, ← hC]; unfold Cert.size; ring
  constructor
  · obtain ⟨k1, k2⟩ := key x.pri hsize
    refine ⟨_, 2 * (x.pri.p + kp * k) + (x.pri.sp.length - 1), hp.isGood hA hB k1 k2, by omega, ?_⟩
    have hM : (0 : ℝ) < x.pri.M := by exact_mod_cast hp.1
    rw [Cert.strat_see, hvr, eq_comm, inv_mul_eq_div, div_eq_div_iff hM.ne' hden.ne']
    rw [mul_comm (v.num : ℝ)]
    exact_mod_cast hv
  · rintro _ ⟨ρ, s, hρ, hs, rfl⟩
    have hle1 : ρ s .see ≤ 1 := by
      rw [← (hρ.1 s hs).2]
      exact single_le_sum (f := ρ s) (fun i _ => (hρ.1 s hs).1 i) (mem_univ _)
    rcases hx : x.dual with _ | ⟨c, D⟩
    · rw [hx] at hd
      have : v = 1 := hd
      rw [this]; exact_mod_cast hle1
    · rw [hx] at hd
      obtain ⟨hc, hDsize, hDok⟩ : 0 < c ∧ D.size = S₀ ∧ D.Ok A B c v := hd
      obtain ⟨k1, k2⟩ := key D hDsize
      refine le_trans ?_ (hDok.sum_see_le hA hB hc k1 k2 (by omega) hρ)
      exact single_le_sum (f := fun t => ρ t .see)
        (fun t ht => (hρ.1 t (mem_range.1 ht)).1 .see) (mem_range.2 hs)

/-- Only the ratio of the bids matters. -/
lemma seeProbs_smul {c : ℝ} (hc : 0 < c) (a b : ℝ) (S : ℕ) :
    seeProbs (c * a) (c * b) S = seeProbs a b S := by
  unfold seeProbs
  simp_rw [isGood_smul hc]

/-- One row of the table, for the ratio `A / B`. -/
theorem row_sound {A B kp np : ℕ} (hB : 0 < B) (hk : 2 * (B : ℤ) * kp = ((A : ℤ) - B) * np)
    {vals : List ℚ} (hlen : vals.length = 2 * kp + np) (hpos : 0 < vals.length) {cls : List Cls}
    (hcls : ∀ i < vals.length, (cls.getD i default).Ok (A : ℤ) (B : ℤ) (i + 2) (vals.getD i 0))
    {a b : ℝ} (hb : 0 < b) (hab : a / b = A / B) {S : ℕ} (hS : 2 ≤ S) :
    IsGreatest (seeProbs a b S) ((vals.getD ((S - 2) % vals.length) 0 : ℚ) : ℝ) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have e1 : a = b / B * A := by
    rw [div_eq_div_iff hb.ne' hBr.ne'] at hab
    field_simp; linarith
  have e2 : b = b / B * B := by field_simp
  have e3 : seeProbs a b S = seeProbs (b / B * A) (b / B * B) S := by rw [← e1, ← e2]
  rw [e3, seeProbs_smul (div_pos hb hBr)]
  have h := Cls.sound (Int.natCast_nonneg A) (Int.natCast_nonneg B)
    (hcls _ (Nat.mod_lt (S - 2) hpos)) hk ((S - 2) / vals.length) (S := S) ?_
  · simpa using h
  · rw [← hlen]
    have := Nat.mod_add_div (S - 2) vals.length
    omega

/-!
## The certificates

In a `Cert`, `⟨p, N, M, h₀, h₁, [(x₁, x₂, x₃), …]⟩` stands for `p` pairs of hands that bid high
with the weights `h₀` and `h₁` and otherwise bid low and pass, special hands that bid high, bid
low and see, and bid low and pass with the weights `x₁`, `x₂` and `x₃`, and `N` hands that always
bid high; the total weight of each hand is `M`. The number of hands is the first number `S ≥ 2` of
its residue class: the entries of each list belong to `S = 2, 3, …`.
-/

/-- The certificates for the ratio `3`. -/
def cls31 : List Cls :=
  [⟨⟨0, 0, 4, 1, 1, [(0, 0, 4), (0, 4, 0)]⟩,
    none⟩,
   ⟨⟨1, 0, 8, 2, 2, [(5, 3, 0)]⟩,
    some (8, ⟨0, 1, 16, 5, 3, [(5, 0, 11), (0, 4, 12)]⟩)⟩,
   ⟨⟨0, 0, 8, 2, 2, [(2, 0, 6), (0, 0, 8), (6, 0, 2), (7, 1, 0)]⟩,
    some (8, ⟨0, 1, 32, 9, 7, [(9, 0, 23), (0, 0, 32), (20, 4, 8)]⟩)⟩]

/-- The certificates for the ratio `2`. -/
def cls21 : List Cls :=
  [⟨⟨0, 0, 3, 0, 2, [(0, 0, 3), (0, 3, 0)]⟩,
    none⟩,
   ⟨⟨1, 0, 3, 0, 2, [(2, 1, 0)]⟩,
    some (3, ⟨0, 1, 9, 1, 5, [(1, 0, 8), (3, 3, 3)]⟩)⟩,
   ⟨⟨1, 1, 3, 1, 1, [(1, 2, 0)]⟩,
    some (3, ⟨0, 2, 9, 4, 2, [(4, 0, 5), (0, 3, 6)]⟩)⟩,
   ⟨⟨1, 2, 3, 2, 0, [(0, 3, 0)]⟩,
    none⟩]

/-- The certificates for the ratio `3/2`. -/
def cls32 : List Cls :=
  [⟨⟨0, 1, 10, 8, 0, [(5, 5, 0)]⟩,
    some (10, ⟨0, 1, 20, 11, 5, [(5, 10, 5)]⟩)⟩,
   ⟨⟨0, 1, 5, 1, 3, [(1, 0, 4), (0, 5, 0)]⟩,
    none⟩,
   ⟨⟨1, 1, 5, 0, 4, [(3, 2, 0)]⟩,
    some (10, ⟨0, 2, 25, 4, 16, [(4, 0, 21), (10, 10, 5)]⟩)⟩,
   ⟨⟨1, 2, 5, 1, 3, [(1, 4, 0)]⟩,
    some (15, ⟨0, 3, 25, 11, 9, [(11, 0, 14), (0, 15, 10)]⟩)⟩,
   ⟨⟨1, 3, 5, 2, 2, [(0, 5, 0)]⟩,
    none⟩,
   ⟨⟨1, 4, 5, 3, 1, [(0, 5, 0)]⟩,
    none⟩]

/-- The certificates for the ratio `5/2`. -/
def cls52 : List Cls :=
  [⟨⟨0, 0, 7, 1, 3, [(0, 0, 7), (0, 7, 0)]⟩,
    none⟩,
   ⟨⟨1, 0, 21, 3, 9, [(13, 8, 0)]⟩,
    some (168, ⟨0, 1, 147, 37, 47, [(37, 0, 110), (7, 56, 84)]⟩)⟩,
   ⟨⟨0, 1, 7, 3, 1, [(3, 0, 4), (0, 0, 7), (0, 7, 0)]⟩,
    none⟩,
   ⟨⟨1, 1, 21, 0, 12, [(0, 0, 21), (7, 14, 0)]⟩,
    some (12, ⟨1, 2, 7, 4, 0, [(0, 4, 3)]⟩)⟩,
   ⟨⟨2, 1, 7, 0, 4, [(5, 2, 0)]⟩,
    some (42, ⟨1, 2, 49, 4, 24, [(4, 0, 45), (14, 14, 21)]⟩)⟩,
   ⟨⟨2, 2, 7, 3, 1, [(3, 4, 0)]⟩,
    some (21, ⟨1, 3, 49, 23, 5, [(23, 0, 26), (0, 7, 42)]⟩)⟩,
   ⟨⟨1, 2, 21, 9, 3, [(9, 0, 12), (0, 0, 21), (15, 0, 6), (17, 4, 0)]⟩,
    some (84, ⟨1, 3, 147, 71, 13, [(71, 0, 76), (0, 0, 147), (77, 28, 42)]⟩)⟩,
   ⟨⟨2, 3, 14, 4, 4, [(0, 0, 14), (7, 7, 0)]⟩,
    some (12, ⟨2, 3, 21, 0, 12, [(0, 0, 21), (11, 4, 6)]⟩)⟩,
   ⟨⟨3, 3, 21, 6, 6, [(11, 10, 0)]⟩,
    some (42, ⟨2, 4, 49, 18, 10, [(18, 0, 31), (0, 14, 35)]⟩)⟩,
   ⟨⟨2, 3, 21, 6, 6, [(6, 0, 15), (0, 0, 21), (18, 0, 3), (19, 2, 0)]⟩,
    some (42, ⟨2, 4, 147, 46, 38, [(46, 0, 101), (0, 0, 147), (112, 14, 21)]⟩)⟩]

/-- The certificates for the ratio `4`. -/
def cls41 : List Cls :=
  [⟨⟨0, 0, 5, 2, 0, [(0, 0, 5), (0, 5, 0)]⟩,
    none⟩,
   ⟨⟨0, 0, 5, 0, 2, [(0, 0, 5), (0, 0, 5), (0, 5, 0)]⟩,
    none⟩,
   ⟨⟨1, 0, 15, 0, 6, [(0, 0, 15), (10, 5, 0)]⟩,
    some (15, ⟨1, 1, 15, 5, 1, [(0, 5, 10)]⟩)⟩,
   ⟨⟨2, 0, 5, 0, 2, [(4, 1, 0)]⟩,
    some (15, ⟨1, 1, 25, 1, 9, [(1, 0, 24), (5, 5, 15)]⟩)⟩,
   ⟨⟨1, 0, 15, 0, 6, [(0, 0, 15), (0, 0, 15), (12, 0, 3), (14, 1, 0)]⟩,
    some (15, ⟨1, 1, 75, 1, 29, [(1, 0, 74), (0, 0, 75), (55, 5, 15)]⟩)⟩,
   ⟨⟨2, 1, 15, 3, 3, [(0, 0, 15), (5, 10, 0)]⟩,
    some (3, ⟨2, 2, 5, 2, 0, [(0, 1, 4)]⟩)⟩,
   ⟨⟨3, 1, 15, 3, 3, [(11, 4, 0)]⟩,
    some (15, ⟨2, 2, 25, 6, 4, [(6, 0, 19), (0, 5, 20)]⟩)⟩,
   ⟨⟨2, 1, 15, 3, 3, [(3, 0, 12), (0, 0, 15), (9, 0, 6), (13, 2, 0)]⟩,
    some (30, ⟨2, 2, 75, 17, 13, [(17, 0, 58), (0, 0, 75), (35, 10, 30)]⟩)⟩]

/-! ## The case of one hand -/

/-- With one hand, bidding low and seeing is good. -/
lemma isGood_one (a b : ℝ) : IsGood a b 1 (pureS fun _ => Act.see) := by
  refine ⟨isMixed_pureS 1 _, fun σ _ => ?_⟩
  unfold gain
  rw [HandGame.payW_pure1]
  refine div_nonneg (le_of_eq ?_) (by positivity)
  unfold HandGame.tot1
  simp only [sum_range_one, HandGame.pay, sg_self, mul_zero, add_zero]
  rw [sum_act]
  simp only [game]; ring

/-! ## The rows of the table -/

lemma value_pos : ∀ r ∈ scanRows, ∀ i < r.vals.length, 0 < r.vals.getD i 0 := by decide +kernel

lemma vals_pos : ∀ r ∈ scanRows, 0 < r.vals.length := by decide +kernel

lemma no_smaller_period : ∀ r ∈ scanRows, ∀ d < r.vals.length, 0 < d →
    ∃ i < r.vals.length, r.value (i + 2 + d) ≠ r.value (i + 2) := by decide +kernel

/-- The table, for `S ≥ 2`. -/
theorem scan_table {r : ScanRow} (hr : r ∈ scanRows) {a b : ℝ} (hb : 0 < b)
    (hab : a / b = r.a / r.b) {S : ℕ} (hS : 2 ≤ S) :
    IsGreatest (seeProbs a b S) (r.value S : ℝ) := by
  simp only [scanRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact row_sound (kp := 1) (np := 1) (cls := cls31) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hb hab hS
  · exact row_sound (kp := 1) (np := 2) (cls := cls21) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hb hab hS
  · exact row_sound (kp := 1) (np := 4) (cls := cls32) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hb hab hS
  · exact row_sound (kp := 3) (np := 4) (cls := cls52) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hb hab hS
  · exact row_sound (kp := 3) (np := 2) (cls := cls41) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hb hab hS

end ScanAux

open ScanAux

/-- **Proposition `oq:prop:scan` with Table `oq:tab:scan`**, for every `S ≥ 1`. Let `a / b` be one
of the ratios `3`, `2`, `3/2`, `5/2` and `4` of the table. Then some good strategy bids low and then
sees with positive probability, and for `S ≥ 2` the largest probability with which a good strategy
bids low and then sees is the value of the table. (The hands are `0, …, S - 1`.) -/
theorem prop_scan {r : ScanRow} (hr : r ∈ scanRows) {a b : ℝ} (hb : 0 < b)
    (hab : a / b = r.a / r.b) {S : ℕ} (hS : 1 ≤ S) :
    (∃ ρ s, IsGood a b S ρ ∧ s < S ∧ 0 < ρ s .see) ∧
      (2 ≤ S → IsGreatest {x | ∃ ρ s, IsGood a b S ρ ∧ s < S ∧ x = ρ s .see} (r.value S : ℝ)) := by
  refine ⟨?_, fun h2 => scan_table hr hb hab h2⟩
  rcases Nat.eq_or_lt_of_le hS with h1 | h2
  · subst h1
    exact ⟨_, 0, isGood_one a b, zero_lt_one, by simp [pureS]⟩
  · obtain ⟨ρ, s, hρ, hs, h⟩ := (scan_table hr hb hab h2).1
    refine ⟨ρ, s, hρ, hs, ?_⟩
    rw [← h]
    exact_mod_cast value_pos r hr _ (Nat.mod_lt _ (vals_pos r hr))

/-- The largest probability with which a good strategy bids low and then sees. -/
theorem largestSee_eq {r : ScanRow} (hr : r ∈ scanRows) {a b : ℝ} (hb : 0 < b)
    (hab : a / b = r.a / r.b) {S : ℕ} (hS : 2 ≤ S) : largestSee a b S = r.value S :=
  (scan_table hr hb hab hS).csSup_eq

/-- **The periods of Table `oq:tab:scan`.** From `S = 2` on the largest probability with which a
good strategy bids low and then sees has the period of the table, the number of values in the row,
and no smaller period. -/
theorem prop_scan_period {r : ScanRow} (hr : r ∈ scanRows) {a b : ℝ} (hb : 0 < b)
    (hab : a / b = r.a / r.b) :
    (∀ S, 2 ≤ S → largestSee a b (S + r.vals.length) = largestSee a b S) ∧
      ∀ d, 0 < d → (∀ S, 2 ≤ S → largestSee a b (S + d) = largestSee a b S) →
        r.vals.length ≤ d := by
  constructor
  · intro S hS
    rw [largestSee_eq hr hb hab hS, largestSee_eq hr hb hab (by omega)]
    unfold ScanRow.value
    rw [show S + r.vals.length - 2 = S - 2 + r.vals.length by omega, Nat.add_mod_right]
  · intro d hd h
    by_contra hlt
    obtain ⟨i, -, hi⟩ := no_smaller_period r hr d (not_le.1 hlt) hd
    have := h (i + 2) (by omega)
    rw [largestSee_eq hr hb hab (by omega), largestSee_eq hr hb hab (by omega)] at this
    exact hi (by exact_mod_cast this)

end VNOpen.Sim
