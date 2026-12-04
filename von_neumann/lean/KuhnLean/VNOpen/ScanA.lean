import KuhnLean.VNOpen.SimDefs

/-!
# Good strategies that bid low and then see: certificates

Tools for the Proposition `oq:prop:scan` of the paper (file `Scan.lean`).

* `isGood_smul`: multiplying both bids by a positive number does not change the good strategies.
* `cert_bound`: weights `y` on the hands and actions, with the same total `M` at every hand, and a
  slack `w ≥ 0` at every hand give, under the conditions of the theorem, the inequality
  `c * ∑ ρ_see ≤ c * v + (payment to the holder of y from ρ)` for all strategies `ρ`. With `c = 0`
  this says that `y / M` is good; with `c > 0` it bounds the probability of bidding low and then
  seeing under every good strategy `ρ`. This is linear programming duality.
* `vec`: weights of the form that good strategies have: `p` pairs of hands that bid high with two
  alternating weights and otherwise bid low and pass, then finitely many special hands, then `N`
  hands that always bid high.
* `Cert`, `Cert.Ok`, `Cert.Ok.bound`: a finite set of conditions, in whole numbers, under which such
  weights satisfy the hypotheses of `cert_bound`. They depend on `p` and `N` only through
  `2 b p - (a - b) N`, so that one finite check settles a residue class of numbers of hands.
* `Cert.Ok.isGood`, `Cert.Ok.sum_see_le`: the two uses of the certificates.
-/

open Finset

namespace VNOpen.Sim.ScanAux

/-! ## Multiplying the bids by a constant -/

lemma pay_smul (c a b : ℝ) (i j : Act) (x y : ℕ) :
    (game (c * a) (c * b)).pay i j x y = c * (game a b).pay i j x y := by
  cases i <;> cases j <;> simp only [HandGame.pay, game] <;> ring

lemma payW_smul (c a b : ℝ) (S : ℕ) (ρ σ : ℕ → Act → ℝ) :
    (game (c * a) (c * b)).payW wR S ρ σ = c * (game a b).payW wR S ρ σ := by
  unfold HandGame.payW
  simp_rw [pay_smul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  ring

/-- Only the ratio of the bids matters. -/
lemma isGood_smul {c : ℝ} (hc : 0 < c) (a b : ℝ) (S : ℕ) (ρ : ℕ → Act → ℝ) :
    IsGood (c * a) (c * b) S ρ ↔ IsGood a b S ρ := by
  have e : ∀ σ, gain (c * a) (c * b) S ρ σ = c * gain a b S ρ σ := fun σ => by
    unfold gain; rw [payW_smul]; ring
  unfold IsGood
  simp_rw [e, mul_nonneg_iff_of_pos_left hc]

/-! ## Certificates -/

variable {a b : ℝ} {S : ℕ}

/-- Payments are linear in the strategy. -/
lemma payW_mul_left (k : ℝ) (y ρ : ℕ → Act → ℝ) :
    (game a b).payW wR S (fun t i => k * y t i) ρ = k * (game a b).payW wR S y ρ := by
  unfold HandGame.payW
  simp_rw [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => ?_
  ring

variable (a b S) in
/-- The total payment from the hand `s` that sees, less that from the hand `s` that bids high, to
the holder of the weights `y`. -/
noncomputable def D2 (y : ℕ → Act → ℝ) (s : ℕ) : ℝ :=
  (game a b).tot2 wR S y .see s - (game a b).tot2 wR S y .high s

variable (a b S) in
/-- The total payment from the hand `s` that passes, less that from the hand `s` that bids high,
to the holder of the weights `y`. -/
noncomputable def D3 (y : ℕ → Act → ℝ) (s : ℕ) : ℝ :=
  (game a b).tot2 wR S y .pass s - (game a b).tot2 wR S y .high s

/-- **Certificates.** Weights `y` with the total `M` at every hand and a slack `w ≥ 0` at every hand
such that, up to the slack, seeing is worse than bidding high by `c` at least and passing is not
better, against the holder of `y`. If the slack and the weights on the actions that are not best
account for `c * v` at most, then `c` times the probability with which a strategy `ρ` sees, summed
over the hands, is at most `c * v` plus the payment from `ρ` to the holder of `y`. -/
theorem cert_bound (y : ℕ → Act → ℝ) {M c v : ℝ} (hM : 0 < M)
    (hy : ∀ t < S, y t .high + y t .see + y t .pass = M) (w : ℕ → ℝ)
    (h1 : ∀ t < S, 0 ≤ w t) (h2 : ∀ t < S, c ≤ w t + D2 a b S y t)
    (h3 : ∀ t < S, 0 ≤ w t + D3 a b S y t)
    (hs : ∑ t ∈ range S, (M * w t + y t .see * D2 a b S y t + y t .pass * D3 a b S y t) ≤
      M * (c * v))
    {ρ : ℕ → Act → ℝ} (hρ : IsMixed S ρ) :
    c * ∑ t ∈ range S, ρ t .see ≤ c * v + (game a b).payW wR S y ρ := by
  have h0 := payW_self (a := a) (b := b) (S := S) y
  rw [HandGame.payW_eq2] at h0
  simp_rw [sum_act] at h0
  have hu : ∑ t ∈ range S, (w t - (game a b).tot2 wR S y .high t) ≤ c * v := by
    refine le_of_mul_le_mul_left ?_ hM
    calc M * ∑ t ∈ range S, (w t - (game a b).tot2 wR S y .high t)
        = ∑ t ∈ range S, ((M * w t + y t .see * D2 a b S y t + y t .pass * D3 a b S y t) -
            (y t .high * (game a b).tot2 wR S y .high t +
              y t .see * (game a b).tot2 wR S y .see t +
              y t .pass * (game a b).tot2 wR S y .pass t)) := by
          rw [mul_sum]
          refine sum_congr rfl fun t ht => ?_
          have := hy t (mem_range.1 ht)
          unfold D2 D3
          linear_combination (-(game a b).tot2 wR S y .high t) * (- this)
      _ ≤ M * (c * v) := by rw [sum_sub_distrib, h0, sub_zero]; exact hs
  have hk : ∑ t ∈ range S, (c * ρ t .see - (w t - (game a b).tot2 wR S y .high t)) ≤
      (game a b).payW wR S y ρ := by
    rw [HandGame.payW_eq2]
    refine sum_le_sum fun t ht => ?_
    have ht := mem_range.1 ht
    rw [sum_act]
    obtain ⟨hp, hone⟩ := hρ t ht
    rw [sum_act] at hone
    have e2 := mul_le_mul_of_nonneg_left (h2 t ht) (hp .see)
    have e3 := mul_le_mul_of_nonneg_left (h3 t ht) (hp .pass)
    have e1 := mul_nonneg (h1 t ht) (hp .high)
    unfold D2 at e2
    unfold D3 at e3
    have ep : ρ t .pass = 1 - ρ t .high - ρ t .see := by linarith
    rw [ep] at e3 ⊢
    nlinarith
  rw [sum_sub_distrib, ← mul_sum] at hk
  linarith

/-! ## The differences through prefix sums -/

lemma D2_eq (y : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    D2 a b S y s = ∑ t ∈ range S, (2 * b * y t .pass - (a - b) * y t .see) +
      2 * ∑ t ∈ range s, ((a - b) * y t .see - b * y t .pass) +
      ((a - b) * y s .see - b * y s .pass) := by
  unfold D2
  rw [← S_mul_γ (by omega), ← S_mul_γ (by omega), S_γ_see _ hs, S_γ_high _ hs, sum_split _ hs]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

lemma D3_eq (y : ℕ → Act → ℝ) {s : ℕ} (hs : s < S) :
    D3 a b S y s =
      ∑ t ∈ range S, (2 * b * y t .pass - (a - b) * (y t .high + y t .see)) +
      2 * ∑ t ∈ range s, (a * y t .high + (a - b) * y t .see - b * y t .pass) +
      (a * y s .high + (a - b) * y s .see - b * y s .pass) := by
  unfold D3
  rw [← S_mul_γ (by omega), ← S_mul_γ (by omega), S_γ_pass _ hs, S_γ_high _ hs, sum_split _ hs]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-! ## Weights in blocks -/

/-- The weights of a hand, in whole numbers: on bidding high, on bidding low and then seeing, and on
bidding low and then passing. -/
abbrev Tri := ℤ × ℤ × ℤ

/-- The weights of a hand as a function of the action. -/
def toAct (r : Tri) : Act → ℝ
  | .high => r.1
  | .see => r.2.1
  | .pass => r.2.2

/-- The weights of `p` pairs of hands `z₀, z₁, z₀, z₁, …`, of the special hands of the list `sp`,
and of `top` at all higher hands. -/
def vec (z0 z1 top : Tri) (sp : List Tri) (p t : ℕ) : Tri :=
  if t < 2 * p then (if t % 2 = 0 then z0 else z1) else sp.getD (t - 2 * p) top

section vec

variable {z0 z1 top : Tri} {sp : List Tri}

lemma vec_even {p q : ℕ} (h : q < p) : vec z0 z1 top sp p (2 * q) = z0 := by
  unfold vec
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

lemma vec_odd {p q : ℕ} (h : q < p) : vec z0 z1 top sp p (2 * q + 1) = z1 := by
  unfold vec
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

lemma vec_add (p j : ℕ) : vec z0 z1 top sp p (2 * p + j) = sp.getD j top := by
  unfold vec
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma sum_pairs (f : Tri → ℤ) {p q : ℕ} (h : q ≤ p) :
    ∑ t ∈ range (2 * q), f (vec z0 z1 top sp p t) = q * (f z0 + f z1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih (by omega), vec_even (by omega), vec_odd (by omega)]
    push_cast; ring

lemma sum_vec (f : Tri → ℤ) (p j : ℕ) :
    ∑ t ∈ range (2 * p + j), f (vec z0 z1 top sp p t) =
      p * (f z0 + f z1) + ∑ i ∈ range j, f (sp.getD i top) := by
  rw [sum_range_add, sum_pairs f le_rfl]
  simp_rw [vec_add]

lemma sum_getD (f : Tri → ℤ) (n : ℕ) :
    ∑ i ∈ range (sp.length + n), f (sp.getD i top) =
      ∑ i ∈ range sp.length, f (sp.getD i top) + n * f top := by
  rw [sum_range_add]
  congr 1
  rw [sum_congr rfl fun i _ => by rw [List.getD_eq_default _ _ (by omega)], sum_const, card_range,
    nsmul_eq_mul]

end vec

/-- `a x₁ + (a - b) x₂ - b x₃`: half of the change of `D3` when a hand with the weights `x` is
passed. -/
def phi (A B : ℤ) (r : Tri) : ℤ := A * r.1 + (A - B) * r.2.1 - B * r.2.2

/-- `(a - b) x₂ - b x₃`: half of the change of `D2` when a hand with the weights `x` is passed. -/
def psi (A B : ℤ) (r : Tri) : ℤ := (A - B) * r.2.1 - B * r.2.2

/-- The contribution to `D3` of a higher hand with the weights `x`. -/
def up3 (A B : ℤ) (r : Tri) : ℤ := 2 * B * r.2.2 - (A - B) * (r.1 + r.2.1)

/-- The contribution to `D2` of a higher hand with the weights `x`. -/
def up2 (A B : ℤ) (r : Tri) : ℤ := 2 * B * r.2.2 - (A - B) * r.2.1

lemma D2_int (A B : ℤ) {S : ℕ} (z : ℕ → Tri) {s : ℕ} (hs : s < S) :
    D2 (A : ℝ) B S (fun t => toAct (z t)) s = ((∑ t ∈ range S, up2 A B (z t) +
      2 * ∑ t ∈ range s, psi A B (z t) + psi A B (z s) : ℤ) : ℝ) := by
  rw [D2_eq _ hs]
  push_cast [up2, psi]
  rfl

lemma D3_int (A B : ℤ) {S : ℕ} (z : ℕ → Tri) {s : ℕ} (hs : s < S) :
    D3 (A : ℝ) B S (fun t => toAct (z t)) s = ((∑ t ∈ range S, up3 A B (z t) +
      2 * ∑ t ∈ range s, phi A B (z t) + phi A B (z s) : ℤ) : ℝ) := by
  rw [D3_eq _ hs]
  push_cast [up3, phi]
  rfl

/-! ## Certificates in whole numbers -/

/-- Weights in blocks: `p` pairs of hands that bid high with the weights `h0` and `h1` and
otherwise bid low and pass, the special hands `sp`, and `N` hands that always bid high. Every hand
has the total weight `M`. -/
structure Cert where
  /-- the number of pairs of hands at the bottom -/
  p : ℕ
  /-- the number of hands at the top that always bid high -/
  N : ℕ
  /-- the total weight of every hand -/
  M : ℤ
  /-- the weight on bidding high of the first hand of each pair -/
  h0 : ℤ
  /-- the weight on bidding high of the second hand of each pair -/
  h1 : ℤ
  /-- the special hands between the pairs and the top -/
  sp : List Tri
  deriving Inhabited

namespace Cert

/-- The weights of the first hand of a pair. -/
def z0 (C : Cert) : Tri := (C.h0, 0, C.M - C.h0)

/-- The weights of the second hand of a pair. -/
def z1 (C : Cert) : Tri := (C.h1, 0, C.M - C.h1)

/-- The weights of the hands at the top. -/
def top (C : Cert) : Tri := (C.M, 0, 0)

/-- The weights of the special hand `j`. -/
def get (C : Cert) (j : ℕ) : Tri := C.sp.getD j C.top

/-- The number of hands. -/
def size (C : Cert) : ℕ := 2 * C.p + C.sp.length + C.N

variable (A B : ℤ) (C : Cert)

/-- The total of `up3` over all hands. -/
def T3 : ℤ :=
  C.M * (2 * B * C.p - (A - B) * C.N) + ∑ i ∈ range C.sp.length, up3 A B (C.get i)

/-- The total of `up2` over the special hands. -/
def T2 : ℤ := ∑ i ∈ range C.sp.length, up2 A B (C.get i)

/-- `D3` at the special hand `j`. -/
def d3 (j : ℕ) : ℤ :=
  C.T3 A B + 2 * ∑ i ∈ range j, phi A B (C.get i) + phi A B (C.get j)

/-- `D2` at the special hand `j`. -/
def d2 (j : ℕ) : ℤ :=
  C.T2 A B + 2 * ∑ i ∈ range j, psi A B (C.get i) + psi A B (C.get j)

/-- The slack `w` of `cert_bound` at the special hand `j`. -/
def slack (c : ℤ) (j : ℕ) : ℤ := max 0 (max (c - C.d2 A B j) (-C.d3 A B j))

/-- The conditions under which the weights satisfy the hypotheses of `cert_bound`: the weights are
not negative; passing is as good as bidding high at the pairs, and seeing is worse by `c` at
least; at the top, passing is not better than bidding high, and seeing is worse by `c` at least;
and the slack of the special hands accounts for `c * v`. -/
def Ok (c : ℤ) (v : ℚ) : Prop :=
  0 < C.M ∧ (0 ≤ C.h0 ∧ C.h0 ≤ C.M) ∧ (0 ≤ C.h1 ∧ C.h1 ≤ C.M) ∧
  (A + B) * (C.h0 + C.h1) = 2 * B * C.M ∧
  (∀ j < C.sp.length, 0 ≤ (C.get j).1 ∧ 0 ≤ (C.get j).2.1 ∧ 0 ≤ (C.get j).2.2 ∧
    (C.get j).1 + (C.get j).2.1 + (C.get j).2.2 = C.M) ∧
  C.T3 A B + phi A B C.z0 = 0 ∧
  c + psi A B C.z1 ≤ C.T2 A B ∧
  0 ≤ C.T3 A B + 2 * ∑ i ∈ range C.sp.length, phi A B (C.get i) + A * C.M ∧
  c ≤ C.T2 A B + 2 * ∑ i ∈ range C.sp.length, psi A B (C.get i) ∧
  (∑ j ∈ range C.sp.length, (C.M * C.slack A B c j + (C.get j).2.1 * C.d2 A B j +
    (C.get j).2.2 * C.d3 A B j)) * v.den ≤ C.M * (c * v.num)

instance (c : ℤ) (v : ℚ) : Decidable (C.Ok A B c v) := by
  unfold Ok; infer_instance

/-- The weights with `p` pairs at the bottom, as a function of the hand and the action. -/
def wt (p : ℕ) : ℕ → Act → ℝ := fun t => toAct (vec C.z0 C.z1 C.top C.sp p t)

variable {A B C} {c : ℤ} {v : ℚ}

/-- The weights are not negative, and every hand has the total weight `M`. -/
lemma Ok.wt_mem (h : C.Ok A B c v) (p t : ℕ) :
    (∀ i, 0 ≤ C.wt p t i) ∧ C.wt p t .high + C.wt p t .see + C.wt p t .pass = C.M := by
  obtain ⟨hM, h0, h1, -, hsp, -⟩ := h
  have key : ∀ r : Tri, 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧ r.1 + r.2.1 + r.2.2 = C.M →
      (∀ i, 0 ≤ toAct r i) ∧ toAct r .high + toAct r .see + toAct r .pass = C.M := by
    rintro r ⟨r1, r2, r3, r4⟩
    refine ⟨fun i => ?_, ?_⟩
    · cases i
      · exact Int.cast_nonneg r1
      · exact Int.cast_nonneg r2
      · exact Int.cast_nonneg r3
    · change (r.1 : ℝ) + r.2.1 + r.2.2 = C.M
      exact_mod_cast r4
  refine key _ ?_
  unfold vec
  split_ifs with ht he
  · exact ⟨h0.1, le_rfl, by simp only [z0]; linarith, by simp only [z0]; ring⟩
  · exact ⟨h1.1, le_rfl, by simp only [z1]; linarith, by simp only [z1]; ring⟩
  · by_cases hj : t - 2 * p < C.sp.length
    · exact hsp _ hj
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨hM.le, le_rfl, le_rfl, by simp only [top]; ring⟩

/-- **The finite conditions suffice**, for every number `p` of pairs and every number `N` of hands
at the top with the same value of `2 b p - (a - b) N`. -/
theorem Ok.bound (hA : 0 ≤ A) (hB : 0 ≤ B) (h : C.Ok A B c v) {p N S : ℕ}
    (hD : 2 * B * (p : ℤ) - (A - B) * N = 2 * B * C.p - (A - B) * C.N)
    (hS : S = 2 * p + (C.sp.length + N)) {ρ : ℕ → Act → ℝ} (hρ : IsMixed S ρ) :
    (c : ℝ) * ∑ t ∈ range S, ρ t .see ≤
      c * (v : ℝ) + (game (A : ℝ) B).payW wR S (C.wt p) ρ := by
  have hmem := h.wt_mem p
  obtain ⟨hM, h0, h1, hpair, hsp, hz3, hz2, ht3, ht2, htot⟩ := h
  set z : ℕ → Tri := vec C.z0 C.z1 C.top C.sp p with hz
  set m := C.sp.length with hm
  -- the contributions of the pairs and of the top
  have ephi : phi A B C.z0 + phi A B C.z1 = 0 := by
    simp only [phi, z0, z1]; linear_combination hpair
  have eup3 : up3 A B C.z0 + up3 A B C.z1 = 2 * B * C.M := by
    simp only [up3, z0, z1]; linear_combination -hpair
  have eup2 : up2 A B C.z0 + up2 A B C.z1 = -2 * (psi A B C.z0 + psi A B C.z1) := by
    simp only [up2, psi, z0, z1]; ring
  have psi0 : psi A B C.z0 ≤ 0 := by
    have := mul_nonneg hB (sub_nonneg.2 h0.2)
    simp only [psi, z0]; linarith
  have psi1 : psi A B C.z1 ≤ 0 := by
    have := mul_nonneg hB (sub_nonneg.2 h1.2)
    simp only [psi, z1]; linarith
  have hT3 : ∑ t ∈ range S, up3 A B (z t) = C.T3 A B := by
    rw [hS, hz, sum_vec, sum_getD, eup3]
    have : up3 A B C.top = -((A - B) * C.M) := by simp only [up3, top]; ring
    rw [this]
    unfold T3 get
    linear_combination C.M * hD
  have hT2 : ∑ t ∈ range S, up2 A B (z t) =
      C.T2 A B - 2 * p * (psi A B C.z0 + psi A B C.z1) := by
    rw [hS, hz, sum_vec, sum_getD, eup2]
    have : up2 A B C.top = 0 := by simp only [up2, top]; ring
    rw [this]
    unfold T2 get
    ring
  have hPhi : ∀ j, ∑ t ∈ range (2 * p + j), phi A B (z t) = ∑ i ∈ range j, phi A B (C.get i) := by
    intro j
    rw [hz, sum_vec, ephi, mul_zero, zero_add]; rfl
  have hPsi : ∀ j, ∑ t ∈ range (2 * p + j), psi A B (z t) =
      p * (psi A B C.z0 + psi A B C.z1) + ∑ i ∈ range j, psi A B (C.get i) := by
    intro j
    rw [hz, sum_vec]; rfl
  -- the differences, in whole numbers
  set e2 : ℕ → ℤ := fun s => ∑ t ∈ range S, up2 A B (z t) + 2 * ∑ t ∈ range s, psi A B (z t) +
    psi A B (z s) with he2
  set e3 : ℕ → ℤ := fun s => ∑ t ∈ range S, up3 A B (z t) + 2 * ∑ t ∈ range s, phi A B (z t) +
    phi A B (z s) with he3
  have sp2 : ∀ j, e2 (2 * p + j) = C.d2 A B j := by
    intro j
    simp only [he2]
    rw [hT2, hPsi, hz, vec_add]
    unfold d2 get; ring
  have sp3 : ∀ j, e3 (2 * p + j) = C.d3 A B j := by
    intro j
    simp only [he3]
    rw [hT3, hPhi, hz, vec_add]
    rfl
  have pair : ∀ t < 2 * p, (z t).2.1 = 0 ∧ c ≤ e2 t ∧ e3 t = 0 := by
    intro t ht
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' t
    · have hqp : q < p := by omega
      have hcast : (q : ℤ) + 1 ≤ p := by exact_mod_cast hqp
      simp only [he2, he3]
      rw [hT2, hT3, hq, hz, sum_pairs _ hqp.le, sum_pairs _ hqp.le, vec_even hqp, ephi]
      refine ⟨rfl, ?_, by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hcast) (neg_nonneg.2 (add_nonpos psi0 psi1))]
    · have hqp : q < p := by omega
      have hcast : (q : ℤ) + 1 ≤ p := by exact_mod_cast hqp
      simp only [he2, he3]
      rw [hT2, hT3, hq, hz, sum_range_succ, sum_range_succ, sum_pairs _ hqp.le,
        sum_pairs _ hqp.le, vec_even hqp, vec_odd hqp, ephi]
      refine ⟨rfl, ?_, by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hcast) (neg_nonneg.2 (add_nonpos psi0 psi1))]
  have htop : ∀ j, z (2 * p + (m + j)) = C.top := by
    intro j
    rw [hz, vec_add, List.getD_eq_default _ _ (by omega)]
  have top23 : ∀ j, c ≤ e2 (2 * p + (m + j)) ∧ 0 ≤ e3 (2 * p + (m + j)) := by
    intro j
    simp only [he2, he3]
    rw [hT2, hT3, hPsi, hPhi, htop]
    have f1 := sum_getD (top := C.top) (sp := C.sp) (psi A B) j
    have f2 := sum_getD (top := C.top) (sp := C.sp) (phi A B) j
    rw [← hm] at f1 f2
    have g1 : psi A B C.top = 0 := by simp only [psi, top]; ring
    have g2 : phi A B C.top = A * C.M := by simp only [phi, top]; ring
    have hj : 0 ≤ (j : ℤ) * (A * C.M) := by positivity
    unfold get at ht2 ht3 ⊢
    rw [f1, f2, g1, g2]
    constructor
    · linarith
    · linarith
  -- the slack
  set wI : ℕ → ℤ := fun t => if 2 * p ≤ t then (if t - 2 * p < m then C.slack A B c (t - 2 * p)
    else 0) else 0 with hwI
  have w0 : ∀ t < 2 * p, wI t = 0 := fun t ht => by
    simp only [hwI]; rw [ite_eq_right (by omega)]
  have wsp : ∀ j < m, wI (2 * p + j) = C.slack A B c j := fun j hj => by
    simp only [hwI]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, ite_eq_left hj]
  have wtop : ∀ j, wI (2 * p + (m + j)) = 0 := fun j => by
    simp only [hwI]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, ite_eq_right (by omega)]
  have hcases : ∀ t < S, t < 2 * p ∨ (∃ j < m, t = 2 * p + j) ∨ ∃ j, t = 2 * p + (m + j) := by
    intro t ht
    rcases lt_or_ge t (2 * p) with h' | h'
    · exact Or.inl h'
    · rcases lt_or_ge (t - 2 * p) m with h'' | h''
      · exact Or.inr (Or.inl ⟨t - 2 * p, h'', by omega⟩)
      · exact Or.inr (Or.inr ⟨t - 2 * p - m, by omega⟩)
  have F1 : ∀ t, 0 ≤ wI t := by
    intro t
    simp only [hwI]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
    · exact le_rfl
  have F2 : ∀ t < S, c ≤ wI t + e2 t := by
    intro t ht
    rcases hcases t ht with h' | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · rw [w0 t h', zero_add]; exact (pair t h').2.1
    · rw [wsp j hj, sp2]
      have : c - C.d2 A B j ≤ C.slack A B c j := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    · rw [wtop, zero_add]; exact (top23 j).1
  have F3 : ∀ t < S, 0 ≤ wI t + e3 t := by
    intro t ht
    rcases hcases t ht with h' | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · rw [w0 t h', zero_add, (pair t h').2.2]
    · rw [wsp j hj, sp3]
      have : -C.d3 A B j ≤ C.slack A B c j := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    · rw [wtop, zero_add]; exact (top23 j).2
  have FS : ∑ t ∈ range S, (C.M * wI t + (z t).2.1 * e2 t + (z t).2.2 * e3 t) =
      ∑ j ∈ range m, (C.M * C.slack A B c j + (C.get j).2.1 * C.d2 A B j +
        (C.get j).2.2 * C.d3 A B j) := by
    rw [hS, sum_range_add, sum_range_add]
    have a1 : ∑ t ∈ range (2 * p), (C.M * wI t + (z t).2.1 * e2 t + (z t).2.2 * e3 t) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have ht := mem_range.1 ht
      rw [w0 t ht, (pair t ht).1, (pair t ht).2.2]; ring
    have a3 : ∑ j ∈ range N, (C.M * wI (2 * p + (m + j)) + (z (2 * p + (m + j))).2.1 *
        e2 (2 * p + (m + j)) + (z (2 * p + (m + j))).2.2 * e3 (2 * p + (m + j))) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [wtop, htop]
      simp only [top]; ring
    rw [a1, a3, zero_add, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [wsp j (mem_range.1 hj), sp2, sp3, hz, vec_add]
    rfl
  -- the conclusion
  have hMr : (0 : ℝ) < C.M := by exact_mod_cast hM
  refine cert_bound (C.wt p) (M := C.M) (c := c) (v := v) hMr (fun t _ => (hmem t).2)
    (fun t => (wI t : ℝ)) (fun t _ => Int.cast_nonneg (F1 t)) ?_ ?_ ?_ hρ
  · intro t ht
    have := D2_int A B z ht
    rw [show C.wt p = fun t => toAct (z t) from rfl, this]
    exact_mod_cast F2 t ht
  · intro t ht
    have := D3_int A B z ht
    rw [show C.wt p = fun t => toAct (z t) from rfl, this]
    exact_mod_cast F3 t ht
  · have e : ∑ t ∈ range S, ((C.M : ℝ) * (wI t : ℝ) + C.wt p t .see * D2 (A : ℝ) B S (C.wt p) t +
        C.wt p t .pass * D3 (A : ℝ) B S (C.wt p) t) =
        ((∑ t ∈ range S, (C.M * wI t + (z t).2.1 * e2 t + (z t).2.2 * e3 t) : ℤ) : ℝ) := by
      push_cast
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      rw [show C.wt p = fun t => toAct (z t) from rfl, D2_int A B z ht, D3_int A B z ht]
      rfl
    rw [e, FS]
    have hden : (0 : ℝ) < v.den := by exact_mod_cast v.den_pos
    have hv : (v : ℝ) = v.num / v.den := Rat.cast_def v
    rw [hv, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hden]
    exact_mod_cast htot

/-- The strategy with the probabilities `weights / M`. -/
noncomputable def strat (C : Cert) (p : ℕ) : ℕ → Act → ℝ := fun t i => (C.M : ℝ)⁻¹ * C.wt p t i

lemma Ok.isMixed_strat (h : C.Ok A B c v) (p S : ℕ) : IsMixed S (C.strat p) := by
  intro t _
  have hM : (0 : ℝ) < C.M := by exact_mod_cast h.1
  obtain ⟨h0, h1⟩ := h.wt_mem p t
  refine ⟨fun i => mul_nonneg (inv_nonneg.2 hM.le) (h0 i), ?_⟩
  rw [sum_act]
  unfold strat
  rw [← mul_add, ← mul_add, h1, inv_mul_cancel₀ hM.ne']

/-- With `c = 0` the conditions say that the strategy is good. -/
theorem Ok.isGood (hA : 0 ≤ A) (hB : 0 ≤ B) (h : C.Ok A B 0 0) {p N S : ℕ}
    (hD : 2 * B * (p : ℤ) - (A - B) * N = 2 * B * C.p - (A - B) * C.N)
    (hS : S = 2 * p + (C.sp.length + N)) : IsGood (A : ℝ) B S (C.strat p) := by
  refine ⟨h.isMixed_strat p S, fun σ hσ => ?_⟩
  have hM : (0 : ℝ) < C.M := by exact_mod_cast h.1
  have := h.bound hA hB hD hS hσ
  simp only [Int.cast_zero, zero_mul, zero_add] at this
  unfold gain strat
  rw [payW_mul_left]
  exact div_nonneg (mul_nonneg (inv_nonneg.2 hM.le) this) (by positivity)

/-- With `c > 0` the conditions bound the probability of bidding low and then seeing under every
good strategy, even the sum of these probabilities over all hands. -/
theorem Ok.sum_see_le (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (h : C.Ok A B c v) {p N S : ℕ}
    (hD : 2 * B * (p : ℤ) - (A - B) * N = 2 * B * C.p - (A - B) * C.N)
    (hS : S = 2 * p + (C.sp.length + N)) (hS0 : 0 < S) {ρ : ℕ → Act → ℝ}
    (hρ : IsGood (A : ℝ) B S ρ) : ∑ t ∈ range S, ρ t .see ≤ (v : ℝ) := by
  have hM : (0 : ℝ) < C.M := by exact_mod_cast h.1
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hSr : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have h1 := h.bound hA hB hD hS hρ.1
  have h2 := hρ.2 _ (h.isMixed_strat p S)
  unfold gain at h2
  rw [le_div_iff₀ hSr, zero_mul, payW_swap, neg_nonneg] at h2
  unfold strat at h2
  rw [payW_mul_left] at h2
  have h3 : (game (A : ℝ) B).payW wR S (C.wt p) ρ ≤ 0 := by
    by_contra hcon
    exact absurd (mul_pos (inv_pos.2 hM) (not_le.1 hcon)) (not_lt.2 h2)
  refine le_of_mul_le_mul_left ?_ hcr
  linarith

/-- The probability of bidding low and then seeing with the special hand `j`. -/
lemma strat_see (C : Cert) (p j : ℕ) :
    C.strat p (2 * p + j) .see = (C.M : ℝ)⁻¹ * ((C.get j).2.1 : ℝ) := by
  unfold strat wt
  rw [vec_add]
  rfl

end Cert

end VNOpen.Sim.ScanAux
