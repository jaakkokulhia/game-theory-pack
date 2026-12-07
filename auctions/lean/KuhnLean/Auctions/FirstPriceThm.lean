import KuhnLean.Auctions.FirstPriceBlocks

/-!
# Part I: Lemma 8 and Theorem 2 (`fp:lem:strict`, `fp:thm:main`)

* `floorBid x`: the bidding function `β(v) = ⌊2v/3⌋`.
* `Q_floor_even`, `Q_floor_odd` (equation `fp:eq:Q`): `Q(2k) = 27k² + 18k + 4` and
  `Q(2k + 1) = 27k² + 45k + 19` for the bids used by `⌊2v/3⌋`; `Q(b) = 3S²` above them.
* `strict` (Lemma 8): if `x` is not a multiple of `3`, `⌊2v/3⌋` is a strict symmetric pure
  equilibrium.
* `floor_gain_of_dvd` (the remark after Theorem 2): for `x = 3m`, `m ≥ 1`, the value `3m` gains
  `9m² - 9m + 1` by bidding `2m - 1` instead of `⌊2v/3⌋ = 2m`.
* `theorem_2` (Theorem 2): a symmetric pure equilibrium exists iff `x` is not a multiple of `3` or
  `x ∈ {0, 3}`; for `x` not a multiple of `3` the only one is `⌊2v/3⌋`; for `x = 3` the only one is
  `(0, 0, 1, 1)`, for `x = 0` it is `β(0) = 0`; each of these is strict.
-/

namespace Auctions.FirstPriceThm

open Finset Auctions.FirstPrice Auctions.FirstPriceBlocks

variable {x : ℕ}

/-- The bidding function `β(v) = ⌊2v/3⌋`. -/
def floorBid (x : ℕ) : Fin (x + 1) → Fin (x + 1) :=
  fun v => ⟨2 * (v : ℕ) / 3, by have := v.isLt; omega⟩

@[simp] lemma floorBid_val (v : Fin (x + 1)) : (floorBid x v : ℕ) = 2 * (v : ℕ) / 3 := rfl

lemma below_floor (b : ℕ) : below (floorBid x) b = min ((3 * b + 1) / 2) (x + 1) := by
  unfold below
  rw [← card_val_lt]
  congr 1
  apply filter_congr
  intro u _
  rw [floorBid_val]
  omega

lemma atMost_floor (b : ℕ) : atMost (floorBid x) b = min ((3 * b + 4) / 2) (x + 1) := by
  rw [atMost_eq_below_succ, below_floor]
  congr 2

/-- Equation `fp:eq:Q`, even bids: `Q(2k) = 27k² + 18k + 4` when the block `{3k, 3k + 1}` lies
in `X`. -/
lemma Q_floor_even (j : ℕ) (h : 3 * j + 1 ≤ x) :
    (Q (floorBid x) (2 * j) : ℤ) = 27 * j ^ 2 + 18 * j + 4 := by
  unfold Q
  rw [below_floor, atMost_floor]
  have h1 : min ((3 * (2 * j) + 1) / 2) (x + 1) = 3 * j := by omega
  have h2 : min ((3 * (2 * j) + 4) / 2) (x + 1) = 3 * j + 2 := by omega
  rw [h1, h2]
  push_cast
  ring

/-- Equation `fp:eq:Q`, odd bids: `Q(2k + 1) = 27k² + 45k + 19` when the block `{3k + 2}` lies in
`X`. -/
lemma Q_floor_odd (j : ℕ) (h : 3 * j + 2 ≤ x) :
    (Q (floorBid x) (2 * j + 1) : ℤ) = 27 * j ^ 2 + 45 * j + 19 := by
  unfold Q
  rw [below_floor, atMost_floor]
  have h1 : min ((3 * (2 * j + 1) + 1) / 2) (x + 1) = 3 * j + 2 := by omega
  have h2 : min ((3 * (2 * j + 1) + 4) / 2) (x + 1) = 3 * j + 3 := by omega
  rw [h1, h2]
  push_cast
  ring

/-- Above the bids used, `Q(b) = 3S²`. -/
lemma Q_floor_big (b : ℕ) (h : x + 1 ≤ (3 * b + 1) / 2) :
    (Q (floorBid x) b : ℤ) = 3 * ((x : ℤ) + 1) ^ 2 := by
  unfold Q
  rw [below_floor, atMost_floor]
  have h1 : min ((3 * b + 1) / 2) (x + 1) = x + 1 := by omega
  have h2 : min ((3 * b + 4) / 2) (x + 1) = x + 1 := by omega
  rw [h1, h2]
  push_cast
  ring

/-- Below `⌊2v/3⌋` the payoff `U(v, ·)` increases strictly. -/
lemma U_up (hx : ¬ 3 ∣ x) (v b : ℕ) (hv : v ≤ x) (hb : b + 1 ≤ 2 * v / 3) :
    U (floorBid x) v b < U (floorBid x) v (b + 1) := by
  unfold U
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · have hv' : 3 * j + 2 ≤ v := by omega
    rw [Q_floor_even j (by omega), Q_floor_odd j (by omega)]
    push_cast
    have hw : (0 : ℤ) ≤ (v : ℤ) - (3 * j + 2) := by omega
    nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 27 * j + 15 by positivity)]
  · have hv' : 3 * j + 3 ≤ v := by omega
    have hx' : 3 * j + 4 ≤ x := by omega
    rw [Q_floor_odd j (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
      Q_floor_even (j + 1) (by omega)]
    push_cast
    have hw : (0 : ℤ) ≤ (v : ℤ) - (3 * j + 3) := by omega
    nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 27 * j + 30 by positivity)]

/-- From `⌊2v/3⌋` upwards the payoff `U(v, ·)` decreases strictly. -/
lemma U_down (hx : ¬ 3 ∣ x) (v b : ℕ) (hv : v ≤ x) (hb : 2 * v / 3 ≤ b) :
    U (floorBid x) v (b + 1) < U (floorBid x) v b := by
  unfold U
  have hS : (0 : ℤ) < 3 * ((x : ℤ) + 1) ^ 2 := by positivity
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · have hv' : v ≤ 3 * j + 1 := by omega
    have hw : (0 : ℤ) ≤ (3 * j + 1) - (v : ℤ) := by omega
    rcases (show 3 * j + 2 ≤ x ∨ x = 3 * j + 1 ∨ x + 1 ≤ 3 * j by omega) with h | h | h
    · rw [Q_floor_even j (by omega), Q_floor_odd j h]
      push_cast
      nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 27 * j + 15 by positivity)]
    · rw [Q_floor_even j (by omega), Q_floor_big (2 * j + 1) (by omega)]
      subst h
      push_cast
      nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 18 * j + 8 by positivity)]
    · rw [Q_floor_big (2 * j) (by omega), Q_floor_big (2 * j + 1) (by omega)]
      push_cast
      nlinarith
  · have hv' : v ≤ 3 * j + 2 := by omega
    have hw : (0 : ℤ) ≤ (3 * j + 2) - (v : ℤ) := by omega
    rcases (show 3 * j + 4 ≤ x ∨ x = 3 * j + 2 ∨ x + 1 ≤ 3 * j + 2 by omega) with h | h | h
    · rw [Q_floor_odd j (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
        Q_floor_even (j + 1) (by omega)]
      push_cast
      nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 27 * j + 30 by positivity)]
    · rw [Q_floor_odd j (by omega), Q_floor_big (2 * j + 1 + 1) (by omega)]
      subst h
      push_cast
      nlinarith [mul_nonneg hw (show (0 : ℤ) ≤ 9 * j + 8 by positivity)]
    · rw [Q_floor_big (2 * j + 1) (by omega), Q_floor_big (2 * j + 1 + 1) (by omega)]
      push_cast
      nlinarith

/-- A function that increases strictly up to `m` and decreases strictly from `m` to `n` has its
only maximum on `{0, …, n}` at `m`. -/
lemma unimodal (f : ℕ → ℤ) (m n : ℕ) (hup : ∀ b, b < m → f b < f (b + 1))
    (hdown : ∀ b, m ≤ b → b + 1 ≤ n → f (b + 1) < f b) :
    ∀ b, b ≤ n → b ≠ m → f b < f m := by
  have hlow : ∀ d b, b + d + 1 = m → f b < f m := by
    intro d
    induction d with
    | zero =>
      intro b hb
      rw [← hb]
      exact hup b (by omega)
    | succ d ih =>
      intro b hb
      exact lt_trans (hup b (by omega)) (ih (b + 1) (by omega))
  have hhigh : ∀ d b, b = m + d + 1 → b ≤ n → f b < f m := by
    intro d
    induction d with
    | zero =>
      intro b hb hbn
      subst hb
      exact hdown m le_rfl hbn
    | succ d ih =>
      intro b hb hbn
      subst hb
      exact lt_trans (hdown (m + d + 1) (by omega) (by omega)) (ih _ rfl (by omega))
  intro b hbn hbm
  rcases Nat.lt_or_gt_of_ne hbm with h | h
  · exact hlow (m - b - 1) b (by omega)
  · exact hhigh (b - m - 1) b (by omega) hbn

/-- **Lemma 8** (`fp:lem:strict`): if `x` is not a multiple of `3`, the bidding function
`β(v) = ⌊2v/3⌋` is a strict symmetric pure equilibrium. -/
theorem strict (hx : ¬ 3 ∣ x) : IsStrictSymEq (floorBid x) := by
  rw [isStrictSymEq_iff]
  intro v b hb
  have hv := v.isLt
  have hbx := b.isLt
  have hne : (b : ℕ) ≠ 2 * (v : ℕ) / 3 := by
    intro h
    exact hb (Fin.ext (by rw [floorBid_val]; exact h))
  rw [floorBid_val]
  exact unimodal (fun b => U (floorBid x) v b) (2 * (v : ℕ) / 3) x
    (fun b' hb' => U_up hx v b' (by omega) (by omega))
    (fun b' hb' _ => U_down hx v b' (by omega) hb') b (by omega) hne

/-- The remark after Theorem 2: when `x = 3m` is a positive multiple of `3`, `⌊2v/3⌋` leaves the
highest value `3m` alone at the bid `2m`, and that value gains by bidding `2m - 1`, the bid of the
value `3m - 1`: `Q(2m) = 27m² + 9m + 1`, `Q(2m - 1) = 27m² - 9m + 1`, and
`U(3m, 2m - 1) - U(3m, 2m) = 9m² - 9m + 1 > 0`. So `⌊2v/3⌋` is not an equilibrium. -/
theorem floor_gain_of_dvd (m : ℕ) (hm : 1 ≤ m) :
    (Q (floorBid (3 * m)) (2 * m) : ℤ) = 27 * m ^ 2 + 9 * m + 1 ∧
      (Q (floorBid (3 * m)) (2 * m - 1) : ℤ) = 27 * m ^ 2 - 9 * m + 1 ∧
      U (floorBid (3 * m)) (3 * m) (2 * m - 1) - U (floorBid (3 * m)) (3 * m) (2 * m) =
        9 * m ^ 2 - 9 * m + 1 ∧
      0 < 9 * (m : ℤ) ^ 2 - 9 * m + 1 ∧ ¬ IsSymEq (floorBid (3 * m)) := by
  have hQ1 : (Q (floorBid (3 * m)) (2 * m) : ℤ) = 27 * m ^ 2 + 9 * m + 1 := by
    unfold Q
    rw [below_floor, atMost_floor]
    have h1 : min ((3 * (2 * m) + 1) / 2) (3 * m + 1) = 3 * m := by omega
    have h2 : min ((3 * (2 * m) + 4) / 2) (3 * m + 1) = 3 * m + 1 := by omega
    rw [h1, h2]
    push_cast
    ring
  have hQ2 : (Q (floorBid (3 * m)) (2 * m - 1) : ℤ) = 27 * m ^ 2 - 9 * m + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Q_floor_odd k (by omega)]
    push_cast
    ring
  have hU : U (floorBid (3 * m)) (3 * m) (2 * m - 1) - U (floorBid (3 * m)) (3 * m) (2 * m) =
      9 * m ^ 2 - 9 * m + 1 := by
    unfold U
    rw [hQ1, hQ2]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]
    ring
  have hpos : 0 < 9 * (m : ℤ) ^ 2 - 9 * m + 1 := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  refine ⟨hQ1, hQ2, hU, hpos, fun h => ?_⟩
  have := (isSymEq_iff _).mp h ⟨3 * m, by omega⟩ ⟨2 * m - 1, by omega⟩
  rw [floorBid_val] at this
  simp only at this
  rw [show 2 * (3 * m) / 3 = 2 * m by omega] at this
  linarith

/-! ### Theorem 2 -/

/-- The bidding function `(0, 0, 1, 1)` for `x = 3`. -/
def beta3 : Fin 4 → Fin 4 := ![0, 0, 1, 1]

/-- For `x = 3`, `(0, 0, 1, 1)` is a strict symmetric pure equilibrium (`Q(0) = 4`, `Q(1) = 28`,
`Q(2) = Q(3) = 48`); checked by kernel evaluation. -/
theorem strict_three : IsStrictSymEq beta3 := by
  rw [isStrictSymEq_iff]
  decide +kernel

/-- The numbers of the proof of Theorem 2 for `x = 3` and `β = (0, 0, 1, 1)`: `Q(0) = 4`,
`Q(1) = 28`, `Q(2) = Q(3) = 48`; the values `0, 1, 2, 3` earn `U = 0, 4, 28, 56` at their bids,
the value `2` earns `8, 0, -48` at the bids `0, 2, 3`, and the value `3` earns `12, 48, 0` at the
bids `0, 2, 3`. -/
theorem numbers_three :
    Q beta3 0 = 4 ∧ Q beta3 1 = 28 ∧ Q beta3 2 = 48 ∧ Q beta3 3 = 48 ∧
      U beta3 0 0 = 0 ∧ U beta3 1 0 = 4 ∧ U beta3 2 1 = 28 ∧ U beta3 3 1 = 56 ∧
      U beta3 2 0 = 8 ∧ U beta3 2 2 = 0 ∧ U beta3 2 3 = -48 ∧
      U beta3 3 0 = 12 ∧ U beta3 3 2 = 48 ∧ U beta3 3 3 = 0 := by
  decide +kernel

/-- For `x = 0`, `β(0) = 0` is (trivially) a strict symmetric pure equilibrium. -/
theorem strict_zero : IsStrictSymEq (fun _ : Fin 1 => (0 : Fin 1)) := by
  intro v b hb
  exfalso
  apply hb
  apply Fin.ext
  have := b.isLt
  simp only [Fin.val_zero]
  omega

/-- If `x` is not a multiple of `3`, the only symmetric pure equilibrium is `⌊2v/3⌋`. -/
theorem unique_floor (hx : ¬ 3 ∣ x) (β : Fin (x + 1) → Fin (x + 1)) :
    IsSymEq β ↔ β = floorBid x := by
  constructor
  · intro hβ
    rcases classify hβ with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (h ▸ dvd_zero 3) hx
    · exact absurd (h ▸ (by norm_num : (3 : ℕ) ∣ 3)) hx
    · funext u
      exact Fin.ext (by rw [h u, floorBid_val])
  · rintro rfl
    exact (strict hx).isSymEq

/-- If `x = 3`, the only symmetric pure equilibrium is `(0, 0, 1, 1)`. -/
theorem unique_three (β : Fin 4 → Fin 4) : IsSymEq β ↔ β = beta3 := by
  constructor
  · intro hβ
    rcases classify hβ with h | ⟨-, h⟩ | ⟨h, -⟩
    · norm_num at h
    · funext u
      apply Fin.ext
      rw [h u]
      fin_cases u <;> rfl
    · norm_num at h
  · rintro rfl
    exact strict_three.isSymEq

/-- If `x = 0`, the only symmetric pure equilibrium is `β(0) = 0`. -/
theorem unique_zero (β : Fin 1 → Fin 1) : IsSymEq β ↔ β = fun _ => 0 := by
  constructor
  · intro _
    funext u
    exact Subsingleton.elim _ _
  · rintro rfl
    exact strict_zero.isSymEq

/-- **Theorem 2** (`fp:thm:main`), existence: a symmetric pure equilibrium exists if and only if
`x` is not a multiple of `3` or `x ∈ {0, 3}`. -/
theorem exists_iff : (∃ β : Fin (x + 1) → Fin (x + 1), IsSymEq β) ↔ (¬ 3 ∣ x ∨ x = 0 ∨ x = 3) := by
  constructor
  · rintro ⟨β, hβ⟩
    rcases classify hβ with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact ⟨floorBid x, (strict h).isSymEq⟩
    · subst h
      exact ⟨fun _ => 0, strict_zero.isSymEq⟩
    · subst h
      exact ⟨beta3, strict_three.isSymEq⟩

/-- **Theorem 2** (`fp:thm:main`). A symmetric pure equilibrium exists if and only if `x` is not a
multiple of `3` or `x ∈ {0, 3}`. If `x` is not a multiple of `3`, the only symmetric pure
equilibrium is `β(v) = ⌊2v/3⌋`. If `x = 3` the only symmetric pure equilibrium is
`β = (0, 0, 1, 1)`, and if `x = 0` it is `β(0) = 0`. Each of these equilibria is strict. -/
theorem theorem_2 :
    (∀ x : ℕ, (∃ β : Fin (x + 1) → Fin (x + 1), IsSymEq β) ↔ (¬ 3 ∣ x ∨ x = 0 ∨ x = 3)) ∧
    (∀ x : ℕ, ¬ 3 ∣ x → ∀ β : Fin (x + 1) → Fin (x + 1), IsSymEq β ↔ β = floorBid x) ∧
    (∀ β : Fin 4 → Fin 4, IsSymEq β ↔ β = ![0, 0, 1, 1]) ∧
    (∀ β : Fin 1 → Fin 1, IsSymEq β ↔ β = fun _ => 0) ∧
    (∀ x : ℕ, ¬ 3 ∣ x → IsStrictSymEq (floorBid x)) ∧
    IsStrictSymEq (![0, 0, 1, 1] : Fin 4 → Fin 4) ∧
    IsStrictSymEq (fun _ : Fin 1 => (0 : Fin 1)) :=
  ⟨fun _ => exists_iff, fun _ hx => unique_floor hx, unique_three, unique_zero, fun _ hx => strict hx,
    strict_three, strict_zero⟩

end Auctions.FirstPriceThm
