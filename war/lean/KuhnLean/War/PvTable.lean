import KuhnLean.War.PvBlocks

/-!
# Private values on a grid: the dynamic programme over block structures (rule `R`)

Section 8 (`sec:pv`) of *Equilibria of the Finite War of Attrition*, the cases
`x ≤ 24` of Theorem `thm:pv`(b).

The conditions (T1)–(T3) of Lemma `lem:blocks` involve only the block sizes and the gaps.  A state
`(N, last)` of a block structure records that the values `0, …, N - 1` are covered and that the last
block has `last` values; the transition to `(N + n, n)` with the gap `g` is allowed if it satisfies
(T1)–(T3) (`Valid S N last n g`).  The paper computes, by dynamic programming, the largest sum of
gaps `ȳ(x)` over all block structures that satisfy (T1)–(T3).

Here the dynamic programme enters as a certificate: a table `T S N last` (`tab`, written by a
program from the backward recursion) and the local inequalities `CertOK S (T S)` that make it an
upper bound, checked by kernel evaluation for `S ≤ 25`.  `bound_of_cert` turns a certificate into
the bound `y + 1 ≤ T S (c 0) (c 0)` for every symmetric pure equilibrium under rule `R`, and
`tab_bound` (`T S n₀ n₀ ≤ x` for `4 ≤ x ≤ 24`) and `tab_small` (`T (x+1) n₀ n₀ ≤ ȳ(x) + 1` for
`x ≤ 3`, with the values `ȳ(1) = 1`, `ȳ(2) = 3`, `ȳ(3) = 4` of the paper) evaluate it.

Only transitions with the gap `1` or the largest gap allowed by (T3), `gmax`, need to be checked:
every allowed gap is at most `gmax`, and if it is at least 2 then `gmax` is also allowed
(`valid_le_gmax`).
-/

namespace War.PvTable

open Finset War.PvModel War.PvBlocks

variable {x y : ℕ}

/-- The largest gap allowed by (T3): `⌊N (last + n) / (2 (S - N))⌋`. -/
def gmax (S N last n : ℕ) : ℕ := N * (last + n) / (2 * (S - N))

lemma valid_le_gmax {S N last n g : ℕ} (hN : N < S) (hv : Valid S N last n g) :
    g ≤ gmax S N last n ∧ (2 ≤ g → Valid S N last n (gmax S N last n)) := by
  obtain ⟨hg1, h1, h3, h2⟩ := hv
  have hG : 0 < 2 * (S - N) := by omega
  have hle : g ≤ gmax S N last n := by
    unfold gmax
    rw [Nat.le_div_iff_mul_le hG]
    calc g * (2 * (S - N)) = 2 * g * (S - N) := by ring
      _ ≤ N * (last + n) := h3
  refine ⟨hle, fun hg2 => ⟨by omega, ?_, ?_, fun _ => h2 hg2⟩⟩
  · calc (N - 1) * (last + n) ≤ 2 * g * (S - N) := h1
      _ ≤ 2 * gmax S N last n * (S - N) := by gcongr
  · unfold gmax
    calc 2 * (N * (last + n) / (2 * (S - N))) * (S - N)
        = N * (last + n) / (2 * (S - N)) * (2 * (S - N)) := by ring
      _ ≤ N * (last + n) := Nat.div_mul_le_self _ _

/-- The inequality of a certificate for one transition `(N, last) → (N + n, n)`: if the state
`(N + n, n)` can reach `S` (`T ≥ 1`), then the gaps `gmax` and `1`, when allowed, raise `T` by at
least the gap. -/
def TransOK (S : ℕ) (T : ℕ → ℕ → ℕ) (N last n : ℕ) : Prop :=
  1 ≤ T (N + n) n →
    (Valid S N last n (gmax S N last n) → gmax S N last n + T (N + n) n ≤ T N last) ∧
    (Valid S N last n 1 → 1 + T (N + n) n ≤ T N last)

instance (S : ℕ) (T : ℕ → ℕ → ℕ) (N last n : ℕ) : Decidable (TransOK S T N last n) :=
  inferInstanceAs (Decidable (1 ≤ T (N + n) n →
    (Valid S N last n (gmax S N last n) → gmax S N last n + T (N + n) n ≤ T N last) ∧
    (Valid S N last n 1 → 1 + T (N + n) n ≤ T N last)))

/-- `TransOK` for every size `n` of the next block. -/
def StateOK (S : ℕ) (T : ℕ → ℕ → ℕ) (N last : ℕ) : Prop :=
  ∀ n ≤ S - N, 1 ≤ n → TransOK S T N last n

instance (S : ℕ) (T : ℕ → ℕ → ℕ) (N last : ℕ) : Decidable (StateOK S T N last) :=
  inferInstanceAs (Decidable (∀ n ≤ S - N, 1 ≤ n → TransOK S T N last n))

/-- `StateOK` for every size `last` of the last block. -/
def LevelOK (S : ℕ) (T : ℕ → ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ last ≤ N, 1 ≤ last → StateOK S T N last

instance (S : ℕ) (T : ℕ → ℕ → ℕ) (N : ℕ) : Decidable (LevelOK S T N) :=
  inferInstanceAs (Decidable (∀ last ≤ N, 1 ≤ last → StateOK S T N last))

/-- A certificate for `S` values: the table `T` (with `T N last = 1 +` an upper bound on the sum of
the remaining gaps from the state `(N, last)`, or `0` for a state from which `S` cannot be reached)
satisfies `T S last = 1`, and every allowed transition `(N, last) → (N + n, n)` into a state with
`T ≥ 1` with the gap `gmax` or `1` raises `T` by at least the gap. -/
def CertOK (S : ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  (∀ last ≤ S, 1 ≤ last → T S last = 1) ∧ ∀ N < S, 1 ≤ N → LevelOK S T N

instance (S : ℕ) (T : ℕ → ℕ → ℕ) : Decidable (CertOK S T) :=
  inferInstanceAs (Decidable ((∀ last ≤ S, 1 ≤ last → T S last = 1) ∧
    ∀ N < S, 1 ≤ N → LevelOK S T N))

lemma cert_step {S : ℕ} {T : ℕ → ℕ → ℕ} (hc : CertOK S T) {N last n g : ℕ} (hN1 : 1 ≤ N)
    (hNS : N < S) (hl1 : 1 ≤ last) (hlN : last ≤ N) (hn1 : 1 ≤ n) (hnS : n ≤ S - N)
    (hT : 1 ≤ T (N + n) n) (hv : Valid S N last n g) : g + T (N + n) n ≤ T N last := by
  obtain ⟨hle, hmax⟩ := valid_le_gmax hNS hv
  obtain ⟨A, B⟩ := hc.2 N hNS hN1 last hlN hl1 n hnS hn1 hT
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have : g = 1 := by have := hv.1; omega
    subst this
    exact B hv
  · have := A (hmax hg)
    omega

/-- A certificate bounds the bid cap of a symmetric pure equilibrium under rule `R`: walking up
the blocks from the top, the state of each block has `T ≥ 1 +` the sum of the gaps above it; at the
lowest block, of size `c(0)`, this gives `y + 1 ≤ T (c 0) (c 0)`. -/
theorem bound_of_cert (hx : 1 ≤ x) (hxy : x ≤ y) {β : Fin (x + 1) → Fin (y + 1)}
    (h : IsSymEq .R β) {T : ℕ → ℕ → ℕ} (hc : CertOK (x + 1) T) :
    1 ≤ c β 0 ∧ c β 0 ≤ x ∧ y + 1 ≤ T (c β 0) (c β 0) := by
  obtain ⟨hβ, h0, htop⟩ := lem_pv_c .R hx h
  have claim : ∀ k, ∀ v : Fin (x + 1), y - (β v : ℕ) = k →
      (y - β v) + 1 ≤ T #{u | (β u : ℕ) < β v + 1} (c β (β v)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro v hk
    have hvy := Nat.lt_succ_iff.1 (β v).2
    rcases Nat.lt_or_ge (β v : ℕ) y with hlt | hge
    · -- the block above that of `v` begins at the value `w`
      set w := #{u | (β u : ℕ) < β v + 1} with hw
      have hiff : ∀ u : Fin (x + 1), (β u : ℕ) < β v + 1 ↔ (u : ℕ) < w :=
        fun u => lt_iff_lt_card hβ u _
      have hvw : (v : ℕ) < w := (hiff v).1 (by omega)
      have hwx : w ≤ x := by
        by_contra hc'
        have := (hiff (Fin.last x)).2 (by simp; omega)
        omega
      have hwq : w < x + 1 := by omega
      set b' := (β ⟨w, hwq⟩ : ℕ) with hb'
      have hb'gt : (β v : ℕ) < b' := by
        have := (hiff ⟨w, hwq⟩).not.2 (by simp)
        omega
      have hb'y : b' ≤ y := Nat.lt_succ_iff.1 (β ⟨w, hwq⟩).2
      have hbw1 : bv β (w - 1) = β v := by
        rw [bv_of_lt β (by omega)]
        have e1 := (hiff ⟨w - 1, by omega⟩).2 (by simp; omega)
        have e2 : (β v : ℕ) ≤ β ⟨w - 1, by omega⟩ := hβ (Fin.mk_le_mk.2 (by omega))
        omega
      have hbw : bv β w = b' := bv_of_lt β hwq
      have hbd : bv β (w - 1) < bv β w := by rw [hbw1, hbw]; exact hb'gt
      have hV := valid_at_boundary h (by omega : 1 ≤ w) hwx hbd
      rw [hbw1, hbw] at hV
      -- the values below `b' + 1` are `w + c(b')`
      have hset : (Finset.univ.filter fun u : Fin (x + 1) => (β u : ℕ) < b') =
          Finset.univ.filter fun u : Fin (x + 1) => (β u : ℕ) < β v + 1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu
          by_contra hcon
          have h1 := (hiff u).not.1 hcon
          have h2 : (β ⟨w, hwq⟩ : ℕ) ≤ β u := hβ (Fin.mk_le_mk.2 (by omega))
          omega
        · intro hu
          omega
      have hcnt : #{u | (β u : ℕ) < b' + 1} = w + c β b' := by
        rw [card_lt_succ, hset]
      have IH := ih (y - b') (by omega) ⟨w, hwq⟩ rfl
      rw [← hb', hcnt] at IH
      have hcv : c β (β v) ≤ w := by
        have := card_lt_succ β (β v)
        omega
      have hcb' : w + c β b' ≤ x + 1 := by
        rw [← hcnt]
        exact card_lt_le β _
      have hc1 := c_pos β v
      have hc2 : 1 ≤ c β b' := c_pos β ⟨w, hwq⟩
      have step := cert_step hc (N := w) (last := c β (β v)) (n := c β b') (g := b' - β v)
        (by omega) hwq hc1 hcv hc2 (by omega) (by omega) hV
      omega
    · -- the top block: `T S (c y) = 1`
      have hy : (β v : ℕ) = y := le_antisymm hvy hge
      have hall : #{u | (β u : ℕ) < β v + 1} = x + 1 := by
        rw [Finset.filter_true_of_mem (fun u _ => by
          have := Nat.lt_succ_iff.1 (β u).2
          omega)]
        simp
      rw [hall, hc.1 _ (c_le β _) (c_pos β v), hy]
      omega
  have h1 := claim y 0 (by rw [h0]; rfl)
  rw [h0] at h1
  have hc0 : #{u | (β u : ℕ) < 0 + 1} = c β 0 := by
    rw [card_lt_succ]
    simp
  rw [hc0] at h1
  have hc0pos : 1 ≤ c β 0 := by
    have := c_pos β 0
    rwa [h0] at this
  have hc0x : c β 0 ≤ x := by
    have e1 := card_lt_add_card_ge β 1
    have e2 : #{u | (β u : ℕ) < 1} = c β 0 := by
      have := card_lt_succ β 0
      simpa using this
    have e3 := G_pos β (Fin.last x) (j := 1) (by rw [htop]; omega)
    omega
  exact ⟨hc0pos, hc0x, by simpa using h1⟩

/-- The certificate tables: `tab[S][N][last]` is `1 +` the largest sum of the remaining
gaps from the state `(N, last)` if it can reach `S` under (T1)–(T3), and `0` otherwise;
computed by the backward dynamic programme over block structures, for `S = 2, …, 25`. -/
def tab : List (List (List ℕ)) := [
  [],
  [],
  -- S = 2
  [[0],
   [0, 2],
   [0, 1, 1]],
  -- S = 3
  [[0],
   [0, 0],
   [0, 3, 4],
   [0, 1, 1, 1]],
  -- S = 4
  [[0],
   [0, 0],
   [0, 5, 5],
   [0, 4, 0, 0],
   [0, 1, 1, 1, 1]],
  -- S = 5
  [[0],
   [0, 0],
   [0, 2, 4],
   [0, 3, 4, 0],
   [0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1]],
  -- S = 6
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 5, 5, 4],
   [0, 4, 0, 0, 0],
   [0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1]],
  -- S = 7
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 6, 6],
   [0, 5, 4, 0, 0],
   [0, 4, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 8
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 3, 6],
   [0, 5, 4, 0, 0],
   [0, 4, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 9
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 5, 5],
   [0, 3, 7, 4, 0],
   [0, 6, 4, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 10
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 5],
   [0, 3, 5, 5, 4],
   [0, 4, 4, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 11
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 3],
   [0, 3, 6, 0, 4],
   [0, 0, 7, 4, 0, 0],
   [0, 6, 5, 0, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 12
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 3],
   [0, 3, 6, 6, 4],
   [0, 0, 7, 4, 0, 0],
   [0, 6, 5, 0, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 13
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 0],
   [0, 0, 6, 5, 4, 0],
   [0, 4, 0, 0, 0, 0, 0],
   [0, 5, 5, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 14
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 7, 7],
   [0, 0, 6, 5, 4, 0],
   [0, 4, 6, 5, 0, 0, 0],
   [0, 5, 5, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 15
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 0],
   [0, 0, 6, 8, 8, 4],
   [0, 7, 0, 5, 0, 0, 0],
   [0, 0, 5, 0, 0, 0, 0, 0],
   [0, 7, 6, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 16
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 6, 8],
   [0, 0, 0, 9, 5, 4],
   [0, 4, 7, 0, 5, 0, 0],
   [0, 0, 8, 5, 0, 0, 0, 0],
   [0, 7, 6, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 17
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 6],
   [0, 0, 0, 7, 7, 5],
   [0, 4, 4, 8, 5, 0, 0],
   [0, 7, 6, 5, 0, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0, 0],
   [0, 6, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 18
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 6],
   [0, 0, 0, 4, 6, 5],
   [0, 4, 4, 0, 5, 0, 0],
   [0, 0, 5, 5, 0, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0, 0],
   [0, 6, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 19
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 7, 8, 8],
   [0, 4, 4, 0, 0, 5, 0],
   [0, 0, 7, 9, 5, 0, 0, 0],
   [0, 8, 0, 6, 0, 0, 0, 0, 0],
   [0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 7, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 20
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 7, 8, 8],
   [0, 4, 4, 0, 0, 5, 0],
   [0, 0, 7, 9, 5, 0, 0, 0],
   [0, 8, 0, 6, 0, 0, 0, 0, 0],
   [0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 7, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 21
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 0, 4, 9],
   [0, 4, 7, 7, 0, 5, 5],
   [0, 0, 8, 6, 5, 0, 0, 0],
   [0, 5, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 7, 6, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 22
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 0, 10, 10],
   [0, 4, 4, 7, 6, 0, 5],
   [0, 0, 0, 8, 6, 5, 0, 0],
   [0, 5, 5, 9, 6, 0, 0, 0, 0],
   [0, 8, 7, 6, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 23
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 0, 4, 4],
   [0, 4, 4, 7, 6, 0, 5],
   [0, 0, 0, 7, 6, 5, 0, 0],
   [0, 5, 5, 0, 6, 0, 0, 0, 0],
   [0, 0, 6, 6, 0, 0, 0, 0, 0, 0],
   [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 24
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 0, 4, 4],
   [0, 4, 4, 7, 7, 6, 5],
   [0, 0, 8, 7, 6, 5, 0, 0],
   [0, 5, 5, 0, 6, 0, 0, 0, 0],
   [0, 0, 6, 6, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 7, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]],
  -- S = 25
  [[0],
   [0, 0],
   [0, 2, 2],
   [0, 0, 0, 0],
   [0, 3, 3, 3, 3],
   [0, 0, 0, 0, 7, 7],
   [0, 4, 4, 4, 8, 6, 0],
   [0, 0, 0, 8, 9, 6, 5, 0],
   [0, 5, 5, 0, 0, 0, 0, 0, 0],
   [0, 0, 8, 7, 6, 0, 0, 0, 0, 0],
   [0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
]


/-- The table `T S N last`, read from `tab` (`0` outside). -/
def T (S N last : ℕ) : ℕ := ((tab.getD S []).getD N []).getD last 0

/-- The tables are certificates for `S = 2, …, 25` (kernel evaluation). -/
theorem certOK_tab : ∀ S ≤ 25, 2 ≤ S → CertOK S (T S) := by
  decide +kernel

/-- `ȳ(x) < x` for `4 ≤ x ≤ 24`: `T (x+1) n₀ n₀ ≤ x` for every size `1 ≤ n₀ ≤ x` of the lowest
block (kernel evaluation). -/
theorem tab_bound : ∀ S ≤ 25, 5 ≤ S → ∀ n₀ ≤ S - 1, 1 ≤ n₀ → T S n₀ n₀ ≤ S - 1 := by
  decide +kernel

/-- The bounds `T (x+1) n₀ n₀ ≤ ȳ(x) + 1` for `x ≤ 3`, with the values `ȳ(1) = 1`, `ȳ(2) = 3`,
`ȳ(3) = 4` of the paper (kernel evaluation). -/
theorem tab_small : (∀ n₀ ≤ 1, 1 ≤ n₀ → T 2 n₀ n₀ ≤ 2) ∧ (∀ n₀ ≤ 2, 1 ≤ n₀ → T 3 n₀ n₀ ≤ 4) ∧
    (∀ n₀ ≤ 3, 1 ≤ n₀ → T 4 n₀ n₀ ≤ 5) := by
  decide +kernel

/-- The dynamic programme for `4 ≤ x ≤ 24`: under rule `R` there is no symmetric pure equilibrium,
since it would need `y ≤ ȳ(x) < x`. -/
theorem no_symEq_R_mid (hx4 : 4 ≤ x) (hx24 : x ≤ 24) (hxy : x ≤ y)
    {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq .R β) : False := by
  obtain ⟨h1, h2, h3⟩ := bound_of_cert (by omega) hxy h (certOK_tab (x + 1) (by omega) (by omega))
  have := tab_bound (x + 1) (by omega) (by omega) (c β 0) (by omega) h1
  omega

/-- The dynamic programme for `x ≤ 3`: a symmetric pure equilibrium under rule `R` has
`y ≤ ȳ(x)`, with `ȳ(1) = 1`, `ȳ(2) = 3`, `ȳ(3) = 4`. -/
theorem cap_le_small (hx : 1 ≤ x) (hx3 : x ≤ 3) (hxy : x ≤ y)
    {β : Fin (x + 1) → Fin (y + 1)} (h : IsSymEq .R β) :
    (x = 1 → y ≤ 1) ∧ (x = 2 → y ≤ 3) ∧ (x = 3 → y ≤ 4) := by
  obtain ⟨h1, h2, h3⟩ := bound_of_cert hx hxy h (certOK_tab (x + 1) (by omega) (by omega))
  obtain ⟨s1, s2, s3⟩ := tab_small
  refine ⟨fun hx1 => ?_, fun hx2 => ?_, fun hx3' => ?_⟩
  · subst hx1
    have := s1 (c β 0) h2 h1
    change y + 1 ≤ T 2 (c β 0) (c β 0) at h3
    omega
  · subst hx2
    have := s2 (c β 0) h2 h1
    change y + 1 ≤ T 3 (c β 0) (c β 0) at h3
    omega
  · subst hx3'
    have := s3 (c β 0) h2 h1
    change y + 1 ≤ T 4 (c β 0) (c β 0) at h3
    omega

end War.PvTable
