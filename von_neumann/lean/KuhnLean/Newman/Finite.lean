import KuhnLean.Newman.Struct

/-!
# Newman's poker: the finite computation for the levels of Lemma 7

At a level `m ≥ 4`, the cards with `k ≤ m/2` are listed explicitly, each taking one of its best
options among checking and the bets of `U` (`used_dvd`); the cards with `2k > m` all bluff with
bets of `U` and lie above every `C_s` (`bluff_bets`), so they only add a number `G_s ≥ 0` to the
count `X_s` of Lemma 3. `feasible m b` decides whether some choice of the explicit cards satisfies
the conditions of Lemma 3 for some numbers `G_s`; it does not depend on `n`.

* `feasible_of_eqData`: an equilibrium at the level `m` makes `feasible m b` true;
* `feasible_false`: computed in the kernel, `feasible m b` is false for every level `m` listed by
  Lemma 7 and every `2 ≤ b ≤ m - 2`;
* `no_eqData_of_inL`: hence there is no equilibrium in pure strategies at these levels, for any `n`
  and any `b ≥ 2`.
-/

namespace Newman

open Finset

/-- The gain of the option `o` for the card `k` at the level `m`. -/
def gainL (m o k : ℕ) : ℤ := if o = 0 then 0 else gC (cdiv m (o + 2)) o k

/-- The largest gain of the card `k` at the level `m` with the bets up to `b`. -/
def maxGain (m b k : ℕ) : ℤ := (List.range (b + 1)).foldl (fun a o => max a (gainL m o k)) 0

/-- The best options of the card `k` among checking and the bets of `U`. -/
def bestU (m b k : ℕ) : List ℕ :=
  (List.range (b + 1)).filter
    (fun o => (o == 0 || m % (o + 2) == 0) && gainL m o k == maxGain m b k)

/-- All choices of best options for the cards of a list. -/
def assigns (m b : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | k :: ks => (bestU m b k).flatMap (fun o => (assigns m b ks).map (o :: ·))

/-- The number of the cards `k ≤ M` that bet `s` in the choice `e` and satisfy `p`. -/
def cntL (M : ℕ) (e : List ℕ) (s : ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range (M + 1)).filter (fun k => e.getD k 0 == s && p k)).length

/-- Lemma 3 for the bet `s` holds for some number of additional bluffs above every threshold. -/
def condU (s W Z Y X : ℕ) : Bool := (s + 2) * (X + (cdiv (s * W) (s + 2) - X - Y)) ≤ s * (Z + W)

/-- The choice `e` of the explicit cards passes Lemma 3 for every bet of `U`. -/
def checkOK (m b : ℕ) (e : List ℕ) : Bool :=
  (List.range (b + 1)).all fun s => s == 0 || m % (s + 2) != 0 ||
    (let C := cdiv m (s + 2); let M := m / 2
     condU s (cntL M e s (fun k => k + 1 < C)) (cntL M e s (fun k => k + 1 == C))
      (cntL M e s (fun k => k == C)) (cntL M e s (fun k => C < k)))

/-- Some equilibrium at the level `m` with the bets up to `b` might exist. -/
def feasible (m b : ℕ) : Bool :=
  (List.range (b + 1)).any (fun s => s != 0 && m % (s + 2) == 0) &&
    (assigns m b (List.range (m / 2 + 1))).any (checkOK m b)

/-- The levels left by Lemma 7. -/
def inL (m : ℕ) : Bool :=
  m ≤ 12 || (m % 3 == 0 && m ≤ 30) || m == 36 || m == 48 || m == 60 || m == 120

set_option maxRecDepth 100000 in
/-- The computation: no level of Lemma 7 passes for any `2 ≤ b ≤ m - 2`. -/
theorem feasible_false :
    ∀ m < 121, inL m = true → 4 ≤ m → ∀ b < m - 1, 2 ≤ b → feasible m b = false := by
  decide +kernel

/-! ### Soundness -/

lemma foldl_max_le (f : ℕ → ℤ) (x : ℤ) :
    ∀ (l : List ℕ) (a : ℤ), a ≤ x → (∀ o ∈ l, f o ≤ x) → l.foldl (fun a o => max a (f o)) a ≤ x
  | [], a, ha, _ => ha
  | o :: l, a, ha, hl => by
    simp only [List.foldl_cons]
    exact foldl_max_le f x l _ (max_le ha (hl o (by simp))) fun o' ho' => hl o' (by simp [ho'])

lemma le_foldl_max (f : ℕ → ℤ) :
    ∀ (l : List ℕ) (a : ℤ), a ≤ l.foldl (fun a o => max a (f o)) a ∧
      ∀ o ∈ l, f o ≤ l.foldl (fun a o => max a (f o)) a
  | [], a => ⟨le_rfl, by simp⟩
  | o :: l, a => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max a (f o))
    refine ⟨(le_max_left _ _).trans h1, fun o' ho' => ?_⟩
    rcases List.mem_cons.1 ho' with e | e
    · subst e; exact (le_max_right _ _).trans h1
    · exact h2 o' e

lemma mem_assigns (m b : ℕ) (f : ℕ → ℕ) :
    ∀ ks : List ℕ, (∀ k ∈ ks, f k ∈ bestU m b k) → ks.map f ∈ assigns m b ks
  | [], _ => by simp [assigns]
  | k :: ks, h => by
    simp only [List.map_cons, assigns, List.mem_flatMap, List.mem_map]
    exact ⟨f k, h k (by simp), _, mem_assigns m b f ks (fun k' hk' => h k' (by simp [hk'])), rfl⟩

lemma length_filter_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).filter p).length = ((Finset.range N).filter (fun k => p k = true)).card := by
  simp [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range]

variable {n b m : ℕ} {opt : ℕ → ℕ}

lemma cntK_congr (s : ℕ) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k ↔ Q k) : cntK n opt s P = cntK n opt s Q := by
  unfold cntK; congr 1; ext k; simp [hPQ]

lemma cntK_split (s : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    cntK n opt s P = cntK n opt s (fun k => P k ∧ Q k) + cntK n opt s (fun k => P k ∧ ¬ Q k) := by
  unfold cntK
  rw [← card_filter_add_card_filter_not (p := Q), filter_filter, filter_filter]
  congr 2 <;> ext k <;> simp [and_assoc]

lemma cntL_eq {M : ℕ} (s : ℕ) (p : ℕ → Bool) (hM : M < n) :
    cntL M ((List.range (M + 1)).map opt) s p = cntK n opt s (fun k => p k = true ∧ k ≤ M) := by
  unfold cntL cntK
  rw [length_filter_range]
  congr 1
  ext k
  simp only [mem_filter, mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hk, h1, h2⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range] at h1
    exact ⟨by omega, h1, h2, by omega⟩
  · rintro ⟨hk, h1, h2, h3⟩
    refine ⟨by omega, ?_, h2⟩
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    exact h1

lemma condU_of {s W Z Y X G : ℕ} (h1 : s * W ≤ (s + 2) * (Y + (X + G)))
    (h2 : (s + 2) * (X + G) ≤ s * (W + Z)) : condU s W Z Y X = true := by
  unfold condU
  rw [decide_eq_true_eq]
  have h3 : cdiv (s * W) (s + 2) ≤ Y + (X + G) := (cdiv_le_iff (by omega)).2 h1
  calc (s + 2) * (X + (cdiv (s * W) (s + 2) - X - Y)) ≤ (s + 2) * (X + G) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ s * (Z + W) := by rw [Nat.add_comm Z]; exact h2

theorem feasible_of_eqData (h : EqData n b m opt) (h4 : 4 ≤ m) : feasible m b = true := by
  have hlev := h.level_le h4
  set M := m / 2 with hMdef
  have hM : M < n := by omega
  unfold feasible
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨s0, hs0, hd⟩ := h.2
    rw [List.any_eq_true]
    refine ⟨s0, List.mem_range.2 (by have := (mem_Icc.1 hs0).2; omega), ?_⟩
    have := (mem_Icc.1 hs0).1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    exact ⟨by omega, Nat.mod_eq_zero_of_dvd hd⟩
  rw [List.any_eq_true]
  refine ⟨(List.range (M + 1)).map opt, mem_assigns m b opt _ fun k hk => ?_, ?_⟩
  · -- every explicit card takes one of the listed best options
    have hk' : k < n := by have := List.mem_range.1 hk; omega
    unfold bestU
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 (by have := h.1.le_b k hk'; omega), ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · by_cases h0 : opt k = 0
      · exact Or.inl h0
      · exact Or.inr (Nat.mod_eq_zero_of_dvd (h.used_dvd h4 hk' rfl h0))
    · have hg : ∀ o ∈ List.range (b + 1), gainL m o k ≤ gainL m (opt k) k := fun o ho =>
        h.best k hk' o (by have := List.mem_range.1 ho; omega)
      apply le_antisymm
      · exact (le_foldl_max (gainL m · k) _ 0).2 _
          (List.mem_range.2 (by have := h.1.le_b k hk'; omega))
      · exact foldl_max_le _ _ _ _ (h.gain_nonneg hk') hg
  · -- the conditions of Lemma 3 for the explicit cards
    unfold checkOK
    rw [List.all_eq_true]
    intro s hs
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    by_cases hs0 : s = 0
    · exact Or.inl (Or.inl hs0)
    by_cases hd : m % (s + 2) = 0
    swap
    · exact Or.inl (Or.inr hd)
    refine Or.inr ?_
    have hsI : s ∈ Icc 1 b := mem_Icc.2 ⟨by omega, by have := List.mem_range.1 hs; omega⟩
    have hdvd : (s + 2) ∣ m := Nat.dvd_of_mod_eq_zero hd
    set C := cdiv m (s + 2) with hCdef
    have hC1 : 1 ≤ C := one_le_cdiv (by omega) (by omega)
    have hCm : (s + 2) * C = m := mul_cdiv_of_dvd (by omega) hdvd
    have hCM : C ≤ M := by
      have : 3 * C ≤ m := by rw [← hCm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hcall : s * cntK n opt s (· + 1 < C) ≤ (s + 2) * cntK n opt s (C ≤ ·) :=
      h.1.call s hsI hC1
    have hfold : (s + 2) * cntK n opt s (C < ·) ≤ s * cntK n opt s (· < C) :=
      h.1.fold s hsI (show C < n by omega)
    rw [cntL_eq s _ hM, cntL_eq s _ hM, cntL_eq s _ hM, cntL_eq s _ hM]
    -- the counts
    have eW : cntK n opt s (fun k => decide (k + 1 < C) = true ∧ k ≤ M) =
        cntK n opt s (· + 1 < C) := cntK_congr s fun k => by simp; omega
    have eZ : cntK n opt s (fun k => (k + 1 == C) = true ∧ k ≤ M) =
        cntK n opt s (fun k => ¬ k + 1 < C ∧ k < C) := cntK_congr s fun k => by simp; omega
    have eY : cntK n opt s (fun k => (k == C) = true ∧ k ≤ M) =
        cntK n opt s (fun k => C ≤ k ∧ k = C) := cntK_congr s fun k => by simp; omega
    have eX : cntK n opt s (fun k => decide (C < k) = true ∧ k ≤ M) =
        cntK n opt s (fun k => C < k ∧ k ≤ M) := cntK_congr s fun k => by simp
    rw [eW, eZ, eY, eX]
    have s1 := cntK_split (n := n) (opt := opt) s (· < C) (· + 1 < C)
    have s1' : cntK n opt s (fun k => k < C ∧ k + 1 < C) = cntK n opt s (· + 1 < C) :=
      cntK_congr s fun k => by omega
    have s1'' : cntK n opt s (fun k => k < C ∧ ¬ k + 1 < C) =
        cntK n opt s (fun k => ¬ k + 1 < C ∧ k < C) := cntK_congr s fun k => by tauto
    have s2 := cntK_split (n := n) (opt := opt) s (C ≤ ·) (· = C)
    have s2' : cntK n opt s (fun k => C ≤ k ∧ ¬ k = C) = cntK n opt s (C < ·) :=
      cntK_congr s fun k => by omega
    have s3 := cntK_split (n := n) (opt := opt) s (C < ·) (· ≤ M)
    rw [s1', s1''] at s1
    rw [s2'] at s2
    refine condU_of (G := cntK n opt s (fun k => C < k ∧ ¬ k ≤ M)) ?_ ?_
    · rw [← s3, ← s2]; exact hcall
    · rw [← s3, ← s1]; exact hfold

lemma inL_le {m : ℕ} (h : inL m = true) : m < 121 := by
  unfold inL at h; simp at h; omega

/-- No equilibrium in pure strategies at the levels of Lemma 7, for any `n` and any `b ≥ 2`. -/
theorem no_eqData_of_inL (h : EqData n b m opt) (h4 : 4 ≤ m) (hL : inL m = true) (hb : 2 ≤ b) :
    False := by
  have h' : EqData n (min b (m - 2)) m opt := h.restrict h4 (min_le_left _ _) fun s hs hd => by
    have := Nat.le_of_dvd (by omega) hd
    exact le_min (mem_Icc.1 hs).2 (by omega)
  have := feasible_false m (inL_le hL) hL h4 (min b (m - 2)) (by omega) (by omega)
  rw [feasible_of_eqData h' h4] at this
  exact Bool.noConfusion this

end Newman
