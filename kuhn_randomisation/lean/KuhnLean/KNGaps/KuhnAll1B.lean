import KuhnLean.KNGaps.KuhnAllDefs

/-!
# Kuhn poker: the optimal strategies of each player form a polytope

For Corollary `cor:all1` (and Theorem `thm:all`) of *Kuhn Poker with n Cards and Any Bet Size*: for
every deck and every bet, the sets `Opt1 n β` and `Opt2 n β` of the optimal strategies, as vectors,
are polytopes, that is, convex hulls of finitely many points (`opt1_isPolytope`, `opt2_isPolytope`).

* `IsPolytope`: the definition; `isPolytope_of_ineqs`: a bounded set that is described by finitely
  many linear inequalities is a polytope (a compact convex set is the closed convex hull of its
  extreme points, and an extreme point is determined by the inequalities that hold there with
  equality, so that there are only finitely many).
* `mem_Opt1`, `mem_Opt2`: the linear inequalities that describe the optimal strategies; they compare
  the strategy with the finitely many pure strategies of the other player (`pure2`, `pure1`).
-/

namespace KNGaps.KuhnAll1

open Kuhn KNGaps.KuhnAll Finset

/-! ## Polytopes -/

/-- A polytope: the convex hull of finitely many points. -/
def IsPolytope {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∃ s : Set V, s.Finite ∧ S = convexHull ℝ s

section polytope

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bounded set that is described by finitely many linear inequalities is a polytope. -/
theorem isPolytope_of_ineqs [FiniteDimensional ℝ V] {ι : Type*} [Finite ι] (f : ι → V →ₗ[ℝ] ℝ)
    (b : ι → ℝ) (hb : Bornology.IsBounded {v | ∀ i, f i v ≤ b i}) :
    IsPolytope {v | ∀ i, f i v ≤ b i} := by
  set S := {v | ∀ i, f i v ≤ b i} with hS
  have hcont : ∀ i, Continuous (f i) := fun i => (f i).continuous_of_finiteDimensional
  have hclosed : IsClosed S := by
    rw [hS, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hb
  have hconv : Convex ℝ S := by
    rw [hS, Set.ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (b i)
  -- an extreme point is determined by the inequalities that hold there with equality
  have hfin : (S.extremePoints ℝ).Finite := by
    refine Set.Finite.of_injOn (f := fun v => {i | f i v = b i}) (Set.mapsTo_univ _ _) ?_
      Set.finite_univ
    intro v hv w hw hvw
    by_contra hne
    have hvS : ∀ i, f i v ≤ b i := hv.1
    have hev : ∀ᶠ t in nhds (0 : ℝ),
        ∀ i, f i (v + t • (w - v)) ≤ b i ∧ f i (v - t • (w - v)) ≤ b i := by
      rw [Filter.eventually_all]
      intro i
      by_cases h : f i v = b i
      · have hw' : f i w = b i := (Set.ext_iff.1 hvw i).1 h
        refine Filter.Eventually.of_forall fun t => ?_
        simp [h, hw']
      · have hlt : f i v < b i := lt_of_le_of_ne (hvS i) h
        have c1 : Continuous fun t : ℝ => f i (v + t • (w - v)) := (hcont i).comp (by fun_prop)
        have c2 : Continuous fun t : ℝ => f i (v - t • (w - v)) := (hcont i).comp (by fun_prop)
        have e1 : ∀ᶠ t in nhds (0 : ℝ), f i (v + t • (w - v)) < b i :=
          (c1.tendsto 0).eventually_lt_const (by simpa using hlt)
        have e2 : ∀ᶠ t in nhds (0 : ℝ), f i (v - t • (w - v)) < b i :=
          (c2.tendsto 0).eventually_lt_const (by simpa using hlt)
        filter_upwards [e1, e2] with t k1 k2 using ⟨k1.le, k2.le⟩
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    have k := hv.2 (x₁ := v + t • (w - v)) (fun i => (ht i).1) (x₂ := v - t • (w - v))
      (fun i => (ht i).2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have k' : t • (w - v) = 0 := by simpa using k
    rcases smul_eq_zero.1 k' with h | h
    · exact absurd h (ne_of_gt ht0)
    · exact hne (sub_eq_zero.1 h).symm
  refine ⟨S.extremePoints ℝ, hfin, ?_⟩
  have h := closure_convexHull_extremePoints hcomp hconv
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at h
  exact h.symm

/-- The same for two families of linear inequalities. -/
lemma isPolytope_of_ineqs₂ [FiniteDimensional ℝ V] {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) (g : κ → V →ₗ[ℝ] ℝ) (c : κ → ℝ) {S : Set V}
    (hS : ∀ v, v ∈ S ↔ (∀ i, f i v ≤ b i) ∧ ∀ j, g j v ≤ c j) (hb : Bornology.IsBounded S) :
    IsPolytope S := by
  have e : S = {v | ∀ i : ι ⊕ κ, Sum.elim f g i v ≤ Sum.elim b c i} := by
    ext v
    rw [hS v]
    simp [Sum.forall]
  rw [e] at hb ⊢
  exact isPolytope_of_ineqs _ _ hb

end polytope

/-! ## Strategies as vectors -/

section vectors

/-- A sum over the cards `1, …, n` as a sum over `Fin n`. -/
lemma sum_Icc_fin (n : ℕ) (g : ℕ → ℝ) : ∑ c ∈ Icc 1 n, g c = ∑ i : Fin n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]
    simp

/-- The strategy of the first player with a given vector. -/
def unvec1 (n : ℕ) (v : Fin n → Fin 3 → ℝ) : First ℝ where
  bet c := if h : c - 1 < n then v ⟨c - 1, h⟩ 0 else 0
  call c := if h : c - 1 < n then v ⟨c - 1, h⟩ 1 else 0
  fold c := if h : c - 1 < n then v ⟨c - 1, h⟩ 2 else 0

lemma vec1_unvec1 (n : ℕ) (v : Fin n → Fin 3 → ℝ) : vec1 n (unvec1 n v) = v := by
  ext i j
  fin_cases j <;> simp [vec1, unvec1]

/-- The strategy of the second player with a given vector. -/
def unvec2 (n : ℕ) (v : Fin n → Fin 2 → ℝ) : Second ℝ where
  call d := if h : d - 1 < n then v ⟨d - 1, h⟩ 0 else 0
  bet d := if h : d - 1 < n then v ⟨d - 1, h⟩ 1 else 0

lemma vec2_unvec2 (n : ℕ) (v : Fin n → Fin 2 → ℝ) : vec2 n (unvec2 n v) = v := by
  ext i j
  fin_cases j <;> simp [vec2, unvec2]

/-- A coordinate of a vector. -/
def coord {n k : ℕ} (i : Fin n) (j : Fin k) : (Fin n → Fin k → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i : (Fin n → Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))

lemma coord_apply {n k : ℕ} (i : Fin n) (j : Fin k) (v : Fin n → Fin k → ℝ) :
    coord i j v = v i j := rfl

/-- The payoff against `y` as a linear function of the first player's vector. -/
noncomputable def payLin1 (n : ℕ) (β : ℝ) (y : Second ℝ) : (Fin n → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (WB n β y (i + 1) • coord i 0 + WK n β y (i + 1) • coord i 1 +
    WF n β y (i + 1) • coord i 2)

lemma payoff_vec1 (n : ℕ) (β : ℝ) (x : First ℝ) (y : Second ℝ) :
    payoff n β x y = payLin1 n β y (vec1 n x) := by
  rw [payoff_eq_W, sum_Icc_fin, payLin1, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coord_apply, vec1, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The part of the payoff against `x` that depends on `y`, as a linear function of the second
player's vector. -/
noncomputable def payLin2 (n : ℕ) (β : ℝ) (x : First ℝ) : (Fin n → Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (zz n β x (i + 1) • coord i 0 + ww n β x (i + 1) • coord i 1)

lemma payoff_vec2 (n : ℕ) (β : ℝ) (x : First ℝ) (y : Second ℝ) :
    payoff n β x y = payoff n β x never + payLin2 n β x (vec2 n y) := by
  rw [payoff_eq_zw, sum_Icc_fin, payLin2, LinearMap.sum_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coord_apply, vec2, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end vectors

/-! ## The first player -/

section opt1

/-- The second player's pure strategy that calls with the cards of `A` and bets after a check with
the cards of `B`. -/
def pure2 (A B : Finset ℕ) : Second ℝ where
  call d := if d ∈ A then 1 else 0
  bet d := if d ∈ B then 1 else 0

lemma pure2_isSecond (n : ℕ) (A B : Finset ℕ) : IsSecond n (pure2 A B) := by
  intro d _
  simp only [pure2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num

/-- A best reply of the second player that is given by two sets of cards. -/
lemma payoff_bestY_pure2 (n : ℕ) (β : ℝ) (x : First ℝ) :
    ∃ A ∈ (Icc 1 n).powerset, ∃ B ∈ (Icc 1 n).powerset,
      payoff n β x (pure2 A B) = payoff n β x (bestY n β x) := by
  refine ⟨(Icc 1 n).filter (fun d => zz n β x d < 0), mem_powerset.2 (filter_subset _ _),
    (Icc 1 n).filter (fun d => ww n β x d < 0), mem_powerset.2 (filter_subset _ _), ?_⟩
  rw [payoff_eq_zw n β x (pure2 _ _), payoff_eq_zw n β x (bestY n β x)]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  simp only [pure2, bestY, mem_filter, hd, true_and]

/-- A vector describes an optimal strategy of the first player if and only if it satisfies finitely
many linear conditions: the probabilities are not negative and sum to one at each card, and the
strategy wins at least `valueSum n β` against every pure strategy. -/
lemma mem_Opt1 (n : ℕ) (β : ℝ) (v : Fin n → Fin 3 → ℝ) : v ∈ Opt1 n β ↔
    (∀ i : Fin n, 0 ≤ v i 0 ∧ 0 ≤ v i 1 ∧ 0 ≤ v i 2 ∧ v i 0 + v i 1 + v i 2 = 1) ∧
    ∀ q : (Icc 1 n).powerset × (Icc 1 n).powerset,
      valueSum n β ≤ payLin1 n β (pure2 q.1 q.2) v := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun i => ?_, fun q => ?_⟩
    · have h := hx1 (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      simpa [vec1] using h
    · rw [← payoff_vec1]
      exact hx2 _ (pure2_isSecond n _ _)
  · rintro ⟨h1, h2⟩
    refine ⟨unvec1 n v, ⟨fun c hc => ?_, fun y hy => ?_⟩, (vec1_unvec1 n v).symm⟩
    · obtain ⟨c1, c2⟩ := mem_Icc.1 hc
      have hlt : c - 1 < n := by omega
      simpa [unvec1, hlt] using h1 ⟨c - 1, hlt⟩
    · obtain ⟨A, hA, B, hB, e⟩ := payoff_bestY_pure2 n β (unvec1 n v)
      have k := h2 (⟨A, hA⟩, ⟨B, hB⟩)
      have k' := payoff_vec1 n β (unvec1 n v) (pure2 A B)
      rw [vec1_unvec1] at k'
      rw [← k', e, payoff_bestY] at k
      exact k.trans (Mn_le_payoff _ hy)

/-- The first player's optimal strategies form a polytope, for every deck and every bet. -/
theorem opt1_isPolytope (n : ℕ) (β : ℝ) : IsPolytope (Opt1 n β) := by
  refine isPolytope_of_ineqs₂ (V := Fin n → Fin 3 → ℝ)
    (ι := (Fin n × Fin 3) ⊕ (Fin n ⊕ Fin n))
    (κ := (Icc 1 n).powerset × (Icc 1 n).powerset)
    (Sum.elim (fun p => -coord p.1 p.2)
      (Sum.elim (fun i => coord i (0 : Fin 3) + coord i (1 : Fin 3) + coord i (2 : Fin 3))
        fun i => -(coord i (0 : Fin 3) + coord i (1 : Fin 3) + coord i (2 : Fin 3))))
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => -1))
    (fun q => -payLin1 n β (pure2 q.1 q.2)) (fun _ => -valueSum n β) (fun v => ?_) ?_
  · rw [mem_Opt1]
    refine and_congr ⟨fun h => ?_, fun h i => ?_⟩ ?_
    · rintro (⟨i, j⟩ | i | i)
      · obtain ⟨k0, k1, k2, -⟩ := h i
        fin_cases j <;> simpa [coord_apply]
      · simpa [coord_apply] using (h i).2.2.2.le
      · have := (h i).2.2.2.ge
        simp only [Sum.elim_inr, LinearMap.neg_apply, LinearMap.add_apply, coord_apply]
        linarith
    · have k0 := h (Sum.inl (i, 0))
      have k1 := h (Sum.inl (i, 1))
      have k2 := h (Sum.inl (i, 2))
      have k3 := h (Sum.inr (Sum.inl i))
      have k4 := h (Sum.inr (Sum.inr i))
      simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, LinearMap.add_apply,
        coord_apply] at k0 k1 k2 k3 k4
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · refine forall_congr' fun q => ?_
      rw [LinearMap.neg_apply, neg_le_neg_iff]
  · refine (Metric.isBounded_Icc (0 : Fin n → Fin 3 → ℝ) 1).subset fun v hv => ?_
    obtain ⟨h, -⟩ := (mem_Opt1 n β v).1 hv
    refine Set.mem_Icc.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · obtain ⟨k0, k1, k2, -⟩ := h i
      fin_cases j <;> simpa
    · obtain ⟨k0, k1, k2, k3⟩ := h i
      fin_cases j <;> simp <;> linarith

end opt1

/-! ## The second player -/

section opt2

/-- The first player's pure strategy that bets with the cards of `A`, checks and calls with the
other cards of `B`, and otherwise checks and folds. -/
def pure1 (A B : Finset ℕ) : First ℝ where
  bet c := if c ∈ A then 1 else 0
  call c := if c ∉ A ∧ c ∈ B then 1 else 0
  fold c := if c ∉ A ∧ c ∉ B then 1 else 0

lemma pure1_isFirst (n : ℕ) (A B : Finset ℕ) : IsFirst n (pure1 A B) := by
  intro c _
  simp only [pure1]
  split_ifs <;> simp_all

/-- A best reply of the first player that is given by two sets of cards. -/
lemma payoff_bestX_pure1 (n : ℕ) (β : ℝ) (y : Second ℝ) :
    ∃ A ∈ (Icc 1 n).powerset, ∃ B ∈ (Icc 1 n).powerset,
      payoff n β (pure1 A B) y = payoff n β (bestX n β y) y := by
  refine ⟨(Icc 1 n).filter (fun c => WB n β y c = Mx n β y c), mem_powerset.2 (filter_subset _ _),
    (Icc 1 n).filter (fun c => WK n β y c = Mx n β y c), mem_powerset.2 (filter_subset _ _), ?_⟩
  rw [payoff_eq_W, payoff_eq_W]
  refine sum_congr rfl fun c hc => ?_
  simp only [pure1, bestX, mem_filter, hc, true_and, ne_eq]

/-- A vector describes an optimal strategy of the second player if and only if it satisfies finitely
many linear inequalities: the probabilities lie between 0 and 1, and the strategy holds every pure
strategy of the first player to `valueSum n β`. -/
lemma mem_Opt2 (n : ℕ) (β : ℝ) (v : Fin n → Fin 2 → ℝ) : v ∈ Opt2 n β ↔
    (∀ i : Fin n, 0 ≤ v i 0 ∧ v i 0 ≤ 1 ∧ 0 ≤ v i 1 ∧ v i 1 ≤ 1) ∧
    ∀ q : (Icc 1 n).powerset × (Icc 1 n).powerset,
      payLin2 n β (pure1 q.1 q.2) v ≤ valueSum n β - payoff n β (pure1 q.1 q.2) never := by
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨fun i => ?_, fun q => ?_⟩
    · have h := hy1 (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      simpa [vec2] using h
    · have h1 := hy2 _ (pure1_isFirst n q.1 q.2)
      rw [payoff_vec2] at h1
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨unvec2 n v, ⟨fun d hd => ?_, fun x hx => ?_⟩, (vec2_unvec2 n v).symm⟩
    · obtain ⟨d1, d2⟩ := mem_Icc.1 hd
      have hlt : d - 1 < n := by omega
      simpa [unvec2, hlt] using h1 ⟨d - 1, hlt⟩
    · obtain ⟨A, hA, B, hB, e⟩ := payoff_bestX_pure1 n β (unvec2 n v)
      have k := h2 (⟨A, hA⟩, ⟨B, hB⟩)
      have k' := payoff_vec2 n β (pure1 A B) (unvec2 n v)
      rw [vec2_unvec2, e, payoff_bestX] at k'
      have k3 := payoff_le_Mx (β := β) (unvec2 n v) hx
      simp only at k
      linarith

/-- The second player's optimal strategies form a polytope, for every deck and every bet. -/
theorem opt2_isPolytope (n : ℕ) (β : ℝ) : IsPolytope (Opt2 n β) := by
  refine isPolytope_of_ineqs₂ (V := Fin n → Fin 2 → ℝ) (ι := (Fin n × Fin 2) ⊕ (Fin n × Fin 2))
    (κ := (Icc 1 n).powerset × (Icc 1 n).powerset)
    (Sum.elim (fun p => -coord p.1 p.2) (fun p => coord p.1 p.2))
    (Sum.elim (fun _ => 0) (fun _ => 1))
    (fun q => payLin2 n β (pure1 q.1 q.2))
    (fun q => valueSum n β - payoff n β (pure1 q.1 q.2) never) (fun v => ?_) ?_
  · rw [mem_Opt2]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h i => ?_⟩
    · rintro (⟨i, j⟩ | ⟨i, j⟩)
      · obtain ⟨k0, k1, k2, k3⟩ := h i
        fin_cases j <;> simpa [coord_apply]
      · obtain ⟨k0, k1, k2, k3⟩ := h i
        fin_cases j <;> simpa [coord_apply]
    · have k0 := h (Sum.inl (i, 0))
      have k1 := h (Sum.inl (i, 1))
      have k2 := h (Sum.inr (i, 0))
      have k3 := h (Sum.inr (i, 1))
      simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, coord_apply] at k0 k1 k2 k3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine (Metric.isBounded_Icc (0 : Fin n → Fin 2 → ℝ) 1).subset fun v hv => ?_
    obtain ⟨h, -⟩ := (mem_Opt2 n β v).1 hv
    refine Set.mem_Icc.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · obtain ⟨k0, k1, k2, k3⟩ := h i
      fin_cases j <;> simpa
    · obtain ⟨k0, k1, k2, k3⟩ := h i
      fin_cases j <;> simpa

end opt2

end KNGaps.KuhnAll1
