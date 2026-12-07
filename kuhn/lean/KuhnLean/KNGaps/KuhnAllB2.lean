import KuhnLean.KNGaps.KuhnAllB1

/-!
# Kuhn poker: the optimal strategies of the first player as a set of vectors

Tools for part (b) of Theorem `thm:all` of *Kuhn Poker with n Cards and Any Bet Size*.

* Linear algebra: cutting a subspace with a linear functional that does not vanish on it lowers its
  dimension by one (`finrank_inf_ker`); the direction space of the affine hull of a set
  (`mem_vectorSpan_of_ev`, `vectorSpan_eq_of`).
* Polytopes: the set of the solutions of finitely many linear inequalities (`IsPolyhedron`) is the
  convex hull of finitely many points if it is bounded (`IsPolyhedron.eq_convexHull`).
* The vectors `Vec n` of the strategies of the first player, the strategy `str n v` of a vector, the
  quantities `w(d)` and `β b_H - (2 + β) b_L` as linear functionals `wF`, `bF` on vectors, and the
  set `Opt1 n β` of the optimal strategies through linear equations and inequalities
  (`mem_Opt1_iff`).
-/

namespace KNGaps.KuhnAll.BAux

open Kuhn KNGaps.KuhnLemHis Finset Filter Topology

/-! ## Linear algebra -/

section generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cutting a subspace with a linear functional that does not vanish on it lowers its dimension by
one. -/
lemma finrank_inf_ker [FiniteDimensional ℝ E] (U : Submodule ℝ E) (f : E →ₗ[ℝ] ℝ) {u : E}
    (hu : u ∈ U) (hf : f u ≠ 0) :
    Module.finrank ℝ ↥(U ⊓ LinearMap.ker f) + 1 = Module.finrank ℝ U := by
  have hsurj : Function.Surjective (f ∘ₗ U.subtype) := fun t =>
    ⟨(t / f u) • ⟨u, hu⟩, by simp [hf]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker (f ∘ₗ U.subtype)) =
      Module.finrank ℝ ↥(U ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq U, LinearMap.ker_comp, Submodule.map_comap_subtype]
  omega

/-- A number that is positive, or zero and about to increase, stays positive for a while. -/
lemma ev_pos {a b : ℝ} (h : 0 < a ∨ (a = 0 ∧ 0 < b)) : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < a + κ * b := by
  rcases h with h | ⟨rfl, h⟩
  · have hc : Tendsto (fun κ : ℝ => a + κ * b) (𝓝[>] 0) (𝓝 (a + 0 * b)) :=
      (by fun_prop : Continuous fun κ : ℝ => a + κ * b).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact hc.eventually_const_lt (by simpa using h)
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    rw [zero_add]
    exact mul_pos hκ h

/-- If small steps in the direction `v` from a point of `s` stay in `s`, then `v` lies in the
direction space of the affine hull of `s`. -/
lemma mem_vectorSpan_of_ev {s : Set E} {p v : E} (hp : p ∈ s)
    (h : ∀ᶠ κ in 𝓝[>] (0 : ℝ), p + κ • v ∈ s) : v ∈ vectorSpan ℝ s := by
  obtain ⟨κ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  have h2' : (0 : ℝ) < κ := h2
  have h3 := vsub_mem_vectorSpan ℝ h1 hp
  rw [vsub_eq_sub, add_sub_cancel_left] at h3
  have h4 := Submodule.smul_mem _ κ⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ h2'.ne', one_smul] at h4

/-- A set whose differences lie in a subspace `W`, and in whose direction space there is a direction
`v₀` such that the directions `v₀ + κ v` with `v ∈ W` and small `κ > 0` lie in it too, has the
direction space `W`. -/
lemma vectorSpan_eq_of {s : Set E} {W : Submodule ℝ E} {v₀ : E}
    (h1 : ∀ p ∈ s, ∀ q ∈ s, p - q ∈ W) (h0 : v₀ ∈ vectorSpan ℝ s)
    (h2 : ∀ v ∈ W, ∀ᶠ κ in 𝓝[>] (0 : ℝ), v₀ + κ • v ∈ vectorSpan ℝ s) : vectorSpan ℝ s = W := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact h1 p hp q hq
  · intro v hv
    obtain ⟨κ, k1, k2⟩ := ((h2 v hv).and self_mem_nhdsWithin).exists
    have k2' : (0 : ℝ) < κ := k2
    have k3 := Submodule.sub_mem _ k1 h0
    rw [add_sub_cancel_left] at k3
    have k4 := Submodule.smul_mem _ κ⁻¹ k3
    rwa [smul_smul, inv_mul_cancel₀ k2'.ne', one_smul] at k4

end generic

/-! ## Polytopes -/

section polytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set of the solutions of finitely many linear inequalities. -/
def IsPolyhedron (s : Set E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ), s = {v | ∀ i, f i v ≤ b i}

lemma IsPolyhedron.univ : IsPolyhedron (Set.univ : Set E) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by ext v; simp⟩

lemma IsPolyhedron.le (f : E →ₗ[ℝ] ℝ) (b : ℝ) : IsPolyhedron {v | f v ≤ b} :=
  ⟨Unit, inferInstance, fun _ => f, fun _ => b, by ext v; simp⟩

lemma IsPolyhedron.iInter {κ : Type} [Finite κ] {s : κ → Set E} (h : ∀ k, IsPolyhedron (s k)) :
    IsPolyhedron {v | ∀ k, v ∈ s k} := by
  choose ι hι f b hs using h
  refine ⟨Σ k, ι k, inferInstance, fun i => f i.1 i.2, fun i => b i.1 i.2, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Sigma.forall]
  refine forall_congr' fun k => ?_
  rw [hs k]
  rfl

lemma IsPolyhedron.inter {s t : Set E} (hs : IsPolyhedron s) (ht : IsPolyhedron t) :
    IsPolyhedron (s ∩ t) := by
  have := IsPolyhedron.iInter (κ := Bool) (s := fun k => if k then s else t)
    (fun k => by cases k <;> simpa)
  convert this using 1
  ext v
  simp [and_comm]

lemma IsPolyhedron.eq (f : E →ₗ[ℝ] ℝ) (b : ℝ) : IsPolyhedron {v | f v = b} := by
  have := (IsPolyhedron.le f b).inter (IsPolyhedron.le (-f) (-b))
  convert this using 1
  ext v
  simp [le_antisymm_iff]

lemma IsPolyhedron.imp {P : Prop} {s : Set E} (h : IsPolyhedron s) :
    IsPolyhedron {v | P → v ∈ s} := by
  by_cases hP : P
  · simpa [hP] using h
  · simpa [hP] using IsPolyhedron.univ

lemma IsPolyhedron.convex {s : Set E} (h : IsPolyhedron s) : Convex ℝ s := by
  obtain ⟨ι, -, f, b, rfl⟩ := h
  rw [Set.ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (b i)

end polytope

section polytope'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma IsPolyhedron.isClosed {s : Set E} (h : IsPolyhedron s) : IsClosed s := by
  obtain ⟨ι, -, f, b, rfl⟩ := h
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (LinearMap.continuous_of_finiteDimensional (f i)) continuous_const

omit [FiniteDimensional ℝ E] in
/-- A polyhedron has finitely many extreme points: an extreme point is determined by the
inequalities that it satisfies with equality. -/
lemma IsPolyhedron.finite_extremePoints {s : Set E} (h : IsPolyhedron s) :
    (s.extremePoints ℝ).Finite := by
  obtain ⟨ι, hι, f, b, rfl⟩ := h
  have : Finite (Set ι) := inferInstance
  refine Set.Finite.of_finite_image (f := fun x => {i | f i x = b i}) (Set.toFinite _) ?_
  intro x hx y hy hxy
  rw [mem_extremePoints] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hy1 := hy.1
  have key : ∀ i, f i x = b i → f i y = b i := fun i hi => by
    have : i ∈ {i | f i x = b i} := hi
    rw [show {i | f i x = b i} = {i | f i y = b i} from hxy] at this
    exact this
  have ev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i,
      f i (x + κ • (y - x)) ≤ b i ∧ f i (x - κ • (y - x)) ≤ b i := by
    refine eventually_all.2 fun i => ?_
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    rcases (hx1 i).lt_or_eq with hi | hi
    · filter_upwards [ev_pos (a := b i - f i x) (b := -(f i y - f i x)) (Or.inl (sub_pos.2 hi)),
        ev_pos (a := b i - f i x) (b := (f i y - f i x)) (Or.inl (sub_pos.2 hi))] with κ k1 k2
      constructor <;> linarith
    · refine Eventually.of_forall fun κ => ?_
      rw [key i hi, hi]
      constructor <;> simp
  obtain ⟨κ, k1, k2⟩ := (ev.and self_mem_nhdsWithin).exists
  have k2' : (0 : ℝ) < κ := k2
  have hmid : x ∈ openSegment ℝ (x + κ • (y - x)) (x - κ • (y - x)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have e := (hx2 _ (fun i => (k1 i).1) _ (fun i => (k1 i).2) hmid).1
  rw [add_eq_left, smul_eq_zero] at e
  rcases e with e | e
  · exact absurd e k2'.ne'
  · exact (sub_eq_zero.1 e).symm

/-- A bounded set given by finitely many linear inequalities is a polytope: the convex hull of
finitely many points (its extreme points). -/
lemma IsPolyhedron.eq_convexHull {s : Set E} (h : IsPolyhedron s) (hb : Bornology.IsBounded s) :
    ∃ t : Finset E, s = convexHull ℝ (t : Set E) := by
  refine ⟨h.finite_extremePoints.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hc : IsCompact s := Metric.isCompact_of_isClosed_isBounded h.isClosed hb
  rw [← (h.finite_extremePoints.isClosed_convexHull ℝ).closure_eq,
    closure_convexHull_extremePoints hc h.convex]

end polytope'

/-! ## Strategies as vectors -/

/-- The space of the vectors of strategies of the first player. -/
abbrev Vec (n : ℕ) : Type := Fin n → Fin 3 → ℝ

/-- The coordinate of a vector for the action `a` (0: bet, 1: check and call, 2: check and fold)
with card `c`, for `1 ≤ c ≤ n`. -/
def co (n : ℕ) (a : Fin 3) (c : ℕ) : Vec n →ₗ[ℝ] ℝ :=
  if h : c - 1 < n then (LinearMap.proj a : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj ⟨c - 1, h⟩ else 0

/-- The strategy with the probabilities of the vector `v`. -/
def str (n : ℕ) (v : Vec n) : First ℝ :=
  ⟨fun c => co n 0 c v, fun c => co n 1 c v, fun c => co n 2 c v⟩

/-- `w(d)` as a linear functional on vectors. -/
noncomputable def wF (n : ℕ) (β : ℝ) (d : ℕ) : Vec n →ₗ[ℝ] ℝ :=
  β • (∑ c ∈ Ioc d n, co n 1 c - ∑ c ∈ Ico 1 d, co n 1 c) - (2 : ℝ) • ∑ c ∈ Ioc d n, co n 2 c

/-- `β b_H - (2 + β) b_L` as a linear functional on vectors. -/
noncomputable def bF (n : ℕ) (β : ℝ) : Vec n →ₗ[ℝ] ℝ :=
  β • ∑ c ∈ Ioc (dc2 n β) n, co n 0 c - (2 + β) • ∑ c ∈ Icc 1 (dc1 n β), co n 0 c

section vec

variable {n : ℕ} {β : ℝ}

lemma co_apply (a : Fin 3) (c : Fin n) (v : Vec n) : co n a (c + 1) v = v c a := by
  unfold co
  rw [dite_eq_left (by simp)]
  simp

lemma co_apply' (a : Fin 3) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ n) (v : Vec n) :
    co n a c v = v ⟨c - 1, by omega⟩ a := by
  unfold co
  rw [dite_eq_left (by omega)]
  simp

lemma wF_apply (d : ℕ) (v : Vec n) : wF n β d v = ww n β (str n v) d := by
  simp [wF, ww, hi, lo, str, LinearMap.sum_apply]

lemma bF_apply (v : Vec n) :
    bF n β v = β * bH n β (str n v) - (2 + β) * bL n β (str n v) := by
  simp [bF, bH, bL, str, LinearMap.sum_apply]

lemma vec1_str (v : Vec n) : vec1 n (str n v) = v := by
  ext c a
  fin_cases a
  · exact co_apply 0 c v
  · exact co_apply 1 c v
  · exact co_apply 2 c v

/-- The strategy of the vector of `x` agrees with `x` on the cards. -/
lemma str_vec1 (x : First ℝ) {c : ℕ} (hc : c ∈ Icc 1 n) : (str n (vec1 n x)).bet c = x.bet c ∧
    (str n (vec1 n x)).call c = x.call c ∧ (str n (vec1 n x)).fold c = x.fold c := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hc
  obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  simp only [str]
  rw [co_apply' 0 h1 h2, co_apply' 1 h1 h2, co_apply' 2 h1 h2]
  simp [vec1]

/-- The functional `wF n β d` at the vector of `x` is `w(d)` against `x`. -/
lemma wF_vec1 (x : First ℝ) {d : ℕ} (hd : d ≤ n) : wF n β d (vec1 n x) = ww n β x d := by
  have k1 : ∀ c ∈ Ioc d n, c ∈ Icc 1 n := fun c hc => by
    rw [mem_Ioc] at hc; exact mem_Icc.2 ⟨by omega, hc.2⟩
  have k2 : ∀ c ∈ Ico 1 d, c ∈ Icc 1 n := fun c hc => by
    rw [mem_Ico] at hc; exact mem_Icc.2 ⟨hc.1, by omega⟩
  rw [wF_apply]
  unfold ww hi lo
  rw [sum_congr rfl fun c hc => (str_vec1 x (k1 c hc)).2.1,
    sum_congr rfl fun c hc => (str_vec1 x (k2 c hc)).2.1,
    sum_congr rfl fun c hc => (str_vec1 x (k1 c hc)).2.2]

/-- An optimal strategy stays optimal when only its probabilities outside the deck change. -/
lemma optX_congr {x x' : First ℝ} (h : ∀ c ∈ Icc 1 n, x'.bet c = x.bet c ∧ x'.call c = x.call c ∧
    x'.fold c = x.fold c) (hx : OptX n β x) : OptX n β x' := by
  refine ⟨fun c hc => ?_, fun y hy => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := h c hc
    rw [e1, e2, e3]
    exact hx.1 c hc
  · have : payoff n β x' y = payoff n β x y := by
      unfold payoff
      refine sum_congr rfl fun c hc => sum_congr rfl fun d _ => ?_
      obtain ⟨e1, e2, e3⟩ := h c hc
      unfold dealPayoff
      rw [e1, e2, e3]
    rw [this]
    exact hx.2 y hy

/-- A vector belongs to an optimal strategy if and only if its own strategy is optimal. -/
lemma mem_Opt1 (v : Vec n) : v ∈ Opt1 n β ↔ OptX n β (str n v) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact optX_congr (fun c hc => str_vec1 x hc) hx
  · exact fun h => ⟨_, h, (vec1_str v).symm⟩

/-- The actions that an optimal strategy does not take: betting with the cards from `d₁ + 1` to
`d₂`, checking and calling below `d₁`, and at `d₁` if `φ > 0`, and checking and folding above `d₂`,
and at `d₂` if `ψ > 0`. -/
def Forb (n : ℕ) (β : ℝ) (c : ℕ) (a : Fin 3) : Prop :=
  (a = 0 ∧ dc1 n β < c ∧ c ≤ dc2 n β) ∨
  (a = 1 ∧ (c < dc1 n β ∨ (c = dc1 n β ∧ Int.fract (mu n β) ≠ 0))) ∨
  (a = 2 ∧ (dc2 n β < c ∨ (c = dc2 n β ∧ Int.fract (nu n β) ≠ 0)))

/-- The set of the optimal strategies, as vectors, through linear equations and inequalities. -/
lemma mem_Opt1_iff (hβ : 0 < β) (hn : n0 β ≤ n) (v : Vec n) : v ∈ Opt1 n β ↔
    (∀ c a, 0 ≤ v c a) ∧ (∀ c, v c 0 + v c 1 + v c 2 = 1) ∧
    (∀ (c : Fin n) (a : Fin 3), Forb n β (c + 1) a → v c a = 0) ∧ bF n β v = 0 ∧
    (Int.fract (mu n β) ≠ 0 → wF n β (dc1 n β) v = 0) ∧
    (Int.fract (nu n β) ≠ 0 → wF n β (dc2 n β) v = 0) ∧
    (∀ c : Fin n, ((c : ℕ) + 1 < dc1 n β ∨ dc2 n β < (c : ℕ) + 1) → wF n β (c + 1) v ≤ 0) ∧
    (∀ c : Fin n, (dc1 n β ≤ (c : ℕ) + 1 ∧ (c : ℕ) + 1 ≤ dc2 n β) → 0 ≤ wF n β (c + 1) v) := by
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn
  have hφ0 := Int.fract_nonneg (mu n β)
  have hψ0 := Int.fract_nonneg (nu n β)
  rw [mem_Opt1]
  constructor
  · intro hx
    have hf := hx.1
    have hc := condB_of_optX hβ hn hx
    have mem : ∀ c : Fin n, (c : ℕ) + 1 ∈ Icc 1 n := fun c => mem_Icc.2 ⟨by omega, by omega⟩
    refine ⟨fun c a => ?_, fun c => ?_, fun c a h => ?_, ?_, fun h => ?_, fun h => ?_,
      fun c h => ?_, fun c h => ?_⟩
    · obtain ⟨k1, k2, k3, -⟩ := hf _ (mem c)
      rw [← co_apply a c v]
      fin_cases a
      · exact k1
      · exact k2
      · exact k3
    · obtain ⟨-, -, -, k4⟩ := hf _ (mem c)
      rw [← co_apply 0 c v, ← co_apply 1 c v, ← co_apply 2 c v]
      exact k4
    · rw [← co_apply a c v]
      rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1 | ⟨h1, h2⟩⟩ | ⟨rfl, h1 | ⟨h1, h2⟩⟩
      · rcases h2.lt_or_eq with h3 | h3
        · exact hc.mid _ h1 h3
        · rw [h3]; exact hc.atd2
      · exact hc.low _ (by omega) h1
      · rw [h1]; exact hc.atd1 h2
      · exact hc.high _ h1 (by omega)
      · rw [h1]; exact hc.atd2' h2
    · rw [bF_apply, hc.bets, sub_self]
    · rw [wF_apply]; exact hc.w_d1 (lt_of_le_of_ne hφ0 (Ne.symm h))
    · rw [wF_apply]; exact hc.w_d2 (lt_of_le_of_ne hψ0 (Ne.symm h))
    · rw [wF_apply]
      rcases h with h | h
      · exact hc.w_low _ (by omega) h
      · exact hc.w_high _ h (by omega)
    · rw [wF_apply]; exact hc.w_mid _ h.1 h.2
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have crd : ∀ c, 1 ≤ c → c ≤ n → ∃ e : Fin n, c = (e : ℕ) + 1 := fun c k1 k2 =>
      ⟨⟨c - 1, by omega⟩, by simp; omega⟩
    have hz : ∀ c a, 1 ≤ c → c ≤ n → Forb n β c a → co n a c v = 0 := fun c a k1 k2 k3 => by
      obtain ⟨e, rfl⟩ := crd c k1 k2
      rw [co_apply]
      exact h3 e a k3
    refine optX_of_condB hβ hn (fun c hc => ?_) ?_
    · obtain ⟨e, rfl⟩ := crd c (mem_Icc.1 hc).1 (mem_Icc.1 hc).2
      simp only [str, co_apply]
      exact ⟨h1 e 0, h1 e 1, h1 e 2, h2 e⟩
    · refine
        { low := fun c k1 k2 => hz c 1 k1 (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl k2⟩))
          atd1 := fun k => hz _ 1 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, k⟩⟩))
          mid := fun c k1 k2 => hz c 0 (by omega) (by omega) (Or.inl ⟨rfl, k1, k2.le⟩)
          atd2 := hz _ 0 (by omega) (by omega) (Or.inl ⟨rfl, by omega, le_rfl⟩)
          atd2' := fun k => hz _ 2 (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, k⟩⟩))
          high := fun c k1 k2 => hz c 2 (by omega) k2 (Or.inr (Or.inr ⟨rfl, Or.inl k1⟩))
          bets := by
            rw [bF_apply] at h4
            linarith
          w_low := fun d k1 k2 => ?_
          w_mid := fun d k1 k2 => ?_
          w_high := fun d k1 k2 => ?_
          w_d1 := fun k => by rw [← wF_apply]; exact h5 k.ne'
          w_d2 := fun k => by rw [← wF_apply]; exact h6 k.ne' }
      · obtain ⟨e, rfl⟩ := crd d k1 (by omega)
        rw [← wF_apply]
        exact h7 e (Or.inl k2)
      · obtain ⟨e, rfl⟩ := crd d (by omega) (by omega)
        rw [← wF_apply]
        exact h8 e ⟨k1, k2⟩
      · obtain ⟨e, rfl⟩ := crd d (by omega) k2
        rw [← wF_apply]
        exact h7 e (Or.inr k1)

end vec

end KNGaps.KuhnAll.BAux
