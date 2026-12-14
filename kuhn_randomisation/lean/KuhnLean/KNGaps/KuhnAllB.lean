import KuhnLean.KNGaps.KuhnAllB2

/-!
# Kuhn poker: all optimal strategies of the first player

Part (b) of Theorem `thm:all` of *Kuhn Poker with n Cards and Any Bet Size*, for `n ≥ n₁(β)`
(`thm_all_b`, the statement `Theorem24b`):

* a strategy of the first player is optimal if and only if it satisfies the conditions `CondB`
  (`optX_iff` in `KuhnAllB1`, which needs only `n ≥ n₀(β)`);
* the optimal strategies form a polytope (`thm_all_b_polytope`), of dimension
  `n - 2 + ε(φ) + ε(ψ)`, where `φ` and `ψ` are the fractional parts of `μ` and `ν`, `ε(0) = 1` and
  `ε(t) = -1` for `0 < t < 1`.

The dimension.  The direction space of the affine hull of the optimal strategies is the space `Wd`
of the vectors that sum to 0 at each card, vanish at the actions that are not allowed, and satisfy
the linear parts of `β b_H = (2 + β) b_L`, of `w(d₁) = 0` if `φ > 0` and of `w(d₂) = 0` if `ψ > 0`
(`span_eq`).  The differences of optimal strategies lie in `Wd`.  Conversely, let `v` be a direction
in `Wd` that raises the call at `d₁` and `w(d₁)` if `φ = 0`, and the fold at `d₂` and `w(d₂)` if
`ψ = 0`; from the optimal strategy `x°_n` of Lemma `lem:mixed`, which satisfies all the other
inequalities strictly, small steps in the direction `v` lead to optimal strategies (`good_mem`).
There is such a direction (`exists_good`), and those near it are of the same kind; together they
span `Wd`.  The dimension of `Wd` is found as in the paper: none, one or two numbers at each card,
less one for each equation, as the equations are independent (`finrank_Wd`).
-/

namespace KNGaps.KuhnAll.BAux

open Kuhn KNGaps.KuhnLemHis Finset Filter Topology

/-! ## The directions at one card -/

/-- The vectors on the three actions that sum to 0 and vanish at the actions in `S`. -/
def Q (S : Fin 3 → Prop) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {u | u 0 + u 1 + u 2 = 0 ∧ ∀ a, S a → u a = 0}
  add_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨k1, k2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [Pi.add_apply]; linarith
    · rw [Pi.add_apply, h2 a ha, k2 a ha, add_zero]
  zero_mem' := ⟨by simp, fun _ _ => rfl⟩
  smul_mem' := by
    rintro t u ⟨h1, h2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination t * h1
    · rw [Pi.smul_apply, h2 a ha, smul_zero]

lemma mem_Q {S : Fin 3 → Prop} {u : Fin 3 → ℝ} :
    u ∈ Q S ↔ u 0 + u 1 + u 2 = 0 ∧ ∀ a, S a → u a = 0 := Iff.rfl

/-- The sum of the three coordinates. -/
def sum3 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u 0 + u 1 + u 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' t u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma finrank_Q_none {S : Fin 3 → Prop} (h : ∀ a, ¬ S a) : Module.finrank ℝ (Q S) = 2 := by
  have e : Q S = (⊤ : Submodule ℝ (Fin 3 → ℝ)) ⊓ LinearMap.ker sum3 := by
    ext u
    simp [mem_Q, h, sum3]
  have k := finrank_inf_ker (⊤ : Submodule ℝ (Fin 3 → ℝ)) sum3 (u := Pi.single 0 1)
    Submodule.mem_top (by simp [sum3])
  rw [finrank_top, Module.finrank_fin_fun] at k
  rw [e]
  omega

lemma finrank_Q_one {S : Fin 3 → Prop} (i : Fin 3) (h : ∀ a, S a ↔ a = i) :
    Module.finrank ℝ (Q S) = 1 := by
  have e : Q S = Q (fun _ => False) ⊓ LinearMap.ker (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
    ext u
    simp [mem_Q, h]
  have k := finrank_inf_ker (Q fun _ => False) (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (u := Pi.single i 1 - Pi.single (i + 1) 1) ?_ ?_
  · rw [finrank_Q_none fun _ => not_false] at k
    rw [e]
    omega
  · refine ⟨?_, fun a ha => ha.elim⟩
    fin_cases i <;> simp
  · fin_cases i <;> simp

lemma finrank_Q_two {S : Fin 3 → Prop} (h0 : S 0) (h2 : S 2) : Module.finrank ℝ (Q S) = 0 := by
  have e : Q S = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨k1, k2⟩ := hu
    have e0 := k2 0 h0
    have e2 := k2 2 h2
    ext a
    fin_cases a
    · exact e0
    · simp only [Pi.zero_apply]
      show u 1 = 0
      linarith
    · exact e2
  rw [e, finrank_bot]

section dim

variable {n : ℕ} {β : ℝ}

/-- The dimension of the space of the directions at one card. -/
lemma finrank_Q_Forb (h12 : dc1 n β < dc2 n β) (c : ℕ) :
    (Module.finrank ℝ (Q (Forb n β c)) : ℤ) =
      1 + (if c = dc1 n β then (if Int.fract (mu n β) = 0 then 1 else 0) else 0) -
        (if c = dc2 n β then (if Int.fract (nu n β) = 0 then 0 else 1) else 0) := by
  rcases lt_trichotomy c (dc1 n β) with r | r | r
  · rw [finrank_Q_one 1 (fun a => by unfold Forb; constructor
                                     · rintro (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h | ⟨h, -⟩⟩)
                                       · omega
                                       · exact h
                                       · omega
                                       · omega
                                     · exact fun h => Or.inr (Or.inl ⟨h, Or.inl r⟩)),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · subst r
    by_cases hφ : Int.fract (mu n β) = 0
    · rw [finrank_Q_none (fun a => by unfold Forb
                                      rintro (⟨-, h, -⟩ | ⟨-, h | ⟨-, h⟩⟩ | ⟨-, h | ⟨h, -⟩⟩)
                                      · omega
                                      · omega
                                      · exact h hφ
                                      · omega
                                      · omega),
        ite_eq_left rfl, ite_eq_left hφ, ite_eq_right (by omega)]
      norm_num
    · rw [finrank_Q_one 1 (fun a => by unfold Forb; constructor
                                       · rintro (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h | ⟨h, -⟩⟩)
                                         · omega
                                         · exact h
                                         · omega
                                         · omega
                                       · exact fun h => Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, hφ⟩⟩)),
        ite_eq_left rfl, ite_eq_right hφ, ite_eq_right (by omega)]
      norm_num
  · rcases lt_trichotomy c (dc2 n β) with s | s | s
    · rw [finrank_Q_one 0 (fun a => by unfold Forb; constructor
                                       · rintro (⟨h, -⟩ | ⟨-, h | ⟨h, -⟩⟩ | ⟨-, h | ⟨h, -⟩⟩)
                                         · exact h
                                         · omega
                                         · omega
                                         · omega
                                         · omega
                                       · exact fun h => Or.inl ⟨h, r, s.le⟩),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      norm_num
    · subst s
      by_cases hψ : Int.fract (nu n β) = 0
      · rw [finrank_Q_one 0 (fun a => by unfold Forb; constructor
                                         · rintro (⟨h, -⟩ | ⟨-, h | ⟨h, -⟩⟩ | ⟨-, h | ⟨-, h⟩⟩)
                                           · exact h
                                           · omega
                                           · omega
                                           · omega
                                           · exact absurd hψ h
                                         · exact fun h => Or.inl ⟨h, r, le_rfl⟩),
          ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hψ]
        norm_num
      · rw [finrank_Q_two (Or.inl ⟨rfl, r, le_rfl⟩) (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hψ⟩⟩)),
          ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right hψ]
        norm_num
    · rw [finrank_Q_one 2 (fun a => by unfold Forb; constructor
                                       · rintro (⟨-, -, h⟩ | ⟨-, h | ⟨h, -⟩⟩ | ⟨h, -⟩)
                                         · omega
                                         · omega
                                         · omega
                                         · exact h
                                       · exact fun h => Or.inr (Or.inr ⟨h, Or.inl s⟩)),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      norm_num

/-! ## The directions at all cards -/

/-- The directions that sum to 0 at each card and vanish at the actions that are not allowed. -/
def W0 (n : ℕ) (β : ℝ) : Submodule ℝ (Vec n) :=
  Submodule.pi Set.univ fun c : Fin n => Q (Forb n β (c + 1))

lemma mem_W0 {v : Vec n} : v ∈ W0 n β ↔ (∀ c, v c 0 + v c 1 + v c 2 = 0) ∧
    ∀ (c : Fin n) (a : Fin 3), Forb n β (c + 1) a → v c a = 0 := by
  unfold W0
  rw [Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies, mem_Q, forall_and]

/-- A direction in `W0` is a direction at each card. -/
def W0equiv (n : ℕ) (β : ℝ) : W0 n β ≃ₗ[ℝ] ∀ c : Fin n, Q (Forb n β (c + 1)) where
  toFun v c := ⟨v.1 c, v.2 c trivial⟩
  invFun u := ⟨fun c => (u c).1, fun c _ => (u c).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- One number at each card, two at `d₁` if `φ = 0`, none at `d₂` if `ψ > 0`. -/
lemma finrank_W0 (h1 : 1 ≤ dc1 n β) (h12 : dc1 n β < dc2 n β) (h2 : dc2 n β ≤ n) :
    (Module.finrank ℝ (W0 n β) : ℤ) = n + (if Int.fract (mu n β) = 0 then 1 else 0) -
      (if Int.fract (nu n β) = 0 then 0 else 1) := by
  rw [(W0equiv n β).finrank_eq, Module.finrank_pi_fintype]
  push_cast
  simp only [finrank_Q_Forb h12]
  rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => (1 : ℤ) +
      (if c + 1 = dc1 n β then (if Int.fract (mu n β) = 0 then 1 else 0) else 0) -
        (if c + 1 = dc2 n β then (if Int.fract (nu n β) = 0 then 0 else 1) else 0)) n,
    sum_sub_distrib, sum_add_distrib]
  have e : ∀ (d : ℕ) (t : ℤ), 1 ≤ d → d ≤ n →
      ∑ c ∈ range n, (if c + 1 = d then t else 0) = t := fun d t k1 k2 => by
    rw [sum_eq_single (d - 1)]
    · rw [ite_eq_left (by omega)]
    · intro c _ hc
      rw [ite_eq_right (by omega)]
    · intro hc
      exact absurd (mem_range.2 (by omega)) hc
  rw [e _ _ h1 (by omega), e _ _ (by omega) h2]
  simp

/-! ## Moving probability from one action to another -/

/-- The direction that moves probability from the action `a` to the action `b` with card `c + 1`. -/
def mv (c : Fin n) (a b : Fin 3) : Vec n := Pi.single c (Pi.single b 1 - Pi.single a 1)

/-- The change of the coordinate `i` when probability moves from `a` to `b`. -/
def dl (a b i : Fin 3) : ℝ := (if i = b then 1 else 0) - (if i = a then 1 else 0)

lemma mv_apply (c e : Fin n) (a b i : Fin 3) :
    mv c a b e i = if (e : ℕ) = (c : ℕ) then dl a b i else 0 := by
  unfold mv dl
  by_cases h : e = c
  · subst h
    simp [Pi.single_apply]
  · rw [ite_eq_right (fun k => h (Fin.ext k))]
    simp [h]

lemma co_mv (c : Fin n) (a b i : Fin 3) {e : ℕ} (he : 1 ≤ e) :
    co n i e (mv c a b) = if e = (c : ℕ) + 1 then dl a b i else 0 := by
  by_cases h : e ≤ n
  · rw [co_apply' i he h, mv_apply]
    congr 1
    simp only [eq_iff_iff]
    omega
  · rw [ite_eq_right (by omega)]
    unfold co
    rw [dite_eq_right (by omega)]
    rfl

lemma sum_co_mv (c : Fin n) (a b i : Fin 3) {s : Finset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) :
    (∑ e ∈ s, co n i e) (mv c a b) = if (c : ℕ) + 1 ∈ s then dl a b i else 0 := by
  rw [LinearMap.sum_apply, sum_congr rfl fun e he => co_mv c a b i (hs e he), sum_ite_eq']

lemma wF_mv (c : Fin n) (a b : Fin 3) (d : ℕ) : wF n β d (mv c a b) =
    β * ((if d < (c : ℕ) + 1 then dl a b 1 else 0) - (if 1 ≤ (c : ℕ) + 1 ∧ (c : ℕ) + 1 < d then
      dl a b 1 else 0)) - 2 * (if d < (c : ℕ) + 1 then dl a b 2 else 0) := by
  unfold wF
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_co_mv c a b 1 (fun e he => by have := (mem_Ioc.1 he).1; omega),
    sum_co_mv c a b 1 (fun e he => (mem_Ico.1 he).1),
    sum_co_mv c a b 2 (fun e he => by have := (mem_Ioc.1 he).1; omega)]
  simp only [mem_Ioc, mem_Ico, show (c : ℕ) + 1 ≤ n from c.2, and_true]

lemma bF_mv (c : Fin n) (a b : Fin 3) : bF n β (mv c a b) =
    β * (if dc2 n β < (c : ℕ) + 1 then dl a b 0 else 0) -
      (2 + β) * (if 1 ≤ (c : ℕ) + 1 ∧ (c : ℕ) + 1 ≤ dc1 n β then dl a b 0 else 0) := by
  unfold bF
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_co_mv c a b 0 (fun e he => by have := (mem_Ioc.1 he).1; omega),
    sum_co_mv c a b 0 (fun e he => (mem_Icc.1 he).1)]
  simp only [mem_Ioc, mem_Icc, show (c : ℕ) + 1 ≤ n from c.2, and_true]

/-- Moving probability between two allowed actions is a direction in `W0`. -/
lemma mv_mem_W0 (c : Fin n) (a b : Fin 3) (ha : ¬ Forb n β (c + 1) a) (hb : ¬ Forb n β (c + 1) b) :
    mv c a b ∈ W0 n β := by
  rw [mem_W0]
  refine ⟨fun e => ?_, fun e i hi => ?_⟩
  · simp only [mv_apply]
    split_ifs
    · unfold dl
      fin_cases a <;> fin_cases b <;> simp
    · simp
  · rw [mv_apply]
    split_ifs with h
    · obtain rfl := Fin.ext h
      unfold dl
      rw [ite_eq_right (fun k : i = b => hb (k ▸ hi)), ite_eq_right (fun k : i = a => ha (k ▸ hi)),
        sub_zero]
    · rfl

/-! ## The direction space `Wd` and its dimension -/

/-- The directions in `W0` that satisfy the linear parts of `β b_H = (2 + β) b_L`, of `w(d₁) = 0` if
`φ > 0` and of `w(d₂) = 0` if `ψ > 0`. -/
noncomputable def Wd (n : ℕ) (β : ℝ) : Submodule ℝ (Vec n) :=
  W0 n β ⊓ LinearMap.ker (bF n β) ⊓
    LinearMap.ker (if Int.fract (mu n β) = 0 then 0 else wF n β (dc1 n β)) ⊓
    LinearMap.ker (if Int.fract (nu n β) = 0 then 0 else wF n β (dc2 n β))

lemma mem_Wd {v : Vec n} : v ∈ Wd n β ↔ v ∈ W0 n β ∧ bF n β v = 0 ∧
    (Int.fract (mu n β) ≠ 0 → wF n β (dc1 n β) v = 0) ∧
    (Int.fract (nu n β) ≠ 0 → wF n β (dc2 n β) v = 0) := by
  unfold Wd
  simp only [Submodule.mem_inf, LinearMap.mem_ker, and_assoc]
  by_cases h1 : Int.fract (mu n β) = 0 <;> by_cases h2 : Int.fract (nu n β) = 0 <;> simp [h1, h2]

/-- The three quantities `β b_H - (2 + β) b_L`, `w(d₁)` and `w(d₂)` can be changed independently,
without changing the calls at `d₁` and the folds at `d₂`: by turning folds into bets with card 1,
calls into bets with card `n`, and folds into calls with card `d₁ + 1`. -/
lemma exists_dir (hβ : 0 < β) (h1 : 2 ≤ dc1 n β) (h12 : dc1 n β + 1 < dc2 n β) (h2 : dc2 n β < n)
    (t0 t1 t2 : ℝ) : ∃ v ∈ W0 n β, bF n β v = t0 ∧ wF n β (dc1 n β) v = t1 ∧
      wF n β (dc2 n β) v = t2 ∧ (∀ c : Fin n, (c : ℕ) + 1 = dc1 n β → v c 1 = 0) ∧
      ∀ c : Fin n, (c : ℕ) + 1 = dc2 n β → v c 2 = 0 := by
  obtain ⟨e1, he1⟩ : ∃ e, e = mv (n := n) ⟨0, by omega⟩ 2 0 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = mv (n := n) ⟨n - 1, by omega⟩ 1 0 := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e, e = mv (n := n) ⟨dc1 n β, by omega⟩ 2 1 := ⟨_, rfl⟩
  have m1 : e1 ∈ W0 n β := by
    rw [he1]
    exact mv_mem_W0 _ _ _ (by unfold Forb; simp; omega) (by unfold Forb; simp; omega)
  have m2 : e2 ∈ W0 n β := by
    rw [he2]
    exact mv_mem_W0 _ _ _ (by unfold Forb; simp; omega) (by unfold Forb; simp; omega)
  have m3 : e3 ∈ W0 n β := by
    rw [he3]
    exact mv_mem_W0 _ _ _ (by unfold Forb; simp; omega) (by unfold Forb; simp)
  have b1 : bF n β e1 = -(2 + β) := by
    rw [he1, bF_mv]
    simp [dl, show ¬ dc2 n β < 0 + 1 by omega, show 0 + 1 ≤ dc1 n β by omega]
  have b2 : bF n β e2 = β := by
    rw [he2, bF_mv]
    simp [dl, show dc2 n β < n - 1 + 1 by omega, show ¬ n - 1 + 1 ≤ dc1 n β by omega]
  have b3 : bF n β e3 = 0 := by
    rw [he3, bF_mv]
    simp [show ¬ dc2 n β < dc1 n β + 1 by omega]
  have u1 : wF n β (dc1 n β) e1 = 0 := by
    rw [he1, wF_mv]
    simp [dl]
    omega
  have u2 : wF n β (dc1 n β) e2 = -β := by
    rw [he2, wF_mv]
    simp [dl, show dc1 n β < n - 1 + 1 by omega, show ¬ n - 1 + 1 < dc1 n β by omega]
  have u3 : wF n β (dc1 n β) e3 = 2 + β := by
    rw [he3, wF_mv]
    simp [dl, show dc1 n β < dc1 n β + 1 by omega, show ¬ dc1 n β + 1 < dc1 n β by omega]
    ring
  have w1 : wF n β (dc2 n β) e1 = 0 := by
    rw [he1, wF_mv]
    simp [dl]
    omega
  have w2 : wF n β (dc2 n β) e2 = -β := by
    rw [he2, wF_mv]
    simp [dl, show dc2 n β < n - 1 + 1 by omega, show ¬ n - 1 + 1 < dc2 n β by omega]
  have w3 : wF n β (dc2 n β) e3 = -β := by
    rw [he3, wF_mv]
    simp [dl, show ¬ dc2 n β < dc1 n β + 1 by omega, show dc1 n β + 1 < dc2 n β by omega]
  obtain ⟨c, hc⟩ : ∃ c, c = (t1 - t2) / (2 + 2 * β) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -c - t2 / β := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (β * b - t0) / (2 + β) := ⟨_, rfl⟩
  have hc' : (2 + 2 * β) * c = t1 - t2 := by
    rw [hc]; field_simp
  have hb' : β * b = -(β * c) - t2 := by
    rw [hb]; field_simp
  have ha' : (2 + β) * a = β * b - t0 := by
    rw [ha]; field_simp
  refine ⟨a • e1 + b • e2 + c • e3, ?_, ?_, ?_, ?_, fun e he => ?_, fun e he => ?_⟩
  · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ m1)
      (Submodule.smul_mem _ _ m2)) (Submodule.smul_mem _ _ m3)
  · simp only [map_add, map_smul, smul_eq_mul, b1, b2, b3]
    linarith
  · simp only [map_add, map_smul, smul_eq_mul, u1, u2, u3]
    linarith
  · simp only [map_add, map_smul, smul_eq_mul, w1, w2, w3]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1, he2, he3, mv_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1, he2, he3, mv_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- The dimension of `Wd`. -/
lemma finrank_Wd (hβ : 0 < β) (h1 : 2 ≤ dc1 n β) (h12 : dc1 n β + 1 < dc2 n β) (h2 : dc2 n β < n) :
    (Module.finrank ℝ (Wd n β) : ℤ) =
      (n : ℤ) - 2 + eps (Int.fract (mu n β)) + eps (Int.fract (nu n β)) := by
  have k0 := finrank_W0 (n := n) (β := β) (by omega) (by omega) h2.le
  obtain ⟨v0, m0, p0, -⟩ := exists_dir hβ h1 h12 h2 1 0 0
  obtain ⟨v1, m1, p1, q1, -⟩ := exists_dir hβ h1 h12 h2 0 1 0
  obtain ⟨v2, m2, p2, q2, r2, -⟩ := exists_dir hβ h1 h12 h2 0 0 1
  have s0 := finrank_inf_ker (W0 n β) (bF n β) m0 (by rw [p0]; exact one_ne_zero)
  unfold Wd eps
  by_cases hφ : Int.fract (mu n β) = 0
  · rw [ite_eq_left hφ] at k0 ⊢
    by_cases hψ : Int.fract (nu n β) = 0
    · rw [ite_eq_left hψ] at k0 ⊢
      rw [ite_eq_left hφ, ite_eq_left hψ, LinearMap.ker_zero, inf_top_eq, inf_top_eq]
      omega
    · rw [ite_eq_right hψ] at k0 ⊢
      have s2 := finrank_inf_ker (W0 n β ⊓ LinearMap.ker (bF n β)) (wF n β (dc2 n β))
        (u := v2) ⟨m2, p2⟩ (by rw [r2]; exact one_ne_zero)
      rw [ite_eq_left hφ, ite_eq_right hψ, LinearMap.ker_zero, inf_top_eq]
      omega
  · rw [ite_eq_right hφ] at k0 ⊢
    have s1 := finrank_inf_ker (W0 n β ⊓ LinearMap.ker (bF n β)) (wF n β (dc1 n β))
      (u := v1) ⟨m1, p1⟩ (by rw [q1]; exact one_ne_zero)
    by_cases hψ : Int.fract (nu n β) = 0
    · rw [ite_eq_left hψ] at k0 ⊢
      rw [ite_eq_right hφ, ite_eq_left hψ, LinearMap.ker_zero, inf_top_eq]
      omega
    · rw [ite_eq_right hψ] at k0 ⊢
      have s2 := finrank_inf_ker (W0 n β ⊓ LinearMap.ker (bF n β) ⊓
        LinearMap.ker (wF n β (dc1 n β))) (wF n β (dc2 n β))
        (u := v2) ⟨⟨m2, p2⟩, q2⟩ (by rw [r2]; exact one_ne_zero)
      rw [ite_eq_right hφ, ite_eq_right hψ]
      omega

/-! ## Directions that lead from `x°_n` to optimal strategies -/

/-- A direction that raises the call at `d₁` and `w(d₁)` if `φ = 0`, and the fold at `d₂` and
`w(d₂)` if `ψ = 0`. -/
def Good (n : ℕ) (β : ℝ) (v : Vec n) : Prop :=
  (Int.fract (mu n β) = 0 →
    (∀ c : Fin n, (c : ℕ) + 1 = dc1 n β → 0 < v c 1) ∧ 0 < wF n β (dc1 n β) v) ∧
  (Int.fract (nu n β) = 0 →
    (∀ c : Fin n, (c : ℕ) + 1 = dc2 n β → 0 < v c 2) ∧ 0 < wF n β (dc2 n β) v)

/-- There is such a direction in `Wd`. -/
lemma exists_good (hβ : 0 < β) (h1 : 2 ≤ dc1 n β) (h12 : dc1 n β + 1 < dc2 n β)
    (h2 : dc2 n β < n) : ∃ v ∈ Wd n β, Good n β v := by
  -- a call at `d₁` if `φ = 0` and a fold at `d₂` if `ψ = 0`
  obtain ⟨f, hf, f1, f2⟩ : ∃ f ∈ W0 n β,
      (Int.fract (mu n β) = 0 → ∀ c : Fin n, (c : ℕ) + 1 = dc1 n β → 0 < f c 1) ∧
      (Int.fract (nu n β) = 0 → ∀ c : Fin n, (c : ℕ) + 1 = dc2 n β → 0 < f c 2) := by
    obtain ⟨g1, g1m, g1a, g1b⟩ : ∃ f ∈ W0 n β,
        (Int.fract (mu n β) = 0 → ∀ c : Fin n, (c : ℕ) + 1 = dc1 n β → f c 1 = 1) ∧
        (∀ c : Fin n, (c : ℕ) + 1 = dc2 n β → f c 2 = 0) := by
      by_cases hφ : Int.fract (mu n β) = 0
      · refine ⟨mv ⟨dc1 n β - 1, by omega⟩ 2 1, ?_, fun _ c hc => ?_, fun c hc => ?_⟩
        · exact mv_mem_W0 _ _ _ (by unfold Forb; simp [hφ]; omega)
            (by unfold Forb; simp [hφ]; omega)
        · rw [mv_apply, ite_eq_left (show (c : ℕ) = dc1 n β - 1 by omega)]
          simp [dl]
        · rw [mv_apply, ite_eq_right (show ¬ (c : ℕ) = dc1 n β - 1 by omega)]
      · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hφ, fun _ _ => rfl⟩
    obtain ⟨g2, g2m, g2a, g2b⟩ : ∃ f ∈ W0 n β,
        (Int.fract (nu n β) = 0 → ∀ c : Fin n, (c : ℕ) + 1 = dc2 n β → f c 2 = 1) ∧
        (∀ c : Fin n, (c : ℕ) + 1 = dc1 n β → f c 1 = 0) := by
      by_cases hψ : Int.fract (nu n β) = 0
      · refine ⟨mv ⟨dc2 n β - 1, by omega⟩ 1 2, ?_, fun _ c hc => ?_, fun c hc => ?_⟩
        · exact mv_mem_W0 _ _ _ (by unfold Forb; simp [hψ]; omega)
            (by unfold Forb; simp [hψ]; omega)
        · rw [mv_apply, ite_eq_left (show (c : ℕ) = dc2 n β - 1 by omega)]
          simp [dl]
        · rw [mv_apply, ite_eq_right (show ¬ (c : ℕ) = dc2 n β - 1 by omega)]
      · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hψ, fun _ _ => rfl⟩
    refine ⟨g1 + g2, Submodule.add_mem _ g1m g2m, fun h c hc => ?_, fun h c hc => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, g1a h c hc, g2b c hc]; norm_num
    · rw [Pi.add_apply, Pi.add_apply, g1b c hc, g2a h c hc]; norm_num
  obtain ⟨v, hv, v0, v1, v2, v3, v4⟩ := exists_dir hβ h1 h12 h2 (-bF n β f)
    ((if Int.fract (mu n β) = 0 then 1 else 0) - wF n β (dc1 n β) f)
    ((if Int.fract (nu n β) = 0 then 1 else 0) - wF n β (dc2 n β) f)
  have u1 : wF n β (dc1 n β) (f + v) = if Int.fract (mu n β) = 0 then 1 else 0 := by
    rw [map_add, v1]; ring
  have u2 : wF n β (dc2 n β) (f + v) = if Int.fract (nu n β) = 0 then 1 else 0 := by
    rw [map_add, v2]; ring
  refine ⟨f + v, mem_Wd.2 ⟨Submodule.add_mem _ hf hv, ?_, fun h => ?_, fun h => ?_⟩,
    fun h => ⟨fun c hc => ?_, ?_⟩, fun h => ⟨fun c hc => ?_, ?_⟩⟩
  · rw [map_add, v0]; ring
  · rw [u1, ite_eq_right h]
  · rw [u2, ite_eq_right h]
  · rw [Pi.add_apply, Pi.add_apply, v3 c hc, add_zero]; exact f1 h c hc
  · rw [u1, ite_eq_left h]; exact one_pos
  · rw [Pi.add_apply, Pi.add_apply, v4 c hc, add_zero]; exact f2 h c hc
  · rw [u2, ite_eq_left h]; exact one_pos

/-- The directions near such a direction are of the same kind. -/
lemma good_ev {v₀ : Vec n} (h : Good n β v₀) (v : Vec n) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), Good n β (v₀ + κ • v) := by
  unfold Good
  refine Eventually.and (eventually_imp_distrib_left.2 fun hφ => Eventually.and
    (eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ?_) ?_)
    (eventually_imp_distrib_left.2 fun hψ => Eventually.and
    (eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => ?_) ?_)
  · exact ev_pos (Or.inl ((h.1 hφ).1 c hc))
  · simp only [map_add, map_smul, smul_eq_mul]
    exact ev_pos (Or.inl (h.1 hφ).2)
  · exact ev_pos (Or.inl ((h.2 hψ).1 c hc))
  · simp only [map_add, map_smul, smul_eq_mul]
    exact ev_pos (Or.inl (h.2 hψ).2)

/-- `x°_n` is optimal. -/
lemma xo_optX (hβ : 0 < β) (hn : n0 β ≤ n) (hM : LemmaMixed n β) : OptX n β (xo n β) := by
  obtain ⟨-, hx, h1, h2, -⟩ := hM
  obtain ⟨hx0, -, -, -, h3⟩ := theorem1 hβ hn
  refine ⟨hx, fun y hy => ?_⟩
  calc valueSum n β = payoff n β (xn n β) (yn n β) := h3.symm
    _ ≤ _ := h1 _ hx0
    _ ≤ _ := h2 y hy

/-- `x°_n` takes every allowed action with positive probability, except the call at `d₁` and the
fold at `d₂`, which it does not take. -/
lemma xo_pos (hM : LemmaMixed n β) (c : Fin n) (a : Fin 3)
    (h : ¬ Forb n β (c + 1) a) :
    0 < vec1 n (xo n β) c a ∨ (vec1 n (xo n β) c a = 0 ∧
      ((a = 1 ∧ (c : ℕ) + 1 = dc1 n β ∧ Int.fract (mu n β) = 0) ∨
        (a = 2 ∧ (c : ℕ) + 1 = dc2 n β ∧ Int.fract (nu n β) = 0))) := by
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, -⟩ := hM
  unfold Forb at h
  simp only [not_or, not_and] at h
  obtain ⟨g0, g1, g2⟩ := h
  fin_cases a
  · have g := g0 rfl
    left
    change 0 < if (c : ℕ) + 1 ≤ dc1 n β then rL n β else if (c : ℕ) + 1 ≤ dc2 n β then 0 else rH n β
    split_ifs with r1 r2
    · exact k1
    · exact absurd r2 (g (by omega))
    · linarith
  · have g := g1 rfl
    change (0 < if (c : ℕ) + 1 ≤ dc1 n β then 0 else if (c : ℕ) + 1 < dc2 n β then rM n β else
      if (c : ℕ) + 1 = dc2 n β then 1 else 1 - rH n β) ∨
      ((if (c : ℕ) + 1 ≤ dc1 n β then 0 else if (c : ℕ) + 1 < dc2 n β then rM n β else
      if (c : ℕ) + 1 = dc2 n β then 1 else 1 - rH n β) = 0 ∧ _)
    split_ifs with r1 r2 r3
    · right
      have e : (c : ℕ) + 1 = dc1 n β := by have := g.1; omega
      exact ⟨rfl, Or.inl ⟨rfl, e, not_not.1 (g.2 e)⟩⟩
    · exact Or.inl k4
    · exact Or.inl one_pos
    · exact Or.inl (by linarith)
  · have g := g2 rfl
    change (0 < if (c : ℕ) + 1 ≤ dc1 n β then 1 - rL n β else if (c : ℕ) + 1 < dc2 n β then
      1 - rM n β else 0) ∨ ((if (c : ℕ) + 1 ≤ dc1 n β then 1 - rL n β else
      if (c : ℕ) + 1 < dc2 n β then 1 - rM n β else 0) = 0 ∧ _)
    split_ifs with r1 r2
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · right
      have e : (c : ℕ) + 1 = dc2 n β := by have := g.1; omega
      exact ⟨rfl, Or.inr ⟨rfl, e, not_not.1 (g.2 e)⟩⟩

/-- From `x°_n`, small steps in such a direction of `Wd` lead to optimal strategies. -/
lemma good_mem (hβ : 0 < β) (hn : n0 β ≤ n) (hM : LemmaMixed n β) {v : Vec n} (hv : v ∈ Wd n β)
    (hg : Good n β v) : v ∈ vectorSpan ℝ (Opt1 n β) := by
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn
  have hp : vec1 n (xo n β) ∈ Opt1 n β := ⟨_, xo_optX hβ hn hM, rfl⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := (mem_Opt1_iff hβ hn _).1 hp
  obtain ⟨v0, v1, v2, v3⟩ := mem_Wd.1 hv
  obtain ⟨v4, v5⟩ := mem_W0.1 v0
  have hpos := xo_pos hM
  obtain ⟨-, -, -, -, -, -, -, w1, w2, w3, w4, w5⟩ := hM
  -- `w` against `x°_n`
  have hw : ∀ c : Fin n, wF n β (c + 1) (vec1 n (xo n β)) = ww n β (xo n β) (c + 1) := fun c =>
    wF_vec1 _ c.2
  refine mem_vectorSpan_of_ev hp ?_
  simp only [mem_Opt1_iff hβ hn, map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  refine Eventually.and (eventually_all.2 fun c => eventually_all.2 fun a => ?_)
    (Eventually.and (Eventually.of_forall fun κ c => ?_)
    (Eventually.and (Eventually.of_forall fun κ c a h => ?_)
    (Eventually.and (Eventually.of_forall fun κ => ?_)
    (Eventually.and (Eventually.of_forall fun κ h => ?_)
    (Eventually.and (Eventually.of_forall fun κ h => ?_)
    (Eventually.and (eventually_all.2 fun c => eventually_imp_distrib_left.2 fun h => ?_)
      (eventually_all.2 fun c => eventually_imp_distrib_left.2 fun h => ?_)))))))
  · by_cases h : Forb n β (c + 1) a
    · refine Eventually.of_forall fun κ => ?_
      rw [p3 c a h, v5 c a h]; simp
    · refine (ev_pos ?_).mono fun κ k => k.le
      rcases hpos c a h with k | ⟨k, ⟨rfl, k1, k2⟩ | ⟨rfl, k1, k2⟩⟩
      · exact Or.inl k
      · exact Or.inr ⟨k, (hg.1 k2).1 c k1⟩
      · exact Or.inr ⟨k, (hg.2 k2).1 c k1⟩
  · linear_combination p2 c + κ * v4 c
  · rw [p3 c a h, v5 c a h]; ring
  · rw [p4, v1]; ring
  · rw [p5 h, v2 h]; ring
  · rw [p6 h, v3 h]; ring
  · refine (ev_pos (a := -wF n β (c + 1) (vec1 n (xo n β))) (b := -wF n β (c + 1) v)
      (Or.inl ?_)).mono fun κ k => by linarith
    rw [hw c, neg_pos]
    rcases h with h | h
    · exact w1 _ (by omega) h
    · exact w3 _ h (by omega)
  · rcases h.1.lt_or_eq with r1 | r1
    · rcases h.2.lt_or_eq with r2 | r2
      · refine (ev_pos (Or.inl ?_)).mono fun κ k => k.le
        rw [hw c]
        exact w2 _ r1 r2
      · rw [r2]
        by_cases hψ : Int.fract (nu n β) = 0
        · refine (ev_pos (Or.inr ⟨?_, (hg.2 hψ).2⟩)).mono fun κ k => k.le
          rw [← r2, hw c, r2, w5]
        · refine Eventually.of_forall fun κ => ?_
          rw [p6 hψ, v3 hψ]; simp
    · rw [← r1]
      by_cases hφ : Int.fract (mu n β) = 0
      · refine (ev_pos (Or.inr ⟨?_, (hg.1 hφ).2⟩)).mono fun κ k => k.le
        rw [r1, hw c, ← r1, w4]
      · refine Eventually.of_forall fun κ => ?_
        rw [p5 hφ, v2 hφ]; simp

/-- The direction space of the affine hull of the optimal strategies is `Wd`. -/
lemma span_eq (hβ : 0 < β) (hn : n0 β ≤ n) (hM : LemmaMixed n β) :
    vectorSpan ℝ (Opt1 n β) = Wd n β := by
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn
  obtain ⟨v₀, hv₀, hg⟩ := exists_good hβ c1 (by omega) c4
  refine vectorSpan_eq_of (fun p hp q hq => ?_) (good_mem hβ hn hM hv₀ hg) fun v hv => ?_
  · obtain ⟨-, p2, p3, p4, p5, p6, -⟩ := (mem_Opt1_iff hβ hn p).1 hp
    obtain ⟨-, q2, q3, q4, q5, q6, -⟩ := (mem_Opt1_iff hβ hn q).1 hq
    rw [mem_Wd, mem_W0]
    simp only [map_sub, Pi.sub_apply]
    refine ⟨⟨fun c => ?_, fun c a h => ?_⟩, ?_, fun h => ?_, fun h => ?_⟩
    · linear_combination p2 c - q2 c
    · rw [p3 c a h, q3 c a h, sub_zero]
    · rw [p4, q4, sub_zero]
    · rw [p5 h, q5 h, sub_zero]
    · rw [p6 h, q6 h, sub_zero]
  · filter_upwards [good_ev hg v] with κ hκ
    exact good_mem hβ hn hM (Submodule.add_mem _ hv₀ (Submodule.smul_mem _ _ hv)) hκ

/-! ## The optimal strategies form a polytope -/

/-- The optimal strategies are the solutions of finitely many linear equations and inequalities. -/
lemma isPolyhedron_Opt1 (hβ : 0 < β) (hn : n0 β ≤ n) : IsPolyhedron (Opt1 n β) := by
  have h1 : IsPolyhedron {v : Vec n | ∀ c : Fin n, v ∈ {v : Vec n | ∀ a : Fin 3,
      v ∈ {v : Vec n | (-co n a ((c : ℕ) + 1)) v ≤ 0}}} :=
    IsPolyhedron.iInter fun c => IsPolyhedron.iInter fun a => IsPolyhedron.le _ _
  have h2 : IsPolyhedron {v : Vec n | ∀ c : Fin n, v ∈ {v : Vec n |
      (co n 0 ((c : ℕ) + 1) + co n 1 ((c : ℕ) + 1) + co n 2 ((c : ℕ) + 1)) v = 1}} :=
    IsPolyhedron.iInter fun c => IsPolyhedron.eq _ _
  have h3 : IsPolyhedron {v : Vec n | ∀ c : Fin n, v ∈ {v : Vec n | ∀ a : Fin 3,
      v ∈ {v : Vec n | Forb n β (c + 1) a → v ∈ {v : Vec n | co n a ((c : ℕ) + 1) v = 0}}}} :=
    IsPolyhedron.iInter fun c => IsPolyhedron.iInter fun a => (IsPolyhedron.eq _ _).imp
  have h4 : IsPolyhedron {v : Vec n | bF n β v = 0} := IsPolyhedron.eq _ _
  have h5 : IsPolyhedron {v : Vec n | Int.fract (mu n β) ≠ 0 → v ∈ {v : Vec n |
      wF n β (dc1 n β) v = 0}} := (IsPolyhedron.eq _ _).imp
  have h6 : IsPolyhedron {v : Vec n | Int.fract (nu n β) ≠ 0 → v ∈ {v : Vec n |
      wF n β (dc2 n β) v = 0}} := (IsPolyhedron.eq _ _).imp
  have h7 : IsPolyhedron {v : Vec n | ∀ c : Fin n, v ∈ {v : Vec n |
      ((c : ℕ) + 1 < dc1 n β ∨ dc2 n β < (c : ℕ) + 1) →
        v ∈ {v : Vec n | wF n β (c + 1) v ≤ 0}}} :=
    IsPolyhedron.iInter fun c => (IsPolyhedron.le _ _).imp
  have h8 : IsPolyhedron {v : Vec n | ∀ c : Fin n, v ∈ {v : Vec n |
      (dc1 n β ≤ (c : ℕ) + 1 ∧ (c : ℕ) + 1 ≤ dc2 n β) →
        v ∈ {v : Vec n | (-wF n β (c + 1)) v ≤ 0}}} :=
    IsPolyhedron.iInter fun c => (IsPolyhedron.le _ _).imp
  convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8)))))) using 1
  ext v
  rw [mem_Opt1_iff hβ hn]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply, LinearMap.add_apply,
    co_apply, Left.neg_nonpos_iff]

lemma isBounded_Opt1 (hβ : 0 < β) (hn : n0 β ≤ n) : Bornology.IsBounded (Opt1 n β) := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec n)) (r := 1)).subset fun v hv => ?_
  obtain ⟨h1, h2, -⟩ := (mem_Opt1_iff hβ hn v).1 hv
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro c
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (h1 c a)]
  have e := h2 c
  have k0 := h1 c 0
  have k1 := h1 c 1
  have k2 := h1 c 2
  fin_cases a
  · change v c 0 ≤ 1; linarith
  · change v c 1 ≤ 1; linarith
  · change v c 2 ≤ 1; linarith

end dim

end KNGaps.KuhnAll.BAux

namespace KNGaps.KuhnAll

open Kuhn KNGaps.KuhnLemHis BAux

/-- **Theorem `thm:all`(b)**, for `n ≥ n₁(β)`: a strategy of the first player is optimal if and only
if it satisfies the conditions `CondB`, and the dimension of the set of the optimal strategies (of
its affine hull) is `n - 2 + ε(φ) + ε(ψ)`.  `LemmaMixed n β` is the statement of Lemma
`lem:mixed`. -/
theorem thm_all_b {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n1 β ≤ n) (hM : LemmaMixed n β) :
    Theorem24b n β := by
  have hn0 : n0 β ≤ n := (le_max_left _ _).trans hn
  obtain ⟨c1, c2, c3, c4⟩ := cards hβ hn0
  refine ⟨fun x hx => optX_iff hβ hn0 hx, ?_⟩
  rw [span_eq hβ hn0 hM, finrank_Wd hβ c1 (by omega) c4]

/-- **Theorem `thm:all`(b)**, "form a polytope": the set of the optimal strategies of the first
player is the convex hull of a finite set of points, which is not empty.  This needs only
`n ≥ n₀(β)` and not Lemma `lem:mixed`. -/
theorem thm_all_b_polytope {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n0 β ≤ n) :
    ∃ t : Finset (Fin n → Fin 3 → ℝ), t.Nonempty ∧ Opt1 n β = convexHull ℝ (t : Set _) := by
  obtain ⟨t, ht⟩ := (isPolyhedron_Opt1 hβ hn).eq_convexHull (isBounded_Opt1 hβ hn)
  refine ⟨t, ?_, ht⟩
  have hx : vec1 n (xn n β) ∈ Opt1 n β := ⟨_, xn_optX hβ hn, rfl⟩
  rw [ht] at hx
  have := convexHull_nonempty_iff.1 ⟨_, hx⟩
  simpa using this

end KNGaps.KuhnAll
