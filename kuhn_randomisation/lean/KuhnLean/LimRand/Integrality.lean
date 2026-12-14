import KuhnLean.LimRand.Statements

/-!
# Strategies with `k` outcomes: `V₁(n;k)`, `V₂(n;k)` and Lemma `lem:integrality`

* `isFirst_of_behav1`, `isSecond_of_behav2`: a strategy with `k` outcomes is a strategy (and the
  same for probabilities in any `S ⊆ [0, 1]`);
* `V1k_isGreatest`, `V2k_isLeast`: the supremum defining `V₁(n;k)` and the infimum defining
  `V₂(n;k)` are attained, since on the cards `1, …, n` such strategies take finitely many values;
* `V1k_eq_V_iff`, `V2k_eq_V_iff`: `V₁(n;k) = V(n)` (`V₂(n;k) = V(n)`) if and only if the first
  (second) player has an optimal strategy with `k` outcomes;
* `lem_integrality`: Lemma `lem:integrality`.
-/

namespace LimRand.Integrality

open Kuhn Finset KNGaps.KuhnWorthBets

/-! ## Strategies with probabilities in a set -/

lemma grid_subset (k : ℕ) : grid k ⊆ Set.Icc 0 1 := by
  rintro t ⟨j, hj, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact ⟨by positivity, by rw [div_le_one (by exact_mod_cast hk)]; exact_mod_cast hj⟩

lemma zero_mem_grid (k : ℕ) : (0 : ℝ) ∈ grid k := ⟨0, Nat.zero_le _, by simp⟩

lemma one_mem_grid {k : ℕ} (_hk : 1 ≤ k) : (1 : ℝ) ∈ grid k :=
  ⟨k, le_rfl, by rw [div_self (by positivity)]⟩

/-- A strategy whose behavioural probabilities lie in a set `S ⊆ [0, 1]` is a strategy. -/
theorem isFirst_of_behav1_of_subset {n : ℕ} {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {x : First ℝ}
    (h : Behav1 n S x) : IsFirst n x := by
  intro c hc
  obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := h c hc
  obtain ⟨hs0, hs1⟩ := hS hs
  obtain ⟨ht0, ht1⟩ := hS ht
  rw [h1, h2, h3]
  exact ⟨hs0, mul_nonneg (by linarith) ht0, mul_nonneg (by linarith) (by linarith), by ring⟩

/-- A strategy of the first player with `k` outcomes is a strategy. -/
theorem isFirst_of_behav1 {n k : ℕ} {x : First ℝ} (h : Behav1 n (grid k) x) : IsFirst n x :=
  isFirst_of_behav1_of_subset (grid_subset k) h

/-- A strategy of the second player with probabilities in a set `S ⊆ [0, 1]` is a strategy. -/
theorem isSecond_of_behav2_of_subset {n : ℕ} {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1)
    {y : Second ℝ} (h : Behav2 n S y) : IsSecond n y := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  exact ⟨(hS h1).1, (hS h1).2, (hS h2).1, (hS h2).2⟩

/-- A strategy of the second player with `k` outcomes is a strategy. -/
theorem isSecond_of_behav2 {n k : ℕ} {y : Second ℝ} (h : Behav2 n (grid k) y) :
    IsSecond n y :=
  isSecond_of_behav2_of_subset (grid_subset k) h

/-! ## The supremum and the infimum are attained -/

/-- The strategy with behavioural probabilities `(a c).1 / k` and `(a c).2 / k` on the cards
`1, …, n`. -/
noncomputable def gridFirst (n k : ℕ) (a : (Icc 1 n : Finset ℕ) → Fin (k + 1) × Fin (k + 1)) :
    First ℝ where
  bet c := if h : c ∈ Icc 1 n then (((a ⟨c, h⟩).1 : ℕ) : ℝ) / k else 0
  call c := if h : c ∈ Icc 1 n then
    (1 - (((a ⟨c, h⟩).1 : ℕ) : ℝ) / k) * ((((a ⟨c, h⟩).2 : ℕ) : ℝ) / k) else 0
  fold c := if h : c ∈ Icc 1 n then
    (1 - (((a ⟨c, h⟩).1 : ℕ) : ℝ) / k) * (1 - (((a ⟨c, h⟩).2 : ℕ) : ℝ) / k) else 0

/-- The strategy with probabilities `(a d).1 / k` of calling and `(a d).2 / k` of betting on the
cards `1, …, n`. -/
noncomputable def gridSecond (n k : ℕ) (a : (Icc 1 n : Finset ℕ) → Fin (k + 1) × Fin (k + 1)) :
    Second ℝ where
  call d := if h : d ∈ Icc 1 n then (((a ⟨d, h⟩).1 : ℕ) : ℝ) / k else 0
  bet d := if h : d ∈ Icc 1 n then (((a ⟨d, h⟩).2 : ℕ) : ℝ) / k else 0

/-- The first player's strategies with `k` outcomes. -/
abbrev G1 (n k : ℕ) := {x : First ℝ // IsFirst n x ∧ Behav1 n (grid k) x}

/-- The second player's strategies with `k` outcomes. -/
abbrev G2 (n k : ℕ) := {y : Second ℝ // IsSecond n y ∧ Behav2 n (grid k) y}

/-- The strategy that checks and folds with every card. -/
def foldAll : First ℝ := ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩

lemma foldAll_mem (n k : ℕ) : IsFirst n foldAll ∧ Behav1 n (grid k) foldAll := by
  have h : Behav1 n (grid k) foldAll := fun c _ =>
    ⟨0, zero_mem_grid k, 0, zero_mem_grid k, rfl, by simp [foldAll], by simp [foldAll]⟩
  exact ⟨isFirst_of_behav1 h, h⟩

/-- The strategy that never calls and never bets. -/
def passAll : Second ℝ := ⟨fun _ => 0, fun _ => 0⟩

lemma passAll_mem (n k : ℕ) : IsSecond n passAll ∧ Behav2 n (grid k) passAll := by
  have h : Behav2 n (grid k) passAll := fun _ _ => ⟨zero_mem_grid k, zero_mem_grid k⟩
  exact ⟨isSecond_of_behav2 h, h⟩

instance (n k : ℕ) : Nonempty (G1 n k) := ⟨⟨foldAll, foldAll_mem n k⟩⟩

instance (n k : ℕ) : Nonempty (G2 n k) := ⟨⟨passAll, passAll_mem n k⟩⟩

lemma grid_fin {k : ℕ} {t : ℝ} (h : t ∈ grid k) : ∃ j : Fin (k + 1), t = ((j : ℕ) : ℝ) / k := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩

lemma finite_G1 (n : ℕ) (β : ℝ) (k : ℕ) :
    (Set.range fun x : G1 n k => guarantee n β x.1).Finite := by
  refine (Set.finite_range fun a => guarantee n β (gridFirst n k a)).subset ?_
  rintro _ ⟨⟨x, -, hx⟩, rfl⟩
  have hx' : ∀ c : (Icc 1 n : Finset ℕ), ∃ a : Fin (k + 1) × Fin (k + 1),
      x.bet c = ((a.1 : ℕ) : ℝ) / k ∧ x.call c = (1 - ((a.1 : ℕ) : ℝ) / k) * (((a.2 : ℕ) : ℝ) / k) ∧
      x.fold c = (1 - ((a.1 : ℕ) : ℝ) / k) * (1 - ((a.2 : ℕ) : ℝ) / k) := by
    intro c
    obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := hx c c.2
    obtain ⟨i, rfl⟩ := grid_fin hs
    obtain ⟨j, rfl⟩ := grid_fin ht
    exact ⟨(i, j), h1, h2, h3⟩
  choose a ha using hx'
  refine ⟨a, ?_⟩
  simp only [guarantee, perDeal]
  refine iInf_congr fun y => ?_
  rw [payoff_congr (x := gridFirst n k a) (x' := x) (y := y) (y' := y) (fun c hc => ?_)
    fun d _ => ⟨rfl, rfl⟩]
  obtain ⟨h1, h2, h3⟩ := ha ⟨c, hc⟩
  simp only [gridFirst, dite_eq_left hc, h1, h2, h3, and_self]

lemma finite_G2 (n : ℕ) (β : ℝ) (k : ℕ) :
    (Set.range fun y : G2 n k => concession n β y.1).Finite := by
  refine (Set.finite_range fun a => concession n β (gridSecond n k a)).subset ?_
  rintro _ ⟨⟨y, -, hy⟩, rfl⟩
  have hy' : ∀ d : (Icc 1 n : Finset ℕ), ∃ a : Fin (k + 1) × Fin (k + 1),
      y.call d = ((a.1 : ℕ) : ℝ) / k ∧ y.bet d = ((a.2 : ℕ) : ℝ) / k := by
    intro d
    obtain ⟨h1, h2⟩ := hy d d.2
    obtain ⟨i, e1⟩ := grid_fin h1
    obtain ⟨j, e2⟩ := grid_fin h2
    exact ⟨(i, j), e1, e2⟩
  choose a ha using hy'
  refine ⟨a, ?_⟩
  simp only [concession, perDeal]
  refine iSup_congr fun x => ?_
  rw [payoff_congr (x := x) (x' := x) (y := gridSecond n k a) (y' := y)
    (fun c _ => ⟨rfl, rfl, rfl⟩) fun d hd => ?_]
  obtain ⟨h1, h2⟩ := ha ⟨d, hd⟩
  simp only [gridSecond, dite_eq_left hd, h1, h2, and_self]

/-- `V₁(n;k)` is attained: it is the largest guarantee of the strategies with `k` outcomes. -/
theorem V1k_isGreatest (n : ℕ) (β : ℝ) (k : ℕ) :
    IsGreatest (Set.range fun x : G1 n k => guarantee n β x.1) (V1k n β k) :=
  ⟨(Set.range_nonempty _).csSup_mem (finite_G1 n β k),
    fun _ hv => le_csSup (finite_G1 n β k).bddAbove hv⟩

/-- `V₂(n;k)` is attained: it is the least concession of the strategies with `k` outcomes. -/
theorem V2k_isLeast (n : ℕ) (β : ℝ) (k : ℕ) :
    IsLeast (Set.range fun y : G2 n k => concession n β y.1) (V2k n β k) :=
  ⟨(Set.range_nonempty _).csInf_mem (finite_G2 n β k),
    fun _ hv => csInf_le (finite_G2 n β k).bddBelow hv⟩

/-! ## The value and optimality through guarantees -/

section value

variable {n : ℕ} {β : ℝ}

/-- For the decks of the brief there are optimal strategies of both players, and `n ≥ 3`. -/
lemma deck_opt (h : (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) :
    3 ≤ n ∧ (∃ x, OptX n β x) ∧ ∃ y, OptY n β y := by
  rcases h with ⟨hβ, hn⟩ | ⟨rfl, hn⟩
  · have h1 : 4 + β + 2 / β ≤ (n : ℝ) := (le_max_left _ _).trans hn
    have h2 : 0 < 2 / β := by positivity
    have h3 : (3 : ℝ) ≤ n := by linarith
    exact ⟨by exact_mod_cast h3, ⟨_, xn_optX hβ hn⟩, ⟨_, yn_optY hβ hn⟩⟩
  · obtain ⟨h1, h2⟩ := KNGaps.KuhnAll1.opt_one (K := ℝ) hn
    exact ⟨hn, h1, _, h2⟩

lemma deals_pos3 (hn : 3 ≤ n) : (0 : ℝ) < (n : ℝ) * (n - 1) := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma optX_iff_le (hN : (0 : ℝ) < (n : ℝ) * (n - 1)) (x : First ℝ) :
    OptX n β x ↔ IsFirst n x ∧ valueSum n β / ((n : ℝ) * (n - 1)) ≤ guarantee n β x := by
  rw [le_isGLB_iff (guarantee_isLeast n β x).1.isGLB, mem_lowerBounds, Set.forall_mem_range]
  refine and_congr_right fun _ => ⟨fun h y => ?_, fun h y hy => ?_⟩
  · exact div_le_div_of_nonneg_right (h y.1 y.2) hN.le
  · exact (div_le_div_iff_of_pos_right hN).1 (h ⟨y, hy⟩)

lemma optY_iff_le (hN : (0 : ℝ) < (n : ℝ) * (n - 1)) (y : Second ℝ) :
    OptY n β y ↔ IsSecond n y ∧ concession n β y ≤ valueSum n β / ((n : ℝ) * (n - 1)) := by
  rw [isLUB_le_iff (concession_isGreatest n β y).1.isLUB, mem_upperBounds, Set.forall_mem_range]
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h x hx => ?_⟩
  · exact div_le_div_of_nonneg_right (h x.1 x.2) hN.le
  · exact (div_le_div_iff_of_pos_right hN).1 (h ⟨x, hx⟩)

lemma guarantee_le_val (hN : (0 : ℝ) < (n : ℝ) * (n - 1)) {y : Second ℝ} (hy : OptY n β y)
    {x : First ℝ} (hx : IsFirst n x) : guarantee n β x ≤ valueSum n β / ((n : ℝ) * (n - 1)) :=
  (guarantee_le hy.1).trans (div_le_div_of_nonneg_right (hy.2 x hx) hN.le)

lemma val_le_concession (hN : (0 : ℝ) < (n : ℝ) * (n - 1)) {x : First ℝ} (hx : OptX n β x)
    {y : Second ℝ} (hy : IsSecond n y) : valueSum n β / ((n : ℝ) * (n - 1)) ≤ concession n β y :=
  (div_le_div_of_nonneg_right (hx.2 y hy) hN.le).trans (le_concession hx.1)

/-- If both players have optimal strategies, `V(n) = valueSum n β / (n(n-1))`. -/
lemma V_eq (hN : (0 : ℝ) < (n : ℝ) * (n - 1)) {x : First ℝ} (hx : OptX n β x) {y : Second ℝ}
    (hy : OptY n β y) : V n β = valueSum n β / ((n : ℝ) * (n - 1)) := by
  have hg : IsGreatest (Set.range fun x : S1 n => guarantee n β x)
      (valueSum n β / ((n : ℝ) * (n - 1))) := by
    refine ⟨⟨⟨x, hx.1⟩, le_antisymm (guarantee_le_val hN hy hx.1) ((optX_iff_le hN x).1 hx).2⟩,
      ?_⟩
    rintro _ ⟨x', rfl⟩
    exact guarantee_le_val hN hy x'.2
  exact hg.csSup_eq

/-- For `β > 0` and `n ≥ n₀(β)`, and for the bet 1 and `n ≥ 3`, `n(n-1)V(n) = valueSum n β`. -/
theorem V_mul' (h : (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) :
    (n : ℝ) * (n - 1) * V n β = valueSum n β := by
  obtain ⟨h3, ⟨x, hx⟩, ⟨y, hy⟩⟩ := deck_opt h
  have hN := deals_pos3 h3
  rw [V_eq hN hx hy, mul_div_cancel₀ _ hN.ne']

/-- **`V₁(n;k) = V(n)` if and only if the first player has an optimal strategy with `k`
outcomes**, for `β > 0` and `n ≥ n₀(β)`, and for the bet 1 and `n ≥ 3`. -/
theorem V1k_eq_V_iff {n : ℕ} {β : ℝ} {k : ℕ} (_hk : 1 ≤ k)
    (h : (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) :
    V1k n β k = V n β ↔ ∃ x, Behav1 n (grid k) x ∧ OptX n β x := by
  obtain ⟨h3, ⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ := deck_opt h
  have hN := deals_pos3 h3
  rw [V_eq hN hx0 hy0]
  obtain ⟨⟨⟨x1, hx1, hb1⟩, e1⟩, hub⟩ := V1k_isGreatest n β k
  simp only at e1
  constructor
  · intro e
    exact ⟨x1, hb1, (optX_iff_le hN x1).2 ⟨hx1, by rw [e1, e]⟩⟩
  · rintro ⟨x, hb, hx⟩
    refine le_antisymm ?_ ?_
    · rw [← e1]; exact guarantee_le_val hN hy0 hx1
    · exact ((optX_iff_le hN x).1 hx).2.trans (hub ⟨⟨x, hx.1, hb⟩, rfl⟩)

/-- **`V₂(n;k) = V(n)` if and only if the second player has an optimal strategy with `k`
outcomes**, for `β > 0` and `n ≥ n₀(β)`, and for the bet 1 and `n ≥ 3`. -/
theorem V2k_eq_V_iff {n : ℕ} {β : ℝ} {k : ℕ} (_hk : 1 ≤ k)
    (h : (0 < β ∧ n0 β ≤ (n : ℝ)) ∨ (β = 1 ∧ 3 ≤ n)) :
    V2k n β k = V n β ↔ ∃ y, Behav2 n (grid k) y ∧ OptY n β y := by
  obtain ⟨h3, ⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ := deck_opt h
  have hN := deals_pos3 h3
  rw [V_eq hN hx0 hy0]
  obtain ⟨⟨⟨y1, hy1, hb1⟩, e1⟩, hlb⟩ := V2k_isLeast n β k
  simp only at e1
  constructor
  · intro e
    exact ⟨y1, hb1, (optY_iff_le hN y1).2 ⟨hy1, by rw [e1, e]⟩⟩
  · rintro ⟨y, hb, hy⟩
    refine le_antisymm ?_ ?_
    · exact (hlb ⟨⟨y, hy.1, hb⟩, rfl⟩).trans ((optY_iff_le hN y).1 hy).2
    · rw [← e1]; exact val_le_concession hN hx0 hy1

end value

/-! ## Lemma `lem:integrality` -/

section integrality

/-- The whole numbers, as a subring of the reals. -/
abbrev Zr : Subring ℝ := (Int.castRingHom ℝ).range

lemma exists_of_mem {t : ℝ} (h : t ∈ Zr) : ∃ z : ℤ, t = z := by
  obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
  exact ⟨z, by rw [← hz]; simp⟩

lemma natCast_mem_Zr (m : ℕ) : (m : ℝ) ∈ Zr := RingHom.mem_range.2 ⟨m, by simp⟩

lemma mem_Zr_of {t : ℝ} (h : t = 0 ∨ t = 1) : t ∈ Zr := by
  rcases h with rfl | rfl
  · exact zero_mem _
  · exact one_mem _

lemma showdown_mem (c d : ℕ) : (showdown c d : ℝ) ∈ Zr := by
  unfold showdown
  split_ifs
  · exact one_mem _
  · exact neg_mem (one_mem _)

/-- One deal against a pure reply of the second player, for realisation probabilities that are
multiples of `1/m` (here `m = k²`). -/
lemma deal_mem1 {β b m B K F γ η s : ℝ} (hB : m * B ∈ Zr) (hK : m * K ∈ Zr) (hF : m * F ∈ Zr)
    (hγ : γ ∈ Zr) (hη : η ∈ Zr) (hs : s ∈ Zr) (hb : b ∈ Zr) (hbβ : b * (1 + β) ∈ Zr) :
    b * m * (B * (γ * ((1 + β) * s) + (1 - γ)) + K * ((1 - η) * s + η * ((1 + β) * s)) +
      F * ((1 - η) * s - η)) ∈ Zr := by
  have e : b * m * (B * (γ * ((1 + β) * s) + (1 - γ)) + K * ((1 - η) * s + η * ((1 + β) * s)) +
      F * ((1 - η) * s - η)) = m * B * (γ * (b * (1 + β)) * s + (1 - γ) * b) +
      m * K * ((1 - η) * b * s + η * (b * (1 + β)) * s) + m * F * ((1 - η) * b * s - η * b) := by
    ring
  rw [e]
  have h1 : (1 : ℝ) - γ ∈ Zr := sub_mem (one_mem _) hγ
  have h2 : (1 : ℝ) - η ∈ Zr := sub_mem (one_mem _) hη
  exact add_mem (add_mem (mul_mem hB (add_mem (mul_mem (mul_mem hγ hbβ) hs) (mul_mem h1 hb)))
    (mul_mem hK (add_mem (mul_mem (mul_mem h2 hb) hs) (mul_mem (mul_mem hη hbβ) hs))))
    (mul_mem hF (sub_mem (mul_mem (mul_mem h2 hb) hs) (mul_mem hη hb)))

/-- One deal of a pure strategy of the first player, against probabilities of the second player
that are multiples of `1/m`. -/
lemma deal_mem2 {β b m B K F γ η s : ℝ} (hB : B ∈ Zr) (hK : K ∈ Zr) (hF : F ∈ Zr)
    (hγ : m * γ ∈ Zr) (hη : m * η ∈ Zr) (hm : m ∈ Zr) (hs : s ∈ Zr) (hb : b ∈ Zr)
    (hbβ : b * (1 + β) ∈ Zr) :
    b * m * (B * (γ * ((1 + β) * s) + (1 - γ)) + K * ((1 - η) * s + η * ((1 + β) * s)) +
      F * ((1 - η) * s - η)) ∈ Zr := by
  have e : b * m * (B * (γ * ((1 + β) * s) + (1 - γ)) + K * ((1 - η) * s + η * ((1 + β) * s)) +
      F * ((1 - η) * s - η)) = B * (m * γ * (b * (1 + β)) * s + (m - m * γ) * b) +
      K * ((m - m * η) * b * s + m * η * (b * (1 + β)) * s) +
      F * ((m - m * η) * b * s - m * η * b) := by
    ring
  rw [e]
  have h1 : m - m * γ ∈ Zr := sub_mem hm hγ
  have h2 : m - m * η ∈ Zr := sub_mem hm hη
  exact add_mem (add_mem (mul_mem hB (add_mem (mul_mem (mul_mem hγ hbβ) hs) (mul_mem h1 hb)))
    (mul_mem hK (add_mem (mul_mem (mul_mem h2 hb) hs) (mul_mem (mul_mem hη hbβ) hs))))
    (mul_mem hF (sub_mem (mul_mem (mul_mem h2 hb) hs) (mul_mem hη hb)))

lemma payoff_mem {n : ℕ} {β b m : ℝ} {x : First ℝ} {y : Second ℝ}
    (h : ∀ c ∈ Icc 1 n, ∀ d ∈ Icc 1 n, b * m * dealPayoff β x y c d ∈ Zr) :
    b * m * payoff n β x y ∈ Zr := by
  unfold payoff
  rw [Finset.mul_sum]
  refine Subring.sum_mem _ fun c hc => ?_
  rw [Finset.mul_sum]
  refine Subring.sum_mem _ fun d hd => ?_
  split_ifs
  · rw [mul_zero]; exact zero_mem _
  · exact h c hc d hd

lemma deals_mul_mem {n : ℕ} {b m P : ℝ} (h : b * m * P ∈ Zr) :
    b * m * ((n : ℝ) * (n - 1) * (P / ((n : ℝ) * (n - 1)))) ∈ Zr := by
  by_cases hN : (n : ℝ) * (n - 1) = 0
  · rw [hN, zero_mul, mul_zero]; exact zero_mem _
  · rwa [mul_div_cancel₀ _ hN]

lemma bet_mem {β₁ β₂ : ℕ} {β : ℝ} (hβ₂ : 0 < β₂) (hβ : β = (β₁ : ℝ) / β₂) :
    (β₂ : ℝ) * (1 + β) ∈ Zr := by
  have h : (β₂ : ℝ) ≠ 0 := by positivity
  rw [hβ, mul_add, mul_one, mul_div_cancel₀ _ h]
  exact add_mem (natCast_mem_Zr _) (natCast_mem_Zr _)

/-- The first part of Lemma `lem:integrality`: `β₂k²n(n-1)g(x)` is a whole number. -/
lemma guarantee_mem {β₁ β₂ : ℕ} {β : ℝ} (hβ₂ : 0 < β₂) (hβ : β = (β₁ : ℝ) / β₂) {n k : ℕ}
    (hk : 1 ≤ k) {x : First ℝ} (hx : Behav1 n (grid k) x) :
    (β₂ : ℝ) * k ^ 2 * ((n : ℝ) * (n - 1) * guarantee n β x) ∈ Zr := by
  obtain ⟨y, hy⟩ := guarantee_attained_pure n β x
  rw [← hy, perDeal]
  refine deals_mul_mem (payoff_mem fun c hc d hd => ?_)
  obtain ⟨s, ⟨j, -, rfl⟩, t, ⟨i, -, rfl⟩, h1, h2, h3⟩ := hx c hc
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨hγ, hη⟩ := y.2.2 d hd
  unfold dealPayoff
  refine deal_mem1 ?_ ?_ ?_ (mem_Zr_of hγ) (mem_Zr_of hη) (showdown_mem c d)
    (natCast_mem_Zr _) (bet_mem hβ₂ hβ)
  · rw [h1, show (k : ℝ) ^ 2 * (j / k) = j * k by field_simp]
    exact mul_mem (natCast_mem_Zr _) (natCast_mem_Zr _)
  · rw [h2, show (k : ℝ) ^ 2 * ((1 - j / k) * (i / k)) = (k - j) * i by field_simp]
    exact mul_mem (sub_mem (natCast_mem_Zr _) (natCast_mem_Zr _)) (natCast_mem_Zr _)
  · rw [h3, show (k : ℝ) ^ 2 * ((1 - j / k) * (1 - i / k)) = (k - j) * (k - i) by
      field_simp]
    exact mul_mem (sub_mem (natCast_mem_Zr _) (natCast_mem_Zr _))
      (sub_mem (natCast_mem_Zr _) (natCast_mem_Zr _))

/-- The second part of Lemma `lem:integrality`: `β₂k n(n-1)h(y)` is a whole number. -/
lemma concession_mem {β₁ β₂ : ℕ} {β : ℝ} (hβ₂ : 0 < β₂) (hβ : β = (β₁ : ℝ) / β₂) {n k : ℕ}
    (hk : 1 ≤ k) {y : Second ℝ} (hy : Behav2 n (grid k) y) :
    (β₂ : ℝ) * k * ((n : ℝ) * (n - 1) * concession n β y) ∈ Zr := by
  obtain ⟨x, hx⟩ := concession_attained_pure n β y
  rw [← hx, perDeal]
  refine deals_mul_mem (payoff_mem fun c hc d hd => ?_)
  obtain ⟨⟨j, -, e1⟩, ⟨i, -, e2⟩⟩ := hy d hd
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨hB, hK, hF⟩ := x.2.2 c hc
  unfold dealPayoff
  refine deal_mem2 (mem_Zr_of hB) (mem_Zr_of hK) (mem_Zr_of hF) ?_ ?_ (natCast_mem_Zr k)
    (showdown_mem c d) (natCast_mem_Zr _) (bet_mem hβ₂ hβ)
  · rw [e1, show (k : ℝ) * (j / k) = j by field_simp]; exact natCast_mem_Zr _
  · rw [e2, show (k : ℝ) * (i / k) = i by field_simp]; exact natCast_mem_Zr _

/-- **Lemma `lem:integrality`.** For a bet `β = β₁/β₂` with whole `β₁, β₂ > 0` (not necessarily
in lowest terms): if the behavioural probabilities of `x` are multiples of `1/k`, then
`β₂k²n(n-1)g(x)` is a whole number; if the probabilities of `y` are, then `β₂k n(n-1)h(y)` is.
Hence `V₁(n;k) = V(n)` requires `β₂k²n(n-1)V(n)`, and `V₂(n;k) = V(n)` requires
`β₂k n(n-1)V(n)`, to be a whole number. -/
theorem lem_integrality : LemIntegrality := by
  intro β₁ β₂ β _ hβ₂ hβ n k hk
  refine ⟨fun x hx => exists_of_mem (guarantee_mem hβ₂ hβ hk hx),
    fun y hy => exists_of_mem (concession_mem hβ₂ hβ hk hy), fun e => ?_, fun e => ?_⟩
  · obtain ⟨⟨⟨x1, _, hb1⟩, e1⟩, _⟩ := V1k_isGreatest n β k
    simp only at e1
    rw [← e, ← e1]
    exact exists_of_mem (guarantee_mem hβ₂ hβ hk hb1)
  · obtain ⟨⟨⟨y1, _, hb1⟩, e1⟩, _⟩ := V2k_isLeast n β k
    simp only at e1
    rw [← e, ← e1]
    exact exists_of_mem (concession_mem hβ₂ hβ hk hb1)

end integrality

end LimRand.Integrality
