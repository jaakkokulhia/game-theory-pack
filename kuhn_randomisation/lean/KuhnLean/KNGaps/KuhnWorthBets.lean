import KuhnLean.KNGaps.KuhnWorthBetsN
import KuhnLean.KNGaps.KuhnWorthBetsB

/-!
# Kuhn poker with any bet: what randomisation is worth (Theorem `thm:worthbets`)

The paper *Kuhn Poker with n Cards and Any Bet Size*, Section `sec:worthbets`.

* `V`, `V1`, `V2`: the value `V(n)`, the most `V₁(n)` that the first player can guarantee with a
  strategy that never randomises, and the least `V₂(n)` to which the second player can hold the
  first player with a strategy that never randomises, per deal, for strategies with real
  probabilities. `V_isGreatest_isLeast`: for `n ≥ n₀(β)`, `V(n)` is the largest guarantee and the
  least concession, and `n(n-1)V(n) = valueSum n β` (Theorem `thm:value`); `V1_isGreatest`,
  `V2_isLeast`: `V₁(n)` and `V₂(n)` are attained.
* `thm_worthbets_a`: part (a), `n(n-1)(V(n) - V₁(n)) ≤ C₁(β)` for every rational bet `β > 0` and
  every `n ≥ n₃(β)`; `thm_worthbets_a_div`: the same with `C₁(p/q)` written out;
  `worthbets_one`, `worthbets_two`: the bets 1 and 2.
* `thm_worthbets_b`: part (b), `n(n-1)(V₂(n) - V(n)) ≤ max(2, β) n` for every bet `β > 0` and every
  `n ≥ n₀(β)`.
* `worth_first`, `worth_second`: the orders `1/n²` and `1/n` per deal; `irrational_whole`: for an
  irrational bet there are no whole numbers `b_L`, `b_H` other than 0 with `βb_H = (2+β)b_L`.

The same as certificates, for probabilities in any ordered field with a floor function: `cert_a`
(`KuhnWorthBetsN`) and `cert_b` (`KuhnWorthBetsB`). The numbers `C₁(β)` and `n₃(β)` are defined in
`KuhnWorthBetsN` and computed there for the bets 1, 2, 1/2 and 3.
-/

namespace KNGaps.KuhnWorthBets

open Kuhn Finset

/-! ### The value, `V₁` and `V₂` -/

/-- The strategies of the first player with real probabilities. -/
abbrev S1 (n : ℕ) := {x : First ℝ // IsFirst n x}

/-- The strategies of the second player with real probabilities. -/
abbrev S2 (n : ℕ) := {y : Second ℝ // IsSecond n y}

/-- The strategies of the first player that never randomise. -/
abbrev P1 (n : ℕ) := {x : First ℝ // IsFirst n x ∧ IsPure1 n x}

/-- The strategies of the second player that never randomise. -/
abbrev P2 (n : ℕ) := {y : Second ℝ // IsSecond n y ∧ IsPure2 n y}

/-- The first player's winnings per deal. -/
noncomputable def perDeal (n : ℕ) (β : ℝ) (x : First ℝ) (y : Second ℝ) : ℝ :=
  payoff n β x y / ((n : ℝ) * (n - 1))

/-- What the strategy `x` guarantees to the first player, per deal. -/
noncomputable def guarantee (n : ℕ) (β : ℝ) (x : First ℝ) : ℝ := ⨅ y : S2 n, perDeal n β x y

/-- The most that the first player can win against the strategy `y`, per deal. -/
noncomputable def concession (n : ℕ) (β : ℝ) (y : Second ℝ) : ℝ := ⨆ x : S1 n, perDeal n β x y

/-- `V(n)`: the most that the first player can guarantee. -/
noncomputable def V (n : ℕ) (β : ℝ) : ℝ := ⨆ x : S1 n, guarantee n β x

/-- `V₁(n)`: the most that the first player can guarantee with a strategy that never randomises. -/
noncomputable def V1 (n : ℕ) (β : ℝ) : ℝ := ⨆ x : P1 n, guarantee n β x

/-- `V₂(n)`: the least to which the second player can hold the first player with a strategy that
never randomises. -/
noncomputable def V2 (n : ℕ) (β : ℝ) : ℝ := ⨅ y : P2 n, concession n β y

section attained

variable {n : ℕ} {β : ℝ}

lemma deals_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * (n - 1) := by
  rcases n with _ | n
  · simp
  · push_cast; rw [add_sub_cancel_right]; positivity

local instance : Nonempty (P1 n) := ⟨⟨ofAct fun _ => .F, ofAct_isFirst _ _, ofAct_pure _ _⟩⟩

local instance : Nonempty (P2 n) :=
  ⟨⟨bestY n 1 (ofAct fun _ => .F), bestY_isSecond _, bestY_pure _⟩⟩

/-- The guarantee of `x` is the least that `x` wins against the strategies of the second player. -/
lemma guarantee_isLeast (n : ℕ) (β : ℝ) (x : First ℝ) :
    IsLeast (Set.range fun y : S2 n => perDeal n β x y) (guarantee n β x) ∧
      guarantee n β x = guar n β x / ((n : ℝ) * (n - 1)) := by
  have hl : IsLeast (Set.range fun y : S2 n => perDeal n β x y)
      (guar n β x / ((n : ℝ) * (n - 1))) := by
    refine ⟨⟨⟨bestY n β x, bestY_isSecond x⟩, ?_⟩, ?_⟩
    · simp only [perDeal]; rw [guar_attained]
    · rintro _ ⟨y, rfl⟩
      exact div_le_div_of_nonneg_right (guar_le x y.2) (deals_nonneg n)
  have e : guarantee n β x = guar n β x / ((n : ℝ) * (n - 1)) := hl.csInf_eq
  exact ⟨e ▸ hl, e⟩

/-- The concession of `y` is the most that the first player wins against `y`. -/
lemma concession_isGreatest (n : ℕ) (β : ℝ) (y : Second ℝ) :
    IsGreatest (Set.range fun x : S1 n => perDeal n β x y) (concession n β y) ∧
      concession n β y = (∑ c ∈ Icc 1 n, Mx n β y c) / ((n : ℝ) * (n - 1)) := by
  have hg : IsGreatest (Set.range fun x : S1 n => perDeal n β x y)
      ((∑ c ∈ Icc 1 n, Mx n β y c) / ((n : ℝ) * (n - 1))) := by
    refine ⟨⟨⟨bestX n β y, bestX_isFirst y⟩, ?_⟩, ?_⟩
    · simp only [perDeal]; rw [payoff_bestX]
    · rintro _ ⟨x, rfl⟩
      exact div_le_div_of_nonneg_right (payoff_le_Mx y x.2) (deals_nonneg n)
  have e : concession n β y = (∑ c ∈ Icc 1 n, Mx n β y c) / ((n : ℝ) * (n - 1)) := hg.csSup_eq
  exact ⟨e ▸ hg, e⟩

/-- The guarantee is attained by a reply of the second player that never randomises. -/
lemma guarantee_attained_pure (n : ℕ) (β : ℝ) (x : First ℝ) :
    ∃ y : P2 n, perDeal n β x y = guarantee n β x := by
  refine ⟨⟨bestY n β x, bestY_isSecond x, bestY_pure x⟩, ?_⟩
  rw [(guarantee_isLeast n β x).2, perDeal, guar_attained]

/-- The concession is attained by a reply of the first player that never randomises. -/
lemma concession_attained_pure (n : ℕ) (β : ℝ) (y : Second ℝ) :
    ∃ x : P1 n, perDeal n β x y = concession n β y := by
  refine ⟨⟨bestX n β y, bestX_isFirst y, bestX_pure y⟩, ?_⟩
  rw [(concession_isGreatest n β y).2, perDeal, payoff_bestX]

lemma guarantee_le {x : First ℝ} {y : Second ℝ} (hy : IsSecond n y) :
    guarantee n β x ≤ perDeal n β x y := (guarantee_isLeast n β x).1.2 ⟨⟨y, hy⟩, rfl⟩

lemma le_concession {x : First ℝ} {y : Second ℝ} (hx : IsFirst n x) :
    perDeal n β x y ≤ concession n β y := (concession_isGreatest n β y).1.2 ⟨⟨x, hx⟩, rfl⟩

/-- No strategy guarantees more than any strategy of the second player concedes. -/
lemma guarantee_le_concession {x : First ℝ} {y : Second ℝ} (hx : IsFirst n x) (hy : IsSecond n y) :
    guarantee n β x ≤ concession n β y := (guarantee_le hy).trans (le_concession hx)

/-! The strategies without randomisation are finitely many, as far as the cards `1, …, n` go. -/

lemma payoff_congr {x x' : First ℝ} {y y' : Second ℝ}
    (hx : ∀ c ∈ Icc 1 n, x.bet c = x'.bet c ∧ x.call c = x'.call c ∧ x.fold c = x'.fold c)
    (hy : ∀ d ∈ Icc 1 n, y.call d = y'.call d ∧ y.bet d = y'.bet d) :
    payoff n β x y = payoff n β x' y' := by
  refine sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
  obtain ⟨h1, h2, h3⟩ := hx c hc
  obtain ⟨h4, h5⟩ := hy d hd
  simp only [dealPayoff, h1, h2, h3, h4, h5]

/-- The strategy that takes the action `a c` with each card `c` from 1 to `n`. -/
noncomputable def strat1 (a : (Icc 1 n : Finset ℕ) → Act) : First ℝ :=
  ofAct fun c => if h : c ∈ Icc 1 n then a ⟨c, h⟩ else .F

/-- The strategy that calls a bet with the cards `d` from 1 to `n` for which the first component of
`a d` is true, and bets after a check with those for which the second component is. -/
noncomputable def strat2 (a : (Icc 1 n : Finset ℕ) → Bool × Bool) : Second ℝ where
  call d := if h : d ∈ Icc 1 n then (if (a ⟨d, h⟩).1 then 1 else 0) else 0
  bet d := if h : d ∈ Icc 1 n then (if (a ⟨d, h⟩).2 then 1 else 0) else 0

local instance : Finite Act :=
  Finite.of_injective (fun a : Act => (decide (a = .B), decide (a = .K))) fun a b h => by
    cases a <;> cases b <;> simp_all

lemma finite_guarantees (n : ℕ) (β : ℝ) :
    (Set.range fun x : P1 n => guarantee n β x).Finite := by
  refine (Set.finite_range fun a : (Icc 1 n : Finset ℕ) → Act =>
    guarantee n β (strat1 a)).subset ?_
  rintro _ ⟨x, rfl⟩
  choose a ha using fun c : (Icc 1 n : Finset ℕ) => pure_act x.2.1 x.2.2 c.2
  refine ⟨a, ?_⟩
  simp only [guarantee, perDeal]
  refine iInf_congr fun y => ?_
  rw [payoff_congr (x := strat1 a) (x' := x) (y := y) (y' := y) (fun c hc => ?_)
    fun d _ => ⟨rfl, rfl⟩]
  obtain ⟨h1, h2, h3⟩ := ha ⟨c, hc⟩
  simp only [strat1, ofAct, dite_eq_left hc, h1, h2, h3, Act.ind]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp

lemma finite_concessions (n : ℕ) (β : ℝ) :
    (Set.range fun y : P2 n => concession n β y).Finite := by
  refine (Set.finite_range fun a : (Icc 1 n : Finset ℕ) → Bool × Bool =>
    concession n β (strat2 a)).subset ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨fun d => (decide (y.1.call d = 1), decide (y.1.bet d = 1)), ?_⟩
  simp only [concession, perDeal]
  refine iSup_congr fun x => ?_
  rw [payoff_congr (x := x) (x' := x) (y' := y) (fun c _ => ⟨rfl, rfl, rfl⟩) fun d hd => ?_]
  obtain ⟨h1, h2⟩ := y.2.2 d hd
  simp only [strat2, dite_eq_left hd]
  constructor
  · rcases h1 with h | h <;> simp [h]
  · rcases h2 with h | h <;> simp [h]

/-- `V₁(n)` is attained: it is the largest guarantee of the strategies that never randomise. -/
theorem V1_isGreatest (n : ℕ) (β : ℝ) :
    IsGreatest (Set.range fun x : P1 n => guarantee n β x) (V1 n β) :=
  ⟨(Set.range_nonempty _).csSup_mem (finite_guarantees n β),
    fun _ hv => le_csSup (finite_guarantees n β).bddAbove hv⟩

/-- `V₂(n)` is attained: it is the least concession of the strategies that never randomise. -/
theorem V2_isLeast (n : ℕ) (β : ℝ) :
    IsLeast (Set.range fun y : P2 n => concession n β y) (V2 n β) :=
  ⟨(Set.range_nonempty _).csInf_mem (finite_concessions n β),
    fun _ hv => csInf_le (finite_concessions n β).bddBelow hv⟩

lemma le_V1 {x : First ℝ} (hx : IsFirst n x) (hp : IsPure1 n x) : guarantee n β x ≤ V1 n β :=
  (V1_isGreatest n β).2 ⟨⟨x, hx, hp⟩, rfl⟩

lemma V2_le {y : Second ℝ} (hy : IsSecond n y) (hp : IsPure2 n y) : V2 n β ≤ concession n β y :=
  (V2_isLeast n β).2 ⟨⟨y, hy, hp⟩, rfl⟩

end attained

/-! ### The theorem -/

lemma deals_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n0 β ≤ n) : (0 : ℝ) < (n : ℝ) * (n - 1) := by
  have h1 : 4 + β + 2 / β ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have h2 : 0 < 2 / β := by positivity
  exact mul_pos (by linarith) (by linarith)

/-- For `n ≥ n₀(β)`, `V(n)` is the largest guarantee of the first player and the least concession of
the second player, and `n(n-1)V(n) = valueSum n β` (Theorem `thm:value`). -/
theorem V_isGreatest_isLeast {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n0 β ≤ n) :
    IsGreatest (Set.range fun x : S1 n => guarantee n β x) (V n β) ∧
      IsLeast (Set.range fun y : S2 n => concession n β y) (V n β) ∧
      (n : ℝ) * (n - 1) * V n β = valueSum n β := by
  have hN := deals_pos hβ hn
  have hx := xn_optX hβ hn
  have hy := yn_optY hβ hn
  -- the strategies `x_n` and `y_n`
  have gx : valueSum n β / ((n : ℝ) * (n - 1)) ≤ guarantee n β (xn n β) := by
    rw [(guarantee_isLeast n β _).2, ← guar_attained]
    exact div_le_div_of_nonneg_right (hx.2 _ (bestY_isSecond _)) hN.le
  have gy : concession n β (yn n β) ≤ valueSum n β / ((n : ℝ) * (n - 1)) := by
    rw [(concession_isGreatest n β _).2, sum_Mx_opt hβ hn hy]
  have ex : guarantee n β (xn n β) = valueSum n β / ((n : ℝ) * (n - 1)) :=
    le_antisymm ((guarantee_le_concession hx.1 hy.1).trans gy) gx
  have ey : concession n β (yn n β) = valueSum n β / ((n : ℝ) * (n - 1)) :=
    le_antisymm gy (gx.trans (guarantee_le_concession hx.1 hy.1))
  have g1 : IsGreatest (Set.range fun x : S1 n => guarantee n β x)
      (valueSum n β / ((n : ℝ) * (n - 1))) := by
    refine ⟨⟨⟨xn n β, hx.1⟩, ex⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (guarantee_le_concession x.2 hy.1).trans gy
  have g2 : IsLeast (Set.range fun y : S2 n => concession n β y)
      (valueSum n β / ((n : ℝ) * (n - 1))) := by
    refine ⟨⟨⟨yn n β, hy.1⟩, ey⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact gx.trans (guarantee_le_concession hx.1 y.2)
  have eV : V n β = valueSum n β / ((n : ℝ) * (n - 1)) := g1.csSup_eq
  refine ⟨eV ▸ g1, eV ▸ g2, ?_⟩
  rw [eV, mul_div_cancel₀ _ hN.ne']

/-- `n(n-1)V(n) = valueSum n β` for `n ≥ n₀(β)`. -/
theorem V_mul {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n0 β ≤ n) :
    (n : ℝ) * (n - 1) * V n β = valueSum n β :=
  (V_isGreatest_isLeast hβ hn).2.2

/-- `V₁(n) ≤ V(n) ≤ V₂(n)`: randomisation is worth at least nothing to each player. -/
theorem V1_le_V_le_V2 {n : ℕ} {β : ℝ} (hβ : 0 < β) (hn : n0 β ≤ n) :
    V1 n β ≤ V n β ∧ V n β ≤ V2 n β := by
  obtain ⟨h1, h2, -⟩ := V_isGreatest_isLeast hβ hn
  obtain ⟨⟨x, hx⟩, -⟩ := V1_isGreatest n β
  obtain ⟨⟨y, hy⟩, -⟩ := V2_isLeast n β
  exact ⟨hx ▸ h1.2 ⟨⟨x.1, x.2.1⟩, rfl⟩, hy ▸ h2.2 ⟨⟨y.1, y.2.1⟩, rfl⟩⟩

/-- **Theorem `thm:worthbets`(a).** For every rational bet `β > 0` and every `n ≥ n₃(β)`,
`n(n-1)(V(n) - V₁(n)) ≤ C₁(β)`. -/
theorem thm_worthbets_a {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n3 β ≤ n) :
    (n : ℝ) * (n - 1) * (V n β - V1 n β) ≤ C1 β := by
  have hb : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.2 hβ
  obtain ⟨hn0, -⟩ := exists_pure (K := ℝ) hβ hn
  obtain ⟨x, hx, hp, hc⟩ := cert_a (K := ℝ) hβ hn
  have hN := deals_pos hb hn0
  have h1 : (valueSum n (β : ℝ) - C1 β) / ((n : ℝ) * (n - 1)) ≤ V1 n β := by
    refine le_trans ?_ (le_V1 hx hp)
    rw [(guarantee_isLeast n _ x).2, ← guar_attained]
    exact div_le_div_of_nonneg_right (hc _ (bestY_isSecond x)) hN.le
  rw [div_le_iff₀ hN] at h1
  have h2 := V_mul hb hn0
  linarith

/-- Theorem `thm:worthbets`(a) with the constant written out: for `β = p/q` in lowest terms,
`s = gcd(p, 2)`, `A = (p + q)/s` and every `n ≥ n₃(β)`,
`n(n-1)(V(n) - V₁(n)) ≤ (2+β)²/16 + (2+β)/2 + βA²/4 + βA`. -/
theorem thm_worthbets_a_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) {β A : ℚ}
    (hβ : β = (p : ℚ) / q) (hA : A = ((p : ℚ) + q) / Nat.gcd p 2) {n : ℕ} (hn : n3 β ≤ n) :
    (n : ℝ) * (n - 1) * (V n β - V1 n β) ≤
      (2 + (β : ℝ)) ^ 2 / 16 + (2 + (β : ℝ)) / 2 + β * (A : ℝ) ^ 2 / 4 + β * A := by
  have hb : 0 < β := by rw [hβ]; positivity
  have h := thm_worthbets_a hb hn
  have e : AA β = A := by rw [hβ, hA, AA_div hq hpq]
  rw [C1, e] at h
  push_cast at h
  exact h

/-- Theorem `thm:worthbets`(a) for the bet 1: `n(n-1)(V(n) - V₁(n)) ≤ 81/16` for `n ≥ 49`. -/
theorem worthbets_one {n : ℕ} (hn : 49 ≤ n) :
    (n : ℝ) * (n - 1) * (V n 1 - V1 n 1) ≤ 81 / 16 := by
  have h := thm_worthbets_a (β := 1) (by norm_num) (n := n) (by rw [n3_one]; exact hn)
  rw [C1_one] at h
  push_cast at h
  exact h

/-- Theorem `thm:worthbets`(a) for the bet 2: `n(n-1)(V(n) - V₁(n)) ≤ 57/8` for `n ≥ 37`. -/
theorem worthbets_two {n : ℕ} (hn : 37 ≤ n) :
    (n : ℝ) * (n - 1) * (V n 2 - V1 n 2) ≤ 57 / 8 := by
  have h := thm_worthbets_a (β := 2) (by norm_num) (n := n) (by rw [n3_two]; exact hn)
  rw [C1_two] at h
  push_cast at h
  exact h

/-- **Theorem `thm:worthbets`(b).** For every bet `β > 0` and every `n ≥ n₀(β)`,
`n(n-1)(V₂(n) - V(n)) ≤ max(2, β) n`. -/
theorem thm_worthbets_b {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n0 β ≤ n) :
    (n : ℝ) * (n - 1) * (V2 n β - V n β) ≤ max 2 β * n := by
  obtain ⟨y, hy, hp, hc⟩ := cert_b hβ hn
  have hN := deals_pos hβ hn
  have h1 : V2 n β ≤ (valueSum n β + max 2 β * n) / ((n : ℝ) * (n - 1)) := by
    refine (V2_le hy hp).trans ?_
    rw [(concession_isGreatest n β y).2, ← payoff_bestX]
    exact div_le_div_of_nonneg_right (hc _ (bestX_isFirst y)) hN.le
  rw [le_div_iff₀ hN] at h1
  have h2 := V_mul hβ hn
  linarith

/-- For a rational bet, randomisation is worth at most `C₁(β)/(n(n-1))` chips per deal to the first
player, so at most of order `1/n²`. -/
theorem worth_first {β : ℚ} (hβ : 0 < β) {n : ℕ} (hn : n3 β ≤ n) :
    V n β - V1 n β ≤ C1 β / ((n : ℝ) * (n - 1)) := by
  have hb : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.2 hβ
  obtain ⟨hn0, -⟩ := exists_pure (K := ℝ) hβ hn
  rw [le_div_iff₀ (deals_pos hb hn0)]
  linarith [thm_worthbets_a hβ hn]

/-- Randomisation is worth at most `max(2, β)/(n-1)` chips per deal to the second player, so at most
of order `1/n`. -/
theorem worth_second {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n0 β ≤ n) :
    V2 n β - V n β ≤ max 2 β / ((n : ℝ) - 1) := by
  have h1 : 4 + β + 2 / β ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have h2 : 0 < 2 / β := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < n := by linarith
  rw [le_div_iff₀ hn1]
  refine le_of_mul_le_mul_left ?_ hn2
  linarith [thm_worthbets_b hβ hn]

/-- For an irrational bet there are no whole numbers `b_L` and `b_H` other than 0 with
`βb_H = (2+β)b_L`, on which the proof of part (a) rests. -/
theorem irrational_whole {β : ℝ} (hβ : Irrational β) {bL bH : ℕ}
    (h : β * bH = (2 + β) * bL) : bL = 0 ∧ bH = 0 := by
  by_cases e : bH = bL
  · subst e
    have : (bH : ℝ) = 0 := by linarith
    have : bH = 0 := by exact_mod_cast this
    exact ⟨this, this⟩
  · have hne : (bH : ℝ) - bL ≠ 0 := sub_ne_zero.2 (by exact_mod_cast e)
    refine absurd ⟨2 * (bL : ℚ) / ((bH : ℚ) - bL), ?_⟩ hβ
    push_cast
    rw [div_eq_iff hne]
    linarith

end KNGaps.KuhnWorthBets
