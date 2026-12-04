import KuhnLean.VonNeumann.Shape

/-!
# Pure equilibria for a rational bet (Lemmas 3 and 4)

`hasPureEquilibrium_iff`: for every rational `b > 0` and `n ≥ 2`, the game has an equilibrium in
pure strategies if and only if `n ≤ 2 + b/2`, or there are whole numbers `p, t ≥ 1` with
`(b+2)p = bt` and a whole number `C` in `I₁ ∩ I₂`, where
`I₁ = [2(n-p-1)/(b+2), 2(n-p)/(b+2)]` and `I₂ = [2t-1, 2t+1]`.
-/

namespace VonNeumann

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {b : K}

omit [IsStrictOrderedRing K] in
/-- A discrete intermediate value theorem. -/
lemma exists_cross (f : ℕ → K) {a e : ℕ} (hae : a ≤ e) (ha : 0 ≤ f a) (he : f e < 0) :
    ∃ m, a ≤ m ∧ m < e ∧ 0 ≤ f m ∧ f (m + 1) < 0 := by
  induction e, hae using Nat.le_induction with
  | base => exact absurd ha (not_le.2 he)
  | succ e hae ih =>
    by_cases h : f e < 0
    · obtain ⟨m, h1, h2, h3, h4⟩ := ih h
      exact ⟨m, h1, by omega, h3, h4⟩
    · exact ⟨e, hae, by omega, not_lt.1 h, he⟩

/-- The total calling count of a pure strategy is a whole number. -/
lemma total_nat {f : ℕ → K} (hf : IsPure n f) : ∃ C : ℕ, ∑ x ∈ Icc 1 n, f x = C := by
  refine ⟨((Icc 1 n).filter (fun x => f x = 1)).card, ?_⟩
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun x hx => ?_
  rcases hf x hx with h | h <;> simp [h]

lemma IsPure.nonneg {f : ℕ → K} (hf : IsPure n f) {x : ℕ} (hx : x ∈ Icc 1 n) : 0 ≤ f x := by
  rcases hf x hx with h | h <;> simp [h]

lemma IsPure.le_one {f : ℕ → K} (hf : IsPure n f) {x : ℕ} (hx : x ∈ Icc 1 n) : f x ≤ 1 := by
  rcases hf x hx with h | h <;> simp [h]

section necessary

variable {β γ : ℕ → K}

/-- Lemma 3(ii): the first player does not bet with every card. -/
lemma exists_check (hb : 0 < b) (hn : 2 ≤ n) (hβ : IsPure n β) (hγ : IsStrategy n γ)
    (h1 : E1 n b β γ)
    (h2 : E2 n b β γ) : ∃ c ∈ Icc 1 n, β c = 0 := by
  have mem : ∀ {x}, 1 ≤ x → x ≤ n → x ∈ Icc 1 n := fun h h' => mem_Icc.2 ⟨h, h'⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ x ∈ Icc 1 n, β x = 1 := fun x hx => (hβ x hx).resolve_left (hcon x hx)
  -- `z(d) = b(n-d) - (b+2)(d-1)`
  have hz : ∀ d, 1 ≤ d → d ≤ n →
      callGain n b β d = b * ((n : K) - d) - (b + 2) * ((d : K) - 1) := by
    intro d hd hd'
    unfold callGain lo hi
    rw [sum_Ico_const (k := 1) (fun x hx => hall x (by
        simp only [mem_Ico, mem_Icc] at hx ⊢; omega)) hd,
      sum_Ioc_const (k := 1) (fun x hx => hall x (by
        simp only [mem_Ioc, mem_Icc] at hx ⊢; omega)) hd']
    push_cast; ring
  have hz1 : 0 ≤ callGain n b β 1 := by
    rw [hz 1 le_rfl (by omega)]
    have : (1 : K) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    push_cast; nlinarith
  have hzn : callGain n b β n < 0 := by
    rw [hz n (by omega) le_rfl]
    have : (2 : K) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨m, hm1, hmn, hzm, hzm1⟩ := exists_cross (callGain n b β) (by omega) hz1 hzn
  have hγ1 : ∀ x ∈ Ioc m n, γ x = 1 := fun x hx => by
    rw [mem_Ioc] at hx
    exact (h2 x (mem (by omega) hx.2)).2
      (lt_of_le_of_lt (callGain_anti hb hβ (by omega) (by omega) hx.2) hzm1)
  have hhi : hi n γ m = ((n : K) - m) * 1 := sum_Ioc_const hγ1 hmn.le
  have D1 := (h1 1 (mem le_rfl (by omega))).1 (hall 1 (mem le_rfl (by omega)))
  unfold betGain at D1
  rw [lo_one] at D1
  have hsub := hi_sub (n := n) (f := γ) (a := 1) (c := m) hm1 hmn.le
  have hpos : 0 ≤ ∑ x ∈ Ioc 1 m, γ x := sum_nonneg fun x hx =>
    (hγ x (mem (by simp only [mem_Ioc] at hx; omega) (by simp only [mem_Ioc] at hx; omega))).1
  rw [hz m hm1 hmn.le] at hzm
  have hmq : (1 : K) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : K) + 1 ≤ n := by exact_mod_cast hmn
  -- `b(n-m) ≥ (b+2)(m-1)` and `2(n-1) ≥ (b+2)(n-m)` are incompatible
  push_cast at D1
  have hge : (n : K) - m ≤ hi n γ 1 := by linarith
  have h3 : 2 * ((n : K) - 1) ≥ (b + 2) * ((n : K) - m) := by
    nlinarith [mul_le_mul_of_nonneg_left hge (show (0 : K) ≤ b + 2 by linarith)]
  have h4 : b * ((m : K) - 1) ≤ 0 := by nlinarith
  have h5 : (m : K) - 1 ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos hb h]
  nlinarith [mul_pos hb (show (0 : K) < n - m by linarith)]

/-- Lemmas 2, 3 and 4(b): what (E1) and (E2) force for a pure `S` and any `γ`. `S` is the
two-block strategy `{1, …, p} ∪ {n-t+1, …, n}`, and either `p = 0`, `t ≤ 1` and `n ≤ 2 + b/2`, or
`p ≥ 1`, `(b+2)p = bt` and `C = ∑ γ` lies in `I₁ ∩ I₂`. -/
theorem necessary (hb : 0 < b) (hn : 2 ≤ n) (hβ : IsPure n β) (hγ : IsStrategy n γ)
    (h1 : E1 n b β γ) (h2 : E2 n b β γ) :
    ∃ p t : ℕ, p + t ≤ n ∧ (∀ x ∈ Icc 1 n, β x = block n p t x) ∧
      ((p = 0 ∧ t ≤ 1 ∧ (n : K) ≤ 2 + b / 2) ∨
        (1 ≤ p ∧ (b + 2) * p = b * t ∧
          2 * ((n : K) - p - 1) ≤ (b + 2) * ∑ x ∈ Icc 1 n, γ x ∧
          (b + 2) * ∑ x ∈ Icc 1 n, γ x ≤ 2 * ((n : K) - p) ∧
          2 * (t : K) - 1 ≤ ∑ x ∈ Icc 1 n, γ x ∧ ∑ x ∈ Icc 1 n, γ x ≤ 2 * t + 1)) := by
  have mem : ∀ {x}, 1 ≤ x → x ≤ n → x ∈ Icc 1 n := fun h h' => mem_Icc.2 ⟨h, h'⟩
  have g0 : ∀ {x}, 1 ≤ x → x ≤ n → 0 ≤ γ x := fun h h' => (hγ _ (mem h h')).1
  have g1 : ∀ {x}, 1 ≤ x → x ≤ n → γ x ≤ 1 := fun h h' => (hγ _ (mem h h')).2
  obtain ⟨c0, hc0, hβc0⟩ := exists_check hb hn hβ hγ h1 h2
  rw [mem_Icc] at hc0
  -- `p + 1` is the lowest checking card and `n - t` the highest
  have hex : ∃ p, p + 1 ≤ n ∧ β (p + 1) = 0 :=
    ⟨c0 - 1, by omega, by rw [Nat.sub_add_cancel hc0.1]; exact hβc0⟩
  obtain ⟨p, ⟨hp1, hβp1⟩, hpmin⟩ : ∃ p, (p + 1 ≤ n ∧ β (p + 1) = 0) ∧
      ∀ q < p, ¬ (q + 1 ≤ n ∧ β (q + 1) = 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q hq => Nat.find_min hex hq⟩
  have hex' : ∃ t, t < n ∧ β (n - t) = 0 :=
    ⟨n - c0, by omega, by rw [Nat.sub_sub_self hc0.2]; exact hβc0⟩
  obtain ⟨t, ⟨ht1, hβt1⟩, htmin⟩ : ∃ t, (t < n ∧ β (n - t) = 0) ∧
      ∀ q < t, ¬ (q < n ∧ β (n - q) = 0) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun q hq => Nat.find_min hex' hq⟩
  have hlow : ∀ x, 1 ≤ x → x ≤ p → β x = 1 := fun x hx hxp =>
    (hβ x (mem hx (by omega))).resolve_left fun h =>
      hpmin (x - 1) (by omega) ⟨by omega, by rw [Nat.sub_add_cancel hx]; exact h⟩
  have hhigh : ∀ x, n - t < x → x ≤ n → β x = 1 := fun x hx hxn =>
    (hβ x (mem (by omega) hxn)).resolve_left fun h =>
      htmin (n - x) (by omega) ⟨by omega, by rw [Nat.sub_sub_self hxn]; exact h⟩
  have hpt : p + 1 ≤ n - t := by
    by_contra hcon
    have := hlow (n - t) (by omega) (by omega)
    rw [hβt1] at this; norm_num at this
  have hmid : ∀ x, p + 1 ≤ x → x ≤ n - t → β x = 0 := fun x hx hx' => by
    rcases hβ x (mem (by omega) (by omega)) with h | h
    · exact h
    · exfalso
      rcases Nat.eq_or_lt_of_le hx with rfl | hx
      · rw [hβp1] at h; norm_num at h
      rcases Nat.eq_or_lt_of_le hx' with rfl | hx'
      · rw [hβt1] at h; norm_num at h
      exact no_gap hb hβ hγ h1 h2 (by omega) hx hx' (by omega) hβp1 h hβt1
  -- the checking cards are the middle block, so `z = ζ = bt - (b+2)p` there
  have hblock : ∀ x ∈ Icc 1 n, β x = block n p t x := fun x hx => by
    rw [mem_Icc] at hx; unfold block
    split_ifs with h
    · rcases h with h | h
      · exact hlow x hx.1 h
      · exact hhigh x h hx.2
    · push Not at h; exact hmid x (by omega) (by omega)
  have hz : ∀ d, d ≤ n → callGain n b β d = callGain n b (block n p t) d := fun d hd => by
    unfold callGain; rw [hi_congr hblock, lo_congr hblock (by omega)]
  have hpt' : p + t ≤ n := by omega
  have zmid : ∀ d, p + 1 ≤ d → d ≤ n - t → callGain n b β d = b * t - (b + 2) * p :=
    fun d hd hd' => by rw [hz d (by omega)]; exact callGain_block_mid hpt' hd hd'
  have hnt : ((n - t : ℕ) : K) = n - t := Nat.cast_sub ht1.le
  have hpq : (0 : K) ≤ p := by positivity
  have htq : (0 : K) ≤ t := by positivity
  -- the totals of `γ`
  have tot : ∀ c ∈ Icc 1 n, lo γ c + γ c + hi n γ c = ∑ x ∈ Icc 1 n, γ x :=
    fun c hc => lo_add_hi hc
  have tot1 := tot 1 (mem le_rfl (by omega))
  have totn := tot n (mem (by omega) le_rfl)
  rw [lo_one] at tot1
  rw [hi_self] at totn
  rcases lt_trichotomy (b * t - (b + 2) * p) 0 with hζ | hζ | hζ
  · -- `ζ < 0` (Lemma 3(iv)): then `Δ(p+1) > Δ(p) ≥ 0` although `p + 1` checks
    exfalso
    have hp : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · rw [h] at hζ; push_cast at hζ; nlinarith
      · exact h
    have hγp1 := (h2 (p + 1) (mem (by omega) hp1)).2 (by rw [zmid (p + 1) le_rfl hpt]; exact hζ)
    have Dp := (h1 p (mem hp (by omega))).1 (hlow p hp le_rfl)
    have Dp1 := (h1 (p + 1) (mem (by omega) hp1)).2 hβp1
    have step := betGain_succ (n := n) (b := b) γ (c := p) hp hp1
    rw [hγp1] at step
    have := g0 hp (by omega)
    nlinarith
  · -- `ζ = 0`
    rcases Nat.eq_zero_or_pos p with hp0 | hp
    · -- Lemma 3(i): `S` is empty
      have ht0 : t = 0 := by
        rw [hp0] at hζ; push_cast at hζ
        have : (t : K) = 0 := by
          rcases mul_eq_zero.1 (show b * t = 0 by linarith) with h | h
          · exact absurd h hb.ne'
          · exact h
        exact_mod_cast this
      refine ⟨p, t, hpt', hblock, Or.inl ⟨hp0, by omega, ?_⟩⟩
      subst hp0 ht0
      have Dn := (h1 n (mem (by omega) le_rfl)).2 (hmid n (by omega) (by omega))
      have D1 := (h1 1 (mem le_rfl (by omega))).2 (hmid 1 le_rfl (by omega))
      unfold betGain at Dn D1
      rw [hi_self, lo_one] at *
      have := g0 le_rfl (by omega : 1 ≤ n)
      have := g1 (by omega : 1 ≤ n) le_rfl
      push_cast at Dn D1
      have hlo : 0 ≤ lo γ n := sum_nonneg fun x hx => (hγ x (by
        simp only [mem_Ico, mem_Icc] at hx ⊢; omega)).1
      have hlo' : lo γ n ≤ 0 := by
        by_contra h; push Not at h; nlinarith [mul_pos hb h]
      have hhi : hi n γ 1 ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hhi (show (0 : K) ≤ b + 2 by linarith)]
    · -- Lemma 4(b): the main case
      have ht : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · rw [h] at hζ
          have : (1 : K) ≤ p := by exact_mod_cast hp
          push_cast at hζ; nlinarith
        · exact h
      obtain ⟨C, hC⟩ : ∃ C : K, ∑ x ∈ Icc 1 n, γ x = C := ⟨_, rfl⟩
      refine ⟨p, t, hpt', hblock, Or.inr ⟨hp, by linarith, ?_⟩⟩
      rw [hC]
      set e := n - t with he
      -- `z(p) = b + 2 > 0` and `z(e+1) = -b < 0`
      have zp : callGain n b β p = b + 2 := by
        have s := callGain_succ (n := n) (b := b) β (d := p) hp hp1
        rw [zmid (p + 1) le_rfl hpt, hβp1, hlow p hp le_rfl] at s
        linarith
      have ze1 : callGain n b β (e + 1) = -b := by
        have s := callGain_succ (n := n) (b := b) β (d := e) (by omega) (by omega)
        rw [zmid e hpt le_rfl, hβt1, hhigh (e + 1) (by omega) (by omega)] at s
        linarith
      have γlow : ∀ x ∈ Icc 1 p, γ x = 0 := fun x hx => by
        rw [mem_Icc] at hx
        exact (h2 x (mem hx.1 (by omega))).1 (by
          have := callGain_anti hb hβ hx.1 hx.2 (by omega); linarith)
      have γhigh : ∀ x ∈ Icc (e + 1) n, γ x = 1 := fun x hx => by
        rw [mem_Icc] at hx
        exact (h2 x (mem (by omega) hx.2)).2 (by
          have := callGain_anti hb hβ (by omega : 1 ≤ e + 1) hx.1 hx.2; linarith)
      have lop : lo γ p = 0 := by
        rw [lo, sum_Ico_const (k := 0) (fun x hx => γlow x (by
          simp only [mem_Ico, mem_Icc] at hx ⊢; omega)) hp]; ring
      have lop1 : lo γ (p + 1) = 0 := by
        rw [lo, sum_Ico_const (k := 0) (fun x hx => γlow x (by
          simp only [mem_Ico, mem_Icc] at hx ⊢; omega)) (by omega)]; ring
      have hie1 : hi n γ (e + 1) = ((n : K) - (e + 1 : ℕ)) * 1 :=
        sum_Ioc_const (fun x hx => γhigh x (by
          simp only [mem_Ioc, mem_Icc] at hx ⊢; omega)) (by omega)
      have loe1 : lo γ (e + 1) = lo γ e + γ e := by
        have := lo_sub (f := γ) (a := e) (c := e + 1) (by omega) (by omega)
        rw [Nat.Ico_succ_singleton, sum_singleton] at this; linarith
      have tp := tot p (mem hp (by omega))
      have tp1 := tot (p + 1) (mem (by omega) hp1)
      have te := tot e (mem (by omega) (by omega))
      have te1 := tot (e + 1) (mem (by omega) (by omega))
      rw [γhigh (e + 1) (mem_Icc.2 ⟨le_rfl, by omega⟩)] at te1
      have Dp := (h1 p (mem hp (by omega))).1 (hlow p hp le_rfl)
      have Dp1 := (h1 (p + 1) (mem (by omega) hp1)).2 hβp1
      have De := (h1 e (mem (by omega) (by omega))).2 hβt1
      have De1 := (h1 (e + 1) (mem (by omega) (by omega))).1 (hhigh (e + 1) (by omega) (by omega))
      unfold betGain at Dp Dp1 De De1
      have γp1 := g0 (by omega : 1 ≤ p + 1) hp1
      have γe := g1 (by omega : 1 ≤ e) (by omega : e ≤ n)
      have heq : (e : K) = n - t := by rw [he]; exact hnt
      push_cast at Dp Dp1 De De1 hie1 tp1
      rw [lop] at Dp tp
      rw [lop1] at Dp1 tp1
      rw [hie1] at De1 te1
      rw [hC] at tp tp1 te te1
      rw [γlow p (mem_Icc.2 ⟨hp, le_rfl⟩)] at tp
      have hip : hi n γ p = C := by linarith
      have hip1 : hi n γ (p + 1) = C - γ (p + 1) := by linarith
      have loe1' : lo γ (e + 1) = C - t := by rw [heq] at te1; linarith
      have hie : hi n γ e = t := by linarith
      have loe : lo γ e = C - γ e - t := by linarith
      rw [hip] at Dp
      rw [hip1] at Dp1
      rw [loe1', heq] at De1
      rw [hie, loe, heq] at De
      refine ⟨by linarith [mul_nonneg (show (0 : K) ≤ b + 2 by linarith) γp1], by linarith,
        ?_, ?_⟩
      · by_contra hcon; push Not at hcon
        linarith [mul_pos hb (show (0 : K) < 2 * t - 1 - C by linarith)]
      · by_contra hcon; push Not at hcon
        linarith [mul_pos hb (show (0 : K) < C - γ e - 2 * t by linarith)]
  · -- `ζ > 0` (Lemma 3(iii)): then `S = {n}`
    have γlow : ∀ x ∈ Icc 1 (n - t), γ x = 0 := fun x hx => by
      rw [mem_Icc] at hx
      exact (h2 x (mem hx.1 (by omega))).1 (by
        have := callGain_anti hb hβ hx.1 hx.2 (by omega)
        rw [zmid (n - t) hpt le_rfl] at this; linarith)
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hζ; push_cast at hζ
        nlinarith [mul_nonneg (show (0 : K) ≤ b + 2 by linarith) hpq]
      · exact h
    set e := n - t with he
    have ze1 : callGain n b β (e + 1) = b * t - (b + 2) * p - b := by
      have s := callGain_succ (n := n) (b := b) β (d := e) (by omega) (by omega)
      rw [zmid e hpt le_rfl, hβt1, hhigh (e + 1) (by omega) (by omega)] at s
      linarith
    have De := (h1 e (mem (by omega) (by omega))).2 hβt1
    have De1 := (h1 (e + 1) (mem (by omega) (by omega))).1 (hhigh (e + 1) (by omega) (by omega))
    -- `ζ ≤ b`, for otherwise `Δ(e+1) = Δ(e) - 2 < 0`
    have hζb : b * t - (b + 2) * p ≤ b := by
      by_contra hcon
      push Not at hcon
      have hγe1 := (h2 (e + 1) (mem (by omega) (by omega))).1 (by rw [ze1]; linarith)
      have step := betGain_succ (n := n) (b := b) γ (c := e) (by omega) (by omega)
      rw [hγe1, γlow e (mem_Icc.2 ⟨by omega, le_rfl⟩)] at step
      linarith
    rcases Nat.lt_or_ge t 2 with ht2 | ht2
    · -- `t = 1`, so `p = 0` and `S = {n}`
      have ht1' : t = 1 := by omega
      have hp0 : p = 0 := by
        rcases Nat.eq_zero_or_pos p with h | h
        · exact h
        · exfalso
          have : (1 : K) ≤ p := by exact_mod_cast h
          rw [ht1'] at hζ; push_cast at hζ; nlinarith
      refine ⟨p, t, hpt', hblock, Or.inl ⟨hp0, by omega, ?_⟩⟩
      subst hp0
      have D1 := (h1 1 (mem le_rfl (by omega))).2 (hmid 1 le_rfl (by omega))
      unfold betGain at D1
      rw [lo_one] at D1
      have lon : lo γ n = 0 := by
        rw [lo, sum_Ico_const (k := 0) (fun x hx => γlow x (by
          simp only [mem_Ico, mem_Icc] at hx ⊢; omega)) (by omega)]; ring
      rw [lon] at totn
      rw [γlow 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)] at tot1
      have := g1 (by omega : 1 ≤ n) le_rfl
      have hhi : hi n γ 1 ≤ 1 := by linarith
      push_cast at D1
      linarith [mul_le_mul_of_nonneg_left hhi (show (0 : K) ≤ b + 2 by linarith)]
    · -- `t ≥ 2`: `γ = 1` above `e + 1`, so `Δ(e+1) = -b(t-1) < 0`
      exfalso
      have ze2 : callGain n b β (e + 2) < 0 := by
        have s := callGain_succ (n := n) (b := b) β (d := e + 1) (by omega) (by omega)
        rw [ze1, hhigh (e + 1) (by omega) (by omega), hhigh (e + 1 + 1) (by omega) (by omega)] at s
        rw [s]; nlinarith
      have γhigh : ∀ x ∈ Ioc (e + 1) n, γ x = 1 := fun x hx => by
        rw [mem_Ioc] at hx
        exact (h2 x (mem (by omega) hx.2)).2 (by
          have := callGain_anti hb hβ (by omega : 1 ≤ e + 2) (by omega) hx.2; linarith)
      have hie1 : hi n γ (e + 1) = ((n : K) - (e + 1 : ℕ)) * 1 := sum_Ioc_const γhigh (by omega)
      have loe1 : lo γ (e + 1) = 0 := by
        rw [lo, sum_Ico_const (k := 0) (fun x hx => γlow x (by
          simp only [mem_Ico, mem_Icc] at hx ⊢; omega)) (by omega)]; ring
      unfold betGain at De1
      rw [hie1, loe1] at De1
      have heq : (e : K) = n - t := by rw [he]; exact hnt
      have : (2 : K) ≤ t := by exact_mod_cast ht2
      push_cast at De1
      nlinarith

end necessary

section sufficient

/-- The threshold strategy that calls with the cards above `k`. -/
def threshold (k : ℕ) (x : ℕ) : K := if k < x then 1 else 0

lemma threshold_isPure (k : ℕ) : IsPure n (threshold (K := K) k) := by
  intro x _; unfold threshold; split_ifs <;> simp

lemma betGain_threshold_low {k c : ℕ} (hk : k ≤ n) (hc : 1 ≤ c) (hck : c ≤ k) :
    betGain n b (threshold (K := K) k) c = 2 * ((n : K) - c) - (b + 2) * ((n : K) - k) := by
  have hlo : lo (threshold (K := K) k) c = 0 := by
    rw [lo, sum_Ico_const (k := 0) (fun x hx => by
      simp only [mem_Ico] at hx; unfold threshold; rw [ite_eq_right (by omega)]) hc]; ring
  have h1 := hi_sub (n := n) (f := threshold (K := K) k) hck hk
  rw [sum_Ioc_const (k := 0) (fun x hx => by
    simp only [mem_Ioc] at hx; unfold threshold; rw [ite_eq_right (by omega)]) hck] at h1
  have h2 : hi n (threshold (K := K) k) k = ((n : K) - k) * 1 := sum_Ioc_const (fun x hx => by
    simp only [mem_Ioc] at hx; unfold threshold; rw [ite_eq_left (by omega)]) hk
  have hc : hi n (threshold (K := K) k) c = (n : K) - k := by linarith
  unfold betGain; rw [hlo, hc]; ring

lemma betGain_threshold_high {k c : ℕ} (hcn : c ≤ n) (hkc : k < c) :
    betGain n b (threshold (K := K) k) c = b * (((n : K) - k) - 1 - 2 * ((n : K) - c)) := by
  have h1 := lo_sub (f := threshold (K := K) k) (a := k + 1) (c := c) (by omega) hkc
  rw [sum_Ico_const (k := 1) (fun x hx => by
    simp only [mem_Ico] at hx; unfold threshold; rw [ite_eq_left (by omega)]) hkc] at h1
  have h0 : lo (threshold (K := K) k) (k + 1) = 0 := by
    rw [lo, sum_eq_zero fun x hx => by
      simp only [mem_Ico] at hx; unfold threshold; rw [ite_eq_right (by omega)]]
  have h2 : hi n (threshold (K := K) k) c = ((n : K) - c) * 1 := sum_Ioc_const (fun x hx => by
    simp only [mem_Ioc] at hx; unfold threshold; rw [ite_eq_left (by omega)]) hcn
  push_cast at h1; rw [h0] at h1
  have hc : lo (threshold (K := K) k) c = (c : K) - k - 1 := by linarith
  unfold betGain; rw [h2, hc]; ring

/-- Lemma 3, converse: for `n ≤ 2 + b/2`, never betting and calling only with card `n` is an
equilibrium. -/
theorem sufficient_small (h : (n : K) ≤ 2 + b / 2) : HasPureEquilibrium n b := by
  have hγ : IsPure n (threshold (K := K) (n - 1)) := threshold_isPure _
  have hβ : IsPure n (fun _ => (0 : K)) := fun _ _ => Or.inl rfl
  refine ⟨fun _ => (0 : K), threshold (K := K) (n - 1), hβ, hγ,
    (isEquilibrium_iff hβ hγ).2 ⟨?_, ?_⟩⟩
  · intro c hc
    rw [mem_Icc] at hc
    refine ⟨fun h => absurd h (by norm_num), fun _ => ?_⟩
    rcases Nat.lt_or_ge c n with hcn | hcn
    · rw [betGain_threshold_low (by omega) hc.1 (by omega)]
      have : (1 : K) ≤ c := by exact_mod_cast hc.1
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
      nlinarith
    · rw [betGain_threshold_high hc.2 (by omega), show c = n by omega]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
      ring_nf; rfl
  · intro d _
    have : callGain n b (fun _ => 0) d = 0 := by simp [callGain, lo, hi]
    rw [this]
    exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩

/-- Lemma 4(c): a whole number `C` in `I₁ ∩ I₂` gives an equilibrium in pure strategies. -/
theorem sufficient_main (hb : 0 < b) {p t C : ℕ} (hp : 1 ≤ p) (hpt : (b + 2) * p = b * t)
    (hC1 : 2 * ((n : K) - p - 1) ≤ (b + 2) * C) (hC2 : (b + 2) * C ≤ 2 * ((n : K) - p))
    (hC3 : 2 * (t : K) - 1 ≤ C) (hC4 : (C : K) ≤ 2 * t + 1) : HasPureEquilibrium n b := by
  have hpq : (1 : K) ≤ p := by exact_mod_cast hp
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hpt; push_cast at hpt; nlinarith
    · exact h
  have htq : (1 : K) ≤ t := by exact_mod_cast ht
  have hCt : t ≤ C := by
    have : (t : K) ≤ C := by linarith
    exact_mod_cast this
  have hCn : p + C ≤ n := by
    have h0 : (0 : K) ≤ C := by positivity
    have : ((p + C : ℕ) : K) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have hptn : p + t ≤ n := by omega
  set k := n - C with hk
  have hkq : ((n : K) - k) = C := by rw [hk, Nat.cast_sub (by omega)]; ring
  have hβ : IsPure n (block (K := K) n p t) := block_isPure
  have hγ : IsPure n (threshold (K := K) k) := threshold_isPure k
  refine ⟨block n p t, threshold k, hβ, hγ, (isEquilibrium_iff hβ hγ).2 ⟨?_, ?_⟩⟩
  · intro c hc
    rw [mem_Icc] at hc
    have hcq : (1 : K) ≤ c := by exact_mod_cast hc.1
    have hcn : (c : K) ≤ n := by exact_mod_cast hc.2
    unfold block
    split_ifs with h
    · refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
      rcases h with h | h
      · rw [betGain_threshold_low (by omega) hc.1 (by omega), hkq]
        have : (c : K) ≤ p := by exact_mod_cast h
        nlinarith
      · rw [betGain_threshold_high hc.2 (by omega), hkq]
        have : ((n - t : ℕ) : K) + 1 ≤ c := by exact_mod_cast h
        rw [Nat.cast_sub (by omega)] at this
        apply mul_nonneg hb.le; linarith
    · refine ⟨fun h => absurd h (by norm_num), fun _ => ?_⟩
      push Not at h
      rcases Nat.lt_or_ge k c with hkc | hkc
      · rw [betGain_threshold_high hc.2 hkc, hkq]
        have : (c : K) ≤ ((n - t : ℕ) : K) := by exact_mod_cast h.2
        rw [Nat.cast_sub (by omega)] at this
        apply mul_nonpos_of_nonneg_of_nonpos hb.le; linarith
      · rw [betGain_threshold_low (by omega) hc.1 hkc, hkq]
        have : (p : K) + 1 ≤ c := by exact_mod_cast h.1
        nlinarith
  · intro d hd
    rw [mem_Icc] at hd
    have zp := callGain_block_p (b := b) hptn hp
    have zt := callGain_block_top (b := b) hptn ht
    rcases Nat.lt_or_ge p d with hpd | hpd
    · rcases Nat.lt_or_ge (n - t) d with htd | htd
      · -- top block: `z < 0` and `γ = 1`
        have : callGain n b (block n p t) d < 0 := by
          have := callGain_anti hb hβ (by omega : 1 ≤ n - t + 1) (by omega : n - t + 1 ≤ d) hd.2
          linarith
        refine ⟨fun h => absurd h (not_lt.2 this.le), fun _ => ?_⟩
        unfold threshold; rw [ite_eq_left (by omega)]
      · -- middle: `z = 0`
        rw [callGain_block_mid hptn hpd htd]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
    · -- bottom block: `z > 0` and `γ = 0`
      have : 0 < callGain n b (block n p t) d := by
        have := callGain_anti hb hβ hd.1 hpd (by omega)
        linarith
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 this.le)⟩
      unfold threshold; rw [ite_eq_right (by omega)]

end sufficient

/-- Theorem 1(b) before the number theory, for every rational bet `b > 0`. -/
theorem hasPureEquilibrium_iff (hb : 0 < b) (hn : 2 ≤ n) :
    HasPureEquilibrium n b ↔
      (n : K) ≤ 2 + b / 2 ∨ ∃ p t C : ℕ, 1 ≤ p ∧ (b + 2) * p = b * t ∧
        2 * ((n : K) - p - 1) ≤ (b + 2) * C ∧ (b + 2) * C ≤ 2 * ((n : K) - p) ∧
        2 * (t : K) - 1 ≤ C ∧ (C : K) ≤ 2 * t + 1 := by
  constructor
  · rintro ⟨β, γ, hβ, hγ, h⟩
    obtain ⟨h1, h2⟩ := (isEquilibrium_iff hβ hγ).1 h
    obtain ⟨p, t, -, -, h | ⟨hp, hpt, h3, h4, h5, h6⟩⟩ := necessary hb hn hβ hγ.isStrategy h1 h2
    · exact Or.inl h.2.2
    · obtain ⟨C, hC⟩ := total_nat hγ
      rw [hC] at h3 h4 h5 h6
      exact Or.inr ⟨p, t, C, hp, hpt, h3, h4, h5, h6⟩
  · rintro (h | ⟨p, t, C, hp, hpt, h1, h2, h3, h4⟩)
    · exact sufficient_small h
    · exact sufficient_main hb hp hpt h1 h2 h3 h4

end VonNeumann
