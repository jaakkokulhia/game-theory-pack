import KuhnLean.Newman.Family

/-!
# Newman's poker: Theorem 5 (equilibria in pure strategies)

For `b ≥ 2`:

* `thm5a`: the game with `n` cards and the bets `1, …, b` has an equilibrium in pure strategies if
  and only if `n = 2` or `n ≡ 0` or `1 (mod N_b)`;
* `thm5b`: for `n = rN_b` or `rN_b + 1` with `r ≥ 1`, the strategies of `Family.lean` form an
  equilibrium in pure strategies, whose payoff summed over the deals is `n(n-1) V_b`;
* `thm5c`: if `n ≥ 3` and `(b+1)(b+2) ≥ 6n`, there is no equilibrium in pure strategies.

`N_b` is `Nb b`, characterised by `Nb_isLeast`.
-/

namespace Newman

open Finset

variable {n b : ℕ}

lemma cntK_eq_zero {n s : ℕ} {opt : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ k < n, opt k = s → ¬ P k) : cntK n opt s P = 0 := by
  unfold cntK
  exact card_eq_zero.2 (filter_eq_empty_iff.2 fun k hk h' => h k (mem_range.1 hk) h'.1 h'.2)

/-- With two cards: card 1 checks and card 2 bets 1, against folding with card 1 and calling with
card 2. -/
theorem equilibrium_two (hb : 1 ≤ b) :
    IsEquilibrium 2 b (stratK 2 (fun k => if k = 0 then 1 else 0)) (thr 2 (fun _ => 1)) := by
  refine equilibrium_of_reply ⟨fun k hk => ?_, fun k hk o ho => ?_, fun s hs => by omega,
    fun s hs _ => ?_, fun s hs _ => ?_⟩
  · split_ifs <;> omega
  · interval_cases k
    · simp only [gainC, ite_true, one_ne_zero, ite_false]
      split_ifs with h0
      · simp [gC]
      · simp [gC]
    · simp only [gainC, one_ne_zero, ite_false, ite_true]
      split_ifs with h0
      · exact le_rfl
      · simp [gC]
  · rw [cntK_eq_zero (fun k _ _ h => by omega)]; simp
  · rw [cntK_eq_zero (fun k hk _ h => by omega)]; simp

lemma pure_two (hb : 1 ≤ b) : HasPureEquilibrium 2 b :=
  ⟨_, _, pureOf_pure _, thr_pure _, equilibrium_two hb⟩

/-- With at most one card there are no deals. -/
lemma pure_small (hn : n ≤ 1) : HasPureEquilibrium n b := by
  refine pure_of_reply (C := fun _ => 0) (opt := fun _ => 0)
    ⟨fun k hk => Nat.zero_le _, fun k hk o ho => ?_, fun s hs => Nat.zero_le _,
      fun s hs h1 => by omega, fun s hs _ => ?_⟩
  · obtain rfl : k = 0 := by omega
    simp only [gainC, ite_true]
    split_ifs
    · exact le_rfl
    · simp [gC]
  · rw [cntK_eq_zero (fun k _ h0 _ => by have := (mem_Icc.1 hs).1; omega)]; simp

/-- The equilibria of Theorem 5(b) exist. -/
theorem exists_bluff_arrangement (hb : 2 ≤ b) {ν : ℕ} (hν : Nb b ∣ ν) (hν0 : 0 < ν)
    (hn : n = ν ∨ n = ν + 1) :
    ∃ bl : ℕ → ℕ, (∀ k, n - (ν - famM b ν / 2) ≤ k → k < n → bl k ∈ Icc 1 b) ∧
      ∀ s ∈ Icc 1 b,
        ((((Ico (n - (ν - famM b ν / 2)) n).filter (bl · = s)).card : ℕ) : ℚ) = ν * βC b s := by
  obtain ⟨P, hP, hsum⟩ := fam_counts hb hν hν0
  obtain ⟨f, hf1, hf2⟩ := exists_arrangement P (n - (ν - famM b ν / 2)) (Icc 1 b)
  have he : n - (ν - famM b ν / 2) + ∑ s ∈ Icc 1 b, P s = n := by rw [hsum]; omega
  rw [he] at hf1 hf2
  exact ⟨f, fun k h1 h2 => hf1 k (mem_Ico.2 ⟨h1, h2⟩), fun s hs => by rw [hf2 s hs, hP s hs]⟩

lemma pure_family (hb : 2 ≤ b) {ν : ℕ} (hν : Nb b ∣ ν) (hν0 : 0 < ν) (hn : n = ν ∨ n = ν + 1) :
    HasPureEquilibrium n b := by
  obtain ⟨bl, hbl1, hbl2⟩ := exists_bluff_arrangement hb hν hν0 hn
  exact ⟨_, _, pureOf_pure _, thr_pure _, (family_equilibrium hb hν hν0 hn bl hbl1 hbl2).1⟩

/-- Theorem 5(a). -/
theorem thm5a (hb : 2 ≤ b) :
    HasPureEquilibrium n b ↔ n = 2 ∨ n ≡ 0 [MOD Nb b] ∨ n ≡ 1 [MOD Nb b] := by
  constructor
  · intro h
    by_cases hn : n ≤ 2
    · interval_cases n
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    obtain ⟨m, opt, hE⟩ := eqData_of_pure (by omega) h
    have h4 := hE.four_le (by omega)
    rcases full_or_inL hE h4 with hF | hL
    · obtain ⟨ν, ε, rfl, hε, hd, -⟩ := hE.periodic h4 hb hF
      have hν : ν ≡ 0 [MOD Nb b] := Nat.modEq_zero_iff_dvd.2 hd
      interval_cases ε
      · exact Or.inr (Or.inl hν)
      · exact Or.inr (Or.inr (Nat.ModEq.add_right 1 hν))
    · exact (no_eqData_of_inL hE h4 hL hb).elim
  · rintro (rfl | h0 | h1)
    · exact pure_two (by omega)
    · by_cases hn : n ≤ 1
      · exact pure_small hn
      exact pure_family hb (Nat.modEq_zero_iff_dvd.1 h0) (by omega) (Or.inl rfl)
    · by_cases hn : n ≤ 1
      · exact pure_small hn
      have hd : Nb b ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
      exact pure_family hb hd (by omega) (Or.inr (by omega))

/-- Theorem 5(b): for `n = rN_b` or `rN_b + 1`, `r ≥ 1`, and any arrangement `bl` of the bluffs
with `ν β_s` of them betting `s` (`ν = rN_b`), the strategies described form an equilibrium in
pure strategies, and the payoff summed over the deals is `n(n-1) V_b`, `V_b = a = 1 - u_b`. -/
theorem thm5b (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r) (hn : n = r * Nb b ∨ n = r * Nb b + 1)
    (bl : ℕ → ℕ)
    (hbl1 : ∀ k, n - (r * Nb b - famM b (r * Nb b) / 2) ≤ k → k < n → bl k ∈ Icc 1 b)
    (hbl2 : ∀ s ∈ Icc 1 b,
      ((((Ico (n - (r * Nb b - famM b (r * Nb b) / 2)) n).filter (bl · = s)).card : ℕ) : ℚ) =
        (r * Nb b : ℕ) * βC b s) :
    IsPure1 n b (stratK n (famOpt b (r * Nb b) n bl)) ∧
      IsPure2 n b (thr n (lvlC (famM b (r * Nb b)))) ∧
      IsEquilibrium n b (stratK n (famOpt b (r * Nb b) n bl)) (thr n (lvlC (famM b (r * Nb b)))) ∧
      payoff n b (stratK n (famOpt b (r * Nb b) n bl)) (thr n (lvlC (famM b (r * Nb b)))) =
        (n : ℚ) * (n - 1) * aC b := by
  have hν0 : 0 < r * Nb b := Nat.mul_pos (by omega) (Nb_pos b)
  obtain ⟨h1, h2⟩ := family_equilibrium hb (Dvd.intro_left r rfl) hν0 hn bl hbl1 hbl2
  exact ⟨pureOf_pure _, thr_pure _, h1, h2⟩

/-- `(b+1)(b+2) ≤ 2N_b`. -/
lemma Nb_ge (hb : 2 ≤ b) : (b + 1) * (b + 2) ≤ 2 * Nb b := by
  obtain ⟨hmQ, hF, hm0⟩ := famM_spec (dvd_refl (Nb b)) (Nb_pos b)
  set m := famM b (Nb b)
  have d1 : (b + 1) ∣ m := by
    have := hF (b - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rwa [show b - 1 + 2 = b + 1 by omega] at this
  have d2 : (b + 2) ∣ m := hF b (mem_Icc.2 ⟨by omega, le_rfl⟩)
  have hle : (b + 1) * (b + 2) ≤ m :=
    Nat.le_of_dvd hm0 ((coprime_succ' (b + 1)).mul_dvd_of_dvd_of_dvd d1 d2)
  have hm2 : (m : ℚ) ≤ 2 * Nb b := by
    rw [hmQ]
    have := u_le_one b
    have : (0 : ℚ) ≤ Nb b := by positivity
    nlinarith
  have : m ≤ 2 * Nb b := by exact_mod_cast hm2
  omega

/-- Theorem 5(c). -/
theorem thm5c (hb : 2 ≤ b) (hn : 3 ≤ n) (hbn : 6 * n ≤ (b + 1) * (b + 2)) :
    ¬ HasPureEquilibrium n b := by
  intro h
  have hN := Nb_ge hb
  have hlt : n < Nb b := by omega
  rcases (thm5a hb).1 h with h2 | h0 | h1
  · omega
  · unfold Nat.ModEq at h0
    rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at h0; omega
  · unfold Nat.ModEq at h1
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at h1; omega

end Newman
