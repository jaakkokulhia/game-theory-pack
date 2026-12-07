# The finite war of attrition: the Lean formalisation

This folder is a Lean 4 project with the proofs of the results of the paper *Equilibria of the
Finite War of Attrition*: every numbered result except Remark 6, which explains an observation, in
part heuristically. The declarations are in `KuhnLean/War/` (namespace `War.<File>`). The paper
marks every verified result with the name of its declaration and lists these results, with their
declarations, before its references. The numbers in this file are those of the paper, which numbers
its results in one sequence.

## The game

Two players choose times in `X = {0, …, x}` at which they quit. The time `t` against `s` yields
`u(t, s)`, equal to `V − s`, `αV − t` or `−t` as `t > s`, `t = s` or `t < s` (equation (1), `u`),
where `V > 0` is the prize and `0 ≤ α ≤ 1/2` the share of each player at a tie; this is the game
`Γ(V, x, α)` (`SymDefs`). A mixed strategy `q` has the tails `Q_t = Σ_{s ≥ t} q_s` (`Q`), and the
time `t` yields `U_q(t) = Σ_s q_s u(t, s)` against it (`U`). Further `k = ⌊αV⌋` (`k`),
`f = αV − k` (`f`) and `m = x − 1 − k` (`m`; `k` and `m` are natural numbers, and the statements
that use `m` assume `αV < x`); `r_m, …, r_0` are the numbers of the recursion (2),
`r_t = φ(r_{t+1})` (`r`, `φ`), `r̲ = (1 − α)V/((1 − α)V + 1)` (`rlow`), and `pSym` is the
strategy of Theorem 3. In the dynamic game (`SpeModel`) a behaviour strategy (`Beh x`, `IsBeh`)
gives the probability `σ(τ)` of staying at each time `τ < x` at which both players are still in;
`E` is the expected payoff from such a time, `W = E + τ` the value of the continuation net of the
sunk cost, and `induced` the distribution of the quitting time. The stage game `G(w)`
(`SpeStage.stagePay`, `IsStageEq`) has the payoffs `(αV, αV)` if both quit, `(V, 0)` and `(0, V)`
if one stays, and `(w₁, w₂)` if both stay.

The game is defined three times with the same `u`: in `SymDefs` a mixed strategy is a function
`ℕ → ℝ` that vanishes beyond `x` (`IsMixed`, `pay₁`, `pay₂`, `IsEquilibrium`, `IsSymEq`), in
`AllModel` a vector `Fin (x + 1) → ℝ` (`payoff`, `tail`, `IsNash`), and `SpeModel` defines the
dynamic game. `LinkSpe`, `LinkAll` and `LinkLimit` prove that the definitions agree, those of
`r_t` in `SpeRec` and `Limit` included, so that Theorems 8 and 10 and Proposition 5 are stated
with the symmetric equilibrium of Theorem 3.

Section 8 has its own model (`PvModel`). Two bidders have values in `X` (`Fin (x + 1)`),
independent and uniform, and bid in `Y = {0, …, y}` (`Fin (y + 1)`); `S = x + 1`. The higher bid
wins the object, the winner pays the losing bid and the loser its own bid; at a tie both pay the
bid and each wins the object with probability `θ`, `1/2` under rule R and 0 under rule N (`Rule`,
`θ`, `pay`). A pure strategy is a bidding function `β : X → Y`; `U rule β v b` is the expected
payoff, a rational number, of the bid `b` at the value `v` against the rival's function `β`, and
`c β j` and `G β j` count the rival's values that bid `j` and at least `j`. In a pure equilibrium
(`IsPureEq`; `IsSymEq` if the functions coincide) every value's bid is a best bid (`IsBestBid`).
The blocks `B_0, …, B_r` of a symmetric one are described in `PvBlocks`, where `bid`, `n`, `NN`,
`GG`, `g` and `r` are the paper's `b_i`, `n_i`, `N_i`, `G_i`, `g_i` and `r`.

## The results

The paper numbers its theorems, lemmas, corollaries, propositions and remarks in one sequence.
Of its 15 numbered results, 14 are marked with a declaration; Remark 6, which explains an
observation of Umbhauer on the parity of `V`, in part heuristically, is not. In Sections 5 to 7
the prize `V` and the tie share `α` are real numbers, mixed strategies are probability vectors
with real entries, and an equilibrium is a pair of strategies each of which is a best reply to
the other against every mixed strategy. A subgame-perfect equilibrium (`War.SpeModel.IsSPE`) is
a profile of behaviour strategies in which neither player gains, in the continuation from a time
`τ < x` at which both are still in, by a switch to another behaviour strategy. In Section 8
values and bids are natural numbers and payoffs are rational. Names in the notes are in `War` and
are relative to the file of the declaration where no file is given.

| No. | Label | Declaration | Verified for, and notes |
|---|---|---|---|
| Lemma 1 | `lem:diff` | `War.SymLemmas.lem_diff` | every real `V` and `α`, every `x`; for every `q : ℕ → ℝ` `War.SymLemmas.U_eq_general` (with `Σ_s q_s` in place of 1) and `War.SymLemmas.U_succ_sub`; in the model of `AllModel` `War.AllModel.lem_diff` |
| Lemma 2 | `lem:stable` | `War.SymLemmas.lem_stable` | `V > 0`, `0 ≤ α ≤ 1/2`, every `x`; the identity for every real `V` and `α` `War.SymLemmas.lem_stable_identity`; the sign and the uniqueness for `V ≥ 0`, `α ≤ 1/2` `War.SymLemmas.lem_stable_neg`, `War.SymLemmas.symEq_unique` |
| Theorem 3 | `thm:sym` | `War.SymThm.thm_sym` | `V > 0`, `0 ≤ α ≤ 1/2`; the hypothesis `x ≥ 1` is not used; (a) `War.SymThm.thm_sym_a`, (b) `War.SymThm.thm_sym_b`; the equilibrium is `War.SymDefs.pSym` (`War.SymThm.isSymEq_iff_eq_pSym`) |
| Corollary 4 | `cor:sym` | `War.SymCor.cor_sym_a` | (a), `V > 0`, `x ≥ 1`; (b) `War.SymCor.cor_sym_b` for `αV ≠ x` and `War.SymCor.cor_sym_b_boundary` for `αV = x`, with `V > 0`, `0 < α ≤ 1/2`, `x ≥ 1`; (c) `War.SymCor.cor_sym_c`, `V > 0`, `0 ≤ α ≤ 1/2`, `1 ≤ αV < x`, and without `1 ≤ αV` `War.SymCor.cor_sym_c_general` |
| Proposition 5 | `prop:limit` | `War.LinkLimit.prop_limit` | `V > 0`, `0 ≤ α ≤ 1/2`, the symmetric equilibria of the games with `x ≥ 1`; the limits as `δ → 0` for every real `α`: `War.Limit.tendsto_hazard_fine`, `War.Limit.tendsto_payoff_fine`; the numbers after it `War.LimitNum.hazard_one`, `War.LimitNum.payoff_one`, `War.LimitNum.hazard_ten`, `War.LimitNum.payoff_ten` |
| Remark 6 | `rem:parity` | not marked | an explanation, in part heuristic; its formulas are checked by the paper's program |
| Lemma 7 | `lem:stage` | `War.SpeMain.lem_stage` | `V > 0`, `α ≤ 1/2`; also the case `w₁ < 0 < w₂`, which the paper leaves to symmetry |
| Theorem 8 | `thm:spe` | `War.LinkSpe.thm_spe_a` | (a), `V > 0`, `0 ≤ α ≤ 1/2`, every `x`; with the definitions of `SpeRec` `War.SpeMain.thm_spe_a`; (b) `War.SpeMain.thm_spe_b`, `V > 1`, `0 ≤ α ≤ 1/2`, `αV ∉ ℤ`, every `x`; (c) `War.SpeMain.thm_spe_c`, `0 < V < 1`, `0 ≤ α ≤ 1/2`, every `x`; the remark after it `War.SpeMain.thm_spe_b_gen`, `War.SpeMain.rem_spe` |
| Proposition 9 | `prop:pure` | `War.AllPure.prop_pure` | `V > 0`, `0 ≤ α ≤ 1/2`, every `x`; in the model of `AllModel`, with the pure strategies `War.AllModel.pureStrat` |
| Theorem 10 | `thm:all` | `War.LinkAll.thm_all` | `V > 1`, `0 ≤ α ≤ 1/2`, `αV ∉ ℤ`, every `x`; the condition `αV < x` of the last sentence `War.AllNash.concession_exists_iff` (`V > 0`, `α ≤ 1/2`, `x ≥ 1`); in the model of `AllModel` `War.LinkAll.thm_all_fin` and `War.AllNash.thm_all` |
| Lemma 11 | `lem:pv` | `War.PvModel.lem_pv_a` | (a), either rule, all natural `v` and `b`; (b) `War.PvModel.lem_pv_b`, either rule; (c) `War.PvModel.lem_pv_c`, either rule, `x ≥ 1`, without `y ≥ x`; the expression for `U(v, b)` `War.PvModel.U_eq` |
| Lemma 12 | `lem:blocks` | `War.PvBlocks.lem_blocks` | rule R, `1 ≤ x ≤ y`; the blocks, for either rule, `War.PvBlocks.blocks_structure` |
| Theorem 13 | `thm:pv` | `War.PvThm.thm_pv_a` | (a), `1 ≤ x ≤ y`; (b) `War.PvThm.thm_pv_b`, `1 ≤ x ≤ y`; existence `War.PvThm.thm_pv_a_exists`, `War.PvThm.thm_pv_b_exists`; in (b) `x ≥ 25` by the general argument (`War.PvThm.no_symEq_R_large`), `4 ≤ x ≤ 24` by a certificate checked in the kernel (`War.PvTable.no_symEq_R_mid`), `x ≤ 3` by a search in the kernel (`War.PvThm.search2`, `War.PvThm.search3`) |
| Proposition 14 | `prop:concede` | `War.PvConcede.prop_concede` | either rule, `1 ≤ x ≤ y` |
| Remark 15 | `rem:pvcomp` | `War.PvRemark.counts_R` | rule R, `y = x` for `x = 1, …, 6`; under rule N `War.PvRemark.counts_N`; the conceding bidder for `y ∈ {x, x + 1}`, under rule R and `4 ≤ x ≤ 6` `War.PvRemark.concede_R`, under rule N and `2 ≤ x ≤ 6` `War.PvRemark.concede_N`; by evaluation in the kernel |

Evaluation in the kernel (`decide +kernel`) is used only in Section 8, for Theorem 13 with
`x ≤ 24` and for Remark 15; `native_decide` is not used. Of the tables and the figure only the
bounds of Table 3 that the proof of Theorem 13 uses are verified.

### The symmetric equilibrium: Lemmas 1 and 2, Theorem 3, Corollary 4 and Proposition 5

- `SymLemmas.lem_diff` (Lemma 1): both formulas; `U_zero` gives `U_q(0) = αVq_0`.
  `SymLemmas.lem_stable` (Lemma 2): the identity for `zᵀAz` (`SymDefs.bil`), `zᵀAz < 0` for every
  `z ≠ 0` with `Σ_t z_t = 0`, and at most one symmetric equilibrium.
- `SymThm.thm_sym` (Theorem 3): exactly one symmetric equilibrium, and all of (a) and (b), the
  best reply `m + 1` when `f = 0` and `k ≥ 1` and the strictly worse replies included. Existence
  is proved by checking the best replies of `pSym` (`isSymEq_pSym`), without an existence theorem
  for equilibria. The remarks after the theorem are `r_eq_stay` (`Q_{t+1} = r_t Q_t` with
  `Q_t > 0` for `t ≤ m`) and `support_all`.
- `SymCor.cor_sym_a` (Corollary 4(a), `α = 0`): `p_t = V^t/(1 + V)^{t+1}` and, with `Q_t > 0`,
  `p_t = Q_t/(1 + V)` for `t < x`, `p_x = (V/(1 + V))^x`, and the payoff 0. `cor_sym_b` and
  `cor_sym_b_boundary` give (b); `cor_sym_b_counterexample` (`V = 2`, `α = 1/2`, `x = 1`) and
  `cor_sym_b_false` show that the exception `αV = x` is needed. `cor_sym_c` states (c) as
  `p_t = 0` for `x − k ≤ t ≤ x − 1` and `Q_{x−k} = p_x > 0`.
- `LinkLimit.prop_limit` (Proposition 5), with `h = 2/(V + 1 + √((V + 1)² − 4αV))` (`Limit.h`):
  as `x → ∞`, `1 − r_t → h` and `p_t/Q_t → h` for every fixed `t`, and the payoff tends to
  `αVh`; for every `v > 0`, with `V = v/δ`, `h/δ → 1/v` and `δαVh → 0` as `δ → 0⁺`. `LimitNum`
  gives the numbers after the proposition to within `0.00005`, `h < 1/V` (`h_lt_inv`) and
  `αVh > 0` for `α > 0` (`payoff_pos`).

### The dynamic game: Lemma 7 and Theorem 8

- `SpeModel.isSPE_iff`, the one-shot deviation principle: a profile is subgame-perfect if and
  only if at every `τ < x` the stage profile is an equilibrium of `G(w)` with
  `wᵢ = Wᵢ(τ + 1) − 1`. `SpeNormal.E_zero_eq_normalForm`: the payoff from time 0 is
  `Σ_t Σ_s p_t q_s u(t, s)` for the induced distributions `p` and `q` of the quitting times.
- `SpeMain.lem_stage` (Lemma 7): (i), (ii) and its mirror case, and (iii), where the set of
  equilibria (`SpeStage.stageEqSet`) consists of the three profiles and has 3 elements, the mixed
  probabilities `SpeStage.mixStay` lie in `(0, 1)`, and the payoffs are `αV(1 − σ_j)`.
- `LinkSpe.thm_spe_a` (Theorem 8(a)): there is exactly one symmetric subgame-perfect equilibrium;
  it stays with probability `r_τ` at `τ ≤ m` when `αV < x` and with probability 1 otherwise; it
  induces `pSym`, the only symmetric equilibrium of `Γ(V, x, α)`; its value from time 0 is the
  payoff of `(pSym, pSym)`; and the continuation from `τ ≤ m` has the value `αV(1 − r_τ)`.
- `SpeMain.thm_spe_b` (Theorem 8(b)): the subgame-perfect equilibria are the symmetric one
  (`SpeSym.sigmaStar`) and, when `αV < x`, the profiles `(stayer τ₀, quitter τ₀)` and
  `(quitter τ₀, stayer τ₀)` of `SpeAsym` for `τ₀ ≤ m`, `1 + 2 max(0, x − k)` in all, and
  `quitter τ₀` quits at time 0. `SpeMain.thm_spe_c` (Theorem 8(c)): there are `3^x` of them.
- The remark after Theorem 8: `SpeMain.thm_spe_b_gen` gives (b) for `V > 1` whenever
  `αV ∉ {1, …, x}`, so also for `αV = 0` and for an integer `αV > x`. `SpeMain.rem_spe`: for
  `V > 1` the number of (b) holds exactly then, and there are infinitely many subgame-perfect
  equilibria if `αV ∈ {1, …, x}` (`V > 0`) or if `V = 1` and `x ≥ 2`.

### All Nash equilibria: Proposition 9 and Theorem 10

- `AllPure.prop_pure` (Proposition 9): `(t, s)` is an equilibrium if and only if `s = 0`, `t ≥ 1`,
  `t ≥ V` when `t < x` and `αV ≤ x` when `t = x`; or the same with the players exchanged; or
  `t = s = x` and `αV ≥ x`.
- `LinkAll.thm_all` (Theorem 10): `(p, q)` is an equilibrium if and only if `p = q = pSym` or one
  of `(p, q)` and `(q, p)` is a concession pair (`IsConcession`: the first strategy puts
  probability 1 on 0, the second puts none on 0 and satisfies (3), `Deter`), and the equilibrium
  payoffs are those of `(pSym, pSym)`, `(V, 0)` or `(0, V)`. `AllNash.concession_exists_iff`: for
  `x ≥ 1` concession pairs exist if and only if `αV ≤ x`, which gives the condition `αV < x` of
  the last sentence. `AllNash.thm_all_sym` takes Theorem 3 as the hypothesis `hsym`, which
  `LinkAll.hsym` proves.

### Private values on a grid: Lemmas 11 and 12, Theorem 13, Proposition 14 and Remark 15

- `PvModel.lem_pv_a`, `lem_pv_b` and `lem_pv_c` (Lemma 11); by (c) a symmetric pure equilibrium
  is monotone, with `β(0) = 0` and `β(x) = y`. `PvBlocks.blocks_structure`: `B_i` consists of the
  values `N_i, …, N_i + n_i − 1`, `0 = b_0 < ⋯ < b_r = y`, `r ≥ 1` and `y = g_1 + ⋯ + g_r`.
  `PvBlocks.lem_blocks` (Lemma 12): (T1) to (T3) for `i = 1, …, r` and (4), under rule R.
- `PvThm.thm_pv_a` and `thm_pv_b` (Theorem 13): `β` is a symmetric pure equilibrium under rule N
  if and only if `x = y = 1` and `β(v) = v`, and under rule R if and only if `y = x ≤ 3` and `β`
  is `(0, 1)`, `(0, 0, 2)` or `(0, 0, 1, 3)` (`betaR`). In (b), for `x ≤ 3`,
  `PvTable.cap_le_small` bounds `y` by 1, 3 and 4, and `search2` and `search3` search the
  functions with `β(0) = 0` and `β(x) = y`.
- `PvTable.bound_of_cert`: a table that satisfies the local inequalities `CertOK` bounds `y + 1`
  by its entry for the lowest block in every symmetric pure equilibrium under rule R. The kernel
  checks the inequalities for the table `tab` (read by `T`), which a program wrote, for
  `2 ≤ S ≤ 25` (`certOK_tab`), and the bounds it gives (`tab_bound`, `tab_small`).
- `PvConcede.prop_concede` (Proposition 14): the pair `concede1`, `concede2`.
- `PvRemark.counts_R` and `counts_N` (Remark 15): for `y = x = 1, …, 6` there are
  `5, 9, 17, 34, 76, 194` pure equilibria `(β₁, β₂)` with nondecreasing bidding functions
  (`PvAll.MonoEq`) under rule R and `5, 10, 24, 60, 160, 418` under rule N; by `concede_R` and
  `concede_N` one bidder in each bids 0 at every value under rule R, and 0 below `x` and at most 2
  at `x` under rule N. `PvAll.eqPairs` lists each such equilibrium once (`mem_eqPairs`,
  `nodup_eqPairs`), and the kernel counts the list (`card_eq_cntP`, `concede_of_cntP`).

## Differences from the paper

No statement was found false. The following are imprecisions or places where the proof differs.

- The one-shot deviation principle and the reduced normal form of the dynamic game, which the
  paper states without proof, are proved (`SpeModel.isSPE_iff`, `SpeNormal.E_zero_eq_normalForm`).
- Theorem 10 is proved in the normal form, through the last times `a` and `b` of the supports of
  `p` and `q`. For `a = b = x`, induction on the horizon, with the continuation after time 0 as
  the game with the horizon `x − 1`, gives `p = q` (`AllNash.reach_horizon`); it carries the
  equilibrium payoff, which is positive and not an integer, so that no stage game has `w = 0`.
  For `a = b < x` the time `a + 1` is a better reply, and for `a < b` the first player quits at 0.
- In Theorem 13(b), for `x ≤ 3`, the search covers only the functions with `β(0) = 0` and
  `β(x) = y`, to which Lemma 11(c) reduces the paper's search over all functions `X → Y`; for
  `4 ≤ x ≤ 24` the numbers `ȳ(x)` are not computed, and the certificate gives `y ≤ x − 1`.
- Fewer hypotheses than the paper's are needed: Lemma 1 and the identity of Lemma 2 hold for all
  real `V` and `α`, and the rest of Lemma 2 for `V ≥ 0` and `α ≤ 1/2`; Theorem 3 does not use
  `x ≥ 1`, Lemma 7 does not use `α ≥ 0`, and Lemma 11(c) does not use `y ≥ x`; Theorems 8 and 10
  and Proposition 9 hold for every `x`, `x = 0` included; Corollary 4(c) holds for every `αV < x`;
  the limits as `δ → 0` in Proposition 5 hold for every real `α`.
- Not formalised: Remark 6, whose formulas the program of Section 9 checks for `2 ≤ V ≤ 201`;
  Table 2, Figure 1 and the example after Theorem 10; the values `ȳ(x)` of Table 3 beyond the
  bounds above; and the computations of Section 9, among them the comparison with the expression
  of Imhof and the extension of the dynamic programme to `x ≤ 300`.

## What to read

Read first the definitions in [`KuhnLean/War/SymDefs.lean`](KuhnLean/War/SymDefs.lean),
`SpeStage.lean`, `SpeModel.lean`, `AllModel.lean`, `PvModel.lean` and `PvBlocks.lean`; then the
statements of the declarations of the table, with `MonoEq` in `PvAll.lean` for Remark 15.

| File | Contents |
|---|---|
| `SymDefs.lean`, `SymLemmas.lean`, `SymRec.lean`, `SymThm.lean`, `SymCor.lean` | The game with strategies `ℕ → ℝ`; Lemmas 1 and 2; `r̲ ≤ r_t < 1` and the identities of the proof of Theorem 3; Theorem 3 and the remarks after it; Corollary 4 |
| `Limit.lean`, `LinkLimit.lean`, `LimitNum.lean` | Proposition 5 for the recursion and for the equilibrium; the numbers after it |
| `SpeStage.lean`, `SpeModel.lean`, `SpeNormal.lean` | The stage game; the dynamic game and the one-shot deviation principle; the reduced normal form |
| `SpeRec.lean`, `SpeSym.lean`, `SpeAsym.lean`, `SpeSmall.lean`, `SpeRemark.lean` | The recursion again; Theorem 8(a), (b) and (c); the remark after Theorem 8 |
| `SpeMain.lean`, `LinkSpe.lean` | Lemma 7 and Theorem 8 as stated; Theorem 8(a) with the definitions of `SymDefs` |
| `AllModel.lean`, `AllPure.lean`, `AllNash.lean`, `LinkAll.lean` | The game with strategies `Fin (x + 1) → ℝ`; Proposition 9; Theorem 10 in that model and with the definitions of `SymDefs` |
| `PvModel.lean`, `PvBlocks.lean`, `PvConcede.lean` | The model with private values and Lemma 11; the blocks and Lemma 12; Proposition 14 |
| `PvCompute.lean`, `PvTable.lean`, `PvThm.lean` | Payoffs in integers, for evaluation in the kernel; the certificate and the bounds on `y`; Theorem 13 |
| `PvAll.lean`, `PvRemark.lean` | The enumeration of the pure equilibria with nondecreasing bidding functions; Remark 15 |
| `PvAllSmall.lean`, `PvAll5.lean`, `PvAll6R.lean`, `PvAll6N.lean` | The counts, evaluated in the kernel, for `x ≤ 4`, `x = 5`, and `x = 6` under rules R and N |

## Checking the proofs

The proofs are checked with Lean `v4.37.0-rc1` and Mathlib at commit `31ce06ea`, fixed by
`lean-toolchain` and `lake-manifest.json`. Install Lean with
[elan](https://github.com/leanprover/elan), then, in this folder:

```bash
lake exe cache get        # download the compiled Mathlib
lake build                # checks every proof
lake env lean Verify.lean # prints the statements and the axioms used
```

The four enumeration files `KuhnLean/War/PvAllSmall.lean`, `PvAll5.lean`, `PvAll6R.lean` and
`PvAll6N.lean` take about 5 GB of memory each to build. Where memory is short, build them one at a
time before the rest, with `lake build KuhnLean.War.PvAllSmall` and likewise for the other three.

`Verify.lean` prints the statements of the 28 declarations that the paper names, in the order in
which it names them, and the axioms that these and 115 further declarations of these files depend
on. Every line of axioms reads `[propext, Classical.choice, Quot.sound]`, the standard axioms of
Lean and Mathlib, or, for `War.PvThm.search2`, `War.PvThm.search3`, `War.PvTable.certOK_tab` and
`War.PvTable.tab_bound`, `[propext, Classical.choice]`. No line shows `sorryAx`, and no proof uses
`native_decide`.

The library keeps the name `KuhnLean` of the formalisation from which these files are taken; it
holds the 34 files of it that this paper needs.
