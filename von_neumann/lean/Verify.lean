import KuhnLean

/-!
# Verification

Prints the statements of the declarations that the paper names and the axioms that the proofs of all
the declarations below depend on. Each line of axioms should read `[propext, Classical.choice,
Quot.sound]`, the standard axioms of Lean and Mathlib, or name only some of them; an unfinished proof
(`sorry`) would show up here as `sorryAx`.

Run with `lake env lean Verify.lean` after `lake build`.
-/

-- The declarations that the paper names, in the order in which it names them

#check @KNGaps.VNFiniteLemmas.lemma1
#print axioms KNGaps.VNFiniteLemmas.lemma1
#check @VonNeumann.theorem1b_rat
#print axioms VonNeumann.theorem1b_rat
#check @VonNeumann.corollary1_rat
#print axioms VonNeumann.corollary1_rat
#check @KNGaps.VNFiniteLine.theorem2_full
#print axioms KNGaps.VNFiniteLine.theorem2_full
#check @VonNeumann.Closed.prop_bound
#print axioms VonNeumann.Closed.prop_bound
#check @KNGaps.VNFiniteLemmas.theorem3_full
#print axioms KNGaps.VNFiniteLemmas.theorem3_full
#check @VonNeumann.Kappa.theorem4a
#print axioms VonNeumann.Kappa.theorem4a
#check @VonNeumann.theorem5_pure
#print axioms VonNeumann.theorem5_pure
#check @KNGaps.VNFiniteWorth1.theorem6
#print axioms KNGaps.VNFiniteWorth1.theorem6
#check @VonNeumann.Closed.closed_formula
#print axioms VonNeumann.Closed.closed_formula
#check @VonNeumann.Closed.cor_kappa
#print axioms VonNeumann.Closed.cor_kappa
#check @VonNeumann.Kappa.prop2_odd
#print axioms VonNeumann.Kappa.prop2_odd
#check @KNGaps.VNFiniteSecond2.theorem8_full
#print axioms KNGaps.VNFiniteSecond2.theorem8_full
#check @KNGaps.VNFiniteLine.theorem9
#print axioms KNGaps.VNFiniteLine.theorem9
#check @VNGeneral.Strip.strip
#print axioms VNGeneral.Strip.strip
#check @VNGeneral.WorthD.worth_c
#print axioms VNGeneral.WorthD.worth_c
#check @KNGaps.VNFiniteLemmas.lemma2
#print axioms KNGaps.VNFiniteLemmas.lemma2
#check @KNGaps.VNFiniteLemmas.lemma3_full
#print axioms KNGaps.VNFiniteLemmas.lemma3_full
#check @KNGaps.VNFiniteLemmas.lemma4
#print axioms KNGaps.VNFiniteLemmas.lemma4
#check @VonNeumann.betGain_gammaC_le
#print axioms VonNeumann.betGain_gammaC_le
#check @KNGaps.VNFiniteLemmas.lemma6
#print axioms KNGaps.VNFiniteLemmas.lemma6
#check @VonNeumann.lattice_sum
#print axioms VonNeumann.lattice_sum
#check @VonNeumann.exists_block_eq_V1
#print axioms VonNeumann.exists_block_eq_V1
#check @VonNeumann.guarantee_block_eq
#print axioms VonNeumann.guarantee_block_eq
#check @KNGaps.VNFiniteLine.lemma10
#print axioms KNGaps.VNFiniteLine.lemma10
#check @KNGaps.VNFiniteLine.lemma11_full
#print axioms KNGaps.VNFiniteLine.lemma11_full
#check @VNGeneral.StripCommon.lemQ_c
#print axioms VNGeneral.StripCommon.lemQ_c
#check @VNGeneral.Laws.comparisons_c
#print axioms VNGeneral.Laws.comparisons_c
#check @VNGeneral.LawsThm.laws_a
#print axioms VNGeneral.LawsThm.laws_a
#check @VNGeneral.LawsCor.cor_equilibrium
#print axioms VNGeneral.LawsCor.cor_equilibrium
#check @VNGeneral.Laws.threshold
#print axioms VNGeneral.Laws.threshold
#check @VNGeneral.Laws.phi
#print axioms VNGeneral.Laws.phi
#check @VNGeneral.Decks.thm_decks
#print axioms VNGeneral.Decks.thm_decks
#check @VNGeneral.SuitsSuff.thm_suits
#print axioms VNGeneral.SuitsSuff.thm_suits
#check @VNGeneral.Windows.cor_windows
#print axioms VNGeneral.Windows.cor_windows
#check @VNGeneral.Suits.isEquilibrium_iff
#print axioms VNGeneral.Suits.isEquilibrium_iff
#check @VNGeneral.DepLem1.lemma1
#print axioms VNGeneral.DepLem1.lemma1
#check @VNGeneral.Shares.prop_shares
#print axioms VNGeneral.Shares.prop_shares
#check @VNGeneral.SharesThree.thm_three
#print axioms VNGeneral.SharesThree.thm_three
#check @VNGeneral.FgmNeg.fgm_c
#print axioms VNGeneral.FgmNeg.fgm_c
#check @VNGeneral.FgmPosEq.thm_fgmpos_b_exists
#print axioms VNGeneral.FgmPosEq.thm_fgmpos_b_exists
#check @VNGeneral.FgmNegReply.fgm_reply
#print axioms VNGeneral.FgmNegReply.fgm_reply
#check @VNGeneral.DepLem7.lemma7_a
#print axioms VNGeneral.DepLem7.lemma7_a
#check @VNGeneral.BetsValueFull.thm_bets_full
#print axioms VNGeneral.BetsValueFull.thm_bets_full
#check @KNGaps.NewmanValue.thm_value
#print axioms KNGaps.NewmanValue.thm_value
#check @KNGaps.NewmanContAny.thm_cont_sets
#print axioms KNGaps.NewmanContAny.thm_cont_sets
#check @KNGaps.NewmanValueLimits.thm_limits_a
#print axioms KNGaps.NewmanValueLimits.thm_limits_a
#check @KNGaps.NewmanValuePeriod.thm_period_value
#print axioms KNGaps.NewmanValuePeriod.thm_period_value
#check @Newman.thm5a
#print axioms Newman.thm5a
#check @KNGaps.NewmanValueLemmas.D_gamC_le
#print axioms KNGaps.NewmanValueLemmas.D_gamC_le
#check @KNGaps.NewmanValueLemmas.D_gamC
#print axioms KNGaps.NewmanValueLemmas.D_gamC
#check @KNGaps.NewmanValueReply.lem_reply
#print axioms KNGaps.NewmanValueReply.lem_reply
#check @KNGaps.NewmanValueReply.lem_full
#print axioms KNGaps.NewmanValueReply.lem_full
#check @KNGaps.NewmanValueReply.lem_reduce
#print axioms KNGaps.NewmanValueReply.lem_reduce
#check @KNGaps.NewmanValueReply.lem_structure
#print axioms KNGaps.NewmanValueReply.lem_structure
#check @KNGaps.NewmanValueReply.lem_cases
#print axioms KNGaps.NewmanValueReply.lem_cases
#check @VNOpen.Family.family
#print axioms VNOpen.Family.family
#check @VNOpen.Main.thm_raise
#print axioms VNOpen.Main.thm_raise
#check @VNOpen.Main.cor_limit
#print axioms VNOpen.Main.cor_limit
#check @VNOpen.Main.cor_pot
#print axioms VNOpen.Main.cor_pot
#check @VNOpen.Main.thm_allopt_first
#print axioms VNOpen.Main.thm_allopt_first
#check @VNGeneral.Raise.thm_raise
#print axioms VNGeneral.Raise.thm_raise
#check @VNGeneral.RaiseCor.cor_raise_a_rat
#print axioms VNGeneral.RaiseCor.cor_raise_a_rat
#check @VNOpen.Sim.thm_avg
#print axioms VNOpen.Sim.thm_avg
#check @VNOpen.Sim.cor_avg_a
#print axioms VNOpen.Sim.cor_avg_a
#check @VNOpen.Sim.thm_see
#print axioms VNOpen.Sim.thm_see
#check @VNOpen.Sim.cor_see
#print axioms VNOpen.Sim.cor_see
#check @VNOpen.Sim.prop_scan
#print axioms VNOpen.Sim.prop_scan
#check @VNOpen.HandGame.transfer
#print axioms VNOpen.HandGame.transfer
#check @VNOpen.Bids.cor_discrete_a
#print axioms VNOpen.Bids.cor_discrete_a
#check @VNOpen.Bids.prop_order
#print axioms VNOpen.Bids.prop_order
#check @VNOpen.BC.prop_bc
#print axioms VNOpen.BC.prop_bc
#check @VNOpen.Main.cor_abc
#print axioms VNOpen.Main.cor_abc
#check @VNOpen.Main.thm_without
#print axioms VNOpen.Main.thm_without
#check @VNOpen.Main.thm_finite
#print axioms VNOpen.Main.thm_finite
#check @VNOpen.Main.cor_residues
#print axioms VNOpen.Main.cor_residues
#check @KNGaps.NewmanThree.thm_three
#print axioms KNGaps.NewmanThree.thm_three
#check @VNOpen.Three.thm_three
#print axioms VNOpen.Three.thm_three
#check @VNOpen.Main.cor_three_a
#print axioms VNOpen.Main.cor_three_a
#check @KNGaps.NewmanValue.isTotalValue_iff
#print axioms KNGaps.NewmanValue.isTotalValue_iff
#check @KNGaps.NewmanValuePeriod.Vval_isValue
#print axioms KNGaps.NewmanValuePeriod.Vval_isValue
#check @Newman.thm1_convex
#print axioms Newman.thm1_convex
#check @Newman.Wn_eq_hinge
#print axioms Newman.Wn_eq_hinge
#check @Newman.best_bet
#print axioms Newman.best_bet
#check @KNGaps.NewmanContNum.V_top
#print axioms KNGaps.NewmanContNum.V_top
#check @KNGaps.NewmanValuePeriod.thm_period_small_value
#print axioms KNGaps.NewmanValuePeriod.thm_period_small_value
#check @KNGaps.NewmanPeriod.Lb_isLeast
#print axioms KNGaps.NewmanPeriod.Lb_isLeast
#check @Newman.thm5b
#print axioms Newman.thm5b
#check @Newman.thm5c
#print axioms Newman.thm5c
#check @Newman.Nb_isLeast
#print axioms Newman.Nb_isLeast
#check @VNOpen.Sim.exists_good_see
#print axioms VNOpen.Sim.exists_good_see
#check @VNOpen.Main.thm_allopt_second
#print axioms VNOpen.Main.thm_allopt_second
#check @VNOpen.Sim.prop_scan_period
#print axioms VNOpen.Sim.prop_scan_period
#check @VNOpen.Main.cor_discrete_b
#print axioms VNOpen.Main.cor_discrete_b
#check @VNOpen.Three.thm_three_diff
#print axioms VNOpen.Three.thm_three_diff
#check @VNOpen.Main.cor_three_b
#print axioms VNOpen.Main.cor_three_b
#check @VNOpen.Main.total_10988
#print axioms VNOpen.Main.total_10988

-- Further declarations of these files

#check @VonNeumann.hasPureEquilibrium_iff
#check @VonNeumann.theorem1b
#check @VonNeumann.theorem1b_irrational
#check @VonNeumann.isGreatest_bestReply
#check @VonNeumann.bestReply_gammaC
#check @VonNeumann.theorem2_upper
#check @VonNeumann.exists_equilibrium
#check @VonNeumann.theorem2
#check @VonNeumann.Un_shift
#check @VonNeumann.isLeast_shift
#check @VonNeumann.kappa_periodic
#check @VonNeumann.corollary1
#check @VonNeumann.isOptimal_iff
#check @VonNeumann.hasOptimalPure_iff
#check @VonNeumann.theorem1a
#check @VonNeumann.theorem1a_rat
#check @VonNeumann.theorem1a_irrational
#check @VonNeumann.theorem1c
#check @VonNeumann.theorem1c_small
#check @VonNeumann.theorem1c_rat
#check @VonNeumann.corollary1_gen
#print axioms VonNeumann.hasPureEquilibrium_iff
#print axioms VonNeumann.theorem1b
#print axioms VonNeumann.theorem1b_irrational
#print axioms VonNeumann.isGreatest_bestReply
#print axioms VonNeumann.bestReply_gammaC
#print axioms VonNeumann.theorem2_upper
#print axioms VonNeumann.exists_equilibrium
#print axioms VonNeumann.theorem2
#print axioms VonNeumann.Un_shift
#print axioms VonNeumann.isLeast_shift
#print axioms VonNeumann.kappa_periodic
#print axioms VonNeumann.corollary1
#print axioms VonNeumann.isOptimal_iff
#print axioms VonNeumann.hasOptimalPure_iff
#print axioms VonNeumann.theorem1a
#print axioms VonNeumann.theorem1a_rat
#print axioms VonNeumann.theorem1a_irrational
#print axioms VonNeumann.theorem1c
#print axioms VonNeumann.theorem1c_small
#print axioms VonNeumann.theorem1c_rat
#print axioms VonNeumann.corollary1_gen
#check @Newman.exists_bluff_arrangement
#check @Newman.Nb_dvd_iff
#check @Newman.fam_calls
#check @Newman.fam_value_cards
#check @Newman.fam_block
#check @Newman.fam_bluff_cards
#check @Newman.equilibrium_two
#check @Newman.feasible_false
#print axioms Newman.exists_bluff_arrangement
#print axioms Newman.Nb_dvd_iff
#print axioms Newman.fam_calls
#print axioms Newman.fam_value_cards
#print axioms Newman.fam_block
#print axioms Newman.fam_bluff_cards
#print axioms Newman.equilibrium_two
#print axioms Newman.feasible_false
#check @VonNeumann.theorem3_min
#check @VonNeumann.theorem3_slopes
#check @VonNeumann.theorem3
#check @VonNeumann.theorem3_small
#check @VonNeumann.theorem3_periodic
#print axioms VonNeumann.theorem3_min
#print axioms VonNeumann.theorem3_slopes
#print axioms VonNeumann.theorem3
#print axioms VonNeumann.theorem3_small
#print axioms VonNeumann.theorem3_periodic
#check @Newman.BR_gamM
#check @Newman.exists_le_BR
#check @Newman.thm1
#check @Newman.isLeast_brValues_iff
#check @Newman.thm3a_upper
#check @Newman.thm3a_upper_least
#check @Newman.thm3b
#check @Newman.aC_lt
#check @Newman.value_lt_seventh
#print axioms Newman.BR_gamM
#print axioms Newman.exists_le_BR
#print axioms Newman.thm1
#print axioms Newman.isLeast_brValues_iff
#print axioms Newman.thm3a_upper
#print axioms Newman.thm3a_upper_least
#print axioms Newman.thm3b
#print axioms Newman.aC_lt
#print axioms Newman.value_lt_seventh
#print axioms VonNeumann.isLeast_pureValues_iff
#print axioms VonNeumann.worth2_mono
#print axioms VonNeumann.worth2_shift_eq
#print axioms VonNeumann.worth2_shift_eq_note
#print axioms VonNeumann.mu2_le
#print axioms VonNeumann.theorem8
#print axioms VonNeumann.worth2_periodic
#print axioms VonNeumann.worth2_symm
#print axioms VonNeumann.worth2_mod
#print axioms VonNeumann.worth2_symm_note
#print axioms VonNeumann.Kappa.isLeast_dsq
#print axioms VonNeumann.Kappa.isLeast_Un_iff_line
#print axioms VonNeumann.Kappa.minU_eq_kappa
#print axioms VonNeumann.Kappa.dsq_Pn_ge
#print axioms VonNeumann.Kappa.theorem4b
#print axioms VonNeumann.Kappa.kappa_le
#print axioms VonNeumann.Kappa.theorem4c
#print axioms VonNeumann.Kappa.classify_max
#print axioms VonNeumann.Kappa.isLeast_Mn
#print axioms VonNeumann.Kappa.kappa_eq_Mn
#print axioms VonNeumann.Kappa.prop2_even
#print axioms VonNeumann.Closed.valueSum_eq_kappa
#print axioms VonNeumann.Closed.kappa_le
#print axioms VonNeumann.Closed.closed_candidates
#print axioms VonNeumann.Closed.valueSum_closed
#print axioms VonNeumann.Closed.cor_kappa_bound
#print axioms VonNeumann.Closed.cor_kappa_bound_L
#print axioms VonNeumann.Closed.cor_kappa_even_eq
#print axioms VonNeumann.Closed.cor_kappa_odd_eq
#print axioms VonNeumann.KappaBridge.hT_eq
#print axioms VonNeumann.KappaBridge.vP_eq
#print axioms VonNeumann.KappaBridge.closedSet_eq
#print axioms VonNeumann.KappaBridge.kappa_eq_kappaB
#print axioms VonNeumann.exists_callTop_le
#print axioms VonNeumann.isLeast_guarantee
#print axioms VonNeumann.isGreatest_V1
#print axioms VonNeumann.payoff_block_callTop
#print axioms VonNeumann.guarantee_block_of_nonneg
#print axioms VonNeumann.guarantee_block_of_nonpos
#print axioms VonNeumann.theorem6_blocks
#print axioms VonNeumann.theorem6_lower
#print axioms VonNeumann.theorem6_eq
#print axioms VonNeumann.Un_le_mainTerm
#print axioms VonNeumann.theorem6_worth
#print axioms VonNeumann.FirstPure.guarantee_eq_of_sigma_le
#print axioms VonNeumann.FirstPure.nStar_small
#print axioms VonNeumann.FirstPure.nStar_even_formula
#print axioms VonNeumann.FirstPure.nStar_odd_formula
#print axioms VonNeumann.FirstPure.int_bound_sigma_nonneg
#print axioms VonNeumann.FirstPure.lambdaN_le_bestTwoBlock
#print axioms VonNeumann.FirstPure.exists_guarantee_eq_lambdaN
#print axioms VonNeumann.FirstPure.lambdaN_lt_bestTwoBlock_pred
#print axioms VonNeumann.FirstPure.theorem9a_arith
#print axioms VonNeumann.FirstPure.theorem9a
#print axioms VonNeumann.FirstPure.theorem9b
#print axioms VonNeumann.FirstPure.theorem9c
#print axioms VonNeumann.FirstBridge.V1_eq_bestTwoBlock
#print axioms VonNeumann.FirstBridge.firstPureBridge
#print axioms VonNeumann.FirstBridge.theorem9a
#check @VonNeumann.FirstBridge.theorem9a
#print axioms VNGeneral.Laws.comparisons_a
#print axioms VNGeneral.Laws.comparisons_b
#print axioms VNGeneral.LawsThm.laws_b
#print axioms VNGeneral.LawsThm.laws_c
#print axioms VNGeneral.LawsThm.laws_d
#print axioms VNGeneral.LawsCor.U_eq_Ucor
#print axioms VNGeneral.LawsCor.cor_minimiser_iff
#print axioms VNGeneral.LawsCor.cor_vonNeumann
#print axioms VNGeneral.LawsCor.cor_vonNeumann_value
#print axioms VNGeneral.Decks.U_ones_eq_Un
#print axioms VNGeneral.Suits.necessity
#print axioms VNGeneral.Suits.part_c
#print axioms VNGeneral.Suits.counterexample
#print axioms VNGeneral.SuitsSuff.suff_i
#print axioms VNGeneral.SuitsSuff.suff_ii
#print axioms VNGeneral.SuitsSuff.condII_iff_rat
#print axioms VNGeneral.Windows.cor_windows_range
#print axioms VNGeneral.Windows.periodicity
#print axioms VNGeneral.Strip.strip_strategies
#print axioms VNGeneral.WorthAB.worth_a
#print axioms VNGeneral.WorthAB.worth_b
#print axioms VNGeneral.WorthC.worth_c_rat
#print axioms VNGeneral.WorthD.worth_d_density
#print axioms VNGeneral.WorthD.worth_d_infinite
#print axioms VNGeneral.WorthE.worth_e
#print axioms VNGeneral.BadlyApprox.boundedPQ_badlyApprox
#print axioms VNGeneral.BadlyApprox.worth_e_pq_uncond
#print axioms VNGeneral.BetsCommon.sixth_sub_Ksum
#print axioms VNGeneral.BetsCommon.Ksum_lt_sixth
#print axioms VNGeneral.BetsCommon.KofList_lt_ins
#print axioms VNGeneral.BetsCommon.KofList_tendsto
#print axioms VNGeneral.BetsA.thm_bets_a_uncond
#print axioms VNGeneral.BetsA.thm_bets_a_value_uncond
#print axioms VNGeneral.BetsB.thm_bets_b
#print axioms VNGeneral.BetsBPure.thm_bets_b_value
#print axioms VNGeneral.BetsBPure.thm_bets_b_equal_value
#print axioms VNGeneral.BetsDeck.deck_value
#print axioms VNGeneral.BetsDeck.deck_pure_multiple
#print axioms VNGeneral.BetsDeckExamples.table_rows
#print axioms VNGeneral.BetsDeckExamples.deck_b12
#print axioms VNGeneral.Shares.shares_two
#print axioms VNGeneral.Shares.three_best_bet
#print axioms VNGeneral.SharesThree.b_one
#print axioms VNGeneral.SharesThree.best_bet
#print axioms VNGeneral.FgmNegCubic.fgm_a
#print axioms VNGeneral.FgmNegZeta.fgm_b
#print axioms VNGeneral.FgmNegD.fgm_d_lowest
#print axioms VNGeneral.FgmNegD.fgm_d_near_zero
#print axioms VNGeneral.FgmNegSample.fgm_sample
#print axioms VNGeneral.FgmPosFlat.lem_fgm_flat_a
#print axioms VNGeneral.FgmPosFlat.lem_fgm_flat_b
#print axioms VNGeneral.FgmPosExist.thm_fgmpos_a_uncond
#print axioms VNGeneral.FgmPos.thm_fgmpos_b_unique
#print axioms VNGeneral.FgmPos.thm_fgmpos_c
#print axioms VNGeneral.FgmPos.thm_fgmpos_e
#print axioms VNGeneral.Raise.total_eq
#print axioms VNGeneral.Raise.ffg_claims
#print axioms VNGeneral.RaiseCor.cor_raise_b
#print axioms VNGeneral.RaiseCor.cor_raise_b_converse
#print axioms VNGeneral.RaiseCor.example_2_6_sizes
#print axioms VNGeneral.RaiseCor.example_1_2_sizes
#print axioms KNGaps.NewmanContNum.invU_top_eq
#print axioms KNGaps.NewmanContNum.V_top_bounds
#print axioms KNGaps.NewmanContEq.first_guarantee
#print axioms KNGaps.NewmanContEq.second_guarantee
#print axioms KNGaps.NewmanContEq.thm_cont
#print axioms KNGaps.NewmanContMain.numbers
#print axioms KNGaps.NewmanContMain.strategies
#print axioms KNGaps.NewmanContMain.V_list
#print axioms KNGaps.NewmanContMain.V_strictMono
#print axioms KNGaps.NewmanContMain.tendsto_V
#print axioms KNGaps.NewmanContMain.Ksum_eq
#print axioms KNGaps.NewmanContMain.vonNeumann_crosscheck
#print axioms KNGaps.NewmanPeriod.Wn_shift
#print axioms KNGaps.NewmanPeriod.thm_period_general
#print axioms KNGaps.NewmanPeriodCheck.thm_period_small
#print axioms KNGaps.NewmanLimits.thm3a_lower
#print axioms KNGaps.NewmanLimits.thm3a
#print axioms KNGaps.NewmanLimitsC.VInf_eq
#print axioms KNGaps.NewmanLimitsC.thm3c_upper
#print axioms KNGaps.NewmanLimitsC.thm3c_lower
#print axioms KNGaps.NewmanThree.root_unique
#print axioms KNGaps.NewmanThree.equilibrium
#print axioms KNGaps.NewmanThree.value
#print axioms KNGaps.NewmanValue.guarantee
#print axioms KNGaps.NewmanValue.optimal2_iff
#print axioms KNGaps.NewmanValuePeriod.eq_Vval
#print axioms KNGaps.NewmanValuePeriod.aC_eq_cont
#print axioms KNGaps.NewmanValueLemmas.isGreatest_payoff
#print axioms KNGaps.NewmanValueLemmas.gamC_pure
#print axioms KNGaps.NewmanValueLimits.limits_a_certificate
#print axioms KNGaps.NewmanValueLimits.thm_limits_b
#print axioms KNGaps.NewmanValueLimits.Vval_eq_VnInf
#print axioms KNGaps.NewmanValueLimits.VnInf_isValueU
#print axioms KNGaps.NewmanValueLimits.thm_limits_c
#print axioms KNGaps.NewmanValueLimits.tendsto_VnInf
#print axioms KNGaps.NewmanValueLimits.VInf_eq_cont
#print axioms KNGaps.NewmanValueLimits.VInf_bounds
#print axioms KNGaps.NewmanValueReply.reply_iff
#print axioms KNGaps.NewmanValueReply.eqData_iff
#print axioms KNGaps.NewmanValueReply.EqData_card_le
#print axioms KNGaps.NewmanValueReply.thm_pure_b_value
#print axioms KNGaps.VNFiniteWorth1.worthFormula_symm
#print axioms KNGaps.VNFiniteWorth1.worth1_eq
#print axioms KNGaps.VNFiniteWorth1.worth1_symm
#print axioms KNGaps.VNFiniteWorth1.worth1_symm_eq
#print axioms KNGaps.VNFiniteSecond2.worth2_closed
#print axioms KNGaps.VNFiniteSecond2.mu2_whole
#print axioms KNGaps.VNFiniteSecond2.mu2_add_M_mod
#print axioms KNGaps.VNFiniteSecond2.worth2_eq_iff
#print axioms KNGaps.VNFiniteLemmas.theorem3_mod
#print axioms KNGaps.VNFiniteLine.kappa_zero_one
#print axioms KNGaps.VNFiniteLine.theorem2_kappa
#print axioms KNGaps.VNFiniteLine.theorem9b_V1
#print axioms KNGaps.VNFiniteLine.theorem9c_whole
#print axioms KNGaps.VNFiniteLine.theorem9c_rat
#print axioms KNGaps.NewmanContAny.thm_cont_any
#print axioms KNGaps.NewmanContAny.thm_cont_any'
#print axioms KNGaps.NewmanContAny.sets_cover
#print axioms KNGaps.NewmanContAny.bluff_ae
#print axioms KNGaps.NewmanContAny.bStar_conditions
#print axioms KNGaps.NewmanContAny.thm_cont_mixed
#print axioms VNGeneral.DepLem1.lemma1_a
#print axioms VNGeneral.DepLem1.lemma1_b
#print axioms VNGeneral.DepLem1.lemma1_c
#print axioms VNGeneral.DepLem1.lemma1_d
#print axioms VNGeneral.DepLem1.lemma1_a_cond
#print axioms VNGeneral.DepLem1.lemma1_b_cond
#print axioms VNGeneral.DepLem1.lemma1_a_condExp
#print axioms VNGeneral.DepLem1.lemma1_b_condExp
#print axioms VNGeneral.DepLem1.lemma1_c_marginal
#print axioms VNGeneral.DepLem1.lawX_fX_pos
#print axioms VNGeneral.DepLem1.lawY_fY_pos
#print axioms VNGeneral.DepLem1.W_eq_sharesGame_W
#print axioms VNGeneral.DepLem1.W0_eq_sharesGame_W0
#print axioms VNGeneral.DepLem1.isEquilibrium_iff_sharesGame
#print axioms VNGeneral.DepLem7.lemma7_b
#print axioms VNGeneral.DepLem7.lemma7_a_Ioo
#print axioms VNGeneral.DepLem7.lemma7_a_Ico
#print axioms VNGeneral.DepLem7.lemma7_a_Ioc
#print axioms VNGeneral.DepLem7.lemma7_a_Icc
#print axioms VNGeneral.DepLem7.lemma7_b_Ioo
#print axioms VNGeneral.DepLem7.lemma7_b_Ico
#print axioms VNGeneral.DepLem7.lemma7_b_Ioc
#print axioms VNGeneral.DepLem7.lemma7_b_Icc
#print axioms VNGeneral.DepLem1Fgm.isJointDensity_h
#print axioms VNGeneral.DepLem1Fgm.Delta_h
#print axioms VNGeneral.DepLem1Fgm.zeta_h
#print axioms VNGeneral.DepLem1Fgm.W_h
#print axioms VNGeneral.DepLem1Fgm.W0_h
#print axioms VNGeneral.DepLem1Fgm.isEquilibrium_h_iff
#print axioms VNGeneral.DepLem1Fgm.lawX_h
#print axioms VNGeneral.DepLem1Fgm.lawY_h
#print axioms VNGeneral.DepLem1Fgm.fgm_lemma1_d
#print axioms VNGeneral.BetsValueHinge.Udeck_eq
#print axioms VNGeneral.BetsValueHinge.slopes_of_min
#print axioms VNGeneral.BetsValue.guarantee
#print axioms VNGeneral.BetsValue.deck_value_uncond
#print axioms VNGeneral.BetsValueFull.exists_wholeAt
#print axioms VNGeneral.BetsValueFull.exists_least_wholeAt
#print axioms VNGeneral.BetsValueFull.ties_of_atomless
#print axioms VNOpen.HandGame.isEqW_iff
#print axioms VNOpen.HandGame.isEqW_pure_iff
#print axioms VNOpen.HandGame.isEqC_of_pointwise
#print axioms VNOpen.HandGame.IsEqC.ae1
#print axioms VNOpen.HandGame.IsEqC.ae2
#print axioms VNOpen.Main.raise
#print axioms VNOpen.Main.thm_allopt_first_given
#print axioms VNOpen.Main.thm_allopt_second_given
#print axioms VNOpen.Main.optimal_first_iff
#print axioms VNOpen.Main.optimal_second_iff
#print axioms VNOpen.Main.finite
#print axioms VNOpen.Main.decks
#print axioms VNOpen.Main.decks_succ
#print axioms VNOpen.Main.decks_totals
#print axioms VNOpen.Main.three
#print axioms VNOpen.Main.cor_three_a_unif
#print axioms VNOpen.Main.example_two
#print axioms VNOpen.Family.good2_iff_isEqC
#print axioms VNOpen.Family.good1_iff_isEqC
#print axioms VNOpen.Family.isEqC_of_ae
#print axioms VNOpen.Family.cond_of_isEqC
#print axioms VNOpen.Family.isEqC_of_cond
#print axioms VNOpen.Family.isEqC_iff_cond
#print axioms VNOpen.Family.cond_footnote
#print axioms VNOpen.Family.isEqC_footnote
#print axioms VNOpen.Family.good_iff_isEqC
#print axioms VNOpen.Family.good_footnote
#print axioms VNOpen.Family.payC_of_cond
#print axioms VNOpen.Family.equilibrium_value
#print axioms VNOpen.Family.isValue
#print axioms VNOpen.Family.good_iff_value
#print axioms VNOpen.Family.good1_iff
#print axioms VNOpen.Raise.gain_formulas
#print axioms VNOpen.Raise.weight_formulas
#print axioms VNOpen.Raise.thm_raise_of
#print axioms VNOpen.RaiseCor.val_cf
#print axioms VNOpen.RaiseCor.value_limit
#print axioms VNOpen.RaiseCor.elements_limit
#print axioms VNOpen.RaiseCor.diff_limit
#print axioms VNOpen.RaiseCor.order_limit
#print axioms VNOpen.RaiseCor.cor_limit
#print axioms VNOpen.RaiseCor.elements_pot
#print axioms VNOpen.RaiseCor.value_pot
#print axioms VNOpen.RaiseCor.tendsto_potG
#print axioms VNOpen.RaiseCor.limit_pot
#print axioms VNOpen.RaiseCor.approx_pot
#print axioms VNOpen.RaiseCor.order_pot
#print axioms VNOpen.RaiseCor.cor_pot
#print axioms VNOpen.RaiseCor.numbers_limit_one
#print axioms VNOpen.RaiseCor.numbers_limit_two
#print axioms VNOpen.RaiseCor.numbers_pot
#print axioms VNOpen.RaiseCor.approx_limit_one
#print axioms VNOpen.RaiseCor.approx_limit_two
#print axioms VNOpen.RaiseCor.observed_factor
#print axioms VNOpen.RaiseCor.pot_one_raise
#print axioms VNOpen.RaiseCor.rate_limit
#print axioms VNOpen.RaiseCor.fixed_points
#print axioms VNOpen.Raise.AllOptAux.table
#print axioms VNOpen.Raise.AllOptAux.Explicit.conds
#print axioms VNOpen.Raise.AllOptAux.best_of_allowed
#print axioms VNOpen.Raise.AllOptAux.allowed_of_best
#print axioms VNOpen.Raise.AllOptAux.conds_of_best
#print axioms VNOpen.Raise.optimal2_iff
#print axioms VNOpen.Raise.optimal1_iff
#print axioms VNOpen.Raise.guarantee2_iff_isEqC
#print axioms VNOpen.Raise.guarantee1_iff_isEqC
#print axioms VNOpen.Raise.optCond_strat1C
#print axioms VNOpen.Raise.optCond_strat2C
#print axioms VNOpen.Raise.optimal2_iff_given
#print axioms VNOpen.Raise.optimal1_iff_given
#print axioms VNOpen.Sim.S_γ_high
#print axioms VNOpen.Sim.S_γ_see
#print axioms VNOpen.Sim.S_γ_pass
#print axioms VNOpen.Sim.gain_eq
#print axioms VNOpen.Sim.isGood_iff_isEqW
#print axioms VNOpen.Sim.isGood_iff
#print axioms VNOpen.Sim.AvgAux.isLargestLoss_formula
#print axioms VNOpen.Sim.isMixed_averaged
#print axioms VNOpen.Sim.isLargestLoss_averaged_iff
#print axioms VNOpen.Sim.avgLoss_nonneg
#print axioms VNOpen.Sim.isGood_averaged_iff
#print axioms VNOpen.Sim.cor_avg_b
#print axioms VNOpen.Sim.avgMinLoss_eq
#print axioms VNOpen.Sim.cor_avg_c
#print axioms VNOpen.Sim.cor_avg_c_rat
#print axioms VNOpen.Sim.avgPhi_max
#print axioms VNOpen.Sim.avgMinLoss_bounds
#print axioms VNOpen.Sim.frequently_avgFrac
#print axioms VNOpen.Sim.cor_avg_c_irr_eps
#print axioms VNOpen.Sim.cor_avg_c_irr
#print axioms VNOpen.Sim.le_seeX_iff
#print axioms VNOpen.Sim.SeeAux.isGood_iff_noSee
#print axioms VNOpen.Sim.exists_lowest_sure
#print axioms VNOpen.Sim.SeeAux.high_of_le
#print axioms VNOpen.Sim.SeeAux.step_sure
#print axioms VNOpen.Sim.catalogue_hands
#print axioms VNOpen.Sim.exists_derived_iff
#print axioms VNOpen.Sim.good_see
#print axioms VNOpen.Sim.good_see_iff
#print axioms VNOpen.Sim.exists_catalogue
#print axioms VNOpen.Sim.isMixed_catalogue
#print axioms VNOpen.Sim.isGood_catalogue_iff
#print axioms VNOpen.Sim.isGood_iff_catalogue
#print axioms VNOpen.Sim.cor_see_cases
#print axioms VNOpen.Sim.ScanAux.cert_bound
#print axioms VNOpen.Sim.ScanAux.Cert.Ok.bound
#print axioms VNOpen.Sim.ScanAux.Cert.Ok.isGood
#print axioms VNOpen.Sim.ScanAux.Cert.Ok.sum_see_le
#print axioms VNOpen.Sim.ScanAux.Cls.sound
#print axioms VNOpen.Sim.ScanAux.row_sound
#print axioms VNOpen.Sim.ScanAux.scan_table
#print axioms VNOpen.Sim.largestSee_eq
#print axioms VNOpen.Sim.ScanAux.farkas
#print axioms VNOpen.Sim.ScanAux.strict_complementarity
#print axioms VNOpen.TransferAux.gain1_step
#print axioms VNOpen.TransferAux.gain1_mid
#print axioms VNOpen.TransferAux.gain2_mid
#print axioms VNOpen.TransferAux.integral_gain1_step
#print axioms VNOpen.TransferAux.best_sample
#print axioms VNOpen.TransferAux.payW_sample
#print axioms VNOpen.TransferAux.exists_step_equilibrium
#print axioms VNOpen.Bids.isGood_iff_isEqC
#print axioms VNOpen.Bids.value_eq_zero
#print axioms VNOpen.Bids.isGoodW_iff_isEqW
#print axioms VNOpen.Bids.good_thr
#print axioms VNOpen.Bids.exists_good
#print axioms VNOpen.Bids.thr_unique
#print axioms VNOpen.Bids.good_unique
#print axioms VNOpen.Bids.isGood_iff
#print axioms VNOpen.Bids.total_of_good
#print axioms VNOpen.Bids.thr_rational
#print axioms VNOpen.Bids.exists_denominator_thr
#print axioms VNOpen.Bids.good_strategy
#print axioms VNOpen.Bids.sum_θ_eq
#print axioms VNOpen.Bids.aθ_eq
#print axioms VNOpen.Bids.cor_discrete_a_of_transfer
#print axioms VNOpen.Bids.cor_discrete_a_rational
#print axioms VNOpen.Bids.thr_two
#print axioms VNOpen.Bids.table_ab
#print axioms VNOpen.Bids.example_321
#print axioms VNOpen.BC.isEqC
#print axioms VNOpen.BC.payC_eq_B
#print axioms VNOpen.BC.volume_bluffs
#print axioms VNOpen.BC.cor_abc
#print axioms VNOpen.BC.total_10988
#print axioms VNOpen.BC.bets_one_three
#print axioms VNOpen.BC.bets_half_two
#print axioms VNOpen.BC.pot_one_five
#print axioms VNOpen.BC.not_isEqC
#print axioms VNOpen.BC.pot_fails
#print axioms VNOpen.BC.decks
#print axioms VNOpen.BC.decks_succ
#print axioms VNOpen.BC.decks_totals
#print axioms VNOpen.Raise.finite_formulas
#print axioms VNOpen.Raise.finite_repl
#print axioms VNOpen.Raise.finite_total
#print axioms VNOpen.Raise.finite_repl_total
#print axioms VNOpen.Raise.finite_deck
#print axioms VNOpen.Raise.finite_deck_total
#print axioms VNOpen.Raise.finite_deck_example
#print axioms VNOpen.Raise.ResAux.Shift.cond_iff
#print axioms VNOpen.Raise.ResAux.Shift.order
#print axioms VNOpen.Raise.thm_without
#print axioms VNOpen.Raise.cor_discrete_b
#print axioms VNOpen.Raise.cor_discrete_b_of_transfer
#print axioms VNOpen.Raise.fin_rec
#print axioms VNOpen.Raise.ResAux.solve_down
#print axioms VNOpen.Raise.ResAux.solve_first
#print axioms VNOpen.Raise.ResAux.eq_elimSol
#print axioms VNOpen.Raise.remark_solve
#print axioms VNOpen.Raise.remark_affine
#print axioms VNOpen.Raise.remark_determined
#print axioms VNOpen.Raise.cor_residues_shift
#print axioms VNOpen.Raise.cor_residues_bijection
#print axioms VNOpen.Raise.cor_residues_classes
#print axioms VNOpen.Raise.exists_multiples
#print axioms VNOpen.Raise.multiples_iff_dvd
#print axioms VNOpen.Raise.exists_least_denominator
#print axioms VNOpen.Raise.cor_residues
#print axioms VNOpen.Three.total_three
#print axioms VNOpen.Three.pay_sum
#print axioms VNOpen.Three.tot1_swap
#print axioms VNOpen.Three.isEq_swap
#print axioms VNOpen.Three.example_three
#print axioms VNOpen.Three.example_three_diff
#print axioms VNOpen.Three.cor_three_a
#print axioms VNOpen.Three.cor_three_a_unif
#print axioms VNOpen.Three.infinite_of_inR
#print axioms VNOpen.Three.cor_three_b
#print axioms VNOpen.Three.cor_three
#print axioms VNOpen.Three.table_three
#print axioms VNOpen.Three.example_two
#print axioms VNOpen.Three.example_two_start
