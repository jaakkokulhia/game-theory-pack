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

#check @Kuhn.payoff_eq_W
#print axioms Kuhn.payoff_eq_W
#check @Kuhn.theorem1
#print axioms Kuhn.theorem1
#check @KNGaps.KuhnWorth2Value.cor_value
#print axioms KNGaps.KuhnWorth2Value.cor_value
#check @Kuhn.theorem2
#print axioms Kuhn.theorem2
#check @Kuhn.theorem3a
#print axioms Kuhn.theorem3a
#check @KNGaps.KuhnXhatThm.xhat_optimal
#print axioms KNGaps.KuhnXhatThm.xhat_optimal
#check @Kuhn.theorem5
#print axioms Kuhn.theorem5
#check @Kuhn.theorem6
#print axioms Kuhn.theorem6
#check @Kuhn.corollary2
#print axioms Kuhn.corollary2
#check @KNGaps.KuhnWorth1Thm.thm_worth
#print axioms KNGaps.KuhnWorth1Thm.thm_worth
#check @KNGaps.KuhnWorth1Thm.cor_worth
#print axioms KNGaps.KuhnWorth1Thm.cor_worth
#check @KNGaps.KuhnWorth2.thm_worth2
#print axioms KNGaps.KuhnWorth2.thm_worth2
#check @KNGaps.KuhnWorth2.cor_worth2
#print axioms KNGaps.KuhnWorth2.cor_worth2
#check @KNGaps.KuhnLemHis.lemma_his
#print axioms KNGaps.KuhnLemHis.lemma_his
#check @KNGaps.KuhnLemMasses.lemma_masses
#print axioms KNGaps.KuhnLemMasses.lemma_masses
#check @KNGaps.KuhnLemHer.lemma_her
#print axioms KNGaps.KuhnLemHer.lemma_her
#check @Kuhn.calls_total
#print axioms Kuhn.calls_total
#check @KNGaps.KuhnLemInteger.lemma_integer
#print axioms KNGaps.KuhnLemInteger.lemma_integer
#check @KNGaps.KuhnWorth1Upper.lemma_near
#print axioms KNGaps.KuhnWorth1Upper.lemma_near
#check @KNGaps.KuhnBet2LemBlocks.lemma_threshold
#print axioms KNGaps.KuhnBet2LemBlocks.lemma_threshold
#check @KNGaps.KuhnBet2LemBlocks.lemma_twoblocks
#print axioms KNGaps.KuhnBet2LemBlocks.lemma_twoblocks
#check @KNGaps.KuhnBet2LemReduced.lemma_reduced
#print axioms KNGaps.KuhnBet2LemReduced.lemma_reduced
#check @KNGaps.KuhnBet2LemBound.lemma_bound
#print axioms KNGaps.KuhnBet2LemBound.lemma_bound
#check @KNGaps.KuhnAllMain.thm_all_a
#print axioms KNGaps.KuhnAllMain.thm_all_a
#check @KNGaps.KuhnAllMain.cor_all1
#print axioms KNGaps.KuhnAllMain.cor_all1
#check @KNGaps.KuhnAllMain.lem_mixed
#print axioms KNGaps.KuhnAllMain.lem_mixed
#check @KNGaps.KuhnWorthBets.thm_worthbets_a
#print axioms KNGaps.KuhnWorthBets.thm_worthbets_a
#check @Kuhn.support_of_value
#print axioms Kuhn.support_of_value
#check @Kuhn.payoff_eq_zw
#print axioms Kuhn.payoff_eq_zw
#check @KNGaps.KuhnWorth2Value.kappaB_periodic
#print axioms KNGaps.KuhnWorth2Value.kappaB_periodic
#check @Kuhn.theorem2_yn
#print axioms Kuhn.theorem2_yn
#check @Kuhn.theorem2_rat
#print axioms Kuhn.theorem2_rat
#check @Kuhn.nu_not_int
#print axioms Kuhn.nu_not_int
#check @Kuhn.wcond_iff
#print axioms Kuhn.wcond_iff
#check @Kuhn.theorem3b
#print axioms Kuhn.theorem3b
#check @Kuhn.theorem3c
#print axioms Kuhn.theorem3c
#check @Kuhn.theorem4
#print axioms Kuhn.theorem4
#check @KNGaps.KuhnXhatThm.xhat_blocks
#print axioms KNGaps.KuhnXhatThm.xhat_blocks
#check @KNGaps.KuhnXhatThm.xhat_pure
#print axioms KNGaps.KuhnXhatThm.xhat_pure
#check @Kuhn.theorem6_yn
#print axioms Kuhn.theorem6_yn
#check @KNGaps.KuhnWorth2.thm_worth2_eight
#print axioms KNGaps.KuhnWorth2.thm_worth2_eight
#check @KNGaps.KuhnAllMain.thm_all_b
#print axioms KNGaps.KuhnAllMain.thm_all_b
#check @KNGaps.KuhnWorthBets.thm_worthbets_b
#print axioms KNGaps.KuhnWorthBets.thm_worthbets_b

-- Further declarations of these files

#check @Kuhn.saddle
#check @Kuhn.his
#check @Kuhn.her
#check @Kuhn.hyp_of_le
#check @Kuhn.valueSum_one
#check @Kuhn.theorem4_xhat
#check @Kuhn.support_of_opt
#check @Kuhn.mod18_of_pure1
#check @Kuhn.mod18_of_pure2
#check @Kuhn.lemma5
#check @Kuhn.theorem5_blocks
#check @Kuhn.equilibrium_iff_opt
#print axioms Kuhn.saddle
#print axioms Kuhn.his
#print axioms Kuhn.her
#print axioms Kuhn.hyp_of_le
#print axioms Kuhn.valueSum_one
#print axioms Kuhn.theorem4_xhat
#print axioms Kuhn.support_of_opt
#print axioms Kuhn.mod18_of_pure1
#print axioms Kuhn.mod18_of_pure2
#print axioms Kuhn.lemma5
#print axioms Kuhn.theorem5_blocks
#print axioms Kuhn.equilibrium_iff_opt
#check @Kuhn.canon_saddle
#check @Kuhn.pure_canon
#check @Kuhn.canon_optX
#check @Kuhn.good_shift
#check @Kuhn.good_bounds
#check @Kuhn.n2_facts
#check @Kuhn.pureCond_shift
#check @Kuhn.pureCond_of_whole
#print axioms Kuhn.canon_saddle
#print axioms Kuhn.pure_canon
#print axioms Kuhn.canon_optX
#print axioms Kuhn.good_shift
#print axioms Kuhn.good_bounds
#print axioms Kuhn.n2_facts
#print axioms Kuhn.pureCond_shift
#print axioms Kuhn.pureCond_of_whole
#print axioms KNGaps.KuhnWorth1Upper.guar_eq
#print axioms KNGaps.KuhnWorth1Upper.no_floor6
#print axioms KNGaps.KuhnWorth1Upper.no_floor16
#print axioms KNGaps.KuhnWorth1.guar_blk
#print axioms KNGaps.KuhnWorth1.guar_x1
#print axioms KNGaps.KuhnWorth1Thm.guar_le_bound
#print axioms KNGaps.KuhnWorth2.worth2_lower
#print axioms KNGaps.KuhnWorth2.worth2_upper
#print axioms KNGaps.KuhnXhatThm.xhat_isOpt
#print axioms KNGaps.KuhnLemMasses.conseq
#print axioms KNGaps.KuhnLemMasses.d0_lt_tht
#print axioms KNGaps.KuhnLemHis.hh_of
#print axioms KNGaps.KuhnLemHis.dc_cast
#print axioms KNGaps.KuhnLemHer.her_general
#print axioms KNGaps.KuhnLemHer.xh_of
#print axioms KNGaps.KuhnLemHer.ww_succ
#print axioms KNGaps.KuhnLemInteger.N1_int_of_mod
#print axioms KNGaps.KuhnBet2LemBlocks.reduction
#print axioms KNGaps.KuhnBet2LemReduced.Sig_eq
#print axioms KNGaps.KuhnBet2LemReduced.Sig'_eq
#print axioms KNGaps.KuhnBet2LemBound.bound_delta
#print axioms KNGaps.KuhnBet2LemBound.mu0_hyp_iff
#print axioms KNGaps.KuhnBet2LemBound.rho_attained
#print axioms KNGaps.KuhnAll.lemma_mixed
#print axioms KNGaps.KuhnAll.thm_all_a
#print axioms KNGaps.KuhnAll.opt2_polytope
#print axioms KNGaps.KuhnAll.BAux.optX_iff
#print axioms KNGaps.KuhnAll.thm_all_b
#print axioms KNGaps.KuhnAll.thm_all_b_polytope
#print axioms KNGaps.KuhnAll1.bet_eq_yn
#print axioms KNGaps.KuhnAll1.lemmaMixed_of
#print axioms KNGaps.KuhnAll1.optX_xo
#print axioms KNGaps.KuhnAll1.exists_moved
#print axioms KNGaps.KuhnAll1.isPolytope_of_ineqs
#print axioms KNGaps.KuhnAll1.opt1_isPolytope
#print axioms KNGaps.KuhnAll1.opt2_isPolytope
#print axioms KNGaps.KuhnAll1.opt_one
#print axioms KNGaps.KuhnAll1.optX_one_iff
#print axioms KNGaps.KuhnAll1.optY_one_iff
#print axioms KNGaps.KuhnAll1.lemmaMixed_one
#print axioms KNGaps.KuhnAll1.xo_optX_one
#print axioms KNGaps.KuhnAll1.optY_three
#print axioms KNGaps.KuhnAll1.bet_one
#print axioms KNGaps.KuhnAll1.unique_iff
#print axioms KNGaps.KuhnAll1.dim_one
#print axioms KNGaps.KuhnAll1.cor_all1
#print axioms KNGaps.KuhnAllMain.opt_nonempty
#print axioms KNGaps.KuhnAllMain.optX_iff_guarantee
#print axioms KNGaps.KuhnAllMain.optY_iff_guarantee
#print axioms KNGaps.KuhnWorthBets.guar_eq
#print axioms KNGaps.KuhnWorthBets.guar_eq_opt
#print axioms KNGaps.KuhnWorthBets.lemma_near
#print axioms KNGaps.KuhnWorthBets.Rx_canon_le
#print axioms KNGaps.KuhnWorthBets.N3.mono
#print axioms KNGaps.KuhnWorthBets.exists_N3
#print axioms KNGaps.KuhnWorthBets.n3_spec
#print axioms KNGaps.KuhnWorthBets.n3_isLeast
#print axioms KNGaps.KuhnWorthBets.N3_iff_le
#print axioms KNGaps.KuhnWorthBets.C1_one
#print axioms KNGaps.KuhnWorthBets.C1_two
#print axioms KNGaps.KuhnWorthBets.C1_half
#print axioms KNGaps.KuhnWorthBets.C1_three
#print axioms KNGaps.KuhnWorthBets.n3_one
#print axioms KNGaps.KuhnWorthBets.n3_two
#print axioms KNGaps.KuhnWorthBets.n3_half
#print axioms KNGaps.KuhnWorthBets.n3_three
#print axioms KNGaps.KuhnWorthBets.params
#print axioms KNGaps.KuhnWorthBets.N3_iff
#print axioms KNGaps.KuhnWorthBets.exists_pure
#print axioms KNGaps.KuhnWorthBets.cert_a
#print axioms KNGaps.KuhnWorthBets.round_cost
#print axioms KNGaps.KuhnWorthBets.cert_b
#print axioms KNGaps.KuhnWorthBets.V1_isGreatest
#print axioms KNGaps.KuhnWorthBets.V2_isLeast
#print axioms KNGaps.KuhnWorthBets.V_isGreatest_isLeast
#print axioms KNGaps.KuhnWorthBets.V_mul
#print axioms KNGaps.KuhnWorthBets.V1_le_V_le_V2
#print axioms KNGaps.KuhnWorthBets.thm_worthbets_a_div
#print axioms KNGaps.KuhnWorthBets.worthbets_one
#print axioms KNGaps.KuhnWorthBets.worthbets_two
#print axioms KNGaps.KuhnWorthBets.worth_first
#print axioms KNGaps.KuhnWorthBets.worth_second
#print axioms KNGaps.KuhnWorthBets.irrational_whole
