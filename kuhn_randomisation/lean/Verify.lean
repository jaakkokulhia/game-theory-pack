import KuhnLean

/-!
# Verification

Prints the statements of the declarations of `KuhnLean/LimRand/Main.lean`, one for each result of
the paper or part of a result, and the axioms that the proofs of all the declarations below depend
on. Each line of axioms should read `[propext, Classical.choice, Quot.sound]`, the standard axioms
of Lean and Mathlib, or name only some of them; an unfinished proof (`sorry`) would show up here as
`sorryAx`.

Run with `lake env lean Verify.lean` after `lake build`.
-/

-- The results of the paper, in the order of the paper; the paper names the first declaration of
-- each result, and `README.md` the others

#check @LimRand.Main.lem_optimal
#print axioms LimRand.Main.lem_optimal
#check @LimRand.Main.prop_ganzfried
#print axioms LimRand.Main.prop_ganzfried
#check @LimRand.Main.thm_second_a
#print axioms LimRand.Main.thm_second_a
#check @LimRand.Main.thm_second_b
#print axioms LimRand.Main.thm_second_b
#check @LimRand.Main.thm_first_a
#print axioms LimRand.Main.thm_first_a
#check @LimRand.Main.thm_first_b
#print axioms LimRand.Main.thm_first_b
#check @LimRand.Main.thm_first_c
#print axioms LimRand.Main.thm_first_c
#check @LimRand.Main.lem_integrality
#print axioms LimRand.Main.lem_integrality
#check @LimRand.Main.thm_worth_a
#print axioms LimRand.Main.thm_worth_a
#check @LimRand.Main.thm_worth_b
#print axioms LimRand.Main.thm_worth_b
#check @LimRand.Main.n3_values
#print axioms LimRand.Main.n3_values
#check @LimRand.Main.thm_p1
#print axioms LimRand.Main.thm_p1
#check @LimRand.Main.cor_p1
#print axioms LimRand.Main.cor_p1
#check @LimRand.Main.thm_p2
#print axioms LimRand.Main.thm_p2
#check @LimRand.Main.lem_families
#print axioms LimRand.Main.lem_families
#check @LimRand.Main.prop_exact_a
#print axioms LimRand.Main.prop_exact_a
#check @LimRand.Main.prop_exact_b
#print axioms LimRand.Main.prop_exact_b
#check @LimRand.Main.prop_exact_c
#print axioms LimRand.Main.prop_exact_c
#check @LimRand.Main.thm_known_a
#print axioms LimRand.Main.thm_known_a
#check @LimRand.Main.thm_known_b
#print axioms LimRand.Main.thm_known_b
#check @LimRand.Main.thm_known_c
#print axioms LimRand.Main.thm_known_c
#check @LimRand.Main.thm_immune_a
#print axioms LimRand.Main.thm_immune_a
#check @LimRand.Main.thm_immune_b
#print axioms LimRand.Main.thm_immune_b
#check @LimRand.Main.thm_immune_c
#print axioms LimRand.Main.thm_immune_c

-- Further declarations that `README.md` names

#print axioms LimRand.Integrality.V1k_eq_V_iff
#print axioms LimRand.Integrality.V2k_eq_V_iff
#print axioms LimRand.Integrality.V1k_isGreatest
#print axioms LimRand.Integrality.V2k_isLeast
#print axioms LimRand.Integrality.isFirst_of_behav1
#print axioms LimRand.Optimal.optX_iff_of_his
#print axioms LimRand.Optimal.xn_optX'
#print axioms LimRand.Optimal.masses'
#print axioms LimRand.Second.yn_call_mem
#print axioms LimRand.Second.yn_bet_mem
#print axioms LimRand.WorthA.cert_ak
#print axioms LimRand.Worth.n3_four
#print axioms LimRand.Ganzfried.gzSecond_eq
#print axioms LimRand.Ganzfried.gz_even_xhat
#print axioms LimRand.Ganzfried.gz_odd_xs
#print axioms LimRand.Ganzfried.optX_of_isOpt1
#print axioms LimRand.Ganzfried.gzFirst_opt
#print axioms LimRand.Families.condB_xfam_iff
#print axioms LimRand.Families.xuCoin_play
#print axioms LimRand.Immune.N1_int_of_infinite
#print axioms LimRand.Immune.coin_of_pure
#print axioms LimRand.Immune.guarantee_ge
#print axioms LimRand.Immune.window15
#print axioms LimRand.Immune.rob_eq_V
#print axioms LimRand.Bet1.pure_real_to_rat
#print axioms LimRand.Bet1.xhat_behav
#print axioms LimRand.Known.sumOf_coin_iff
#print axioms LimRand.Known.works512
#print axioms LimRand.ExactA.guar_le3
#print axioms LimRand.ExactA.attained
#print axioms LimRand.ExactB.guar_le_cert
#print axioms LimRand.ExactB.lower4
#print axioms LimRand.ExactB.lower8
#print axioms LimRand.ExactB.upper
#print axioms LimRand.ExactC.lower_odd
