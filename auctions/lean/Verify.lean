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

#check @Auctions.FirstPrice.expPayoff_eq
#print axioms Auctions.FirstPrice.expPayoff_eq
#check @Auctions.FirstPriceThm.theorem_2
#print axioms Auctions.FirstPriceThm.theorem_2
#check @Auctions.FirstPriceDom.undominated_iff
#print axioms Auctions.FirstPriceDom.undominated_iff
#check @Auctions.FirstPriceBlocks.basic
#print axioms Auctions.FirstPriceBlocks.basic
#check @Auctions.FirstPriceBlocks.four
#print axioms Auctions.FirstPriceBlocks.four
#check @Auctions.FirstPriceBlocks.jump
#print axioms Auctions.FirstPriceBlocks.jump
#check @Auctions.FirstPriceBlocks.pattern_a
#print axioms Auctions.FirstPriceBlocks.pattern_a
#check @Auctions.FirstPriceThm.strict
#print axioms Auctions.FirstPriceThm.strict
#check @Auctions.AllPay.theorem9
#print axioms Auctions.AllPay.theorem9
#check @Auctions.AllPay.theorem10
#print axioms Auctions.AllPay.theorem10
#check @Auctions.AllPayModel.lem_basic
#print axioms Auctions.AllPayModel.lem_basic
#check @Auctions.AllPayModel.lem_lost
#print axioms Auctions.AllPayModel.lem_lost
#check @Auctions.AllPayModel.lem_top
#print axioms Auctions.AllPayModel.lem_top
#check @Auctions.MixedSorted.lemma14_a
#print axioms Auctions.MixedSorted.lemma14_a
#check @Auctions.MixedPhi.lemma15
#print axioms Auctions.MixedPhi.lemma15
#check @Auctions.MixedEq.thm16_all
#print axioms Auctions.MixedEq.thm16_all
#check @Auctions.Bench.thm_cont
#print axioms Auctions.Bench.thm_cont
#check @Auctions.MixedRemarks.rem19_no_pure
#print axioms Auctions.MixedRemarks.rem19_no_pure
#check @Auctions.MixedRemarks.rem20_not_unique
#print axioms Auctions.MixedRemarks.rem20_not_unique

-- Further declarations of these files

#print axioms Auctions.FirstPrice.winProbability_eq
#print axioms Auctions.FirstPrice.isSymEq_iff
#print axioms Auctions.FirstPrice.isStrictSymEq_iff
#print axioms Auctions.FirstPriceBlocks.Q_mono
#print axioms Auctions.FirstPriceBlocks.Q_of_cnt_zero
#print axioms Auctions.FirstPriceBlocks.pattern_b
#print axioms Auctions.FirstPriceBlocks.pattern_c
#print axioms Auctions.FirstPriceThm.Q_floor_even
#print axioms Auctions.FirstPriceThm.Q_floor_odd
#print axioms Auctions.FirstPriceThm.floor_gain_of_dvd
#print axioms Auctions.FirstPriceThm.numbers_three
#print axioms Auctions.FirstPriceDom.isSymEq_undominated
#print axioms Auctions.FirstPriceRelated.winProbabilityN_eq
#print axioms Auctions.FirstPriceRelated.winProbabilityN_two
#print axioms Auctions.FirstPriceRelated.winProbabilityN_mono
#print axioms Auctions.FirstPriceRelated.basicN
#print axioms Auctions.FirstPriceRelated.undominated_fun_iff
#print axioms Auctions.FirstPriceRelated.asym_mono
#print axioms Auctions.MixedModel.expPay_eq
#print axioms Auctions.MixedSorted.lemma14_b
#print axioms Auctions.MixedSorted.lemma14_c
#print axioms Auctions.MixedSorted.lemma14_d
#print axioms Auctions.MixedSorted.eq_sorted
#print axioms Auctions.MixedPhi.lemma15_real
#print axioms Auctions.MixedPhi.lemma15_a
#print axioms Auctions.MixedPhi.lemma15_b
#print axioms Auctions.MixedPhi.lemma15_c
#print axioms Auctions.MixedPhi.lemma15_d
#print axioms Auctions.MixedEq.existence
#print axioms Auctions.MixedEq.thm16
#print axioms Auctions.MixedEq.thm16_existsUnique
#print axioms Auctions.MixedRec.thm16_i
#print axioms Auctions.MixedRec.thm16_ii
#print axioms Auctions.MixedEq.thm16_iii_a
#print axioms Auctions.MixedEq.thm16_iii_b
#print axioms Auctions.MixedEq.thm16_iv
#print axioms Auctions.MixedReal.thm16_real
#print axioms Auctions.MixedReal.thm16_existsUnique_real
#print axioms Auctions.MixedRemarks.rem19_rounded
#print axioms Auctions.MixedRemarks.rem19_rounded_small
#print axioms Auctions.MixedRemarks.rem19_sqrt
#print axioms Auctions.MixedRemarks.rem19_H0
#print axioms Auctions.MixedRemarks.rem20_two_bids
#print axioms Auctions.MixedRemarks.rem20_family
#print axioms Auctions.MixedRemarks.rem20_ends
#print axioms Auctions.MixedRemarks.rem20_unique_01
#print axioms Auctions.MixedRemarks.rem20_not_unique_3
#print axioms Auctions.MixedRemarks.rem20_not_unique_4
#print axioms Auctions.MixedTable.table_H
#print axioms Auctions.MixedTable.table_T
#print axioms Auctions.MixedTable.example3
#print axioms Auctions.Bench.thm_cont_E_isBigO
#print axioms Auctions.Bench.thm_cont_Pi_isBigO
#print axioms Auctions.Bench.thm_cont_T_isBigO
#print axioms Auctions.Bench.thm_cont_a
#print axioms Auctions.Bench.thm_cont_b
#print axioms Auctions.Bench.thm_cont_c
#print axioms Auctions.Bench.thm_cont_E
#print axioms Auctions.Bench.thm_cont_Pi
#print axioms Auctions.Bench.thm_cont_top
#print axioms Auctions.Bench.bid_vs_continuous
#print axioms Auctions.BenchModel.E_eq
#print axioms Auctions.BenchModel.win_value_bounds
#print axioms Auctions.BenchModel.sum_H_div_bounds
#print axioms Auctions.BenchBridge.sigma_isSymEq
#print axioms Auctions.BenchBridge.payoff_eq_expPay
#print axioms Auctions.BenchBridge.payment_of_isSymEq
#print axioms Auctions.BenchBridge.payoffBefore_of_isSymEq
#print axioms Auctions.BenchBridge.thm_cont_d_isSymEq
#print axioms Auctions.AllPayModel.exPay_eq
#print axioms Auctions.AllPayModel.diffR
#print axioms Auctions.AllPayModel.diffN
#print axioms Auctions.AllPayModel.lost_example_one
#print axioms Auctions.AllPayLarge.nine_iff
#print axioms Auctions.AllPayLarge.noEq_R
#print axioms Auctions.AllPayLarge.noEq_N
#print axioms Auctions.AllPaySmall.noEq_R6
#print axioms Auctions.AllPaySmall.noEq_R7
#print axioms Auctions.AllPaySmall.noEq_N6
#print axioms Auctions.AllPaySmall.noEq_N7
#print axioms Auctions.AllPaySmall.eq_R8
#print axioms Auctions.AllPaySmall.eq_N8
#print axioms Auctions.AllPaySmall.noSymEq_N3
#print axioms Auctions.AllPaySmall.noSymEq_N4
#print axioms Auctions.AllPaySmall.noSymEq_N5
#print axioms Auctions.AllPaySearch.search_sound
#print axioms Auctions.AllPaySearch.searchSym_sound
#print axioms Auctions.AllPay.random_exists_iff
#print axioms Auctions.AllPay.random_props
#print axioms Auctions.AllPay.random_eight
#print axioms Auctions.AllPay.random_eight_unique
#print axioms Auctions.AllPay.lost_exists_iff
#print axioms Auctions.AllPay.lost_symm_exists_iff
#print axioms Auctions.AllPay.lost_props
#print axioms Auctions.AllPay.lost_props_four
#print axioms Auctions.AllPay.lost_valueBid
#print axioms Auctions.AllPay.lost_eight_two
#print axioms Auctions.AllPay.lost_eight
#print axioms Auctions.AllPay.isBestReply_iff_exAnte
#print axioms Auctions.AllPay.bids_consecutive
#print axioms Auctions.AllPay.lost_exists_iff_bidBelow
#print axioms Auctions.AllPay.bounds_sharp
#print axioms Auctions.AllPay.lowBids_R_iff
#print axioms Auctions.AllPay.lowBids_N_iff
#print axioms Auctions.AllPayTable.table_R
#print axioms Auctions.AllPayTable.table_N
#print axioms Auctions.AllPayTable.counts_R
#print axioms Auctions.AllPayTable.counts_N
#print axioms Auctions.AllPayTable.table_counts_detail
#print axioms Auctions.AllPayTable.card_cand8
