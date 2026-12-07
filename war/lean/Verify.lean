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

#check @War.SymLemmas.lem_diff
#print axioms War.SymLemmas.lem_diff
#check @War.SymLemmas.lem_stable
#print axioms War.SymLemmas.lem_stable
#check @War.SymThm.thm_sym
#print axioms War.SymThm.thm_sym
#check @War.SymCor.cor_sym_a
#print axioms War.SymCor.cor_sym_a
#check @War.LinkLimit.prop_limit
#print axioms War.LinkLimit.prop_limit
#check @War.SpeMain.lem_stage
#print axioms War.SpeMain.lem_stage
#check @War.LinkSpe.thm_spe_a
#print axioms War.LinkSpe.thm_spe_a
#check @War.AllPure.prop_pure
#print axioms War.AllPure.prop_pure
#check @War.LinkAll.thm_all
#print axioms War.LinkAll.thm_all
#check @War.PvModel.lem_pv_a
#print axioms War.PvModel.lem_pv_a
#check @War.PvBlocks.lem_blocks
#print axioms War.PvBlocks.lem_blocks
#check @War.PvThm.thm_pv_a
#print axioms War.PvThm.thm_pv_a
#check @War.PvConcede.prop_concede
#print axioms War.PvConcede.prop_concede
#check @War.PvRemark.counts_R
#print axioms War.PvRemark.counts_R
#check @War.SymCor.cor_sym_b
#print axioms War.SymCor.cor_sym_b
#check @War.SymCor.cor_sym_b_boundary
#print axioms War.SymCor.cor_sym_b_boundary
#check @War.SymCor.cor_sym_c
#print axioms War.SymCor.cor_sym_c
#check @War.SpeMain.thm_spe_b
#print axioms War.SpeMain.thm_spe_b
#check @War.SpeMain.thm_spe_c
#print axioms War.SpeMain.thm_spe_c
#check @War.AllNash.concession_exists_iff
#print axioms War.AllNash.concession_exists_iff
#check @War.PvModel.lem_pv_b
#print axioms War.PvModel.lem_pv_b
#check @War.PvModel.lem_pv_c
#print axioms War.PvModel.lem_pv_c
#check @War.PvThm.thm_pv_b
#print axioms War.PvThm.thm_pv_b
#check @War.PvRemark.counts_N
#print axioms War.PvRemark.counts_N
#check @War.PvRemark.concede_R
#print axioms War.PvRemark.concede_R
#check @War.PvRemark.concede_N
#print axioms War.PvRemark.concede_N
#check @War.SpeMain.thm_spe_b_gen
#print axioms War.SpeMain.thm_spe_b_gen
#check @War.SpeMain.rem_spe
#print axioms War.SpeMain.rem_spe

-- Further declarations of these files

#print axioms War.AllModel.lem_diff
#print axioms War.SymLemmas.lem_stable_identity
#print axioms War.SymLemmas.lem_stable_neg
#print axioms War.SymLemmas.lem_stable_neg'
#print axioms War.SymLemmas.symEq_unique
#print axioms War.PvCompute.isSymEq_iff
#print axioms War.SymDefs.isSymEq_iff
#print axioms War.SymThm.thm_sym_existsUnique
#print axioms War.SymThm.isSymEq_iff_eq_pSym
#print axioms War.SymThm.thm_sym_a
#print axioms War.SymThm.thm_sym_b
#print axioms War.SymThm.support_eq
#print axioms War.SymThm.r_eq_stay
#print axioms War.SymThm.support_all
#print axioms War.SymCor.cor_sym_b_nonneg
#print axioms War.SymCor.cor_sym_b_counterexample
#print axioms War.SymCor.cor_sym_b_false
#print axioms War.SymCor.cor_sym_c_general
#print axioms War.Limit.tendsto_one_sub_r
#print axioms War.Limit.tendsto_payoff
#print axioms War.Limit.tendsto_hazard_fine
#print axioms War.Limit.tendsto_payoff_fine
#print axioms War.Limit.prop_limit
#print axioms War.Limit.tendsto_of_rec
#print axioms War.Limit.r_last
#print axioms War.Limit.r_rec
#print axioms War.Limit.eq_r_of_rec
#print axioms War.Limit.r_mem
#print axioms War.SpeRec.r_mem
#print axioms War.SymRec.r_mem
#print axioms War.LimitNum.h_one_half
#print axioms War.LimitNum.h_ten_half
#print axioms War.LimitNum.hazard_one
#print axioms War.LimitNum.payoff_one
#print axioms War.LimitNum.hazard_ten
#print axioms War.LimitNum.payoff_ten
#print axioms War.LimitNum.h_lt_inv
#print axioms War.LimitNum.payoff_pos
#print axioms War.SpeMain.thm_spe_a
#print axioms War.SpeModel.isSPE_iff
#print axioms War.SpeNormal.E_zero_eq_normalForm
#print axioms War.SpeNormal.E_eq_sum
#print axioms War.AllModel.isNash_iff
#print axioms War.AllModel.isNash_iff_pure
#print axioms War.AllNash.thm_all
#print axioms War.AllNash.thm_all_consequences
#print axioms War.AllNash.thm_all_sym
#print axioms War.AllNash.reach_horizon
#print axioms War.PvBlocks.blocks_structure
#print axioms War.PvBlocks.valid_at_boundary
#print axioms War.PvBlocks.eqG_value
#print axioms War.PvThm.thm_pv_a_exists
#print axioms War.PvThm.thm_pv_b_exists
#print axioms War.PvThm.no_symEq_R_large
#print axioms War.PvTable.cap_le_small
#print axioms War.PvThm.search2
#print axioms War.PvThm.search3
#print axioms War.PvTable.no_symEq_R_mid
#print axioms War.PvTable.certOK_tab
#print axioms War.PvTable.tab_bound
#print axioms War.PvAll.mem_eqPairs
#print axioms War.PvAll.nodup_eqPairs
#print axioms War.PvAll.card_eq_cntP
#print axioms War.PvAll.concede_of_cntP
#print axioms War.LinkAll.toNat_lt
#print axioms War.LinkAll.toNat_fin
#print axioms War.LinkAll.toNat_zero
#print axioms War.LinkAll.toNat_of_gt
#print axioms War.LinkAll.toFin_toNat
#print axioms War.LinkAll.toNat_toFin
#print axioms War.LinkAll.u_eq
#print axioms War.LinkAll.isMixed_iff
#print axioms War.LinkAll.payoff_eq
#print axioms War.LinkAll.tail_toFin
#print axioms War.LinkAll.tail_eq
#print axioms War.LinkAll.isNash_iff
#print axioms War.LinkAll.isNash_self_iff
#print axioms War.LinkAll.deter_iff
#print axioms War.LinkAll.concession_iff
#print axioms War.LinkAll.pSym_zero_of_gt
#print axioms War.LinkAll.toNat_pstar
#print axioms War.LinkAll.hsym
#print axioms War.LinkAll.payoff_pstar
#print axioms War.LinkAll.thm_all_fin
#print axioms War.LinkAll.pay_pSym
#print axioms War.LinkLimit.k_eq
#print axioms War.LinkLimit.f_eq
#print axioms War.LinkLimit.m_eq
#print axioms War.LinkLimit.φ_eq
#print axioms War.LinkLimit.rLast_eq
#print axioms War.LinkLimit.rLow_eq
#print axioms War.LinkLimit.iterate_eq
#print axioms War.LinkLimit.r_eq
#print axioms War.LinkLimit.one_le_of_lt
#print axioms War.LinkLimit.payoff_eq
#print axioms War.LinkLimit.hazard_eq
#print axioms War.LinkLimit.eventually_lt_le
#print axioms War.LinkLimit.tendsto_eq_payoff
#print axioms War.LinkLimit.tendsto_pay_pSym
#print axioms War.LinkLimit.tendsto_one_sub_r
#print axioms War.LinkLimit.tendsto_hazard
#print axioms War.LinkSpe.k_eq
#print axioms War.LinkSpe.f_eq
#print axioms War.LinkSpe.m_eq
#print axioms War.LinkSpe.phi_eq
#print axioms War.LinkSpe.rTop_eq
#print axioms War.LinkSpe.rIter_eq
#print axioms War.LinkSpe.r_eq
#print axioms War.LinkSpe.u_eq
#print axioms War.LinkSpe.pSym_eq
#print axioms War.LinkSpe.induced_sigmaStar
#print axioms War.LinkSpe.E_zero_eq_pay₁
#print axioms War.LinkSpe.E_zero_eq_pay₂
#print axioms War.LinkSpe.r_sub
#print axioms War.LinkSpe.W_sigmaStar_eq_pay
