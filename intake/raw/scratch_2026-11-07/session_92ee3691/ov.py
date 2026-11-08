OV={
'Full.lean':[
 (r'\.(upper|lower)_halfplane_zeroFree_limit$','SPECIAL_CASE_OF','RH.Hurwitz.hurwitz_ne_zero','compiled in-file proof is the one-line application exact fun z hz => RH.Hurwitz.hurwitz_ne_zero hopen hconvex.isPreconnected ...'),
],
'Counting.lean':[
 (r'\.D\.rh_iff_strip$','SPECIAL_CASE_OF','RH.Hub.leaf_iff_mathlibRH + RH.Hub.leaf_iff_thesisRH','lean_run_code: example : RiemannHypothesis <-> forall rho, IsNontrivialZero rho -> rho.re = 1/2 := by rw [<- leaf_iff_mathlibRH, leaf_iff_thesisRH]; rfl  (checked, no errors)'),
 (r'\.D\.N₀_le_N$','NEW','','dupscan COPY of line_count/LineCount.lean N₀_le_N but defeq check = NO: Counting.D.N0 counts IsNontrivialZero zeros with 0<im<=T, LineCount.N0 counts xi-zeros with multiplicity in the box [-1,2]x[-T,T]; different statements'),
 (r'Door2Verbatim\.(ft_conv|autocorr_inv|integrable_sq_cos|primeComb_fourier|weilForm_fourier)$','COPY','intake/raw/plans_2026-11-01/doors/door2/Door2.lean::RH.Door2.<name>','verbatim copy; defeq checked'),
 (r'Door2Verbatim\.(integrableOn_sq_primeSym)$','COPY','intake/raw/plans_2026-11-01/bet/Bet.lean::RH.Bet.integrableOn_sq_primeSym','dupscan COPY; defeq checked'),
],
'Door1.lean':[
 (r'\.riemannHypothesis_door1$','IN_DAG','RH.riemann_hypothesis','dupscan fingerprint = sealed root statement (RiemannHypothesis). STATEMENT-ONLY match: this proof rests on sorry (noNegPlane_step, ghost_approx); it is an alternative route, not a second proof'),
 (r'\.weilForm_eq_Aq_add$','COPY','intake/raw/plans_2026-11-01/doors/ghost/Ghost.lean::RH.Ghost.weilForm_eq_Aq_add','dupscan COPY; defeq checked'),
 (r'\.isWindow_lin2$','COPY','intake/raw/plans_2026-11-01/doors/ghost/Ghost.lean::RH.Ghost.isWindow_lin2','dupscan COPY; defeq checked'),
 (r'\.Aq_lin2$','COPY','intake/raw/plans_2026-11-01/doors/ghost/Ghost.lean::RH.Ghost.Aq_lin2','dupscan COPY; defeq checked'),
 (r'\.noNegPlane_of_pf$','COPY','intake/raw/plans_2026-11-01/doors/ghost/Ghost.lean::RH.Ghost.noNegPlane_of_pf_weil','dupscan COPY; defeq checked'),
],
'Door3.lean':[
 (r'\.door3_deBruijnNewman$','IN_DAG','RH.riemann_hypothesis','statement = sealed root; proof rests on sorry (H_zero, realRooted_near_zero). Lean-checked: RH.Thesis.Polya.rh_of_realRooted_near_zero RH.Door3.realRooted_near_zero : RiemannHypothesis typechecks, so this theorem adds nothing beyond the sealed Polya door + the open statement realRooted_near_zero'),
 (r'\.realRooted_near_zero$','NEW','','sorry. Lean-checked (work_scan/agent_B8/t1.lean): literally the hypothesis of sealed RH.Thesis.Polya.rh_of_realRooted_near_zero (Door3.RealRooted defeq Polya.RealRooted); not stated as a theorem anywhere in the DAG. RH-strength (Lambda<=0)'),
 (r'\.rh_of_gram_banach_approx$','SPECIAL_CASE_OF','RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','lean_run_code: riemannHypothesis_of_banach_approx (fun n k g => sum i, L n k i g ^ 2) (fun .. => Finset.sum_nonneg (fun i _ => sq_nonneg _)) hbanach (checked)'),
 (r'\.(zeros_on_circle|realZeros_of_leeYang|rh_of_leeYang_approximants)$','COPY','intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean::RH.ConnectLeeYang.<name>','dupscan COPY; defeq checked; RealZeroDoor.lean is the source (Door3 says "copied from RealZeroDoor")'),
],
'Door4.lean':[
 (r'\.rh_of_thesisRH$','SPECIAL_CASE_OF','RH.Hub.leaf_iff_thesisRH + RH.Hub.leaf_iff_mathlibRH','dupscan match to Hub.mathlibRH_imp_thesisRH is a false positive (opposite direction); lean_run_code: rw [<- leaf_iff_mathlibRH, leaf_iff_thesisRH]; exact h (checked)'),
 (r'\.rh_of_mertensSqrt_mathlib$','SPECIAL_CASE_OF','RH.Thesis.MoebiusDoor.rh_of_mertensSqrt','dupscan match is Thesis-RH vs Mathlib-RH (defeq NO, false positive); lean_run_code: rw [<- leaf_iff_mathlibRH, leaf_iff_thesisRH]; exact MoebiusDoor.rh_of_mertensSqrt h (checked)'),
 (r'\.logDeriv_xi_one_sub$','NEW','','dupscan match RH.Shot.logDeriv_xi_one_sub is a false positive: defeq NO (Shot has its own xi; this one is over RH.Thesis.Xi.xi)'),
 (r'\.(rh_of_casimirTransfer|rh_of_casimirTransfer_mathlib|casimirTransfer_of_rh|casimirTransfer_iff_rh)$','CANONICAL','','Casimir-transfer door in thesis-RH / Mathlib-RH form; paths/Casimir.lean has a sibling over the Mathlib zero set (not defeq)'),
 (r'\.(casimir_re|re_half_of_normSq|casimir_floor_iff)$','COPY','intake/raw/plans_2026-11-01/scattering/Scattering.lean::RH.Paths.Scattering.<name> (primed in Scattering)','dupscan COPY (also in paths/Casimir.lean); canonical = the superset file Scattering.lean (other batch)'),
],
'Casimir.lean':[
 (r'\.rh_of_casimirTransfer$','COPY','intake/raw/plans_2026-11-01/doors/door4/Door4.lean::RH.Door4.rh_of_casimirTransfer_mathlib','same idea, NOT defeq: Casimir.CasimirTransfer quantifies over the Mathlib zero set (zeta s=0, nontrivial, s!=1), Door4 over RH.Thesis.IsNontrivialZero; equivalent via Hub'),
 (r'\.(casimir_re|re_half_of_normSq|casimir_floor_iff)$','COPY','intake/raw/plans_2026-11-01/scattering/Scattering.lean::RH.Paths.Scattering.<name> (primed in Scattering)','dupscan COPY of Door4 and Scattering; canonical = superset file Scattering.lean (other batch)'),
 (r'\.casimir_floor_167$','COPY','intake/raw/plans_2026-11-01/scattering/Scattering.lean::RH.Paths.Scattering.graph_floor_167','dupscan COPY_IN_OTHER_INTAKE'),
 (r'\.rh_iff_casimir_floor$','NEW','','sibling of sealed RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter in the Mathlib zero-set form (checked: the sealed one is over IsNontrivialZero = zeta s=0, 0<re<1, so not a one-line consequence); proof here = RH unfolded + casimir_floor_iff'),
],
'KreinGuptaBleuler.lean':[
 (r'\.rh_iff_physical_positive$','SPECIAL_CASE_OF','RH.Hub.leaf_iff_photonFree + RH.Hub.leaf_iff_mathlibRH','lean_run_code: rw [<- leaf_iff_mathlibRH, leaf_iff_photonFree]; rfl (checked; PhysicalPositive unfolds to PhotonFreePositivity)'),
],
'SpecZCohomology.lean':[
 (r'\.rh_of_specZCohomology$','SPECIAL_CASE_OF','RH.HodgeRealisation.rh_of_hodgeRealisation_vendored','lean_run_code: rh_of_hodgeRealisation_vendored (hodgeRealisation_of_specZCohomology C) for C : RH.HodgeRealisation.SpecZCohomology (Vendor.Nov02.HodgeRealisation holds a verbatim copy of the structure) (checked)'),
],
'WeilHodge.lean':[
 (r'\.(weilHodgeIndex_iff_photonFree|rh_iff_weilHodgeIndex)$','SPECIAL_CASE_OF','RH.Hub.leaf_iff_photonFree + RH.Hub.leaf_iff_mathlibRH','lean_run_code: rw [<- leaf_iff_mathlibRH, leaf_iff_photonFree]; unfold PhotonFreePositivity; simp only [not_lt, neg_nonpos] (checked); WeilHodgeIndex is the negated form of PhotonFreePositivity'),
],
'RiemannRoch.lean':[
 (r'\.weilForm_nonneg_of_rh$','SPECIAL_CASE_OF','RH.Window.windowPositivity_of_rh','lean_run_code: windowPositivity_of_rh (Hub-transported hRH) x hx g hg (checked); dupscan IN_DAG match was a Thesis/Mathlib-RH false positive'),
 (r'\.(isWindow_neg|poleMoment_neg|physical_of_weilRR|rh_of_weilRR)$','CANONICAL','','canonical copy: this file (superset of paths/WeilRiemannRoch.lean, with the repaired WeilRRQ)'),
],
'WeilRiemannRoch.lean':[
 (r'.','COPY','intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean::RH.RiemannRochAttack.<name>','dupscan COPY_IN_OTHER_INTAKE (same statements; the two WeilRR structures are distinct types, so a defeq NO is expected); superseded by RiemannRoch.lean'),
],
'PhotonFree.lean':[
 (r'leaf_of_thesisRH','IN_DAG','RH.Window.leaf_of_thesisRH','by reading: statement = sealed RH.Window.leaf_of_thesisRH (Thesis RH -> forall s, 1/2<re s -> zeta s != 0); old-tree namespace RiemannHypothesis.*, not compiled'),
 (r'quad_nonneg_of_cs','NEW','','elementary quadratic lemma; Mathlib discrim_le_zero is the converse direction; exact? fails'),
 (r'\.stability_of_photonFree_and_payment$','SPECIAL_CASE_OF','RH.Hub.leaf_iff_photonFree + RH.Hub.leaf_iff_stability','lean_run_code: hfree alone gives StabilityHypothesis via leaf_iff_stability.mp (leaf_iff_photonFree.mpr hfree) (checked in the repo vocabulary); payment, e, he, he1, hepos unused'),
 (r'zeta_ne_zero_of_photonFree_and_payment','SPECIAL_CASE_OF','RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree','lean_run_code: fun s hs => zeta_ne_zero_of_photonFree hfree s hs (checked); e, he, he1, hpay, hepos unused'),
],
'OriginalMellinRH.lean':[
 (r'\.re_lt_one_of_zero$','IN_MATHLIB','riemannZeta_ne_zero_of_one_le_re','lean_run_code: by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ (checked)'),
],
'Door2.lean':[
 (r'\.(ft_conv|autocorr_inv|integrable_sq_cos|primeComb_fourier|weilForm_fourier|isWindow_mono)$','CANONICAL','','source copy of the Door-2 Fourier section; Bet.lean and Counting.lean carry verbatim copies'),
],
'Bet.lean':[
 (r'D2\.(ft_conv|autocorr_inv|integrable_sq_cos|primeComb_fourier|weilForm_fourier)$','COPY','intake/raw/plans_2026-11-01/doors/door2/Door2.lean::RH.Door2.<name>','verbatim copy; defeq checked'),
 (r'\.isWindow_mono$','COPY','intake/raw/plans_2026-11-01/doors/door2/Door2.lean::RH.Door2.isWindow_mono','dupscan COPY, defeq checked'),
 (r'\.integrableOn_sq_primeSym$','CANONICAL','','Counting.lean has a copy'),
],
'Ghost.lean':[
 (r'\.(weilForm_eq_Aq_add|isWindow_lin2|Aq_lin2|noNegPlane_of_pf_weil)$','CANONICAL','','Door1.lean carries the copy; Ghost.lean is the later, fuller file'),
 (r'\.negExists_level$','IN_DAG','RH.GhostDigamma.negExists_level','sealed (Solutions.S_RH_GhostDigamma_negExists_level), defeq-checked. The sorry here is therefore already closed in the DAG'),
],
}

OV.setdefault('Counting.lean',[]).extend([
 (r'\.D\.reflect_im$','IN_DAG','Zeta23.ZeroSide.reflect_im [Vendor.P2M.Definitions.Def_Zeta23_ZeroSide]','dupscan said NEW (local defs differ) but name hit + Lean defeq check = DEFEQ (work_scan/agent_B8/chk5c.lean)'),
 (r'\.D\.reflect_re$','IN_DAG','Zeta23.ZeroSide.reflect_re [Vendor.P2M.Definitions.Def_Zeta23_ZeroSide]','dupscan said NEW (local defs differ) but name hit + Lean defeq check = DEFEQ (work_scan/agent_B8/chk5c.lean)'),
])
OV.setdefault('VisibleZeros.lean',[]).extend([
 (r'\.reflect_reflect$','IN_DAG','Zeta23.ZeroSide.reflect_reflect [Vendor.P2M.Definitions.Def_Zeta23_ZeroSide]','dupscan said NEW but name hit + Lean defeq check = DEFEQ (work_scan/agent_B8/chk6.lean)'),
])
OV.setdefault('RiemannRoch.lean',[]).extend([
 (r'\.poleMoment_smul$','IN_DAG','RH.HodgeRealisation.poleMoment_smul [Vendor.Nov02.HodgeRealisation]','dupscan said NEW but name hit + Lean defeq check = DEFEQ (work_scan/agent_B8/chk5b.lean)'),
])
OV.setdefault('Doubling.lean',[]).extend([
 (r'\.E4_mul_E4$','IN_DAG','RH.CascadeBridge.D16Rung.E4_mul_E4 [Vendor.Nov02.CascadeBridge]','dupscan said NEW (E8 constants differ) but name hit + Lean defeq check = DEFEQ (work_scan/agent_B8/chk4.lean); the vendored one says "copied from Doubling.E4_mul_E4"'),
])
