import json
SR='intake/raw/plans_2026-11-02'
mods=[('GhostDigamma','ghost_digamma/GhostDigamma.lean','7bd1141c','RH.GhostDigamma','(whole file; commit 7bd1141c, ghost chase closed)'),
('LevyEnergy','digamma_fix/LevyEnergy.lean','6b0a461e','RH.Thesis.LevyEnergy','(whole file; digamma_fix, commit 6b0a461e)'),
('ArchLogSharp','digamma_fix/ArchLogSharp.lean','6b0a461e','RH.Plans.DigammaFix.ArchLogSharp','(whole file; digamma_fix, commit 6b0a461e)'),
('DigammaQuarter','digamma_fix/DigammaQuarter.lean','6b0a461e','RH.Plans.DigammaFix.DigammaQuarter','(whole file; digamma_fix, commit 6b0a461e)'),
('BalanceResidue','digamma_fix/BalanceResidue.lean','6b0a461e','RH.Plans.DigammaFix.BalanceResidue','(whole file; digamma_fix, commit 6b0a461e)')]
nodes={
'GhostDigamma':'negExists_level Aq_bump_le archKernel_le_quad archKernel_zero_le moment2_window nine_sixteenths_le_integral_bump_sq integral_bump_deriv_sq_le deriv_smoothTransition_le_two archBilin_bump_le',
'LevyEnergy':'autocorr_eq_spectral_real sq_sub_autocorr_nonneg termK_eq_integral pairing_term arch_eq_levy arch_ge_k0 weilForm_eq_ground_state',
'ArchLogSharp':'tailB_le abs_archKernel_sub_log_le archKernel_ge_log_sharp archKernel_le_log_sharp uv_dominance_sharp archKernel_nonneg_of_ge',
'DigammaQuarter':'digamma_one_quarter digamma_one_quarter_re digamma_one_quarter_sub_three_quarters digamma_one_quarter_add_three_quarters archKernel_zero_closed archKernel_zero_add_gamma hasSum_t0_closed tsum_t0 archKernel_zero_gt_sharp archKernel_zero_lt_sharp',
'BalanceResidue':'euler_gt_harmonic_31 euler_gt log_pi_lt balance_constant balance_residue_gt balance_residue_pos'}
cfg={'unit':'unit27','source_kind':'plan','source_root':SR,
'why':'Tom 2026-11-02 ("seems like we forgot alot of stuff", "yeah you got to add it all if it can help", "you would deploy a sonnet to do it"): unit 27, the digamma work, sealed in one pass by the vendored path of units 18-26 (no blind read-back). Five modules, each whole: ghost_digamma/GhostDigamma.lean @7bd1141c (the digamma estimate behind negExists_level: bump window, k <= -0.62 + 0.0182 tau^2, k(0) <= -5.3175, second Plancherel moment) and digamma_fix/{LevyEnergy, ArchLogSharp, DigammaQuarter, BalanceResidue}.lean @6b0a461e (the archimedean term as a Levy jump energy; the coefficient-1 growth of the archimedean kernel with rate 17/tau; Gauss psi(1/4) and the exact k(0); the gamma-margin 2 + gamma - log 4 pi > 0). Each module keeps its own namespace (none collides with main). The frozen archKernel, termK, t0, IsWindow, cosTransform, autocorr, weilForm, archBilin, primeBilin and crossAutocorr are reused through the sealed statements and frozen Definitions bundles, never redefined; new definitions needed by node statements go into new Def_ bundles.',
'source_env':'Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean\'s built modules (Definitions, Theorems, Vendor) on the path; the laid-out modules compile as they are',
'scoped_context':True,'modules':[],'namespace_renames':{},'external_bundles':{},'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},'nodes':[]}
for short,f,c,ns,sec in mods:
    cfg['modules'].append({'module':'Plans.Nov02.'+short,'file':f,'plan':SR+'/'+f,'plan_commit':c,'section':sec,'preamble':''})
    for n in nodes[short].split():
        cfg['nodes'].append({'module':'Plans.Nov02.'+short,'src':ns+'.'+n,'rh':ns+'.'+n})
json.dump(cfg,open('/Users/tomblackburn/Developer/rh-lean/scripts/pipeline/units/unit27.json','w'),indent=1,ensure_ascii=False)
print(len(cfg['nodes']))
