S='/private/tmp/claude-501/s/824713970963/scratchpad/intake/'
P='intake/raw/'
skip=[
 (P+'scratch_2026-11-05/work_hammer/Hardy.lean','older version of plans_2026-11-05/hardy/Hardy.lean (in the tree as Vendor/Nov05/Hardy.lean, RH.Hardy); its 2 unmatched names were renamed there: iteratedDeriv_jacobiTheta₂_zero -> iteratedDeriv_jacobiTheta2_zero, norm_iteratedDeriv_theta4_sector_le\' -> norm_iteratedDeriv_theta4_sector_le_nat'),
 (P+'scratch_2026-11-05/work_hammer/HardyAxCheck.lean','same file as work_hammer/Hardy.lean with an axiom-check header; older version of Vendor/Nov05/Hardy.lean'),
 (P+'scratch_2026-11-07/session_92ee3691/FM.lean','older version of Vendor/Nov06/FibreMass.lean (RH.FLTLaws); its one unmatched name smul_def is Hx_smul_def_vendored there'),
 (P+'scratch_2026-11-07/session_92ee3691/WidenAttempts.lean','throwaway: 16 one-line proof attempts (a01-a16) at the open hole WidenCore, incl. exact?, aesop, tauto; a16 only shows positivity if the Weil form is assumed to be a squared norm'),
 (P+'scratch_2026-11-07/session_92ee3691/e8t.lean','probe: latB_H is Vendor/Nov02/E8Hodge.lean latB_H_H (same statement); the other two names are in that file'),
 (P+'scratch_2026-11-07/session_92ee3691/l23.lean','older version of the L23 block of session_92ee3691/BL.lean (moved)'),
 (P+'scratch_2026-11-07/session_92ee3691/t835.lean','probe: sa835 (mass-weighted symmetry of the level-835 Brandt certificate) is one conjunct of good835 : c835.GoodW in Definitions/Def_RH_Tower_FillM8.lean'),
 (P+'scratch_2026-11-07/work_hodge/p1.lean','older draft of work_hodge/p2.lean (covered; in the tree as Vendor/Nov07/NaturalHodgeWiring.lean); p2 dropped three helper lemmas that exist only here: unitPhoton_eq (rfl), pc_smul_photon, pc_photonProj'),
 (P+'scratch_2026-11-07/work_kappa/KappaCandidates.lean','contains sorry (xi_conj, riemannHypothesis_iff_xi, kappaXi_of_riemannHypothesis_simple are OPEN) and imports the scratch module KappaRHr; sorry-free parts stuck with it: PreTower, KappaOne, visible_on_line_of_kappaOne, riemannHypothesis_of_kappaOne, xi_differentiable, xi_symm, xi_hpartner, KappaXi, visible_on_line_of_kappaXi, riemannHypothesis_of_kappaXi'),
 (P+'scratch_2026-11-07/work_scan/agent_B3/dag2.lean','check file: chk_* are aliases of tree theorems (IN_DAG evidence for dag/triage/B3_linecount_ef.md)'),
 (P+'scratch_2026-11-07/work_scan/agent_B3/dag4.lean','check file: c1-c4 restate tree facts about xi; c5 (deriv xi (1-s) = -deriv xi s) is Vendor/Nov05/Wire.lean deriv_xi_one_sub_vendored'),
 (P+'scratch_2026-11-07/work_scan/agent_B3/ef1.lean','does not compile at the pin with tree imports: wire_from_ef states its hypothesis with the public RH.Thesis.Xi.XiZeros/xiDivisor while Vendor.Whole.Nov05.EFBridge uses its own private copies, so linarith fails (the private-vs-public probe of dag/triage/B3_linecount_ef.md)'),
 (P+'scratch_2026-11-07/work_scan/agent_B3/ef2.lean','check file: run_meta probe comparing private and public constants'),
 (P+'scratch_2026-11-07/work_scan/agent_B4/t2.lean','blocked: pf3_iff, pf3_iff_Q use RH.Plans.Hammer.WidenTwo.K2 / widenCore_two_iff and RH.Plans.Hammer.WidenTwoQ.rung_two_Q, which exist only in intake plans_2026-11-05/hammer (not in the tree under those names); moving needs more than an import change'),
 (P+'scratch_2026-11-07/work_scan/agent_B7/v2.lean','check file: examples checking names for dag/triage/B7_ruelle_leeyang.md; xl (two xiLine definitions agree) is its only theorem'),
 (P+'scratch_2026-11-07/work_scan/agent_B7/v3.lean','check file: same xl as v2.lean plus examples'),
 (P+'plans_2026-11-18/levinson_reflection/scratch/PartD1.lean','does not compile at the pin: error at line 285 (in weilS_tendsto, Λ applied as a function); an unfinished Part D draft not in Reflection.lean'),
 (P+'plans_2026-11-20/alpo_skeleton/scratch/hadamard.lean','older probe: hadamard_rows is abs_det_le_prod_norm of plans_2026-11-20/alpo_skeleton/Lift.lean, same statement and proof'),
 (P+'plans_2026-11-20/alpo_skeleton/scratch/n4_one.lean','blocked: needs RH.AlpoSkeleton.formB_strip_cyc, which is only in intake plans_2026-11-20/alpo_skeleton/Skeleton.lean (not in the tree)'),
 (P+'plans_2026-11-21/dag_pass/scratch/SearchHole.lean','throwaway: exact? and aesop run on the open hole widen_core_ge_three'),
 (P+'plans_2026-11-22/hecke_touch/scratch/PlattFromGRH.lean','blocked: imports RH_StoppedHole and uses RH.GRHWire.grhChi_of_everyCharacter, which are only in intake (plans_2026-11-22/hecke_touch/GRHWire.lean is not in the tree)'),
 (P+'plans_2026-12-12/openai_erh/scratch/enum_speed_try.lean','kernel speed probe (rm_min_count_small is x = x by rfl; 108 is a partial count over 4096 words); the full enumeration is rm_enum_* in Vendor/Whole/Dec12/OpenaiErh/Split32.lean'),
 (P+'plans_2026-12-12/openai_erh/scratch/ratzeta_try.lean','older probe: card_absNorm_eq_one is cardinality_ideals_rat in Vendor/Whole/Dec12/OpenaiErh/ERHDoors.lean; the other three names are covered'),
]
import sys
extra=[l.split('\t',1) for l in sys.stdin.read().strip().split('\n') if l.strip()]
with open(S+'SKIPPED_scratch.tsv','w') as f:
    f.write('file\treason\n')
    for a,b in skip+[(x[0],x[1]) for x in extra]: f.write(a+'\t'+b+'\n')
print(len(skip)+len(extra))
