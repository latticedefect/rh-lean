# part 2
exec(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/gen1.py').read())
AXE='compiled in work_scan/build; axioms = propext/Classical.choice/Quot.sound only'
LIVE='widen_core (LIVE input; door RH.Stitch.riemannHypothesis_of_widen_core)'
# ---------------- DoorWiden
f='plans_2026-11-03/door_widen/DoorWiden.lean'; N='RH.Plans.DoorWiden.'
FC='intake/raw/plans_2026-11-03/fill/FillM3M7.lean::RH.Plans.FillM3M7.'
add(f,N+'autocorr_eq_zero_of_gt','CANONICAL','(copies: FillM3M7.autocorr_eq_zero_of_gt [B1], sonnet_grind/Stitch.lean::autocorr_eq_zero_of_log_lt)',LIVE+' (Part A: comb frozen beyond the level)','autocorrelation of a level-y window vanishes at every lag > log y','dupscan COPY_IN_OTHER_INTAKE; short proof here vs Holder route in sonnet_grind/Stitch; sealed autocorr_endpoint_zero covers only lag = log y; '+AXE)
add(f,N+'weilForm_eq_of_level','NEW','','widen_core (LIVE) -- Part A: W_x on level-y windows does not depend on x>=y','THE COMB IS FROZEN: W_x(g)=W_y(g) for level-y g and x>=y; generalises sealed weilForm_succ_eq','dupscan NEW; Lean-checked t1.lean: sealed weilForm_succ_eq follows from it (W_x=W_(n+1)=W_n for level-(n+1) g); '+AXE)
add(f,N+'isWindow_mono\'','IN_DAG','RH.Stitch.B2.isWindow_mono (Vendor.Nov01.Stitch)','widen_core (LIVE) support','a level-x window is a level-y window for y>=x','dupscan IN_DAG')
add(f,N+'pfLevel_iff_all_cuts','NEW','','widen_core (LIVE) -- Part A','PFLevel y <-> (forall x>=y, W_x>=0 on pole-free level-y windows): integers/primes play no role in the statement of the step','dupscan NEW; '+AXE)
for d,ro in [('noComb','(def) R(g)=2M0^2+(1/pi)int ghat^2 k, the form without its comb'),('weilFormL','(def) Weil form with prime comb weighted by lambda'),('PFL','(def) photon-free positivity with weight lambda')]:
    add(f,N+d,'NEW','','widen_core (LIVE) -- Part B weighted forms',ro,'def')
add(f,N+'weilFormL_one','NEW','','widen_core (LIVE) -- Part B','weilFormL 1 = weilForm','dupscan NEW; '+AXE)
add(f,N+'pfL_one_iff','NEW','','widen_core (LIVE) -- Part B','PFL 1 x <-> PFLevel x','dupscan NEW; '+AXE)
add(f,N+'weilFormL_eq_of_level','NEW','','widen_core (LIVE) -- Part B','weighted form is frozen beyond the level too','dupscan NEW; '+AXE)
add(f,N+'pfL_between','NEW','','widen_core (LIVE) -- Part B','weights admitting photon-free positivity at a level form an interval (form affine in lambda)','dupscan NEW; '+AXE)
add(f,N+'pfL_mono','NEW','','widen_core (LIVE) -- Part B (generalises sealed Transfer.pfLevel_mono, lambda=1)','positivity at larger level implies smaller level for every weight','dupscan NEW; sealed pfLevel_mono is the lambda=1 case; '+AXE)
add(f,N+'groundState_repr','NEW','','none (Doob/ground-state shape for ConnectWeil Gram matrices; no door)','v^T A v = lam*sum v^2 - 1/2 sum A_ij phi_i phi_j (h_i-h_j)^2 for symmetric A with eigenvector phi','dupscan NEW; '+AXE)
add(f,N+'groundState_ge','NEW','','none (Doob/ground-state shape; no door)','Z-matrix with positive eigenvector: v^T A v >= lam sum v^2 (Poincare shape)','dupscan NEW; '+AXE)
add(f,N+'QPF','NEW','','NEW ROUTE (margin induction) into RH.Stitch.riemannHypothesis_of_widen_core','(def) photon-free positivity with L2 margin: m*int g^2 <= W_x(g)','def')
add(f,N+'pfLevel_of_qpf','NEW','','NEW ROUTE (margin induction)','QPF m x with m>=0 => PFLevel x','dupscan NEW; '+AXE)
add(f,N+'rh_of_margin_induction','NEW','','NEW ROUTE: margin induction; ends in RH.Stitch.riemannHypothesis_of_widen_core (LIVE door)','RH from a nonneg sequence m with QPF (m 2) 2 and QPF (m n) n -> QPF (m (n+1)) (n+1); "a named shape, not a reduction"','dupscan NEW; proof applies sealed riemannHypothesis_of_widen_core + weilForm_succ_eq; '+AXE)
add(f,N+'Hop','NEW','','widen_core (LIVE) -- Part E','(def) H g = g/4 - g\'\'; same function as the sealed Q operator in CC.poleMoment_Q / exists_Qpre','def; unfolds to fun w => g w/4 - deriv (deriv g) w')
add(f,N+'hasCompactSupport_of_window','IN_DAG','RH.Thesis.CC.window_hasCompactSupport','widen_core (LIVE) support','window has compact support','dupscan IN_DAG')
add(f,N+'hasDerivAt_deriv_of_smooth','NEW','','widen_core (LIVE) -- Part E support','smooth g has derivative deriv g everywhere','dupscan NEW; trivial; '+AXE)
add(f,N+'deriv_even_odd','NEW','','widen_core (LIVE) -- Part E support','derivative of an even function is odd','dupscan NEW; '+AXE)
add(f,N+'deriv_odd_even','NEW','','widen_core (LIVE) -- Part E support','derivative of an odd function is even','dupscan NEW; '+AXE)
add(f,N+'isWindow_Hop','NEW','','widen_core (LIVE) -- Part E','H maps level-x windows to level-x windows (not in the sealed CC lemmas)','dupscan NEW; used in t6.lean pfLevel_iff_hop; '+AXE)
add(f,N+'ibp_pole','NEW','','widen_core (LIVE) -- Part E support','int G\' e^{-w/2} = 1/2 int G e^{-w/2} for smooth compactly supported G','dupscan NEW; only used for poleMoment_Hop, which sealed CC.poleMoment_Q already gives; '+AXE)
add(f,N+'poleMoment_Hop','SPECIAL_CASE_OF','RH.Thesis.CC.poleMoment_Q','widen_core (LIVE) -- Part E','H of a window is pole-free','Lean-checked (t6.lean): := RH.Thesis.CC.poleMoment_Q hg.smooth (RH.Thesis.CC.window_hasCompactSupport hg)')
add(f,N+'weilForm_Hop_nonneg_of_pfLevel','NEW','','widen_core (LIVE) -- Part E','PFLevel x => 0<=W_x(H f) for EVERY level-x window f (photon constraint absorbed into H); with sealed exists_Qpre this is an IFF (the "unfinished converse" is done): t6.lean pfLevel_iff_hop','dupscan NEW; one line from isWindow_Hop + poleMoment_Hop; Lean-checked converse t6.lean; '+AXE)
add(f,N+'window_zero_of_ge','NEW','','none (Green\'s-function surjectivity attempt, superseded by sealed exists_Qpre)','window vanishes on |w|>=log x/2 (continuity at the edge)','dupscan NEW; '+AXE)
add(f,N+'prim','NEW','','none (superseded by sealed exists_Qpre)','(def) primitive from base point a','def')
for t,ro in [('prim_hasDerivAt','primitive of continuous phi has derivative phi'),('prim_contDiff','primitive of smooth phi is smooth'),('prim_zero_left','primitive vanishes left of the support'),('prim_right','primitive right of the support equals the full integral')]:
    add(f,N+t,'NEW','','none (Green\'s-function surjectivity attempt, superseded by sealed exists_Qpre)',ro,'dupscan NEW; '+AXE)
add(f,N+'banach_hyps_of_widen_core','NEW','','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx (hypotheses satisfiable exactly when widen_core is)','constant family Q n k=weilForm n satisfies the sealed Banach hypotheses if widen_core holds: they carry no more content than the conclusion','dupscan NEW; '+AXE)
add(f,N+'widen_core_of_brandt_banach','SPECIAL_CASE_OF','RH.Thesis.BanachWiden.widen_core_of_banach_approx (Q n k g := -(L k).B (U n k g)(U n k g))','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx -> widen_core (LIVE)','Brandt/Hecke cascade-level Banach approximants: positivity of Q is automatic from HodgeHyp given photon orthogonality; open content = U and the contraction','intake proof is `widen_core_of_banach_approx_vendored (fun n k g => -(L k).B ..) ..`; '+AXE)
add(f,N+'rh_of_brandt_banach','SPECIAL_CASE_OF','RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','RH from cascade levels L, vectors U (horth) and contraction (hbanach)','intake proof is riemannHypothesis_of_widen_core_vendored applied to the previous theorem; '+AXE)
add(f,N+'trivLevel','NEW','','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','(def) trivial cascade level R^2, form ac-bd, photon (1,0), no Hecke operators','def')
add(f,N+'trivLevel_B','NEW','','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','B of trivLevel (rfl)','rfl; '+AXE)
add(f,N+'trivLevel_H','NEW','','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','H of trivLevel (rfl)','rfl; '+AXE)
add(f,N+'brandt_banach_hyps_of_widen_core','NEW','','door RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx','with U unconstrained the Brandt-Banach hypotheses are equivalent to widen_core (trivLevel, U g=(0,sqrt W)): content must come from constraints on U','dupscan NEW; '+AXE)

# ---------------- Stitches
f='plans_2026-11-03/stitches/Stitches.lean'; N='RH.Plans.Stitches.'
add(f,N+'natural_to_abstract','NEW','','doors RH.NaturalHodge.rh_of_natural / RH.HodgeRealisation.rh_of_hodgeRealisation','(def) NaturalHodgeRealisation forgets to HodgeRealisation','def; no sealed def of this name')
add(f,N+'cascade_imp_hodge','SPECIAL_CASE_OF','RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation + RH.CascadeBridge.rh_of_cascadeBridge','door RH.CascadeBridge.rh_of_cascadeBridge','CascadeBridge gives Nonempty HodgeRealisation','term-mode composition of two sealed theorems in the intake proof; '+AXE)
add(f,N+'cascade_imp_leaf','SPECIAL_CASE_OF','RH.Hub.leaf_iff_mathlibRH.mpr + RH.CascadeBridge.rh_of_cascadeBridge','door RH.CascadeBridge.rh_of_cascadeBridge (leaf form)','CascadeBridge gives the hub Leaf','intake proof is that term; '+AXE)
add(f,N+'natural_imp_leaf','SPECIAL_CASE_OF','RH.Hub.leaf_iff_mathlibRH.mpr + RH.NaturalHodge.rh_of_natural','door RH.NaturalHodge.rh_of_natural (leaf form)','NaturalHodgeRealisation gives the hub Leaf','intake proof is that term; '+AXE)
add(f,N+'even_imp_leaf','SPECIAL_CASE_OF','RH.Hub.leaf_iff_mathlibRH.mpr + RH.NaturalHodge.rh_of_natural_even','door RH.NaturalHodge.rh_of_natural_even (leaf form)','EvenNaturalRealisation gives the hub Leaf','intake proof is that term; '+AXE)
add(f,N+'leaf_iff_hodge','SPECIAL_CASE_OF','RH.Hub.leaf_iff_mathlibRH.trans RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation','sealed equivalence RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation (leaf form)','Leaf <-> Nonempty HodgeRealisation','intake proof is that term; '+AXE)
add(f,N+'SpecZCohomology','IN_DAG','RH.HodgeRealisation.SpecZCohomology (Vendor.Nov02.HodgeRealisation)','door RH.HodgeRealisation.rh_of_hodgeRealisation','(structure) definite SpecZ cohomology spec','dupscan IN_DAG for weil_eq_norm, mk.inj, mk.injEq, mk.sizeOf_spec; structure copied verbatim in Vendor.Nov02')
add(f,N+'specZ_to_hodge','IN_DAG','RH.HodgeRealisation.hodgeRealisation_of_specZCohomology (Vendor.Nov02.HodgeRealisation)','door RH.HodgeRealisation.rh_of_hodgeRealisation','(def) SpecZCohomology embeds in HodgeRealisation (N=H x R, Lorentzian)','same construction by the vendored module header ("N x = H x (+) R, B=(-inner)(+)(square), H=(0,1)"); not fingerprint-checked (def)')
for t in ['weil_eq_norm','mk.inj','mk.injEq','mk.sizeOf_spec']:
    add(f,N+'SpecZCohomology.'+t,'IN_DAG','RH.HodgeRealisation.SpecZCohomology.'+t,'door RH.HodgeRealisation.rh_of_hodgeRealisation','structure field / auto lemma','dupscan IN_DAG (Vendor.Nov02.HodgeRealisation)')
add(f,N+'definite_to_photon','NEW','','sealed door RH.Window.zeta_ne_zero_of_photon_double (hyp. lattice)','definite double => photon double (u=0)','dupscan NEW; '+AXE)
add(f,N+'photon_to_krein','NEW','','sealed door RH.Window.zeta_ne_zero_of_krein_double (hyp. lattice)','photon double => Krein double (Cauchy-Schwarz)','dupscan NEW; '+AXE)
add(f,N+'golden_to_krein','NEW','','sealed door RH.Window.zeta_ne_zero_of_golden_fold (hyp. lattice)','golden fold (phi^-1 contraction) => Krein contraction','dupscan NEW; '+AXE)
add(f,N+'definite_to_square_plus','NEW','','sealed door RH.Window.zeta_ne_zero_of_square_plus_nonneg (hyp. lattice)','definite double => square plus nonneg remainder (R=0)','dupscan NEW; '+AXE)
add(f,N+'leaf_iff_definite_double','NEW','','NEW EQUIVALENCE with RH via sealed door RH.Window.zeta_ne_zero_of_definite_double + leaf_iff_stability','Leaf <-> exists V, W_x g=|V x g|^2 on all windows: all five window doors are tight (equivalent to the leaf)','dupscan NEW; uses sealed Window door; '+AXE)
add(f,N+'cs_of_quad','COPY',FC.replace('RH.Plans.FillM3M7.','RH.Plans.FillM3M7.')+'cs_of_quad','none (Companion WeilTriangle; B1/B6)','Cauchy-Schwarz from a nonneg real quadratic','dupscan COPY_IN_OTHER_INTAKE (FillM3M7, batch B1); also schur_two/quad_nonneg_of_cs are the same inequality')
add(f,N+'weilTriangle_of_pf','COPY',FC+'weilTriangle_of_pf','none (Companion WeilTriangle; B1/B6)','Minkowski for sqrt(W) on pole-free windows from photon-free positivity','dupscan COPY_IN_OTHER_INTAKE (FillM3M7, batch B1)')
add(f,N+'companionUnitary_of_pf_ramanujan','COPY',FC+'companionUnitary_of_pf_ramanujan','none (Companion unitarity; B1/B6)','PFP /\\ RamanujanBound => CompanionUnitary','dupscan COPY_IN_OTHER_INTAKE (FillM3M7, batch B1)')
add(f,N+'companion_root_norm_of_le','NEW','','none (Ihara closure; cf. Ramanujan167.ihara_root_on_circle, different statement)','roots of X^2-aX+p have modulus sqrt p when a^2<=4p','dupscan NEW; '+AXE)
add(f,N+'le_of_companion_root_norm','NEW','','none (Ihara closure)','converse: root of modulus sqrt p forces a^2<=4p','dupscan NEW; '+AXE)
add(f,N+'E8Lines','NEW','','NEW EQUIVALENCE with RH (E8 absorption spectrum)','(def) E8 absorption spectrum lies on the lines Re(s/8) in {1/8,7/8}','def')
add(f,N+'e8Lines_iff_leaf','NEW','','NEW EQUIVALENCE with RH (not in ROUTES.md section 3); built from sealed RH.DLadder.e8_lines_of_rh and rh_strip_of_e8_lines','E8Lines <-> Hub.Leaf','dupscan NEW; '+AXE)
add(f,N+'ConnesPositive','NEW','','sealed equivalence RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH','(def) Connes complex Weil positivity','def')
add(f,N+'e8Lines_iff_connes','NEW','','NEW EQUIVALENCE with RH (glue of two sealed iffs)','E8Lines <-> ConnesPositive (both RH)','dupscan NEW; '+AXE)
add(f,N+'cascade_imp_e8Lines','NEW','','door RH.CascadeBridge.rh_of_cascadeBridge','CascadeBridge puts the E8 spectrum on its lines','dupscan NEW; '+AXE)
add(f,N+'euler_eq_lefschetz_sub_arch','NEW','','none (Riemann-Roch x Companion reading)','chi(g)=2M0^2-W = Lefschetz trace - (1/pi) int ghat^2 k given W=archPart-L','dupscan NEW; algebra; '+AXE)

# ---------------- CCFill
f='plans_2026-11-01/ccfill/CCFill.lean'; N='RH.Thesis.CC.Skel.Fill.'
RT='open statements RH.Thesis.CC.Skel.sonin_trace_identity (N1) / eps_form_bound (N2); CC base-case route photonFree_le_two_of_dominates (NOT live: base case sealed by RH.Stitch.B2.photonFree_le_two)'
add(f,N+'sonTr_family_le','NEW','',RT,'every finite orthonormal Schwartz Sonin family lower-bounds sonTr','dupscan NEW; '+AXE)
add(f,N+'sonTr_eq_zero_of_no_sonin','NEW','',RT,'if the Schwartz Sonin space is {0} then sonTr=0','dupscan NEW; '+AXE)
add(f,N+'eps_form_bound_of_upper','NEW','',RT,'N2 follows from hid and SonTrUpper (pure algebra)','dupscan NEW; '+AXE)
add(f,N+'sonin_trace_identity_of_parts','NEW','',RT,'N1 = finiteness clause + identity clause','dupscan NEW; '+AXE)
add(f,N+'N1_of_M3_M5','NEW','',RT,'N1 is exactly SonTrFinite /\\ SonTrIdentity','Lean-checked (work_scan/agent_B4/t4.lean): conclusion is the sealed Skel.sonin_trace_identity statement, and the converse split also checks; '+AXE)
add(f,N+'N2_of_U','NEW','',RT,'sealed Skel.eps_form_bound follows from SonTrUpper','Lean-checked (t4.lean): SonTrUpper => the sealed eps_form_bound statement; '+AXE)
for d,ro in [('SchwartzSoninInfinite','M1'),('soninL2','L2 Sonin space'),('SchwartzSoninDense','M2 density'),('SonTrFinite','M3'),('SonTrFactorsThroughAutocorr','M4'),('SonTrIdentity','M5'),('SonTrUpper','U (CC Thm 11 content)')]:
    add(f,N+d,'NEW','',RT,'(def) missing lemma as typechecked Prop: '+ro,'def')

# ---------------- ArchSplit
f='plans_2026-11-03/attack_thermal/ArchSplit.lean'; N='AttackThermal.'
HW='intake/raw/plans_2026-11-03/horn_v2/HornWick.lean::RH.Plans.HornWick.Arch.'
RN='none (Wick/elliptic reading of the arch kernel; used by HornWick, batch B6)'
REB=' NOTE: file declares its own `archKernel`, defeq (rfl, t_arch.lean) to RH.Thesis.archKernel; rebase onto it when filing.'
add(f,N+'archKernel','IN_DAG','RH.Thesis.archKernel',RN,'(def) local copy of the arch kernel','Lean-checked: AttackThermal.archKernel = RH.Thesis.archKernel := rfl (work_scan/agent_B4/t_arch.lean)')
add(f,N+'digamma_conj','IN_DAG','Zeta23.digamma_conj / RH.BerryKeating.Heisenberg.digamma_conj (Vendor)',RN,'psi(conj z)=conj psi(z)','dupscan IN_DAG')
add(f,N+'digamma_reflect','CANONICAL','(copy: '+HW+'digamma_reflect, verbatim copy per its header)',RN,'Euler reflection for psi on the strip','dupscan COPY_IN_OTHER_INTAKE; ArchSplit is the standalone source (imports only Mathlib); Mathlib Digamma.lean has no reflection/duplication (grep). '+AXE)
add(f,N+'digamma_dup','SPECIAL_CASE_OF','RH.LPMargin.digamma_duplication (equivalent form)',RN,'Legendre duplication for psi','Lean-checked (work_scan/agent_B4/t5.lean): derived from sealed digamma_duplication by linear_combination; HornWick has a copy')
add(f,N+'re_cot_quarter','CANONICAL','(copy: '+HW+'re_cot_quarter)',RN,'Re cot(pi(1/4+i tau/2)) = 1/cosh(pi tau)','dupscan COPY_IN_OTHER_INTAKE; '+AXE)
add(f,N+'re_log_two','CANONICAL','(copy: '+HW+'re_log_two)',RN,'Re log 2 = log 2','dupscan COPY_IN_OTHER_INTAKE; trivial; '+AXE)
add(f,N+'archKernel_split','NEW','',RN,'k(tau)=Re psi(1/2+i tau)-log 2pi-(pi/2) sech(pi tau)','dupscan NEW (sealed RH.ArchEnclosure.archKernel_split is an unrelated HasSum lemma, same name only); Lean-checked transport to RH.Thesis.archKernel (t_arch.lean);'+REB+' '+AXE)
add(f,N+'ellipticKernel','NEW','',RN,'(def) elliptic kernel of the (2,3,n) ladder','def (copy of EllipticLimit.ellipticKernel per header)')
add(f,N+'ellipticKernel_two','NEW','',RN,'order-2 elliptic kernel = 1/(4 cosh(pi r))','dupscan NEW; '+AXE)
add(f,N+'archKernel_eq_cont_sub_order_two','NEW','',RN,'k = (Gamma_C-type kernel) - 2pi * order-2 elliptic kernel','dupscan NEW; '+AXE)
add(f,N+'archKernelOdd','IN_DAG','RH.LPMargin.archOdd',RN,'(def) odd-sector arch kernel','Lean-checked rfl-unfold equal (t5.lean)')
add(f,N+'archKernelOdd_split','NEW','',RN,'k_odd = k_cont + (pi/2) sech','dupscan NEW; '+AXE)
add(f,N+'archKernelOdd_sub_even','NEW','',RN,'k_odd - k_even = pi sech(pi tau)','dupscan NEW; '+AXE)
add(f,N+'archKernel_even_add_odd','SPECIAL_CASE_OF','RH.LPMargin.arch_split',RN,'k_even + k_odd = 2(Re psi(1/2+i tau) - log 2pi)','Lean-checked (t5.lean): from sealed arch_split + log(2pi)=log 2+log pi')
add(f,N+'archKernel_lt_cont','NEW','',RN,'k < Gamma_C-type kernel (by less than pi/2)','dupscan NEW; '+AXE)
