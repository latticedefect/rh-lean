RPS="new door rh_of_primon_stages (feeds sealed RH.Hurwitz.riemannHypothesis_of_zeroFree_limit)"
RTP="new door rh_of_leeYang_ising_approximants (feeds vendored RH.Thesis.Polya.rh_of_realRooted_approximants)"
NONE="none"
AX="axioms [propext, Classical.choice, Quot.sound]"
R={}
def a(file,name,v,m,route,role,ev=""):
    R[(file,name)]=(v,m,route,role,(ev+"; " if ev else "")+AX)
# Proof
P="Proof"
a(P,"asano_contraction","IN_DAG","RH.WeilParity.nonvanishing_of_ratio_bound",NONE,"same statement as sealed ratio engine","Lean: example closed by sealed theorem")
a(P,"lee_yang_induction","IN_DAG","RH.WeilParity.nonvanishing_of_ratio_bound",NONE,"ratio engine g+z*h<>0","Lean: example := RH.WeilParity.nonvanishing_of_ratio_bound")
a(P,"nonvanishing_of_ratio_bound","IN_DAG","RH.WeilParity.nonvanishing_of_ratio_bound",RPS,"induction step engine of asano_general (via lee_yang_induction)","Lean: example closed by sealed theorem; intake chain uses own copy")
a(P,"ne_zero_of_norm_lt","IN_DAG","RH.WeilParity.ne_zero_of_norm_lt",NONE,"triangle-inequality nonvanishing","Lean: Proof.ne_zero_of_norm_lt = RH.WeilParity.ne_zero_of_norm_lt := rfl")
a(P,"blaschke_identity","IN_DAG","RH.WeilParity.blaschke_identity",NONE,"Blaschke identity","Lean: rfl equality of the two constants (Proof.conj is abbrev starRingEnd)")
a(P,"blaschke_norm_le","IN_DAG","RH.WeilParity.blaschke_norm_le",NONE,"Blaschke norm bound","Lean: rfl equality of the two constants")
a(P,"eichler_is_ferromagnetic","IN_MATHLIB","ArithmeticFunction.vonMangoldt_nonneg",NONE,"Lambda>=0 (ferromagnetic sign of Eichler weights)","Lean: example closed by Mathlib lemma")
for n,role in [("blaschke_norm_eq_on_circle","Blaschke equality on |z|=1"),("blaschke_real","real-a Blaschke bound"),("normSq_le_one_of_norm_le_one","elementary norm lemma"),("norm_mul_lt_one","elementary norm lemma"),("base_case_nonvanishing","1+z<>0 for |z|<1 (one-spin Lee-Yang)")]:
    a(P,n,"NEW","",RPS if n in("base_case_nonvanishing",) else NONE,role,"elementary; dupscan NEW; no Mathlib/sealed counterpart found by name search")
a(P,"lee_yang_two_spins","CANONICAL","",RPS+"; generalises sealed RH.LeeYangPrimes.site","two-spin Lee-Yang with complex a, |a|<=1","Lean: sealed RH.LeeYangPrimes.site (real c, c^2<=4) derived from it with z1=z2=w, a=-c/2 (checked); converse false (site allows c>0 only as the diagonal)")
a(P,"lee_yang_three_spins_real","NEW","",NONE,"three-spin special case, superseded by ruelle_core","no use downstream")
a(P,"lee_yang_circle_two_spins","NEW","",NONE,"two-spin zeros on unit circle","uses zeros_on_unit_circle; no downstream use")
a(P,"no_zeros_outside_of_no_zeros_inside","NEW","",RPS,"self-inversive polynomial: no zeros outside from none inside","used by zeros_on_unit_circle")
a(P,"zeros_on_unit_circle","CANONICAL","",RPS,"self-inversive + zero-free inside => zeros on |z|=1 (used by Brandt167/Ising167 circle theorems)","dupscan NEW")
a(P,"uncoupled_nonvanishing","NEW","",RPS,"J=0 case prod(1+z_i)<>0; base of ruelle_core_aux induction","dupscan NEW")
# Full
F="Full"
a(F,"single_edge_nonvanishing","SPECIAL_CASE_OF","Proof::lee_yang_two_spins",NONE,"two-spin edge, real a, |a|<=1 (used by edge_step)","follows from lee_yang_two_spins with a real; file uses it")
a(F,"brandt_ising_nonvanishing_real","NEW","",NONE,"pairwise-edge statement (NOT the full partition function), superseded by ruelle_core","")
a(F,"lee_yang_at_framework_level","COPY","Full::brandt_ising_nonvanishing_real",NONE,"identical statement to brandt_ising_nonvanishing_real; pairwise only","same type, checked from printed statements")
a(F,"uncoupled_base","SPECIAL_CASE_OF","Proof::uncoupled_nonvanishing",NONE,"prod(1+z_i)<>0","same content as uncoupled_nonvanishing (product form)")
# Asano
A="AsanoLemma"
a(A,"exists_unit_aligning","NEW","",RPS,"phase alignment for Asano's lemma","")
a(A,"biaffine_split","NEW","",RPS,"split subset sum over (i,j) membership","")
a(A,"asano_general","CANONICAL","",RPS,"Asano contraction: biaffine nonvanishing on disc^2 => |D|<=|A| and A+Dz<>0 (heart of ruelle_core)","dupscan NEW")
# NSpinFull
N="NSpinFull"
a(N,"ruelle_core","CANONICAL","",RPS+"; also "+RTP,"multivariate Lee-Yang: ferromagnetic Ising Z<>0 on open polydisc (J>=0 symmetric, beta>0)","Lean: expresses sealed predicate RH.LeeYangPrimes.LeeYang (isingZ n J beta); no sealed/Mathlib counterpart (grep of Theorems/Definitions/Vendor; leansearch)")
a(N,"ruelle_core_aux","CANONICAL","",RPS,"strong induction on number of nonzero edges","internal engine of ruelle_core")
a(N,"edge_step","CANONICAL","",RPS,"adding an edge of strength t>=0 preserves Lee-Yang","internal")
a(N,"ruelle_asano_factorization","NEW","",NONE,"ruelle_core restated with prod(1+z) hypothesis","uses ruelle_core")
a(N,"lee_yang_n_spin_ferromagnetic","SPECIAL_CASE_OF","NSpinFull::ruelle_core",NONE,"ruelle_core with redundant J<=1","Lean: closed by ruelle_core (checked)")
a(N,"lee_yang_at_level_167","SPECIAL_CASE_OF","NSpinFull::ruelle_core",NONE,"n=15 instance","Lean: closed by ruelle_core 15 (checked)")
for n,role in [("isingWeight_updateEdge_ij","weight lemma"),("isingWeight_updateEdge_io","weight lemma"),("isingWeight_updateEdge_oj","weight lemma"),("isingWeight_updateEdge_ne","weight lemma"),("updateEdge_comm","edge update"),("updateEdge_symm","edge update"),("updateEdge_nonneg","edge update"),("updateEdge_updateEdge_cancel","edge update"),("isingZ_eq_sum","definition unfold"),("isingZ_zero","n=0"),("ising_weight_empty","weight of empty set"),("ising_weight_le_one","weight<=1"),("ising_weight_pos","weight>0")]:
    a(N,n,"CANONICAL","",RPS if n not in("isingZ_zero","ising_weight_empty","ising_weight_le_one","ising_weight_pos","updateEdge_nonneg") else NONE,"support lemma: "+role,"file-internal support; file whole with ruelle_core")
# BrandtData
Bd="BrandtData"
a(Bd,"B167_threeRegular","NEW","",NONE,"row sums 3 of thesis B167","equal in content to sealed brandt167_row_sum once B167=brandt167 (Ising167.B167_eq_brandt167)")
a(Bd,"B167_eichler_relation","NEW","",NONE,"B*D=D*B^T","same symmetry as sealed brandt167_selfAdjoint but with Eichler weights 6/mass; not a one-liner")
a(Bd,"eichlerWeights_pos","NEW","",NONE,"data fact","")
a(Bd,"orbitA_divisibility","NEW","",NONE,"kernel vector fact (B^2+B-1)v=0","no downstream use")
a(Bd,"orbitA_kernel_ne_zero","NEW","",NONE,"data fact","no downstream use")
# Brandt167
Br="Brandt167"
for n,role in [("B167_pair_sum_range","0<=B_ij+B_ji<=6"),("J167_nonneg","J167>=0"),("J167_le_one","J167<=1"),("J167_symm","J167 symmetric")]:
    a(Br,n,"NEW","",NONE,"data hypothesis of lee_yang_brandt167: "+role,"decide-style on thesis matrix")
a(Br,"isingWeight_compl","CANONICAL","",RPS+"; "+RTP,"complement symmetry of weights (feeds inversion identity isingZ_inv and self-inversivity)","")
a(Br,"isingZ_diag_eq_sum","NEW","",NONE,"diagonal Z as polynomial in z","")
a(Br,"isingZ_diag_self_inversive","NEW","",NONE,"diag Z is self-inversive","")
a(Br,"lee_yang_brandt167","SPECIAL_CASE_OF","NSpinFull::ruelle_core",NONE,"ruelle_core at n=15, J167","Lean: ruelle_core 15 J167 with J167_nonneg/symm")
a(Br,"brandt167_zeros_on_circle","SPECIAL_CASE_OF","Proof::zeros_on_unit_circle",NONE,"zeros of diag Z for J167 lie on |z|=1","from zeros_on_unit_circle + self-inversive + lee_yang_brandt167")
# Ising167
I="Ising167"
a(I,"B167_eq_brandt167","NEW","",NONE,"identifies thesis B167 with sealed RH.Thesis.Ramanujan167.brandt167 (decide +kernel)","bridge between intake and sealed 167 data")
a(I,"B167_apply_eq","NEW","",NONE,"entrywise form of B167_eq_brandt167","")
a(I,"eichler_mass","NEW","",NONE,"eichlerWeights i * mass167 i = 6","links thesis weights to sealed mass167")
a(I,"J167_eq_Jsealed","NEW","",NONE,"J167 = (brandt167 + transpose)/6","")
for n in ["Jmass_symm","Jmass_nonneg","Jsealed_symm","Jsealed_nonneg"]:
    a(I,n,"NEW","",NONE,"coupling hypothesis for the 167 instances","decide +kernel / sealed brandt167_selfAdjoint")
for n,d in [("ising167_ne_zero","Jmass"),("ising167_ne_zero_sealed","Jsealed")]:
    a(I,n,"SPECIAL_CASE_OF","NSpinFull::ruelle_core",NONE,"Lee-Yang for the sealed 167 graph, coupling "+d,"ruelle_core 15 "+d+" (file)")
for n,d in [("ising167_zeros_on_circle","Jmass"),("ising167_zeros_on_circle_sealed","Jsealed")]:
    a(I,n,"SPECIAL_CASE_OF","Proof::zeros_on_unit_circle",NONE,"circle theorem for 167 Ising, coupling "+d,"from ising167_ne_zero + self-inversivity")
a(I,"brandt167_two_circle_theorems","NEW","",NONE,"conjunction: Lee-Yang circle (Jmass) and sealed Ihara circle","second conjunct is sealed brandt167_ihara_rh; first is ising167_zeros_on_circle")
a(I,"ihara_factor_eq_site","NEW","",NONE,"2u^2-lam u+1 = 1-c w+w^2 with w=sqrt2 u, c=lam/sqrt2: Ihara factor is the sealed LeeYangPrimes.site shape","algebraic identity; ties to sealed RH.LeeYangPrimes.site")
a(I,"ramanujan_iff_site","NEW","",NONE,"lam^2<=8 iff (lam/sqrt2)^2<=4 (Ramanujan = site hypothesis)","elementary")
a(I,"ihara_rh_of_leeYang_site","IN_DAG","RH.Thesis.Ramanujan167.ihara_root_on_circle",NONE,"Ihara roots on circle from sealed site","Lean: example closed by sealed ihara_root_on_circle (same statement); the intake PROOF (via sealed RH.LeeYangPrimes.site) is the only new content")
a(I,"brandt167_ihara_rh_via_site","IN_DAG","RH.Thesis.Ramanujan167.brandt167_ihara_rh",NONE,"re-derivation of sealed Ihara RH at 167","Lean: rfl equality with sealed constant")
a(I,"ising167_centered_zeros_real","SPECIAL_CASE_OF","LeeYangFamily::wZ_zeros_real",RTP,"level-167 centered approximant is real-rooted","wZ_zeros_real with n=15, Jmass, omega=1")
# LeeYangFamily
L="LeeYangFamily"
a(L,"isingZ_inv","CANONICAL","",RPS+"; "+RTP,"inversion identity Z(z)=prod z * Z(1/z)","copied from thesis RHClose/LeeYangDoor.lean")
a(L,"isingZ_ne_zero_of_norm_gt_one","CANONICAL","",RPS+"; "+RTP,"Lee-Yang outside the polydisc","ruelle_core + isingZ_inv")
a(L,"norm_wFug","NEW","",RTP,"|e^{i sigma w t}| = exp(-sigma w Im t)","")
a(L,"wZ_zeros_real","CANONICAL","",RTP,"every zero of centered Ising approximant wZ is real (finite-volume Newman)","uses ruelle_core for Im t>0 and isingZ_ne_zero_of_norm_gt_one for Im t<0")
a(L,"wZ_differentiable","NEW","",RTP,"wZ entire","")
a(L,"wZ_eq_sum","NEW","",NONE,"wZ is the Fourier transform of a positive atomic measure","")
a(L,"rh_of_leeYang_ising_approximants","CANONICAL","",RTP,"DOOR (RH): Xi is locally uniform limit of centered ferromagnetic Ising partition functions => RH","hypotheses listed in .md; RH-strength hconv")
a(L,"rh_of_xiIsLeeYangLimit","SPECIAL_CASE_OF","LeeYangFamily::rh_of_leeYang_ising_approximants",RTP,"DOOR (RH) with hypothesis packaged as XiIsLeeYangLimit","unpacks the existential")
a(L,"rh_of_leeYang_ising_diagonal","SPECIAL_CASE_OF","LeeYangFamily::rh_of_leeYang_ising_approximants",RTP,"DOOR (RH), omega=1 diagonal case","one line")
a(L,"exists_ne_zero_of_isOpen","NEW","",NONE,"identity theorem helper","")
a(L,"realRooted_limit_realZeros","NEW","",NONE,"Newman closure: nonzero locally uniform limit of real-rooted entire functions is real-rooted (sealed Hurwitz on two half planes)","uses sealed RH.Hurwitz.hurwitz_ne_zero")
a(L,"leeYang_limit_realZeros","SPECIAL_CASE_OF","LeeYangFamily::realRooted_limit_realZeros",NONE,"closure for wZ limits","one line from realRooted_limit_realZeros + wZ_zeros_real")
# Primon
Pf="PrimonFerromagnet"
a(Pf,"norm_primeFugacity","CANONICAL","",RPS,"|p^(1/2-s)|=p^(1/2-Re s)","")
a(Pf,"primonZ_ne_zero_of_half_lt_re","CANONICAL","",RPS,"coupled primon stage zero-free on Re s>1/2 (ruelle_core); the zero-freeness input of rh_of_primon_stages","p_i real >1, not necessarily prime")
a(Pf,"primonZ_ne_zero_of_re_lt_half","CANONICAL","",NONE,"zero-free on Re s<1/2","isingZ_ne_zero_of_norm_gt_one")
a(Pf,"primonZ_zero_re","CANONICAL","",NONE,"zeros of primonZ lie on Re s=1/2 (critical-line theorem for finite primon ferromagnets)","not RH: finite stages only")
a(Pf,"primonZ_zero_coupling","NEW","",NONE,"J=0: primonZ = prod(1+p^(1/2-s))","")
a(Pf,"free_gas_zero_re_half","SPECIAL_CASE_OF","PrimonFerromagnet::primonZ_zero_re",NONE,"finite free gas zeros on Re s=1/2","J=0")
# PrimonStages
a("PrimonStages","primeFugacity_eq_wFug","NEW","",NONE,"prime fugacity = t-plane wFug (s-plane/t-plane dictionary)","")
a("PrimonStages","primonZ_differentiable","NEW","",RPS,"primonZ entire in s","")
a("PrimonStages","rh_of_primon_stages","CANONICAL","",RPS,"DOOR (RH): coupled primon stages -> L analytic on Re>1/2, L(2)<>0, L vanishes at zeta zeros => RH","one-line instance of sealed RH.Hurwitz.riemannHypothesis_of_zeroFree_limit; hypotheses in .md")
# RealZeroDoor
Z="RealZeroDoor"
def pol(n,route=RTP): a(Z,n,"IN_DAG","RH.Thesis.Polya."+n,route,"Xi/real-zero door plumbing","Lean: example closed by vendored Vendor.Nov01.Polya theorem (checked)")
for n in ["toT_continuous","affine_inverse","toT_im","xiLine_toT","xi_two_ne_zero","xi_eq_zero_of_zeta_zero"]: pol(n)
a(Z,"rh_of_realRooted_approximants","IN_DAG","RH.Thesis.Polya.rh_of_realRooted_approximants",RTP,"real-zero door (RH)","Lean: closed by vendored Polya door after xiLine=Polya.xiLine (checked)")
a(Z,"xi_differentiable","IN_DAG","RH.Thesis.Xi.xi_differentiable","none","xi facts","Lean: example closed")
a(Z,"xi_zero_iff","IN_DAG","RH.Thesis.Xi.xi_zero_iff","none","xi facts","Lean: example closed")
a(Z,"xi_zero","IN_DAG","RH.Thesis.Xi.xi_zero","none","xi facts","Lean: example closed")
a(Z,"xi_one","IN_DAG","RH.Thesis.Xi.xi_one","none","xi facts","Lean: example closed")
a(Z,"xi_eq_completed","IN_DAG","RH.Thesis.Xi.xi_eq_completed","none","xi facts","Lean: example closed")
a(Z,"rh_of_realRooted_polynomials","SPECIAL_CASE_OF","RH.Thesis.Polya.rh_of_realRooted_approximants",RTP,"door (RH) for real-rooted polynomials","Lean: one line (Polynomial.differentiable) checked")
a(Z,"rh_of_deBruijn_sequence","SPECIAL_CASE_OF","RH.Thesis.Polya.rh_of_realRooted_approximants_smul",RTP,"door (RH) for de Bruijn-Newman sequence H t_k","Lean: one line checked")
a(Z,"rh_iff_realRooted_approximants","NEW","","real-zero door (equivalence)","RH <-> exists real-rooted entire approximants of xiLine","converse direction of sealed Polya door; no sealed iff found")
a(Z,"zeros_on_circle","CANONICAL","","real-zero door (Lee-Yang class)","Lee-Yang + self-inversive => zeros on circle","COPY exists in doors/door3/Door3.lean (B8); this file is the superset (keeps sealed-site wiring)")
a(Z,"realZeros_of_leeYang","CANONICAL","",RTP+" and siteProd route","Lee-Yang polynomial in e^{i sigma t} has real zeros","COPY in Door3.lean (B8)")
a(Z,"rh_of_leeYang_approximants","CANONICAL","",RTP+" and siteProd route","DOOR (RH): Lee-Yang approximants P_k(e^{i sigma_k t}) -> xiLine","COPY in Door3.lean (B8); needs Polya vendored door")
a(Z,"siteProd_differentiable","CANONICAL","","siteProd route","siteProd entire","")
a(Z,"siteProd_LY","CANONICAL","","siteProd route (uses sealed RH.LeeYangPrimes.prod_sites)","siteProd is Lee-Yang on the open disc","Lean-checked: statement is sealed prod_sites for the function prod(1-c z+z^2)")
a(Z,"siteProd_SI","CANONICAL","","siteProd route","siteProd self-inversive","")
a(Z,"siteProd_realZeros","CANONICAL","","siteProd route","siteProd(e^{i sigma t}) has real zeros","")
a(Z,"rh_of_siteProd_approximants","CANONICAL","","DOOR (RH) sibling of sealed RH.LeeYangHurwitz door, but through the t-plane real-zero door","products of squeezed sites -> xiLine locally uniformly => RH","not subject of sealed stages_not_tendsto_xi (different convergence), not checked")
# XiHub
H="XiHub"
for n,m in [("xi_differentiable","RH.Thesis.Xi.xi_differentiable"),("xi_zero_iff","RH.Thesis.Xi.xi_zero_iff"),("xi_zero","RH.Thesis.Xi.xi_zero"),("xi_one","RH.Thesis.Xi.xi_one"),("xi_eq_completed","RH.Thesis.Xi.xi_eq_completed"),("xi_two_ne_zero","RH.Thesis.Polya.xi_two_ne_zero"),("xi_eq_zero_of_zeta_zero","RH.Thesis.Polya.xi_eq_zero_of_zeta_zero")]:
    a(H,n,"IN_DAG",m,"none","xi facts","Lean: example closed (checked in XiHub-only scratch)")
a(H,"affine_inverse","NEW","","none","affine inverse for toT written inline","XiHub version has no toT; sealed Polya.affine_inverse is the same fact with toT")
a(H,"affine_inverse_im","NEW","","none","Im of the affine map","same as Polya.toT_im with toT unfolded")
a(H,"re_one_half_add_mul_I","NEW","","none","Re(1/2+tI)=1/2-Im t","elementary")
a(H,"xiLine_differentiable","IN_DAG","RH.Thesis.Polya.xiLine (differentiable)","none","xiLine entire","Lean: derived from Xi.xi_differentiable and Polya.xiLine_eq_xi (checked); also COPY in Jensen, FillDeBruijn")
a(H,"zeta_eq_zero_of_xi_zero","SPECIAL_CASE_OF","RH.Thesis.Xi.xi_zero_iff","none","xi zero => zeta zero","Lean: ((xi_zero_iff s).1 h).1 (checked)")
a(H,"xi_door_hyps","NEW","","RH.Hurwitz.riemannHypothesis_of_zeroFree_limit (hypotheses with L=xi)","packages hL, hL2, hLzeta for L=xi","composition of sealed Xi facts")
a(H,"riemannHypothesis_of_zeroFree_xi_limit","SPECIAL_CASE_OF","RH.Hurwitz.riemannHypothesis_of_zeroFree_limit","sealed Hurwitz door with L:=xi","DOOR (RH): zero-free analytic F_k -> xi locally uniformly on Re>1/2","Lean: one line with xi facts (checked)")
a(H,"zeroFree_xi_limit_iff","NEW","","equivalence with RH","RH <-> exists zero-free F_k -> xi on Re>1/2","reverse direction not in sealed set")
a(H,"riemannHypothesis_iff_xiLine_real_zeros","NEW","","equivalence with RH","RH <-> xiLine zeros real","dupscan NEW")
a(H,"leaf_iff_xiLine_real_zeros","NEW","","equivalence with RH.Hub.Leaf","Leaf <-> xiLine zeros real","dupscan NEW")
a(H,"leaf_iff_xi_zeroFree","NEW","","equivalence with RH.Hub.Leaf","Leaf <-> xi zero-free on Re>1/2","dupscan NEW")
a(H,"leaf_iff_xi_zeros_on_line","NEW","","equivalence with RH.Hub.Leaf","Leaf <-> xi zeros on Re=1/2","dupscan NEW")
# Composites
C="Composites"
SD="sealed RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages"
a(C,"leaf_of_leeYang_stages","SPECIAL_CASE_OF","RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages",SD,"DOOR (Leaf) of the Lee-Yang stage door","Lean: leaf_iff_mathlibRH.2 (sealed door) (checked)")
a(C,"photonFree_of_leeYang_stages","SPECIAL_CASE_OF","Composites::leaf_of_leeYang_stages",SD,"DOOR (PhotonFreePositivity)","leaf_iff_photonFree.1; COPY exists in scan/check_feeds.lean")
a(C,"stability_of_leeYang_stages","SPECIAL_CASE_OF","Composites::leaf_of_leeYang_stages",SD,"DOOR (StabilityHypothesis)","leaf_iff_stability.1")
a(C,"widenCore_of_leeYang_stages","SPECIAL_CASE_OF","Composites::photonFree_of_leeYang_stages",SD+" -> OPEN RH.Stitch.TransferStep.widen_core","discharges the live open input widen_core from the stage hypotheses","Lean: axioms trio (checked); composition via sealed widen_core_iff")
a(C,"widen_core_iff_riemannHypothesis","SPECIAL_CASE_OF","RH.Stitch.riemannHypothesis_of_widen_core","equivalence of open widen_core with RH","widen_core hypothesis (all n) <-> RH","forward is sealed RH.Stitch.riemannHypothesis_of_widen_core; reverse via sealed Hub + widen_core_iff")
a(C,"L_ne_zero_of_stages","SPECIAL_CASE_OF","RH.Hurwitz.ne_zero_of_zeroFree_limit",SD,"limit L zero-free on Re>1/2 under stage hypotheses","one line from sealed Hurwitz + stage_ne_zero")
# BC
b="BCGNS"
a(b,"gns_sq_norm","NEW","","none (spec test)","norm identity in Mathlib's GNS space","thin wrapper over Mathlib PositiveLinearMap.preGNS_norm_sq")
a(b,"exists_sqNorm_iff_nonneg","NEW","","none (spec test)","B(w,w)>=0 iff B(w,w)=||Uw||^2 for some Hilbert U","")
b="BCPartition"
a(b,"bcWeight_eq","NEW","","none","weight = 1/(n+1)^beta","elementary")
a(b,"bcZ_summable_iff","SPECIAL_CASE_OF","Mathlib Real.summable_nat_rpow_inv","none","trace-class threshold beta>1","uses the Mathlib p-series lemma")
a(b,"not_summable_of_le_one","SPECIAL_CASE_OF","BCPartition::bcZ_summable_iff","none","","")
a(b,"bcZ_eq_tsum_nat","SPECIAL_CASE_OF","Mathlib Real.summable_nat_rpow_inv / tsum shift","none","Z(beta)=sum 1/n^beta","reindexing")
a(b,"bcZ_eq_zeta","SPECIAL_CASE_OF","Mathlib zeta_eq_tsum_one_div_nat_cpow","none","Z(beta)=zeta(beta), beta>1","Mathlib lemma + cast; one-line not verified")
a(b,"bcZ_residue","SPECIAL_CASE_OF","Mathlib riemannZeta_residue_one","none","(beta-1)Z(beta)->1","restriction of Mathlib residue to the real ray; not proved one-line by me")
a(b,"bcZ_tendsto_atTop","NEW","","none","Z(beta)->infinity as beta->1+","")
a(b,"bc_local_factor","SPECIAL_CASE_OF","Mathlib tsum_geometric_of_lt_one","none","local bosonic factor","geometric series")
a(b,"bcEuler","IN_MATHLIB","riemannZeta_eulerProduct","none","Euler product for zeta","Lean: bcEuler h closes riemannZeta_eulerProduct goal and vice versa (checked)")
a(b,"norm_prime_cpow_lt_one","NEW","","none","|p^(-s)|<1","elementary")
a(b,"one_add_eq_div","NEW","","none","1+x=(1-x)^-1/(1-x^2)^-1","elementary")
a(b,"fermiGas_tendsto","NEW","","none","prod(1+p^-s) -> zeta(s)/zeta(2s), Re s>1","corollary of Mathlib Euler product; leansearch for the (1+p^-s) product found nothing")
a(b,"primes_gas_summable_iff","SPECIAL_CASE_OF","Mathlib Nat.Primes.summable_rpow","none","sum p^-sigma converges iff sigma>1","Lean: closed by Nat.Primes.summable_rpow + linarith (checked)")
b="BCSpec"
a(b,"lam_nonneg","NEW","","open widen_core (reformulation)","Lambda(n)/sqrt n >= 0","uses Mathlib vonMangoldt_nonneg")
a(b,"lamSum_nonneg","NEW","","open widen_core (reformulation)","S_x>=0","")
a(b,"primeComb_eq_diag","NEW","","open widen_core (reformulation)","rfl: prime comb = sum lam_n * autocorr","rfl")
a(b,"window_continuous","COPY","RH.Plans.FillM3M7.win_cont / Companion.isWindow_continuous","none","window is continuous","dupscan; choose one canonical in the B-batch owning those files")
a(b,"window_compact","IN_DAG","RH.Thesis.CC.window_hasCompactSupport","none","window has compact support","dupscan IN_DAG (Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport)")
a(b,"int_shift","NEW","","none","integrability of shifted products","")
a(b,"sqDist_eq","NEW","","open widen_core (reformulation)","||g - tau_t g||^2 = 2A(0)-2A(t)","")
a(b,"autocorr_posDef","NEW","","none","autocorrelation is positive definite (Gram matrix PSD)","not the same as sealed throat_posDef (different kernel)")
a(b,"dirichlet_nonneg","NEW","","none","Dirichlet form >=0","")
a(b,"primeComb_eq_dirichlet","NEW","","open widen_core (reformulation)","primeComb = S_x A(0) - D_x/2","")
a(b,"weilForm_eq_dirichlet","NEW","","open widen_core (reformulation)","weilForm = remainder + D_x","identity")
a(b,"weilForm_nonneg_iff_dominance","NEW","","open widen_core: equivalent reformulation of its conclusion at (x,g)","0<=weilForm <-> 2 S_x A(0) <= 2 M0^2 + arch + D_x","exact residual inequality; does not prove it")
a(b,"weilForm_ge_remainder","NEW","","none (negative result about BC-only squares)","weilForm >= remainder","")
b="BCLeeYang"
a(b,"primeFugacity_eq_bc","NEW","","none","prime fugacity = p^{-(s-1/2)}","")
a(b,"primonZ_zero_eq_bcFermi","SPECIAL_CASE_OF","PrimonFerromagnet::primonZ_zero_coupling","none","J=0 primonZ in BC form","")
a(b,"prod_primesOn","NEW","","none","product over Fin S.card of primesOn = product over S","")
a(b,"primeGas_zero_re","SPECIAL_CASE_OF","PrimonFerromagnet::primonZ_zero_re","none","finite prime gas zeros on Re s=1/2","primonZ_zero_re at p=primesOn S")
a(b,"fermiGas_tendsto_lee_yang","SPECIAL_CASE_OF","BCPartition::fermiGas_tendsto","none","shifted limit prod(1+p^{1/2-s}) -> zeta(s-1/2)/zeta(2s-1), Re s>3/2","substitution s -> s-1/2 (local statement fermiGas_tendsto' inside)")
a(b,"fermiGas_tendsto_lee_yang.fermiGas_tendsto'","COPY","BCPartition::fermiGas_tendsto","none","local copy","same statement as BCPartition.fermiGas_tendsto")
a(b,"fermiGas_limit_ne_zero","NEW","","none","limit nonzero for Re s>3/2","")
a(b,"primon_fugacity_summable_iff","SPECIAL_CASE_OF","Mathlib Nat.Primes.summable_rpow","none","sum p^{1/2-sigma} converges iff sigma>3/2","same one-line as primes_gas_summable_iff")
seen=set();rows=[]
for l in open('ax.tsv'):
    m,n,k,ax=l.rstrip('\n').split('\t')
    if k!='thm' or 'RealCoupling' in n or (m,n) in seen: continue
    seen.add((m,n)); short=m.split('.')[-1]
    nm=n.split('.')[-1] if not n.endswith("fermiGas_tendsto'") else "fermiGas_tendsto_lee_yang.fermiGas_tendsto'"
    key=(short,nm)
    if key not in R: print("MISSING",key); continue
    v,mt,rt,ro,ev=R[key]
    if "sorry" in ax: ev+="; SORRY"
    if v=="NEW" and not mt: mt=""
    f={"RealZeroDoor":"connect_leeyang/RealZeroDoor.lean","XiHub":"connect_leeyang/XiHub.lean","Composites":"connect_leeyang/Composites.lean"}.get(short) or (("bostconnes/" if short.startswith("BC") else "ruelle/")+short+".lean")
    rows.append((f,n,v,mt,rt,ro,ev))
import collections
with open('../../dag/triage/B7_ruelle_leeyang.tsv','w') as o:
    o.write("file\ttheorem\tverdict\tmatch\troute\trole\tevidence\n")
    for r in sorted(rows): o.write("\t".join(x.replace("\t"," ") for x in r)+"\n")
print(len(rows),collections.Counter(r[2] for r in rows))
