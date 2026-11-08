exec(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/gen2.py').read())
import csv,re
AXE='compiled in work_scan/build; axioms = propext/Classical.choice/Quot.sound only'
# ---------------- Open
f='plans_2026-10-31/connes_consani/Open.lean'; N='RH.Thesis.CC.Open.'
add(f,N+'photonFree_lt_two','SPECIAL_CASE_OF','RH.Stitch.B2.photonFree_le_two','CC base-case route (NOT live: base case to x<=2 is sealed)','photon-free positivity for 1<x<2','Lean-checked (lean_run_code): example := fun x h1 h2 => RH.Stitch.B2.photonFree_le_two x h1 h2.le; sealed theorem has axioms propext/choice/Quot.sound only. REAL sorry here (moot)')
add(f,N+'θ2','NEW','','CC base-case route (superseded)','(def) rounded-up band constants lambda0(...)+1e-3, float-computed, not rigorous','def')
add(f,N+'BandHyp','NEW','','CC base-case route (superseded)','(def) band concentration of level-17/10 windows','def; sealed Band.photonFree_le_seventeen_tenths (unconditional, checked #check: forall x, 1<x<=17/10 ...) makes it unnecessary')
add(f,N+'band_concentration','NEW','','CC base-case route (superseded by sealed Band.photonFree_le_seventeen_tenths and B2.photonFree_le_two)','BandHyp itself: prolate top-eigenvalue bounds; stated, unproved, unrefuted, no longer needed','REAL sorry (sorryAx); not on any live route')
# ---------------- PhotonFree (window_doors)
f='plans_2026-10-30/window_doors/PhotonFree.lean'
ncomp='NOT COMPILED (imports RiemannHypothesis.TheSwing, PairGramExpansion outside the repo); '
add(f,'leaf_of_thesisRH','IN_DAG','RH.Window.leaf_of_thesisRH','sealed door RH.Window.leaf_of_thesisRH','thesis RH => zeta!=0 on Re>1/2',ncomp+'statement identical modulo namespace (RiemannHypothesis.RiemannHypothesis = RH.Thesis.RiemannHypothesis)')
add(f,'quad_nonneg_of_cs','SPECIAL_CASE_OF','intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean::RH.Plans.Hammer.GalerkinStep.schur_two','none (elementary)','c t^2+2bt+a>=0 for a,c>=0, b^2<=ac','Lean-checked (work_scan/agent_B4/t7.lean): schur_two with beta=-b, y=1. '+ncomp+'elementary part does not need the missing modules')
add(f,'stability_of_photonFree_and_payment','SPECIAL_CASE_OF','RH.Hub.leaf_iff_stability.mp (RH.Hub.leaf_iff_photonFree.mpr hfree)','sealed doors RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree, RH.Hub.leaf_iff_stability','photon-free positivity + CS payment along one photon window => Stability','Lean-checked (lean_run_code): hfree alone gives StabilityHypothesis, hpay/hepos/e are superfluous. '+ncomp+'uses PairGram.weilFormBilinear, which does not exist in the repo, so the statement cannot even be posed in the DAG')
add(f,'zeta_ne_zero_of_photonFree_and_payment','SPECIAL_CASE_OF','RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree','sealed door RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (LIVE-listed door)','zeta!=0 on Re>1/2 from photon-free positivity + payment','Lean-checked (lean_run_code): hfree is exactly PhotonFreePositivity so the door applies directly. '+ncomp+'not a new route')
# ---------------- Lucas
f='plans_2026-10-30/window_doors/Lucas.lean'
LR='none (Fibonacci/golden-matrix arithmetic; cf. door RH.Thesis.Fib.zeta_ne_zero_of_golden_induction)'
add(f,'lucas','NEW','',LR,'(def) Lucas numbers','def; Mathlib has no Lucas sequence (grep Mathlib: only LucasLehmer / lucas_primality)')
add(f,'lucas_eq_dickson','NEW','',LR,'L_k = Dickson_k^{(1,-1)} evaluated at 1','dupscan NEW; lean_leansearch trace-of-Fibonacci-matrix: no hit; '+AXE)
add(f,'golden_char','NEW','',LR,'M^2=M+1 for M=[[1,1],[1,0]]','dupscan NEW; '+AXE)
add(f,'golden_pow_add_two','NEW','',LR,'M^(k+2)=M^(k+1)+M^k','dupscan NEW; '+AXE)
add(f,'trace_golden_pow','NEW','',LR,'trace M^k = Lucas k','dupscan NEW; '+AXE)
add(f,'lucas_eq_trace_frobenius_form','COPY','intake/raw/plans_2026-10-30/window_doors/Lucas.lean::lucas_eq_dickson',LR,'same statement as lucas_eq_dickson (proved by it)','identical statement in the same file; '+AXE)
# ---------------- SquareWave
f='plans_2026-10-31/sonnet_grind/SquareWave.lean'; N='SonnetGrind.SquareWave.'
SR='none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it)'
for t,ro in [('hasSum_odd_log','odd-power log series (log(1+w)-log(1-w))/2'),('cauchy_odd','Dirichlet-test Cauchy for sum e^{i(2k+1)phi}/(2k+1)'),('arg_one_add','arg(1+e^{i phi})'),('arg_one_sub','arg(1-e^{i phi})'),('tendsto_S_pos','Abel limit value pi/4 for 0<phi<pi'),('S_neg','S odd'),('S_periodic','S 2pi-periodic'),('tendsto_S_of_sin_pos','limit for sin phi>0'),('tendsto_S_of_sin_neg','limit for sin phi<0'),('cos_odd_eq','cos((2k+1)th) = (-1)^k sin((2k+1)(pi/2-th))'),('sWP_eq','partial sums rewritten via S'),('squareWaveConverges','square-wave series converges to +-1 away from cos=0')]:
    add(f,N+t,'NEW','',SR,ro,'dupscan NEW; lean_leansearch square-wave partial sums: only generic Fourier series in Mathlib; '+AXE)
# ---------------- Hurwitz (no theorems)
f='plans_2026-10-31/sonnet_grind/Hurwitz.lean'; N='SonnetGrind.'
HR='none (OnoSaad/HeckeOperator hole in the thesis; hurwitzClassNumber def)'
add(f,N+'hurwitzClassNumber','NEW','',HR,'(def) Hurwitz class number by counting reduced forms; certificates by decide +kernel','def; no sealed def (grep Definitions/Theorems/Vendor); 0 theorems; only `example ... := by decide +kernel`; no sorry (the word occurs only in the docstring)')
add(f,N+'kroneckerLHS','NEW','',HR,'(def) Kronecker-Hurwitz LHS','def')
add(f,N+'kroneckerRHS','NEW','',HR,'(def) Kronecker-Hurwitz RHS','def')
# ---------------- ArchFacts
f='plans_2026-10-31/sonnet_grind/ArchFacts.lean'; N='RH.Thesis.SonnetGrind.'
add(f,N+'archKernel_eq_archWeight_sub','IN_DAG','RH.ConnectLeeYang.archKernel_eq (Vendor.Nov01.WeilBridge)','none (support for archKernel growth bounds)','archKernel = archWeight - log pi','dupscan IN_DAG; Lean-checked: RH.ConnectLeeYang.archKernel_eq tau closes the statement (lean_run_code)')
add(f,N+'archKernel_continuous','IN_DAG','RH.ArchEnclosure.continuous_archKernel','none (support)','archKernel continuous','dupscan IN_DAG (Theorems.Thm_RH_ArchEnclosure_continuous_archKernel)')
add(f,N+'archKernel_abs_le_linear','SPECIAL_CASE_OF','RH.ConnectWeil.archKernel_abs_le (Vendor.Nov01.ConnectWeil)','none (support)','|k(tau)| <= C(1+|tau|)','Lean-checked (lean_run_code): C=|k 0|+sum 4/(n+1)^2 from the vendored bound by nlinarith; dupscan: copy also in FourthMoment.lean')
# ---------------- FourthMoment
f='plans_2026-10-31/sonnet_grind/FourthMoment.lean'; N='RH.Thesis.SonnetGrind.'
FM='none (negative result on the CC bathtub base-case route, superseded: base case sealed by B2.photonFree_le_two)'
add(f,N+'archKernel_eq_archWeight_sub','IN_DAG','RH.ConnectLeeYang.archKernel_eq','none (support)','archKernel = archWeight - log pi','dupscan IN_DAG')
add(f,N+'archKernel_continuous','IN_DAG','RH.ArchEnclosure.continuous_archKernel','none (support)','archKernel continuous','dupscan IN_DAG')
add(f,N+'archKernel_abs_le_linear','SPECIAL_CASE_OF','RH.ConnectWeil.archKernel_abs_le (Vendor.Nov01.ConnectWeil)','none (support)','|k(tau)| <= C(1+|tau|)','Lean-checked (lean_run_code, see ArchFacts row)')
add(f,N+'integral_const_Ioc\'','NEW','',FM,'set integral of a constant over Ioc','dupscan NEW; '+AXE)
add(f,N+'piece','NEW','',FM,'indicator-rectangle times continuous function: integrable and its Ioi integral','dupscan NEW; '+AXE)
add(f,N+'params','NEW','',FM,'parameter choice for the counterexample profile','dupscan NEW; '+AXE)
add(f,N+'fourth_moment_no_gain','NEW','',FM,'the 4th-moment constraint does not improve the bathtub bound: a profile with the same mass and 4th moment has arch pairing < M*int_0^{P/M} k + eps','dupscan NEW; '+AXE)
# ---------------- sonnet_grind/Stitch
f='plans_2026-10-31/sonnet_grind/Stitch.lean'; N='RH.Thesis.SonnetGrind.'
add(f,N+'window_hasCompactSupport','IN_DAG','RH.Thesis.CC.window_hasCompactSupport','none (support)','window has compact support','dupscan IN_DAG')
add(f,N+'autocorr_abs_le','NEW','(subsumed in spirit by hammer/StripCS.lean::autocorr_le_edge for even windows; equality of the two strip masses by evenness NOT checked in Lean)','widen_core step (bound on activated comb term) -- weaker/older form','|A_g(t)| <= sqrt(mass of g^2 on [-a,a-t]) * sqrt(mass on [t-a,a]), t>=0','dupscan NEW; Holder (L2) proof; '+AXE)
add(f,N+'autocorr_eq_zero_of_log_lt','COPY','intake/raw/plans_2026-11-03/door_widen/DoorWiden.lean::RH.Plans.DoorWiden.autocorr_eq_zero_of_gt','widen_core (LIVE) -- comb frozen beyond the level','autocorrelation vanishes beyond lag log x','dupscan COPY_IN_OTHER_INTAKE')

# ---------------- Main.lean (generated from dupscan)
MF='intake/raw/plans_2026-10-31/connes_consani/Main.lean'
band=open('intake/raw/plans_2026-10-31/band/Band.lean').read() if False else None

band=open('intake/raw/plans_2026-10-31/band/Band.lean').read()
bdecl=set(re.findall(r'^\s*(?:private\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([^\s(:{\[]+)',band,re.M))
dep={}
for l in open('work_scan/agent_B4/deps_main.out'):
    p=l.rstrip('\n').split('\t')
    if len(p)<3 or p[0]!='DEP': continue
    dep[p[1]]=re.findall(r"RH\.Thesis\.CC\.[^\],\s]+",p[2])
def clos(r):
    s={r};st=[r]
    while st:
        x=st.pop()
        for d in dep.get(x,[]):
            if d not in s: s.add(d);st.append(d)
    return s
used=clos('RH.Thesis.CC.photonFree_le_seven_fifths')|clos('RH.Thesis.CC.photonFree_upto_1_4')
used17=clos('RH.Thesis.CC.photonFree_le_1_7_of_band')
ren={'κ_le':'kappa_le','κ2_le':'kappa2_le','φs_le':'phis_le'}
MR='CC base-case route (NOT live): sealed through band/Band.lean (unit 16); base case x<=2 sealed by RH.Stitch.B2.photonFree_le_two'
for r in csv.reader(open('dag/dupscan.tsv'),delimiter='\t'):
    if r[0]!=MF: continue
    name=r[1]; ln=name.split('.')[-1]
    if not name.startswith('RH.Thesis.CC.'): continue   # window_compact etc listed under Main by name collision
    full='RH.Thesis.CC.'+ln
    if full in used: role='support lemma of the sealed Fourier-side bathtub (photonFree_upto_1_4 / seven_fifths)'
    elif full in used17 or ln in ('photonFree_le_1_7_of_band','arch_nonneg_Q_of_band','numeric_cert2','cell_lower2','tail_lower2'): role='BandHyp-conditional (7/5,17/10] branch, superseded by unconditional sealed Band.photonFree_le_seventeen_tenths'
    else: role='support lemma'
    if r[2]=='IN_DAG':
        m=r[3].split(';')[0].split(' [')[0]
        add('plans_2026-10-31/connes_consani/Main.lean',name,'IN_DAG',m,MR,role,'dupscan IN_DAG (statement fingerprint); '+AXE)
    else:
        bn=ren.get(ln,ln)
        ok = bn in bdecl
        add('plans_2026-10-31/connes_consani/Main.lean',name,'COPY','intake/raw/plans_2026-10-31/band/Band.lean::RH.Thesis.CC.'+('Band.' if False else '')+bn if ok else '',MR,role,('declared in band/Band.lean (filed unit 16); kept private inside Solutions/S_RH_Thesis_CC_photonFree_upto_1_4.lean when used by the sealed tops; ' if full in used else 'declared in band/Band.lean; not carried into a Solution (conditional branch); ')+AXE)

# ---- write TSV
import collections
hdr=['file','theorem','verdict','match','route','role','evidence']
out='dag/triage/B4_widen_stitch.tsv'
seen=set()
with open(out,'w') as fh:
    fh.write('\t'.join(hdr)+'\n')
    for row in R:
        row=[str(x).replace('\t',' ').replace('\n',' ') for x in row]
        fh.write('\t'.join(row)+'\n')
cnt=collections.Counter(r[2] for r in R)
print(len(R),cnt)
# coverage check against dupscan
cov=set((r[0],r[1].split('.')[-1]) for r in R)
batch=__import__('json').load(open('dag/triage/batches.json'))['B4_widen_stitch']
miss=[]
for r in csv.reader(open('dag/dupscan.tsv'),delimiter='\t'):
    if r[0] in batch and (r[0],r[1].split('.')[-1]) not in cov:
        miss.append((r[0].split('/')[-1],r[1]))
print('missing from rows (dupscan theorem names):',len(miss)); print(miss[:60])
