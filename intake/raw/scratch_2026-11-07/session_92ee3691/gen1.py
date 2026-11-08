# part 1: hand-written rows for non-Main files. rows: (file, theorem, verdict, match, route, role, evidence)
R=[]
P='intake/raw/'
def add(f,t,v,m,r,ro,e): R.append((P+f,t,v,m,r,ro,e))

LIVE='widen_core (LIVE input; door RH.Stitch.riemannHypothesis_of_widen_core)'
AXE='compiled in work_scan/build; axioms = propext/Classical.choice/Quot.sound only'

# ---------------- WidenCoreHammer
f='plans_2026-11-05/hammer/WidenCoreHammer.lean'; N='RH.Plans.Hammer.WidenCoreHammer.'
add(f,N+'hole','IN_DAG','RH.Stitch.TransferStep.widen_core',LIVE,'the live open input restated verbatim, closed by sorry','dupscan IN_DAG (same fingerprint); lean_run_code: example := RH.Stitch.TransferStep.widen_core n hn h checks; REAL sorry (sorryAx) = the open input itself')
add(f,N+'hole_two','SPECIAL_CASE_OF','RH.Stitch.TransferStep.widen_core (n=2)',LIVE+' at n=2','first rung of widen_core: PFLevel 2 -> W_2>=0 on pole-free level-3 windows','lean_run_code: example from widen_core 2 le_rfl (casts by norm_num/simpa) checks; REAL sorry (sorryAx)')
# ---------------- WidenTwo
f='plans_2026-11-05/hammer/WidenTwo.lean'; N='RH.Plans.Hammer.WidenTwo.'
add(f,N+'K2','NEW','',LIVE+' at n=2','(def) n=2 kernel: archKernel minus sqrt2*log2*cos(tau log2)','def; same def repeated in WidenTwoQ/WidenTwoTail (rfl-checked in work_scan/agent_B4/t2.lean)')
add(f,N+'primeComb_two','NEW','',LIVE+' at n=2','prime comb at x=2 is the single term (log 2/sqrt 2)*A_g(log 2)','dupscan NEW; lean_local_search/sealed-name grep: no primeComb_two; '+AXE)
add(f,N+'weilForm_two_fourier','NEW','',LIVE+' at n=2','exact Fourier form of the n=2 rung: W_2(g)=(1/pi) int_0^inf ghat^2 K2 on pole-free level-3 windows','dupscan NEW; sealed-name grep none; '+AXE)
add(f,N+'widenCore_two_iff','NEW','',LIVE+' at n=2','RECASTS widen_core(n=2) as the sign of that integral; with sealed widen_core_iff this says PFLevel 3 <-> integral>=0 (does not close it)','Lean-checked: work_scan/agent_B4/t2.lean pf3_iff : PFLevel 3 <-> forall pole-free level-3 g, 0<=int ghat^2 K2 (via widen_core_iff + this theorem); '+AXE)
# ---------------- WidenTwoQ
f='plans_2026-11-05/hammer/WidenTwoQ.lean'; N='RH.Plans.Hammer.WidenTwoQ.'
add(f,N+'K2','COPY','intake/raw/plans_2026-11-05/hammer/WidenTwo.lean::RH.Plans.Hammer.WidenTwo.K2',LIVE+' at n=2','(def) same K2','rfl-checked equal to WidenTwo.K2 (t2.lean)')
add(f,N+'rung_two_Q','NEW','',LIVE+' at n=2','removes the pole constraint: pole-free level-3 g = h/4-h\'\', so the n=2 integral equals int hhat^2 (tau^2+1/4)^2 K2 over ALL level-3 h','dupscan NEW; Lean-checked: t2.lean pf3_iff_Q : PFLevel 3 <-> forall level-3 windows h, 0<=int hhat^2 (tau^2+1/4)^2 K2 (uses this + DoorWiden.isWindow_Hop/poleMoment_Hop + sealed exists_Qpre, cosTransform_Q); '+AXE)
# ---------------- WidenTwoTail
f='plans_2026-11-05/hammer/WidenTwoTail.lean'; N='RH.Plans.Hammer.WidenTwoTail.'
add(f,N+'K2','COPY','intake/raw/plans_2026-11-05/hammer/WidenTwo.lean::RH.Plans.Hammer.WidenTwo.K2',LIVE+' at n=2','(def) same K2','same definition text as WidenTwo.K2')
add(f,N+'partial_24','NEW','',LIVE+' at n=2','numeric: first 20 terms of the k-series at tau=24 sum >= 6.4','dupscan NEW; norm_num; '+AXE)
add(f,N+'k_24','NEW','',LIVE+' at n=2','archKernel 24 >= 1.01 (from sealed archKernel_ge_partial + archKernel_zero_gt2)','dupscan NEW; '+AXE)
add(f,N+'sqrt2_log2_lt','NEW','',LIVE+' at n=2','numeric: sqrt2*log2 < 0.99','dupscan NEW; '+AXE)
add(f,N+'K2_tail','NEW','',LIVE+' at n=2','K2(tau) >= 0.02 for tau >= 24: the tail of the n=2 integrand is positive; with sealed archKernel_zero_lt_sharp (k(0)<-5.356, so K2(0)<0, Lean-checked) the whole difficulty is the head [0,24)','dupscan NEW; uses sealed archKernel_mono; '+AXE)
# ---------------- WidenDilate (superseded)
f='plans_2026-11-05/hammer/WidenDilate.lean'; N='RH.Plans.Hammer.WidenDilate.'
for t,ro in [('weilForm_dilate','exact W of a stretched window from sealed dilation lemmas'),('weilForm_step_eq','W_n(g)=lambda*(stretched form of h=g(lambda.)), lambda=log(n+1)/log n'),('arch_drop','archKernel(u/lambda)<=archKernel u: dilation lowers arch energy (obstruction)')]:
    add(f,N+t,'COPY','intake/raw/plans_2026-11-05/hammer/WidenHammer.lean::RH.Plans.Hammer.WidenHammer.'+t,'widen_core dilation reformulation (LIVE input)',ro,'dupscan COPY_IN_OTHER_INTAKE; WidenHammer is a strict superset of this file (adds DilationStep, widen_iff_dilation)')
# ---------------- WidenHammer
f='plans_2026-11-05/hammer/WidenHammer.lean'; N='RH.Plans.Hammer.WidenHammer.'
add(f,N+'weilForm_dilate','CANONICAL','(copy: WidenDilate.weilForm_dilate)','widen_core dilation reformulation (LIVE input)','exact W of a stretched window h(./lambda) from sealed dilation lemmas','dupscan: identical to WidenDilate copy; sealed-name grep: no dilate lemma for weilForm; '+AXE)
add(f,N+'weilForm_step_eq','CANONICAL','(copy: WidenDilate.weilForm_step_eq)','widen_core dilation reformulation (LIVE input)','W_n(g)=lambda*(stretched form of h=g(lambda.)), lambda=log(n+1)/log n, n>=2, g pole-free level n+1','uses sealed weilForm_succ_eq; '+AXE)
add(f,N+'arch_drop','CANONICAL','(copy: WidenDilate.arch_drop)','widen_core dilation reformulation (LIVE input)','archKernel(u/lambda)<=archKernel u for lambda>=1: dilation lowers arch energy (obstruction side)','one-line from sealed archKernel_mono; '+AXE)
add(f,N+'DilationStep','NEW','','widen_core dilation reformulation (LIVE input)','(def) averaged residual of the dilation route at step n','def')
add(f,N+'widen_iff_dilation','NEW','','widen_core dilation reformulation (LIVE input)','widen_core at n  <->  DilationStep n : exact, "no loss, no gain" (reformulation, not a reduction)','dupscan NEW; '+AXE)
# ---------------- WidenEps
f='plans_2026-11-05/hammer/WidenEps.lean'; N='RH.Plans.Hammer.WidenEps.'
add(f,N+'abs_primeCos_le','NEW','','widen_core dilation route (obstruction analysis)','|P_{lam,y}(tau)| <= sum_{n<=y} Lambda(n)/sqrt n','dupscan NEW; '+AXE)
add(f,N+'kernel_ineq_eventually_eps','NEW','','widen_core dilation route (obstruction analysis)','the no-go is an eps=0 knife edge: for eps>0 the stretched kernel eventually dominates (1-eps)*original at large tau','dupscan NEW; uses sealed ArchLogSharp bounds; '+AXE)
add(f,N+'kernel_ineq_fails_at_zero','NEW','','widen_core dilation route (obstruction analysis)','at tau=0 the pointwise comparison fails for every eps>=0 and every stretch when Lambda(n+1)>0 (pointwise kernel domination is dead at both ends)','dupscan NEW; uses sealed archKernel_zero_lt_sharp; '+AXE)
# ---------------- WidenKernelNoGo
f='plans_2026-11-05/hammer/WidenKernelNoGo.lean'; N='RH.Plans.Hammer.WidenKernelNoGo.'
add(f,N+'kernel_ineq_not_eventually_lam','NEW','generalises sealed RH.Thesis.GoldenNotEventually.kernel_ineq_not_eventually','widen_core dilation route (refutes a PROOF STRATEGY, not widen_core)','golden no-go for ANY stretch lam>1 and y>=2: pointwise kernel domination of the stretched step fails eventually','Lean-checked (work_scan/agent_B4/t1.lean): sealed kernel_ineq_not_eventually follows from this at lam=goldenRatio, y=x^phi; '+AXE)
add(f,N+'widen_step_kernel_fails','SPECIAL_CASE_OF','RH.Plans.Hammer.WidenKernelNoGo.kernel_ineq_not_eventually_lam (lam=log(n+1)/log n, y=n+1)','widen_core dilation route (refutes a PROOF STRATEGY, not widen_core)','the integer step of widen_core cannot be proved by pointwise kernel domination','3-line proof from the lam theorem in the same file; '+AXE)
# ---------------- StripCS
f='plans_2026-11-05/hammer/StripCS.lean'; N='RH.Plans.Hammer.StripCS.'
add(f,N+'autocorr_le_edge','CANONICAL','(related: sonnet_grind/Stitch.lean::autocorr_abs_le, same bound for t>=0 as a product of two strip masses)','widen_core step: bounds the activated comb term 2*Lambda(n)/sqrt n*A_g(log n) (see WidenPrime.WidenStep)','|A_g(t)| <= mass of g^2 in the edge strip [t-a,a] for even window of level x (a=log x/2)','dupscan NEW; sealed-name grep none; '+AXE)
# ---------------- GalerkinStep
f='plans_2026-11-05/hammer/GalerkinStep.lean'; N='RH.Plans.Hammer.GalerkinStep.'
add(f,N+'schur_two','NEW','','tool for RH.ConnectWeil.riemannHypothesis_of_matrices / widenCore_of_galerkin (PFMat); attached to no route','2x2 Schur step: m x^2-2 beta x y+c y^2>=0 when m,c>=0, beta^2<=mc','dupscan NEW; lean_leansearch: Mathlib has discrim_le_zero (converse direction only); '+AXE)
add(f,N+'galerkin_nonneg','NEW','','tool for RH.ConnectWeil.riemannHypothesis_of_matrices / widenCore_of_galerkin (PFMat); attached to no route','Galerkin positivity: Q v>=m|v|^2, Q r>=c|r|^2, |B v r|<=beta|v||r|, beta^2<=mc => Q(v+r)>=0','dupscan NEW; '+AXE)
# ---------------- ResonanceStrip
f='plans_2026-11-05/hammer/ResonanceStrip.lean'; N='RH.Plans.Hammer.ResonanceStrip.'
for t,ro in [('completedRiemannZeta_eq_zero','Lambda vanishes at every nontrivial zero of zeta'),('zeta_resonance_strip','every zeta-resonance rho/2 of the modular-surface scattering matrix has 0<Re<1/2, on or off the line'),('denom_ne_zero_of_half_le_re','Lambda(2s)!=0 for Re s>=1/2, s!=1/2: the squeeze half-plane is resonance-free unconditionally'),('resonance_left_of_half','a zeta-resonance at s!=1/2 has Re s<1/2'),('casimir_re_pos','Re(rho(1-rho))>0 for every nontrivial zero'),('casimir_ne_photon','a zero\'s Casimir is nonzero (never the photon\'s 0)')]:
    add(f,N+t,'NEW','','none (obstruction for the surface-spectrum squeeze, RH.LPMargin.phi; no door)',ro,'dupscan NEW; sealed-name grep casimir*/LPMargin*: no statement match; '+AXE)
# ---------------- WidenPrime
f='plans_2026-11-03/widen_prime/WidenPrime.lean'; N='RH.Plans.WidenPrime.'; C='intake/raw/plans_2026-11-03/companion/Companion.lean::RH.Plans.Companion.'
part0=[('Hn_apply','simp lemma heckeW as linear map'),('Hn_comm','Hecke translation sums commute'),('Fp_apply','companion F_p on doubled windows'),('Fp_sq','F_p^2=T_p F_p-p (Cayley-Hamilton)'),('Fp_pow_two','F_p^2 relation as pow'),('Tdiag_comm_Fp','T_p commutes with F_q'),('Tdiag_apply','simp'),('Tdiag_fst','simp'),('Tdiag_snd','simp'),('trC_apply','block trace'),('trC_one','Tr 1 = 2'),('trC_sub','trace linear'),('trC_smul','trace linear'),('trC_Tdiag_mul','Tr(T_p A)=H_p Tr A'),('trC_Fp','Tr F_p=H_p'),('Fp_pow_add_two','F_p^(k+2) recursion'),('sqrt_pow_eq','sqrt(x^k)=sqrt(x)^k'),('Hn_mul_Hn_pow','Hecke recursion T_p H_{p^(k+1)}=H_{p^(k+2)}+pH_{p^k}'),('trC_Fp_pow','Tr F_p^k = H_{p^k}'),('integrable_mul_shift','g(w)g(w+t) integrable'),('integral_mul_shift_neg','int g(w)g(w-t)=autocorr t'),('ip_Hn','<g,H_n g>=2 sqrt n A_g(log n)'),('ip_trC_Fp_pow','<g,Tr F_p^k g>=2 sqrt(p^k) A_g(k log p)'),('comb_aux','algebra'),('comb_term_trace','Lambda(p^k)p^(-k/2)A_g(k log p)=(log p/(2p^k))<g,Tr F_p^k g>'),('isWindow_continuous','window is continuous')]
for t,ro in part0:
    add(f,N+t,'COPY',C+t,'widen_core step (companion trace of the comb term) -- Part 0 support',ro,'dupscan COPY_IN_OTHER_INTAKE; header: Part 0 is a VERBATIM copy of companion/Companion.lean (B6_triangle_horn); file from Companion and import')
add(f,N+'isWindow_hasCompactSupport','IN_DAG','RH.Thesis.CC.window_hasCompactSupport','widen_core step -- Part 0 support','window has compact support','dupscan IN_DAG (Solutions.S_RH_Thesis_CC_window_hasCompactSupport)')
for d,ro in [('Hn','heckeW as linear map'),('Pair','window pairs'),('Fp','companion Frobenius on doubled windows'),('Tdiag','T_p on both factors'),('trC','block trace'),('ip','window pairing')]:
    add(f,N+d,'COPY',C+d,'widen_core step -- Part 0 support','(def) '+ro,'def; Part 0 verbatim copy of Companion.lean')
add(f,N+'primeComb_succ','NEW','','widen_core step (exact decomposition W_n=W_{n-1}-combTerm n)','adding index m+1 to the comb adds exactly Lambda(m+1)/sqrt(m+1)*A_g(log(m+1))','dupscan NEW; '+AXE)
add(f,N+'combTerm','NEW','','widen_core step','(def) comb term activated at n: 2*Lambda(n)/sqrt n*A_g(log n)','def')
add(f,N+'weilForm_step','NEW','','widen_core step (exact decomposition)','W_n(g)=W_{n-1}(g)-combTerm n g for every n>=1, every g (pure bookkeeping)','dupscan NEW; '+AXE)
add(f,N+'combTerm_eq_zero','NEW','','widen_core step','combTerm n=0 when n is not a prime power','dupscan NEW; '+AXE)
add(f,N+'weilForm_step_not_primePow','NEW','','widen_core step','W_n=W_{n-1} when n is not a prime power','dupscan NEW; '+AXE)
add(f,N+'combTerm_prime_pow','NEW','','widen_core step','comb term at p^k = (log p/p^k)<g,Tr F_p^k g> (companion trace form)','dupscan NEW; '+AXE)
add(f,N+'weilForm_step_trace','NEW','','widen_core step','W_{p^k}(g)=W_{p^k-1}(g)-(log p/p^k)<g,Tr F_p^k g>','dupscan NEW; '+AXE)
add(f,N+'WidenCore','IN_DAG','RH.ConnectWeil.WidenCore (Definitions.Def_RH_ConnectWeil)','widen_core','(def) widen_core without its PFLevel n hypothesis','Lean-checked rfl: RH.Plans.WidenPrime.WidenCore n = RH.ConnectWeil.WidenCore n (t2.lean)')
add(f,N+'WidenStep','NEW','','widen_core step','(def) uniform step: combTerm n g <= W_{n-1}(g) on pole-free level-(n+1) windows','def')
add(f,N+'PrimeStep','NEW','','widen_core step','(def) widen_core at n=p^k as one-prime companion statement','def')
add(f,N+'FreeStep','NEW','','widen_core step','(def) widen_core at non-prime-power n: 0<=W_{n-1} on pole-free level-(n+1) windows','def')
add(f,N+'widenCore_iff_widenStep','NEW','','widen_core step','WidenCore n <-> WidenStep n (n>=1)','dupscan NEW; '+AXE)
add(f,N+'widenCore_iff_primeStep','NEW','','widen_core step','WidenCore (p^k) <-> PrimeStep p k, no hypothesis needed','dupscan NEW; '+AXE)
add(f,N+'hcore_iff_primeStep','NEW','','widen_core step','the hypothesis of riemannHypothesis_of_widen_core at n=p^k is exactly PFLevel(p^k) -> PrimeStep p k','dupscan NEW; '+AXE)
add(f,N+'widenCore_iff_freeStep','NEW','','widen_core step','widen_core at non-prime-power n <-> FreeStep n: pure window widening with the comb fixed','dupscan NEW; '+AXE)
add(f,N+'widenCore_iff_pfLevel','IN_DAG','RH.Stitch.TransferStep.widen_core_iff','widen_core (LIVE)','WidenCore n <-> PFLevel(n+1)','Lean-checked (work_scan/agent_B4/t8.lean): RH.ConnectWeil.WidenCore n <-> PFLevel(n+1) := RH.Stitch.TransferStep.widen_core_iff hn; intake proof is that one line')
add(f,N+'primeStep_iff_pfLevel','NEW','','widen_core step','PrimeStep p k <-> PFLevel(p^k+1) (composition of the two iffs above with sealed widen_core_iff)','dupscan NEW; '+AXE)
add(f,N+'rh_of_steps','NEW','','NEW ROUTE into RH.Stitch.riemannHypothesis_of_widen_core (LIVE)','RH from: every PrimeStep p k (p prime,k!=0) and every FreeStep n (n>=2, not prime power) -- i.e. widen_core with the PFLevel n hypothesis dropped, split by prime / non-prime power','dupscan NEW; proof is one application of sealed riemannHypothesis_of_widen_core; '+AXE)
add(f,N+'widenCore_of_rh','SPECIAL_CASE_OF','RH.Hub.leaf_iff_photonFree + RH.Hub.leaf_iff_mathlibRH + RH.Stitch.TransferStep.widen_core_iff','widen_core (LIVE), converse direction','RH => WidenCore n for every n>=2 (so widen_core is RH-strength, nothing weaker)','intake proof is exactly the composition of these sealed theorems; re-derived in work_scan/agent_B4/t8.lean; '+AXE)
add(f,N+'rh_iff_steps','NEW','','NEW EQUIVALENCE with RH (not in ROUTES.md section 3); both directions use sealed doors','RH <-> (all PrimeStep p k) /\\ (all FreeStep n)','dupscan NEW; '+AXE)
add(f,N+'restForm','NEW','','widen_core step (certificate shape)','(def) W without its pole term 2*M0^2','def')
add(f,N+'PrimeCert','NEW','','widen_core step (certificate shape)','(def) PSD certificate for PrimeStep with rank-one patch c*M0^2','def')
add(f,N+'primeStep_of_cert','NEW','','widen_core step (certificate shape)','PrimeCert p k c => PrimeStep p k (patch vanishes on pole-free windows)','dupscan NEW; '+AXE)
add(f,N+'primeCert_mono','NEW','','widen_core step (certificate shape)','certificate monotone in the patch constant','dupscan NEW; '+AXE)
add(f,N+'primeCert_two_of_rh','NEW','','widen_core step (certificate shape)','RH => PrimeCert p k 2 (so certificates exist iff RH-strength)','dupscan NEW; uses sealed leaf_iff_stability; '+AXE)
add(f,N+'RamanujanCert','NEW','','none (Companion/Ramanujan bound; see Stitches section C, B6 Companion.lean)','(def) one-prime Ramanujan certificate in Weil form','def')
add(f,N+'ramanujanCert_expand','NEW','','none (Companion/Ramanujan bound)','4pW(v)-W(T_p v)+2(p-1)^2 M0(v)^2 expansion','dupscan NEW; '+AXE)
add(f,N+'ramanujan_of_cert','NEW','','none (Companion/Ramanujan bound)','RamanujanCert => W(T_p v)<=4p W(v) on pole-free windows','dupscan NEW; '+AXE)
