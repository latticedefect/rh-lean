import json,re,collections
R='/Users/tomblackburn/Developer/rh-lean/'
d=json.load(open('data.json'))
ex=json.load(open('exres.json'))
PFP="RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (leaf, LIVE door)"
WID="RH.Stitch.TransferStep.widen_core (open; live input)"
CAS="RH.CascadeBridge.rh_of_cascadeBridge"
EVEN="RH.ConnectLeeYang.riemannHypothesis_of_evenSector'"
HORN="Horn route (not in DAG): HornLimit -> PositivityDescends -> HornBridge -> "+PFP
NONE="none"
def short(f): return f.replace('intake/raw/','')
def base(f): return f.split('/')[-1]
# ---------------- section tables: file -> [(lo,hi,route,role)] ----------------
SEC={}
SEC['plans_2026-11-01/scattering/Scattering.lean']=[
 (0,84,NONE,"Lambda/zeta zero-free regions and strip facts (support for phi)"),
 (84,216,NONE,"scattering matrix phi(s)=Lambda(2s-1)/Lambda(2s): phi(1-s)=1/phi(s), |phi|=1 on Re=1/2, analyticity"),
 (216,285,NONE,"resonances = poles of phi in 0<Re<1/2 <=> zeta(2s)=0"),
 (285,349,NONE+" (equivalence with RH, not a door; sealed sibling RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter)","RH <=> every resonance of the modular surface has Re=1/4"),
 (349,477,NONE+" (reformulation; sealed siblings in RH.Thesis.GraphCasimir)","Casimir lambda=s(1-s): three floors at 1/4, RH parabola Re lambda=3/16+4(Im lambda)^2"),
 (477,1050,NONE,"non-holomorphic Eisenstein series E(z,s): convergence, unfolding, constant term y^s+phi(s)y^(1-s)"),
 (1050,9999,NONE+" (equivalence with RH, hypothesis L.ModularSpectrum)","Lax-Phillips reformulation of RH"),
]
SEC['plans_2026-11-02/rh_curves/PointCounts.lean']=[
 (0,80,NONE+" (finite-field RH analogue; sealed sibling RH.Thesis.RHCurves.riemann_hypothesis_hec)","kernel-checked point counts of the Klein quartic over F_p with the Hasse-Weil integer inequality"),
 (80,111,NONE+" (finite-field RH analogue)","Bolza curve y^2=x^5-x point counts over F_p, Hasse-Weil inequality"),
 (111,142,NONE+" (finite-field RH analogue)","Bolza point counts over F_{p^2}; non-residue facts"),
 (142,9999,NONE+" (finite-field RH analogue)","genus-2 zeta numerator from N1,N2: integer Weil condition |roots|=sqrt p"),
]
SEC['plans_2026-11-02/rh_curves/TriangleGroups.lean']=[
 (0,9999,NONE+" (finite-group calibration of the (2,3,n) ladder; no door consumes it)","SL2(Z/n)/PSL2/GL2(F3) orders, (2,3,n) relations, generation, Riemann-Hurwitz arithmetic (decide +kernel)"),
]
SEC['plans_2026-11-02/triangle_trace/EllipticLimit.lean']=[
 (0,717,"Horn route: GeomLimit input (proved elsewhere as TriangleFamily.nh_geometric_limit); not a sealed door","Part A-C: order-n elliptic term of Selberg trace formula for Delta(2,3,n) tends to log n/pi + Re psi(1/2+ir)-part (ellipticKernel_limit)"),
 (717,1023,NONE+" (not used by Horn; side result)","Part D: Fourier pair of cosh(ar)/cosh(pi r) (sech Fourier transform)"),
 (1023,9999,NONE+" (not used by Horn; side result)","Part E: finite-n image-sum (KMS) form of the elliptic kernel"),
]
SEC['plans_2026-11-03/attack_curves/Rankin.lean']=[(0,9999,NONE+" (RH for curves, abstract; sealed siblings RH.WeilCS.weil_bound, RH.WeilCS.castelnuovo_severi, RH.Thesis.RHCurves.riemann_hypothesis_hec)","Rankin/Deligne closure step: power-sum growth C*M^n forces |alpha_i|<=M; Ihara closure; Hodge hypothesis => |alpha_i|=sqrt q")]
SEC['plans_2026-11-03/attack_curves/Rung.lean']=[(0,9999,NONE+" (E8 dimension rung D=8m; no door consumes it)","Eisenstein multiplier of the rung D=8m has constant sign (-1)^m on the unitary line")]
SEC['plans_2026-11-03/companion/Companion.lean']=[
 (0,204,WID+" via WidenPrime companion step (planned, no sealed hypothesis)","translations, Hecke T_p=heckeW, companion F_p=[[T_p,-p],[1,0]] algebra on doubled windows (F_p^2=T_pF_p-p, commutation); window/weilForm scaling helpers"),
 (204,279,WID+" via WidenPrime companion step (planned)","trace of F_p^k is heckeW(p^k) (trC_Fp_pow)"),
 (279,411,WID+" via WidenPrime companion step (planned)","pairing and trace identity: primeComb = sum Lambda(n)/(2n) <g,H_n g>; weilForm = arch - Lefschetz"),
 (411,461,NONE,"modes: F_p on e^{cw} has charpoly of the Hecke pencil (real c); photon mode eigenvalue p+1"),
 (461,9999,PFP+" (CompanionUnitary => PFP at v=0; circular, equivalent to the leaf)","condition (3) of FRAMING C: CompanionUnitary (Q_p psd) implies RH/leaf/PFP; PFP+Ramanujan+WeilTriangle imply CompanionUnitary"),
]
SEC['plans_2026-11-03/fold_orbits/FoldOrbits.lean']=[
 (0,320,NONE+" (equivalences with RH; no sealed door has these hypotheses)","rung M_D(w)=zeta(w)zeta(w-D/2+1): spin-axis arithmetic, RungDefinite, RH <=> definiteness on (2,4], FoldStep"),
 (320,795,NONE+" (equivalences with RH)","orbits of zeros under the rung symmetry <sigma,c>: orbit lines, NoSplit <=> RH, OrbitFoldStep <=> FoldStep"),
 (795,9999,NONE,"three axes (1/2, D/4, spin axis); M_{2k} is the sigma_{k-1} Dirichlet series; level-one cusp-form functional equation and zero symmetry"),
]
SEC['plans_2026-11-03/horn/Horn.lean']=[
 (0,264,"Horn route (support: continuous density of PSL2(Z))","Part S: verbatim copy of triangle_geometric/Scattering.lean: Lambda'/Lambda, cont_density_split"),
 (264,370,HORN,"Part 1: spectral triple of a compact orbifold (lam_j, D=sqrt Delta), trace H=sum H(r_j^2), positivity of the triple"),
 (370,451,HORN,"Part 2: TraceData/trace formula as Props; exact ladder identity muN_eq; HornLimit <=> hyperbolic terms converge"),
 (451,488,HORN,"Part 3: GeomLimit (Prop) and regularised spectral limit reg_limit"),
 (488,586,HORN,"Part 4: continuous measure of PSL2(Z), Gamma-parts cancel, horn_regularised_zeta"),
 (586,662,HORN,"Part 5: positivity: disc_nonneg, pileup_lower_bound, pileup_vacuous (log n pile-up absorbs the sign), HornPositivity <=> zeta form on Re=1"),
 (662,747,HORN,"Part 6: the limit pairing against Weil's form (needs ZetaPartIsPrimeSum Prop)"),
 (747,9999,HORN,"Part 7: rh_of_hornLimit conditional on two named gaps"),
]
SEC['plans_2026-11-03/horn_v2/HornWick.lean']=[
 (0,316,NONE+" (decomposition of the sealed weilForm; no door consumes it)","Part A: Weil archimedean kernel = Gamma_C-type kernel - (pi/2)sech (order-2 elliptic term); even/odd sectors"),
 (316,405,NONE+" (W = W_cont - Flip; upper bound only, not positivity)","Wick limit as a statement about the sealed weilForm: W_x(g)=W_cont-Flip, Flip>=0"),
 (405,642,NONE+" (reading, not proved: jitterbug = (2,3,n) corners / E8 fold)","Part 1 jitterbug: Chebyshev order ladder s=t^2/d=4cos^2(k pi/n); hyperbolic elements have no finite order"),
 (642,734,NONE,"Part 2 cusp/Wick: s->4, edge |t|=2 sqrt d, photon is hyperbolic"),
 (734,932,CAS+" (ShedIsWeil is its weaker existential form)","Part 3 photon shedding on a Brandt-type Level: only the photon is hyperbolic, odd vectors vanish at fixed vertices, shed Hodge form <=0"),
 (932,9999,CAS+" (ShedIsWeil is its weaker existential form) ; leaf via "+PFP,"Part 4: ShedIsWeil (open step) => PFP => RH; Door packaging"),
]
SEC['plans_2026-11-03/ladder_ring/LadderRing.lean']=[
 (0,76,NONE+" (E8 ladder footing; no door consumes it)","bridge: sphere-packing port E4,E6,Delta are Mathlib's E4,E6,discriminant"),
 (76,97,NONE,"Delta=(Theta_E8^3-E6^2)/1728 with the sealed thetaE8MF=E4"),
 (97,320,NONE,"analytic q-expansions of E4,E6,Delta, E4^3-720Delta; tau(n), Leech shells, j-720 finite evaluations"),
 (320,9999,NONE,"every level-one modular form is a polynomial in Theta_E8 and E6 (E4,E6 generation)"),
]
SEC['plans_2026-11-03/screw/Screw.lean']=[(0,9999,NONE+" (Suzuki's RH <=> Psi>=0 reformulation; identity Psi=W(box) not yet a Lean theorem)","screw function Psi(t)=W_{e^t}(box): Lerch series for the archimedean integral")]
SEC['plans_2026-11-03/sheet_swap/SheetSwap.lean']=[
 (0,99,NONE+" (golden sheet swap; no door consumes it)","Part 1 core: sheet idempotents E(t) in any K-algebra with X^2=1-X, t^2=5"),
 (99,250,NONE,"Parts 2-4: Galois swap sigma on Q(sqrt5), entrywise on matrices; sheetPair"),
 (250,455,NONE+" (sealed siblings Vendor.Nov01.GoldenFive, Connect167)","Parts 5-7: the two sheets of goldE8 and of B2(167) on span{gold1,gold2}; sigma commutes with W at 167"),
 (455,594,NONE,"Part 8: order-5 elements of SL2 over Q(sqrt5), companions, trace swap"),
 (594,965,NONE,"Part 9: order-5 image sum and its real sheet swap (GD copies GoldenDigamma)"),
 (965,1110,NONE,"Parts 10-11: swap on Z[zeta5] (Frobenius at 2), Elser-Sloane exponent classes"),
 (1110,9999,NONE,"Part 12: one swap, four places (bundle)"),
]
SEC['plans_2026-11-03/stepanov_chase/StepanovChase.lean']=[(0,9999,NONE+" (curves proof does not carry to zeta; sealed sibling WeilStepanov.weil_stepanov)","char-0 failure of Stepanov's Hasse-derivative collapse; Adams operation lifts Frobenius")]
SEC['plans_2026-11-03/scan/check_feeds.lean']=[(0,9999,NONE,"connection-scan test: composite of sealed statements")]
SEC['plans_2026-11-03/triangle_geometric/Scattering.lean']=[(0,9999,"Horn route (support: continuous density of PSL2(Z))","Lambda'/Lambda, phi'/phi(1/2+ir) and the Gamma/zeta split of the continuous-spectrum density (cont_density_split)")]
SEC['plans_2026-11-03/triangle_geometric/TriangleGeometric.lean']=[
 (0,740,"Horn route: GeomLimit input","Part 0: copy of EllipticLimit Parts A-C (ellipticKernel_limit)"),
 (740,9999,"Horn route: GeomLimit input","Parts 1-5: triKernel - pslKernel exact; limit of geometric side of (2,3,n) vs PSL2(Z) cusp")]
SEC['plans_2026-11-03/triangle_family/TriangleFamily.lean']=[
 (0,747,"Horn route: GeomLimit input","Part 0: copy of EllipticLimit Parts A-C"),
 (747,1316,"Horn route: GeomLimit input","Parts 1-5: triKernel - pslKernel exact; integrated limit of (2,3,n) geometric side vs PSL2(Z) cusp (copy of TriangleGeometric)"),
 (1316,1467,"Horn route: GeomLimit input for every (p,q)","Part 6: nhKernel p q s for every triangle group; corners cancel in (p,q,n)-(p,q,inf); nh_geometric_limit"),
 (1467,1828,NONE+" (calibration: Bring/Klein/Bolza closed forms)","Part 7: closed forms of ellipticTerm m, kernels of Bring (2,4,5), Klein (2,3,7), Bolza (2,3,8); areas and Riemann-Hurwitz"),
 (1828,2077,"Horn route (support)","Part S: copy of triangle_geometric/Scattering.lean"),
 (2077,9999,"Horn route: HornLimit/hyperbolic-difference side (named data, nothing claimed to hold)","Part 8: HyperbolicData/SpectralData/TraceFormula as named structures; conditional ladder identity and limit; what the hyperbolic difference must carry for zeta'/zeta(1+2ir)"),
]
# --- per-theorem overrides: key last-name-component or full name -> dict
OV={}
def ov(file,name,**kw): OV[(file,name)]=kw
F=lambda s:'intake/raw/'+s
f11S=F('plans_2026-11-01/scattering/Scattering.lean')
ov(f11S,'RH.Paths.Scattering.hypLap_eisensteinE',route=NONE+" (not on any route per file header)",role="E(.,s) is a Laplace eigenfunction with eigenvalue casimir s",sorry="REAL SORRY: states hypLap (eisensteinE s) z = casimir s * eisensteinE s z (Re s>1); blocks nothing: no theorem depends on it")
ov(f11S,'RH.Paths.Scattering.laxPhillips_modular_exists',route=NONE+" (blocks only the vacuous-until-built Lax-Phillips equivalences)",role="existence of a Lax-Phillips system with modular spectrum",sorry="REAL SORRY: states exists H, L : LaxPhillips H, L.ModularSpectrum (not faithfully statable in Mathlib); the rh_iff_LP_* theorems take L.ModularSpectrum as hypothesis so are not blocked")
fHorn=F('plans_2026-11-03/horn/Horn.lean'); fWick=F('plans_2026-11-03/horn_v2/HornWick.lean'); fComp=F('plans_2026-11-03/companion/Companion.lean')
fFold=F('plans_2026-11-03/fold_orbits/FoldOrbits.lean'); fChk=F('plans_2026-11-03/scan/check_feeds.lean')
# canonical-file priority for COPY groups
PRIO=['plans_2026-11-02/triangle_trace/EllipticLimit.lean','plans_2026-11-03/triangle_geometric/Scattering.lean','plans_2026-11-03/triangle_family/TriangleFamily.lean',
 'plans_2026-11-03/triangle_geometric/TriangleGeometric.lean','plans_2026-11-03/horn/Horn.lean','plans_2026-11-03/companion/Companion.lean','plans_2026-11-03/fold_orbits/FoldOrbits.lean',
 'plans_2026-11-03/attack_thermal/ArchSplit.lean','plans_2026-11-03/golden_digamma/GoldenDigamma.lean','plans_2026-11-01/paths/Casimir.lean','plans_2026-11-01/connect_leeyang/Composites.lean']
# --- exact? verified IN_DAG/MATHLIB extras (name -> (verdict, match, evidence))
EXTRA={
 'RH.Paths.Scattering.zeta_eq_zero_iff_Λ':('IN_DAG',"Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos [P2MW.S_Zeta23_WeilEF_completedZeta_ne_zero_on_horizontals]","exact? found Iff.symm of the sealed completedRiemannZeta_eq_zero_iff_of_re_pos (Lean)"),
 'RH.AttackCurves.rankin_closure':('IN_DAG',"P2mRHRoots.norm_le_of_norm_sum_pow_le [P2MW.S_AlgebraicCurve_norm_eq_sqrt_of_mem_roots_of_natCard_fixedPoints_restrictAlong_eq]","exact? closed it with the sealed Solutions theorem (Lean); dupscan said NEW because the statement is not literally identical"),
 'RH.Plans.StepanovChase.adams_comp':('IN_MATHLIB',"Polynomial.expand_expand","exact? found Polynomial.expand_expand (Lean)"),
 'RH.Plans.SheetSwap.GD.phi_eq_sqrt':('IN_MATHLIB',"Real.goldenRatio (definition unfolds)","exact? closed it by rfl-type lemma div_eq_div_iff_comm (Lean): Real.goldenRatio = (1+sqrt 5)/2 is its definition; also a copy of GoldenDigamma"),
 'RH.Plans.SheetSwap.brandt167_gold1':('SPECIAL_CASE_OF',"Vendor.Nov01.GoldenFive defs (brandt167, gold1, gold2)","exact? closed it by rfl (List.ofFn_inj.mp rfl, Lean): definitional unfolding of the sealed GoldenFive defs"),
 'RH.Plans.SheetSwap.brandt167_gold2':('SPECIAL_CASE_OF',"Vendor.Nov01.GoldenFive defs","exact? closed it by rfl (Lean): definitional unfolding of the sealed GoldenFive defs"),
 'RH.Plans.SheetSwap.W_gold1':('SPECIAL_CASE_OF',"Vendor.Nov01.Connect167 frobMat, GoldenFive.gold1","exact? closed it by rfl (Lean): sealed defs unfold to the stated vectors"),
 'RH.Plans.SheetSwap.W_gold2':('SPECIAL_CASE_OF',"Vendor.Nov01.Connect167 frobMat, GoldenFive.gold2","exact? closed it by rfl (Lean)"),
 'RH.Plans.SheetSwap.brandt167_eq':('SPECIAL_CASE_OF',"RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Ramanujan167.brandt167 (two sealed defs)","closed by Matrix.ext fun i => congrFun rfl (Lean example in work_scan/agent_B6/chk/a2.lean): the two sealed 15x15 matrices are definitionally equal"),
 'RH.Plans.SheetSwap.W_comm_B':('IN_DAG',"RH.Thesis.FLT167.frobMat_comm [Vendor.Nov01.Connect167]","Lean example: frobMat * GoldenFive.brandt167 = GoldenFive.brandt167 * frobMat is closed by the sealed frobMat_comm up to defeq (chk/a2.lean)"),
}
CONF={ # dupscan IN_DAG confirmed in Lean
 "RH.Paths.Scattering.casimir_im'":"exact? -> RH.Thesis.GraphCasimir.casimir_im_eq (Lean)",
 'RH.Paths.Scattering.Λ_ne_zero_of_one_le_re':"exact? -> Zeta23.RvM.completedRiemannZeta_ne_zero_of_one_le_re (Lean)",
 'RH.Paths.Scattering.Λ_ne_zero_of_re_nonpos':"exact? -> Zeta23.RvM.completedRiemannZeta_ne_zero_of_re_nonpos (Lean)",
 "RH.Paths.Scattering.hasDerivAt_ofReal_cpow'":"Lean example: closed by the sealed hasDerivAt_ofReal_cpow s y hy (chk/a2.lean)",
 'RH.Plans.Companion.poleMoment_smul':"exact? -> RH.HodgeRealisation.poleMoment_smul (Lean)",
 'RH.Plans.Companion.isWindow_hasCompactSupport':"exact? -> S_RH_Thesis_Base_window_hasCompactSupport.solution (Lean)",
 'RH.Plans.Companion.isWindow_zero':"exact? -> RH.HodgeRealisation.isWindow_zero (Lean)",
 'RH.Plans.Companion.weilForm_zero':"exact? -> RH.HodgeRealisation.weilForm_zero (Lean)",
 'RH.Plans.Horn.Scattering.differentiableAt_Gammaℝ':"exact? -> S_Zeta23_WeilEF_differentiableAt_GammaR.solution (Lean)",
 'RH.Plans.TriangleFamily.Scattering.differentiableAt_Gammaℝ':"exact? -> S_Zeta23_WeilEF_differentiableAt_GammaR.solution (Lean)",
 'RH.Plans.TriangleGeometric.Scattering.differentiableAt_Gammaℝ':"exact? -> S_Zeta23_WeilEF_differentiableAt_GammaR.solution (Lean)",
 'RH.Plans.HornWick.Arch.digamma_conj':"exact? -> S_ConnesGreen_gammaBracket_le_of_abs_le.digamma_conj (Lean)",
 'RH.Plans.HornWick.Shed.sealed_shed_no_odd':"exact? -> RH.BrandtTower.odd_vanishes_at_fixed_vendored (Lean)",
 'RH.Plans.HornWick.Shed.sealed_photon_odd':"exact? -> RH.BrandtTower.photon_ip_odd_vendored (Lean)",
 'TestA.ip_re_nonneg':"exact? -> S_RH_BrandtTower_ip_self_re_nonneg.solution (Lean)",
 'TestD.heckeW_photonFree':"exact? -> RH.NaturalHodge.poleMoment_heckeW_eq_zero (Lean)",
 'TestB.orbitGram_of_kernel':"Lean example: closed by RH.LocalWeil.orbitGram_card_negEigen_le_one B l hl hcop hH v m (chk/a3.lean)",
 "RH.Plans.TriangleFamily.sinh_le_mul_cosh'":"exact? -> CohnElkies.sinh_le_mul_cosh (Lean)",
 "RH.Plans.TriangleGeometric.sinh_le_mul_cosh'":"exact? -> CohnElkies.sinh_le_mul_cosh (Lean)",
 'RH.Plans.StepanovChase.product_formula_step':"exact? -> Int.eq_zero_of_abs_lt_dvd (Lean)",
}
def parse_match(m):
    out=[]
    for part in m.split('; '):
        mm=re.match(r'(.+?) \[(.+)\]$',part.strip())
        if mm: out.append((mm.group(1),mm.group(2)))
    return out
def secrole(f,line,name):
    key=short(f); tbl=SEC[key]
    ln=line if line is not None else 0
    for lo,hi,r,ro in tbl:
        if lo<=ln<hi: return r,ro
    return tbl[-1][2],tbl[-1][3]
rows=[]; skipped=0
for x in d:
    n=x['name']
    if x['line'] is None or n.endswith('.congr_simp') or re.search(r'\.(injEq|inj|sizeOf_spec)$',n):
        skipped+=1; continue
    f=x['file']; fk=short(f)
    route,role=secrole(f,x['line'],n)
    last=n.split('.')[-1]
    o=OV.get((f,n),{})
    route=o.get('route',route); role=o.get('role',role)
    mv=x['verdict']; mt=x['match']; ev=''
    axs='' if x['ax']=='[]' else ' AXIOMS '+x['ax']
    sorry=o.get('sorry','')
    exr=ex.get(n)
    # ---- verdict
    if mv=='IN_DAG':
        ents=[e for e in parse_match(mt) if not e[1].startswith('intake/')]
        verdict='IN_DAG'; match=ents[0][0]+' ['+ents[0][1]+']' if ents else mt
        ev="dupscan IN_DAG (statement-identical); "+CONF.get(n,'not individually re-checked in Lean')
    elif mv=='IN_MATHLIB':
        verdict='IN_MATHLIB'; match=parse_match(mt)[0][0]+' ['+parse_match(mt)[0][1]+']'
        ev="dupscan IN_MATHLIB; "+CONF.get(n,'')
    elif mv=='COPY_IN_OTHER_INTAKE':
        ents=parse_match(mt)
        files=[e[1].replace('intake/raw/','') for e in ents]
        allf=set(files)|{fk}
        canon=None
        for p in PRIO:
            if p in allf: canon=p;break
        # special: the 11-01 scattering casimir copies
        if canon is None:
            canon=sorted(allf)[0]
        if canon==fk:
            verdict='CANONICAL'
            others=sorted(set(files)-{fk})
            match='canonical here; copies: '+', '.join(base(o) for o in others)
            ev="dupscan COPY (statement-identical in "+', '.join(base(o) for o in others)+"); canonical because "
            if 'Companion' in fk: ev+="Companion is the stand-alone original; FillM3M7/WidenPrime header says verbatim copy of Companion"
            elif 'FoldOrbits' in fk: ev+="FoldOrbits contains FoldDoor verbatim and is the superset; "+ ("also copied in 11-05 hammer/XiReflect or line_count/PoissonCount (other batch): reconcile there" if any('2026-11-05' in o for o in others) else '')
            elif 'EllipticLimit' in fk: ev+="EllipticLimit is the original; Parts A-C are copied verbatim into TriangleGeometric and TriangleFamily"
            elif 'triangle_geometric/Scattering' in fk: ev+="stand-alone original of Part S (copied in Horn and TriangleFamily)"
            elif 'TriangleFamily' in fk: ev+="TriangleFamily is the superset of TriangleGeometric (Parts 0-5 verbatim + Parts 6-8)"
            else: ev+="chosen by priority"
            if 'Companion' in fk and any('2026-11-05' in o for o in others): ev+="; also copied in an 11-05 file (other batch): reconcile there"
        else:
            verdict='COPY'
            cn=[e for e in ents if e[1].replace('intake/raw/','')==canon]
            match=base(canon)+'::'+(cn[0][0].split('.')[-1] if cn else last)
            if canon in (fk,): pass
            ev="dupscan COPY (statement-identical); canonical copy is "+short(canon)+" ("+{'plans_2026-11-02/triangle_trace/EllipticLimit.lean':"original of Parts A-C",
              'plans_2026-11-03/triangle_geometric/Scattering.lean':"stand-alone original of Part S",
              'plans_2026-11-03/triangle_family/TriangleFamily.lean':"superset of TriangleGeometric, also holds the Horn copy",
              'plans_2026-11-03/attack_thermal/ArchSplit.lean':"HornWick Part A is a verbatim copy of ArchSplit lines 32-297; diff confirms only the header differs",
              'plans_2026-11-03/golden_digamma/GoldenDigamma.lean':"SheetSwap GD namespace copies it (header says so)",
              'plans_2026-11-01/paths/Casimir.lean':"dedicated Casimir module (Door4 also holds a copy)",
              'plans_2026-11-01/connect_leeyang/Composites.lean':"the original composite; check_feeds says 'verbatim composition from connect_leeyang/Composites.lean'",
              }.get(canon,"priority")+")"
        if n in EXTRA:
            v,m,e=EXTRA[n]; ev+="; also: "+e
    else: # NEW
        if n in EXTRA:
            verdict,match,e=EXTRA[n]; ev="dupscan NEW; "+e
        else:
            verdict='NEW'; match=''
            if x['ext']=='E':
                if exr and exr[0]=='fail': ev="dupscan NEW; exact? (Mathlib+Theorems+Vendor+Definitions) could not close the goal"
                elif exr and exr[0]=='err': ev="dupscan NEW; exact? run errored ("+(exr[2][0][:60] if exr[2] else '')+") so undecided by exact?; no name match seen"
                else: ev="dupscan NEW"
            else:
                ev="dupscan NEW; statement mentions intake-local definitions (no sealed or Mathlib counterpart can be statement-identical)"
    if sorry: ev+="; "+sorry
    if axs and 'sorryAx' not in axs: ev+=axs
    rows.append(dict(file=fk,theorem=n,verdict=verdict,match=match,route=route,role=role,evidence=ev,line=x['line'],type=x['type'],ax=x['ax']))
json.dump(rows,open('rows0.json','w'))
c=collections.Counter(r['verdict'] for r in rows); print(len(rows),skipped,c)
