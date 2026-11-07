import sys,re,csv,json,collections
sys.path.insert(0,'.')
from load import *
AX={}
for tag in ['J','LC','JH','JC','FD','DW','CO','DL','DD','CD','GB','PF']:
    d={}
    for l in open(f'ax_{tag}.txt'):
        if '\t' not in l: continue
        n,a=l.rstrip('\n').split('\t')
        n=re.sub(r'^_private\.[^.]+(\.[^.]+)*?\.0\.','',n) if n.startswith('_private') else n
        d[n]=a
    AX[tag]=d
def axs(tag,name):
    a=AX[tag].get(name)
    if a is None: return 'axioms n/a (private/def)'
    return 'sorryAx' if 'sorryAx' in a else 'trio'
F={x.split('/')[-1]:x for x in B}
short=lambda f:f.split('/')[-1]
def sdict(f): 
    out={}
    for d in ds[F[f]]:
        out.setdefault(d['name'],d)
    return out
rowsout=[]
def add(file,name,verdict,match,route,role,ev): rowsout.append((short(file) if '/' in file else file,name,verdict,match,route,role,ev))

# ---------- dupscan helper
def dscan(f,name):
    r=rows.get((F[f],name)); return r
# ---------- JENSEN CHAIN
def rel(n):
    return n.split('RH.Jensen.')[-1] if 'RH.Jensen.' in n else n
JHf='JensenHardyCollapse.lean'
JHd=sdict(JHf)
JHrel={rel(n):n for n in JHd}
for k in rows:
    if k[0]==F[JHf]: JHrel.setdefault(rel(k[1]),k[1])
JHpre='plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean::'
SEC=[(38,181,'§1 Pólya kernel positivity, moments b_m','input: Φ>0 and b_m>0 for the Turán/Jensen inequalities'),
(182,231,'§2 Taylor expansion of Ξ','Ξ(z)=Σγ(m)(-z²)^m/m! (hasSum), γ>0'),
(232,335,'§3 Jensen polynomials, degree 2 = Turán','defines Jensen poly/Hyperbolic; degree-2 hyperbolic ⇔ Turán inequality'),
(336,525,"§4 Pólya's direction of the Jensen criterion",'Jensen approximants converge locally uniformly to Ξ; hyperbolic ⇒ RH through Vendor real-zero door'),
(526,655,'§5 general Turán theorem','log-concavity of f(√s) ⇒ moment inequality (integration by parts + symmetrisation)'),
(656,817,"§6 Φ' termwise derivative and sign",'derivative of Φ and Φ\'<0 for u≥1/100 (discharges Turán hypotheses)'),
(818,902,'§7 Turán for Φ from PhiLogConcave','conditional d=2 Jensen hyperbolicity from PhiLogConcave'),
(903,909,'§7½ header',''),
(910,1074,'§A polynomials as coefficient lists','Horner-list polynomial calculus for the certified log-concavity proof'),
(1075,1215,'§B generic term of Φ-derivatives','termwise differentiation of π n² e^{5u/2} p(π n² e^{2u}) e^{-π n² e^{2u}}'),
(1216,1289,'§C kernel derivatives S k = Φ^(k), evenness','Φ^(k) as series; parity ⇒ Φ\'(0)=Φ\'\'\'(0)=Φ^(5)(0)=0'),
(1290,1395,'§D splitting off first terms; tail bound','explicit geometric tail for Φ^(k) series'),
(1396,1435,'§E reduction to D≤0','q=-Φ\'/(tΦ) monotone once D=tΦΦ\'\'-tΦ\'²-ΦΦ\'≤0'),
(1436,1731,'§F analytic range t≥4/25','n=1 term dominates; polynomial inequality in y=πe^{2t}, all-positive coefficients'),
(1732,1931,'§G small range 0<t≤4/25','D≤0 from evenness + monotone chain α↑ β↓'),
(1932,2159,'§H rational point enclosures','interval enclosures of Φ^(k) at grid points (norm_num arithmetic)'),
(2160,2487,'§I certificate numbers','numeric certificates for Φ^(k) at grid points; Φ^(6)≤0 on [0,4/25]'),
(2488,2523,'§J log Φ(√s) concave','PhiLogConcave proved ⇒ turan and jensen_two_hyperbolic unconditional'),
(2524,2625,'d=3 rung','degree-3 Jensen polynomial: hyperbolic if HOT inequality (cubic discriminant)'),
(2626,2677,'§8 skeleton (literature statements)','open literature statements'),
(2678,2737,'DimensionCollapse (E8/D4/D2 lines)','restates RH as E8/D4/D2 Mellin line properties'),
(2738,9999,'Jensen/Hardy wiring into dimension collapse','wires Jensen hyperbolicity and Hardy into the dimension-collapse lines'),
]
def sec(line):
    for a,b,n,r in SEC:
        if a<=line<=b: return n,r
J_ROUTE_DOOR="NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants)"
J_ROUTE_D2="NEW-door Jensen: rh_of_jensen_hyperbolic, rung d=2 (jensen_two_hyperbolic proved; d≥3 open)"
J_ROUTE_D3="NEW-door Jensen: rh_of_jensen_hyperbolic, rung d=3 (conditional on HOT inequality)"
J_ROUTE_COL="RH.DLadder e8/d4/d2 lines (rh_strip_of_e8_lines, e8_lines_of_rh ...; dimension-collapse route, batch B1)"
SPECIAL_JH={
 'LC.mono_of':('SPECIAL_CASE_OF','Mathlib monotoneOn_of_hasDerivWithinAt_nonneg',"checked in Lean: example closed by monotoneOn_of_hasDerivWithinAt_nonneg hD (continuousAt) (hasDerivWithinAt) (nonneg); generic calculus helper"),
 'LC.anti_of':('SPECIAL_CASE_OF','Mathlib antitoneOn_of_hasDerivWithinAt_nonpos',"checked in Lean: example closed by antitoneOn_of_hasDerivWithinAt_nonpos; generic calculus helper"),
 'RH.JHCollapse.hardy_pos':('SPECIAL_CASE_OF','RH.Hardy.hardy_zeta (Theorems.Thm_RH_Hardy_hardy_zeta, sealed)',"checked in Lean: hardy_zeta (max T 0) gives T<t, 0<t and ζ(1/2+tI)=0"),
 'RH.JHCollapse.ne_two_of_im':('NEW','',"trivial (rintro rfl; simp); checked by Lean; no Mathlib match searched beyond exact?"),
}
COLLAPSE_COPY=['RH.DimensionCollapse.E8Lines','RH.DimensionCollapse.D4Lines','RH.DimensionCollapse.D2Lines','RH.DimensionCollapse.rh_of_strip','RH.DimensionCollapse.rh_iff_e8Lines','RH.DimensionCollapse.rh_iff_d4Lines','RH.DimensionCollapse.e8Lines_iff_d4Lines','RH.DimensionCollapse.GRHchi4','RH.DimensionCollapse.d2Lines_iff','RH.DimensionCollapse.d2Lines_imp_higher']
ROLE_OVR={
 'rh_of_jensen_hyperbolic':'DOOR: (∀ d≥1, Hyperbolic (jensenPoly d 0)) → Mathlib RiemannHypothesis (Pólya 1927 ⇐ direction, shift 0)',
 'rh_iff_jensen_hyperbolic':'Pólya criterion RH ↔ ∀ d n, Hyperbolic (jensenPoly d n); ← proved, → rests on sorry jensen_hyperbolic_of_rh',
 'jensen_hyperbolic_of_rh':'OPEN (sorry): RH → every Jensen polynomial hyperbolic (needs Laguerre–Pólya class, absent from Mathlib)',
 'gorz':'OPEN (sorry): Griffin–Ono–Rolen–Zagier: ∀ d, J^{d,n} hyperbolic for n≥N(d)',
 'deriv_Phi_neg_of_lt':'Φ\'<0 on (0,1/100) (Pólya 1926); closed in JensenClosed/JensenHardyCollapse, SORRY in Jensen.lean',
 'deriv_Phi_neg':"Φ'<0 on (0,∞) (glue of the two ranges)",
 'jensen_two_hyperbolic':'UNCONDITIONAL: every degree-2 Jensen polynomial of Ξ is hyperbolic (= Turán inequalities, CNV 1986)',
 'turan':'UNCONDITIONAL Turán inequalities (2n+1)b_n b_{n+2} ≤ (2n+3) b_{n+1}²',
 'phi_logConcave':'PhiLogConcave proved (log Φ(√s) concave)',
 'LC.phi_logConcave_of':'main LogConcave theorem: Φ>0 ∧ Φ\'<0 for t≥1/100 ⇒ -Φ\'/(tΦ) monotone',
 'hyperbolic_three_of_HOT':'d=3 rung: Hyperbolic(J^{3,n}) from the HOT (discriminant) inequality on γ',
 'cubic_root_real_of_disc_nonneg':'real cubic with disc ≥0 has only real roots (algebra for d=3 rung)',
 'RH.JHCollapse.e8Lines_of_jensen':'(∀d≥1, Hyperbolic(J^{d,0})) → E8Lines (≡ RH by rh_iff_e8Lines): Jensen route restated at E8 lines',
 'RH.JHCollapse.d4Lines_of_jensen':'(∀d≥1, Hyperbolic(J^{d,0})) → D4Lines (≡ RH by rh_iff_d4Lines)',
 'RH.JHCollapse.hardy_pos':'Hardy: zeros 1/2+it with t>T, t>0',
 'RH.JHCollapse.hardy_e8':'Hardy on E8 Mellin lines: P8reg Mellin vanishes at 1+2it and 7+2it for arbitrarily large t',
 'RH.JHCollapse.hardy_d4':'Hardy on D4 Mellin lines',
 'RH.JHCollapse.hardy_d2':'Hardy on D2 Mellin lines',
 'tendstoLocallyUniformly_jensenApprox':'J^{d,0}(-z²/d) → Ξ locally uniformly (feeds Vendor rh_of_realRooted_approximants)',
 'jensenApprox_realRooted':'hyperbolic J^{d,0} ⇒ zeros of approximant real',
 'LC.mono_of':'generic calculus: f\'≥0 (HasDerivAt) on convex D ⇒ MonotoneOn (Mathlib has it)',
 'LC.anti_of':'generic calculus: f\'≤0 on convex D ⇒ AntitoneOn (Mathlib has it)',
 'quadratic_realRoots_iff':'real quadratic has only real roots ⇔ ac ≤ β²',
 'hyperbolic_two_iff_turan':'degree-2 Jensen hyperbolic ⇔ Turán inequality in b_m',
}
canon_rows={}
def jrow(f,name,d):
    r=rel(name)
    line=d['line']
    jhname=JHrel.get(r)
    jhline=JHd[jhname]['line'] if (jhname and jhname in JHd) else (JHd[JHrel[r.rsplit('.',1)[0]]]['line'] if (jhname and r.rsplit('.',1)[0] in JHrel and JHrel[r.rsplit('.',1)[0]] in JHd) else line)
    s,role=sec(jhline) if jhname else ('?','')
    base=r.split('.')[-1] if r not in ROLE_OVR else r
    rl=ROLE_OVR.get(r) or ROLE_OVR.get(r.split('.')[-1]) or role
    route=J_ROUTE_DOOR
    if s.startswith('§5') or s.startswith('§6') or s.startswith('§7') or s.startswith('§A') or s.startswith('§B') or s[:2] in ('§C','§D','§E','§F','§G','§H','§I','§J'):
        route=J_ROUTE_D2
    if s.startswith('d=3'): route=J_ROUTE_D3
    if s.startswith('Dimension') or s.startswith('Jensen/Hardy'): route=J_ROUTE_COL
    if s.startswith('§1') or s.startswith('§2') or s.startswith('§3') or s.startswith('§4'): route=J_ROUTE_DOOR
    if s.startswith('§8') : route=J_ROUTE_DOOR
    if r=='deriv_Phi_neg_of_lt' or r=='deriv_Phi_neg': route=J_ROUTE_D2
    if r in('jensen_two_hyperbolic','turan','phi_logConcave'): route=J_ROUTE_D2
    if r in ('hyperbolic_two_iff_turan',): route=J_ROUTE_D2
    if r in ('rh_iff_jensen_hyperbolic','jensen_hyperbolic_of_rh','gorz','rh_of_jensen_hyperbolic'): route=J_ROUTE_DOOR
    if r in('gorz',): route=J_ROUTE_D3+" (GORZ asymptotic: all fixed d, large shift)"
    if s=='?' and r.startswith('LC.'): route=J_ROUTE_D2
    return s,rl,route
def axtag(f):
    return {'Jensen.lean':'J','LogConcave.lean':'LC','JensenHardyCollapse.lean':'JH','JensenClosed.lean':'JC'}[f]
def axname(f,name):
    return name
for f in ['JensenHardyCollapse.lean','JensenClosed.lean','Jensen.lean','LogConcave.lean']:
    D=sdict(f)
    scanned=[k[1] for k in rows if k[0]==F[f]]
    names=list(D.keys())
    extra=[n for n in scanned if n not in D]
    for n in names+extra:
        if re.search(r'\.eq_\d+$|\.eq_def$|\.mk\.|congr_simp|_proof_\d+$',n): continue
        d=D.get(n)
        r=rel(n)
        s,role,route=jrow(f,n,d) if d else ('struct','structure/inline lemma of '+r.rsplit('.',1)[0],J_ROUTE_D2)
        if d is None:
            role='auto field/inline simp lemma of '+r.rsplit('.',1)[0]
        kind=(d['kind'] if d else 'theorem')
        if kind in('def','abbrev','structure','instance','class'): role='def: '+role
        ax=axs(axtag(f),n) if kind in ('theorem','lemma') or d is None else 'def'
        key=r
        # verdict
        incol = n.split('.')[-2:]
        fullcol = r in COLLAPSE_COPY
        inJH = r in JHrel
        if r in SPECIAL_JH and f==JHf:
            v,m,e=SPECIAL_JH[r]
            if v=='NEW': add(f,n,'NEW','',route,role,f"{e}; axioms {ax}; dupscan NEW")
            else: add(f,n,v,m,route,role,f"{e}; axioms {ax}; dupscan: no IN_DAG/IN_MATHLIB statement-identical; in-file copies in JensenClosed/Jensen/LogConcave")
            continue
        if f==JHf:
            if fullcol:
                add(f,n,'COPY','plans_2026-11-05/dimension_collapse/DimensionCollapse.lean::'+n,route,role,f"dupscan COPY_IN_OTHER_INTAKE (Lean statement fingerprint) with DimensionCollapse.lean (B1) and CollapseBridge.lean (B3); canonical to be fixed by B1; axioms {ax}")
                continue
            if r in ('RH.JHCollapse.e8Lines_of_jensen','RH.JHCollapse.d4Lines_of_jensen','RH.JHCollapse.hardy_e8','RH.JHCollapse.hardy_d4','RH.JHCollapse.hardy_d2'):
                add(f,n,'NEW','',route,role,f"dupscan NEW (no copy anywhere, no sealed match); axioms {ax}")
                continue
            copies=[]
            sc=dscan(f,n)
            ev=f"CANONICAL copy: superset chain Jensen ⊂ JensenClosed ⊂ JensenHardyCollapse; statements and proof bodies text-identical across the 4 files (only deriv_Phi_neg_of_lt differs: sorry in Jensen.lean); dupscan {sc[2] if sc else 'n/a'} (no IN_DAG/IN_MATHLIB); axioms {ax}"
            if r in ('gorz','jensen_hyperbolic_of_rh'):
                ev=f"OPEN: body is `sorry` (code-level); same in JensenClosed/Jensen; "+ev
            if r=='rh_iff_jensen_hyperbolic': ev="rests on sorry jensen_hyperbolic_of_rh (axioms sorryAx); "+ev
            add(f,n,'CANONICAL','',route,role,ev)
        else:
            if fullcol: continue
            if r in JHrel:
                jn=JHrel[r]
                pre=JHpre+jn
                extra_ev=''
                if f=='Jensen.lean' and r=='deriv_Phi_neg_of_lt': extra_ev=' ; THIS copy is `sorry` (axioms sorryAx); the JH/JensenClosed copy has a proof'
                if f=='Jensen.lean' and r=='deriv_Phi_neg': extra_ev=' ; depends on sorry here (axioms sorryAx); JH copy sorry-free'
                if r in SPECIAL_JH and r.startswith('LC.'): extra_ev+=' ; (canonical row is SPECIAL_CASE_OF Mathlib)'
                sc=dscan(f,n)
                add(f,n,'COPY',pre,route,role,f"dupscan {sc[2] if sc else 'n/a'} ({'Lean fingerprint' if sc else 'not scanned'}); text-identical to canonical; axioms {ax}{extra_ev}")
            else:
                add(f,n,'COPY','?',route,role,'UNMATCHED')
json.dump(rowsout,open('rows_jensen.json','w'))
print(len(rowsout),collections.Counter(r[2] for r in rowsout))
