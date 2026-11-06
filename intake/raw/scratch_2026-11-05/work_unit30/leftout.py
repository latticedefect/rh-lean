import json,collections
REPO='/Users/tomblackburn/Developer/rh-lean'
D=json.load(open(REPO+'/work_unit30/dedup.json'))
C=json.load(open(REPO+'/scripts/pipeline/units/unit30.json'))
K={'BK':'BerryKeating','OP':'BKOperator','TH':'BKTheta','PL':'BKPlancherel','DE':'BKDensity','BD':'BKBoundary','MO':'BKModular','HE':'BKHeisenberg','LM':'LaxMilgram','LP':'LPMargin'}
MO={m['module'].split('.')[-1]:m for m in C['modules']}
out=[]
for k,d in D.items():
    if not d: continue
    m=MO[K[k]]; by=collections.defaultdict(list)
    for n,(o,s,e) in d.items(): by[o].append((s,e,n))
    for o,L in by.items():
        names=', '.join(n for _,_,n in sorted(L)); lines=sum(e-s+1 for s,e,_ in L)
        if o=='ALS':
            ow='ArchLogSharp (unit 27)'; owp='intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean'; share=f"it imports the sealed Vendor.Nov02.ArchLogSharp (unit 27) and opens its namespace RH.Plans.DigammaFix.ArchLogSharp (one source patch), so the vendored module shares the single copy compiled there"
        else:
            ow=K[o]; om=MO[ow]; owp=om['plan']; share=f"it imports Plans.Nov02.{ow} and opens the owner namespace (one source patch), so the vendored module shares the single copy in Vendor.Nov02.{ow}"
        src=f"{m['plan']}@{m['plan_commit']} {m['section']} (intake copy {m['plan']}) :: {len(L)} pasted declaration(s) left out ({lines} lines)"
        out.append(f'''  - source: "{src.replace(chr(34),chr(39))}"
    node: left-out duplicate of {ow}
    stage: verified
    note: "unit 30 dedup (Tom 2026-11-02, relayed): the laid-out module Plans.Nov02.{K[k]} omits these declarations, which the intake copy pasted from {owp} (checked by normalised text modulo namespace qualification and the lemma/theorem keyword, and a dependency check); {share}. Declarations: {names.replace(chr(34),chr(39))}"
''')
open(REPO+'/dag/transfer.yaml','a',encoding='utf-8').write(''.join(out)); print(len(out))
