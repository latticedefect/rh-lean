import json,collections
REPO='/Users/tomblackburn/Developer/rh-lean'
P=json.load(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/cfgparts.json'))
C=json.load(open(REPO+'/scripts/pipeline/units/unit29.json'))
K={'CS':'CastelnuovoSeveri','E8H':'E8Hodge','HR':'HodgeRealisation','NH':'NaturalHodge','E8A':'E8Absorption','DL':'DLadder','DLL':'DLadderLow','DL4':'DLadderFour','CB':'CascadeBridge','H167':'Hum167'}
MO={m['module'].split('.')[-1]:m for m in C['modules']}
out=[]
for k,p in P.items():
    if not p['omit']: continue
    m=MO[K[k]]; by=collections.defaultdict(list)
    for s,e,n,o in p['omit']: by[o].append((s,e,n))
    for o,L in by.items():
        ow=K[o]; om=MO[ow]
        names=', '.join(n for _,_,n in sorted(L)); lines=sum(e-s+1 for s,e,_ in L)
        src=f"{m['plan']}@{m['plan_commit']} {m['section']} (intake copy {m['plan']}) :: {len(L)} pasted declaration(s) left out ({lines} lines)"
        out.append(f'''  - source: "{src.replace(chr(34),chr(39))}"
    node: left-out duplicate of {ow}
    stage: verified
    note: "unit 29 dedup (Tom 2026-11-02, relayed): the laid-out module Plans.Nov02.{K[k]} omits these declarations, which the intake copy pasted from {om['plan']} (checked by normalised text, equal section variables and a dependency check); it imports Plans.Nov02.{ow} and opens the owner namespace (one source patch), so the vendored module shares the single copy in Vendor.Nov02.{ow}. Declarations: {names.replace(chr(34),chr(39))}"
''')
open(REPO+'/dag/transfer.yaml','a',encoding='utf-8').write(''.join(out)); print(len(out))
