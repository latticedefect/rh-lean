import os,re,sys,collections
R='intake/raw'
G='plans_2026-12-12/glued_genus'
hint={'WalkEntropy':'plans_2026-11-17/ym_gap_newer','LatticeClasses':'plans_2026-11-17/ym_gap_newer','HolonomyTrace':'plans_2026-11-17/ym_gap_newer','EvenOddTrace':'plans_2026-11-17/ym_gap_newer','KerrOrbits':'plans_2026-11-17/ym_gap_newer','HeckeMatch':'plans_2026-11-07/weil_positivity','TraceDoubling':'plans_2026-11-15/ym_krein_pencil','TraceConcentration':'plans_2026-11-15/ym_krein_pencil','HeckeTouch':'plans_2026-11-22/hecke_touch','ErgoBand':'plans_2026-11-22/hecke_touch','ErgoTemp':'plans_2026-11-22/hecke_touch','LatchClose':'plans_2026-11-20/level_join','FirstRung':'plans_2026-11-20/level_join','HconvCore':'plans_2026-11-21/hconv','TowerDoors':'plans_2026-11-21/tower_doors','OAIStatements':'plans_2026-12-13/phase_independence','PhaseIndependence':'plans_2026-12-13/phase_independence','Rank16Defs':'plans_2026-12-13/rank16_holonomy','Cyclotomic16':'plans_2026-12-13/rank16_holonomy','Rank16Reduction':'plans_2026-12-13/rank16_holonomy','Rank16Holonomy':'plans_2026-12-13/rank16_holonomy','Octavians':'plans_2026-11-01/connect_groups'}
def resolve(m, fromdir):
    if m.startswith(('Mathlib','Vendor.','Theorems.','Definitions.','Solutions.','P2M','ForMathlib','Certificates','Batteries','Aesop','Qq','Plausible','Lean','Init','Std','LeanSearchClient','ImportGraph','ProofWidgets')): return None
    p=m.replace('.','/')+'.lean'
    if m.startswith('Lib.'): return None
    if m in hint: return os.path.join(hint[m],p)
    if os.path.exists(os.path.join(R,fromdir,p)): return os.path.join(fromdir,p)
    if os.path.exists(os.path.join(R,G,p)): return os.path.join(G,p)
    # search flt chain dirs
    for d in ['plans_2026-11-19/flt_ramanujan','plans_2026-11-16/brandt_ramanujan']:
        for root,_,fs in os.walk(os.path.join(R,d)):
            q=os.path.join(root,os.path.basename(p))
            if os.path.relpath(q,R).endswith(p) and os.path.exists(q): return os.path.relpath(q,R)
    return 'UNRESOLVED:'+m
seen={}; order=[]
def visit(f):
    if f in seen: return
    seen[f]=[]
    src=open(os.path.join(R,f)).read()
    imps=re.findall(r'^import (\S+)',src,re.M)
    base=os.path.dirname(f) if 'grh_port' not in f else G
    for m in imps:
        r=resolve(m, os.path.dirname(f))
        if r is None: continue
        seen[f].append((m,r))
        if r.startswith('UNRESOLVED'): continue
        visit(r)
    order.append(f)
roots=sys.argv[1:]
for r in roots: visit(r)
dirs=collections.Counter(os.path.dirname(f) if 'grh_port' not in f else G+'/grh_port' for f in order)
for d,c in sorted(dirs.items()): print(c,d)
print(len(order),'files')
for f in order:
    u=[m for m,r in seen[f] if r.startswith('UNRESOLVED')]
    if u: print('UNRESOLVED in',f,u)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure_order.txt'),'w').write('\n'.join(f+'\t'+' '.join(m+'='+r for m,r in seen[f]) for f in order))
