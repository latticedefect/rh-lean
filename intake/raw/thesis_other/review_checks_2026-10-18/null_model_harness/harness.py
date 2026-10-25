"""Null-model harness for the digit / RHS / vocabulary pipeline (2026-10-18).
Implements thesis_final/review_checks_2026-10-18/null_model_harness_requirements.md.
Pure Python 3; Brandt data from checks/ch5_checks.py; vocabulary and particle data read
verbatim from thesis_final/07_mass_spectrum/sage/13_rhs_reconstruction.sage.
Run from the repository root:  python3 -I thesis_final/review_checks_2026-10-18/null_model_harness/harness.py
"""
import sys, os, re, json, math, random, time
from fractions import Fraction as Fr
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
ROOT=os.path.abspath(os.path.join(os.path.dirname(__file__),"..","..",".."))
OUT=os.path.dirname(os.path.abspath(__file__))
t0=time.time()
# ---------------------------------------------------------------- Brandt data (independent of Sage)
src=open(os.path.join(ROOT,"checks","ch5_checks.py")).read().split('print("="*70)')[0]; ns={}; exec(src,ns)
brandt=ns['brandt']; charpoly=ns['charpoly']; matmul=ns['matmul']
def polydiv(num,den):
    num=[Fr(x) for x in num]; q=[]
    while len(num)>=len(den):
        f=num[0]/den[0]; q.append(f)
        for i in range(len(den)): num[i]-=f*den[i]
        num.pop(0)
    return q,num
def walkdata(p):
    K,order,seen,M,_=brandt(p); H=len(M); P=M; sig=[H]
    for k in range(1,7): sig.append(sum(P[i][i] for i in range(H))); P=matmul(P,M)
    NB6=sig[6]-10*sig[4]+24*sig[2]-8*H
    cp=charpoly(M); det=(-1)**H*cp[-1]
    q,r=polydiv(cp,[1,1,-1]); Qb1=None
    if all(x==0 for x in r):
        qb,rb=polydiv(q,[1,-3])
        if all(x==0 for x in rb):
            d=[c*(len(qb)-1-i) for i,c in enumerate(qb[:-1])]; Qb1=int(sum(d))
    return dict(H=H,sig=sig[1:5],NB6=NB6,det=det,Qb1=Qb1,cp=cp)
# ---------------------------------------------------------------- objects read verbatim from script 13
s13=open(os.path.join(ROOT,"thesis_final","07_mass_spectrum","sage","13_rhs_reconstruction.sage")).read()
vb=s13.index("vocab = {"); ve=s13.index("\n}\n",vb); VOCAB=eval(s13[vb+len("vocab = "):ve+2])
A=[[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],[0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]]
pb=s13.index("particles = ["); pe=s13.index("\n]\n",pb)
block=s13[pb+len("particles = "):pe+2].replace("QQ(50)/QQ(13)","Fr(50,13)")
PART=eval(block,{"Fr":Fr})   # (name, digits, bb, base, anchor, pdg, bb_formula)
ME=D("0.51099895069")
ATOMS=[1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,23,24,27,29,30,47,48,52,55,56,72,78,89,102,107,120,133,137,144,240,248]
CAP=10000
def build_sets(atoms):
    L1=set(atoms)|{-a for a in atoms}|{0}
    L2=set(L1)
    for u in atoms:
        for v in atoms:
            for x in (u+v,u-v,v-u,u*v):
                if abs(x)<=CAP: L2.add(x); L2.add(-x)
            if u%v==0 and abs(u//v)<=CAP: L2.add(u//v); L2.add(-(u//v))
            if v%u==0 and abs(v//u)<=CAP: L2.add(v//u); L2.add(-(v//u))
    L3=set(L2)
    for x in list(L2):
        for w in atoms:
            for y in (x+w,x-w):
                if abs(y)<=CAP: L3.add(y)
    return L1,L2,L3
L1,L2,L3=build_sets(ATOMS)
def level(x,sets=(L1,L2,L3),vocab=VOCAB):
    """0 = exact vocab name (not '?'), 1 = atom, 2 = two-term, 3 = three-term, 9 = unnamed"""
    if isinstance(x,Fr) and x.denominator!=1: return 9
    x=int(x)
    if x in vocab and vocab[x]!="?": return 0
    for i,S in enumerate(sets,1):
        if x in S: return i
    return 9
def rhs_of(d): return [sum(A[i][k]*d[k] for k in range(8)) for i in range(8)]
def digits_of(resid,base,n=8):
    x=Fr(resid); out=[]
    for k in range(n):
        v=x*base; dk=int(D(v.numerator)/D(v.denominator)).__class__(0)
        q=D(v.numerator)/D(v.denominator); dk=int(q.to_integral_value(rounding=ROUND_HALF_EVEN))
        out.append(dk); x=v-dk
    return out
def name_vector(bb,d,**kw):
    r=rhs_of(d); return [level(bb,**kw)]+[level(v,**kw) for v in r], r
getcontext().prec=50
results={"date":"2026-10-18","atoms":ATOMS,"vocab_size":len(VOCAB),"vocab_unnamed":sorted(k for k,v in VOCAB.items() if v=="?")}
# ---------------------------------------------------------------- naming capacity
cap={}
for Lr in (120,500,1700,5000):
    rng=range(-Lr,Lr+1); cap[Lr]={f"L{i}":sum(1 for x in rng if x in S)/len(rng) for i,S in enumerate((L1,L2,L3),1)}
    cap[Lr]["vocab"]=sum(1 for x in rng if x in VOCAB and VOCAB[x]!="?")/len(rng)
results["naming_capacity"]=cap
# ---------------------------------------------------------------- controls
proton=[p for p in PART if p[0]=="proton"][0]
dP=proton[1]; nvP,rP=name_vector(1836,dP)
resid=Fr(D("938.27208816")/ME)-1836; dP_rec=digits_of(resid,240)
ctrlP=dict(stored_digits=dP,recomputed_digits_from_target=dP_rec,match=dP_rec==dP,names=nvP,rhs=rP,all_named_level0=all(v==0 for v in nvP))
ctrlN=dict(backbone=2003,level=level(2003),pass_=level(2003)>=3,criterion="unnamed at the two-term level")
first_unnamed={f"L{i}":next(x for x in range(1,CAP) if x not in S) for i,S in enumerate((L1,L2,L3),1)}
count_unnamed_L3=sum(1 for x in range(1,CAP) if x not in L3)
results["controls"]={"planted_proton":ctrlP,"planted_prime_backbone":ctrlN,"first_unnamed_positive_integer":first_unnamed,"integers_below_10000_unnamed_at_three_term":count_unnamed_L3}
assert ctrlN["pass_"], "negative control failed"
# ---------------------------------------------------------------- real-data arm
real=[]
for name,d,bb,base,anch,pdg,bbf in PART:
    nv,r=name_vector(bb,d); real.append(dict(name=name,bb=str(bb),base=base,rhs=r,levels=nv,n_level0=sum(1 for v in nv if v==0),n_le2=sum(1 for v in nv if v<=2),n_le3=sum(1 for v in nv if v<=3)))
results["real"]=real
def summ(rows,key): 
    xs=sorted(r[key] for r in rows); n=len(xs)
    return dict(mean=sum(xs)/n,p2_5=xs[int(0.025*(n-1))],p97_5=xs[int(0.975*(n-1))],min=xs[0],max=xs[-1])
results["real_summary"]={k:summ(real,k) for k in ("n_level0","n_le2","n_le3")}
# ---------------------------------------------------------------- N1 random targets
def run_null(seed,N,lo,hi,base):
    rnd=random.Random(seed); rows=[]
    for _ in range(N):
        r=math.exp(rnd.uniform(math.log(lo),math.log(hi))); rD=Fr(D(repr(r)))
        bb=int(rD.__round__()); d=digits_of(rD-bb,base); nv,rh=name_vector(bb,d)
        rows.append(dict(bb=bb,levels=nv,n_level0=sum(1 for v in nv if v==0),n_le2=sum(1 for v in nv if v<=2),n_le3=sum(1 for v in nv if v<=3),bb_level=nv[0]))
    return rows
N1A=run_null(20261018,2000,2.0,9000.0,240); N1B=run_null(20261019,500,50.0,200.0,240); N1C=run_null(20261020,500,50.0,200.0,12)
results["N1"]={"A_me_anchor_base240":{k:summ(N1A,k) for k in ("n_level0","n_le2","n_le3")}|{"bb_named_le2":sum(1 for r in N1A if r["bb_level"]<=2)/len(N1A),"bb_named_le3":sum(1 for r in N1A if r["bb_level"]<=3)/len(N1A),"N":len(N1A)},
               "B_mp_anchor_base240":{k:summ(N1B,k) for k in ("n_level0","n_le2","n_le3")}|{"N":len(N1B)},
               "C_mp_anchor_base12":{k:summ(N1C,k) for k in ("n_level0","n_le2","n_le3")}|{"N":len(N1C)}}
# ---------------------------------------------------------------- N2 shuffled vocabulary
rnd=random.Random(20261021); named_keys=[k for k,v in VOCAB.items() if v!="?"]; real_rhs=[(int(r["bb"]) if "/" not in r["bb"] else None,r["rhs"]) for r in real]
def hits(keys):
    S=set(keys); return sum((1 if (bb is not None and bb in S) else 0)+sum(1 for v in rh if v in S) for bb,rh in real_rhs)
real_hits=hits(named_keys); shuf=[]
for _ in range(200):
    keys=set()
    for k in named_keys:
        m=abs(k); lo_,hi_=(0,0) if m==0 else (10**(len(str(m))-1),10**len(str(m))-1)
        x=rnd.randint(lo_,hi_)*(1 if k>=0 else -1); keys.add(x)
    shuf.append(hits(keys))
results["N2"]={"real_level0_hits":real_hits,"of":sum(1+8 for _ in real_rhs),"shuffled":summ([{"h":h} for h in shuf],"h")}
# ---------------------------------------------------------------- N3 swapped prime
int_bbs=[(r["name"],int(r["bb"])) for r in real if "/" not in r["bb"]]
N3={}
for p in (167,163,173,181,191,251):
    w=walkdata(p); walk=[v for v in (w["sig"]+[w["NB6"],w["det"],w["H"],w["Qb1"]]) if v is not None and v>0]
    S1,S2,S3=build_sets(sorted(set(ATOMS+walk)))
    named2=[n for n,bb in int_bbs if bb in S2]; named3=[n for n,bb in int_bbs if bb in S3]
    N3[p]=dict(sig=w["sig"],NB6=w["NB6"],det=w["det"],H=w["H"],Qb1=w["Qb1"],backbones_named_le2=len(named2),backbones_named_le3=len(named3),of=len(int_bbs),unnamed_le2=[n for n,bb in int_bbs if bb not in S2])
results["N3"]=N3
# ---------------------------------------------------------------- N4 lepton nulls (float, digit-free equation)
phi=(1+5**.5)/2; lnphi=math.log(phi); me=0.51099895069
def lep_data(p):
    w=walkdata(p); cp=[float(c) for c in w["cp"]]; dcp=[c*(len(cp)-1-i) for i,c in enumerate(cp[:-1])]; return w["H"],cp,dcp
def pv(P,x):
    r=0.0
    for c in P: r=r*x+c
    return r
def fixed(H,cp,dcp,b,c):
    n=b
    for _ in range(200):
        x=phi**n; nn=b+c*(x*pv(dcp,x)/pv(cp,x)-H)
        if abs(nn-n)<1e-13: return nn
        n=nn
    return n
def n4(p,k,lo,hi,N,seed,window,qmax,real_ppm):
    H,cp,dcp=lep_data(p); rnd=random.Random(seed); best=[]
    for _ in range(N):
        T=math.exp(rnd.uniform(math.log(lo),math.log(hi))); nt=math.log(T/me)/lnphi; bestppm=1e9
        for q in range(1,qmax+1):
            for a in range(int((nt-window)*q),int((nt+window)*q)+2):
                if math.gcd(a,q)!=1: continue
                b=a/q; c=k*b/144; n=fixed(H,cp,dcp,b,c); m=me*phi**n; ppm=abs(m/T-1)*1e6
                if ppm<bestppm: bestppm=ppm
        best.append(bestppm)
    best.sort(); return dict(N=N,frac_best_le_real=sum(1 for x in best if x<=real_ppm)/N,median_best_ppm=best[N//2],p10=best[N//10],p90=best[9*N//10],real_ppm=real_ppm)
results["N4"]={"muon_263_k3":n4(263,3,50.0,200.0,300,20261022,0.12,50,9.10),"tau_349_k6":n4(349,6,1000.0,3000.0,300,20261023,0.12,50,132.4)}
results["runtime_s"]=round(time.time()-t0,1)
json.dump(results,open(os.path.join(OUT,"results.json"),"w"),indent=1,default=str)
# ---------------------------------------------------------------- results.md
R=results; L=[]
L.append("# Null-model harness results (2026-10-18)\n")
L.append(f"Vocabulary: {R['vocab_size']} entries from script 13 §7, {len(R['vocab_unnamed'])} marked '?'. Atoms for levels 2–3: {len(ATOMS)} named integers. Runtime {R['runtime_s']} s.\n")
L.append("## Controls\n")
L.append(f"- Planted proton: stored digits {ctrlP['stored_digits']}, recomputed from the stored target {ctrlP['recomputed_digits_from_target']}, match = {ctrlP['match']}; all nine integers named at level 0 = {ctrlP['all_named_level0']}.")
L.append(f"- Planted prime backbone 2003: level {ctrlN['level']} (criterion: {ctrlN['criterion']}) → control {'PASS' if ctrlN['pass_'] else 'FAIL'}. First positive integer unnamed at each level: {first_unnamed}; integers below 10000 unnamed at the three-term level: {count_unnamed_L3}.\n")
L.append("## Naming capacity of the vocabulary (fraction of integers in [−L, L] that are nameable)\n")
L.append("| L | exact vocab | atoms | two-term | three-term |"); L.append("|---|---|---|---|---|")
for Lr,c in cap.items(): L.append(f"| {Lr} | {c['vocab']:.3f} | {c['L1']:.3f} | {c['L2']:.3f} | {c['L3']:.3f} |")
L.append("\n## Real particles (nine integers each: backbone + eight RHS)\n")
L.append("| particle | bb | level-0 named | ≤ two-term | ≤ three-term | levels |"); L.append("|---|---|---|---|---|---|")
for r in real: L.append(f"| {r['name']} | {r['bb']} | {r['n_level0']}/9 | {r['n_le2']}/9 | {r['n_le3']}/9 | {r['levels']} |")
rs=R["real_summary"]; L.append(f"\nMeans over the 15 particles: level-0 {rs['n_level0']['mean']:.2f}, ≤ two-term {rs['n_le2']['mean']:.2f}, ≤ three-term {rs['n_le3']['mean']:.2f}.\n")
L.append("## N1: random targets\n"); L.append("| batch | N | level-0 mean (95%) | ≤ two-term mean (95%) | ≤ three-term mean (95%) |"); L.append("|---|---|---|---|---|")
for k,v in R["N1"].items(): L.append(f"| {k} | {v['N']} | {v['n_level0']['mean']:.2f} ({v['n_level0']['p2_5']}–{v['n_level0']['p97_5']}) | {v['n_le2']['mean']:.2f} ({v['n_le2']['p2_5']}–{v['n_le2']['p97_5']}) | {v['n_le3']['mean']:.2f} ({v['n_le3']['p2_5']}–{v['n_le3']['p97_5']}) |")
L.append(f"\nRandom targets anchored on m_e: backbone nameable at ≤ two-term in {R['N1']['A_me_anchor_base240']['bb_named_le2']:.1%} of cases, ≤ three-term in {R['N1']['A_me_anchor_base240']['bb_named_le3']:.1%}.\n")
n2=R["N2"]; L.append(f"## N2: shuffled vocabulary\n\nReal vocabulary names {n2['real_level0_hits']} of {n2['of']} real integers at level 0. Two hundred random vocabularies of the same size and digit-length distribution name on average {n2['shuffled']['mean']:.1f} (95% range {n2['shuffled']['p2_5']}–{n2['shuffled']['p97_5']}).\n")
L.append("## N3: swapped prime (backbones of the 14 integer-backbone particles)\n"); L.append("| p | H | σ₁..σ₄ | NB₆ | det | Q_b′(1) | named ≤ two-term | ≤ three-term | unnamed at two-term |"); L.append("|---|---|---|---|---|---|---|---|---|")
for p,v in N3.items(): L.append(f"| {p} | {v['H']} | {v['sig']} | {v['NB6']} | {v['det']} | {v['Qb1']} | {v['backbones_named_le2']}/{v['of']} | {v['backbones_named_le3']}/{v['of']} | {v['unnamed_le2']} |")
L.append("\n## N4: digit-free lepton equation on random targets\n"); L.append("| arm | N | fraction of random targets whose best fraction (q ≤ 50) lands within the real residual | median best residual (ppm) | 10%–90% |"); L.append("|---|---|---|---|---|")
for k,v in R["N4"].items(): L.append(f"| {k} | {v['N']} | {v['frac_best_le_real']:.3f} (real {v['real_ppm']} ppm) | {v['median_best_ppm']:.1f} | {v['p10']:.1f}–{v['p90']:.1f} |")
open(os.path.join(OUT,"results.md"),"w").write("\n".join(L)+"\n")
print("\n".join(L))
