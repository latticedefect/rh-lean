"""
213_framework_primes_in_rank_conductors.py  (2026-08-23)

Do the framework primes appear in high-rank conductors beyond base rate?
Inputs: leaderboard bad_primes (prime support of N) + rank + torsion;
golden prime census (193). Tests:
  T1 small-prime bad-reduction spectrum by rank band (framework primes
     {2,3,5,7,11,13} vs next primes {17..47}).
  T2 golden-prime enrichment among bad primes in the census range
     [23,5477], with a label-permutation null (golden-ness shuffled over
     the primes that actually occur as bad primes in range).
  T3 167 and the cascade {23,67,107,167} occurrence vs base rate.
  T4 torsion vs rank (crystallographic-restriction / Mazur angle).
Numbers only; raw JSON + txt to _out.
"""
import json, os
from math import isqrt
random_seed = 12345

IN = "../../05_brandt_hamiltonian/sage/_in/elliptic_rank_leaderboard_2026-08-23.json"
GOLD = "_out/193_golden_prime_rules_pass1.json"
os.makedirs("_out", exist_ok=True)

raw = json.load(open(IN))
items = raw["curves"] if "curves" in raw else list(raw.values())[0]
curves = []
for x in items:
    if not isinstance(x, dict): continue
    curves.append({"id": str(x["id"]), "rank": int(x["rank_lower_bound"]),
                   "bad": sorted(int(p) for p in x["bad_primes"]),
                   "tors": int(__import__("math").prod(x["torsion"])) if isinstance(x.get("torsion"),list) and x["torsion"] else int(x.get("torsion") or 1)})
GOLDEN = set(json.load(open(GOLD))["golden_list_full"])   # 23..5477
GMAX = max(GOLDEN)

def sieve(n):
    s = [True]*(n+1); s[0]=s[1]=False
    for i in range(2, isqrt(n)+1):
        if s[i]:
            for j in range(i*i, n+1, i): s[j]=False
    return [i for i in range(2, n+1) if s[i]]
PRIMES_INRANGE = [p for p in sieve(GMAX) if p >= 23]
BASE_GOLD_FRAC = len(GOLDEN)/len(PRIMES_INRANGE)   # fraction of primes in [23,GMAX] that are golden

bands = [(0,5),(6,10),(11,15),(16,20),(21,25),(26,31)]
def band(r):
    for lo,hi in bands:
        if lo<=r<=hi: return "%d-%d"%(lo,hi)
    return "?"

out = {"n_curves": len(curves), "golden_n": len(GOLDEN), "golden_max": GMAX,
       "base_golden_frac_in_range": BASE_GOLD_FRAC}
lines = ["213 framework primes in rank conductors  n=%d curves" % len(curves),
         "golden primes: %d in [23,%d]; base golden fraction among primes in range = %.4f" % (len(GOLDEN),GMAX,BASE_GOLD_FRAC), ""]

# ---- T1 small-prime bad spectrum by band ----
small = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
FRAMEWORK = {2,3,5,7,11,13}
t1 = {}
lines.append("T1  fraction of curves with q | N, by rank band  (* = framework small prime)")
lines.append("band     n  " + " ".join(("%d%s"%(q,"*" if q in FRAMEWORK else "")).rjust(5) for q in small))
for lo,hi in bands:
    lst=[c for c in curves if lo<=c["rank"]<=hi]
    if not lst: continue
    row={str(q): sum(1 for c in lst if q in c["bad"])/len(lst) for q in small}
    t1["%d-%d"%(lo,hi)]={"n":len(lst),"frac":row}
    lines.append("%-6s %3d  "%("%d-%d"%(lo,hi),len(lst))+" ".join(("%.2f"%row[str(q)]).rjust(5) for q in small))
out["T1_small_prime_bad_spectrum"]=t1

# ---- T2 golden enrichment among in-range bad primes, permutation null ----
# per curve: in-range bad primes and how many are golden
recs=[]
for c in curves:
    inr=[p for p in c["bad"] if 23<=p<=GMAX]
    g=[p for p in inr if p in GOLDEN]
    recs.append({"id":c["id"],"rank":c["rank"],"n_inrange":len(inr),"n_golden":len(g),"golden":g,"inrange":inr})
tot_inr=sum(r["n_inrange"] for r in recs); tot_gold=sum(r["n_golden"] for r in recs)
obs_frac = tot_gold/tot_inr if tot_inr else 0.0
# rank-weighted statistic: sum over incidences of rank * [golden]  vs  sum rank*[in-range]
def stat(goldset):
    num=0.0; den=0.0
    for r in recs:
        for p in r["inrange"]:
            den+=r["rank"]
            if p in goldset: num+=r["rank"]
    return num/den if den else 0.0
obs_stat=stat(GOLDEN)
# permutation null: shuffle golden labels over the set of DISTINCT in-range primes that occur
occur=sorted({p for r in recs for p in r["inrange"]})
n_gold_occur=sum(1 for p in occur if p in GOLDEN)
import random
rng=random.Random(random_seed)
NPERM=20000
ge_frac=0; ge_stat=0; perm_fracs=[]
for _ in range(NPERM):
    lab=set(rng.sample(occur, n_gold_occur))
    # fraction statistic
    num=sum(1 for r in recs for p in r["inrange"] if p in lab)
    pf=num/tot_inr if tot_inr else 0.0
    perm_fracs.append(pf)
    if pf>=obs_frac: ge_frac+=1
    if stat(lab)>=obs_stat: ge_stat+=1
p_frac=(ge_frac+1)/(NPERM+1); p_stat=(ge_stat+1)/(NPERM+1)
perm_mean=sum(perm_fracs)/len(perm_fracs)
out["T2_golden_enrichment"]={"tot_inrange":tot_inr,"tot_golden":tot_gold,"obs_frac":obs_frac,
    "base_frac":BASE_GOLD_FRAC,"perm_mean_frac":perm_mean,"n_distinct_inrange":len(occur),
    "n_golden_occur":n_gold_occur,"obs_rankweighted_stat":obs_stat,
    "p_frac_ge":p_frac,"p_rankweighted_ge":p_stat,"nperm":NPERM}
lines += ["",
  "T2  golden primes among in-range (23..%d) bad primes"%GMAX,
  "  total in-range bad-prime incidences: %d ; golden: %d ; obs golden fraction = %.4f"%(tot_inr,tot_gold,obs_frac),
  "  base golden fraction among primes in range           = %.4f"%BASE_GOLD_FRAC,
  "  permutation-null mean golden fraction                = %.4f"%perm_mean,
  "  distinct in-range primes occurring = %d, of which golden = %d"%(len(occur),n_gold_occur),
  "  p(obs golden fraction >= )        = %.4f  (%d perms)"%(p_frac,NPERM),
  "  rank-weighted golden stat obs = %.4f ; p(>=) = %.4f"%(obs_stat,p_stat)]
# golden fraction by band
lines.append("  golden fraction of in-range bad primes, by band:")
gb={}
for lo,hi in bands:
    lst=[r for r in recs if lo<=r["rank"]<=hi]
    ti=sum(r["n_inrange"] for r in lst); tg=sum(r["n_golden"] for r in lst)
    gb["%d-%d"%(lo,hi)]={"n":len(lst),"inrange":ti,"golden":tg,"frac":(tg/ti if ti else None)}
    lines.append("    %-6s inrange=%4d golden=%3d frac=%s"%("%d-%d"%(lo,hi),ti,tg,("%.3f"%(tg/ti) if ti else "nan")))
out["T2_golden_by_band"]=gb

# ---- T3 167 and cascade ----
casc=[23,67,107,167]
t3={}
lines += ["","T3  occurrence of 167 and the cascade {23,67,107,167} as bad primes, by band  (base rate 1/p shown)"]
for tgt,name in [(167,"167"),(casc,"cascade")]:
    lines.append("  target=%s"%name)
    for lo,hi in bands:
        lst=[c for c in curves if lo<=c["rank"]<=hi]
        if not lst: continue
        if isinstance(tgt,int):
            f=sum(1 for c in lst if tgt in c["bad"])/len(lst)
        else:
            f=sum(1 for c in lst if any(t in c["bad"] for t in tgt))/len(lst)
        t3.setdefault(name,{})["%d-%d"%(lo,hi)]=f
        lines.append("    %-6s frac=%.3f (n=%d)"%("%d-%d"%(lo,hi),f,len(lst)))
out["T3_167_cascade"]=t3

# ---- T4 torsion vs rank ----
t4={}
lines += ["","T4  mean torsion order by rank band (crystallographic/Mazur angle)"]
for lo,hi in bands:
    lst=[c for c in curves if lo<=c["rank"]<=hi]
    if not lst: continue
    tv=[c["tors"] for c in lst if c["tors"]>0]
    mt=(sum(tv)/len(tv)) if tv else None
    frac_triv=sum(1 for c in lst if c["tors"]<=1)/len(lst)
    t4["%d-%d"%(lo,hi)]={"n":len(lst),"mean_tors":mt,"frac_trivial":frac_triv,
                          "tors_values":sorted(set(c["tors"] for c in lst))}
    lines.append("  %-6s n=%3d mean_tors=%s frac_trivial=%.2f values=%s"%(
        "%d-%d"%(lo,hi),len(lst),("%.2f"%mt if mt else "nan"),frac_triv,sorted(set(c["tors"] for c in lst))))
out["T4_torsion"]=t4

json.dump(out, open("_out/213_framework_primes_in_rank_conductors.json","w"), indent=1)
open("_out/213_framework_primes_in_rank_conductors.txt","w").write("\n".join(lines)+"\n")
print("\n".join(lines))
