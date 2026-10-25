"""
30_high_q_regime.sage
What are the HIGH q levels (q approaching p) doing? Import saved cells, characterize the
high-q regime per prime: edge density, curvature, Ramanujan saturation, and the shape of the
cuspidal spectrum (is a_q/2sqrt(q) equidistributing = Sato-Tate?). Plain readout, no spin.
2026-06-29.
"""
import json, os, glob, math

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]

def cells_for(p):
    out = {}
    for fn in glob.glob(os.path.join(RAW, "p%d_q*.json" % p)):
        c = json.load(open(fn)); out[c['q']] = c
    return out

print("HIGH-q REGIME (q in [p/2, p), i.e. deep interior, excluding the q=p singularity)")
print("%5s %4s | %7s %7s %8s %9s | %s" % ("p","dim","edge%","<kappa>","Ram.sat","cusp/2sqrtq","spectrum shape (cusp eigenvalues / 2sqrt q)"))
print("-"*110)
for p in FRAMEWORK:
    cs = cells_for(p); n = cs[2]['dim']
    hi = [q for q in sorted(cs) if p/2 <= q < p]
    if not hi: hi = [q for q in sorted(cs) if q < p][-3:]
    ep=[];mk=[];sat=[];allnorm=[]
    for q in hi:
        c=cs[q]; ev=sorted(c['eigenvalues'],reverse=True); cusp=ev[1:]
        ne=len(c['edges']); maxe=n*(n-1)//2; ep.append(100*ne/maxe)
        kap=[e[5] for e in c['edges']]; mk.append(sum(kap)/len(kap))
        mc=max(abs(e) for e in cusp); sat.append(mc/(2*math.sqrt(q)))
        allnorm += [e/(2*math.sqrt(q)) for e in cusp]   # Sato-Tate variable in [-1,1]
    import statistics
    # how uniformly do the normalized cuspidal eigenvalues fill [-1,1]?
    allnorm.sort()
    insidepct = 100*sum(1 for x in allnorm if -1<=x<=1)/len(allnorm)
    print("%5d %4d | %6.1f%% %+7.3f %8.3f %9d | mean=%.2f sd=%.2f, %.0f%% in [-1,1], range[%.2f,%.2f]" % (
        p,n, statistics.mean(ep), statistics.mean(mk), statistics.mean(sat), len(allnorm),
        statistics.mean(allnorm), statistics.pstdev(allnorm), insidepct, allnorm[0], allnorm[-1]))

print()
print("q=p singularity (Atkin-Lehner) for contrast:")
for p in FRAMEWORK:
    c=cells_for(p)[p]; ev=c['eigenvalues']; ne=len(c['edges'])
    npos=sum(1 for e in ev if e>1e-6); nneg=sum(1 for e in ev if e<-1e-6)
    print("  p=%-4d edges=%-3d eigenvalues all +-1: (n+,n-)=(%d,%d)" % (p,ne,npos,nneg))
