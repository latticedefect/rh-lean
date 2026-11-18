"""low_spectrum (quick test): the lowest photon-free eigenvalues of the level-x form (widen_budget.level, exact cache, mp),
to see which levels have a near-degenerate bottom. Usage: sage -python low_spectrum.py <cache.json> <J> <dps> <x,x,...> [comb]"""
import sys, os, time
from fractions import Fraction
import mpmath as mp
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 5))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "widen_budget"))
import widen_budget as wb
cache, J, dps, xs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), [int(t) for t in sys.argv[4].split(",")]
comb = Fraction(sys.argv[5]) if len(sys.argv) > 5 else Fraction(1)
mp.mp.dps = dps
data = wb._load(cache, mp, J); nodes = wb.gl_nodes(mp, 300)
for x in xs:
    t0 = time.time()
    L = wb.level(mp, data, nodes, x, J, mp.mpf(comb))
    A = L["Ar"] + wb.msum(mp, J, L["Pr"].values()); G, c = L["G"], L["c"]
    d = [1 / mp.sqrt(G[i, i]) for i in range(J)]
    Am = mp.matrix(J, J)
    for i in range(J):
        for j in range(J): Am[i, j] = A[i, j] * d[i] * d[j]
    cm = mp.matrix([c[i] * d[i] for i in range(J)])
    Z = []
    for k in range(J):
        v = mp.matrix([1 if i == k else 0 for i in range(J)])
        for w in [cm / mp.norm(cm)] + Z: v = v - (w.T * v)[0] * w
        if mp.norm(v) > mp.mpf(10) ** (-dps // 3) and len(Z) < J - 1: Z.append(v / mp.norm(v))
    Zm = mp.matrix(J, J - 1)
    for k, v in enumerate(Z):
        for i in range(J): Zm[i, k] = v[i]
    ev = sorted(mp.eigsy(Zm.T * Am * Zm, eigvals_only=True))
    lo = ev[:6]
    print(f"x={x} J={J} dps={dps} comb={comb} primes {sorted(L['Pr'].keys())}: lowest " + ", ".join(mp.nstr(e, 6) for e in lo)
          + "; ratios mu1/mu0 " + mp.nstr(lo[1] / lo[0], 6) + ", mu2/mu1 " + mp.nstr(lo[2] / lo[1], 6)
          + f"  ({time.time()-t0:.0f}s)", flush=True)
