"""
290_prime_gas_crystal_coupling.sage (2026-09-03) — zero-field ferromagnet on the first n primes with fugacity
weights log p (centered), couplings J_pq = Tr(B_p B_q)/((p+1)(q+1)) from the Brandt matrices at level 167, golden
strengthening c * Tr((B_p B_q)|V_a)/((p+1)(q+1)) with V_a = ker(B_2^2 + B_2 - 1); zeros of R(t) = sum_S w(S) cos(t m(S))
on t in (0, 8], gap ratios r1..r4, max-norm distance to zeta's (1.727, 0.737, 2.157, 0.540).
Usage: sage -python 290_prime_gas_crystal_coupling.sage
"""
import os, sys, json, time
import numpy as np
from scipy.optimize import brentq
from sage.all import BrandtModule, matrix, QQ, RDF, primes_first_n, identity_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "290_prime_gas_crystal_coupling")
LEVEL = 167
NS = [12, 14]
PHI = (1 + 5 ** 0.5) / 2
CS = [0.0, PHI / 2, -PHI / 2]
BETAS = [0.05, 0.1, 0.2, 0.3, 0.5, 1.0]
RZ = [1.7267, 0.7369, 2.1571, 0.5399]
TMAX, DT = 8.0, 1e-3
t0 = time.time()

BM = BrandtModule(LEVEL)
prs = [int(p) for p in primes_first_n(max(NS))]
Bp = {p: matrix(QQ, BM.hecke_matrix(p)) for p in prs}
n15 = Bp[2].nrows()
Va = (Bp[2] ** 2 + Bp[2] - identity_matrix(QQ, n15)).right_kernel()
P = matrix(QQ, [list(v) for v in Va.basis()]).transpose()
def restrict(B):
    return matrix(QQ, [list(P.solve_right(B * P.column(k))) for k in range(P.ncols())]).transpose()
Bva = {p: restrict(Bp[p]) for p in prs}
print(f"level={LEVEL} dim={n15} dim V_a={Va.dimension()} primes={prs} ({time.time()-t0:.0f}s)", flush=True)

def couplings(ps):
    n = len(ps); J = np.zeros((n, n)); G = np.zeros((n, n))
    for a in range(n):
        for b in range(a + 1, n):
            p, q = ps[a], ps[b]
            J[a, b] = J[b, a] = float((Bp[p] * Bp[q]).trace()) / ((p + 1) * (q + 1))
            G[a, b] = G[b, a] = float((Bva[p] * Bva[q]).trace()) / ((p + 1) * (q + 1))
    return J, G

def subset_tables(N):
    idx = np.arange(1 << N, dtype=np.int64)
    return np.stack([((idx >> i) & 1) for i in range(N)], axis=1).astype(np.float64)

def zeros_of(w, m):
    ts = np.arange(DT, TMAX + DT, DT)
    R = np.empty_like(ts)
    for a in range(0, len(ts), 1000):
        R[a:a + 1000] = np.cos(np.outer(ts[a:a + 1000], m)) @ w
    f = lambda t: float(np.cos(t * m) @ w)
    zs = []
    for k in np.nonzero(np.sign(R[:-1]) * np.sign(R[1:]) < 0)[0]:
        zs.append(brentq(f, ts[k], ts[k + 1], xtol=1e-12))
        if len(zs) >= 6: break
    return zs, float(R[0] / w.sum())

rows = []
open(OUT + ".jsonl", "w").close()
for n in NS:
    ps = prs[:n]; logs = np.log(np.array(ps, dtype=float))
    J0, G = couplings(ps)
    bits = subset_tables(n)
    m = bits @ logs - logs.sum() / 2
    print(f"n={n} pmax={ps[-1]} free-comb lowest pi/log(pmax)={np.pi/np.log(ps[-1]):.4f} "
          f"J0 range=[{J0[np.triu_indices(n,1)].min():.4f}, {J0[np.triu_indices(n,1)].max():.4f}] "
          f"G range=[{G[np.triu_indices(n,1)].min():.4f}, {G[np.triu_indices(n,1)].max():.4f}]", flush=True)
    for c in CS:
        Jc = J0 + c * G
        offd = Jc[np.triu_indices(n, 1)]
        nneg = int((offd < -1e-12).sum())
        print(f"  c={c:+.3f} minJ={offd.min():.4f} negbonds={nneg}", flush=True)
        if nneg > 0:
            row = dict(n=int(n), c=float(c), beta=None, minJ=float(offd.min()), n_negative_offdiag=nneg, skipped=True)
            rows.append(row); open(OUT + ".jsonl", "a").write(json.dumps(row) + "\n")
            continue
        d = Jc.sum(axis=1)
        cut = bits @ d - np.einsum("si,ij,sj->s", bits, Jc, bits)
        for beta in BETAS:
            w = np.exp(-2.0 * beta * (cut - cut.min()))
            zs, r0 = zeros_of(w, m)
            rr = [((zs[k + 1] - zs[k]) / (zs[k + 2] - zs[k + 1]) if len(zs) > k + 2 else None) for k in range(4)]
            dist = max(abs(rr[k] - RZ[k]) for k in range(4)) if all(x is not None for x in rr) else None
            row = dict(n=int(n), c=float(c), beta=float(beta), minJ=float(offd.min()), n_negative_offdiag=0,
                       zeros=[float(z) for z in zs], ratios=[None if x is None else float(x) for x in rr],
                       dist_r1_r4=None if dist is None else float(dist),
                       lowest_over_free=float(zs[0] * np.log(ps[-1]) / np.pi) if zs else None,
                       elapsed_s=float(time.time() - t0))
            rows.append(row); open(OUT + ".jsonl", "a").write(json.dumps(row) + "\n")
            print(f"    beta={beta:<4} zeros={[round(z,4) for z in zs]} r1..r4={[None if x is None else round(x,3) for x in rr]} "
                  f"dist={None if dist is None else round(dist,3)} lowest/free={row['lowest_over_free']:.3f}", flush=True)
json.dump(dict(level=LEVEL, primes=prs, zeta_ratios=RZ, rows=rows), open(OUT + ".json", "w"), indent=1)
print(f"zeta r1..r4: {RZ}\nsaved {OUT}.json ({time.time()-t0:.0f}s)", flush=True)
