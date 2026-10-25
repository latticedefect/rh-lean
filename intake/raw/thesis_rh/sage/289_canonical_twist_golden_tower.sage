"""
289_canonical_twist_golden_tower.sage (2026-09-03) — the canonical rule c = +-phi/2 on the bonds inside the golden Fricke
pairs at every golden level with n <= 22 (no per-level fitting); Yang-Lee angles, gap ratios r1..r5, S1, and the
max-norm distance of (r1..r4) to zeta's, per level and beta. Usage: sage -python 289_canonical_twist_golden_tower.sage
"""
import json, os, time
import numpy as np
from mpmath import mp, zetazero, polyroots, mpf, pi as mpi
from sage.all import BrandtModule, matrix, RDF, QQ
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "289_canonical_twist_golden_tower")
t0 = time.time()
PHI = (1 + 5 ** 0.5) / 2
G = [float(zetazero(k).imag) for k in range(1, 9)]
RZ = [(G[k + 1] - G[k]) / (G[k + 2] - G[k + 1]) for k in range(5)]
BETAS = [0.2, 0.3, 0.4, 0.5, 0.7, 1.0]
LEVELS = [107, 167, 191, 251]
open(OUT + ".jsonl", "w").close()


def level_data(p):
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows()
    A = np.array(matrix(RDF, B).numpy(), dtype=float); J = (A + A.T) / 6.0
    K = matrix(QQ, B * B + B - 1).right_kernel().basis()
    pairs, other = [], []
    for v in K:
        nz = [i for i in range(n) if v[i] != 0]
        if len(nz) == 2 and v[nz[0]] == -v[nz[1]]:
            pairs.append((nz[0], nz[1]))
        else:
            other.append([int(x) for x in v])
    return n, J, pairs, other


def subset_tables(N):
    idx = np.arange(1 << N, dtype=np.int64)
    bits = np.stack([((idx >> i) & 1) for i in range(N)], axis=1).astype(np.float64)
    return bits, bits.sum(axis=1).astype(np.int64)


def coeffs(J, beta, bits, size, N):
    d = J.sum(axis=1)
    cut = bits @ d - np.einsum("si,ij,sj->s", bits, J, bits)
    w = np.exp(-2.0 * beta * (cut - cut.min()))
    return np.bincount(size, weights=w, minlength=N + 1)


def angles(c):
    with mp.workdps(30):
        rts = polyroots([mpf(float(v)) for v in reversed(list(c / c.max()))], maxsteps=300, extraprec=120)
        offc = float(max(abs(abs(z) - 1) for z in rts))
        ang = sorted(set(round(float(abs(mp.arg(z))), 9) for z in rts if 1e-9 < float(abs(mp.arg(z))) < float(mpi) - 1e-9))
    return ang, offc


for p in LEVELS:
    n, J, pairs, other = level_data(p)
    print(f"p={p} n={n} golden pairs={pairs} non-pair kernel vectors={other}", flush=True)
    if n > 22 or not pairs:
        print("   skipped", flush=True); continue
    bits, size = subset_tables(n)
    for sign in (+1, -1):
        c = sign * PHI / 2
        Jc = J.copy()
        for i, j in pairs:
            Jc[i, j] += c; Jc[j, i] += c
        nneg = int(sum(1 for i in range(n) for j in range(i + 1, n) if Jc[i, j] < -1e-12))
        for beta in BETAS:
            co = coeffs(Jc, beta, bits, size, n)
            ang, offc = angles(co)
            rr = [((ang[k + 1] - ang[k]) / (ang[k + 2] - ang[k + 1]) if len(ang) > k + 2 else None) for k in range(5)]
            dist = max(abs(rr[k] - RZ[k]) for k in range(4)) if all(x is not None for x in rr[:4]) else None
            row = dict(p=int(p), n=int(n), c=float(c), beta=float(beta), S1=offc, n_negative_offdiag=nneg, n_open=int(len(ang)),
                       ratios=[None if x is None else float(x) for x in rr], dist_r1_r4=dist, elapsed_s=float(time.time() - t0))
            with open(OUT + ".jsonl", "a") as fh:
                fh.write(json.dumps(row) + "\n")
            print(f"   c={c:+.3f} beta={beta:.1f} S1={offc:.1e} negbonds={nneg} r1..r4={[None if x is None else round(x,3) for x in rr[:4]]} dist={None if dist is None else round(dist,3)}", flush=True)
print("zeta r1..r4:", [round(x, 3) for x in RZ[:4]])
print(f"saved {OUT}.jsonl ({time.time()-t0:.0f}s)")
