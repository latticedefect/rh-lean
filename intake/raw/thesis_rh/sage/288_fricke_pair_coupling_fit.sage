"""
288_fricke_pair_coupling_fit.sage (2026-09-03) — J_c = (B2+B2^T)/6 + c * (bonds inside Fricke-swapped pairs); at golden
levels the pairs inside the golden block, at controls all Fricke pairs. Scan (c, beta); Yang-Lee angles; gap ratios
r_k = (theta_{k+1}-theta_k)/(theta_{k+2}-theta_{k+1}) vs zeta's; fitted cell on (r1, r2); out-of-sample r3, r4, r5.
Usage: sage -python 288_fricke_pair_coupling_fit.sage
"""
import json, os, time
import numpy as np
from mpmath import mp, zetazero, polyroots, mpf, pi as mpi
from sage.all import BrandtModule, matrix, RDF, QQ
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "288_fricke_pair_coupling_fit")
t0 = time.time()
GAMMA = [float(zetazero(k).imag) for k in range(1, 9)]
RZ = [(GAMMA[k + 1] - GAMMA[k]) / (GAMMA[k + 2] - GAMMA[k + 1]) for k in range(6)]
CS = [round(x, 4) for x in np.linspace(0.0, 1.2, 25)]
BETAS = [0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.7, 1.0, 1.5]
open(OUT + ".jsonl", "w").close()


def level_data(p):
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows()
    A = np.array(matrix(RDF, B).numpy(), dtype=float); J = (A + A.T) / 6.0
    W = np.array(matrix(RDF, BrandtModule(p).hecke_matrix(p)).numpy(), dtype=float)
    assert np.allclose(W @ W, np.eye(n))
    pairs_all = sorted(set((min(i, int(np.argmax(W[i]))), max(i, int(np.argmax(W[i])))) for i in range(n) if int(np.argmax(W[i])) != i))
    K = matrix(QQ, B * B + B - 1).right_kernel().basis()
    golden_pairs = []
    for v in K:
        nz = [i for i in range(n) if v[i] != 0]
        if len(nz) == 2 and v[nz[0]] == -v[nz[1]]:
            golden_pairs.append((nz[0], nz[1]))
    return n, J, pairs_all, golden_pairs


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


def ratios(ang):
    return [((ang[k + 1] - ang[k]) / (ang[k + 2] - ang[k + 1]) if len(ang) > k + 2 and ang[k + 2] > ang[k + 1] else None) for k in range(6)]


results = {}
for p, mode in ((167, "golden"), (191, "golden"), (173, "all"), (179, "all"), (181, "all")):
    n, J, pairs_all, gp = level_data(p)
    pairs = gp if mode == "golden" else pairs_all
    print(f"p={p} n={n} mode={mode} pairs={pairs} (all Fricke pairs: {len(pairs_all)})", flush=True)
    bits, size = subset_tables(n)
    best = None
    for c in CS:
        Jc = J.copy()
        for i, j in pairs:
            Jc[i, j] += c; Jc[j, i] += c
        for beta in BETAS:
            if time.time() - t0 > 1500:
                break
            co = coeffs(Jc, beta, bits, size, n)
            ang, offc = angles(co)
            r = ratios(ang)
            row = dict(p=int(p), mode=mode, c=float(c), beta=float(beta), S1=offc, n_open=int(len(ang)), angles=[float(a) for a in ang[:8]],
                       ratios=[None if x is None else float(x) for x in r], elapsed_s=float(time.time() - t0))
            with open(OUT + ".jsonl", "a") as fh:
                fh.write(json.dumps(row) + "\n")
            if offc < 1e-9 and r[0] is not None and r[1] is not None:
                score = abs(r[0] - RZ[0]) + abs(r[1] - RZ[1])
                if best is None or score < best[0]:
                    best = (score, row)
            if r[0] is not None and (best is None or row is best[1]):
                pass
    if best:
        b = best[1]
        print(f"   FIT p={p}: c={b['c']} beta={b['beta']} S1={b['S1']:.1e} r1..r5={[None if x is None else round(x,3) for x in b['ratios'][:5]]}  zeta={[round(x,3) for x in RZ[:5]]}", flush=True)
        results[str(p)] = b
    maxr1 = max((row_r for row_r in [json.loads(l)["ratios"][0] for l in open(OUT + ".jsonl") if json.loads(l)["p"] == p] if row_r is not None), default=None)
    print(f"   max r1 over scan at p={p}: {maxr1}", flush=True)
    results[str(p) + "_max_r1"] = maxr1
json.dump(dict(meta=dict(cs=CS, betas=BETAS, zeta_ratios=RZ, elapsed_s=float(time.time() - t0)), results=results), open(OUT + ".json", "w"), indent=1)
print(f"saved {OUT}.json ({time.time()-t0:.0f}s)")
