"""
227_hilbert_bridge_gram.sage (2026-08-31)
H-227 (registered in proof.md before this run): the Hilbert-matrix bridge.
Levels p in {11, 23}; Brandt eigen-sequences to N=400 via Hecke recursion from
B_p(q) eigenvalues; gate the coefficientwise T2 eigen-equation; cuspidal
Hilbert Gram G_fg; defect vs (lam_g - lam_f) G_fg; Eisenstein divergence rate.
"""
import json
import numpy as np
os.makedirs("_out", exist_ok=True)
out = {}
for p in [11, 23]:
    B = BrandtModule(p)
    S = CuspForms(Gamma0(p), 2)
    nf = S.newforms('a')
    seqs = []
    for f in nf:
        # coefficient sequence to N (embed eigenvalue field to RR if needed)
        try:
            emb = f.base_ring().embeddings(RR)
            co = [float(emb[0](f.coefficient(n))) if emb else float(f.coefficient(n)) for n in range(1, 401)]
        except Exception:
            co = [float(f.coefficient(n)) for n in range(1, 401)]
        seqs.append(np.array(co))
    ns = np.arange(1, 401, dtype=float)
    # (a) gate: T2 eigen-equation coefficientwise: a(2n) + 2a(n/2)[2|n] = a2 * a(n), n <= 200
    gate = []
    for a in seqs:
        a2 = a[1]  # a(2)
        errs = []
        for n in range(1, 201):
            t = a[2*n-1] + (2*a[n//2-1] if n % 2 == 0 else 0.0)
            errs.append(abs(t - a2*a[n-1]))
        gate.append(max(errs))
    print("p=%d  forms=%d  gate max|T2a - a2*a| = %s" % (p, len(seqs), ["%.2e" % g for g in gate]), flush=True)
    # (b) Hilbert Gram on cusp forms + N-convergence probe
    H = 1.0/np.add.outer(ns, ns)
    G = np.zeros((len(seqs), len(seqs)))
    G200 = np.zeros_like(G)
    for i, a in enumerate(seqs):
        for j, b in enumerate(seqs):
            G[i, j] = a @ H @ b
            G200[i, j] = a[:200] @ H[:200, :200] @ b[:200]
    print("p=%d  Gram G:" % p, np.array2string(G, precision=5), flush=True)
    print("p=%d  N-convergence |G-G200|max = %.3e" % (p, np.max(np.abs(G-G200))), flush=True)
    # (c) defect on pairs: <a, H T2 b> - <T2 a, H b> vs (lam_b - lam_a) G_ab
    def T2seq(a):
        t = np.zeros_like(a)
        for n in range(1, 201):
            t[n-1] = a[2*n-1] + (2*a[n//2-1] if n % 2 == 0 else 0.0)
        return t
    rows = []
    for i, a in enumerate(seqs):
        for j, b in enumerate(seqs):
            if i >= j: continue
            Ta, Tb = T2seq(a), T2seq(b)
            lhs = float(a[:200] @ H[:200,:200] @ Tb[:200] - Ta[:200] @ H[:200,:200] @ b[:200])
            pred = float((seqs[j][1] - seqs[i][1]) * (a[:200] @ H[:200,:200] @ b[:200]))
            rows.append((i, j, lhs, pred, lhs/pred if abs(pred) > 1e-12 else float('nan')))
            print("p=%d pair(%d,%d): defect=%.6f  (lam_b-lam_a)G=%.6f  ratio=%.4f" % (p, i, j, lhs, pred, rows[-1][4]), flush=True)
    # (d) Eisenstein divergence: F(x) = sum sigma1(n) e^{-nx}, fit slope of log F vs log x
    xs = np.array([0.02, 0.01, 0.005, 0.0025])
    Fv = [float(sum(sigma(n,1)*np.exp(-n*x) for n in range(1, 4001))) for x in xs]
    slope = np.polyfit(np.log(xs), np.log(Fv), 1)[0]
    print("p=%d  Eisenstein theta-image slope (predict -2): %.4f" % (p, slope), flush=True)
    out["p%d" % p] = {"gate": [float(g) for g in gate], "G": G.tolist(),
                      "Gconv": float(np.max(np.abs(G-G200))),
                      "pairs": [[int(i), int(j), float(l), float(pr), float(r)] for i, j, l, pr, r in rows],
                      "eis_slope": float(slope)}
json.dump(out, open("_out/227_hilbert_bridge_gram.json", "w"), indent=1)
print("227 DONE", flush=True)
