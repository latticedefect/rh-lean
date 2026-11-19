"""Quick test (not a receipt): the twisted Gram, Re<v_g, W v_h>, against the Weil form.

Tom, 2026-11-19: "I don't think you twisted the grams why it never works or have the codes", "they are the same thing" (the
phase twist e^{iθ}, the Fricke twist and the codes' x -> -1/x are one involution, τ -> -1/τ). The record's linear_gram
(2026-11-14, NEG) built level vectors v_g = Σ_n g(log n − a − L/2) n^{−σ} B(n) P_η at the Brandt levels 5003, 20021 and
compared the Eichler Gram 𝒢 and the sector Grams 𝒢^± = ½(𝒢 ± 𝒢^W) with the η form Q_η = Arch₁₀₈ − Comb_η (one free scalar), and a
nonnegative mix of 𝒢^±. The twisted Gram 𝒢^W(g, h) = Re<v_g, W v_h> itself (indefinite) was never compared, nor a free-sign mix.
Here, from linear_gram's stored rows and its own code (read-only): d(Q_η, 𝒢^W), its inertia, its distance to the two pieces
(Arch₁₀₈, −Comb_η), and the best free-sign mix a𝒢 + b𝒢^W, against the registered 𝒢, 𝒢⁺, 𝒢⁻.
Run (repo root): sage -python intake/raw/plans_2026-11-19/twisted_gram/scratch/twisted_gram.py [p ...]
"""
import os, sys, importlib.util
import numpy as np
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..', '..'))
spec = importlib.util.spec_from_file_location('lg', os.path.join(ROOT, 'compute', 'sage', 'linear_gram', 'linear_gram.py'))
lg = importlib.util.module_from_spec(spec); spec.loader.exec_module(lg)
DATA = os.path.join(ROOT, 'compute', 'receipts', '2026-11-14_linear_gram', 'data')

levels = [int(x) for x in sys.argv[1:]] or [5003, 20021]
for p in levels:
    r = lg.Rows(p, DATA); N = p // 108
    for kind in lg.SPANS:
        sp = lg.Span(N, kind)
        Q = sp.Tt['Q_eta']; nQ = np.linalg.norm(Q)
        for sname, sigma in lg.SIGMAS.items():
            for aname, a in lg.SHIFTS.items():
                ns = lg.window_ns(N, a)
                if max(ns) ** 2 >= r.NMAX + 1: continue
                C = sp.samples(ns, a, sigma)
                K = lg.kernels(lg.seq_sets(r, N)['all'], ns, p, False)
                q = lambda Kx: 0.5 * (C @ Kx @ C.T + (C @ Kx @ C.T).T)
                G, GW = q(K['eta|G']), q(K['eta|W'])
                Gt, GWt = lg.ortho(G, sp.R), lg.ortho(GW, sp.R)
                dG = lg.dist(Q, Gt)[0]
                dGp = lg.dist(Q, lg.ortho(0.5 * (G + GW), sp.R))[0]; dGm = lg.dist(Q, lg.ortho(0.5 * (G - GW), sp.R))[0]
                dW, cW = lg.dist(Q, GWt)
                A = np.stack([Gt.ravel(), GWt.ravel()], axis=1)
                coef, *_ = np.linalg.lstsq(A, Q.ravel(), rcond=None)
                dmix = float(np.linalg.norm(Q.ravel() - A @ coef) / nQ)
                ins = lg.inertia(GW, sp.Nm)[0]
                pieces = {t: lg.dist(sp.Tt[t], GWt)[0] for t in ('Arch108', '-Comb_eta') if t in sp.Tt}
                print(f'p {p} N {N} {kind:6s} sigma {sname:3s} a {aname:2s}:  d(G) {dG:.3f}  d(G+) {dGp:.3f}  d(G-) {dGm:.3f}  |  '
                      f'twisted d(GW) {dW:.3f} (c {cW:+.3g}, inertia {ins}; vs Arch {pieces.get("Arch108", float("nan")):.3f}, '
                      f'vs -Comb {pieces.get("-Comb_eta", float("nan")):.3f})  |  free mix a G + b GW: d {dmix:.3f} (a {coef[0]:+.3g}, b {coef[1]:+.3g})',
                      flush=True)
