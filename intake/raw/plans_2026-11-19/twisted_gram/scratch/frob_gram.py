"""Quick test (not a receipt): the Frobenius-split Gram at the Brandt levels, against the η form.

Tom, 2026-11-19: "Yes, build it" (the Frobenius-split Gram at the Brandt levels). walk23/frob_vs_hecke.py: at the 23 walk the
Frobenius Gram (each power paired against the dual of the other) is the Weil form exactly, the Hecke Gram (each power and its
dual folded together) is at d = 0.45-0.72 from it. linear_gram (2026-11-14) used the Hecke Gram <B(m)P, B(n)P> = Σ_{d|(m,n)} d G(mn/d²),
G(k) = <P_η, B(k) P_η> = Σ_f w_f a_f(k).

The Frobenius split at every prime ℓ, with no root chosen: the average over both Frobenius roots of e^{±ikθ} is cos kθ =
½(U_k − U_{k−2})(cos θ), and a_f(ℓ^k) = ℓ^{k/2} U_k(cos θ_{f,ℓ}), so by multiplicativity
    F(k) = Σ_f w_f Π_{ℓ | k} cos(v_ℓ(k) θ_{f,ℓ}) = 2^{−ω(k)} Σ_{d² | k, d squarefree} μ(d) G(k/d²) / √(k/d²),
and the Frobenius Gram of the window samples x_n = g(log n − a − L/2) n^{−σ} is Σ_{m,n} x_m y_n F(mn / gcd(m, n)²): it depends on
m/n only (each integer against the dual of the other). Compared with Q_η = Arch₁₀₈ − Comb_η on linear_gram's spans, one free
scalar, next to linear_gram's Hecke Gram on the same samples.
Run (repo root): sage -python intake/raw/plans_2026-11-19/twisted_gram/scratch/frob_gram.py [p ...]
"""
import os, sys, math, importlib.util
import numpy as np
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..', '..'))
spec = importlib.util.spec_from_file_location('lg', os.path.join(ROOT, 'compute', 'sage', 'linear_gram', 'linear_gram.py'))
lg = importlib.util.module_from_spec(spec); spec.loader.exec_module(lg)
DATA = os.path.join(ROOT, 'compute', 'receipts', '2026-11-14_linear_gram', 'data')


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0: out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out


def Fseq(G, kmax):
    F = np.zeros(kmax + 1)
    for k in range(1, kmax + 1):
        fk = factor(k); primes = list(fk)
        tot = 0.0
        for mask in range(1 << len(primes)):
            d = 1; ok = True; sgn = 1
            for i, l in enumerate(primes):
                if mask >> i & 1:
                    if fk[l] < 2: ok = False; break
                    d *= l; sgn = -sgn
            if not ok: continue
            q = k // (d * d)
            tot += sgn * G[q] / math.sqrt(q)
        F[k] = tot / 2 ** len(primes)
    return F


def frob_kernel(F, ns):
    ns = np.asarray(ns, dtype=np.int64)
    g = np.gcd.outer(ns, ns)
    return F[(np.outer(ns, ns) // (g * g))]


levels = [int(x) for x in sys.argv[1:]] or [5003, 20021]
for p in levels:
    r = lg.Rows(p, DATA); N = p // 108
    F = Fseq(r.G11, (int(math.exp(max(lg.SHIFTS.values())) * N) + 2) ** 2)
    print(f'p {p} N {N}: F(1) = {F[1]:.4f} (G(1) = {r.G11[1]:.4f}); F(prime) = G(l)/(2 sqrt l), e.g. F(2) {F[2]:+.4f}, F(4) {F[4]:+.4f}, F(6) {F[6]:+.4f}', flush=True)
    for kind in lg.SPANS:
        sp = lg.Span(N, kind)
        Q = sp.Tt['Q_eta']
        for sname, sigma in list(lg.SIGMAS.items()) + [('0', 0.0)]:
            for aname, a in lg.SHIFTS.items():
                ns = lg.window_ns(N, a)
                if max(ns) ** 2 >= len(F) or max(ns) ** 2 >= r.NMAX + 1: continue
                C = sp.samples(ns, a, sigma)
                KF = frob_kernel(F, ns); KH = lg.kern(r.G11, ns)
                XF = lg.ortho(0.5 * (C @ KF @ C.T + (C @ KF @ C.T).T), sp.R)
                XH = lg.ortho(0.5 * (C @ KH @ C.T + (C @ KH @ C.T).T), sp.R)
                dF, cF = lg.dist(Q, XF); dH, cH = lg.dist(Q, XH)
                pa = lg.dist(sp.Tt['Arch108'], XF)[0]; pc = lg.dist(sp.Tt['-Comb_eta'], XF)[0]
                ev = np.linalg.eigvalsh(XF)
                print(f'p {p} {kind:6s} sigma {sname:3s} a {aname:2s}:  Frobenius d {dF:.3f} (c {cF:+.3g}; vs Arch {pa:.3f}, vs -Comb {pc:.3f}; '
                      f'eig {ev.min():+.2e}..{ev.max():+.2e})   Hecke d {dH:.3f}', flush=True)
