"""ground_state (registered: compute/receipts/2026-10-30_ground_state/proposal.md).
Ground state of the band pencil and the real zeros of its Fourier transform, against the zeta zeros.
Usage: sage -python ground_state.py <out.json>"""
import sys, json
import mpmath as mp
mp.mp.dps = 40
OUT = sys.argv[1]
GAM = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832]
LOG2 = mp.log(2)
def k(t): return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
def sj(n, x): return mp.sqrt(mp.pi / (2 * x)) * mp.besselj(n + mp.mpf(1) / 2, x) if x != 0 else (mp.mpf(1) if n == 0 else mp.mpf(0))
def si(n, x): return mp.sqrt(mp.pi / (2 * x)) * mp.besseli(n + mp.mpf(1) / 2, x)
def gl_nodes(n):
    out = []
    for r in range(1, n + 1):
        x = mp.cos(mp.pi * (r - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
            dp = n * (x * p1 - p0) / (x ** 2 - 1); dx = p1 / dp; x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 5): break
        p0, p1 = mp.mpf(1), x
        for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
        dp = n * (x * p1 - p0) / (x ** 2 - 1)
        out.append((x, 2 / ((1 - x ** 2) * dp ** 2)))
    return out
GL = gl_nodes(40)
def pencil(x0, T, J):
    a = mp.log(x0) / 2; prime2 = x0 >= 2
    m = lambda t: k(t) - (2 * LOG2 / mp.sqrt(2) * mp.cos(t * LOG2) if prime2 else 0)
    comb = LOG2 / mp.sqrt(2) if prime2 else 0
    chat = lambda i, t: 2 * a * (-1) ** i * sj(2 * i, a * t)
    G = [2 * a / (4 * i + 1) for i in range(J)]; M0 = [2 * a * si(2 * i, a / 2) for i in range(J)]
    nodes = [(u + (x + 1) / 2, w / 2) for u in range(T) for x, w in GL]
    mu = k(T) - 2 * comb; mv = [m(t) - mu for t, _ in nodes]
    C = [[chat(i, t) for t, _ in nodes] for i in range(J)]
    N = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            s = mp.fsum(w * C[i][n] * C[j][n] * mv[n] for n, (t, w) in enumerate(nodes))
            Mij = 2 * M0[i] * M0[j] + (mu * G[i] if i == j else 0) + s / mp.pi
            N[i, j] = N[j, i] = Mij / mp.sqrt(G[i] * G[j])
    E, Q = mp.eigsy(N)
    order = sorted(range(J), key=lambda r: E[r])
    return a, G, chat, E, Q, order
def zeros_of(f, lo=0.01, hi=60.0, step=0.01):
    zs = []; t = lo; ft = f(t)
    while t < hi:
        t2 = t + step; f2 = f(t2)
        if ft == 0: zs.append(t)
        elif ft * f2 < 0:
            l, r, fl = t, t2, ft
            for _ in range(40):
                mid = (l + r) / 2; fm = f(mid)
                if fl * fm <= 0: r = mid
                else: l, fl = mid, fm
            zs.append((l + r) / 2)
        t, ft = t2, f2
    return zs
res = {'settings': []}
for (x0s, T, J) in [('3/2', 15, 8), ('199/100', 20, 12), ('299/100', 45, 20), ('299/100', 45, 30), ('299/100', 45, 45)]:
    x0 = mp.mpf(x0s.split('/')[0]) / mp.mpf(x0s.split('/')[1])
    a, G, chat, E, Q, order = pencil(x0, T, J)
    out = {'x0': x0s, 'T': T, 'J': J, 'lambda': [float(E[r]) for r in order[:3]]}
    for rank in (0, 1):
        v = [Q[i, order[rank]] for i in range(J)]; c = [v[i] / mp.sqrt(G[i]) for i in range(J)]
        ghat = lambda t: float(mp.fsum(c[i] * chat(i, mp.mpf(t)) for i in range(J)))
        zs = zeros_of(ghat)
        out['eig%d_zeros' % rank] = zs
        out['eig%d_dist_to_gamma' % rank] = [min([abs(z - g) for z in zs], default=None) for g in GAM]
    res['settings'].append(out); print(x0s, T, J, 'lambda_min', out['lambda'][0], 'zeros', [round(z, 4) for z in out['eig0_zeros'][:8]], flush=True)
    json.dump(res, open(OUT, 'w'), indent=1)
