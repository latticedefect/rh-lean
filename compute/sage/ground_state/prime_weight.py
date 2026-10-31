"""prime_weight (registered: compute/receipts/2026-10-30_prime_weight/proposal.md).
The band pencil at x0 = 2.99 with the prime-2 weight scaled by lam: lambda_min(lam), the critical lam*, and the
ground state's Fourier zeros. Usage: sage -python prime_weight.py <out.json>"""
import sys, json
import mpmath as mp
mp.mp.dps = 40
# the definitions below are copied verbatim from ground_state.py (same run conventions)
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
OUT = sys.argv[1]; GAM = [14.134725, 21.022040, 25.010858]
x0 = mp.mpf(299) / 100; T, J = 45, 20; a = mp.log(x0) / 2; LOG2 = mp.log(2); P2 = mp.sqrt(2) * LOG2
GL = gl_nodes(40); nodes = [(u + (x + 1) / 2, w / 2) for u in range(T) for x, w in GL]
chat = lambda i, t: 2 * a * (-1) ** i * sj(2 * i, a * t)
G = [2 * a / (4 * i + 1) for i in range(J)]; M0 = [2 * a * si(2 * i, a / 2) for i in range(J)]
C = [[chat(i, t) for t, _ in nodes] for i in range(J)]
kv = [k(t) for t, _ in nodes]; cv = [mp.cos(t * LOG2) for t, _ in nodes]; kT = k(T)
# M(lam) = A + lam * B  (affine in lam): build A and B once
A = mp.matrix(J, J); B = mp.matrix(J, J)
for i in range(J):
    for j in range(i, J):
        sa = mp.fsum(w * C[i][n] * C[j][n] * (kv[n] - kT) for n, (t, w) in enumerate(nodes))
        sb = mp.fsum(w * C[i][n] * C[j][n] * (-P2 * cv[n] + P2) for n, (t, w) in enumerate(nodes))
        Aij = 2 * M0[i] * M0[j] + (kT * G[i] if i == j else 0) + sa / mp.pi
        Bij = (-P2 * G[i] if i == j else 0) + sb / mp.pi
        s = mp.sqrt(G[i] * G[j]); A[i, j] = A[j, i] = Aij / s; B[i, j] = B[j, i] = Bij / s
def lmin(lam, vec=False):
    E, Q = mp.eigsy(A + lam * B); r = min(range(J), key=lambda q: E[q])
    return (E[r], [Q[i, r] for i in range(J)]) if vec else E[r]
res = {'x0': '299/100', 'T': T, 'J': J, 'scan': []}
for lam in ['0', '0.5', '0.9', '0.99', '0.999', '0.9999', '1', '1.0001', '1.001', '1.01', '1.1', '1.5']:
    res['scan'].append([lam, float(lmin(mp.mpf(lam)))]); print(lam, res['scan'][-1][1], flush=True)
h = mp.mpf('1e-6'); res['dlmin_dlam_at_1'] = float((lmin(1 + h) - lmin(1 - h)) / (2 * h))
lo, hi = None, None
grid = [mp.mpf(i) / 100 for i in range(0, 201)]
vals = [lmin(g) for g in grid]
for g1, g2, v1, v2 in zip(grid, grid[1:], vals, vals[1:]):
    if v1 * v2 < 0: lo, hi = g1, g2; break
if lo is not None:
    for _ in range(60):
        mid = (lo + hi) / 2
        if lmin(lo) * lmin(mid) <= 0: hi = mid
        else: lo = mid
    res['lam_star'] = mp.nstr((lo + hi) / 2, 20)
else:
    res['lam_star'] = None
res['grid_min'] = float(min(vals)); res['grid_argmin'] = float(grid[vals.index(min(vals))])
for lam in ['0.99', '1', '1.01']:
    e, v = lmin(mp.mpf(lam), vec=True); c = [v[i] / mp.sqrt(G[i]) for i in range(J)]
    zs = zeros_of(lambda t: float(mp.fsum(c[i] * chat(i, mp.mpf(t)) for i in range(J))), hi=30.0)
    res['zeros_%s' % lam] = zs; res['dist_%s' % lam] = [min([abs(z - g) for z in zs], default=None) for g in GAM]
    print(lam, 'zeros', [round(z, 6) for z in zs[:4]], flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
print('lam_star', res['lam_star'], 'dlmin/dlam', res['dlmin_dlam_at_1'])
