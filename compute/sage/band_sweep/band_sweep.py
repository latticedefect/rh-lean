"""band_sweep (registered: compute/receipts/2026-10-30_band_sweep/proposal.md).
The band base's hM pencil in the even-Legendre basis, lambda_min(T, J) and the hdelta/hS requirement lam_need(T, J).
Usage: sage -python band_sweep.py <out.json> [deg] [T list] [x0 as p/q, default 299/100] [Jmax]"""
import sys, json, time
import mpmath as mp
mp.mp.dps = 40
OUT = sys.argv[1]; DEG = int(sys.argv[2]) if len(sys.argv) > 2 else 40
TS = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else [18, 20, 22, 25, 30, 35, 45]
X0S = sys.argv[4] if len(sys.argv) > 4 else '299/100'
JMAX = int(sys.argv[5]) if len(sys.argv) > 5 else 45
x0 = mp.mpf(X0S.split('/')[0]) / mp.mpf(X0S.split('/')[1])
a = mp.log(x0) / 2
LOG2 = mp.log(2)
def k(t): return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
PRIME2 = x0 >= 2   # D_x has the single term n = 2 for 2 <= x < 3
def m(t): return k(t) - (2 * LOG2 / mp.sqrt(2) * mp.cos(t * LOG2) if PRIME2 else 0)
def sj(n, x): return mp.sqrt(mp.pi / (2 * x)) * mp.besselj(n + mp.mpf(1) / 2, x)
def si(n, x): return mp.sqrt(mp.pi / (2 * x)) * mp.besseli(n + mp.mpf(1) / 2, x)
def chat(i, t): return 2 * a * (-1) ** i * sj(2 * i, a * t)
G = [2 * a / (4 * i + 1) for i in range(JMAX)]
M0 = [2 * a * si(2 * i, a / 2) for i in range(JMAX)]
# closed-form check against direct quadrature (i = 0, 1, 3; tau = 7.3)
chk = {}
for i in (0, 1, 3):
    P = lambda w: mp.legendre(2 * i, w / a)
    q1 = mp.quad(lambda w: P(w) * mp.cosh(w / 2), [-a, a]); q2 = mp.quad(lambda w: P(w) * mp.cos(mp.mpf('7.3') * w), [-a, a])
    q3 = mp.quad(lambda w: P(w) ** 2, [-a, a])
    chk[i] = [float(abs(q1 - M0[i])), float(abs(q2 - chat(i, mp.mpf('7.3')))), float(abs(q3 - G[i]))]
xs, ws = zip(*[(mp.mpf(x), mp.mpf(w)) for x, w in zip(*__import__('numpy').polynomial.legendre.leggauss(DEG))]) if False else (None, None)
def gl_nodes(n):
    # Gauss-Legendre nodes/weights on [-1,1] at working precision (Newton on P_n)
    out = []
    for r in range(1, n + 1):
        x = mp.cos(mp.pi * (r - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
            dp = n * (x * p1 - p0) / (x ** 2 - 1)
            dx = p1 / dp; x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 5): break
        p0, p1 = mp.mpf(1), x
        for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
        dp = n * (x * p1 - p0) / (x ** 2 - 1)
        out.append((x, 2 / ((1 - x ** 2) * dp ** 2)))
    return out
GL = gl_nodes(DEG)
k0 = k(0); combMass = LOG2 / mp.sqrt(2) if PRIME2 else mp.mpf(0)
res = {'x0': X0S, 'deg': DEG, 'dps': mp.mp.dps, 'a': float(a), 'k0': float(k0), 'closed_form_check': chk, 'rows': []}
t_start = time.time()
for T in TS:
    nodes = []
    for u in range(T):
        for x, w in GL: nodes.append((u + (x + 1) / 2, w / 2))
    kT = k(T); mu = kT - 2 * combMass
    mv = [m(t) - mu for t, _ in nodes]
    C = [[chat(i, t) for t, _ in nodes] for i in range(JMAX)]
    M = mp.matrix(JMAX, JMAX)
    for i in range(JMAX):
        for j in range(i, JMAX):
            s = mp.fsum(w * C[i][n] * C[j][n] * mv[n] for n, (t, w) in enumerate(nodes))
            M[i, j] = M[j, i] = 2 * M0[i] * M0[j] + (mu * G[i] if i == j else 0) + s / mp.pi
    mbar = max(kT - k0, 4 * combMass)
    for J in range(4, JMAX + 1):
        N = mp.matrix(J, J)
        for i in range(J):
            for j in range(J): N[i, j] = M[i, j] / mp.sqrt(G[i] * G[j])
        ev = mp.eigsy(N, eigvals_only=True)
        lmin = min(ev)
        tc = mp.sqrt(2 * a) * 2 * (T * a) ** (2 * J) / mp.factorial(2 * J)
        th = mp.sqrt(2 * a) * 2 * (a / 2) ** (2 * J) / mp.factorial(2 * J)
        cross = 2 * mp.sqrt(2 * a) * mp.cosh(a / 2) * th + T * mp.sqrt(2 * a) * tc * mbar / mp.pi
        tloss = T * tc ** 2 * mbar / mp.pi
        need = cross ** 2 / (mu - tloss) if mu > tloss else mp.inf
        feas = bool(mu > 0 and tloss < mu and lmin > need)
        res['rows'].append({'T': T, 'J': J, 'mu': float(mu), 'lmin': float(lmin), 'lam_need': float(need) if need != mp.inf else None,
                            'margin': float(lmin - need) if need != mp.inf else None, 'tol': float((lmin - need) / J) if feas else None,
                            'feasible': feas, 'tailCos': float(tc), 'tailLoss': float(tloss)})
    print(T, 'done', round(time.time() - t_start, 1), 's', flush=True)
    json.dump(res, open(OUT, 'w'), indent=1)
json.dump(res, open(OUT, 'w'), indent=1)
