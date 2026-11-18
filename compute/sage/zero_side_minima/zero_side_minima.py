"""zero_side_minima (registered: compute/receipts/2026-11-17_zero_side_minima/proposal.md). Hint H104.
The photon-free minima lambda(x) of widen_budget read from the zeros: on even windows [-a, a], a = log(x)/2, in the basis
P_{2i}(w/a), the full Weil form is Z = 2 sum_{gamma > 0} e(gamma) e(gamma)^T, e_i(t) = 2a (-1)^i j_{2i}(a t), the pole vector is
c_i = 2a i_{2i}(a/2), G = a diag(2/(4i+1)); widen_budget's A0 = Z - 2 c c^T (explicit formula). Zeros 1..N are summed exactly;
above them the smooth Riemann-von Mangoldt density rho(t) = log(t/2pi)/(2pi) (and, at a prime power x, the resonant term
-(Lambda(x)/(pi sqrt x)) cos(t log x) of the zero density) is integrated exactly in the basis.
widen_budget.py (compute/sage/widen_budget/widen_budget.py, read end to end) is imported unchanged: _load, gl_nodes, level, msum,
cmin, mangoldt. The polynomial cache is widen_budget's `polys 80` output.

Usage (repository root, `sage -python`):
  zero_side_minima.py zeros <N> <zeros.json>
  zero_side_minima.py ctl <zeros.json> <ctl.json>
  zero_side_minima.py run <prime|zero> <x,..> <J,..> <dps> <N,..> <zeros.json> <cache.json> <out.jsonl>
  zero_side_minima.py report <receipt_dir> <photon_lock.jsonl>
"""
import sys, os, json, time, importlib.util, math
from fractions import Fraction
from math import factorial
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
NPROC = int(os.environ.get('NPROC', '4'))


def _wb():
    spec = importlib.util.spec_from_file_location('wb', os.path.join(HERE, '..', 'widen_budget', 'widen_budget.py'))
    wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)
    return wb


# ------------------------------------------------------------------ zeros
def _zero(n):
    import mpmath as mp
    mp.mp.dps = 45
    return n, mp.nstr(mp.zetazero(n).imag, 45)


def stage_zeros(N, out):
    t0 = time.time(); have = {}
    with get_context('spawn').Pool(NPROC) as pool:
        for n, g in pool.imap_unordered(_zero, range(1, N + 1), chunksize=8):
            have[str(n)] = g
    json.dump(dict(sorted(have.items(), key=lambda t: int(t[0]))), open(out, 'w'), indent=0)
    print(f'zeros: {len(have)} in {time.time() - t0:.0f} s', flush=True)


# ------------------------------------------------------------------ the zero side
def sphj(mp, nmax, z):
    """[j_0(z) .. j_nmax(z)], z > 0: forward recurrence where z > 1.3 nmax + 30, else Miller's backward recurrence normalised
    by sum (2n+1) j_n^2 = 1, sign fixed by j_0 = sin z / z or j_1."""
    s, co = mp.sin(z), mp.cos(z)
    j0 = s / z; j1 = s / z ** 2 - co / z
    if z > 1.3 * nmax + 30:
        out = [j0, j1]
        for n in range(1, nmax): out.append((2 * n + 1) / z * out[n] - out[n - 1])
        return out[:nmax + 1]
    N0 = int(max(nmax, float(z))) + 2 * mp.mp.dps + 60
    jp, jc = mp.mpf(0), mp.mpf(10) ** (-50)
    out = [None] * (nmax + 1); S = mp.mpf(0)
    for n in range(N0, 0, -1):
        if n <= nmax: out[n] = jc
        S += (2 * n + 1) * jc ** 2
        jp, jc = jc, (2 * n + 1) / z * jc - jp
    out[0] = jc; S += jc ** 2
    nrm = 1 / mp.sqrt(S); out = [t * nrm for t in out]
    ref, got = (j0, out[0]) if abs(j0) > abs(j1) else (j1, out[1])
    if (ref < 0) != (got < 0): out = [-t for t in out]
    return out


def evec(mp, a, J, t):
    j = sphj(mp, 2 * J - 2, a * t)
    return [2 * a * (-1) ** i * j[2 * i] for i in range(J)]


def basics(mp, x, J):
    a = mp.log(mp.mpf(x)) / 2
    G = mp.matrix(J, J)
    for i in range(J): G[i, i] = a * mp.mpf(2) / (4 * i + 1)
    c = mp.matrix([2 * a * mp.besseli(2 * i + mp.mpf(1) / 2, a / 2) * mp.sqrt(mp.pi / a) for i in range(J)])
    return a, G, c


def lowest_full(mp, M, G, k):
    J = M.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * M * Li.T; B = (B + B.T) / 2
    E, Q = mp.eigsy(B)
    order = sorted(range(J), key=lambda t: E[t])
    return [E[t] for t in order[:k]], [Li.T * mp.matrix([Q[i, t] for i in range(J)]) for t in order[:k]]


def dot(u, v): return sum(u[i] * v[i] for i in range(len(u)))


def coeffs(J):
    def am(n, m): return factorial(n + m) // (2 ** m * factorial(m) * factorial(n - m)) if m <= n else 0
    S = [[(-1) ** k * am(2 * i, 2 * k) for k in range(J)] for i in range(J)]          # powers u^{2k}
    K = [[(-1) ** k * am(2 * i, 2 * k + 1) for k in range(J)] for i in range(J)]      # powers u^{2k+1}
    return S, K


def W(mp, a, T, pmax, omega, uselog):
    """W[p] = int_T^inf t^-(2+p) a^-p [log(t/2pi) or 1] e^{i omega t} dt, p = 0..pmax."""
    L = mp.log(T / (2 * mp.pi)); out = []
    if omega == 0:
        for p in range(pmax + 1):
            v = T ** (-(1 + p)) * ((L / (1 + p) + mp.mpf(1) / (1 + p) ** 2) if uselog else mp.mpf(1) / (1 + p))
            out.append(mp.mpc(a ** (-p) * v))
        return out
    tol = mp.mpf(10) ** (-(mp.mp.dps + 5))
    iw = mp.mpc(0, 1) * omega; eT = mp.expj(omega * T); z = iw * T
    for p in range(pmax + 1):
        q = p + 2; s = mp.mpc(0); poch = mp.mpf(1); H = mp.mpf(0); zk = mp.mpc(1); k = 0; last = None
        while True:
            t = poch * ((H - L) if uselog else mp.mpf(-1)) / zk
            s += t
            if k > 5 and abs(t) < tol * abs(s): break
            if last is not None and abs(t) > abs(last) and k > 10: raise RuntimeError(f'W diverging p={p} k={k}')
            last = t; H += mp.mpf(1) / (q + k); poch *= (q + k); zk *= z; k += 1
        out.append(a ** (-p) * eT * T ** (-q) / iw * s)
    return out


def _hank_sum(mp, J, S, K, mA, mB, mC):
    """sum over the expansion: (SS + KK) mA + (KK - SS) mB + (SK + KS) mC, with Hankel moments m[p] at p = m + n."""
    Se = mp.matrix([[mp.mpf(S[i][k]) for k in range(J)] for i in range(J)])
    Ko = mp.matrix([[mp.mpf(K[i][k]) for k in range(J)] for i in range(J)])
    def hank(M, off):
        H = mp.matrix(J, J)
        for k in range(J):
            for l in range(J): H[k, l] = M[2 * k + 2 * l + off]
        return H
    A = Se * hank(mA, 0) * Se.T + Ko * hank(mA, 2) * Ko.T
    B = Ko * hank(mB, 2) * Ko.T - Se * hank(mB, 0) * Se.T
    SK = Se * hank(mC, 1) * Ko.T
    return A + B + SK + SK.T


def tail_matrix(mp, a, J, T, beta):
    """2 int_T^inf e e^T [rho(t) - beta cos(2at)] dt, rho = log(t/2pi)/(2pi); beta = Lambda(x)/(pi sqrt x) or 0.
    e_i e_j = (2/t^2) sum u^{m+n} [(SS+KK) + (KK-SS) cos 2at + (SK+KS) sin 2at], u = 1/(at)."""
    S, K = coeffs(J); P = 4 * J
    W0 = W(mp, a, T, P, 0, True); W1 = W(mp, a, T, P, 2 * a, True)
    m0 = [2 * t.real / (2 * mp.pi) for t in W0]; mc = [2 * t.real / (2 * mp.pi) for t in W1]; ms = [2 * t.imag / (2 * mp.pi) for t in W1]
    Ts = 2 * _hank_sum(mp, J, S, K, m0, mc, ms)
    if beta:
        V0 = W(mp, a, T, P, 0, False); V1 = W(mp, a, T, P, 2 * a, False); V2 = W(mp, a, T, P, 4 * a, False)
        # (2/t^2)u^p times cos(2at): 2 Re V1; cos^2: V0 + Re V2; sin cos: Im V2  (all times -beta)
        n1 = [-beta * 2 * 2 * t.real / 2 for t in V1]
        n2 = [-beta * 2 * (V0[p].real + V2[p].real) / 2 for p in range(P + 1)]
        n3 = [-beta * 2 * V2[p].imag / 2 for p in range(P + 1)]
        Ts = Ts + 2 * _hank_sum(mp, J, S, K, n1, n2, n3)
    return (Ts + Ts.T) / 2


def Ns(mp, t): return t / (2 * mp.pi) * mp.log(t / (2 * mp.pi * mp.e)) + mp.mpf(7) / 8


def pick_T0(mp, gN, gN1, N):
    try:
        T = mp.findroot(lambda t: Ns(mp, t) - N, (gN + gN1) / 2)
        if gN < T < gN1: return T, 'Ns=N'
    except Exception:
        pass
    return (gN + gN1) / 2, 'mid'


def legendre_deriv_at_1(n, k):
    return Fraction(factorial(n + k), 2 ** k * factorial(k) * factorial(n - k)) if k <= n else 0


# ------------------------------------------------------------------ Riemann's Phi
def Phi_d(mp, u, nmax=10):
    """Phi(|u|) and Phi''(|u|) (Phi even), Phi = sum_n (A E^{9/4} - B E^{5/4}) e^{-cE}, E = e^{2u}."""
    u = abs(u); E = mp.exp(2 * u); f = mp.mpf(0); f2 = mp.mpf(0)
    for n in range(1, nmax + 1):
        A = 2 * mp.pi ** 2 * n ** 4; B = 3 * mp.pi * n ** 2; c = mp.pi * n ** 2
        ex = mp.exp(-c * E)
        h = (A * E ** (mp.mpf(9) / 4) - B * E ** (mp.mpf(5) / 4)) * ex
        p = mp.mpf(9) / 4 * A * E ** (mp.mpf(5) / 4) - mp.mpf(5) / 4 * B * E ** (mp.mpf(1) / 4) - c * (A * E ** (mp.mpf(9) / 4) - B * E ** (mp.mpf(5) / 4))
        pp = (mp.mpf(45) / 16 * A * E ** (mp.mpf(1) / 4) - mp.mpf(5) / 16 * B * E ** (-mp.mpf(3) / 4)
              - mp.mpf(9) / 4 * c * A * E ** (mp.mpf(5) / 4) + mp.mpf(5) / 4 * c * B * E ** (mp.mpf(1) / 4))
        h1 = p * ex; h2 = (pp - c * p) * ex
        f += h; f2 += 4 * E * h1 + 4 * E ** 2 * h2
    return f, f2


def phi_overlaps(mp, a, J, u0, u1, nPhi, M=400):
    """O0 = |<u0, Phi/||Phi||>|, O1 = |<u1, P1>| (P1 = GS of Phi'' against Phi, normalised on the window), and the pole
    moments int Phihat cosh(w/2), int P1 cosh(w/2) on the window; Gauss-Legendre with M nodes."""
    xs, ws = [], []
    for r in range(1, M + 1):
        x = mp.cos(mp.pi * (r - mp.mpf(1) / 4) / (M + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for kk in range(2, M + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
            dp = M * (x * p1 - p0) / (x ** 2 - 1); dx = p1 / dp; x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 3): break
        p0, p1 = mp.mpf(1), x
        for kk in range(2, M + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
        dp = M * (x * p1 - p0) / (x ** 2 - 1)
        xs.append(x); ws.append(2 / ((1 - x ** 2) * dp ** 2))
    def ev(coef, s):
        P = [mp.mpf(1), s]; tot = coef[0]
        for n in range(2, 2 * J - 1):
            P.append(((2 * n - 1) * s * P[-1] - (n - 1) * P[-2]) / n)
            if n % 2 == 0: tot += coef[n // 2] * P[-1]
        return tot
    U0 = [ev(u0, s) for s in xs]; U1 = [ev(u1, s) for s in xs]
    PH = [Phi_d(mp, a * s) for s in xs]
    F = [t[0] / nPhi for t in PH]; F2 = [t[1] for t in PH]
    ch = [mp.cosh(a * s / 2) for s in xs]
    ip = lambda X, Y: a * mp.fsum(w * p * q for w, p, q in zip(ws, X, Y))
    O0 = ip(U0, F)
    b = ip(F2, F) / ip(F, F)
    P1 = [f2 - b * f for f2, f in zip(F2, F)]
    n1 = mp.sqrt(ip(P1, P1)); P1 = [t / n1 for t in P1]
    O1 = ip(U1, P1)
    return {'O0': abs(O0), 'O1': abs(O1), 'pc0': ip(F, ch) * (1 if O0 > 0 else -1), 'pc1': ip(P1, ch) * (1 if O1 > 0 else -1),
            'window_norm_Phihat': mp.sqrt(ip(F, F)), 'Phihat_a': Phi_d(mp, a)[0] / nPhi}


# ------------------------------------------------------------------ one (x, J)
def _task(task):
    import mpmath as mp
    mode, x, J, dps, Nl, zfile, cache, nPhi_s = task
    mp.mp.dps = dps
    t0 = time.time()
    wb = _wb()
    Z0 = json.load(open(zfile)); Nz = max(Nl)
    gam = [mp.mpf(Z0[str(n)]) for n in range(1, Nz + 2)]
    a, G, c = basics(mp, x, J)
    nf = lambda t, d=25: mp.nstr(t, d)
    res = {'mode': mode, 'x': x, 'J': J, 'dps': dps, 'Ns': Nl}
    E = [evec(mp, a, J, g) for g in gam[:Nz]]
    errs = []
    for n in (0, Nz // 2, Nz - 1):
        z = a * gam[n]
        for i in range(0, J, 8):
            ref = 2 * a * (-1) ** i * mp.besselj(2 * i + mp.mpf(1) / 2, z) * mp.sqrt(mp.pi / (2 * z))
            errs.append(abs(E[n][i] - ref))
    res['C2_bessel_maxabs'] = nf(max(errs), 3)
    lamx = wb.mangoldt(x); beta = mp.log(lamx) / (mp.pi * mp.sqrt(x)) if lamx else 0
    res['tail_model'] = 'smooth + resonant term n = x' if lamx else 'smooth'
    Z = mp.matrix(J, J); done = 0; ZN = {}
    for N in sorted(Nl):
        for n in range(done, N):
            e = E[n]
            for i in range(J):
                ei2 = 2 * e[i]
                for k in range(i, J): Z[i, k] += ei2 * e[k]
        done = N
        S = mp.matrix(J, J)
        for i in range(J):
            for k in range(i, J): S[i, k] = S[k, i] = Z[i, k]
        T0, how = pick_T0(mp, gam[N - 1], gam[N], N)
        ZN[N] = (S, tail_matrix(mp, a, J, T0, beta), T0, how)
    rows = []; vz = {}
    for N in sorted(Nl):
        S, Ts, T0, how = ZN[N]
        Ez, v = wb.cmin(mp, S + Ts, G, c, vec=True)
        vz[N] = v
        rows.append({'N': N, 'T0': nf(T0, 12), 'T0_rule': how, 'lam_zs': nf(Ez[0], 30), 'lam_zs2': nf(Ez[1], 12),
                     'tail_share': nf((v.T * Ts * v)[0] / Ez[0], 10)})
    res['rows'] = rows
    Nmax = max(Nl); S, Ts, _, _ = ZN[Nmax]
    lf, uf = lowest_full(mp, S + Ts, G, 3)
    res.update(lam0=nf(lf[0]), lam1=nf(lf[1]), lam2=nf(lf[2]), c0=nf(dot(c, uf[0])), c1=nf(dot(c, uf[1])), c2=nf(dot(c, uf[2])))
    v = vz[Nmax]; lam = mp.mpf(rows[-1]['lam_zs'])
    keep_vec = J in (80, 160)
    for tag, w, lv in (('pf', v, lam), ('u0', uf[0], lf[0]), ('u1', uf[1], lf[1])):
        if tag != 'pf' and not keep_vec: continue
        gh = [dot(E[n], w) for n in range(Nz)]
        res['share_' + tag] = ['%.4g' % float(2 * g ** 2 / lv) for g in gh]
        res['tail_share_' + tag] = nf((w.T * Ts * w)[0] / lv, 10)
        if keep_vec: res['coef_' + tag] = [mp.nstr(w[i], 70) for i in range(J)]
        res['endpoint_' + tag] = [nf(sum(w[i] * mp.mpf(legendre_deriv_at_1(2 * i, k)) for i in range(J)) / a ** k, 6) for k in range(4)]
    mp.mp.dps = 60
    po = phi_overlaps(mp, a, J, [mp.mpf(t) for t in [mp.nstr(uf[0][i], 70) for i in range(J)]],
                      [mp.mpf(t) for t in [mp.nstr(uf[1][i], 70) for i in range(J)]], mp.mpf(nPhi_s))
    res['phi'] = {k: mp.nstr(val, 15) for k, val in po.items()}
    mp.mp.dps = dps
    if mode == 'prime':
        data = wb._load(cache, mp, J)
        nodes = wb.gl_nodes(mp, 300)
        Lv = wb.level(mp, data, nodes, x, J, mp.mpf(1))
        res['C1_G'] = nf(max(abs(Lv['G'][i, k] - G[i, k]) for i in range(J) for k in range(J)), 3)
        res['C1_c'] = nf(max(abs(Lv['c'][i] - c[i]) for i in range(J)), 3)
        A0 = Lv['Ar'] + wb.msum(mp, J, Lv['Pr'].values())
        Zinf = A0 + 2 * (c * c.T)
        Ep, vp = wb.cmin(mp, A0, G, c, vec=True)
        res['lam_prime'] = nf(Ep[0], 30)
        for r in rows:
            S, Ts, _, _ = ZN[r['N']]
            r['rel_zs_vs_prime'] = nf(mp.mpf(r['lam_zs']) / Ep[0] - 1, 6)
            r['vp_exact_tail_share'] = nf(((vp.T * (Zinf - S) * vp)[0]) / Ep[0], 8)
            r['vp_model_tail_share'] = nf(((vp.T * Ts * vp)[0]) / Ep[0], 8)
    res['wall_s'] = round(time.time() - t0, 1)
    return res


def stage_run(mode, xs, Js, dps, Nl, zfile, cache, out):
    nPhi = json.load(open(os.path.join(os.path.dirname(out), 'ctl.json')))['norm_Phi']
    tasks = [(mode, x, J, dps, Nl, zfile, cache, nPhi) for J in Js for x in xs]
    tasks.sort(key=lambda t: -t[2])
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            z = r['rows'][-1]
            print(f"[{time.time() - t0:6.0f}s] {mode} x={r['x']} J={r['J']} lam_zs {float(z['lam_zs']):.6e} "
                  f"rel-prime {z.get('rel_zs_vs_prime', '-')} O0 {r['phi']['O0'][:8]} O1 {r['phi']['O1'][:8]} ({r['wall_s']} s)", flush=True)


# ------------------------------------------------------------------ controls that need no level
def stage_ctl(zfile, out):
    import mpmath as mp
    res = {}
    # C6: zeros
    mp.mp.dps = 60
    Z0 = json.load(open(zfile))
    idx = [1, 2, 3, 10, 50, 100, 200, 400, 600, 800, 1000, 1200, 1500, 1800, 2000, 2300, 2600, 2800, 3000, 3001]
    res['C6_zeros_60_vs_45'] = mp.nstr(max(abs(mp.zetazero(n).imag - mp.mpf(Z0[str(n)])) for n in idx), 3)
    bl = json.load(open(os.path.join('compute', 'receipts', '2026-11-12_breathing_ladder_2', 'data', 'zeros.json')))['zeta']
    res['C6_vs_breathing_ladder_2'] = '%.3g' % max(abs(float(Z0[str(n + 1)]) - bl[n]) for n in range(len(bl)))
    # C4: the tail matrices against direct quadrature
    mp.mp.dps = 30
    worst = mp.mpf(0)
    for x in (3, 10):
        J = 4; a = mp.log(x) / 2; T = mp.mpf(200)
        beta = mp.log(3) / (mp.pi * mp.sqrt(3)) if x == 3 else 0
        Tm = tail_matrix(mp, a, J, T, beta)
        pts = [T + k * mp.pi / (4 * a) for k in range(0, 1601)]; Tb = pts[-1]
        Tmb = tail_matrix(mp, a, J, Tb, beta)
        rho = lambda t: mp.log(t / (2 * mp.pi)) / (2 * mp.pi) - beta * mp.cos(2 * a * t)
        for (i, j) in ((0, 0), (1, 2), (3, 3), (0, 3)):
            d = mp.quad(lambda t: 2 * evec(mp, a, J, t)[i] * evec(mp, a, J, t)[j] * rho(t), pts)
            worst = max(worst, abs(Tm[i, j] - d - Tmb[i, j]) / abs(Tm[i, j]))
    res['C4_tail_vs_quadrature'] = mp.nstr(worst, 3)
    # Phi's norm on the line; Xi's moments
    mp.mp.dps = 40
    nPhi = mp.sqrt(mp.quad(lambda u: Phi_d(mp, u)[0] ** 2, [-4, -2, -1, 0, 1, 2, 4]))
    res['norm_Phi'] = mp.nstr(nPhi, 35)
    res['check_Phi2_vs_numerical'] = mp.nstr(max(abs(Phi_d(mp, u)[1] - mp.diff(lambda s: Phi_d(mp, s)[0], u, 2)) for u in (mp.mpf('0.1'), mp.mpf('0.7'))), 3)
    mp.mp.dps = 30
    def Xi(t):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
        return mp.re(s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))
    pts = [0, 5, 10, 14, 20, 30, 40, 60, 80, 110, 150]
    M = [2 * mp.quad(lambda t: t ** (2 * k) * Xi(t) ** 2, pts) for k in range(3)]
    m1, m2 = M[1] / M[0], M[2] / M[0]
    r = (mp.mpf(1) / 4 + m1) / mp.sqrt(m2 - m1 ** 2)
    res.update(m1=mp.nstr(m1, 15), m2=mp.nstr(m2, 15), r_inf=mp.nstr(r, 15), q_inf=mp.nstr(1 / (1 + r ** 2), 15),
               Xi_tail_check=mp.nstr(Xi(150) ** 2 * 150 ** 4, 3))
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res, indent=1))


# ------------------------------------------------------------------ report
def stage_report(rdir, pl_file):
    import mpmath as mp
    mp.mp.dps = 40
    rows = []
    for fn in sorted(os.listdir(os.path.join(rdir, 'data'))):
        if fn.endswith('.jsonl'): rows += [json.loads(l) for l in open(os.path.join(rdir, 'data', fn))]
    ctl = json.load(open(os.path.join(rdir, 'data', 'ctl.json')))
    zs = json.load(open(os.path.join(rdir, 'data', 'zeros.json')))
    gam = [float(zs[str(n)]) for n in range(1, 3002)]
    R = {(r['x'], r['J']): r for r in rows}
    xs = sorted({r['x'] for r in rows}); Js = sorted({r['J'] for r in rows})
    L = lambda r: mp.mpf(r['rows'][-1]['lam_zs'])
    PL = {}
    for l in open(pl_file):
        t = json.loads(l)
        if t['dps'] == 150: PL[(t['x'], t['J'])] = t
    out = []; H = {}; C = {}
    q_inf = mp.mpf(ctl['q_inf']); r_inf = mp.mpf(ctl['r_inf'])
    # controls
    c1 = [max(mp.mpf(R[(x, J)]['C1_G']), mp.mpf(R[(x, J)]['C1_c'])) for (x, J) in R if 'C1_G' in R[(x, J)]]
    C['C1'] = (max(c1) <= mp.mpf('1e-140'), mp.nstr(max(c1), 3))
    c2 = [mp.mpf(r['C2_bessel_maxabs']) for r in rows]
    C['C2'] = (max(c2) <= mp.mpf('1e-140'), mp.nstr(max(c2), 3))
    c3 = [abs(mp.mpf(R[(x, J)]['lam_prime']) / mp.mpf(PL[(x, J)]['lam_pf']) - 1) for (x, J) in R if 'lam_prime' in R[(x, J)] and (x, J) in PL]
    C['C3'] = (bool(c3) and max(c3) <= mp.mpf('1e-25'), mp.nstr(max(c3), 3) if c3 else None)
    C['C4'] = (mp.mpf(ctl['C4_tail_vs_quadrature']) <= mp.mpf('1e-20'), ctl['C4_tail_vs_quadrature'])
    c5 = [abs(mp.mpf(r['rows'][0]['lam_zs']) / L(r) - 1) for r in rows]
    C['C5'] = (max(c5) <= mp.mpf('1e-4'), mp.nstr(max(c5), 3))
    C['C6'] = (mp.mpf(ctl['C6_zeros_60_vs_45']) <= mp.mpf('1e-40') and float(ctl['C6_vs_breathing_ladder_2']) <= 1e-13,
               f"{ctl['C6_zeros_60_vs_45']}, {ctl['C6_vs_breathing_ladder_2']}")
    # H1
    h1 = [(x, J, mp.mpf(R[(x, J)]['rows'][-1]['rel_zs_vs_prime'])) for (x, J) in sorted(R) if 'lam_prime' in R[(x, J)]]
    H['H1'] = (bool(h1) and all(abs(t[2]) <= mp.mpf('1e-4') for t in h1), mp.nstr(max(abs(t[2]) for t in h1), 3))
    Jt = max(Js)
    def stats(r):
        s = [float(t) for t in r['share_pf']]
        order = sorted(range(len(s)), key=lambda k: -s[k]); cum = 0; K = {}
        for rank, k in enumerate(order):
            cum += s[k]
            for p in (0.5, 0.9):
                if p not in K and cum >= p: K[p] = rank + 1
        w = sum(s); pk = order[0]
        return dict(s1=s[0], zsum=w, K50=K.get(0.5), K90=K.get(0.9), peak=pk + 1, peak_h=gam[pk], cen=sum(v * gam[n] for n, v in enumerate(s)) / w,
                    PR=w ** 2 / sum(v * v for v in s), tail=float(r['tail_share_pf']))
    st = {x: stats(R[(x, Jt)]) for x in xs if (x, Jt) in R}
    lam_t = {x: L(R[(x, Jt)]) for x in xs if (x, Jt) in R}
    h2a = all(st[x]['s1'] / float(lam_t[x]) <= 30 for x in st)
    h2b = all(abs(st[x]['peak_h'] - 4 * math.pi * x) <= 0.12 * 4 * math.pi * x for x in st if 7 <= x <= 12)
    h2c = all(st[x]['zsum'] >= 0.95 for x in st)
    h2d = (4 in st and 12 in st and st[4]['K90'] is not None and st[12]['K90'] is not None and st[12]['K90'] >= 4 * st[4]['K90'])
    H['H2'] = (h2a and h2b and h2c and h2d, f"a {h2a} b {h2b} c {h2c} d {h2d}")
    # H3
    O0 = {x: mp.mpf(R[(x, Jt)]['phi']['O0']) for x in st}; O1 = {x: mp.mpf(R[(x, Jt)]['phi']['O1']) for x in st}
    seq = [x for x in sorted(st) if 5 <= x <= 12]
    inc = all(O0[seq[i + 1]] > O0[seq[i]] and O1[seq[i + 1]] > O1[seq[i]] for i in range(len(seq) - 1))
    h3a = inc and O0.get(10, 0) >= mp.mpf('0.9995') and O1.get(10, 0) >= mp.mpf('0.997')
    q = {x: lam_t[x] / mp.mpf(R[(x, Jt)]['lam1']) for x in st}
    h3b = all(q_inf - q[x] > 0 for x in seq) and (q_inf - q[12]) <= mp.mpf('0.7') * (q_inf - q[6])
    q120 = L(R[(12, 120)]) / mp.mpf(R[(12, 120)]['lam1']) if (12, 120) in R else None
    h3c = q120 is not None and (q[12] - mp.mpf(16) / 25) > 3 * abs(q[12] - q120)
    H['H3'] = (h3a and h3b and h3c, f"a {h3a} b {h3b} c {h3c}")
    # H4 laws
    ph = {x: mp.mpf(R[(x, Jt)]['phi']['Phihat_a']) for x in st}
    fitx = [x for x in st if 4 <= x <= 10]
    def lsq(F, Y):
        A = mp.matrix([[t for t in f] for f in F]); b = mp.matrix(Y)
        return mp.lu_solve(A.T * A, A.T * b)
    laws = {}
    for name, feat, targ, back in (
            ('L1', lambda x: [1], lambda x: mp.log(lam_t[x]) - 4 * mp.log(ph[x]), lambda x, t: t + 4 * mp.log(ph[x])),
            ('L2', lambda x: [1, mp.log(x)], lambda x: mp.log(lam_t[x]) + 4 * mp.pi * x, lambda x, t: t - 4 * mp.pi * x),
            ('L3', lambda x: [1, mp.log(x)], lambda x: mp.log(lam_t[x]), lambda x, t: t),
            ('L5', lambda x: [1, x, mp.log(x)], lambda x: mp.log(lam_t[x]), lambda x, t: t)):
        sol = lsq([feat(x) for x in fitx], [targ(x) for x in fitx])
        resid = [targ(x) - sum(f * s for f, s in zip(feat(x), sol)) for x in fitx]
        pred = {x: mp.exp(back(x, sum(f * s for f, s in zip(feat(x), sol)))) for x in (11, 12) if x in st}
        laws[name] = dict(params=[mp.nstr(s, 6) for s in sol], rms=mp.nstr(mp.sqrt(sum(t ** 2 for t in resid) / len(resid)), 3),
                          pred={x: mp.nstr(p, 5) for x, p in pred.items()}, ratio={x: mp.nstr(p / lam_t[x], 4) for x, p in pred.items()})
    rat = lambda n: [mp.mpf(laws[n]['ratio'][x]) for x in (11, 12) if x in laws[n]['ratio']]
    h4a = all(1 / mp.mpf('1.5') <= t <= mp.mpf('1.5') for t in rat('L1')) and len(rat('L1')) == 2
    h4b = any(t >= 10 or t <= mp.mpf('0.1') for t in rat('L3'))
    h4c = abs(mp.mpf(laws['L5']['params'][1]) + 4 * mp.pi) <= mp.mpf('0.1') * 4 * mp.pi
    H['H4'] = (h4a and h4b and h4c, f"a {h4a} b {h4b} c {h4c}")
    ctl_ok = all(v[0] for v in C.values())
    if not ctl_ok: verdict = 'INCONCLUSIVE'
    elif not H['H1'][0]: verdict = 'NEG'
    elif all(H[k][0] for k in ('H2', 'H3', 'H4')): verdict = 'POS'
    else: verdict = 'MIXED'
    res = {'verdict': verdict, 'controls': {k: [bool(v[0]), v[1]] for k, v in C.items()}, 'hypotheses': {k: [bool(v[0]), v[1]] for k, v in H.items()},
           'J_top': Jt, 'q_inf': ctl['q_inf'], 'r_inf': ctl['r_inf'], 'm1': ctl['m1'], 'm2': ctl['m2'], 'laws': laws}
    lamJ = {x: {J: mp.nstr(L(R[(x, J)]), 8) for J in Js if (x, J) in R} for x in xs}
    res['lambda_by_J'] = lamJ
    res['res_160_vs_80'] = {x: mp.nstr(L(R[(x, 160)]) / L(R[(x, 80)]) - 1, 4) for x in xs if (x, 160) in R and (x, 80) in R}
    res['res_160_vs_80_photon_lock'] = {x: mp.nstr(L(R[(x, 160)]) / mp.mpf(PL[(x, 80)]['lam_pf']) - 1, 4) for x in xs if (x, 160) in R and (x, 80) in PL}
    res['decomposition'] = {x: {k: (round(v, 6) if isinstance(v, float) else v) for k, v in st[x].items()} for x in st}
    res['s1_over_lambda'] = {x: '%.3g' % (st[x]['s1'] / float(lam_t[x])) for x in st}
    res['lock'] = {x: {'q': mp.nstr(q[x], 8), 'c1/c0': mp.nstr(abs(mp.mpf(R[(x, Jt)]['c1']) / mp.mpf(R[(x, Jt)]['c0'])), 8), 'O0': mp.nstr(O0[x], 8),
                       'O1': mp.nstr(O1[x], 8), 'c0': mp.nstr(abs(mp.mpf(R[(x, Jt)]['c0'])), 7), 'pc0': R[(x, Jt)]['phi']['pc0'][:9],
                       'c1': mp.nstr(abs(mp.mpf(R[(x, Jt)]['c1'])), 7), 'pc1': R[(x, Jt)]['phi']['pc1'][:9]} for x in st}
    res['hierarchy'] = {x: {'lam0_x4_over_Phihat4': mp.nstr(mp.mpf(R[(x, Jt)]['lam0']) * x ** 4 / ph[x] ** 4, 4),
                            'lam1_over_lam0_2pix4': mp.nstr(mp.mpf(R[(x, Jt)]['lam1']) / (mp.mpf(R[(x, Jt)]['lam0']) * (2 * mp.pi * x) ** 4), 4),
                            'lam_over_Phihat4': mp.nstr(lam_t[x] / ph[x] ** 4, 4), 'Phihat_a': mp.nstr(ph[x], 6)} for x in st}
    res['reproduction'] = {f'{x},{J}': {'rel': R[(x, J)]['rows'][-1]['rel_zs_vs_prime'], 'tail_exact': R[(x, J)]['rows'][-1]['vp_exact_tail_share'],
                                        'tail_model': R[(x, J)]['rows'][-1]['vp_model_tail_share']} for (x, J) in sorted(R) if 'lam_prime' in R[(x, J)]}
    json.dump(res, open(os.path.join(rdir, 'data', 'results.json'), 'w'), indent=1, default=str)
    print(json.dumps(res, indent=1, default=str))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'zeros': stage_zeros(int(sys.argv[2]), sys.argv[3])
    elif cmd == 'ctl': stage_ctl(sys.argv[2], sys.argv[3])
    elif cmd == 'run':
        stage_run(sys.argv[2], [int(t) for t in sys.argv[3].split(',')], [int(t) for t in sys.argv[4].split(',')], int(sys.argv[5]),
                  [int(t) for t in sys.argv[6].split(',')], sys.argv[7], sys.argv[8], sys.argv[9])
    elif cmd == 'report': stage_report(sys.argv[2], sys.argv[3])
