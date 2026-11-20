"""Quick test (not a receipt): the latch summed over the levels, on windows.
Question: when the Brandt side is summed over the levels with the window's own weights, does it carry the prime-sum part of
zeta's deficit that a single level misses?
Objects (as in latch_battery/scratch/battery.py and compute/sage/born_exact/born_exact.py, whose helpers are imported):
  windows g = qbump on [-L, L], L = log(x)/2, x in battery.XS (pole-free: M0(g) = int g e^{-w/2} = 0 by g = h/4 - h'');
  T_q g(w) = sqrt(q) (g(w + l) + g(w - l)), l = log q, q = 2;  D(g) = 4q W(g) - W(T_q g) (BrandtLatch.zetaDeficit), every n
  with A_{T_q g}(log n) != 0 taken (n < q^2 x).
Split: A_{T_q g}(t) = q (2 A(t) + A(t + 2l) + A(t - 2l)), so
  D(g) = Arch(g) - Prime(g),  Arch = 4q (1/pi) int ghat^2 sin^2(tau l) k(tau) dtau,
  Prime = sum_n Lambda(n) n^{-1/2} K_g(log n),  K_g(t) = 2q (2 A_g(t) - A_g(t + 2l) - A_g(t - 2l)) (minus a second
  difference of the autocorrelation along 2l, times 2q).
Levels: Tr B_p(m) from Sage's BrandtModule(p) and from Eichler's formula (latch_levels/scratch/trace_coins.py), m = 2, 3,
p not dividing 2m; with c_m(d) the coins' class-number multiplicities, N_m = sum_d c_m(d) = 2 sigma_1(m) - lambda(m),
Tr B_p(m) = sum_d c_m(d)(1 - chi_d(p))/2, hence for the prime letters with weight w_p = (log p/sqrt p) K_g(log p):
  P1 = sum_p w_p = E_m + (2/N_m) LT_m + (1/N_m) TC_m,  LT_m = sum_{p not | 2m} w_p Tr B_p(m),  TC_m = sum_d c_m(d) sum_p w_p chi_d(p),
  E_m = the letters dividing 2m; and with the cusp traces LC_m = sum w_p (Tr - sigma_1): P1 = E_m - (2 LC_m + TC_m)/lambda(m).
Run (repository root): sage -python intake/raw/plans_2026-11-20/latch_levels/scratch/level_sum_windows.py
"""
import os, sys, json, time, importlib.util
import numpy as np
from multiprocessing import Pool


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); sys.modules[name] = mod; spec.loader.exec_module(mod)
    return mod


bat = load('battery', os.path.join('intake', 'raw', 'plans_2026-11-20', 'latch_battery', 'scratch', 'battery.py'))
be = bat.be
tc = load('trace_coins', os.path.join('intake', 'raw', 'plans_2026-11-20', 'latch_levels', 'scratch', 'trace_coins.py'))
from sage.all import BrandtModule, prime_range, pari, QQ, kronecker_symbol

HERE = os.path.dirname(os.path.abspath(__file__))
XS = bat.XS
Q = 2
LQ = np.log(Q)
T1 = bat.T1
MS = [2, 3]


def A_space(L, t):
    return be.autocorr_direct(be.qbump, L, abs(t))


def K_space(L, t):
    return 2 * Q * (2 * A_space(L, t) - A_space(L, t + 2 * LQ) - A_space(L, t - 2 * LQ))


def window_split(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    M0 = float(np.sum(gv * np.exp(-wn / 2) * wt)); L1 = float(np.sum(np.abs(gv) * wt))
    # T_q g on its own nodes over [-L - l, L + l]
    LT = L + LQ
    wn2, wt2 = be.nodes(LT)
    tg = np.sqrt(Q) * (be.qbump(wn2 + LQ, L) + be.qbump(wn2 - LQ, L))
    M0T = float(np.sum(tg * np.exp(-wn2 / 2) * wt2))
    W_g, arch_g, comb_g = be.weil_parts(gv, wn, wt, Q * Q * x, T1)
    W_T, arch_T, comb_T = be.weil_parts(tg, wn2, wt2, Q * Q * x, T1)
    D_direct = 4 * Q * W_g - W_T
    taus, tw = be.tau_grid(T1)
    f2 = be.cos_transform(gv, wn, wt, taus) ** 2 * tw
    Arch = 4 * Q * (1 / np.pi) * np.sum(f2 * np.sin(taus * LQ) ** 2 * be.archK(taus))
    A_spec = lambda t: (1 / np.pi) * np.sum(f2 * np.cos(taus * t))
    K_spec = lambda t: 2 * Q * (2 * A_spec(t) - A_spec(t + 2 * LQ) - A_spec(t - 2 * LQ))
    nmax = int(np.ceil(Q * Q * x)) - 1
    terms = []
    for n in range(2, nmax + 1):
        lam = be.vonmangoldt(n)
        if lam:
            p = min(d for d in range(2, n + 1) if n % d == 0)
            terms.append(dict(n=n, p=p, prime=(n == p), lam=lam, Ks=float(K_spec(np.log(n))), Kd=float(K_space(L, np.log(n)))))
    Prime_s = sum(t['lam'] / np.sqrt(t['n']) * t['Ks'] for t in terms)
    Prime_d = sum(t['lam'] / np.sqrt(t['n']) * t['Kd'] for t in terms)
    P1 = sum(t['lam'] / np.sqrt(t['n']) * t['Kd'] for t in terms if t['prime'])
    P2 = sum(t['lam'] / np.sqrt(t['n']) * t['Kd'] for t in terms if not t['prime'])
    return dict(x=x, M0=M0, M0_rel=abs(M0) / L1, M0T_rel=abs(M0T) / L1, D_direct=float(D_direct), Arch=float(Arch),
                Prime_s=float(Prime_s), Prime_d=float(Prime_d), P1=float(P1), P2=float(P2), terms=terms,
                D_battery=None)


def coins(m):
    c = {}; s = 0
    while s * s < 4 * m:
        for d in tc.orders(4 * m - s * s):
            c[d] = c.get(d, 0) + (1 if s == 0 else 2) * QQ(int(pari(d).qfbclassno())) / tc.u(d)
        s += 1
    return c


def w1_task(args):
    e, x = args
    return bat.task((e, x))


if __name__ == '__main__':
    t0 = time.time()
    print("QUICK TEST (not a receipt): the latch summed over the levels, on windows; q = 2.")
    with Pool(len(XS)) as pool:
        W = pool.map(window_split, XS)
    bj = json.load(open(os.path.join('intake', 'raw', 'plans_2026-11-20', 'latch_battery', 'scratch', 'battery.json')))
    print(f"[{time.time() - t0:.0f} s] windows done")

    # ---- step 1 / control (c): the split
    print("\n== Step 1: D = Arch - Prime, Prime = sum_n Lambda(n) n^-1/2 K_g(log n), K_g = 2q(2A(t) - A(t+2l) - A(t-2l))")
    print("   pole-free: |M0(g)|/|g|_1 and |M0(T_q g)|/|g|_1 per window:",
          " ".join(f"{w['M0_rel']:.1e}/{w['M0T_rel']:.1e}" for w in W))
    print(f"{'x':>5} {'D direct (8W(g)-W(Tg))':>24} {'D battery.json':>16} {'Arch - Prime(spec A)':>22} {'rel diff':>9}"
          f" {'Arch - Prime(space A)':>22} {'rel diff':>9}")
    for w in W:
        Ds = w['Arch'] - w['Prime_s']; Dd = w['Arch'] - w['Prime_d']
        w['D'] = w['D_direct']
        w['D_battery'] = bj['windows'][str(w['x'])]
        print(f"{w['x']:5g} {w['D_direct']:24.14f} {w['D_battery']:16.8f} {Ds:22.14f} {abs(Ds - w['D_direct']) / abs(w['D_direct']):9.1e}"
              f" {Dd:22.14f} {abs(Dd - w['D_direct']) / abs(w['D_direct']):9.1e}")

    # ---- control (b): trace formula vs BrandtModule
    pmax = max(t['p'] for w in W for t in w['terms'])
    levels = [p for p in prime_range(3, pmax + 1)]
    TR = {}
    nb = 0; bad = 0
    for p in levels:
        M = BrandtModule(p)
        for m in range(2, 13):
            if m % p == 0 or int(np.sqrt(m)) ** 2 == m:
                continue
            a = M.hecke_matrix(m).trace(); b = tc.trace_formula(p, m)
            nb += 1; bad += (a != b)
            if m in MS:
                TR[(p, m)] = (QQ(a), QQ(b))
    print(f"\n== Control (b): Eichler's trace formula against BrandtModule(p).hecke_matrix(m).trace(), p = 3 .. {pmax} prime,"
          f" m = 2 .. 12 non-square, p not | m: {nb - bad} of {nb} agree")

    # ---- step 2: the across-levels identity
    print("\n== Step 2: sum_p w_p Tr B_p(m) = sum_d c_m(d) (1/2) sum_p w_p (1 - chi_d(p)), w_p = (log p/sqrt p) K_g(log p),"
          " p | 2m excluded")
    rng = np.random.default_rng(20261120)
    rows3 = {}
    for m in MS:
        c = coins(m)
        N = sum(c.values())
        sig = sum(dd for dd in range(1, m + 1) if m % dd == 0)
        lam = sum(min(dd, m // dd) for dd in range(1, m + 1) if m % dd == 0)
        assert N == 2 * sig - lam
        print(f" m = {m}: coins {sorted(((int(d), str(cc)) for d, cc in c.items()), reverse=True)}, N_m = {N},"
              f" sigma_1 = {sig}, lambda = {lam}")
        print(f"   {'x':>5} {'LT (Brandt)':>16} {'LT (formula)':>16} {'coins side':>16} {'diff':>9} {'random-coin side':>17}"
              f" {'P1':>14} {'E + 2LT/N + TC/N':>17} {'E - (2LC+TC)/lam':>17}")
        for w in W:
            pr = [t for t in w['terms'] if t['prime']]
            wp = {t['p']: np.log(t['p']) / np.sqrt(t['p']) * t['Kd'] for t in pr}
            lv = [p for p in wp if (2 * m) % p != 0]
            E = sum(wp[p] for p in wp if (2 * m) % p == 0)
            LTb = sum(wp[p] * float(TR[(p, m)][0]) for p in lv)
            LTf = sum(wp[p] * float(TR[(p, m)][1]) for p in lv)
            side = sum(float(cc) * 0.5 * sum(wp[p] * (1 - tc.coin(d, p)) for p in lv) for d, cc in c.items())
            eps = {d: {p: rng.choice([-1, 1]) for p in lv} for d in c}
            rside = sum(float(cc) * 0.5 * sum(wp[p] * (1 - eps[d][p]) for p in lv) for d, cc in c.items())
            TC = sum(float(cc) * sum(wp[p] * tc.coin(d, p) for p in lv) for d, cc in c.items())
            S = sum(wp[p] for p in lv)
            LC = LTb - sig * S
            P1 = w['P1']
            f1 = E + 2 * LTb / float(N) + TC / float(N)
            f2 = E - (2 * LC + TC) / lam
            rows3[(m, w['x'])] = dict(E=E, LT=LTb, LC=LC, TC=TC, S=S, rside=rside, side=side)
            print(f"   {w['x']:5g} {LTb:16.10f} {LTf:16.10f} {side:16.10f} {abs(LTb - side):9.1e} {rside:17.10f}"
                  f" {P1:14.10f} {f1:17.10f} {f2:17.10f}")
        print(f"   levels used (p not | 2m, w_p != 0 at x = {XS[-1]:g}): {[p for p in prime_range(3, pmax + 1) if (2 * m) % p]}")

    # ---- step 3: the terms per window
    print("\n== Step 3: per window (D = Arch - P1 - P2; P1, P2 enter D with a minus sign); ratios to D in brackets")
    hdr = f"{'x':>5} {'D':>12} {'Arch':>12} {'P1 (primes)':>20} {'P2 (powers)':>20}"
    for m in MS:
        hdr += f" {'LC_' + str(m):>20} {'TC_' + str(m):>20} {'E_' + str(m):>20}"
    print(hdr)
    for w in W:
        D = w['D']
        f = lambda v: f"{v:11.4f} [{v / D:+6.3f}]"
        line = f"{w['x']:5g} {D:12.4f} {w['Arch']:12.4f} {f(w['P1']):>20} {f(w['P2']):>20}"
        for m in MS:
            r = rows3[(m, w['x'])]
            line += f" {f(r['LC']):>20} {f(r['TC']):>20} {f(r['E']):>20}"
        print(line)
    for name, get in [('Arch', lambda w: w['Arch']), ('P1', lambda w: w['P1']), ('P2', lambda w: w['P2'])] + \
            [(f'{k}_{m}', (lambda k, m: (lambda w: rows3[(m, w['x'])][k]))(k, m)) for m in MS for k in ('LC', 'TC', 'E')]:
        vals = [get(w) for w in W]
        sg = ''.join('+' if v > 0 else ('-' if v < 0 else '0') for v in vals)
        rel = [v / w['D'] for v, w in zip(vals, W)]
        print(f"   {name:6s} signs {sg}   |term|/D from {min(abs(r) for r in rel):.3f} to {max(abs(r) for r in rel):.3f}")

    # ---- step 4: the latch comparison
    print(f"\n[{time.time() - t0:.0f} s] W1 at p = {bat.LEVELS[-1]} (battery.py's task, recomputed)")
    e = bat.eig(bat.LEVELS[-1])
    with Pool(len(XS), initializer=bat.init) as pool:
        rr = pool.map(w1_task, [(e, x) for x in XS])
    W1 = np.array([r['W1'] for r in sorted(rr, key=lambda r: r['x'])])
    D = np.array([w['D'] for w in W]); Ar = np.array([w['Arch'] for w in W])
    P1 = np.array([w['P1'] for w in W]); P2 = np.array([w['P2'] for w in W])
    Rj = np.array(bj['results']['W1'][str(bat.LEVELS[-1])]['R'])
    print("   W1/D recomputed vs battery.json, max rel diff:", f"{np.max(np.abs(W1 / D - Rj) / Rj):.1e}")

    def spread(v):
        return v.max() / v.min() if v.min() > 0 else float('inf')

    def best_scale(add, idx):
        # minimise the spread of (s W1 - add)/D over s > 0 (log grid, then refine)
        best = (np.inf, None)
        for s in np.exp(np.linspace(np.log(1e-4), np.log(1e4), 8001)):
            r = (s * W1[idx] - add[idx]) / D[idx]
            sp = spread(r)
            if sp < best[0]:
                best = (sp, s)
        s0 = best[1]
        for s in s0 * np.exp(np.linspace(-0.01, 0.01, 2001)):
            r = (s * W1[idx] - add[idx]) / D[idx]
            sp = spread(r)
            if sp < best[0]:
                best = (sp, s)
        return best + (s0 >= 0.99e4,)

    for label, idx in [('7 windows x = 2 .. 11 (as icosian_latch)', np.arange(7)), ('8 windows x = 2 .. 17 (as battery)', np.arange(8))]:
        print(f"\n   {label}:")
        before = W1[idx] / D[idx]
        print(f"     before: W1/D normalised   " + " ".join(f"{v:6.3f}" for v in before / before.mean()) + f"   spread {spread(before):.3f}")
        sA = float(np.sum(W1[idx] * Ar[idx]) / np.sum(W1[idx] ** 2))
        print(f"     W1 against Arch: s W1/Arch (s = {sA:.5f}, least squares s W1 ~ Arch) " + " ".join(f"{v:6.3f}" for v in sA * W1[idx] / Ar[idx])
              + f"   spread {spread(W1[idx] / Ar[idx]):.3f}")
        for nm, add in [('P1 (level-summed prime letters)', P1), ('P1 + P2 (all of Prime)', P1 + P2)]:
            bs = best_scale(add, idx)
            for sl, s in [('s fit to Arch', sA), ('s minimising the spread' + (' (at the grid top 1e4: the infimum is s -> infinity, the before spread)' if bs[2] else ''), bs[1])]:
                r = (s * W1[idx] - add[idx]) / D[idx]
                print(f"     after, subtract {nm}, {sl} (s = {s:.5f}): " + " ".join(f"{v:6.3f}" for v in r) + f"   spread {spread(r):.3f}")
        r = (Ar[idx] - P1[idx] - P2[idx]) / D[idx]
        print(f"     tautology check, Arch - P1 - P2 over D: " + " ".join(f"{v:.12f}" for v in r))
    print(f"\nelapsed {time.time() - t0:.0f} s")
