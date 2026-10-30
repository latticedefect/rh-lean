# db_rows.py OUTDIR : part (B2) of deep_bridge (proposal.md §2). The cached eta row S = G[1][1] and photon row G[0][0]
# of brandt_rows/rows_<p>.npz (read in place), their formal Euler-product proxies (log coefficients b = c/log n, c the
# coefficients of -F'/F, F = sum a(n) n^-s / a(1), the pcore.logderiv_coeffs recursion), against L(eta), the photon
# window series zeta_K (1 + 2 4^-s)(1 - 3^-s + 3 9^-s), and zeta_K; random beyond-window control.
import sys, os, json, time, math
import numpy as np
t0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - t0), *a, flush=True)
OUT = sys.argv[1]
BR = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/"
LEVELS = [5003, 20021, 50021]
TS = [10.0, 17.0, 23.0, 35.0, 51.0, 100.0, 250.0, 1000.0]; EPS = [0.0, 0.01, 0.05]
SEED = 20261030; rs = np.random.default_rng(SEED)

def logderiv_coeffs(a, M):     # identical algorithm to compute/sage/positive_chase/pcore.py logderiv_coeffs
    c = np.zeros(M + 1); acc = np.zeros(M + 1); lg = np.log(np.maximum(np.arange(M + 1), 1))
    for n in range(1, M + 1):
        c[n] = (a[n] * lg[n] - acc[n]) / a[1]
        if c[n] != 0.0 and 2 * n <= M:
            k = M // n; acc[2 * n::n][:k - 1] += c[n] * a[2:k + 1]
    return c

def primes_upto(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]

def lam_targets(M):
    """Lambda_eta(n), Lambda_K(n) for n <= M (prime powers)."""
    le = np.zeros(M + 1); lk = np.zeros(M + 1)
    for q in primes_upto(M):
        q = int(q); lq = math.log(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= M:
            if q in (2, 3): te = 0.0
            elif q % 3 == 2: te = 1.0 + (-1) ** k
            elif cube: te = 2.0
            else: te = 2.0 if k % 3 == 0 else -1.0
            chi = 0 if q == 3 else (1 if q % 3 == 1 else -1)
            le[n] = te * lq; lk[n] = (1 + chi ** k) * lq
            k += 1; n *= q
    return le, lk

def photon_window_series(M):
    chi = np.array([0, 1, -1])[np.arange(M + 1) % 3]
    r = np.zeros(M + 1)
    for d in range(1, M + 1):
        if chi[d] != 0: r[d::d] += chi[d]
    r[0] = 0
    def conv(a, f):   # f: dict m -> coefficient
        out = np.zeros(M + 1)
        for m, v in f.items():
            out[m::m][:len(a[1:M // m + 1])] += v * a[1:M // m + 1]
        return out
    return conv(conv(r, {1: 1.0, 4: 2.0}), {1: 1.0, 3: -1.0, 9: 3.0})

def partials(b, s, M):
    n = np.arange(2, M + 1)
    return np.concatenate([[0, 0], np.cumsum(b[2:M + 1] * np.exp(-s * np.log(n)))])   # index x -> sum_{2<=n<=x}

def growth(c, lo, M):
    """slope of log max_{dyadic block} |c(n)| against log n, blocks fully above lo."""
    xs, ys = [], []
    k = int(math.ceil(math.log2(max(lo, 2))))
    while 2 ** (k + 1) <= M:
        blk = np.abs(c[2 ** k:2 ** (k + 1)]); mx = blk.max()
        if mx > 0: xs.append(math.log(2 ** k)); ys.append(math.log(mx))
        k += 1
    if len(xs) < 2: return None, xs, ys
    return float(np.polyfit(xs, ys, 1)[0]), xs, ys

def compare(b, bt, M, N0):
    """per s: e(x) = |L_row(x) - L_target(x)| at checkpoints; first x (any t, eps = 0) with e > 0.01."""
    CK = sorted(set([int(round(10 ** (k / 8))) for k in range(8, 8 * 6)] + [N0 - 1, N0, N0 + 1, 2 * N0, 5 * N0, 10 * N0]))
    CK = [x for x in CK if 2 <= x <= M]
    out = {}; first = M + 1
    for eps in EPS:
        for t in TS:
            s = complex(0.5 + eps, t)
            Lr = partials(b, s, M); Lt = partials(bt, s, M); e = np.abs(Lr - Lt)
            if eps == 0.0:
                bad = np.nonzero(e > 0.01)[0]
                if len(bad): first = min(first, int(bad[0]))
            out["%g_%g" % (eps, t)] = dict(x=CK, err=[float(e[x]) for x in CK], abs_row=[float(abs(Lr[x])) for x in CK],
                                         abs_target=[float(abs(Lt[x])) for x in CK], window_maxerr=float(e[:N0].max()))
    return out, first

le, lk = None, None
res = dict(params=dict(LEVELS=LEVELS, TS=TS, EPS=EPS, seed=SEED, BR=BR), levels={})
for p in LEVELS:
    Z = np.load(BR + "rows_%d.npz" % p)
    S = Z["G"][1][1].real.astype(float).copy(); S0 = Z["G"][0][0].real.astype(float).copy(); S[0] = 0; S0[0] = 0
    M = len(S) - 1; N0 = p // 108 + 1
    if le is None or len(le) < M + 1: le, lk = lam_targets(max(M, 214419))
    lg = np.log(np.maximum(np.arange(M + 1), 2)); lg[:2] = 1
    be = le[:M + 1] / lg; bk = lk[:M + 1] / lg; be[:2] = 0; bk[:2] = 0
    W = photon_window_series(M); cW = logderiv_coeffs(W, M); bW = cW / lg; bW[:2] = 0
    R = dict(NMAX=M, N0=N0, S1=float(S[1]), S0_1=float(S0[1]))
    for name, row, tgt in [("eta", S, be), ("photon", S0, bW)]:
        c = logderiv_coeffs(row, M); b = c / lg; b[:2] = 0
        win = float(np.abs(b[2:N0] - tgt[2:N0]).max()) if N0 > 2 else 0.0
        first_dev = int(np.nonzero(np.abs(b - tgt) > 1e-9)[0][0]) if np.any(np.abs(b - tgt) > 1e-9) else None
        sl, xs, ys = growth(c, N0, M)
        cmp, first = compare(b, tgt, M, N0)
        R[name] = dict(window_coeff_maxdiff=win, first_coeff_deviation=first_dev, growth_slope=sl, beta_star=(sl + 1 if sl is not None else None),
                       growth_pts=[xs, ys], cmp=cmp, X_tol=first, X_tol_over_N0=first / N0)
        log(p, name, "window diff %.2e, first dev n=%s, slope %s, X_tol %d (N0 %d)" % (win, first_dev, sl, first, N0))
        if name == "photon":   # photon row also against zeta_K itself
            cmpK, firstK = compare(b, bk, M, N0); R[name]["vs_zetaK"] = dict(cmp=cmpK, X_tol=firstK)
    # target self-check: L(eta)'s own b has no growth (|c(n)| <= 2 log n)
    R["eta_target_maxabs_c_over_logn"] = float(np.max(np.abs(le[2:M + 1]) / np.log(np.arange(2, M + 1))))
    # (B2c) control: beyond-window part of the eta row replaced by random signs times |S(n)|
    R["random"] = []
    for draw in range(5):
        Sr = S.copy(); sg = rs.choice([-1.0, 1.0], size=M + 1); Sr[N0:] = np.abs(S[N0:]) * sg[N0:]
        c = logderiv_coeffs(Sr, M); b = c / lg; b[:2] = 0
        sl, _, _ = growth(c, N0, M); cmp, first = compare(b, be, M, N0)
        R["random"].append(dict(growth_slope=sl, X_tol=first, X_tol_over_N0=first / N0,
                                err_end_eps0=[cmp["0_%g" % t]["err"][-1] for t in TS], err_end_eps05=[cmp["0.05_%g" % t]["err"][-1] for t in TS]))
        log(p, "random draw", draw, "slope %s X_tol %d" % (sl, first))
    res["levels"][str(p)] = R
res["seconds"] = time.time() - t0
with open(os.path.join(OUT, "rows_B2.json"), "w") as f: json.dump(res, f)
log("wrote rows_B2.json")
