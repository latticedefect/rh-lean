# Stage 3a: the level's Fricke/AFE split per row.  Usage: sage rows_afe.sage p NCPU
# Lambda_r(s; A) = Ssum_r(s; A) - eps_r * Dsum_r(s; A),
#   Ssum = sum_n S_r(n) (sqrt p/2 pi n)^s Gamma(s, 2 pi n A/sqrt p),
#   Dsum = sum_n D_r(n) (sqrt p/2 pi n)^(2-s) Gamma(2-s, 2 pi n/(A sqrt p)),
# S_r(n) = <P_r^c, T(n) P_r^c> (= G_r(n) for r = 1, 2; G_0(n) - 216 sigma(n)/(p-1) for the trivial row, whose
# photon part has a constant term and poles), D_r(n) = <P_r^c, T(n) W P_r^c>, W = Frobenius permutation of the cells.
# The fixed cell f and the signs eps_r are fixed by A-independence (as afe_test.sage).
# Measured: (i) A = 1: the two sums separately on Re s = 0.55 and 1, t = 0..30, with effective lengths;
# (ii) A = sqrt(p)/x, x on the window [6, N] (S-side of length ~ x, D-side of length ~ p/x): |Ssum|, |Dsum|,
# the A-independence of their difference, the growth exponent of |Dsum| in x, and the Deligne trivial bounds
# Dtriv_all = sum_{n>=1} d(n) sqrt(n) cm |w_n|, Dtriv_win = the same over n >= N (window vanishing used).
# Output: afe_<p>.json, afe_<p>.log
import sys, json, math, time
import numpy as np
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
mp.mp.dps = 30
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
Z = {k: v for k, v in np.load("rows_%d.npz" % p).items()}   # eager: forked workers must not share the zip handle
Nwin = int(Z["window"]); NMAX = int(Z["NMAX"])
cm = [float(v) for v in Z["cm"]]
dn = Z["dn"]
sq = mp.sqrt(p)
S = {0: [mp.mpf(float(v)) for v in Z["cusp"][0]], 1: [mp.mpf(float(v)) for v in Z["G"][1][1].real],
     2: [mp.mpf(float(v)) for v in Z["G"][2][2].real]}
def dual(f, r):
    arr = Z["D_f%d_r%d" % (f, r)]
    return [mp.mpc(float(z.real), float(z.imag)) for z in arr]
# trivial row: W fixes P_0 and the photon, so D_0 = S_0 for every f
assert all(np.allclose(Z["D_f%d_r0" % f], Z["G"][0][0]) for f in range(3))
def sides(s, A, Sv, Dv, nmax=NMAX, tol=mp.mpf(10) ** -16):
    s = mp.mpc(s); A = mp.mpf(A)
    Ss = mp.mpc(0); Ds = mp.mpc(0); Sabs = mp.mpf(0); Dabs_all = mp.mpf(0); Dabs_win = mp.mpf(0)
    lenS = lenD = 0
    doneS = doneD = False
    for n in range(1, nmax + 1):
        if not doneS:
            uS = 2 * mp.pi * n * A / sq
            wS = (sq / (2 * mp.pi * n)) ** s * mp.gammainc(s, uS)
            if Sv[n] != 0:
                Ss += Sv[n] * wS; Sabs += abs(Sv[n] * wS); lenS = n
            if uS > 3 * abs(s) + 10 and abs(wS) * dn[n] * mp.sqrt(n) * 6 < tol: doneS = True
        if not doneD:
            uD = 2 * mp.pi * n / (A * sq)
            wD = (sq / (2 * mp.pi * n)) ** (2 - s) * mp.gammainc(2 - s, uD)
            if Dv[n] != 0:
                Ds += Dv[n] * wD; lenD = n
            b = dn[n] * mp.sqrt(n) * abs(wD)
            Dabs_all += b
            if n >= Nwin: Dabs_win += b
            if uD > 3 * abs(2 - s) + 10 and abs(wD) * dn[n] * mp.sqrt(n) * 6 < tol: doneD = True
        if doneS and doneD: break
    else:
        if not (doneS and doneD): raise RuntimeError("NMAX too small for s=%s A=%s" % (s, A))
    return Ss, Ds, Sabs, Dabs_all, Dabs_win, lenS, lenD

@parallel(ncpus=NCPU)
def ev(r, f, sre, sim, A):
    Dv = dual(f, r) if r else [mp.mpc(v) for v in S[0]]
    out = sides(mp.mpc(sre, sim), A, S[r], Dv)
    return [complex(out[0]), complex(out[1]), float(out[2]), float(out[3]), float(out[4]), out[5], out[6]]

# ---- fix f, eps by A-independence (row 1 decides f; eps per row)
tests = [(0.8, 3.0), (1.3, 7.0)]
jobs = [(r, f, a, b, A) for r in (0, 1, 2) for f in range(3) for (a, b) in tests for A in (1.0, 1.3)]
res = {}
for (args, kw), val in ev(jobs): res[args] = val
choice = {}
for r in (0, 1, 2):
    best = None
    for f in range(3):
        for eps in (1, -1):
            err = 0.0
            for (a, b) in tests:
                v1 = res[(r, f, a, b, 1.0)]; v2 = res[(r, f, a, b, 1.3)]
                L1 = v1[0] - eps * v1[1]; L2 = v2[0] - eps * v2[1]
                err = max(err, abs(L1 - L2) / max(abs(L1), 1e-300))
            log("row %d fix=%d eps=%+d: A-independence rel. error %.2e" % (r, f, eps, err))
            if best is None or err < best[0]: best = (err, f, eps)
    choice[r] = best
f1 = choice[1][1]
log("chosen: %s (row 1 fixes the Frobenius cell f = %d)" % ({r: (c[1], c[2], "%.1e" % c[0]) for r, c in choice.items()}, f1))
for r in (0, 2):
    if choice[r][1] != f1:
        log("row %d: best f differs (%d); errors with f = %d recomputed below" % (r, choice[r][1], f1))
eps = {r: choice[r][2] for r in (0, 1, 2)}
fsel = {0: f1, 1: f1, 2: f1}
log("D_r(n) = 0 for n < N (max |D_r(n)|, n < N): %s" % {r: float(max(abs(z) for z in (dual(f1, r) if r else S[0])[1:Nwin])) for r in (0, 1, 2)})

# ---- (i) A = 1 grid
grid = [(sig, t) for sig in (0.55, 1.0) for t in [2.0 * k for k in range(16)]]
jobs = [(r, fsel[r], sig, t, 1.0) for r in (0, 1, 2) for (sig, t) in grid]
A1 = {}
for (args, kw), val in ev(jobs): A1[(args[0], args[2], args[3])] = val
log("A = 1: per row, |Ssum|, |Dsum|, lengths (last n before |term| < 1e-16)")
tabA1 = []
for r in (0, 1, 2):
    for sig in (0.55, 1.0):
        rows_ = [(t, abs(A1[(r, sig, t)][0]), abs(A1[(r, sig, t)][1]), A1[(r, sig, t)][5], A1[(r, sig, t)][6]) for (s2, t) in grid if s2 == sig]
        for t_, a_, b_, lS, lD in rows_:
            tabA1.append(dict(row=r, sigma=sig, t=t_, Ssum=a_, Dsum=b_, lenS=lS, lenD=lD))
        log("  row %d Re s = %.2f: max|Ssum| = %.4g, max|Dsum| = %.4g, median |Dsum|/|Ssum| = %.3g, lenS %d..%d, lenD %d..%d" % (
            r, sig, max(x[1] for x in rows_), max(x[2] for x in rows_), float(np.median([float(x[2]) / float(x[1]) for x in rows_])),
            min(x[3] for x in rows_), max(x[3] for x in rows_), min(x[4] for x in rows_), max(x[4] for x in rows_)))

# ---- (ii) A = sqrt(p)/x across the window
xg = [float(v) for v in np.exp(np.linspace(math.log(6.0), math.log(float(Nwin)), 12))]
pts = [(sig, T) for sig in (0.55, 1.0) for T in (0.0, 3.0, 6.5, 10.0)]
jobs = [(r, fsel[r], sig, T, float(math.sqrt(p) / x)) for r in (0, 1, 2) for (sig, T) in pts for x in xg]
X = {}
for (args, kw), val in ev(jobs): X[(args[0], args[2], args[3], round(math.sqrt(p) / args[4], 9))] = val
tabX = []; summ = []
for r in (0, 1, 2):
    for (sig, T) in pts:
        Lref = A1.get((r, sig, T))
        vals = [X[(r, sig, T, round(x, 9))] for x in xg]
        Ls = [v[0] - eps[r] * v[1] for v in vals]
        aerr = max(abs(L - Ls[0]) / abs(Ls[0]) for L in Ls)
        Dm = np.array([abs(v[1]) for v in vals]); Sm = np.array([abs(v[0]) for v in vals])
        Dta = np.array([v[3] * cm[r] for v in vals]); Dtw = np.array([v[4] * cm[r] for v in vals])
        lx = np.log(np.array(xg))
        good = Dm > 0
        eD = float(np.polyfit(lx[good], np.log(Dm[good]), 1)[0]) if good.sum() > 2 else float("nan")
        eS = float(np.polyfit(lx, np.log(Sm), 1)[0])
        for i, x in enumerate(xg):
            tabX.append(dict(row=r, sigma=sig, T=T, x=x, Ssum=float(Sm[i]), Dsum=float(Dm[i]), lenS=vals[i][5], lenD=vals[i][6],
                             Dtriv_all=float(Dta[i]), Dtriv_win=float(Dtw[i])))
        summ.append(dict(row=r, sigma=sig, T=T, A_indep=aerr, expS=eS, expD=eD,
                         Dsum_over_Dtriv_win_max=float(np.max(Dm / Dtw)), Dsum_over_Dtriv_all_max=float(np.max(Dm / Dta)),
                         Dsum_at_N=float(Dm[-1]), Dsum_at_6=float(Dm[0])))
        log("  row %d s = %.2f+%.1fi: A-indep over x %.1e | |Ssum| exp %+.3f | |Dsum| exp %+.3f, |Dsum| %.3g (x=6) -> %.3g (x=N) | "
            "max |Dsum|/DelTriv(n>=N) %.3g, /DelTriv(all n) %.3g | lenD(x=6..N) %d..%d" % (
            r, sig, T, aerr, eS, eD, Dm[0], Dm[-1], np.max(Dm / Dtw), np.max(Dm / Dta), vals[0][6], vals[-1][6]))
json.dump(dict(p=p, window=Nwin, choice={str(r): list(c) for r, c in choice.items()}, A1=tabA1, X=tabX, summary=summ),
          open("afe_%d.json" % p, "w"), indent=1, default=lambda o: int(o) if o in ZZ else float(o))
log("done")
