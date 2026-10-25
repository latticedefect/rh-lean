# Task 4: the Lee-Yang partition of the level's cusp coefficients, and the truncated Dirichlet polynomial.
# Usage: OPENBLAS_NUM_THREADS=1 sage fz_leeyang.sage NCPU      -> leeyang.json, leeyang.log  (needs zeros_<p>.json)
# Z_M(z) = sum_{n<=M} c_n z^n, c_n = S^c(n) (eta: integers; triv: (G_0(n)(p-1) - 216 sigma'(n))/(p-1), exact),
# cutoffs M in {N = p//108 (window), floor(sqrt p), floor(6.2 sqrt p) (the A = 1 AFE length of brandt_rows)}.
# Roots: PARI polroots at 120 digits on the exact integer polynomial (z^{n1} factor removed). On-circle counts with
# tolerances 1e-8, 1e-3, 1e-2 on ||z| - 1|. Parity split Z = g(z^2) + z h(z^2): g(w) = sum c_{2k} w^k,
# h(w) = sum c_{2k+1} w^k; |h|/|g| on |w| = 1 at 2^16 points. Support of c_n mod 6 on and beyond the window.
# Dirichlet polynomial P(s) = sum_{n <= floor(sqrt p)} c_n n^-s: zeros by grid argument principle on
# [-3, 3] x (0, 40] (step 0.01) with Newton refinement; compared with the zeros of Sp from fz_zeros.sage.
import sys, os, json, math, time
sys.path.insert(0, os.getcwd())
import numpy as np
from fz_common import *
sys.stdout.reconfigure(line_buffering=True)
NCPU = int(sys.argv[1]) if len(sys.argv) > 1 else 12
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a)
pari.set_real_precision(120)

def int_coeffs(d, M):
    p = d["p"]
    if d["row"] == "triv":
        return [ZZ(int(d["G0"][n])) * (p - 1) - 216 * ZZ(int(d["sig"][n])) for n in range(M + 1)], ZZ(p - 1)
    return [ZZ(int(round(d["S"][n]))) for n in range(M + 1)], ZZ(1)

@parallel(ncpus=NCPU)
def roots_job(p, row, M):
    d = load(p, row)
    c, den = int_coeffs(d, M)
    c[0] = 0
    n1 = min(n for n in range(M + 1) if c[n] != 0)
    R = PolynomialRing(ZZ, 'z')
    P = R(c[n1:])
    rts = pari(P).polroots()
    mods = sorted(float(abs(CC(r))) for r in rts)
    args_ = [float(CC(r).arg()) for r in rts]
    # parity split on |w| = 1
    cf = np.array([float(x) / float(den) for x in c])
    g = cf[0::2]; h = cf[1::2]
    K = 2 ** 16
    w = np.exp(2j * math.pi * np.arange(K) / K)
    gv = np.polyval(g[::-1], w); hv = np.polyval(h[::-1], w)
    ratio = np.abs(hv) / np.maximum(np.abs(gv), 1e-300)
    return dict(M=M, deg=P.degree(), n1=n1, mods=mods, args=args_, g_zero=bool(np.all(g == 0)), h_zero=bool(np.all(h == 0)),
                ratio_min=float(ratio.min()), ratio_max=float(ratio.max()), frac_h_lt_g=float(np.mean(np.abs(hv) < np.abs(gv))),
                g_max=float(np.abs(gv).max()), h_max=float(np.abs(hv).max()))

res = {}
jobs = []
for p in LEVELS:
    N = p // 108
    for row in ("eta", "triv"):
        for M in sorted(set([N, int(math.isqrt(p)), int(6.2 * math.sqrt(p))])):
            jobs.append((p, row, M))
RJ = {}
for (args, kw), v in roots_job(jobs): RJ[args] = v

for p in LEVELS:
    N = p // 108
    Zz = json.load(open("zeros_%d.json" % p))
    for row in ("eta", "triv"):
        d = load(p, row)
        S = d["S"]; nn = np.arange(len(S))
        nzw = nn[(S != 0) & (nn <= N) & (nn >= 1)]; nzo = nn[(S != 0) & (nn > N)]
        mod6w = sorted(set(int(x % 6) for x in nzw)); frac1o = float(np.mean(nzo % 6 == 1))
        r = dict(support_mod6_window=mod6w, frac_n_eq_1_mod6_beyond=frac1o, cutoffs={})
        log("p=%d row=%s: residues mod 6 of n with c_n != 0, n <= N=%d: %s; beyond the window (N < n <= NMAX): fraction n = 1 mod 6 = %.3f"
            % (p, row, N, mod6w, frac1o))
        for M in sorted(set([N, int(math.isqrt(p)), int(6.2 * math.sqrt(p))])):
            v = RJ[(p, row, M)]
            m = np.array(v["mods"])
            on8 = int(np.sum(np.abs(m - 1) < 1e-8)); on3 = int(np.sum(np.abs(m - 1) < 1e-3)); on2 = int(np.sum(np.abs(m - 1) < 1e-2))
            rr = dict(deg=v["deg"], n1=v["n1"], on_1e8=on8, on_1e3=on3, on_1e2=on2, inside=int(np.sum(m < 1 - 1e-8)),
                      outside=int(np.sum(m > 1 + 1e-8)), mod_min=float(m.min()), mod_max=float(m.max()),
                      median_abs_log_mod=float(np.median(np.abs(np.log(m)))),
                      g_zero=v["g_zero"], h_zero=v["h_zero"], ratio_h_over_g_min=v["ratio_min"], ratio_h_over_g_max=v["ratio_max"],
                      frac_circle_h_lt_g=v["frac_h_lt_g"])
            r["cutoffs"][str(M)] = rr
            log("   M=%d: Z_M = z^%d * P, deg P = %d; zeros with ||z|-1| < 1e-8: %d, < 1e-3: %d, < 1e-2: %d; inside %d, outside %d; |z| in [%.6f, %.6f], median |log|z|| %.2e"
                % (M, v["n1"], v["deg"], on8, on3, on2, rr["inside"], rr["outside"], rr["mod_min"], rr["mod_max"], rr["median_abs_log_mod"]))
            log("        parity split: g == 0: %s, h == 0: %s; |h/g| on |w|=1: min %.3g, max %.3g; fraction of circle with |h| < |g|: %.3f"
                % (v["g_zero"], v["h_zero"], v["ratio_min"], v["ratio_max"], v["frac_h_lt_g"]))
        # Dirichlet polynomial
        Mq = int(math.isqrt(p))
        c = S[:Mq + 1].copy(); c[0] = 0
        ns = np.nonzero(c)[0]; cs = c[ns]; lns = np.log(ns.astype(float))
        sig = np.arange(-3.0, 3.0001, 0.01) + 0.0037; tt = np.arange(0.0, 40.01, 0.01) + 0.0041
        V = (np.exp(-np.outer(sig, lns)) * cs[None, :]) @ np.exp(-1j * np.outer(lns, tt))
        dS = np.angle(V[1:, :] / V[:-1, :]); dT = np.angle(V[:, 1:] / V[:, :-1])
        W = np.rint((dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi))
        Pz = []
        for (a, b) in np.argwhere(W != 0):
            s = complex(sig[a] + 0.005, tt[b] + 0.005)
            for it in range(80):
                e = np.exp(-s * lns); f = np.sum(cs * e); fd = -np.sum(cs * lns * e)
                st = f / fd
                if abs(st) > 0.02: st *= 0.02 / abs(st)
                s -= st
                if abs(st) < 1e-14: break
            Pz.append(s)
        Pz = sorted(Pz, key=lambda z: z.imag)
        strip = [z for z in Pz if 0 < z.real < 2 and z.imag <= 40]
        Sz = [complex(z["re"], z["im"]) for z in Zz[row]["zeros"] if 0 < z["re"] < 2 and z["im"] <= 40]
        dist = [min(abs(z - w) for w in Pz) if Pz else float("inf") for z in Sz]
        r["dirichlet"] = dict(M=Mq, n_terms=len(ns), zeros_total_box=len(Pz), zeros_in_strip=len(strip),
                              re_range=[float(min(z.real for z in Pz)), float(max(z.real for z in Pz))] if Pz else None,
                              strip_zeros=[[z.real, z.imag] for z in strip],
                              Sp_zero_to_nearest_P_zero=dict(min=float(min(dist)), median=float(np.median(dist)), max=float(max(dist)),
                                                            n_within_0p05=int(sum(x < 0.05 for x in dist)), n_Sp=len(Sz)))
        log("   Dirichlet polynomial P(s) = sum_{n<=%d} c_n n^-s (%d nonzero terms): zeros in [-3,3]x(0,40]: %d, Re range %s; in 0<Re s<2: %d"
            % (Mq, len(ns), len(Pz), r["dirichlet"]["re_range"], len(strip)))
        log("        distance from each of the %d zeros of Sp in (0,2)x(0,40] to the nearest zero of P: min %.3g, median %.3g, max %.3g; within 0.05: %d"
            % (len(Sz), min(dist), np.median(dist), max(dist), r["dirichlet"]["Sp_zero_to_nearest_P_zero"]["n_within_0p05"]))
        log("        P zeros in the strip: %s" % (" ".join("%.4f%+.4fi" % (z.real, z.imag) for z in strip[:60])))
        res["%d_%s" % (p, row)] = r
json.dump(res, open("leeyang.json", "w"), indent=1, default=float)
log("done")
