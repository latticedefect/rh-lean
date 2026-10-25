"""
211_explicit_formula_rank_window.sage — 2026-08-23

The Weil explicit formula for L(E,s) as a window form on the primes, and the
resulting GRH-conditional upper bound on the analytic rank.

Analytic normalisation (centre 1/2; zeros rho = 1/2 + i gamma; conductor N):
  sum_rho h(gamma) = g(0) log N + ARCH(g) - 2 sum_{p^k} s_k(p) log p g(k log p) / p^{k/2}
with h(t) = int g(x) e^{itx} dx, ARCH(g) = (1/2pi) int h(t) [ -2 log 2pi + 2 Re psi(1+it) ] dt,
s_k(p) = alpha_p^k + beta_p^k (alpha_p + beta_p = a_p / sqrt p, alpha_p beta_p = 1 at good p;
at multiplicative p: s_k = (a_p / sqrt p)^k, a_p in {+1,-1}; additive p: 0).
Window: g(x) = (1/Delta)(1 - |x|/Delta) on |x| <= Delta, so h(t) = sinc^2(Delta t / 2) >= 0,
h(0) = 1, g(0) = 1/Delta, primes up to e^Delta. Under GRH the r central zeros contribute r,
all other terms are >= 0, so r <= g(0) log N + ARCH - PRIME =: BOUND(Delta).

Part A (calibration): 11a1, 37a1, 389a1, 5077a1, 197a1 at Delta in {2,3,4}: zero side
(r + 2 sum_{gamma>0} h(gamma) over the first n_zeros zeros, tail estimate) vs prime side.
Part B: BOUND(Delta) at Delta = log 10^4, 10^5, 10^6 for the reference curves and the
leaderboard curves with rank >= 20 (snapshot 2026-08-23,
05_brandt_hamiltonian/sage/_in/elliptic_rank_leaderboard_2026-08-23.json); Delta = log 10^7
for the four top curves. Bad-prime a_p from local_data.

Output: _out/211_explicit_formula_rank_window.{txt,json}
"""
import json, os, time
from math import log, sqrt, sin, pi
import mpmath

here = os.path.dirname(os.path.abspath(__file__))
outdir = os.path.join(here, "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "211_explicit_formula_rank_window")
LOG2PI = log(2 * pi)

def h_win(t, Delta):
    u = Delta * t / 2.0
    if abs(u) < 1e-12:
        return 1.0
    return (sin(u) / u) ** 2

def g_win(x, Delta):
    return (1.0 / Delta) * max(0.0, 1.0 - abs(x) / Delta)

_arch_cache = {}
def arch(Delta):
    if Delta in _arch_cache:
        return _arch_cache[Delta]
    mpmath.mp.dps = 20
    D = mpmath.mpf(Delta)
    def integrand(t):
        u = D * t / 2
        hh = 1 if u == 0 else (mpmath.sin(u) / u) ** 2
        return hh * (-2 * mpmath.log(2 * mpmath.pi) + 2 * mpmath.re(mpmath.digamma(1 + 1j * t)))
    val = 2 * mpmath.quad(integrand, [0, 0.5, 2, 8, 32, 128, 1024, mpmath.inf]) / (2 * mpmath.pi)
    _arch_cache[Delta] = float(val)
    return float(val)

def bad_ap_table(E, N):
    tab = {}
    for p, _ in factor(N):
        ld = E.local_data(p)
        tab[int(p)] = int(ld.bad_reduction_type()) if ld.has_multiplicative_reduction() else 0
    return tab

def prime_side(E, N, Delta, apl, primes, badtab):
    X = exp(Delta)
    total = 0.0
    for p, a in zip(primes, apl):
        if p > X:
            break
        lp = log(p)
        if p in badtab:
            s1 = badtab[p] / sqrt(p)
            k = 1
            while k * lp <= Delta:
                total += (s1 ** k) * lp * g_win(k * lp, Delta) / p ** (k / 2.0)
                k += 1
            continue
        s1 = a / sqrt(p)
        sk_prev, sk = 2.0, s1   # s_0 = 2, s_1
        k = 1
        while k * lp <= Delta:
            total += sk * lp * g_win(k * lp, Delta) / p ** (k / 2.0)
            sk_prev, sk = sk, s1 * sk - sk_prev
            k += 1
    return 2.0 * total

def bound(E, N, Delta, apl, primes, badtab):
    g0 = 1.0 / Delta
    A = arch(Delta)
    P = prime_side(E, N, Delta, apl, primes, badtab)
    return {"Delta": float(Delta), "g0logN": g0 * float(log(N)), "arch": A, "prime": P, "bound": g0 * float(log(N)) + A - P}

OUT = {"calibration": {}, "bounds": {}}
t0 = time.time()

# ---------------- Part A: calibration ----------------
cal = {"11a1": 0, "37a1": 1, "389a1": 2, "5077a1": 3, "197a1": 1}
NZ = 500
for lab, r in cal.items():
    E = EllipticCurve(lab); N = int(E.conductor())
    zs = [float(z) for z in E.lseries().zeros(NZ)]
    zpos = [z for z in zs if z > 1e-6]
    T = max(zpos)
    Xmax = int(exp(4.0)) + 1
    primes = list(prime_range(Xmax + 1)); apl = [int(a) for a in E.aplist(Xmax)]
    badtab = bad_ap_table(E, N)
    rows = {}
    for Delta in (float(2), float(3), float(4)):
        zero_side = r * 1.0 + 2.0 * sum(h_win(z, Delta) for z in zpos)
        # tail: zeros beyond T, density ~ (1/2pi) log(N t^2/(2pi)^2), h <= 4/(Delta^2 t^2)
        tail = 2.0 * float(mpmath.quad(lambda t: (4.0 / (Delta ** 2 * t ** 2)) * (mpmath.log(N * t ** 2 / (4 * mpmath.pi ** 2)) / (2 * mpmath.pi)), [T, mpmath.inf]))
        ps = bound(E, N, Delta, apl, primes, badtab)
        rows["%.1f" % Delta] = {"zero_side_first_%d" % NZ: zero_side, "tail_estimate_upper": tail, "prime_side": ps["bound"], "diff": ps["bound"] - zero_side, "n_zeros_pos": len(zpos), "T": T}
    OUT["calibration"][lab] = {"rank": r, "conductor": N, "rows": rows}
    print("calibrated", lab, "N=%d r=%d" % (N, r), {k: round(v["diff"], 5) for k, v in rows.items()}, "tail<=", round(list(rows.values())[-1]["tail_estimate_upper"], 5), flush=True)
with open(base + ".json", "w") as fh:
    json.dump(OUT, fh, indent=1, default=str)

# ---------------- Part B: bounds ----------------
DELTAS = [log(10 ** 4), log(10 ** 5), log(10 ** 6)]
DELTA7 = log(10 ** 7)
curves = []
for lab, r in [("11a1", 0), ("37a1", 1), ("389a1", 2), ("5077a1", 3), ("197a1", 1), ("32a2", 0)]:
    E = EllipticCurve(lab); curves.append((lab, int(E.conductor()), E, r, False))
with open(os.path.join(here, "..", "..", "05_brandt_hamiltonian", "sage", "_in", "elliptic_rank_leaderboard_2026-08-23.json")) as fh:
    db = json.load(fh)["curves"]
db.sort(key=lambda z: -int(z["rank_lower_bound"]))
TOP7 = {302, 273, 12, 11}
for rec in db:
    rk = int(rec["rank_lower_bound"])
    if rk < 20:
        continue
    E = EllipticCurve(QQ, [QQ(a) for a in rec["ainvs"]])
    N = int(prod(ZZ(p) ** int(E.local_data(ZZ(p)).conductor_valuation()) for p in rec["bad_primes"]))
    curves.append(("#%d" % int(rec["id"]), N, E, rk, int(rec["id"]) in TOP7))
for lab, N, E, r, do7 in curves:
    Xmax = 10 ** 7 if do7 else 10 ** 6
    t1 = time.time()
    primes = list(prime_range(Xmax + 1)); apl = [int(a) for a in E.aplist(Xmax)]
    badtab = bad_ap_table(E, N)
    rows = {}
    for Delta in DELTAS + ([DELTA7] if do7 else []):
        rows["%.3f" % Delta] = bound(E, N, Delta, apl, primes, badtab)
    OUT["bounds"][lab] = {"conductor_digits": len(str(N)), "logN": float(log(N)), "rank_certified": r, "rows": rows, "aplist_seconds": round(time.time() - t1, 1)}
    print("%8s logN=%7.2f r>=%2d  bounds:" % (lab, log(N), r), ["%.2f" % v["bound"] for v in rows.values()], "(%.0fs)" % (time.time() - t1), flush=True)
    with open(base + ".json", "w") as fh:
        json.dump(OUT, fh, indent=1, default=str)

lines = ["211_explicit_formula_rank_window — 2026-08-23   elapsed %.0fs" % (time.time() - t0), ""]
lines.append("A. calibration: zero side (r + 2 sum_{gamma>0} h(gamma), first %d zeros) vs prime side; diff = prime - zero; tail = upper estimate of omitted zeros" % NZ)
for lab, d in OUT["calibration"].items():
    for D, v in d["rows"].items():
        lines.append("   %-7s N=%5d r=%d Delta=%s  zero=%.6f  prime=%.6f  diff=%+.6f  tail<=%.5f  (T=%.1f, %d zeros)" % (lab, d["conductor"], d["rank"], D, v["zero_side_first_%d" % NZ], v["prime_side"], v["diff"], v["tail_estimate_upper"], v["T"], v["n_zeros_pos"]))
lines.append("")
lines.append("B. GRH-conditional analytic-rank upper bound BOUND(Delta) = logN/Delta + ARCH - PRIME; columns Delta = ln 1e4, ln 1e5, ln 1e6 [, ln 1e7]")
lines.append("   %-8s %6s %5s | %8s %8s %8s %8s | %s" % ("curve", "logN", "r>=", "1e4", "1e5", "1e6", "1e7", "prime-side terms at the last Delta (g0logN, arch, prime)"))
for lab, d in OUT["bounds"].items():
    vals = list(d["rows"].values())
    cols = ["%8.2f" % v["bound"] for v in vals] + ["%8s" % "-"] * (4 - len(vals))
    last = vals[-1]
    lines.append("   %-8s %6.1f %5d | %s | (%.2f, %.3f, %.2f)" % (lab, d["logN"], d["rank_certified"], " ".join(cols), last["g0logN"], last["arch"], last["prime"]))
txt = "\n".join(lines)
with open(base + ".txt", "w") as fh:
    fh.write(txt + "\n")
print(txt)
