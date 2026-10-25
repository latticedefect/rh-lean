# 210_identity_channel_vs_pole_arch.sage — 2026-07-11
# Computes, for even smooth compactly supported windows g (support [-L/2, L/2]):
#   T(g)    = sum_{m>=2} Lambda(m) * m^{-1} * A_g(2*log m)      (prime-squares channel)
#   M0(g)   = int g(w) exp(-w/2) dw                              (pole moment)
#   arch(g) = (1/pi) int_0^inf ghat(tau)^2 * k(tau) dtau,        k = Re psi(1/4+i tau/2) - log pi
#   P(g)    = 2*M0^2 + arch
#   comb(g) = sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n),          x = exp(L)
#   W(g)    = 2*M0^2 + arch - 2*comb
# Two window shapes (C-infinity bump; cos^2 taper), L in {4, 6, 8}.
# Raw values to _out/210_identity_channel_vs_pole_arch.{json,txt}.

import json, os
from mpmath import mp, mpf, quad, psi, log, exp, cos, pi, sqrt

mp.dps = 25

OUT_DIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUT_DIR, exist_ok=True)
OUT_JSON = os.path.join(OUT_DIR, "210_identity_channel_vs_pole_arch.json")
OUT_TXT = os.path.join(OUT_DIR, "210_identity_channel_vs_pole_arch.txt")


def bump_window(L):
    h = mpf(L) / 2
    def g(w):
        u = w / h
        if abs(u) >= 1:
            return mpf(0)
        return exp(-1 / (1 - u * u))
    return g


def cos2_window(L):
    h = mpf(L) / 2
    def g(w):
        if abs(w) >= h:
            return mpf(0)
        c = cos(pi * w / (2 * h))
        return c * c
    return g


def autocorr(g, L, t):
    h = mpf(L) / 2
    t = mpf(abs(t))
    lo, hi = -h, h - t
    if hi <= lo:
        return mpf(0)
    return quad(lambda w: g(w) * g(w + t), [lo, (lo + hi) / 2, hi])


def pole_moment(g, L):
    h = mpf(L) / 2
    return quad(lambda w: g(w) * exp(-w / 2), [-h, 0, h])


def cos_transform(g, L, tau):
    h = mpf(L) / 2
    return quad(lambda w: g(w) * cos(tau * w), [-h, 0, h])


def arch_kernel(tau):
    return psi(0, mpf(1) / 4 + mpf(tau) / 2 * 1j).real - log(pi)


def arch_term(g, L, tau_max=200):
    def integrand(tau):
        gh = cos_transform(g, L, tau)
        return gh * gh * arch_kernel(tau)
    val = quad(integrand, [0, 2, 8, 30, tau_max])
    return val / pi


def lambda_table(N):
    lam = {}
    for p in prime_range(2, N + 1):
        q = p
        while q <= N:
            lam[q] = log(mpf(p))
            q *= p
    return lam


def channels(g, L):
    x = exp(mpf(L))
    sqx = int(sqrt(x))
    lam_sq = lambda_table(sqx)
    T = mpf(0)
    for m, lm in sorted(lam_sq.items()):
        a = autocorr(g, L, 2 * log(mpf(m)))
        T += lm / m * a
    nmax = int(x)
    lam_full = lambda_table(nmax)
    comb = mpf(0)
    for n, ln in sorted(lam_full.items()):
        t = log(mpf(n))
        if t > L:
            continue
        comb += ln / sqrt(mpf(n)) * autocorr(g, L, t)
    M0 = pole_moment(g, L)
    arch = arch_term(g, L)
    P = 2 * M0 * M0 + arch
    W = P - 2 * comb
    return dict(L=float(L), x=float(x), T=float(T), M0=float(M0),
                two_M0_sq=float(2 * M0 * M0), arch=float(arch), P=float(P),
                comb=float(comb), W=float(W), T_minus_P=float(T - P),
                T_minus_P_over_M0sq=float((T - P) / (M0 * M0)) if M0 != 0 else None,
                n_primesq_terms=len(lam_sq), n_comb_terms=len(lam_full))


results = []
for shape_name, mk in [("bump", bump_window), ("cos2", cos2_window)]:
    for L in [4, 6, 8]:
        g = mk(L)
        row = channels(g, L)
        row["shape"] = shape_name
        results.append(row)
        with open(OUT_JSON, "w") as f:
            json.dump(results, f, indent=1)

hdr = ("shape", "L", "T", "two_M0_sq", "arch", "P", "comb", "W", "T_minus_P", "T_minus_P_over_M0sq")
lines = ["\t".join(hdr)]
for r in results:
    lines.append("\t".join(str(r[k]) for k in hdr))
table = "\n".join(lines)
print(table)
with open(OUT_TXT, "w") as f:
    f.write(table + "\n")
