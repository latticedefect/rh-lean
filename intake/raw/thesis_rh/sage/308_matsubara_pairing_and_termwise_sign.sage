"""
308: the archimedean Matsubara tower — identity, per-mode signs, and the residual.
2026-09-11.  Follows receipt 307/307b's diagnosis (the Born witness omits the
infinite place; a sum of squares cannot cancel).

proof.md 2026-07-02 claims, as exact algebra:

  Arch(g) := (1/pi) int_0^inf ghat(tau)^2 k(tau) dtau
           = (-gamma - log pi) * |g|^2  +  sum_{m>=0} [ |g|^2/(m+1) - 2 LA(2m + 1/2) ]

  LA(s) = int_0^L e^{-s u} A(u) du,   A = autocorr,   |g|^2 = A(0) = int g^2.

Computed here:
 (a) Arch(g) directly (stabilised quadrature, TAUMAX from 307b) vs the Matsubara sum
     truncated at M modes; convergence in M.
 (b) the per-mode bracket  b_m = |g|^2/(m+1) - 2 LA(2m+1/2):  its SIGN, and whether
     it decays like m^{-2} (proof.md: "brackets ~ m^{-2} only when paired").
 (c) the residual  R(x,g) := 2 M0^2 + (-gamma - log pi)|g|^2 - 2 primeComb(x,g),
     i.e. weilForm minus the bracket tower.  If every b_m >= 0 then
     weilForm >= R, and positivity of weilForm would follow from positivity of R
     alone -- a finite statement with no tower.
 (d) the split reported per window: weilForm, R, sum of brackets.

Outputs: _out/308_matsubara_pairing_and_termwise_sign.jsonl
"""

import json, os
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 30

OUT = "_out/308_matsubara_pairing_and_termwise_sign.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

EULER = float(euler_gamma)
LOGPI = float(log(pi))

def make_window(L):
    def g(w):
        w = float(w)
        if abs(w) >= L: return 0.0
        return float(exp(1 - 1 / (1 - (w / L) ** 2)))
    return g
def integ(f, a, b): return numerical_integral(f, a, b, max_points=600)[0]
def M0(g, L): return integ(lambda w: g(w) * exp(-w / 2), -L, L)
def ghat(g, L, tau): return integ(lambda w: g(w) * cos(tau * w), -L, L)
def archK(t): return float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI
def autocorr(g, L, t):
    lo, hi = max(-L, -L - t), min(L, L - t)
    return 0.0 if hi <= lo else integ(lambda w: g(w) * g(w + t), lo, hi)
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0
def primeComb(x, g, L):
    return sum(vonmangoldt(n) / float(sqrt(n)) * autocorr(g, L, float(log(n)))
               for n in range(2, int(floor(x)) + 1) if vonmangoldt(n) != 0.0)
def LA(g, L, s):
    return integ(lambda u: exp(-s * u) * autocorr(g, L, u), 0.0, 2 * L)

XS = [2.0, 3.0, 5.0, 11.0]
MMAX = 400

for x in XS:
    L = float(log(x) / 2); g = make_window(L)
    norm2 = autocorr(g, L, 0.0)                    # |g|^2 = int g^2
    norm2_chk = integ(lambda w: g(w) ** 2, -L, L)
    arch_direct = (1 / float(pi)) * integ(lambda t: ghat(g, L, t) ** 2 * archK(t), 1e-9, 300.0)
    print("=" * 78)
    print("x = %s   L = %s   |g|^2 = %s  (check %s)"
          % (x, RR(L).str(digits=8), RR(norm2).str(digits=12), RR(norm2_chk).str(digits=12)))
    print("  Arch direct = %s" % RR(arch_direct).str(digits=14))
    row({"part": "setup", "x": x, "L": RR(L).str(digits=15),
         "norm2": RR(norm2).str(digits=15), "norm2_check": RR(norm2_chk).str(digits=15),
         "arch_direct": RR(arch_direct).str(digits=15)})

    # ---------------------------------------------- (a)(b) the bracket tower
    brackets = []
    partial = (-EULER - LOGPI) * norm2
    marks = {}
    neg = 0
    for m in range(MMAX):
        la = LA(g, L, 2 * m + 0.5)
        b = norm2 / (m + 1) - 2 * la
        brackets.append(b)
        if b < 0: neg += 1
        partial += b
        if m + 1 in (1, 5, 20, 50, 100, 200, 400):
            marks[m + 1] = partial
    print("  per-mode brackets b_m = |g|^2/(m+1) - 2 LA(2m+1/2):")
    print("    %-5s %-18s %-18s %-14s" % ("m", "b_m", "m^2 * b_m", "sign"))
    for m in [0, 1, 2, 5, 10, 50, 100, 200, 399]:
        bm = brackets[m]
        print("    %-5d %-18s %-18s %-14s" % (m, RR(bm).str(digits=11),
              RR((m + 1) ** 2 * bm).str(digits=11), "+" if bm >= 0 else "-"))
        row({"part": "bracket", "x": x, "m": m, "b_m": RR(bm).str(digits=15),
             "m2_b_m": RR((m + 1) ** 2 * bm).str(digits=15), "nonneg": bool(bm >= 0)})
    print("    negative brackets among m < %d : %d" % (MMAX, neg))
    print("  Matsubara partial sums vs direct:")
    for M in sorted(marks):
        print("    M=%-5d sum = %-18s   diff from direct = %s"
              % (M, RR(marks[M]).str(digits=12), RR(marks[M] - arch_direct).str(digits=9)))
        row({"part": "partial", "x": x, "M": M, "sum": RR(marks[M]).str(digits=15),
             "diff": RR(marks[M] - arch_direct).str(digits=15)})
    row({"part": "bracket_summary", "x": x, "n_negative": neg, "MMAX": MMAX,
         "all_nonneg": bool(neg == 0)})

    # ------------------------------------------------------ (c)(d) the residual
    pole = 2 * M0(g, L) ** 2
    comb = 2 * primeComb(x, g, L)
    R = pole + (-EULER - LOGPI) * norm2 - comb
    W = pole + arch_direct - comb
    tower = sum(brackets)
    print("  SPLIT:  weilForm = %s" % RR(W).str(digits=12))
    print("          pole            = %s" % RR(pole).str(digits=12))
    print("          (-g-logpi)|g|^2 = %s" % RR((-EULER - LOGPI) * norm2).str(digits=12))
    print("          -2*primeComb    = %s" % RR(-comb).str(digits=12))
    print("          residual R      = %s   (sign %s)"
          % (RR(R).str(digits=12), "+" if R >= 0 else "-"))
    print("          bracket tower   = %s   (sign %s)"
          % (RR(tower).str(digits=12), "+" if tower >= 0 else "-"))
    print("          R + tower       = %s   vs weilForm %s"
          % (RR(R + tower).str(digits=12), RR(W).str(digits=12)))
    row({"part": "split", "x": x, "weilForm": RR(W).str(digits=15),
         "pole": RR(pole).str(digits=15),
         "const_term": RR((-EULER - LOGPI) * norm2).str(digits=15),
         "minus_comb": RR(-comb).str(digits=15),
         "residual_R": RR(R).str(digits=15), "R_nonneg": bool(R >= 0),
         "bracket_tower": RR(tower).str(digits=15), "tower_nonneg": bool(tower >= 0),
         "R_plus_tower": RR(R + tower).str(digits=15),
         "closes": bool(abs(R + tower - W) < 1e-6)})

fh.close()
print("\nwrote", OUT)
