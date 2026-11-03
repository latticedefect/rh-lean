#!/usr/bin/python3
"""step5: scans inside the mixture cone (g even, g >= 0, f_g positive definite, f=fhat)
 (a) a = 0 (g a single Gaussian, ghat > 0: the doubly positive part of the cone): W/2P versus sigma -> not a constant multiple
 (b) depth of Weil violation: inf over (a, sigma) of W/(2P), and the fraction of the (a,sigma) rectangle with W < 0
 (c) which part of W breaks: line-by-line phases for D>=4 (zero off the unitary line by b = D/4 - 1/2)"""
import sys, math, cmath
sys.path.insert(0, ".")
from step4_mixture import *
import step4_mixture
out = open("step5_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()

SIGS = [0.08, 0.12, 0.2, 0.3, 0.5]
P_("== (a) a = 0, single Gaussian g (ghat > 0 on the unitary line): W / 2P and W, 2P versus sigma")
P_("   D | " + " | ".join("sigma=%.2f: W, 2P, W/2P" % s for s in SIGS[:3]))
tab = {}
for D in DIMS:
    row = []
    for s in SIGS:
        M = Mix(D, s)
        W, _ = M.Wzero(0.0); twoP = M.pole(0.0) + M.KP(0.0)
        row.append((W, twoP, W / twoP))
    tab[D] = row
    P_("  %2d | " % D + " | ".join("%9.3e %9.3e %8.3e" % r for r in row))
P_("   (columns for sigma = %s)" % SIGS)
P_("   ratio W/2P across sigma, per D:  " + "; ".join("D=%d: %s" % (D, " ".join("%.2e" % r[2] for r in tab[D])) for D in DIMS))

P_("\n== (b) sign structure of W over the rectangle a in [0,1.5] (step 0.025) x sigma in %s" % SIGS)
for D in DIMS:
    neg = tot = 0; inf = 1e9; sup = -1e9; arg = None
    for s in SIGS:
        M = Mix(D, s)
        for j in range(61):
            a = 0.025 * j
            W, _ = M.Wzero(a); twoP = M.pole(a) + M.KP(a)
            r = W / twoP; tot += 1; neg += (W < 0)
            if r < inf: inf = r; arg = (a, s)
            if r > sup: sup = r
    P_("  D=%-2d: W<0 on %4.1f%% of the rectangle ; inf W/2P = %.3f at (a,sigma)=%s ; sup W/2P = %.3f" % (D, 100.0 * neg / tot, inf, arg, sup))

P_("\n== (c) per-line contributions to W at sigma = 0.15 for D >= 4: |Phi(rho)| at first zero and phase (zero off unitary line by b = Re rho - D/4)")
for D in (1, 2, 4, 8, 16):
    M = Mix(D)
    P_("  D=%d unitary line Re w = %.2f" % (D, D / 4.0))
    seen = set()
    for w, name in M.pos:
        key = (name, round(w.real, 3))
        if key in seen: continue
        seen.add(key)
        for a in (0.0, 0.3):
            v = M.Phi(w, a)
            P_("    line %-18s Re rho = %.2f (b = %+.2f) first rho = %.2f%+.2fi : Phi(rho; a=%.1f) = %.3e%+.3ei  |.| = %.3e  arg = %+.2f rad" % (
                name, w.real, w.real - D / 4.0, w.real, w.imag, a, v.real, v.imag, abs(v), cmath.phase(v) if abs(v) > 0 else 0.0))
