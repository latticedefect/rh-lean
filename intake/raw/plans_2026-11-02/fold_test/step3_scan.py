#!/usr/bin/python3
"""step3: D-scaling of the gap in the L-frame.  For each rung and each family offset nu = N - D/2 in {2,3,4,6}:
 term table at lam = 1, sign pattern of W over a lam-scan, and sup/inf of W/(2P), split into critical-zero part and 'extra' zeros
 (D=4: the 4-factor zeros on Re w=1 ; D=16: the real zeros w=3,5)."""
import sys, math
sys.path.insert(0, ".")
from step2_Lframe import *
import step2_Lframe
out = open("step3_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()

LAMS = [math.exp(-0.5 + 1.7 * j / 119) for j in range(120)]
CRIT = {"zeta", "zeta(w-1)", "zeta(w-3)", "zeta(w-7)", "L(chi4)", "zeta/2"}

summary = {}
for D in DIMS:
    P_("\n==== D = %d ====" % D)
    for noff in (2.0, 3.0, 4.0, 6.0):
        R = Rung(D, noff)
        # term table at lam = 1
        lam = 1.0
        pole = R.pole(lam); A = R.arch(lam); Pr = R.prime(lam); prp, prn = R.prime_split(lam)
        Wz = R.W_zero(lam); fam = R.W_zero_by_family(lam)
        P1 = R.P_F(lam); sF, sG = R.KP(lam)
        P_("  nu=%.1f N=%.1f lam=1: pole %.6f | A %.6f | Pr %.6f (+%.4f / %.4f) | A+Pr %.6f | K_P %.6f | W %.4e = %s | 2P %.6f | W/2P %.3e | pole+K_P-2P %.1e" % (
            noff, R.N, pole, A, Pr, prp, prn, A + Pr, sF if sG == 0 else sF + sG, Wz, ", ".join("%s %.3e" % (k, v) for k, v in sorted(fam.items())), 2 * P1, Wz / (2 * P1), pole + (sF + sG) - 2 * R.P_G(lam)))
        # lam scan
        ws = []; wc = []; rat = []
        for lam in LAMS:
            f = R.W_zero_by_family(lam)
            w_tot = sum(f.values()); w_crit = sum(v for k, v in f.items() if k in CRIT)
            twoP = 2 * R.P_F(lam)
            ws.append(w_tot); wc.append(w_crit); rat.append((w_tot / twoP, w_crit / twoP))
        sc = lambda a: sum(1 for i in range(len(a) - 1) if a[i] * a[i + 1] < 0)
        rt = [x[0] for x in rat]; rc = [x[1] for x in rat]
        P_("     lam-scan (120 pts, lam in [0.61, 3.3]): sign changes of W_total %d, of W_critical %d ; W/2P total in [%.2e, %.2e], critical part in [%.2e, %.2e]" % (
            sc(ws), sc(wc), min(rt), max(rt), min(rc), max(rc)))
        summary[(D, noff)] = (min(rt), max(rt), min(rc), max(rc), sc(ws), sc(wc))
P_("\n==== summary: W/(2P) range over lam in [0.61,3.3] (total / critical zeros only), sign changes in lam (total / critical) ====")
P_("   D   nu | W/2P min        max          | crit min        crit max     | sign changes")
for D in DIMS:
    for noff in (2.0, 3.0, 4.0, 6.0):
        a = summary[(D, noff)]
        P_("  %2d  %.1f | %12.3e %12.3e | %12.3e %12.3e | %d / %d" % (D, noff, a[0], a[1], a[2], a[3], a[4], a[5]))
