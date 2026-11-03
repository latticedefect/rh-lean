#!/usr/bin/python3
"""step6: the quadratic (Q-) frame, literally as asked.  qhat radial profile q(u) of hhat, u = |xi|^2.
   P_D(q) = sum_{v in L_D} q(|v|^2)^2  (= sum |hhat(v)|^2 >= 0)       W_D(q) = sum_{rho in zeros(Lam_D)} |M_q(rho)|^2 ,  M_q(w) = int_0^inf q(u) u^{w-1} du
   (a) null vector: q0(u) = sin(pi u / s) u^2 e^{-beta u}  vanishes on every lattice norm (s = 1 for Z^D, 2 for E8, E8+E8):  P = 0 exactly, W > 0
   (b) controls q1 = same with a phase shift: P > 0
   (c) D = 8 magic function parts ga (+1), gb (-1), f8hat, f8 from ../magic_weil/profiles.json"""
import sys, math, cmath, json
sys.path.insert(0, ".")
from fold_lib import *
out = open("step6_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()
DIMS = [1, 2, 4, 8, 16]

def Mq_osc(w, k, beta, a, phase):
    """q(u) = u^k e^{-beta u} sin(a u + phase) = Im[ e^{i phase} u^k e^{-(beta - i a) u} ] ; Mellin = Gamma(w+k) (beta -+ i a)^{-(w+k)} (evaluated in log space)"""
    bm = complex(beta, -a); bp = complex(beta, a)
    lg = lgamma_c(w + k)
    t1 = cmath.exp(lg - (w + k) * cmath.log(bm) + 1j * phase)
    t2 = cmath.exp(lg - (w + k) * cmath.log(bp) - 1j * phase)
    return (t1 - t2) / (2j)

def q_osc(u, k, beta, a, phase):
    return u ** k * math.exp(-beta * u) * math.sin(a * u + phase)

def WQ(D, Mfun):
    tot = 0.0
    per = {}
    for w, name in zero_positions(D):
        v = abs(Mfun(w)) ** 2
        v = v if w.imag == 0 else 2 * v
        tot += v; per[name] = per.get(name, 0.0) + v
    return tot, per

P_("== (a,b) oscillatory family  q(u) = u^2 e^{-0.5 u} sin(a u + phase):  P_D(q) = sum_m r_D(m) q(m)^2  and  W_D(q) = sum_rho |M_q(rho)|^2")
P_("   D | s | a=pi/s phase=0 (null):   P_D            W_D        | phase=0.5:   P_D          W_D       | W/P (control) | zero sets")
for D in DIMS:
    s = 2.0 if D in (8, 16) else 1.0
    a = PI / s; k = 2; beta = 0.5
    r = r_table(D, 400) if D in (1, 8, 16) else r_table_fast(D, 400)
    P0 = sum(r[m] * q_osc(m, k, beta, a, 0.0) ** 2 for m in range(0, 401))
    P1 = sum(r[m] * q_osc(m, k, beta, a, 0.5) ** 2 for m in range(0, 401))
    W0, per0 = WQ(D, lambda w: Mq_osc(w, k, beta, a, 0.0))
    W1, per1 = WQ(D, lambda w: Mq_osc(w, k, beta, a, 0.5))
    P_("  %2d | %g | %14.3e %14.4e | %14.4e %14.4e | %.3e | %s" % (D, s, P0, W0, P1, W1, W1 / P1, ", ".join("%s %.2e" % (kk, v) for kk, v in sorted(per0.items()))))
P_("   (P0 is exactly 0 up to floating-point sin(pi m) ~ 1e-16 residue; W0 > 0 as a sum of squares at the actual zeros)")

# ---- generic non-null positive-definite check: how far apart are the two quadratic forms on a 6-member family?
P_("\n== Gram comparison on 6 dilates q_j(u) = u^2 e^{-0.5 u} sin(a_j u + 0.5), a_j = 0.55,0.8,1.1,1.5,2.0,2.7 (non-null): normalised Gram matrices, P-Gram vs W-Gram")
def gram_family(D):
    aj = [0.55, 0.8, 1.1, 1.5, 2.0, 2.7]; k = 2; beta = 0.5
    r = r_table(D, 400) if D in (1, 8, 16) else r_table_fast(D, 400)
    pos = zero_positions(D)
    Gp = [[0.0] * 6 for _ in range(6)]; Gw = [[0.0] * 6 for _ in range(6)]
    Ms = [[Mq_osc(w, k, beta, a, 0.5) for w, _ in pos] for a in aj]
    for i in range(6):
        for j in range(6):
            Gp[i][j] = sum(r[m] * q_osc(m, k, beta, aj[i], 0.5) * q_osc(m, k, beta, aj[j], 0.5) for m in range(0, 401))
            Gw[i][j] = sum((1 if w.imag == 0 else 2) * (Ms[i][z] * Ms[j][z].conjugate()).real for z, (w, _) in enumerate(pos))
    return Gp, Gw
for D in DIMS:
    Gp, Gw = gram_family(D)
    cp = [[Gp[i][j] / math.sqrt(Gp[i][i] * Gp[j][j]) for j in range(6)] for i in range(6)]
    cw = [[Gw[i][j] / math.sqrt(Gw[i][i] * Gw[j][j]) for j in range(6)] for i in range(6)]
    mx = max(abs(cp[i][j] - cw[i][j]) for i in range(6) for j in range(6))
    P_("  D=%-2d  diag P: %s" % (D, " ".join("%.2e" % Gp[i][i] for i in range(6))))
    P_("        diag W: %s" % " ".join("%.2e" % Gw[i][i] for i in range(6)))
    P_("        P/W   : %s   (spread %.1e..%.1e)" % (" ".join("%.2e" % (Gp[i][i] / Gw[i][i]) for i in range(6)), min(Gp[i][i] / Gw[i][i] for i in range(6)), max(Gp[i][i] / Gw[i][i] for i in range(6))))
    P_("        max |corr_P - corr_W| = %.3f  (0 would mean proportional forms on this span)   corr_P[0][1..2] = %.3f %.3f ; corr_W[0][1..2] = %.3f %.3f" % (mx, cp[0][1], cp[0][2], cw[0][1], cw[0][2]))

# ---- (c) magic function, D = 8
P_("\n== (c) D = 8, Viazovska magic function parts as q = hhat-profile (Lean normalisation of magic_weil/step1): P_8(q) = sum_n 240 sigma3(n) q(2n)^2 + q(0)^2")
Dm = json.load(open("magic_profiles.json")); H = Dm["h"]; K0 = Dm["KMIN"]; K1 = Dm["KMAX"]
ga = Dm["ga"]; gb = Dm["gb"]
prof = {"ga": ga, "gb": gb, "f8": [x + y for x, y in zip(ga, gb)], "f8hat": [x - y for x, y in zip(ga, gb)]}
def interp(G, u):
    if u <= 0: return G[0 - K0 - 0] if False else None
    x = math.log(u) / (2 * H); k = math.floor(x); fr = x - k
    i = k - K0
    if i < 1 or i + 2 > len(G) - 1: return 0.0
    ys = [G[i - 1], G[i], G[i + 1], G[i + 2]]
    ts = [-1, 0, 1, 2]
    s = 0.0
    for a in range(4):
        L = 1.0
        for b in range(4):
            if a != b: L *= (fr - ts[b]) / (ts[a] - ts[b])
        s += ys[a] * L
    return s
def Mgrid(G, w):
    s = 0j
    for i, y in enumerate(G):
        s += y * cmath.exp(2 * (K0 + i) * H * w)
    s *= 2 * H
    u0 = math.exp(2 * K0 * H)
    s += G[0] * cmath.exp(w * math.log(u0)) / w     # tail u < u0 : q(0) u0^w / w
    return s
q0 = {n: G[0 - K0 - 0 + (0 - 0)] if False else None for n, G in prof.items()}
r8 = r_table(8, 40)
zz = load_zeta_zeros()
P_("   q      q(0)          P_8(q)          W_8(q) line Re w=1/2   line Re w=7/2    (zeros gamma < 600; u <= 36.6 grid)")
for name in ("ga", "gb", "f8", "f8hat"):
    G = prof[name]
    q00 = G[0]   # u = e^{-18}: q(0) to ~1e-8 for these
    Pq = q00 ** 2 + sum(r8[m] * interp(G, m) ** 2 for m in range(2, 37, 2))
    W1 = sum(2 * abs(Mgrid(G, 0.5 + 1j * g)) ** 2 for g in zz if g < 600)
    W2 = sum(2 * abs(Mgrid(G, 3.5 + 1j * g)) ** 2 for g in zz if g < 600)
    P_("   %-6s %+.3e  %.4e   %.4e   %.4e" % (name, q00, Pq, W1, W2))
P_("   shell values |q(2n)| for n = 1..6 : " + "; ".join("%s: %s" % (nm, " ".join("%.1e" % abs(interp(prof[nm], 2.0 * n)) for n in range(1, 7))) for nm in ("ga", "gb", "f8hat")))
