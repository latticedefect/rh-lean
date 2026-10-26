# sl_num.py p : g(u) from the lattice split (direct sum over beta != 0 and Poisson over the CM plane) against the measured edge
import sys, json, math, cmath
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")
import fl_common as fc
p = int(sys.argv[1])
J = json.load(open("sl_%d.json" % p))
lam = 2 * math.pi / math.sqrt(p); X = 2 * math.pi * math.sqrt(p) / 108
def M(a): return np.array([[float(Fr(x)) for x in r] for r in a])
def enum(G, bound, R=60):
    out = []
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            v = np.array([x, y]); q = v @ G @ v
            if q <= bound: out.append((x, y, q))
    return out
z3 = cmath.exp(2j * math.pi / 3)
def g_direct(u):
    """sum over pairs, beta != 0, alpha in coset (no Poisson): the raw lattice sum minus nothing"""
    tot = 0
    for P in J["pairs"]:
        Gp, Gm, r = M(P["Gplus"]), M(P["Gminus"]), M(P["r"])
        w = z3 ** ((P["ib"] - P["ia"]) % 3)
        bmax = 60.0 / (lam * u)
        for (x3, x4, qb) in enum(Gm, bmax, 40):
            if (x3, x4) == (0, 0): continue
            c = np.array([x3, x4]) @ r
            s = 0
            for x1 in range(-40, 41):
                for x2 in range(-40, 41):
                    v = np.array([x1, x2]) + c
                    s += math.exp(-lam * u * (v @ Gp @ v))
            tot += w * math.exp(-lam * u * qb) * s
    return tot
def g_shell(u):
    tot = 0
    for P in J["pairs"]:
        Gp, Gm, r = M(P["Gplus"]), M(P["Gminus"]), M(P["r"])
        w = z3 ** ((P["ib"] - P["ia"]) % 3)
        Gi = 27 * np.linalg.inv(Gp)
        pref = math.sqrt(p / 108) / u
        for (x3, x4, qb) in enum(Gm, 60.0 / (lam * u), 40):
            if (x3, x4) == (0, 0): continue
            c = np.array([x3, x4]) @ r
            j = qb * 108 / p
            s = 0
            for (y1, y2, m) in enum(Gi, 60.0 * u / X, 30):
                s += cmath.exp(2j * math.pi * (y1 * c[0] + y2 * c[1])) * math.exp(-X * m / u)
            tot += w * pref * math.exp(-X * j * u) * s
    return tot
d = fc.load(p)
for u in [float(x) for x in (sys.argv[2].split(",") if len(sys.argv) > 2 else ["0.5","0.8","1.0","1.25","2.0"])]:
    gm = fc.g_edge(d, np.array([u]))[0].real
    gd = g_direct(u); gs = g_shell(u)
    print("p=%d u=%.2f measured g = %.10e  direct lattice = %.10e%+.1ei  shell sum = %.10e%+.1ei  rel %.1e %.1e" %
          (p, u, gm, gd.real, gd.imag, gs.real, gs.imag, abs(gd - gm) / abs(gm), abs(gs - gm) / abs(gm)))
