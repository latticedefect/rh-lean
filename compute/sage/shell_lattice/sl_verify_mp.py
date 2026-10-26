# sl_verify_mp.py : mpmath check at p = 5003 (dps 40): (i) edge theta from the cached rows vs the lattice shell sum;
# (ii) E(1+it) = sum_{j,m} 2 c_jm (m/j)^{it/2} K_{it}(2X sqrt(jm)) vs the front_law receipt's edge-Mellin E (tables.md T2); (iii) the odd channel
import sys, json, math
import numpy as np, mpmath as mp
sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")
import fl_common as fc
mp.mp.dps = 40
p = 5003
J = json.load(open("sl_%d.json" % p)); rows = J["coef_over_sqrt_p108"]
d = fc.load(p)
X = 2 * mp.pi * mp.sqrt(p) / 108; sq = mp.sqrt(mp.mpf(p) / 108); lam = 2 * mp.pi / mp.sqrt(p)
C = [(r["j"], r["m"], mp.mpf(r["re"]) * sq) for r in J["coef_over_sqrt_p108"]]
def g_rows(u):   # S side (u >= 1): sum_{n >= n0} (S - 6a)(n) e^{-lam n u};  u < 1: D side
    u = mp.mpf(u)
    if u >= 1:
        cd = d["S"] - 6 * d["aeta"]
        return mp.fsum(mp.mpf(int(round(cd[n]))) * mp.exp(-lam * n * u) for n in range(d["n0"], d["NMAX"]) if cd[n] != 0 and lam * n * u < 200)
    y = 1 / u; Nr = mp.mpf(p) / 108
    tD = mp.fsum(mp.mpf(int(round(d["D"][n]))) * mp.exp(-lam * n * y) for n in range(1, d["NMAX"]) if d["D"][n] != 0 and lam * n * y < 200)
    tA = mp.fsum(mp.mpf(int(round(d["aeta"][m]))) * mp.exp(-lam * m * Nr * y) for m in range(1, len(d["aeta"])) if d["aeta"][m] != 0 and lam * m * Nr * y < 200)
    return u ** -2 * tD - 6 * mp.sqrt(Nr) * u ** -1 * tA
def g_lat(u):
    u = mp.mpf(u); return mp.fsum(c * mp.exp(-X * (j * u + m / u)) for j, m, c in C) / u
print("p = 5003, mpmath dps 40; coefficients are the exact cyclotomic c_jm evaluated in double (16 digits)")
for u in ["0.5", "0.7", "1", "1.4", "2"]:
    a, b = g_rows(u), g_lat(u)
    print("  u = %-4s  g(rows) = %s  g(lattice) = %s  rel %.1e" % (u, mp.nstr(a, 18), mp.nstr(b, 18), float(abs(a - b) / abs(a))))
T2 = {0.5: -2.4408e-03 - 8.17e-07j, 4.0: -9.7208e-04 - 5.54e-07j, 9.0: -1.4338e-05 + 1.07e-08j, 15.0: 3.0459e-10 + 1.63e-09j,
      22.0: 2.4035e-14 + 5.46e-14j, 30.0: -9.4287e-20 + 4.46e-19j}
print("E(1+it) from the lattice Bessel series vs front_law T2 (edge Mellin, 5 digits printed there):")
out = {}
for t, e in T2.items():
    s = mp.mpc(0)
    for j, m, c in C:
        x = 2 * X * mp.sqrt(j * m)
        if x > 400: continue
        s += 2 * c * mp.power(mp.mpf(m) / j, 0.5j * t) * mp.besselk(1j * t, x)
    out[t] = (complex(s), e)
    print("  t = %4.1f  lattice %s   T2 %s   rel(Re) %.1e  rel(Im) %.1e" % (t, mp.nstr(s, 10), e, abs(float(s.real) - e.real) / abs(e.real), abs(float(s.imag) - e.imag) / abs(e.imag)))
# odd part only from (j,m) != (m,j) pairs, nodes check at t = pi k / log 2 for the two-shell truncation
json.dump({str(k): [str(v[0]), str(v[1])] for k, v in out.items()}, open("verify_mp_5003.json", "w"), indent=1)
print("E against the front_law main_5003.json full-precision values (E_edge = edge Mellin, E_lean_mp = the Lean three-piece form in mpmath):")
M = json.load(open("/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law/main_5003.json"))
for row in M["P1"]:
    t = row["t"]; s = mp.mpc(0)
    for j, m, c in C:
        x = 2 * X * mp.sqrt(j * m)
        if x > 400: continue
        s += 2 * c * mp.power(mp.mpf(m) / j, 0.5j * t) * mp.besselk(1j * t, x)
    el = complex(*row["E_lean_mp"]); ee = complex(*row["E_edge"])
    print("  t = %4.1f  lattice Bessel series %s  |rel diff| to E_lean_mp %.1e, to E_edge %.1e" % (t, mp.nstr(s, 14), abs(complex(s) - el) / abs(el), abs(complex(s) - ee) / abs(ee)))
