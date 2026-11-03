#!/usr/bin/python3
"""
step1_magic_profiles.py : build and verify Viazovska's E8 magic function numerically.
 - radial profiles ga(u) = (pi i/8640) a'(u)  [Fourier +1],  gb(u) = -(i/(240 pi)) b'(u)  [Fourier -1],  u = |x|^2
 - f8 = ga + gb,  f8hat = ga - gb
 - checks: f8(0)=1, roots at u = 2n, double roots n>=2, f8 <= 0 for u >= 2, f8hat >= 0, imaginary parts, b'(0)=0
 - 8-dim radial Fourier transform (Hankel, order 3) numerically, eigen-relations F ga = ga, F gb = -gb
 - Mellin functional equation  M(s) = eps pi^{4-s} Gamma(s/2)/Gamma(4-s/2) M(8-s)
 - writes profiles.json: t-grid t_k = k*h, k=KMIN..KMAX, g(t) = e^{4t} f(e^t) pieces (ga, gb)
"""
import sys, math, cmath, json, time
sys.path.insert(0, ".")
from magic_core import *

T = Tee("step1_output.txt")
P = T.p
tab = MagicTables()

def fa(u):  # (ga, gb) real parts, plus imaginary parts for the check
    ga, gb = tab.parts(u)
    return ga, gb

P("== 1. normalisation and special values (u = |x|^2)")
ga0, gb0 = fa(0.0)
P("  ga(0) = %.15f%+.2ei   gb(0) = %.3e%+.2ei   f8(0) = ga+gb = %.15f" % (ga0.real, ga0.imag, gb0.real, gb0.imag, (ga0+gb0).real))
a0 = tab.a_prime(0.0); b0 = tab.b_prime(0.0)
P("  a'(0) = %.12f%+.2ei   (expected -8640 i/pi = %.12f i)    b'(0) = %.2e%+.2ei (expected 0)" % (a0.real, a0.imag, -8640/PI, b0.real, b0.imag))
P("  f8hat(0) = ga(0)-gb(0) = %.15f" % (ga0 - gb0).real)

P("\n== 2. roots and sign conditions")
P("  u=2n:   f8(u)            f8hat(u)           (expected 0; double zeros for n>=2)")
for n in range(1, 18):
    ga, gb = fa(2.0 * n)
    P("  u=%-3d  % .3e   % .3e" % (2 * n, (ga + gb).real, (ga - gb).real))
# sign scan
maxpos_f = -1e300; minfh = 1e300; imag_max = 0.0
u = 0.0
worst_f = None; worst_fh = None
N = 0
for k in range(0, 3601):
    u = 0.01 * k
    ga, gb = fa(u)
    f = (ga + gb).real; fh = (ga - gb).real
    imag_max = max(imag_max, abs(ga.imag), abs(gb.imag))
    if u >= 2.0 + 1e-9:
        # relative to local scale: ignore |f| below 1e-15 (roundoff at double roots)
        if f > 1e-15 and f > maxpos_f:
            maxpos_f = f; worst_f = u
    if fh < 1e-15 and fh < minfh and True:
        minfh = fh; worst_fh = u
    N += 1
P("  scanned u in [0,36] step 0.01 (%d points): max |Im(ga),Im(gb)| = %.2e" % (N, imag_max))
P("  f8(u) <= 0 for u >= 2 : largest positive value found (above 1e-15 roundoff) = %s" % (("%.3e at u=%.2f" % (maxpos_f, worst_f)) if worst_f is not None else "none"))
P("  f8hat(u) >= 0 for all u: most negative value found (below -1e-15) = %s" % (("%.3e at u=%.2f" % (minfh, worst_fh)) if worst_fh is not None else "none"))
cnt_f = sum(1 for k in range(200, 3601) if (fa(0.01*k)[0]+fa(0.01*k)[1]).real > 0)
P("  f8(u)>0 anywhere in u>=2 (strict, no tolerance): count = %d of %d grid points (expected: only roundoff near the double roots)" % (cnt_f, 3401))
# first sign: f8>0 on [0,2) 
pos_inside = all((sum(fa(0.01 * k)).real > 0) for k in range(0, 199))
P("  f8(u) > 0 on [0, 1.98] : %s" % pos_inside)

P("\n== 3. 8-dim radial Fourier transform (Hankel order 3):  Fhat(rho) = 2 pi rho^-3 int f(r) J_3(2 pi r rho) r^4 dr")
def J3(x, Nth=512):
    s = 0.0
    for k in range(Nth):
        th = 2 * PI * k / Nth
        s += math.cos(3 * th - x * math.sin(th))
    return s / Nth
rs = panel_nodes([0.08 * k for k in range(0, 76)], 14)       # r in [0, 6]
def hankel(fr, rho):
    return 2 * PI * rho ** -3 * sum(w * fr[i] * J3(2 * PI * r * rho) * r ** 4 for i, (r, w) in enumerate(rs))
fr_gauss = [math.exp(-PI * r * r) for r, w in rs]
fr_a = [tab.parts(r * r)[0].real for r, w in rs]
fr_b = [tab.parts(r * r)[1].real for r, w in rs]
P("  rho     gaussian: F/f   |   ga: F ga / ga    |   gb: F gb / gb   (expected 1, 1, -1)")
for rho in (0.3, 0.7, 1.0, 1.3, 1.7, 2.2):
    g_ = hankel(fr_gauss, rho) / math.exp(-PI * rho * rho)
    fa_ = fa(rho * rho)
    P("  %.2f   % .10f   |  % .10f  (ga=% .3e)   |  % .10f  (gb=% .3e)" % (rho, g_, hankel(fr_a, rho) / fa_[0].real, fa_[0].real, hankel(fr_b, rho) / fa_[1].real, fa_[1].real))

P("\n== 4. Mellin functional equation  M(s) = eps pi^{4-s} Gamma(s/2)/Gamma(4-s/2) M(8-s),  M(s) = int_0^inf f(r) r^{s-1} dr")
def mellin(fr, s):
    return sum(w * fr[i] * r ** (s - 1) for i, (r, w) in enumerate(rs))
def ratio(s):
    return cmath.exp((4 - s) * math.log(PI) + lgamma_c(s / 2) - lgamma_c(4 - s / 2))
P("  s                    |M_ga(s) / (R(s) M_ga(8-s))|,  eps=+1 expected     gb: eps=-1 expected")
for s in (4.5 + 0j, 3.5 + 0j, 4 + 3j, 4 + 20j, 2 + 3j, 6.5 - 4j, 4 + 50j):
    ra = mellin(fr_a, s) / (ratio(s) * mellin(fr_a, 8 - s))
    rb = mellin(fr_b, s) / (ratio(s) * mellin(fr_b, 8 - s))
    P("  %-20s %s     %s" % (s, ("% .8f%+.2ei" % (ra.real, ra.imag)), ("% .8f%+.2ei" % (rb.real, rb.imag))))

P("\n== 5. profile table  g(t)=e^{4t} f(e^t),  t_k = k h")
h = 0.0025                        # alias-free trapezoid sums to tau ~ pi/h = 1257 (h = 0.01 aliased the zeros above ~350)
KMIN, KMAX = -3600, 720           # t in [-9, 1.8]  (r in [1.2e-4, 6.05], u up to 36.8)
tg = []; GA = []; GB = []
t0 = time.time()
for k in range(KMIN, KMAX + 1):
    t = k * h
    u = math.exp(2 * t)
    ga, gb = fa(u)
    GA.append(ga.real); GB.append(gb.real)
P("  built %d points in %.1fs; f8(r=6) = %.2e ; tail check g(t=1.8) pieces: ga=%.2e gb=%.2e" % (len(GA), time.time() - t0, (GA[-1] + GB[-1]) , GA[-1], GB[-1]))
json.dump({"h": h, "KMIN": KMIN, "KMAX": KMAX, "ga": GA, "gb": GB}, open("profiles.json", "w"))
P("  wrote profiles.json")
