#!/usr/bin/python3
"""step1: verify the lattice data used by the ladder: r_D (brute force / modular formulas), Z_D closed forms vs Dirichlet series,
 L(chi4) values, chi4 zeros, log-derivative coefficients vs numerical derivative."""
import sys, math, cmath
sys.path.insert(0, ".")
from fold_lib import *
out = open("step1_output.txt", "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()

P("== 1. r_D(m): formula tables vs brute force")
for D, M in [(1, 40), (2, 40), (4, 30), (8, 6)]:
    b = brute_r(D, M); f = r_table(D, M)
    ok = all(b[m] == f[m] for m in range(M + 1))
    P("  D=%d  m<=%d  match = %s   first values: %s" % (D, M, ok, f[:9]))
f16 = r_table(16, 8)
P("  D=16 (E8+E8): r(2),r(4) = %d,%d  (E8+E8 count of norm 2 = 2*240 = 480 ; norm 4 = 2*2160 + 240^2 = %d)" % (f16[2], f16[4], 2 * 2160 + 240 * 240))

P("\n== 2. Z_D closed form vs Dirichlet series (w real, large)")
for D, w in [(1, 2.0), (2, 3.0), (4, 4.5), (8, 7.0), (16, 12.0)]:
    zc = Z_closed(D, complex(w)).real; zd = Z_dirichlet(D, w, 6000)
    P("  D=%-2d w=%-5g  closed = %.12g   series(m<=6000) = %.12g   rel diff = %.2e" % (D, w, zc, zd, abs(zc - zd) / abs(zc)))
P("  L(1,chi4) = %.12f (pi/4 = %.12f) ; L(2,chi4) = %.12f (Catalan 0.915965594177)" % (L4(1.0000001 + 0j).real, PI / 4, L4(2 + 0j).real))

P("\n== 3. zeros of L(s,chi4) on Re s = 1/2 (Hardy function)")
zc = load_chi4_zeros(110.0)
P("  count below 110: %d ; first ten: %s" % (len(zc), ", ".join("%.4f" % g for g in zc[:10])))
P("  known: 6.0209, 10.2437, 12.9881, 16.3426, 18.2917, 21.4507")
P("  |L(1/2+i g)| at the first five: %s" % ", ".join("%.1e" % abs(L4(0.5 + 1j * g)) for g in zc[:5]))
Nt = lambda T: T / PI * math.log(4 * T / (2 * PI * math.e)) - 0.25 + 0.0  # rough Riemann-von Mangoldt for conductor 4, odd chi
P("  rough N(110) estimate %.1f vs counted %d" % (Nt(110.0), len(zc)))

P("\n== 4. log-derivative Dirichlet coefficients: Z'/Z(w) at w real vs a0 + sum a(x) x^-w (finite difference of log Z_closed)")
for D, w in [(1, 1.5), (2, 2.5), (4, 3.5), (8, 6.0), (16, 11.0)]:
    h = 1e-5
    num = (math.log(abs(Z_closed(D, complex(w + h)))) - math.log(abs(Z_closed(D, complex(w - h))))) / (2 * h)
    a0, co = logder_coeffs(D, 4000)
    ser = a0 + sum(a * x ** (-w) for x, a in co)
    P("  D=%-2d w=%-4g  numerical (log Z)' = %.10f   a0 + sum a(x) x^-w = %.10f   diff = %.2e" % (D, w, num, ser, abs(num - ser)))
