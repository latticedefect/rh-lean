"""A stand-in minorant in the KernelBlock/Poly representation, for testing certificate.py before the real data exists:
the construction of entries.py (NHEAD = 2000, pieces at w/|z0| <= 3/10, degree 30, prime Taylor degree 2*130), globals in
t = tau/70, pieces in eta = (tau - c)/w, coefficients rounded to 2^-256. Not a proved minorant.
Usage: sage -python compute/sage/kernel_block/test_minorant.py <out.json>"""
import sys, json
from fractions import Fraction as F
import mpmath as mp
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import entries as E
mp.mp.dps = 160
P = 256
def dy(x): return F(int(mp.floor(x * 2 ** P)), 2 ** P)
ts = E.make_pieces()
a_l2, a_l3 = mp.log(2), mp.log(3)
w2, w3 = a_l2 / mp.sqrt(2), a_l3 / mp.sqrt(3)
U = E.U
CU = mp.fsum((n + mp.mpf(1) / 4) / ((n + mp.mpf(1) / 4) ** 2 + U) for n in range(E.NHEAD))
th = E.tailhi_poly(mp.mpf(E.NHEAD) - mp.mpf(19) / 4, mp.mpf(U))
g = {0: CU}
for k, v in th.items(): g[k] = g.get(k, 0) - v
for wp, lp in ((w2, a_l2), (w3, a_l3)):
    for n in range(1, E.DPRIME + 1):
        g[2 * n] = g.get(2 * n, 0) - 2 * wp * (-1) ** n * lp ** (2 * n) / mp.factorial(2 * n)
    g[2 * E.DPRIME + 2] = g.get(2 * E.DPRIME + 2, 0) - 2 * wp * lp ** (2 * E.DPRIME + 2) / mp.factorial(2 * E.DPRIME + 2)
deg = max(g)
glob = [dy(g.get(r, 0) * mp.mpf(70) ** r) for r in range(deg + 1)]
pieces = []
for q in range(len(ts) - 1):
    t0, t1 = ts[q], ts[q + 1]
    c, w = (t0 + t1) / 2, (t1 - t0) / 2
    cm, wm = E.mpq(c), E.mpq(w)
    coef = [mp.mpf(0)] * E.MDEG
    rem = mp.mpf(0)
    for n in range(E.NHEAD):
        b = n + mp.mpf(1) / 4
        z = mp.mpc(cm, -2 * b); zi = 1 / z; pw = zi
        for m in range(E.MDEG):
            coef[m] += 2 * (-1) ** m * pw.imag; pw *= zi
        rem += wm ** E.MDEG / (b * abs(z) ** E.MDEG)
    cs = [dy(coef[m] * wm ** m + (rem if m == 0 else 0)) for m in range(E.MDEG)]
    pieces.append(dict(t0=str(t0), t1=str(t1), c=str(c), w=str(w), coeffs=[str(x) for x in cs]))
json.dump(dict(glob=[str(x) for x in glob], pieces=pieces), open(sys.argv[1], "w"))
print("glob length", len(glob), "pieces", len(pieces))
