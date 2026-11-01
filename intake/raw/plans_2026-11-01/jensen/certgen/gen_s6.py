# Shifted-polynomial certificate that S 6 <= 0 on [0, 4/25] (y = pi e^{2t} in [3.14, 4.33]).  Exact rationals.
from fractions import Fraction as F
from math import comb, factorial, floor, ceil
from gen_points import pl, absl, taylor, taylor_hi, dn, up, dec
C6 = [F(-46875, 64), F(1305165, 32), F(-445627, 2), F(644791, 2), F(-173580), F(39640), F(-3840), F(128)]
def shift(c, y0):
    out = [F(0)] * len(c)
    for i, a in enumerate(c):
        for j in range(i + 1): out[j] += a * comb(i, j) * y0 ** (i - j)
    return out
def plUp(c, w):
    if not c: return F(0)
    return c[0] + max(F(0), w * plUp(c[1:], w))
CUTS = [F("3.14"), F("3.6"), F("4.0"), F("4.33")]
NU = 14
def data():
    out = []
    for yl, yr in zip(CUTS, CUTS[1:]):
        s1 = shift(C6, yl); s2 = shift(C6, 4 * yl)
        Ulo = dn(taylor(yl / 8, NU), 12); Uhi = up(taylor_hi(yr / 8, NU), 12)
        Xlo = dn(1 / Uhi ** 8, 16); Xhi = up(1 / Ulo ** 8, 16)
        u1 = plUp(s1, yr - yl); u2 = plUp(s2, 4 * yr - 4 * yl)
        tail = 18 * pl(absl(C6), 9 * yr) * Xhi ** 8
        tot = u1 + 4 * max(u2 * Xlo ** 3, u2 * Xhi ** 3) + tail
        out.append(dict(yl=yl, yr=yr, s1=s1, s2=s2, Ulo=Ulo, Uhi=Uhi, Xlo=Xlo, Xhi=Xhi, u1=u1, u2=u2, tail=tail, tot=tot))
    return out
if __name__ == "__main__":
    for d in data():
        print(float(d['yl']), float(d['yr']), float(d['u1']), float(d['u2']), float(d['tail']), float(d['tot']))
