# Generates the rational enclosures (and Lean text) for the small-range point evaluations in LogConcave.lean.
# Exact rational arithmetic (fractions); pure /usr/bin/python3.  The Lean side re-checks every number with norm_num.
from fractions import Fraction as F
from math import factorial, floor, ceil
import sys

PILO = F("3.141592"); PIHI = F("3.141593")
CS = {0: [F(-3), F(2)], 1: [F(-15, 2), F(15), F(-4)], 2: [F(-75, 4), F(165, 2), F(-56), F(8)],
      4: [F(-1875, 16), F(15465, 8), F(-4256), F(2588), F(-528), F(32)]}

def taylor(x, n): return sum(x**i / factorial(i) for i in range(n))
def taylor_hi(x, n): return taylor(x, n) + x**n * (n + 1) / (factorial(n) * n)
def dn(x, d): return F(floor(x * 10**d), 10**d)
def up(x, d): return F(ceil(x * 10**d), 10**d)
def pl(c, y):
    r = F(0)
    for a in reversed(c): r = a + y * r
    return r
def absl(c): return [abs(a) for a in c]
def plD(c, y):
    # derivative of Horner form, same recursion as Lean plD
    if not c: return F(0)
    return pl(c[1:], y) + y * plD(c[1:], y)
def sUp(c, ylo, yhi, Xlo, Xhi):
    Pu = pl(c, 4*ylo) + (4*yhi - 4*ylo) * plD(absl(c), 4*yhi)
    return (pl(c, ylo) + (yhi-ylo)*plD(absl(c), yhi)) + 4*max(Pu*Xlo**3, Pu*Xhi**3) + 18*pl(absl(c), 9*yhi)*Xhi**8
def sLo(c, ylo, yhi, Xlo, Xhi):
    Pl = pl(c, 4*ylo) - (4*yhi - 4*ylo) * plD(absl(c), 4*yhi)
    return (pl(c, ylo) - (yhi-ylo)*plD(absl(c), yhi)) + 4*min(Pl*Xlo**3, Pl*Xhi**3) - 18*pl(absl(c), 9*yhi)*Xhi**8
def cbeta(a): return [-F(75,4)*a + F(15,2), F(165,2)*a - 15, -56*a + 4, 8*a]

NE = 10; NU = 14; D = 12
def atoms(a):
    a = F(a)
    if a == 0:
        Elo = Ehi = F(1); Flo = Fhi = F(1)
    else:
        Elo = dn(taylor(2*a, NE), D); Ehi = up(taylor_hi(2*a, NE), D)
        Flo = dn(taylor(5*a/2, NE), D); Fhi = up(taylor_hi(5*a/2, NE), D)
    ylo = dn(PILO*Elo, 10); yhi = up(PIHI*Ehi, 10)
    Ulo = dn(taylor(ylo/8, NU), D); Uhi = up(taylor_hi(yhi/8, NU), D)
    Xlo = dn(1/Uhi**8, 16); Xhi = up(1/Ulo**8, 16)
    Klo = dn(PILO*Flo*Xlo, 14); Khi = up(PIHI*Fhi*Xhi, 14)
    return dict(a=a, Elo=Elo, Ehi=Ehi, Flo=Flo, Fhi=Fhi, ylo=ylo, yhi=yhi, Ulo=Ulo, Uhi=Uhi, Xlo=Xlo, Xhi=Xhi, Klo=Klo, Khi=Khi)

def dec(x):
    # exact decimal literal for a Fraction with power-of-10 denominator
    x = F(x)
    if x.denominator == 1: return str(x.numerator)
    den = x.denominator; k = 0
    while den % 10 == 0 and den > 1: den //= 10; k += 1
    if den != 1: return "(%d / %d : ℝ)" % (x.numerator, x.denominator)
    s = str(abs(x.numerator)).rjust(k+1, '0')
    r = s[:-k] + "." + s[-k:]
    return ("-" if x < 0 else "") + r

if __name__ == "__main__":
    grid = [F(0), F(17, 200), F(1, 10), F(3, 25), F(7, 50), F(4, 25)]
    R = {}
    for a in grid:
        A = atoms(a); R[a] = A
        A['s0'] = up(sUp(CS[0], A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        A['s1'] = up(sUp(CS[1], A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        A['s4'] = up(sUp(CS[4], A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        A['s4lo'] = dn(sLo(CS[4], A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        A['s2'] = up(sUp(CS[2], A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        if a > 0:
            A['sb'] = up(sUp(cbeta(a), A['ylo'], A['yhi'], A['Xlo'], A['Xhi']), D)
        print(float(a), {k: float(v) for k, v in A.items()})
    # interval checks
    a0 = F(0); A = R[a0]
    A0 = A['Khi']*A['s0']; A4 = A['Khi']*A['s4']
    for i in range(len(grid)-1):
        a, b = grid[i], grid[i+1]
        al = R[b]['Klo']*R[b]['s1']/b
        if i == 0: lhs = A0*(A4/3)
        else: lhs = R[a]['Khi']*R[a]['s0'] * (R[a]['Khi']*R[a]['sb']/a**3)
        print("interval", float(a), float(b), float(lhs), float(al**2), float(lhs/al**2))
    u = F(4, 25)
    print("S4(u1) lower", float(R[u]['Klo']*R[u]['s4lo']), "S2(u1) upper", float(R[u]['Klo']*R[u]['s2']))
