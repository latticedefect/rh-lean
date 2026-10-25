# Born-square test: the collective moment is |Λ_b(½+y+ix)|². Does the square vanish at a zero ON the line (y = 0)?
exec(open('check3.py').read().split('for (x, y) in')[0])
Xi = lambda x: mp.re(Lam(mp.mpf(1)/2 + 1j*x))
g = mp.findroot(Xi, 8.04)           # first zero of L(s, χ₋₃) on the line (ζ's first is 14.1347)
print("first zero of L(η₀) on the line: x =", mp.nstr(g, 12), " Λ =", mp.nstr(Lam(mp.mpf(1)/2 + 1j*g), 5), flush=True)
for (x, y) in [(g, 0), (g, mp.mpf('0.2'))]:
    lhs = moment(x, y)
    rhs = Lam(mp.mpf(1)/2 - y + 1j*x)*Lam(mp.mpf(1)/2 + y + 1j*x)
    print("x=%s y=%s  moment = %s   |Λ(½+y+ix)|² = %s" % (mp.nstr(x,10), mp.nstr(y,3), mp.nstr(mp.re(lhs),6), mp.nstr(mp.re(rhs),6)), flush=True)
