load('full_lp.sage')
# Option C: lx = 17/48, ell = 1/6 fixed; free ly and th.
def thetaC(ly):
    lx, ell = QQ(17)/48, QQ(1)/6
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = QQ(5)/6 - ell/6 + M/12
    low = max(base + br/2 for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3])
    sol = {'lx': lx, 'ly': ly, 'ell': ell, 'th': 0}
    hi = Fmax(sol, 1200, 60)[0]
    fl = max(sum(c*v for c, v in zip(Ehigh_coeffs(QQ(1)/50, q, 1), [1, lx, ly, ell])) for q in [0, QQ(1)/100])
    ok = (11*b/6 <= ly - ell) and (7*h <= 37*ell) and (h*(QQ(17)/50-QQ(1)/6) <= ly/2) and b >= 0
    return RDF(low), RDF(hi), RDF(fl), ok
for w in [0, 5, 10, 12, 14, 16, 20, 30]:
    ly = QQ(23)/48 - QQ(w)/100000
    lo, hi, fl, ok = thetaC(ly)
    print('w=%3d e-5  ly=%.7f  low %.8f  high %.8f  floor %.6f  ok %s  theta=%.8f gain %.2e' % (w, RDF(ly), lo, hi, fl, ok, max(lo,hi,fl), 7/8-max(lo,hi,fl)))
