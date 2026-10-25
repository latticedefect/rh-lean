load('full_lp.sage')
# rational certificate point near the optimum
lx, ly, ell = QQ(35488)/100000, QQ(47828)/100000, QQ(16684)/100000
th = QQ(87496)/100000
b = ly-lx; h = 1+ell-lx; M = lx+ly
ok = True
base = QQ(5)/6 - ell/6 + M/12
brs = [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]
print('low slacks', [th - base - br/2 for br in brs][:4], 'min', min(th - base - br/2 for br in brs))
checks = {'b>=0': b >= 0, 'Gram': 11*b/6 <= ly-ell, 'M>=2l': M >= 2*ell, 'ly>=l': ly >= ell, 'lx>=l': lx >= ell,
          'supply(strict)': 7*h < 37*ell, 'small rows(strict)': h*(QQ(17)/50-QQ(1)/6) < ly/2, 'h<4': h < 4}
for q in [0, QQ(1)/100]:
    c = Ehigh_coeffs(QQ(1)/50, q, 1)
    checks['floor q=%s' % q] = c[0] + c[1]*lx + c[2]*ly + c[3]*ell < th
print(checks, all(checks.values()), min(th - base - br/2 for br in brs) >= 0)
# high side on the whole box: N(de,y) = (th - F)*J > 0, Bernstein subdivision in exact QQ
P2.<D,Y> = QQ[]
J = (QQ(5)/6 - D)*(37 + 34*Y)/18 + D*(7 + 18*Y + 8*Y^2)/9
Pw_ = (7 + 18*Y + 8*Y^2)/9
a = (1 + D)/2; q = (QQ(1)/2 - Y)*D
# R* = 1/6 + (5/6-D)(1 + D Pw/(2J));  k = R* + D/2 - 1/6 ; F = a - a ly - (1-a) ell - (D/2-q) ell + h k
# multiply by 2J:
kJ2 = 2*J*(QQ(1)/6 + (QQ(5)/6 - D) + D/2 - QQ(1)/6) + (QQ(5)/6 - D)*D*Pw_
FJ2 = 2*J*(a - a*ly - (1-a)*ell - (D/2 - q)*ell) + h*kJ2
N = 2*J*th - FJ2
print('deg N', N.degree(D), N.degree(Y))
def bern_pos(poly, x0, x1, y0, y1, depth=0):
    # substitute D = x0 + (x1-x0) s, Y = y0 + (y1-y0) t, s,t in [0,1]
    S.<s,t> = QQ[]
    p = poly(x0 + (x1-x0)*s, y0 + (y1-y0)*t)
    n, m = p.degree(s), p.degree(t)
    # Bernstein coefficients b_ij = sum_{k<=i, l<=j} C(i,k)/C(n,k) * C(j,l)/C(m,l) a_kl
    mins = None
    coeffs = {(e[0], e[1]): c for e, c in p.dict().items()}
    for i in range(n+1):
        for j in range(m+1):
            bij = sum(binomial(i,k)/binomial(n,k)*binomial(j,l)/binomial(m,l)*coeffs.get((k,l),0)
                      for k in range(i+1) for l in range(j+1))
            mins = bij if mins is None else min(mins, bij)
    if mins > 0: return 1
    if depth > 14:
        raise ValueError('no certificate at %s' % ((x0,x1,y0,y1),))
    xm, ym = (x0+x1)/2, (y0+y1)/2
    return sum(bern_pos(poly, *bx, depth=depth+1) for bx in
               [(x0,xm,y0,ym),(xm,x1,y0,ym),(x0,xm,ym,y1),(xm,x1,ym,y1)])
nb = bern_pos(N, QQ(1)/50, QQ(5)/6, QQ(0), QQ(1)/2)
print('high side certified on [1/50,5/6]x[0,1/2] with', nb, 'Bernstein boxes')
# J > 0 on the box (needed to clear denominators)
print('J>0 boxes', bern_pos(J, QQ(0), QQ(5)/6, QQ(0), QQ(1)/2))
# numeric max of F - th for the record
sol = {'lx': lx, 'ly': ly, 'ell': ell, 'th': th}
print('max(F) - th (grid)', Fmax(sol, 800, 200)[0] - RDF(th))
