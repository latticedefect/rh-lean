load('full_lp.sage')
R100 = RealField(200)
var('dd yy')
# F(delta, y) = E(h)+th as a symbolic rational function, for given lengths
def F_sym(lx, ly, ell):
    q = (QQ(1)/2 - yy)*dd
    c = Ehigh_coeffs(dd, q, Rstar(dd, yy))
    return c[0] + c[1]*lx + c[2]*ly + c[3]*ell
def argmax_delta_y0(lx, ly, ell):
    f = F_sym(lx, ly, ell).subs(yy=0)
    num = (diff(f, dd)).numerator()
    P = PolynomialRing(QQ, 'D')(num.subs(dd=PolynomialRing(QQ,'D').gen()))
    rts = [r for r in P.real_roots() if 0.02 <= r <= 5/6] if False else [r for r in P.roots(RealIntervalField(200), multiplicities=False) if 0.02 < r.center() < 5/6]
    best = None
    for r in rts:
        v = f.subs(dd=r.center())
        if best is None or v > best[0]: best = (v, r.center())
    return best
pts = [(QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*i/40, QQ(j)/8) for i in range(41) for j in range(5)]
for it in range(30):
    sol = build(pts, 'paper', 'ppl')
    lx, ly, ell, th = sol['lx'], sol['ly'], sol['ell'], sol['th']
    v, dstar = argmax_delta_y0(lx, ly, ell)
    gap = R100(v) - R100(th)
    fm = Fmax(sol, 200, 100)
    print(it, 'th', R100(th).str(digits=16), 'delta*', R100(dstar).str(digits=12), 'gap@y0', gap.str(digits=5), 'grid', RDF(fm[0]-RDF(th)))
    if gap < 1e-25 and fm[0] - RDF(th) < 1e-12: break
    pts.append((QQ(R100(dstar).exact_rational()).limit_denominator(10^30) if hasattr(QQ(R100(dstar).exact_rational()), 'limit_denominator') else R100(dstar).exact_rational().round() , 0) if False else (R100(dstar).simplest_rational(), 0))
    if fm[0] - RDF(th) > 1e-12:
        i, j, nde, ny = fm[1]
        pts.append((QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*QQ(i)/nde, QQ(j)/(2*ny)))
print('FINAL th*', R100(th).str(digits=12), ' gain vs 7/8:', (R100(7/8)-R100(th)).str(digits=6))
print('lx', R100(lx).str(digits=10), 'ly', R100(ly).str(digits=10), 'ell', R100(ell).str(digits=10),
      'b', R100(ly-lx).str(digits=10), 'h', R100(1+ell-lx).str(digits=10), 'M+l', R100(lx+ly+ell).str(digits=10))
save((lx, ly, ell, th), 'opt.sobj')
