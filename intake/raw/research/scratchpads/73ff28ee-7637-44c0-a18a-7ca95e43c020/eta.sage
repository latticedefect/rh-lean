load('full_lp.sage')
def buildE(points, eta, drop=False):
    p = MixedIntegerLinearProgram(maximization=False, solver='ppl')
    x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = QQ(5)/6 - ell/6 + M/12
    brs = [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]
    if not drop: brs.append((M+ell-1) - eta*(2*M+ell-1))
    for br in brs: p.add_constraint(th >= base + br/2)
    p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
    p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(ell >= 0)
    p.add_constraint(7*h <= 37*ell); p.add_constraint(h*(QQ(17)/50 - QQ(1)/6) <= ly/2)
    for q in [0, QQ(1)/100]:
        c = Ehigh_coeffs(QQ(1)/50, q, 1); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    for (de, y) in points:
        q = (QQ(1)/2 - y)*de; c = Ehigh_coeffs(de, q, Rstar(de, y))
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    p.set_objective(th); p.solve(); v = p.get_values(x)
    return {k: v[k] for k in ['th','lx','ly','ell']}
def solveE(eta, drop=False):
    pts = [(QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*i/30, QQ(j)/4) for i in range(31) for j in range(3)]
    for it in range(60):
        sol = buildE(pts, eta, drop)
        fm, (i, j, nde, ny) = Fmax(sol, 800, 50)
        if fm - RDF(sol['th']) < 1e-11: break
        pts.append((QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*QQ(i)/nde, QQ(j)/(2*ny)))
    return sol
for eta in [0, QQ(1)/100, QQ(1)/40, QQ(1)/20, QQ(1)/10, QQ(1)/5, QQ(3)/10, QQ(2)/5, QQ(1)/2]:
    s = solveE(eta); th, lx, ly, ell = [s[k] for k in ['th','lx','ly','ell']]
    print('eta=%-6s theta*=%.7f  gain vs 7/8 %.2e  lx %.4f ly %.4f l %.4f M+l %.4f h %.4f' % (eta, RDF(th), RDF(7/8-th), RDF(lx), RDF(ly), RDF(ell), RDF(lx+ly+ell), RDF(1+ell-lx)))
s = solveE(0, drop=True); print('no long-dual penalty at all: theta*=%.7f  M+l %.4f l %.4f' % (RDF(s['th']), RDF(s['lx']+s['ly']+s['ell']), RDF(s['ell'])))
