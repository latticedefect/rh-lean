load('full_lp.sage')
_build = build
def build(points, variant, solver, extra=None, fix=None):
    # same LP plus fixed ell
    p = MixedIntegerLinearProgram(maximization=False, solver=solver)
    x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
    p.add_constraint(ell == QQ(1)/6)
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = QQ(5)/6 - ell/6 + M/12
    # general row norm incl. d in [0, ell]: max_d (Exc/2 - d); Exc branch (1+3l'-2M')/4 = (1+3l-2M+d)/4 peaks at d=0 after -d
    for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]:
        p.add_constraint(th >= base + br/2)
    p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
    p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(7*h <= 37*ell)
    p.add_constraint(h*(QQ(17)/50 - QQ(1)/6) <= ly/2)
    for q in [0, QQ(1)/100]:
        c = Ehigh_coeffs(QQ(1)/50, q, 1); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    for (de, y) in points:
        q = (QQ(1)/2 - y)*de; c = Ehigh_coeffs(de, q, Rstar(de, y))
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    p.set_objective(th); p.solve(); v = p.get_values(x)
    return {k: v[k] for k in ['th','lx','ly','ell']}
sol, viol, pts = solve('paper', None)
for it in range(60):
    fm, (i, j, nde, ny) = Fmax(sol, 2000, 200)
    if fm - RDF(sol['th']) < 1e-13: break
    pts.append((QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*QQ(i)/nde, QQ(j)/(2*ny))); sol = build(pts, 'paper', 'ppl')
th, lx, ly, ell = [sol[k] for k in ['th','lx','ly','ell']]
print('ell=1/6: th*', RDF(th), 'gain', RDF(7/8 - th), 'lx', RDF(lx), 'ly', RDF(ly), 'M', RDF(lx+ly), 'b', RDF(ly-lx), 'h', RDF(1+ell-lx))
