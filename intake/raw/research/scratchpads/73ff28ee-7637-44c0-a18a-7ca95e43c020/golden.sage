load('full_lp.sage')
phi = (1 + sqrt(RealField(200)(5)))/2
AL = (phi/2).simplest_rational() if False else QQ((phi/2).exact_rational()).round() if False else QQ(RealField(200)(phi/2).exact_rational())
AL = QQ(round(RealField(200)(phi/2)*10^18))/10^18
CM = QQ(round(RealField(200)(1/phi)*10^18))/10^18
C = QQ(2)/9
def rowCountG(de, y):
    if de > AL: return 1 - de
    inv = 1 - CM + 2*CM*y; pl = 2 - 2*C + 4*C*y
    den = inv + pl; w = inv*pl; bal = (AL - de)*den + de*w
    return 1 - de + (AL - de)*de*w/(2*bal)
Rstar = rowCountG          # replace OpenAI's count in full_lp's high constraints
# golden max inverse capacity: cM*(1 - min r*), r*(t,x) = (pl*t + 2x(c - cM))/den, x = 1/2 - y
rmin = min(RDF(((2 - 4*C*x)*t + 2*x*(C - CM))/((1 - 2*CM*x) + (2 - 4*C*x))) for t in [1, 1.25, 1.5] for x in [i/200 for i in range(101)])
cap = RDF(CM)*(1 - rmin)
print('golden: alpha=%.10f cM=%.10f  min r* = %.6f  max inverse capacity = %.6f  (OpenAI 7/37 = %.6f)' % (RDF(AL), RDF(CM), rmin, cap, 7/37))
_build = build
def buildG(points, variant, solver, extra=None, supply=None):
    p = MixedIntegerLinearProgram(maximization=False, solver=solver)
    x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = QQ(5)/6 - ell/6 + M/12
    for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]:
        p.add_constraint(th >= base + br/2)
    p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
    p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(ell >= 0)
    if supply is None: p.add_constraint(7*h <= 37*ell)
    else: p.add_constraint(supply*h <= ell)
    p.add_constraint(h*(QQ(17)/50 - QQ(1)/6) <= ly/2)
    for q in [0, QQ(1)/100]:
        c = Ehigh_coeffs(QQ(1)/50, q, 1); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    for (de, y) in points:
        q = (QQ(1)/2 - y)*de; c = Ehigh_coeffs(de, q, rowCountG(de, y))
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    p.set_objective(th); p.solve(); v = p.get_values(x)
    return {k: v[k] for k in ['th','lx','ly','ell']}
def FmaxG(sol, nde=1200, ny=100):
    lx, ly, ell = RDF(sol['lx']), RDF(sol['ly']), RDF(sol['ell']); best = (-1e9, None)
    grid = sorted(set([RDF(1/50) + (RDF(5/6)-RDF(1/50))*i/nde for i in range(nde+1)] + [RDF(AL), RDF(AL)-1e-9, RDF(AL)+1e-9]))
    for de in grid:
        for j in range(ny+1):
            y = 0.5*j/ny; q = (0.5-y)*de
            c = Ehigh_coeffs(de, q, rowCountG(de, y)); val = c[0] + c[1]*lx + c[2]*ly + c[3]*ell
            if val > best[0]: best = (val, (QQ(int(round(float(de)*10**12)))/10**12, QQ(j)/(2*ny)))
    return best
for label, sup in [('OpenAI supply 7h<=37l', None), ('golden supply cap*h<=l', QQ(round(cap*10^9)+1)/10^9)]:
    pts = [(QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*i/30, QQ(j)/4) for i in range(31) for j in range(3)] + [(AL, QQ(j)/4) for j in range(3)]
    for it in range(80):
        sol = buildG(pts, 'paper', 'ppl', supply=sup)
        fm, pt = FmaxG(sol, 600, 50)
        if fm - RDF(sol['th']) < 1e-11: break
        pts.append(pt)
    fm, pt = FmaxG(sol, 2400, 200)
    th, lx, ly, ell = [sol[k] for k in ['th','lx','ly','ell']]
    print('%s: theta* = %.8f (fine-grid check %+.1e)  lx %.5f ly %.5f l %.5f b %.5f h %.5f M+l %.5f  binding high pt (delta,y)=(%.4f,%.3f)' %
          (label, RDF(th), fm - RDF(th), RDF(lx), RDF(ly), RDF(ell), RDF(ly-lx), RDF(1+ell-lx), RDF(lx+ly+ell), RDF(pt[0]), RDF(pt[1])))
