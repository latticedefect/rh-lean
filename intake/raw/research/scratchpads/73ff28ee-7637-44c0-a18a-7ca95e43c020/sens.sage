load('full_lp.sage')
import itertools
def make_count(AL, CM, C):
    def rc(de, y):
        if de > AL: return 1 - de
        inv = 1 - CM + 2*CM*y; pl = 2 - 2*C + 4*C*y
        den = inv + pl; w = inv*pl; bal = (AL - de)*den + de*w
        return 1 - de + (AL - de)*de*w/(2*bal)
    return rc
def cap_of(CM, C):
    rmin = min(((2 - 4*C*x)*t + 2*x*(C - CM))/((1 - 2*CM*x) + (2 - 4*C*x)) for t in [1, 3/2] for x in [i/100 for i in range(51)])
    return CM*(1 - rmin)
def theta(AL, CM, C):
    rc = make_count(QQ(AL), QQ(CM), QQ(C)); cap = QQ(round(float(cap_of(AL and CM, C))*10**9)+1)/10**9
    def build(points):
        p = MixedIntegerLinearProgram(maximization=False, solver='ppl')
        x = p.new_variable(real=True)
        th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
        b = ly - lx; h = 1 + ell - lx; M = lx + ly
        base = QQ(5)/6 - ell/6 + M/12
        for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]:
            p.add_constraint(th >= base + br/2)
        p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
        p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(cap*h <= ell)
        p.add_constraint(h*(QQ(17)/50 - QQ(1)/6) <= ly/2)
        for q in [0, QQ(1)/100]:
            c = Ehigh_coeffs(QQ(1)/50, q, 1); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
        for (de, y) in points:
            q = (QQ(1)/2 - y)*de; c = Ehigh_coeffs(de, q, rc(de, y))
            p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
        p.set_objective(th); p.solve(); v = p.get_values(x); return v
    pts = [(QQ(1)/50 + (QQ(5)/6 - QQ(1)/50)*i/30, QQ(j)/4) for i in range(31) for j in range(3)]
    for it in range(50):
        v = build(pts); lx, ly, ell, th = RDF(v['lx']), RDF(v['ly']), RDF(v['ell']), RDF(v['th'])
        best = (-1e9, None)
        for i in range(601):
            de = 1/50 + (5/6 - 1/50)*i/600
            for j in range(51):
                y = 0.5*j/50; q = (0.5 - y)*de
                c = Ehigh_coeffs(RDF(de), RDF(q), rc(RDF(de), RDF(y))); val = c[0] + c[1]*lx + c[2]*ly + c[3]*ell
                if val > best[0]: best = (val, (QQ(int(round(de*10**9)))/10**9, QQ(j)/100))
        if best[0] - th < 1e-10: break
        pts.append(best[1])
    return th
base = theta(5/6, 1/2, 2/9)
print('OpenAI inputs (alpha 5/6, c_M 1/2, c 2/9): theta* = %.6f' % base)
for name, args in [('alpha 5/6 -> 4/5', (4/5, 1/2, 2/9)), ('alpha 5/6 -> 3/4', (3/4, 1/2, 2/9)),
                   ('c_M 1/2 -> 0.55', (5/6, 0.55, 2/9)), ('c 2/9 -> 1/4', (5/6, 1/2, 1/4)), ('c 2/9 -> 1/3', (5/6, 1/2, 1/3))]:
    t = theta(*args); print('%-18s theta* = %.6f   change %+.2e' % (name, t, t - base))
