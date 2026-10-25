load('sens.sage')
# (1) best case inside OpenAI's architecture: long-dual penalty removed, golden counts, OpenAI supply 7/37
phi = (1+sqrt(5.0))/2
def theta_best(AL, CM, C, drop=True, supply=QQ(7)/37):
    rc = make_count(QQ(AL), QQ(CM), QQ(C))
    def build(points):
        p = MixedIntegerLinearProgram(maximization=False, solver='ppl'); x = p.new_variable(real=True)
        th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']; b = ly - lx; h = 1 + ell - lx; M = lx + ly
        base = QQ(5)/6 - ell/6 + M/12
        brs = [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3] + ([] if drop else [M+ell-1])
        for br in brs: p.add_constraint(th >= base + br/2)
        p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
        p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(supply*h <= ell)
        p.add_constraint(h*(QQ(17)/50 - QQ(1)/6) <= ly/2)
        for q in [0, QQ(1)/100]:
            c = Ehigh_coeffs(QQ(1)/50, q, 1); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
        for (de, y) in points:
            q = (QQ(1)/2 - y)*de; c = Ehigh_coeffs(de, q, rc(de, y)); p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
        p.set_objective(th); p.solve(); return p.get_values(x)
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
AL = QQ(int(round(phi/2*10**12)))/10**12; CM = QQ(int(round(1/phi*10**12)))/10**12
print('(1a) long-dual wall removed, OpenAI counts:        theta* = %.6f' % theta_best(5/6, 1/2, 2/9))
print('(1b) long-dual wall removed, golden counts:        theta* = %.6f' % theta_best(AL, CM, 2/9))
# (2) architecture: low-side wall vs theta gain z0 (corrected penalties), low side only
for z0 in [QQ(1)/6, QQ(1)/4, QQ(1)/3, QQ(1)/2, QQ(2)/3]:
    p = MixedIntegerLinearProgram(maximization=False, solver='ppl'); x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']; b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = 1 - z0*h + b/12
    for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]:
        p.add_constraint(th >= base + br/2)
    p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
    p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(ell >= 0)
    p.set_objective(th); v = p.solve()
    print('(2) theta gain z0 = %-4s  low-side wall = %s = %.4f' % (z0, v, RDF(v)))
