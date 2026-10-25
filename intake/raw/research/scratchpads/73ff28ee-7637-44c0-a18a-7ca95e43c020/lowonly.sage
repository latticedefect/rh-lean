p = MixedIntegerLinearProgram(maximization=False, solver='ppl')
x = p.new_variable(real=True)
th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
b = ly-lx; M = lx+ly
base = QQ(5)/6 - ell/6 + M/12
for br in [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]:
    p.add_constraint(th >= base + br/2)
p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly-ell); p.add_constraint(M >= 2*ell)
p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(ell >= 0)
p.set_objective(th); print('low-side-only wall (general row norm):', p.solve(), {k: v for k, v in p.get_values(x).items()})
