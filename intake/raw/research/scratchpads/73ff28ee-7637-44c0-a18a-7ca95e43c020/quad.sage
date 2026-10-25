z0 = QQ(1)/2
p = MixedIntegerLinearProgram(maximization=False, solver='ppl'); x = p.new_variable(real=True)
th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']; b = ly - lx; h = 1 + ell - lx; M = lx + ly
base = 1 - z0*h + b/12
cons = {}
for nm, br in [('zero',0), ('rownorm',(1+3*ell-2*M)/4), ('r3',(3+5*ell-6*M)/12), ('longdual',M+ell-1), ('r5',ell - M/2), ('r6',(3*ell-1)/2), ('r7',(M+4*ell-2)/3)]:
    cons[nm] = p.add_constraint(th >= base + br/2)
p.add_constraint(b >= 0); p.add_constraint(11*b/6 <= ly - ell); p.add_constraint(M >= 2*ell)
p.add_constraint(ly >= ell); p.add_constraint(lx >= ell); p.add_constraint(ell >= 0)
p.set_objective(th); v = p.solve(); s = p.get_values(x)
print('theta', v, 'lx', s['lx'], 'ly', s['ly'], 'ell', s['ell'], 'b', s['ly']-s['lx'], 'h', 1+s['ell']-s['lx'], 'M+l', s['lx']+s['ly']+s['ell'])
