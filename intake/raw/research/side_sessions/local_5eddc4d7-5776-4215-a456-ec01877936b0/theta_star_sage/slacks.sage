load('full_lp.sage')
sol, viol, pts = solve('paper', None)
th, lx, ly, ell = [sol[k] for k in ['th','lx','ly','ell']]
b = ly-lx; h = 1+ell-lx; M = lx+ly
base = QQ(5)/6 - ell/6 + M/12
names = ['0','(1+3l-2M)/4','(3+5l-6M)/12','M+l-1','l-M/2','(3l-1)/2','(M+4l-2)/3']
brs = [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]
for n, br in zip(names, brs):
    print('low branch %-14s slack %s' % (n, RDF(th - base - br/2)))
print('Gram slack', RDF(ly - ell - 11*b/6))
print('M-2l', RDF(M-2*ell), ' ly-l', RDF(ly-ell), ' lx-l', RDF(lx-ell))
print('supply slack 37l-7h', RDF(37*ell - 7*h))
print('small rows slack', RDF(ly/2 - h*(QQ(17)/50-QQ(1)/6)))
for q in [0, QQ(1)/100]:
    c = Ehigh_coeffs(QQ(1)/50, q, 1)
    print('floor q=%s slack' % q, RDF(th - (c[0] + c[1]*lx + c[2]*ly + c[3]*ell)))
# active high points
act = []
for (de, y) in pts:
    q = (QQ(1)/2 - y)*de
    c = Ehigh_coeffs(de, q, Rstar(de, y))
    s = th - (c[0] + c[1]*lx + c[2]*ly + c[3]*ell)
    if s < 1e-9: act.append((RDF(de), RDF(y), RDF(s)))
print('active high points (delta, y, slack):', act)
# continuous max of F over the box at this solution (scipy-free: refine by local grid)
fm = Fmax(sol, 1600, 400)
print('fine-grid max F - th:', fm[0] - RDF(th), fm[1])
print('h', RDF(h), 'b', RDF(b), 'M', RDF(M), 'M+l', RDF(M+ell), 'l', RDF(ell), 'lx', RDF(lx), 'ly', RDF(ly))
