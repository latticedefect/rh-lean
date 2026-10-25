# Turok notebook 142 (2026-09-07) — copy of thesis receipt `07_mass_spectrum/sage/90_hopping_law_is_the_weight_one_automorphy_factor.sage`; outputs in _out/ under this notebook's name.
"""
142_hopping_law_is_the_weight_one_automorphy_factor.sage — 2026-09-07.
The golden branch of the BKL era map (Gauss map) is the Möbius action of the Fibonacci matrix
M = [[0,1],[1,1]]. Computes, exactly in Q(sqrt5) and numerically:
 (1) j(M^n, 1/phi) = F_n/phi + F_{n+1} = phi^n, and j(M^n, -phi) = (-1/phi)^n, n = 1..30;
 (2) the n-golden-era cylinder C_n = h^n([0,1]), h(x) = 1/(1+x): Jacobian (F_n t + F_{n+1})^{-2},
     value phi^{-2n} at t = 1/phi exactly, total Lebesgue measure 1/(F_{n+1}F_{n+2}), Gauss measure;
 (3) real n: the hyperbolic one-parameter subgroup through M^2 = [[1,1],[1,2]] (fixed points 1/phi, -phi);
     j(gamma(n/2), 1/phi) = phi^n and d(gamma z)/dz|_{1/phi} = phi^{-2n} at the muon and tau depths;
 (4) heights along the golden geodesic: hhat(phi^n P) = h1 e^l + h2 e^{-l}, l = 2 n log phi;
     minimum 2 sqrt(h1 h2) at n0 = (1/4) log_phi(h2/h1); compare with Link 12(i)'s crossing rung.
Outputs: _out/142_hopping_law_is_the_weight_one_automorphy_factor.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/142_hopping_law_is_the_weight_one_automorphy_factor.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()

K.<phi> = NumberField(x^2 - x - 1, embedding=1.618)
R = RealField(200)
M = matrix(K, [[0, 1], [1, 1]])
F = [0, 1]
for i in range(2, 40): F.append(F[-1] + F[-2])

P('== (1) automorphy factor of M^n at the golden fixed points')
ok1 = ok2 = True
for n in range(1, 31):
    G = M^n
    c, d = G[1, 0], G[1, 1]
    j1 = c*(phi - 1) + d          # 1/phi = phi - 1
    j2 = c*(-phi) + d
    ok1 &= (j1 == phi^n); ok2 &= (j2 == (-1/phi)^n)
    assert G[1, 0] == F[n] and G[1, 1] == F[n+1] and G[0, 0] == F[n-1]
P('j(M^n, 1/phi) == phi^n for n=1..30:', ok1, ';  j(M^n, -phi) == (-1/phi)^n:', ok2)
P('M^n = [[F_{n-1}, F_n],[F_n, F_{n+1}]] checked n=1..30; det M = ', M.det(), ', det M^2 =', (M^2).det())
J['1'] = {'j_golden_eq_phi_n': bool(ok1), 'j_conj': bool(ok2)}

P('== (2) the n-era cylinder: Jacobian and measure')
t = polygen(QQ, 't')
rows = []
for n in [1, 2, 3, 5, 8, 11, 12, 17]:
    a, b = QQ(F[n]) / F[n+1], QQ(F[n+1]) / F[n+2]
    lo, hi = min(a, b), max(a, b)
    leb = hi - lo
    assert leb == 1 / QQ(F[n+1] * F[n+2])
    jac_golden = 1 / (F[n]*(phi - 1) + F[n+1])^2
    assert jac_golden == phi^(-2*n)
    gauss = (log(R(1 + hi)) - log(R(1 + lo))) / log(R(2))
    ratio = R(phi)^(-2*n) / R(leb)
    rows.append((int(n), str(leb), R(leb).str(digits=12), gauss.str(digits=12), ratio.str(digits=15)))
    P(f'n={n:2d}: |C_n| = 1/(F_{n+1}F_{n+2}) = {leb} = {R(leb).str(digits=12)};  Gauss measure {gauss.str(digits=12)};  Jacobian at 1/phi = phi^(-2n) exactly;  phi^(-2n)/|C_n| = {ratio.str(digits=15)}')
P('limit phi^3/5 = (2+sqrt5)/5 =', (R(phi)^3/5).str(digits=15))
J['2'] = rows

P('== (3) real n: the hyperbolic one-parameter subgroup through M^2  (RealField(200) ~ 60 digits; equalities checked to 10^-40, 25 digits printed)')
M2 = matrix(R, [[1, 1], [1, 2]])
ev, V = M2.eigenmatrix_right()
# eigenvalues phi^2, phi^-2 with eigenvectors; gamma(s) = V diag(phi^{2s}, phi^{-2s}) V^{-1}  (s = n/2)
def gamma(n):
    D = diagonal_matrix(R, [R(phi)^(2*(n/2)) if abs(ev[i, i] - R(phi)^2) < 1e-30 else R(phi)^(-2*(n/2)) for i in range(2)])
    return V * D * V.inverse()
z0 = R(phi) - 1
J['3'] = {}
for label, n in [('n=1', R(1)), ('n=2', R(2)), ('muon n*', R('11.07952565046654')), ('tau n*', R('16.94470160162334')), ('alpha s? no: n_alpha = log_phi 137.036', log(R('137.035999084')) / log(R(phi)))]:
    G = gamma(n)
    jn = G[1, 0]*z0 + G[1, 1]
    jac = 1 / jn^2                                   # d(gamma z)/dz = det/(cz+d)^2, det = 1
    fixed = (G[0, 0]*z0 + G[0, 1]) / jn
    P(f'{label:38s} j(gamma(n/2), 1/phi) = {jn.str(digits=25)}  phi^n = {(R(phi)**n).str(digits=25)}  Jacobian = {jac.str(digits=20)} = phi^(-2n): {abs(jac - R(phi)**(-2*n)) < R(10)**(-40)}  gamma fixes the golden point: {abs(fixed - z0) < R(10)**(-40)}')
    J['3'][label] = {'j': jn.str(digits=25), 'phi_n': (R(phi)**n).str(digits=25), 'jac': jac.str(digits=20)}

P('== (4) heights along the golden geodesic  (cosh identity checked to 10^-40)')
h1, h2 = R('0.176895449810'), R('0.141127694506')   # receipt 104 (Ch7 §7.3.1b Link 3b), trace form
l0 = log(h2 / h1) / 2
n0 = l0 / (2 * log(R(phi)))
hmin = 2 * sqrt(h1 * h2)
P('l0 = (1/2) log(h2/h1) =', l0.str(digits=15), ';  n0 = l0/(2 log phi) = (1/4) log_phi(h2/h1) =', n0.str(digits=12), ' (Link 12(i) crossing rung -0.11735672)')
P('minimum height 2 sqrt(h1 h2) =', hmin.str(digits=15), '= 2 sqrt(Reg/5) with Reg = 5 h1 h2 =', (5*h1*h2).str(digits=15))
for n in [0, 1, R('11.07952565046654'), R('16.94470160162334')]:
    l = 2 * R(n) * log(R(phi))
    hh = h1 * exp(l) + h2 * exp(-l)
    P(f'n = {R(n).str(digits=16):20s} geodesic length l = 2 n log phi = {l.str(digits=15)}  u = e^(-l/2) = {exp(-l/2).str(digits=15)}  hhat = h1 e^l + h2 e^-l = {hh.str(digits=15)}  = hmin cosh(l - l0): {abs(hh - hmin*cosh(l - l0)) < R(10)**(-40)}')
P('primitive length of the golden closed geodesic: 2 log phi (PGL2(Z), M) =', (2*log(R(phi))).str(digits=15), ';  4 log phi (PSL2(Z), M^2) =', (4*log(R(phi))).str(digits=15))
J['4'] = {'n0': n0.str(digits=12), 'hmin': hmin.str(digits=15)}
json.dump(J, open('_out/142_hopping_law_is_the_weight_one_automorphy_factor.json', 'w'), indent=1)
out.close()
