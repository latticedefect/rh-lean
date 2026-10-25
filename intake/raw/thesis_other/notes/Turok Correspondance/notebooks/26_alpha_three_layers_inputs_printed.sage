# 26_alpha_three_layers_inputs_printed.sage  (2026-09-03)
# Re-runs Ch6's alpha derivation (receipts 06_alpha/sage/01_banach_iteration.sage, 04_vacuum_digits_e8_lattice.sage;
# Lean DetAForcedMatrix.lean) with every input printed.  Layer 1: the backbone 137 = N_B6 - b on the matrix.
# Layer 2: the resolvent Tr[B(beta I - B)^-1] = beta P'(beta)/P(beta) - 15, exact rational at beta = 137, and its
# sector split.  Layer 3: the digit system A c = rhs (A the 8x8 functional matrix of g(x) = sum c_k x^k written
# out; rhs the eight named integers), det A, uniqueness via 768 A^-1 integral, delta = sum c_k/240^k.  Then the
# Banach map beta -> 137 + resolvent(beta) + delta iterated from 137 with delta = 0 (geometry alone) and with delta;
# f'(beta*); the non-circular check: CODATA alpha^-1 minus 137 minus resolvent(beta*), expanded in balanced base-240
# digits, against c.  Numbers only.
from sage.all import *
R = RealField(300)
T = BrandtModule(167).hecke_matrix(2); n = T.nrows(); I = identity_matrix(QQ, n)
x = polygen(QQ, 'x'); P = T.charpoly(x); Pd = P.derivative()
pk = [I, T]
for k in range(2, 7): pk.append(T*pk[-1] - 2*pk[-2])
NB6 = pk[6].trace()
K5 = QuadraticField(5, 'r5'); phi = (1 + K5.gen())/2
b = abs((1/phi + (-phi))**2 - 4*2)         # Hashimoto discriminant of the orbit-a pair, |tr^2 - 4q|
print("LAYER 1: N_B6 =", NB6, "; b = |tr(orbit-a)^2 - 4q| =", b, "; backbone N_B6 - b =", NB6 - b)
res = lambda beta: beta*Pd(beta)/P(beta) - n
r137 = res(QQ(137))
Qb = [f for f, e in P.factor() if f.degree() == 12][0]
print("LAYER 2: resolvent at beta = 137 (exact rational) =", r137, " =", R(r137))
print("   sectors: photon 3/134 =", R(QQ(3)/134), "; golden -135/18905 =", R(QQ(-135)/18905),
      "; wild 137 Qb'(137)/Qb(137) - 12 =", R(137*Qb.derivative()(137)/Qb(137) - 12), "; sum =", R(QQ(3)/134 + QQ(-135)/18905 + 137*Qb.derivative()(137)/Qb(137) - 12))
print("   geometry alone: 137 + resolvent =", R(137 + r137))
A = matrix(ZZ, [[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
                [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]])
c = vector(ZZ, [1, -2, 16, -8, -97, 113, 35, -26]); rhs = vector(ZZ, [32, 122, 243, -625, -145, -147, 28, -125])
print("LAYER 3: A (rows g(1), g(-1), g'(1), g'(-1), Re g(i), Im g(i), mod3_1, mod3_2); c =", list(c), "; rhs =", list(rhs))
print("   A c == rhs:", A*c == rhs, "; det A =", A.det(), "; 768 A^-1 integral:", all(v in ZZ for v in (768*A.inverse()).list()), "; unique solution c =", list(A.solve_right(rhs)))
print("   rhs readings: 2^5, sigma_1 sigma_3 + 1 - H = 4*34+1-15, 3^5, -5^4, -(144+1), -3*49, 4*7, -5^3 =", [2**5, 4*34+1-15, 3**5, -5**4, -(144+1), -3*49, 4*7, -5**3])
delta = sum(QQ(ck)/QQ(240)**(k+1) for k, ck in enumerate(c))
print("   delta = sum c_k/240^k =", R(delta))
def iterate(d, steps=12):
    beta = R(137); hist = [beta]
    for _ in range(steps):
        beta = R(137) + R(res(QQ(beta.exact_rational()))) + R(d); hist.append(beta)
    return hist
h0 = iterate(0); h1 = iterate(delta)
print("BANACH, delta = 0: iterates", [str(v)[:16] for v in h0[:4]], "... fixed point", str(h0[-1])[:22])
print("BANACH, with delta: iterates", [str(v)[:16] for v in h1[:4]], "... fixed point", str(h1[-1])[:22])
bstar = h1[-1]; eps = R(1e-6)
fprime = (R(res(QQ((bstar+eps).exact_rational()))) - R(res(QQ((bstar-eps).exact_rational()))))/(2*eps)
print("   |f'(beta*)| =", R(abs(fprime)).str(digits=6), "; photon-only K = 3/132^2 =", R(3/QQ(132)**2).str(digits=6))
codata = R("137.035999084"); codata_unc = R("0.000000021")
print("CODATA 2018 alpha^-1 = 137.035999084(21); fixed point - CODATA =", (bstar - codata).str(digits=4), "(", ((bstar - codata)/codata_unc).str(digits=3), "sigma )")
rem = codata - R(137) - R(res(QQ(bstar.exact_rational())))
print("NON-CIRCULAR: remainder r = CODATA - 137 - resolvent(beta*) =", rem.str(digits=15))
digits = []; rr = rem
for k in range(1, 9):
    dk = (rr*240).round(); digits.append(int(dk)); rr = rr*240 - dk
print("   balanced base-240 digits of r:", digits, " vs forced c:", list(c), " ; agree on first", next((i for i in range(8) if digits[i] != c[i]), 8), "digits")
print("   r vs delta:", rem.str(digits=12), R(delta).str(digits=12), "; difference in units of the CODATA uncertainty:", ((rem - R(delta))/codata_unc).str(digits=3))
