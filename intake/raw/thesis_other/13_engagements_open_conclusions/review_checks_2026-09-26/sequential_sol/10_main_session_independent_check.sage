"""
10_main_session_independent_check.sage — 2026-09-07, main session.
Independent recomputation of the claims in CONNECT_CH13_OPUS_2026-09-07.md that the agent's
receipts 01-08 rest on, by different routes where possible:
 (a) charpoly(B_q(167)) = (T-(q+1)) * charpoly(T_q | S_2(Gamma_0(167))) via ModularSymbols, q = 2..13;
     pencil factorisation over Q[u].
 (b) exact circle: all cuspidal lambda^2 < 8 (AA); root moduli of the pencil at 200 bits at 4 levels.
 (c) e_k / h_k duality, negative e_k positions, det B, Krein signs.
 (d) Kronecker census of Sec 13.3 index sets, receipt-174 CM list, Heegner rungs.
 (e) two non-backtracking sequences; Bass prefactor exponent; directed prime-orbit counts.
 (f) pencil functional equation c_{2H-k} = q^{H-k} c_k; nonnegativity of det(I + uB + q u^2 I).
 (g) delta' (reflected digits) and the six alpha-type fixed points at 300 bits on exact charpoly roots.
Outputs: _out/10_main_session_independent_check.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/10_main_session_independent_check.txt', 'w')
J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n'); out.flush()

levels = [167, 197, 263, 349]
R.<u> = QQ[]; T = polygen(QQ, 'T')

# (a)
P('== (a) charpoly split and pencil factorisation at 167')
BM = BrandtModule(167)
MS = ModularSymbols(167, 2, sign=1).cuspidal_subspace()
J['a'] = {}
for q in [2, 3, 5, 7, 11, 13]:
    Bq = BM.hecke_matrix(q).change_ring(ZZ)
    cp = Bq.charpoly(T)
    quo, rem = cp.quo_rem(T - (q+1))
    cpS = MS.hecke_matrix(q).charpoly(T)
    ok = (rem == 0) and (quo == cpS)
    H = Bq.nrows()
    pencil = (Matrix.identity(QQ, H) - u*Bq.change_ring(QQ) + q*u^2*Matrix.identity(QQ, H)).det()
    fac = pencil.factor()
    eis = (1-u)*(1-q*u)
    ok2 = (pencil % eis == 0)
    P(f'q={q}: split ok={ok}; pencil divisible by (1-u)(1-qu): {ok2}; factor degrees {[f.degree() for f,e in fac]}')
    J['a'][str(q)] = {'split_ok': bool(ok), 'eis_divides': bool(ok2), 'factor_degrees': [int(f.degree()) for f,e in fac]}

# (b)
P('== (b) exact circle at four levels')
J['b'] = {}
for p in levels:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    roots = B.charpoly(T).roots(AA, multiplicities=False)
    cusp = [r for r in roots if r != 3]
    assert len(cusp) == H-1
    allin = all(r^2 < 8 for r in cusp)
    maxr = max(RealField(60)(r^2/8) for r in cusp)
    pencil = (Matrix.identity(QQ, H) - u*B.change_ring(QQ) + 2*u^2*Matrix.identity(QQ, H)).det()
    CC200 = ComplexField(200)
    rts = pencil.change_ring(CC200).roots(multiplicities=False)
    on = sum(1 for r in rts if abs(abs(r) - 1/sqrt(CC200(2))) < 1e-50)
    off = [str(RealField(30)(abs(r))) for r in rts if abs(abs(r) - 1/sqrt(CC200(2))) >= 1e-50]
    P(f'p={p}: H={H}, all cuspidal lambda^2<8: {allin}, max lambda^2/8 = {maxr}, on circle {on}/{2*H}, off-circle |u| = {off}')
    J['b'][str(p)] = {'H': int(H), 'all_lt8': bool(allin), 'max_ratio': str(maxr), 'on_circle': int(on), 'off': off}

# (c)
P('== (c) e_k / h_k duality at 167')
B = BrandtModule(167).hecke_matrix(2).change_ring(ZZ); H = 15
lin = (Matrix.identity(QQ, H) - u*B.change_ring(QQ)).det()
e = [int(c) for c in lin.list()]  # (-1)^k e_k
S = PowerSeriesRing(QQ, 'v', default_prec=17); v = S.gen()
inv = (S(lin(v))).inverse()
h = [int(inv[k]) for k in range(16)]
neg_e = [k for k in range(1, 16) if (-1)^k * e[k] < 0]
ev = B.charpoly(T).roots(AA, multiplicities=False)
npos = sum(1 for r in B.eigenvalues() if r > 0); nneg = sum(1 for r in B.eigenvalues() if r < 0)
P('signed e (coeffs of det(I-uB)):', e)
P('h_k:', h)
P('product check (S(lin)*inv == 1):', (S(lin(v))*inv) == 1)
P('e_k<0 at k =', neg_e, '; det B =', B.det(), '; eigen signs (+,-) =', (npos, nneg))
J['c'] = {'e_signed': e, 'h': h, 'neg_e_at': neg_e, 'detB': int(B.det()), 'signs': [int(npos), int(nneg)]}

# (d)
P('== (d) Kronecker census at 167')
sets = {'167only_m': [-2,-3,-7,-11,-12], '167only_4m': [-8,-12,-28,-44,-48], '163only': [-15,-60],
        'receipt174_CM': [-3,-4,-7,-8,-11,-12,-16,-19,-24,-27], 'heegner_rungs': [-20,-23,-35,-15]}
J['d'] = {}
for k, Ds in sets.items():
    ks = [(D, kronecker(D, 167)) for D in Ds]
    P(k, ks); J['d'][k] = [[int(D), int(s)] for D, s in ks]

# (e)
P('== (e) two non-backtracking sequences; Bass prefactor; directed prime orbits')
q = 2
p_prev, p_cur = Matrix.identity(ZZ, H), B
NB = []
# framework: p_1 = B, p_2 = B^2 - (q+1) I, p_k = B p_{k-1} - q p_{k-2}  (as in Ch10 §10.4.3 / receipt 10/14)
# framework recursion (Ch10 §10.4.3, receipt 10/14): p_0 = I, p_1 = B, p_k = B p_{k-1} - q p_{k-2}
p0 = Matrix.identity(ZZ, H); p1 = B
NB = [p1.trace()]
pk2, pk1 = p0, p1
for k in range(2, 11):
    pk = B*pk1 - q*pk2; NB.append(pk.trace()); pk2, pk1 = pk1, pk
# cross-check: generating function Tr M(t)^{-1} - H with M = I - tB + q t^2 I
E2 = sum(B.list()); r_minus_1 = QQ(E2)/2 - H
S4 = PowerSeriesRing(QQ, 'y', default_prec=12); y = S4.gen()
Mi = (Matrix.identity(S4, H) - y*B.change_ring(S4) + q*y^2*Matrix.identity(S4, H)).inverse()
NB_res = [int(Mi.trace()[k]) for k in range(1, 11)]
P('N_{B_k} via [t^k] Tr M(t)^{-1}:', NB_res)
S2 = PowerSeriesRing(QQ, 't', default_prec=12); t = S2.gen()
pencil = (Matrix.identity(QQ, H) - u*B.change_ring(QQ) + q*u^2*Matrix.identity(QQ, H)).det()
zeta_inv = S2(pencil(t)) * (1 - t^2)^(r_minus_1)   # r-1 = 15/2 handled as rational power
logz = -log(zeta_inv)
Nk = [int(k*logz[k]) if (k*logz[k]) in ZZ else str(k*logz[k]) for k in range(1, 11)]
P('N_{B_k} (Tr p_k):', [int(x) for x in NB])
P('Ihara [t^k] t dlog zeta (with prefactor exponent r-1 =', r_minus_1, '):', Nk)
P('sum B_ij =', E2, ' r-1 =', r_minus_1)
# directed prime orbits by Möbius inversion of Tr(B^e)
tr = [None] + [int((B^e).trace()) for e in range(1, 13)]
pi = []
for d in range(1, 13):
    s = sum(moebius(d//e)*tr[e] for e in divisors(d)); pi.append(QQ(s)/d)
P('pi_d (directed prime flip-orbits):', pi)
# check product
S3 = PowerSeriesRing(QQ, 'w', default_prec=13); w = S3.gen()
prod_ = S3(1)
for d, pd in enumerate(pi, start=1):
    prod_ *= (1 - w^d)^(-pd)
lin_w = S3(lin(w))
P('prod (1-w^d)^{-pi_d} * det(I-wB) == 1 to O(w^13):', (prod_*lin_w).add_bigoh(13) == S3(1).add_bigoh(13))
# pencil without prefactor
lp = -log(S2(pencil(t)))
pi_pencil2 = (2*lp[2] - lp[1]*0)  # compute via Möbius on coefficients of -log pencil = sum_d pi_d sum_m t^{dm}/m
c = [None] + [k*lp[k] for k in range(1, 6)]   # c_k = sum_{d|k} d pi_d
pp = [QQ(sum(moebius(k//d)*c[d] for d in divisors(k)))/k for k in range(1, 6)]
P('pencil-without-prefactor Möbius counts pi_1..5:', pp)
J['e'] = {'NB': [int(x) for x in NB], 'Nk_ihara': Nk, 'r_minus_1': str(r_minus_1), 'pi_directed': [str(x) for x in pi], 'pi_pencil_noprefactor': [str(x) for x in pp]}

# (f)
P('== (f) pencil functional equation and nonnegativity')
J['f'] = {}
for (p, qq) in [(167,2),(167,3),(167,5),(167,7),(197,2),(263,2),(349,2)]:
    Bq = BrandtModule(p).hecke_matrix(qq).change_ring(QQ); Hn = Bq.nrows()
    I_ = Matrix.identity(QQ, Hn)
    pen = (I_ - u*Bq + qq*u^2*I_).det(); cs = pen.list()
    fe = all(cs[2*Hn-k] == qq^(Hn-k)*cs[k] for k in range(0, 2*Hn+1))
    pen_plus = (I_ + u*Bq + qq*u^2*I_).det(); cp_ = pen_plus.list()
    nonneg = all(c >= 0 for c in cp_)
    P(f'(p,q)=({p},{qq}): c_(2H-k) = q^(H-k) c_k: {fe}; det(I+uB+qu^2) all coeffs >= 0: {nonneg}; first coeffs {[int(x) for x in cp_[:6]]}, top {int(cp_[-1])}')
    J['f'][f'{p},{qq}'] = {'fe': bool(fe), 'nonneg': bool(nonneg), 'first': [int(x) for x in cp_[:6]], 'top': int(cp_[-1])}

# (g)
P('== (g) reflected digits and alpha-type fixed points at 300 bits (exact charpoly roots)')
RF = RealField(300)
digits = [1,-2,16,-8,-97,113,35,-26]
# digits indexed from position 0 (as the chapter's arrays are written); reflection fixes position 0
delta = sum(QQ(c)/QQ(240)^(k+1) for k, c in enumerate(digits))
delta_r = sum(QQ((-1)^k*c)/QQ(240)^(k+1) for k, c in enumerate(digits))
P('delta  =', RF(delta)); P("delta' =", RF(delta_r), ' = ', delta_r)
lam = [RF(r) for r in B.charpoly(T).roots(AA, multiplicities=False)]
def fixed(shift, sgn):
    z = RF(137)
    for _ in range(200):
        z = RF(137) + RF(shift) + sum(sgn*l/(z - sgn*l) for l in lam)
    return z
rows = {'no digits, B': fixed(0, 1), 'delta, B': fixed(delta, 1), "delta', B": fixed(delta_r, 1),
        'delta, -B': fixed(delta, -1), "delta', -B": fixed(delta_r, -1), 'no digits, -B': fixed(0, -1)}
J['g'] = {}
for k_, z in rows.items():
    P(f'{k_:16s} z* = {z.str(digits=32)}'); J['g'][k_] = z.str(digits=32)
P("|z(delta') - z(delta,-B)| =", RF(abs(rows["delta', B"] - rows['delta, -B'])).str(digits=10))
json.dump(J, open('_out/10_main_session_independent_check.json', 'w'), indent=1)
out.close()
