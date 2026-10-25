"""
125_theta_bridge_bench.sage
The sphere-packing <-> Brandt theta kinship, benched. (a) Theta_E8 = E4:
r(2n) = 240*sigma_3(n), n <= 20. (b) Conway-Sloane mass of the E8 form
vs 1/696729600. (c) mass-weighted average of the 15 Brandt class thetas
at 167 vs the weight-2 Eisenstein: a_n/a_0 = (24/166)*sigma_1'(n)
(divisors coprime to 167). (d) rank of the 15 x 21 theta coefficient
matrix. (e) icosian ring (Z[phi]-span of the 120 unit icosians) with
twisted trace form Tr(c*Nrd): scan c in {phi^k/sqrt5, 2*phi^k/sqrt5,
k=-2..2} for an even unimodular rank-8 Gram with 240 minimal vectors.
(f) a_n(theta_i) = kappa * w_i * B_n[i][i] for one global constant kappa.
Date 2026-07-02.
"""
from sage.all import (BrandtModule, QuadraticForm, QuadraticField, ZZ, QQ,
                      Matrix, vector, sigma, gcd, factorial,
                      IntegralLattice, Permutations)
import json, os, time, itertools

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}


def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool) or o is None:
        return o
    try:
        return int(o)
    except Exception:
        pass
    try:
        return float(o)
    except Exception:
        return str(o)


# ---------- (a) Theta_E8 = E4 ----------
E8_gram = Matrix(ZZ, [
    [2, -1, 0, 0, 0, 0, 0, 0], [-1, 2, -1, 0, 0, 0, 0, 0],
    [0, -1, 2, -1, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, -1],
    [0, 0, 0, 0, 0, -1, 2, 0], [0, 0, 0, 0, 0, -1, 0, 2]])
QE8 = QuadraticForm(ZZ, 2 * E8_gram)  # Sage QF convention: Q(x)=x^T G x
th_e8 = QE8.theta_series(42)
a_ok = all(th_e8[2 * n] == 240 * sigma(n, 3) for n in range(1, 21))
checks['P-125a Theta_E8 = E4 (r(2n)=240 sigma3(n), n<=20)'] = bool(a_ok)
data['E8_theta_first'] = [int(th_e8[k]) for k in range(0, 12)]

# ---------- (b) E8 one-class genus: mass ----------
try:
    mass = QE8.conway_mass()
except Exception:
    mass = QE8.GHY_mass__maximal() if hasattr(QE8, 'GHY_mass__maximal') else None
data['E8_mass'] = str(mass)
checks['P-125b E8 mass = 1/696729600'] = bool(mass == QQ(1) / 696729600)

# ---------- Brandt side at 167 ----------
B = BrandtModule(167)
n_cls = int(B.dimension())
ideals = B.right_ideals()
PREC_N = 21


def ideal_theta(I):
    nrm = I.norm()
    bas = I.basis()
    G = Matrix(QQ, 4, 4,
               lambda r, s: (bas[r] * bas[s].conjugate()).reduced_trace() / nrm)
    Q = QuadraticForm(ZZ, Matrix(ZZ, G))
    return Q.theta_series(PREC_N)

thetas = [ideal_theta(I) for I in ideals]
coef = Matrix(ZZ, n_cls, PREC_N,
              lambda i, n: ZZ(thetas[i][n]))
data['theta_coeff_rows_first3'] = [[int(coef[i, n]) for n in range(10)]
                                   for i in range(3)]

# weights from theta a_0? a_0 = 1 always; weights from unit counts:
# 2*w_i = number of elements of norm N(I) in I = a_1-of-units... standard:
# w_i = |O_i^*|/2 where O_i = right order; recover via B_1? B_1 = identity.
# Use: number of units of the right order = a_1 of the ORDER's theta
# (elements of reduced norm 1). Compute order thetas:
orders = [I.right_order() for I in ideals]


def order_units_count(O):
    bas = O.basis()
    G = Matrix(QQ, 4, 4,
               lambda r, s: (bas[r] * bas[s].conjugate()).reduced_trace())
    Q = QuadraticForm(ZZ, Matrix(ZZ, G))
    th = Q.theta_series(3)
    return ZZ(th[1])  # elements of reduced norm 1 (Q = 2*Nrd; th[1] <-> Nrd=1? guard below)

units = [order_units_count(O) for O in orders]
data['order_unit_counts'] = [int(u) for u in units]
w = [QQ(u) / 2 for u in units]
mass_167 = sum(1 / u for u in [QQ(x) * 2 for x in w])
checks['mass at 167 = (167-1)/24'] = bool(
    sum(QQ(1) / (2 * wi) for wi in w) == QQ(166) / 24)

# ---------- (c) mass-weighted average = Eisenstein ----------
tot = sum(QQ(1) / (2 * wi) for wi in w)
avg = [sum((QQ(1) / (2 * w[i])) * QQ(thetas[i][n]) for i in range(n_cls)) / tot
       for n in range(PREC_N)]


def sigma1_coprime(n):
    return sum(d for d in ZZ(n).divisors() if gcd(d, 167) == 1)

c_ok, c_rows = True, []
for n in range(1, PREC_N):
    lhs = avg[n] / avg[0]
    rhs = QQ(24) / 166 * sigma1_coprime(n)
    c_rows.append({'n': int(n), 'avg_ratio': str(lhs), 'eis': str(rhs),
                   'ok': bool(lhs == rhs)})
    c_ok = c_ok and (lhs == rhs)
checks['P-125c genus average = weight-2 Eisenstein (n<=20)'] = bool(c_ok)
data['C_rows'] = c_rows

# ---------- (d) Eichler span ----------
rk = coef.rank()
data['theta_coeff_rank'] = int(rk)
checks['P-125d rank of 15x21 coefficient matrix = 15'] = bool(rk == n_cls)

# ---------- (f) theta <-> Brandt diagonal ----------
kappas = set()
f_ok = True
for n in range(1, PREC_N):
    Bn = B.hecke_matrix(n)
    for i in range(n_cls):
        diag = Bn[i, i]
        an = QQ(thetas[i][n])
        if diag == 0:
            if an != 0:
                f_ok = False
            continue
        kappas.add(an / (w[i] * diag))
data['kappa_set'] = [str(k) for k in sorted(kappas)]
checks['P-125f single global constant kappa'] = bool(f_ok and len(kappas) == 1)
if len(kappas) == 1:
    data['kappa'] = str(list(kappas)[0])
    checks['P-125f kappa = 2'] = bool(list(kappas)[0] == 2)

# ---------- (e) THE GOLDEN FOLD: icosians -> E8 ----------
K = QuadraticField(5, 's')
s5 = K.gen()
ph = (1 + s5) / 2
# 120 unit icosians as quaternions over K (coordinate 4-tuples):
units_ico = set()
for signs in itertools.product([1, -1], repeat=1):
    pass
base8 = []
for i in range(4):
    for sg in [1, -1]:
        v = [K(0)] * 4
        v[i] = K(sg)
        base8.append(tuple(v))
units_ico.update(base8)
for sg in itertools.product([1, -1], repeat=4):
    units_ico.add(tuple(K(x) / 2 for x in sg))
# even permutations of (0, ±1, ±1/phi, ±phi)/2
A4 = [p for p in Permutations(4) if p.sign() == 1]
vals = [K(0), K(1), 1 / ph, ph]
for p in A4:
    for sg in itertools.product([1, -1], repeat=3):
        raw = [K(0), sg[0] * K(1), sg[1] / ph, sg[2] * ph]
        vv = [K(0)] * 4
        for pos in range(4):
            vv[pos] = raw[p.inverse()(pos + 1) - 1] / 2
        units_ico.add(tuple(vv))
units_ico = list(units_ico)
data['icosian_unit_count'] = len(units_ico)
checks['120 unit icosians constructed'] = bool(len(units_ico) == 120)

# Z-module: coords (a,b) per K-coordinate x = a + b*phi -> 8 integers*? use
# denominators: write x = (a + b*s5)/2 with a,b in Z (all coords are in (1/2)Z[phi])
rows = []
for u in units_ico:
    row = []
    for x in u:
        y = 2 * x  # now in Z[phi] as a + b*s5? coords over power basis {1, s5}
        a, b = y.list() if hasattr(y, 'list') else (QQ(y), QQ(0))
        row += [QQ(a), QQ(b)]
    rows.append(row)
Mico = Matrix(QQ, rows)
den = Mico.denominator()
Mz = Matrix(ZZ, Mico * den)
H = Mz.hermite_form(include_zero_rows=False)
data['icosian_lattice_rank'] = int(H.nrows())
checks['icosian Z-span has rank 8'] = bool(H.nrows() == 8)
basisK = []
for r in range(H.nrows()):
    coords = [QQ(H[r, c]) / den for c in range(8)]
    q = tuple((coords[2 * t] + coords[2 * t + 1] * s5) / 2 for t in range(4))
    basisK.append(q)


def nrd_bilinear(x, y):
    return sum(x[t] * y[t] for t in range(4))  # (1/2)(Nrd(x+y)-Nrd x-Nrd y)

fold = []
found = None
for k in range(-2, 3):
    for mult in [1, 2]:
        c = mult * ph ** k / s5
        G = Matrix(QQ, 8, 8, lambda r, sc:
                   (c * nrd_bilinear(basisK[r], basisK[sc])).trace())
        entry = {'c': '%s*phi^%d/sqrt5' % (mult, k)}
        if all(x in ZZ for x in G.list()):
            Gz = Matrix(ZZ, G)
            evn = all(Gz[i, i] % 2 == 0 for i in range(8))
            entry.update({'integral': True, 'even': bool(evn),
                          'det': int(Gz.det())})
            if evn and Gz.det() == 1:
                U = Gz.LLL_gram()
                Gred = U.transpose() * Gz * U
                th = QuadraticForm(ZZ, 2 * Gred).theta_series(6)
                nmin = min(n for n in range(1, 6) if th[n] > 0)
                n240 = ZZ(th[2])
                entry.update({'min_norm': int(nmin), 'count_norm2': int(n240)})
                if nmin == 2 and n240 == 240:
                    found = entry['c']
        else:
            entry['integral'] = False
        fold.append(entry)
data['fold_scan'] = fold
checks['P-125e a sqrt5-twist gives even unimodular min-2 with 240 roots'] = \
    bool(found is not None)
data['fold_found_twist'] = found

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k2, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k2))
    nfail += 0 if v else 1
print("  kappa candidates: %s ; fold twist found: %s"
      % (data.get('kappa_set'), found))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "125_theta_bridge_bench.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": _san(data),
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/125_theta_bridge_bench.json")
