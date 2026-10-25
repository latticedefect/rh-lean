"""
73_keystone_confluence_certificate.sage
The confluence certificate: every condition and both keystone faces verified in
ONE self-contained run on B_2(167). Recomputes (no reads from prior _out):

A  operator & reality: r_ij(n) = r_ji(n) => Eichler B D = D B^T; S real spectrum;
   charpoly = (x-3)(x^2+x-1)Q_12; golden pair {1/phi, -phi} among the eigenvalues.
B  positivity & Krein: cuspidal |lambda| <= 2 sqrt 2; signature (8,7); J = sgn(S):
   J^2 = I, tr J = 1, [S,J] = 0; gluing |S| = S J >= 0; Born measure
   sum_i B_2(i,j)/w_i = 3/w_j.
C  packing face: phi_-4 = E4^2/Delta, phi_-2 = E4 g2/Delta, phi_0 = g2^2/Delta;
   Sym^2 identity phi_-4 phi_0 = phi_-2^2; S-transform integers 12, 36 (residuals);
   E2 anomaly = 12; E4 = Theta_E8; psi_I = q^-1 + 144 - 5120 q^{1/2} + ... with
   the {5,5,2} pentagonal coefficients (64's construction).
D  arithmetic face: B_n(167)_ij = r_ij(n)/(2 w_j) at n in {2,3,5,7}; Nrd Gram PD;
   x conj(x) = Nrd(x); Res_T(T^2-aT+q, m-nT) = m^2-amn+qn^2; all 14 cuspidal:
   disc < 0 and roots of P(u) on |u| = 1/sqrt 2.
E  functional equation: W_167 involution/permutation, trace 11 = h(-167);
   dual(L_ij) ~ L_{pi(i),j} rep-level 225/225; Poisson to machine precision;
   theta_2(-1/tau) = sqrt(-i tau) theta_4(tau) (the -1 sector swap).
F  boundary: Ihara |det| min at r_c/phi, r_c, phi r_c -- boundary-only; the
   three-way split bookkeeping 15 = 1 + 14 (photon/matter) and 15 = 8 + 7
   (Krein) from the same eigendata.
G  transfer scaffold at p in {43, 61}: det = p^2/16, W_p involution + class-number
   branch, dual one-sided twist -- level-independence in the same run.
Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import numpy as np
import cmath, json, os

checks = {}
data = {}

p = 167
phi_f = float((1 + sqrt(5)) / 2)

# ================= A : operator & reality =================
BM = BrandtModule(p)
n_cls = BM.dimension()
ideals = BM.right_ideals()
w = [Integer(x) for x in BM.monodromy_weights()]
Nrm = [QQ(I.norm()) for I in ideals]
T = {n: BM.hecke_matrix(n) for n in [2, 3, 5, 7]}

NMAX = 14
Gram = [[None] * n_cls for _ in range(n_cls)]
rep = [[None] * n_cls for _ in range(n_cls)]
dualQF = [[None] * n_cls for _ in range(n_cls)]
drep = [[None] * n_cls for _ in range(n_cls)]
QFp = [[None] * n_cls for _ in range(n_cls)]
minors_min = None
for i in range(n_cls):
    for j in range(n_cls):
        L = ideals[i].multiply_by_conjugate(ideals[j])
        b = L.basis()
        G = matrix(QQ, 4, 4,
                   lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
        Gs = G / (Nrm[i] * Nrm[j])
        Gram[i][j] = Gs
        for k in range(1, 5):
            mk = Gs[:k, :k].det()
            minors_min = mk if minors_min is None else min(minors_min, mk)
        Q = QuadraticForm(ZZ, matrix(ZZ, 2 * Gs))
        QFp[i][j] = Q
        rep[i][j] = [int(x) for x in Q.representation_number_list(NMAX)]
        Dg = (QQ(p) / 4) * Gs.inverse()
        Qd = QuadraticForm(ZZ, matrix(ZZ, 2 * Dg))
        dualQF[i][j] = Qd
        drep[i][j] = [int(x) for x in Qd.representation_number_list(NMAX)]

checks['A1 r_ij(n) = r_ji(n), all n < 14 (conjugation bijection)'] = bool(
    all(rep[i][j][n] == rep[j][i][n]
        for i in range(n_cls) for j in range(n_cls) for n in range(NMAX)))
checks['A2 Eichler B_n D = D B_n^T (D = diag(w)), n in {2,3,5,7}'] = bool(
    all(w[j] * T[n][i, j] == w[i] * T[n][j, i]
        for n in T for i in range(n_cls) for j in range(n_cls)))

B_np = np.array([[float(T[2][i, j]) for j in range(n_cls)] for i in range(n_cls)])
w_np = np.array([float(x) for x in w])
S = np.diag(1.0 / np.sqrt(w_np)) @ B_np @ np.diag(np.sqrt(w_np))
sym_err = float(np.max(np.abs(S - S.T)))
evals, evecs = np.linalg.eigh(S)
checks['A3 S = D^-1/2 B D^1/2 symmetric (sym_err < 1e-12)'] = bool(sym_err < 1e-12)
data['sym_err'] = sym_err
data['eigenvalues'] = [float(v) for v in evals]

f2 = T[2].charpoly()
fac_degs = sorted(g.degree() for g, _ in f2.factor())
Rx = f2.parent()
xg = Rx.gen()
checks['A4 charpoly factors degrees {1,2,12}'] = bool(fac_degs == [1, 2, 12])
checks['A5 (x^2+x-1) divides charpoly (orbit-a exact factor)'] = bool(
    f2 % (xg**2 + xg - 1) == 0)
checks['A6 golden pair {1/phi, -phi} among the eigenvalues'] = bool(
    min(abs(v - (phi_f - 1)) for v in evals) < 1e-9 and
    min(abs(v + phi_f) for v in evals) < 1e-9)

# ================= B : positivity & Krein =================
idx_e = int(np.argmin(np.abs(evals - 3.0)))
cusp = [float(v) for k, v in enumerate(evals) if k != idx_e]
checks['B1 photon = 3, all 14 cuspidal |lambda| <= 2 sqrt 2'] = bool(
    abs(evals[idx_e] - 3.0) < 1e-9 and
    max(abs(v) for v in cusp) <= 2.0 * np.sqrt(2.0) + 1e-9)
n_plus = int(np.sum(evals > 0)); n_minus = int(np.sum(evals < 0))
checks['B2 Krein signature (8,7) computed from S'] = bool(n_plus == 8 and n_minus == 7)
J = evecs @ np.diag(np.sign(evals)) @ evecs.T
checks['B3 J = sgn(S): J^2 = I, tr J = 1, [S,J] = 0'] = bool(
    float(np.max(np.abs(J @ J - np.eye(n_cls)))) < 1e-10 and
    abs(float(np.trace(J)) - 1.0) < 1e-10 and
    float(np.max(np.abs(S @ J - J @ S))) < 1e-10)
SJ = S @ J
sj_eigs = np.linalg.eigvalsh((SJ + SJ.T) / 2)
checks['B4 gluing |S| = S J is PSD (reflection positivity by construction)'] = bool(
    float(np.min(sj_eigs)) > -1e-10)
data['SJ_eigs'] = [float(v) for v in sj_eigs]
checks['B5 Born measure: sum_i B_2(i,j)/w_i = 3/w_j, all j (exact)'] = bool(
    all(sum(T[2][i, j] / w[i] for i in range(n_cls)) == QQ(3) / w[j]
        for j in range(n_cls)))

# ================= C : the packing face =================
PREC = 24
Rq = LaurentSeriesRing(QQ, 'q', default_prec=PREC); q = Rq.gen()
E2 = 1 - 24 * sum(sigma(n, 1) * q**n for n in range(1, PREC))
E4 = 1 + 240 * sum(sigma(n, 3) * q**n for n in range(1, PREC))
E6 = 1 - 504 * sum(sigma(n, 5) * q**n for n in range(1, PREC))
Del = (E4**3 - E6**2) / 1728
g2 = E2 * E4 - E6
phi_m4 = E4**2 * Del.inverse()
phi_m2 = E4 * g2 * Del.inverse()
phi_0 = g2**2 * Del.inverse()
checks['C1 phi_-4 = q^-1 + 504 + 73764 q (Viazovska blueprint)'] = bool(
    phi_m4[-1] == 1 and phi_m4[0] == 504 and phi_m4[1] == 73764)
checks['C2 Sym^2 identity: phi_-4 phi_0 = phi_-2^2 (exact q-series)'] = bool(
    phi_m4 * phi_0 == phi_m2**2)

def evq(s, tau):
    qq = cmath.exp(2j * cmath.pi * tau)
    s = Rq(s)
    lo = s.valuation()
    hi = PREC if s.prec() == infinity else min(PREC, s.prec())
    return sum(complex(s[n]) * qq**n for n in range(lo, hi))

tau = complex(0.0, 0.9)
lhs = evq(phi_0, -1 / tau)
rhs = (evq(phi_0, tau) - (12j / (cmath.pi * tau)) * evq(phi_m2, tau)
       - (36 / (cmath.pi**2 * tau**2)) * evq(phi_m4, tau))
resid_S = abs(lhs - rhs) / abs(lhs)
checks['C3 phi_0 S-transform coefficients (12, 36) = (Z_A, n_c Z_A)'] = bool(resid_S < 1e-9)
data['phi0_Stransform_residual'] = float(resid_S)
E2_S = evq(Rq(E2), -1 / tau); E2_0 = evq(Rq(E2), tau)
anom = complex((E2_S - tau**2 * E2_0) * (2j * cmath.pi) / tau)
checks['C4 E2 anomaly coefficient = 12 = weight(Delta) = Z_A'] = bool(abs(anom - 12) < 1e-6)
QE8 = QuadraticForm(matrix(ZZ, CartanMatrix(['E', 8])))
thE8 = QE8.theta_series(11)
checks['C5 E4 = Theta_E8 (theta series of the E8 lattice, 11 terms)'] = bool(
    [thE8[i] for i in range(11)] == [E4[i] for i in range(11)])

PREC2 = 40
Rn = LaurentSeriesRing(QQ, 'qn', default_prec=2 * PREC2); qn = Rn.gen()
th3s = 1 + 2 * sum(qn**(k * k) for k in range(1, int((2 * PREC2)**0.5) + 2))
th4s = 1 + 2 * sum((-1)**k * qn**(k * k) for k in range(1, int((2 * PREC2)**0.5) + 2))
H3 = th3s**4; H4 = th4s**4; H2 = H3 - H4
Del_n = qn**2 * prod((1 - qn**(2 * n))**24 for n in range(1, PREC2))
psi_I = H4**3 * (5 * H2**2 + 5 * H2 * H4 + 2 * H4**2) / (2 * Del_n)
cI = [psi_I[n] for n in range(-2, 5)]
checks['C6 psi_I = q^-1 + 144 - 5120 q^{1/2} + 70524 q - ... ({5,5,2} pentagonal)'] = bool(
    cI == [1, 0, 144, -5120, 70524, -626688, 4265600])
data['psi_I_coeffs'] = [int(c) for c in cI]

# ================= D : the arithmetic face =================
checks['D1 B_n(167)_ij = r_ij(n)/(2 w_j), 225/225 at n in {2,3,5,7}'] = bool(
    all(QQ(rep[i][j][n]) / (2 * w[j]) == T[n][i, j]
        for n in T for i in range(n_cls) for j in range(n_cls)))
checks['D2 Nrd Gram PD on all 225 (exact minors > 0)'] = bool(minors_min > 0)

B0 = BM.quaternion_algebra()
a_inv, b_inv = B0.invariants()
Rg = PolynomialRing(QQ, ['xa', 'xb', 'xc', 'xd'])
Fg = Rg.fraction_field()
Bg = QuaternionAlgebra(Fg, Fg(a_inv), Fg(b_inv))
ig, jg, kg = Bg.gens()
xa, xb, xc, xd = [Fg(v) for v in Rg.gens()]
xgen = xa + xb * ig + xc * jg + xd * kg
xxbar = xgen * xgen.conjugate()
checks['D3 x conj(x) = Nrd(x) and Trd(x conj(x)) = 2 Nrd(x), generic exact'] = bool(
    xxbar == Bg(xgen.reduced_norm()) and
    xxbar.reduced_trace() == 2 * xgen.reduced_norm())

RT = PolynomialRing(QQ, ['aT', 'qT', 'mT', 'nT'])
aT, qT, mT, nT = RT.gens()
ST = PolynomialRing(RT, 'T'); Tv = ST.gen()
res = (Tv**2 - aT * Tv + qT).resultant(ST(mT - nT * Tv))
checks['D4 Res_T(T^2-aT+q, m-nT) = m^2-amn+qn^2 (deg form = local factor)'] = bool(
    res == mT**2 - aT * mT * nT + qT * nT**2 or
    res == -(mT**2 - aT * mT * nT + qT * nT**2))
disc_circle_ok = True
for lam in cusp:
    if not (lam * lam - 8.0 < 0):
        disc_circle_ok = False
    roots = np.roots([2.0, -lam, 1.0])
    if max(abs(abs(u) * np.sqrt(2.0) - 1.0) for u in roots) > 1e-12:
        disc_circle_ok = False
checks['D5 all 14 cuspidal: disc = lambda^2-8 < 0 AND roots on |u| = 1/sqrt 2'] = bool(disc_circle_ok)

# ================= E : the functional equation =================
W = BM.hecke_matrix(p)
is_perm = all(sorted(W[i, jj] for jj in range(n_cls)) == [0] * (n_cls - 1) + [1]
              for i in range(n_cls))
h167 = Integer(QuadraticField(-p, 'a').class_number())
checks['E1 W_167: involution, permutation, trace 11 = h(-167) = beta_0'] = bool(
    W * W == identity_matrix(n_cls) and is_perm and
    W.trace() == 11 and h167 == 11)
pi = [int(next(jj for jj in range(n_cls) if W[i, jj] == 1)) for i in range(n_cls)]
checks['E2 dual(L_ij) = L_{pi(i),j} rep-level, 225/225 (one-sided d-twist)'] = bool(
    all(drep[i][j] == rep[pi[i]][j] for i in range(n_cls) for j in range(n_cls)))

NREP = 260
covol = float(p) / 4.0
t0 = 2.0 / float(sqrt(p))
pois_max = 0.0
for (i, j) in [(0, 11), (5, 7)]:
    rp = QFp[i][j].representation_number_list(NREP)
    rd = dualQF[i][j].representation_number_list(NREP)
    for facr in [0.8, 1.0, 1.25]:
        t = t0 * facr
        lhs_p = sum(float(rp[n]) * np.exp(-np.pi * t * n) for n in range(NREP))
        u = (4.0 / float(p)) / t
        rhs_p = (1.0 / covol) * t**(-2) * sum(float(rd[n]) * np.exp(-np.pi * u * n)
                                              for n in range(NREP))
        pois_max = max(pois_max, abs(lhs_p - rhs_p) / abs(lhs_p))
checks['E3 Poisson on the Hom-lattices, rel err < 1e-12'] = bool(pois_max < 1e-12)
data['poisson_max_rel_err'] = float(pois_max)

def th2n(t):
    return 2 * sum(cmath.exp(1j * cmath.pi * t * (k + 0.5)**2) for k in range(0, 40))
def th4n(t):
    return 1 + 2 * sum((-1)**k * cmath.exp(1j * cmath.pi * t * k * k) for k in range(1, 40))
tau2 = complex(0.0, 0.8)
sw = abs(th2n(-1 / tau2) - cmath.sqrt(-1j * tau2) * th4n(tau2))
checks['E4 theta_2(-1/tau) = sqrt(-i tau) theta_4(tau) (the -1 sector swap)'] = bool(sw < 1e-10)

# ================= F : boundary + the split bookkeeping =================
r_c = 1.0 / np.sqrt(2.0)
thetas = np.linspace(0, 2 * np.pi, 500)
lam_arr = np.array(cusp)[:, np.newaxis]
mins = {}
for label, r in [('inside', r_c / phi_f), ('circle', r_c), ('outside', phi_f * r_c)]:
    u = r * np.exp(-1j * thetas)[np.newaxis, :]
    P = 1.0 - lam_arr * u + 2.0 * u * u
    mins[label] = float(np.exp(np.min(np.sum(np.log(np.abs(P)), axis=0))))
checks['F1 boundary-only: circle min < inside AND outside; both > 0'] = bool(
    mins['circle'] < mins['inside'] and mins['circle'] < mins['outside'] and
    mins['inside'] > 0 and mins['outside'] > 0)
data['ihara_mins'] = {k: float(v) for k, v in mins.items()}
checks['F2 the two splits of 15 from one eigendata: 1+14 (photon/matter) and 8+7 (Krein)'] = bool(
    (1 + len(cusp) == 15) and (n_plus + n_minus == 15) and
    (n_plus, n_minus) == (8, 7))

# ================= G : transfer scaffold at p in {43, 61} =================
scaffold_ok = True
scaff = {}
for pl in [43, 61]:
    BMl = BrandtModule(pl)
    nl = BMl.dimension()
    idl = BMl.right_ideals()
    wl = [Integer(x) for x in BMl.monodromy_weights()]
    Nl = [QQ(I.norm()) for I in idl]
    repl = [[None] * nl for _ in range(nl)]
    drepl = [[None] * nl for _ in range(nl)]
    dets = set()
    for i in range(nl):
        for j in range(nl):
            L = idl[i].multiply_by_conjugate(idl[j])
            bb = L.basis()
            G = matrix(QQ, 4, 4,
                       lambda k, l: (bb[k] * bb[l].conjugate()).reduced_trace() / 2)
            Gs = G / (Nl[i] * Nl[j])
            dets.add(Gs.det())
            repl[i][j] = [int(x) for x in QuadraticForm(
                ZZ, matrix(ZZ, 2 * Gs)).representation_number_list(NMAX)]
            Dg = (QQ(pl) / 4) * Gs.inverse()
            drepl[i][j] = [int(x) for x in QuadraticForm(
                ZZ, matrix(ZZ, 2 * Dg)).representation_number_list(NMAX)]
    Wl = BMl.hecke_matrix(pl)
    perml = all(sorted(Wl[i, jj] for jj in range(nl)) == [0] * (nl - 1) + [1]
                for i in range(nl))
    pil = [int(next(jj for jj in range(nl) if Wl[i, jj] == 1)) for i in range(nl)]
    hl = Integer(QuadraticField(-pl, 'a').class_number())
    m8 = pl % 8
    if m8 == 7:   tr_ok = (Wl.trace() == hl)
    elif m8 == 3: tr_ok = (Wl.trace() == 2 * hl)
    else:         tr_ok = (2 * Wl.trace() == hl)
    ok = (len(dets) == 1 and next(iter(dets)) == QQ(pl**2) / 16 and
          Wl * Wl == identity_matrix(nl) and perml and tr_ok and
          all(drepl[i][j] == repl[pil[i]][j] for i in range(nl) for j in range(nl)))
    scaffold_ok = scaffold_ok and ok
    scaff[int(pl)] = {'H': int(nl), 'trace_W': int(Wl.trace()), 'h': int(hl),
                      'p_mod_8': int(m8), 'ok': bool(ok)}
checks['G1 scaffold at p in {43, 61}: genus p^2/16, W_p + class-number branch, one-sided dual'] = bool(scaffold_ok)
data['scaffold'] = scaff

# ================= report =================
print("=" * 78)
print(" 73_keystone_confluence_certificate  --  one object, one run, p = 167")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  eigenvalues:", ", ".join("%+.4f" % v for v in evals))
print("  Krein (n+, n-) = (%d, %d)   tr J = %.2e + 1" % (n_plus, n_minus,
                                                         float(np.trace(J)) - 1.0))
print("  |S| = S J eigs min:", min(data['SJ_eigs']))
print("  Ihara mins (in/circle/out):", mins['inside'], mins['circle'], mins['outside'])
print("  Poisson max rel err:", data['poisson_max_rel_err'])
print("  scaffold:", scaff)
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "73_keystone_confluence_certificate.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=int)
print("saved -> _out/73_keystone_confluence_certificate.json")
