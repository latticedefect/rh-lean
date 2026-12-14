# horizon_free_energy (2026-12-14). Tom: "put it all in the tree".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_horizon_free_energy/RUN.md):
#   QUESTION: Do the statements of RH.HorizonFreeEnergy hold numerically on a grid of d (including non-integer d), rho,
#   lambda, on random rational matrices, on Kerr holes (lambda/4, sqrt(q)/2) and on Myers-Perry parameters (mu, a, b)?
#   Do the thesis's table rows (Ch 6 l.283-289) follow from the horizon equation 1 - x t + 2 t^2 = 0, and does
#   det(I - uB) = det(I - tB + 2t^2)/(1 + 2t^2)^15 (l.296) hold on Sage's Brandt matrix B_2(167), with Perron value 3?
#   HYPOTHESIS: every identity holds to 1e-30 (mpmath) or exactly (QQ); the table entries agree to the printed digits;
#   B_2(167) has size 15, row sums 3, and the determinant identity is exact.
#   REFUTES: any identity off by more than 1e-30 or not exact; any table entry off in a printed digit; B_2(167) not of
#   size 15 or Perron value not 3. Stop: the same, for any check tagged with a Lean name.
# Run: sage -python compute/sage/horizon_free_energy/horizon_free_energy.py > compute/receipts/2026-12-14_horizon_free_energy/log.txt
import random
import time

import mpmath as mp
from sage.all import QQ, AA, BrandtModule, identity_matrix, matrix, PolynomialRing, var, sqrt, diff, factor, expand

mp.mp.dps = 40
T0 = time.time()
TOL = mp.mpf("1e-30")
random.seed(20261214)
FAILS = []


def check(tag, ok, detail=""):
    if not ok:
        FAILS.append((tag, detail))
    print(f"  [{'ok' if ok else 'FAIL'}] {tag} {detail}")


def degree(d):
    return d / (d - 2)


def hecke(d, rho):
    return (d * rho + (d - 2) / rho) / (d - 2)


def free_energy(d, rho):
    return rho ** (d - 2) * (1 - rho ** 2)


def off_shell(d, lam, rho):
    return (rho ** (d - 2) + rho ** d) / (d - 2) - lam * rho ** (d - 1) / (d - 1)


def rapidity(q):
    return mp.log(q) / 2


# --------------------------------------------------------------------------------------------------------------------
print("== 1. The off-shell free energy F(rho; lam) = (rho^(d-2) + rho^d)/(d-2) - lam rho^(d-1)/(d-1)")
print("-- symbolic (Sage), as in the readers' checks.py section 2")
d_, r_, l_ = var('d rho lam', domain='positive')
qd = d_ / (d_ - 2)
F = (r_ ** (d_ - 2) + r_ ** d_) / (d_ - 2) - l_ * r_ ** (d_ - 1) / (d_ - 1)
check("hasDerivAt_offShell (symbolic)", bool((diff(F, r_) - r_ ** (d_ - 3) * (1 - l_ * r_ + qd * r_ ** 2)).simplify_full() == 0))
check("offShell_hecke (symbolic)",
      bool((F.subs(lam=qd * r_ + 1 / r_) - r_ ** (d_ - 2) * (1 - r_ ** 2) / ((d_ - 1) * (d_ - 2))).simplify_full() == 0))
check("offShell_photon (symbolic)", bool((F.subs(lam=qd + 1) - r_ ** (d_ - 2) * (1 - r_) ** 2 / (d_ - 2)).simplify_full() == 0))
check("hasDerivAt_offShell_edge (symbolic)",
      bool((diff(F, r_).subs(lam=2 * sqrt(qd)) - r_ ** (d_ - 3) * (1 - sqrt(qd) * r_) ** 2).simplify_full() == 0))
H_ = var('H')
check("offShell_mass_sub_heat_entropy (symbolic)",
      bool(((d_ - 1) * (d_ - 2) * F.subs(lam=H_ / (d_ - 2)) - ((d_ - 1) * (r_ ** d_ + r_ ** (d_ - 2)) - H_ * r_ ** (d_ - 1))).simplify_full() == 0))

print("-- numerical grid, 40 digits")
DS = [mp.mpf("2.5"), mp.mpf(3), mp.mpf(4), mp.mpf(5), mp.mpf("7.3"), mp.mpf(10)]
worst = {k: mp.mpf(0) for k in ["deriv", "onshell", "photon", "edge", "MTS", "stationary"]}
for d in DS:
    q = degree(d)
    rhos = [mp.mpf("0.1"), mp.mpf("0.5"), 1 / mp.sqrt(q), mp.mpf(1), mp.mpf("2.7")]
    lams = [mp.mpf("0.3"), 2 * mp.sqrt(q), q + 1, mp.mpf("5.1")]
    for rho in rhos:
        for lam in lams:
            num = mp.diff(lambda x: off_shell(d, lam, x), rho)
            worst["deriv"] = max(worst["deriv"], abs(num - rho ** (d - 3) * (1 - lam * rho + q * rho ** 2)))
        worst["onshell"] = max(worst["onshell"], abs(off_shell(d, hecke(d, rho), rho) - free_energy(d, rho) / ((d - 1) * (d - 2))))
        worst["photon"] = max(worst["photon"], abs(off_shell(d, q + 1, rho) - rho ** (d - 2) * (1 - rho) ** 2 / (d - 2)))
        e = mp.diff(lambda x: off_shell(d, 2 * mp.sqrt(q), x), rho)
        worst["edge"] = max(worst["edge"], abs(e - rho ** (d - 3) * (1 - mp.sqrt(q) * rho) ** 2))
        Hh = mp.mpf("3.7")
        worst["MTS"] = max(worst["MTS"], abs((d - 1) * (d - 2) * off_shell(d, Hh / (d - 2), rho)
                                             - ((d - 1) * (rho ** d + rho ** (d - 2)) - Hh * rho ** (d - 1))))
        # stationary at the horizon: F'(rho; hecke d rho) = 0
        worst["stationary"] = max(worst["stationary"], abs(mp.diff(lambda x: off_shell(d, hecke(d, rho), x), rho)))
for k, v in worst.items():
    check(f"grid {k}", v < TOL, f"max error {mp.nstr(v, 3)}")
# double zero at Hawking-Page and monotone below the edge
for d in DS:
    q = degree(d)
    f1 = off_shell(d, q + 1, mp.mpf(1))
    s1 = mp.diff(lambda x: off_shell(d, q + 1, x), 1)
    check(f"d={mp.nstr(d, 3)} photon F(1), F'(1) (offShell_photon_eq_zero_iff, hasDerivAt_offShell_photon_one)",
          abs(f1) < TOL and abs(s1) < TOL, f"{mp.nstr(f1, 3)}, {mp.nstr(s1, 3)}")
    xs = [mp.mpf(k) / 50 for k in range(1, 251)]
    for lam, label, expect in [(mp.mpf("0.3"), "lam=0.3", True), (2 * mp.sqrt(q), "lam=2sqrt q", True),
                               (2 * mp.sqrt(q) * mp.mpf("1.05"), "lam=1.05*2sqrt q", False)]:
        vals = [off_shell(d, lam, x) for x in xs]
        mono = all(vals[i] <= vals[i + 1] for i in range(len(vals) - 1))
        check(f"d={mp.nstr(d, 3)} {label}: monotone on the grid = {mono} (offShell_monotoneOn; expected {expect})", mono == expect)
# AdS5 Landau function
for rho in [mp.mpf("0.2"), mp.mpf("0.9"), mp.mpf(2)]:
    for lam in [mp.mpf(3), mp.mpf("2.5")]:
        lhs = mp.mpf(3) / 2 * off_shell(4, lam, rho)
        rhs = mp.mpf(3) / 4 * rho ** 2 - lam / 2 * rho ** 3 + mp.mpf(3) / 4 * rho ** 4
        check(f"offShell_ads5 rho={mp.nstr(rho, 3)} lam={mp.nstr(lam, 3)}", abs(lhs - rhs) < TOL)
    check(f"offShell_ads5_photon rho={mp.nstr(rho, 3)}",
          abs(mp.mpf(3) / 2 * off_shell(4, 3, rho) - mp.mpf(3) / 4 * (rho * (1 - rho)) ** 2) < TOL)

# --------------------------------------------------------------------------------------------------------------------
print("\n== 2. The horizon variable u = 1/hecke = rho/(1 + q rho^2), exact over QQ")
R = PolynomialRing(QQ, 'X')
for d in [QQ(4), QQ(3), QQ(6), QQ(5) / 2]:
    q = d / (d - 2)
    for n in [3, 5]:
        B = matrix(QQ, n, n, [random.randint(-4, 4) for _ in range(n * n)])
        I = identity_matrix(QQ, n)
        for rho in [QQ(1) / 3, QQ(2) / 7, QQ(5) / 4]:
            h = q * rho + 1 / rho
            u = 1 / h
            ok_u = (u == rho / (1 + q * rho ** 2))
            lhs = (I - u * B).det()
            pencil = (I - rho * B + q * rho ** 2 * I).det()
            ok_det = lhs == pencil / (1 + q * rho ** 2) ** n
            ok_char = pencil == rho ** n * B.charpoly()(h)
            lam = QQ(7) / 5
            ok_mode = (1 - lam / h) == (1 - lam * rho + q * rho ** 2) / (1 + q * rho ** 2)
            if not (ok_u and ok_det and ok_char and ok_mode):
                check(f"d={d} n={n} rho={rho}", False)
    print(f"  d = {d} (q = {q}): inv_hecke, mode_factor, det_horizon_variable, det_pencil_eq_charpoly exact on n = 3, 5, three rho")
# product over eigenvalues on a symmetric matrix (det_pencil_eq_prod)
Bs = matrix(QQ, 4, 4, [random.randint(-3, 3) for _ in range(16)])
Bs = Bs + Bs.transpose()
eig = Bs.charpoly().roots(AA)
for rho in [QQ(1) / 3, QQ(3) / 2]:
    q = QQ(2)
    lhs = (identity_matrix(QQ, 4) - rho * Bs + q * rho ** 2 * identity_matrix(QQ, 4)).det()
    prod = 1
    for (a, m) in eig:
        prod *= (1 - a * rho + q * rho ** 2) ** m
    check(f"det_pencil_eq_prod symmetric 4x4 rho={rho}", AA(lhs) == prod)

print("-- Brandt matrix B_2(167) (Sage BrandtModule)")
t0 = time.time()
Bm = BrandtModule(167).hecke_matrix(2).change_ring(QQ)
n = Bm.nrows()
rows = set(sum(Bm.row(i)) for i in range(n))
cp = Bm.charpoly()
print(f"  size {n}, row sums {sorted(rows)}, built in {time.time() - t0:.1f} s")
print(f"  charpoly factors: {factor(cp)}")
check("B_2(167) size 15", n == 15)
check("B_2(167) Perron value 3 = hecke 4 1 = q + 1 (row sums 3, 3 a root)", rows == {3} and cp(3) == 0)
check("critical hopping kappa_c = 1/3 = (d-2)/(2(d-1)) at d = 4 (critical_hopping)", QQ(1) / 3 == QQ(4 - 2) / (2 * (4 - 1)))
check("det(I - kappa_c B) = 0 (first zero of the Wilson determinant at kappa_c = 1/3)",
      (identity_matrix(QQ, 15) - QQ(1) / 3 * Bm).det() == 0)
for t in [QQ(1) / 3, QQ(2) / 7, QQ(1) / 10]:
    u = t / (1 + 2 * t ** 2)
    lhs = (identity_matrix(QQ, 15) - u * Bm).det()
    rhs = (identity_matrix(QQ, 15) - t * Bm + 2 * t ** 2 * identity_matrix(QQ, 15)).det() / (1 + 2 * t ** 2) ** 15
    check(f"thesis l.296 det(I - uB) = det(I - tB + 2t^2)/(1 + 2t^2)^15 at t = {t}", lhs == rhs)
# the photon's factor of the pencil (1 - t)(1 - 2t)
X = R.gen()
check("photon factor of the pencil: (1 - t)(1 - 2t) divides det(I - tB + 2t^2) (transfer_massless at q = 2)",
      ((identity_matrix(R, 15) - X * Bm.change_ring(R) + 2 * X ** 2 * identity_matrix(R, 15)).det()) % ((1 - X) * (1 - 2 * X)) == 0)

print("-- the thesis's table (Ch 6 l.283-289): roots of 1 - x t + 2 t^2 = 0, small t and large 1/(2t)")
rows_t = [("photon", "3", "1", "0.5"), ("alpha^-1", "137.035999084", "68.5107", "0.00729813"),
          ("muon", "206.7682827085", "103.3793", "0.00483656"), ("tau", "3477.2282753237", "1738.6139", "0.00028759")]
for name, xs_, big, small in rows_t:
    x = mp.mpf(xs_)
    disc = x ** 2 - 8
    t_small = (x - mp.sqrt(disc)) / 4
    t_large = (x + mp.sqrt(disc)) / 4
    digs_b = len(big.split(".")[1]) if "." in big else 0
    digs_s = len(small.split(".")[1]) if "." in small else 0
    ok_b = mp.nstr(t_large, 20, min_fixed=-30, max_fixed=30)
    rb = round(float(t_large), digs_b)
    rs = round(float(t_small), digs_s)
    check(f"{name}: x = {xs_}: large {mp.nstr(t_large, 12)} (thesis {big}), small {mp.nstr(t_small, 12)} (thesis {small})",
          rb == float(big) and rs == float(small))
    u = 1 / x
    check(f"{name}: t = u(1 + 2t^2) with u = 1/x (inv_hecke_ads5)", abs(t_small - u * (1 + 2 * t_small ** 2)) < TOL,
          f"t/u - 1 = {mp.nstr(t_small / u - 1, 6)}")
# electron anchor x = 1: complex pair, modulus 1/sqrt 2, cos^2 theta = 1/8
t_e = (1 + 1j * mp.sqrt(7)) / 4
t_e = mp.mpc(1, mp.sqrt(7)) / 4
check("electron anchor x = 1: 1 - t + 2t^2 = 0 at t = (1 + i sqrt 7)/4, |t| = 1/sqrt 2, cos^2 theta = 1/8",
      abs(1 - t_e + 2 * t_e ** 2) < TOL and abs(abs(t_e) - 1 / mp.sqrt(2)) < TOL
      and abs((t_e.real / abs(t_e)) ** 2 - mp.mpf(1) / 8) < TOL)

# --------------------------------------------------------------------------------------------------------------------
print("\n== 3. The Wilson fermion and the transfer, exact over QQ")
for d in [QQ(4), QQ(3), QQ(6)]:
    q = d / (d - 2)
    hp = q + 1
    for rho in [QQ(1), 1 / q, QQ(1) / 5, QQ(2) / 3, QQ(3) / 2, QQ(4)]:
        h = q * rho + 1 / rho
        mass = (1 / (1 / h) - 1 / (1 / hp)) / 2
        ok0 = (mass == 0) == (rho == 1 or rho == 1 / q)
        okpos = (mass > 0) == (rho < 1 / q or rho > 1)
        heat = d * rho + (d - 2) / rho
        okheat = mass == (heat - (2 * (d - 1))) / (2 * (d - 2))
        check(f"d={d} rho={rho}: wilson mass {mass} (zero_iff {ok0}, pos_iff {okpos}, heat {okheat})", ok0 and okpos and okheat)
    lam_ = var('lam_')
    for lam in [QQ(1), QQ(5) / 2, hp, QQ(7)]:
        T = matrix(QQ, [[lam, -q], [1, 0]])
        M = matrix(QQ, [[1, -lam / 2], [-lam / 2, q]])
        ok_inv = T.transpose() * M * T == q * M
        ok_det = M.det() == q - lam ** 2 / 4
        check(f"d={d} lam={lam}: T^T M T = q M, det M = q - lam^2/4 = {M.det()} (transfer_form_invariant, det_transferForm)",
              ok_inv and ok_det)
    for rho in [QQ(1) / 3, QQ(1), QQ(5) / 2]:
        h = q * rho + 1 / rho
        T = matrix(QQ, [[h, -q], [1, 0]])
        M = matrix(QQ, [[1, -h / 2], [-h / 2, q]])
        ok_det = M.det() == -((q * rho - 1 / rho) / 2) ** 2
        from sage.all import vector
        v1 = vector(QQ, [q * rho, 1]); v2 = vector(QQ, [1 / rho, 1])
        ok_eig = T * v1 == q * rho * v1 and T * v2 == (1 / rho) * v2
        check(f"d={d} rho={rho}: det M on the horizon = {M.det()} (det_transferForm_hecke), eigenvectors (transfer_eigen_horizon)",
              ok_det and ok_eig)
# degenerate exactly at rho = 1/sqrt q, numerically
for d in DS:
    q = degree(d)
    rho = 1 / mp.sqrt(q)
    h = hecke(d, rho)
    check(f"d={mp.nstr(d, 3)}: det M at rho = 1/sqrt q is {mp.nstr(q - h ** 2 / 4, 3)} (det_transferForm_hecke_eq_zero_iff)",
          abs(q - h ** 2 / 4) < TOL)
# elliptic below the bound: no real eigenvalue
for q, lam in [(2, mp.mpf("2.8")), (3, mp.mpf("-3.4")), (5, mp.mpf(0))]:
    disc = lam ** 2 - 4 * q
    check(f"q={q} lam={mp.nstr(lam, 3)}: disc {mp.nstr(disc, 4)} < 0, T has no real eigenvalue (transfer_no_real_eigen)", disc < 0)

# --------------------------------------------------------------------------------------------------------------------
print("\n== 4. The AdS radii are the reciprocals of the Kerr/CFT Frobenius pair")


def kerr_temps(q, lam):
    M = lam / 4
    a = mp.sqrt(q) / 2
    # Real.sqrt clamps a negative argument to 0, as RH.KerrComplexTime.D does (changed after the first run, see RUN.md)
    D = mp.sqrt(max(M ** 2 - a ** 2, 0))
    rp, rm = M + D, M - D
    return (rp + rm) / (4 * mp.pi * a), (rp - rm) / (4 * mp.pi * a)


for d in DS:
    q = degree(d)
    eta = rapidity(q)
    for lam in [2 * mp.sqrt(q), q + 1, 2 * mp.sqrt(q) + mp.mpf("0.37"), mp.mpf(9)]:
        # first run: `if lam ** 2 < 4 * q: continue`, which dropped the edge lam = 2 sqrt q by rounding for d != 3
        if lam ** 2 < 4 * q * (1 - TOL):
            continue
        tl, tr = kerr_temps(q, lam)
        al = mp.sqrt(q) * 2 * mp.pi * (tl + tr)
        be = mp.sqrt(q) * 2 * mp.pi * (tl - tr)
        rl, rs = 1 / be, 1 / al
        e1 = max(abs(hecke(d, rl) - lam), abs(hecke(d, rs) - lam))
        order = 0 < be <= mp.sqrt(q) * (1 + TOL) and mp.sqrt(q) * (1 - TOL) <= al
        chi_l = eta + mp.log(rl)
        chi_s = eta + mp.log(rs)
        e2 = max(abs(2 * mp.pi * tl - mp.cosh(chi_l)), abs(2 * mp.pi * tr - mp.sinh(chi_l)),
                 abs(2 * mp.pi * tl - mp.cosh(chi_s)), abs(2 * mp.pi * tr - abs(mp.sinh(chi_s))), abs(chi_s + chi_l))
        check(f"d={mp.nstr(d, 3)} lam={mp.nstr(lam, 6)}: hecke(1/beta), hecke(1/alpha) = lam (large_small_holes, err {mp.nstr(e1, 2)}); "
              f"0 < beta <= sqrt q <= alpha {order}; rapidities chi = {mp.nstr(chi_l, 6)}, small -chi (err {mp.nstr(e2, 2)})",
              e1 < TOL and order and e2 < TOL)
    coth = mp.cosh(eta) / mp.sinh(eta)
    tl, tr = kerr_temps(q, q + 1)
    check(f"d={mp.nstr(d, 3)}: coth eta = {mp.nstr(coth, 12)} = d - 1; photon T_R/T_L = {mp.nstr(tr / tl, 12)} = 1/(d-1) "
          f"(coth_rapidity_degree, photon_temp_ratio_dim)", abs(coth - (d - 1)) < TOL and abs(tr / tl - 1 / (d - 1)) < TOL)

# --------------------------------------------------------------------------------------------------------------------
print("\n== 5. Five-dimensional two-spin Myers-Perry, x = r^2")
x_, a_, b_, mu_ = var('x a b mu')
p = expand((x_ + a_ ** 2) * (x_ + b_ ** 2) - mu_ * x_)
check("mp5_eq_hecke (symbolic)", bool(p == x_ ** 2 - (mu_ - a_ ** 2 - b_ ** 2) * x_ + (a_ * b_) ** 2))
check("mp5_disc (symbolic)", bool(expand((mu_ - a_ ** 2 - b_ ** 2) ** 2 - 4 * a_ ** 2 * b_ ** 2 - (mu_ - (a_ + b_) ** 2) * (mu_ - (a_ - b_) ** 2)) == 0))
mism = 0
mism_pos = 0
tested = 0
for _ in range(4000):
    a = QQ(random.randint(-12, 12)) / 4
    b = QQ(random.randint(-12, 12)) / 4
    ext = (abs(a) + abs(b)) ** 2
    mu = ext + QQ(random.choice([-3, -2, -1, 0, 0, 0, 1, 2, 5])) / 8
    L = mu - a ** 2 - b ** 2
    Q = (a * b) ** 2
    poly = R([Q, -L, 1])
    roots = poly.roots(AA)
    allroots = []
    for r, m in roots:
        allroots += [r] * m
    real_nonneg = len(allroots) == 2 and all(r >= 0 for r in allroots)
    if real_nonneg != (ext <= mu):
        mism += 1
    if a * b != 0:
        pos = any(r > 0 for r in allroots)
        if pos != (ext <= mu):
            mism_pos += 1
    tested += 1
check(f"mp5_real_horizons_iff on {tested} rational (mu, a, b), a third at extremality", mism == 0, f"mismatches {mism}")
check("mp5_pos_root_iff (ab != 0) on the same set", mism_pos == 0, f"mismatches {mism_pos}")
ok_ext = True
for a, b in [(QQ(1), QQ(2)), (QQ(-3) / 2, QQ(1) / 2), (QQ(0), QQ(3))]:
    mu = (abs(a) + abs(b)) ** 2
    poly = R([(a * b) ** 2, -(mu - a ** 2 - b ** 2), 1])
    ok_ext = ok_ext and poly == (X - abs(a) * abs(b)) ** 2
check("mp5_extremal: at mu = (|a| + |b|)^2 the horizons meet at x = |a||b|", ok_ext)
# a = 0 edge: mu = b^2 gives the double root 0, no positive horizon (why mp5_pos_root_iff needs ab != 0)
a, b = QQ(0), QQ(3)
poly = R([0, -(b ** 2 - b ** 2), 1])
print(f"  a = 0, b = 3, mu = 9: roots {poly.roots(AA)} (real, nonnegative, none positive)")

print(f"\nwall time {time.time() - T0:.1f} s")
print(f"FAILS: {len(FAILS)}")
for f in FAILS:
    print("  ", f)
