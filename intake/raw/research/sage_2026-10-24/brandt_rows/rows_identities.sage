# Stage 2 (steps 1-2): exact row-family identities and the photon/cusp split.  Usage: sage rows_identities.sage p
# Reads data_<p>.json (rows_data.sage). Rows: chi_r(x_k) = omega^(r k), r = 0 (trivial), 1 (eta), 2 (eta-bar),
# on the sorted CM cells x_0 < x_1 < x_2 (Pic(O_6) = Z/3 acts simply transitively on them).
# P_r = sum_k chi_r(x_k) e_{x_k};  <P_r, M(n) P_s> = sum_{a,b} conj(chi_r(a)) chi_s(b) M(n)_{ab}, exact in Z[omega].
# Inner product (Eichler): <f, g> = f^* diag(u) g in the coordinates where M(n) = diag(u) T(n) (T(n) = Brandt
# operator, self-adjoint for this product); photon vector v = (1/u_b), T(n) v = sigma'(n) v,
# sigma'(n) = sigma_1(n / p^{v_p(n)}); <v, v> = sum 1/u_b = (p-1)/24.
# Output: rows_<p>.npz (pairings, cusp parts, dual candidates) and log lines for RESULTS.md.
import sys, json, math
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1])
d = json.load(open("data_%d.json" % p))
NMAX, Nwin, xs, units, NCOL = d["NMAX"], d["window"], d["CM"], d["units"], d["NCOL"]
assert len(xs) == 3 and len(set(xs)) == 3, "cell set is not 3 distinct classes: %s" % xs
M = np.array(d["M"], dtype=np.int64)            # (NMAX+1, 3, 3)
mass = QQ(d["mass"]); assert mass == QQ(p - 1) / 24
def say(*a): print("[p=%d]" % p, *a)
say("cells %s, units %s, window N = %d, NMAX = %d" % (xs, [units[a] for a in xs], Nwin, NMAX))

# ---- exact pairings in Z[omega]: value = X + Y*omega
def pair_exact(r, s, perm=(0, 1, 2)):
    # <P_r, M P_s o perm>: coefficient of e_{x_b} in the right vector is chi_s(x_{perm[b]})
    c = np.zeros((NMAX + 1, 3), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            k = (-r * a + s * perm[b]) % 3
            c[:, k] += M[:, a, b]
    return c[:, 0] - c[:, 2], c[:, 1] - c[:, 2]
w = complex(-0.5, math.sqrt(3) / 2)
G = {}; Gx = {}
for r in range(3):
    for s in range(3):
        X, Y = pair_exact(r, s); Gx[(r, s)] = (X, Y); G[(r, s)] = X + Y * w
for r in range(3):
    assert np.all(Gx[(r, r)][1] == 0), "diagonal pairing not rational"
say("diagonal pairings G_r(n) are rational integers for all n <= NMAX (exact): True")
say("G_eta == G_etabar for all n <= NMAX (exact): %s" % bool(np.all(Gx[(1, 1)][0] == Gx[(2, 2)][0])))

# ---- reference sequences
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(NMAX)
aeta = [0] * (NMAX + 1)
for dd in range(1, NMAX + 1):
    mu = moebius(dd)
    if mu == 0: continue
    for m in range(1, NMAX // dd + 1): aeta[dd * m] += mu * zl[m - 1]
zK = [0] + [sum(kronecker(-3, e) for e in divisors(n)) for n in range(1, NMAX + 1)]   # zeta_{Q(omega)} = L(eta_0)
zK6 = [zK[n] if gcd(n, 6) == 1 else 0 for n in range(NMAX + 1)]                       # Euler factors at 2, 3 removed
def first_fail(seq, ref, start=1):
    for n in range(start, NMAX + 1):
        if int(seq[n]) != int(ref[n]): return n
    return None
ff = {}
for r in (1, 2):
    ff[r] = first_fail(Gx[(r, r)][0], [6 * a for a in aeta])
    say("row %d: G_r(n) = 6 a_eta(n) [a_eta from zeta_{Q(2^(1/3))}/zeta] exactly for 1 <= n < %s (window N = %d); "
        "next failures: %s" % (r, ff[r], Nwin, [n for n in range(1, NMAX + 1) if int(Gx[(r, r)][0][n]) != 6 * int(aeta[n])][:8]))
# the class-sum theta: 3 * sum over the reduced forms Q of disc -108 of r_Q(n) (Pic(O_6) acts on 3 cells)
forms = BinaryQF_reduced_representatives(-108, primitive_only=True)
say("reduced primitive forms of disc -108: %s" % [str(q) for q in forms])
cls = [0] * (NMAX + 1)
for q in forms:
    a_, b_, c_ = q[0], q[1], q[2]
    Y = int(math.isqrt(4 * a_ * NMAX // (4 * a_ * c_ - b_ * b_))) + 2
    for y in range(-Y, Y + 1):
        X = int(math.isqrt(int(NMAX // a_))) + abs(b_ * y) // (2 * a_) + 2
        for x in range(-X, X + 1):
            v = a_ * x * x + b_ * x * y + c_ * y * y
            if 0 < v <= NMAX: cls[v] += 3
fcls = first_fail(Gx[(0, 0)][0], cls)
say("row 0 (trivial): G_0(n) = 3 sum_Q r_Q(n) (class-sum theta of disc -108) exactly for 1 <= n < %s (window N = %d)" % (fcls, Nwin))
# the same check for eta: sum_Q conj(eta(Q)) r_Q(n) is the twisted theta (not used further)
# Euler factors of G_0/6 against zeta_K on the window: Dirichlet quotient
q_ = [0.0] * (Nwin + 1); g6 = [float(Gx[(0, 0)][0][n]) / 6 for n in range(Nwin + 1)]
q_[1] = 1.0
for n in range(2, Nwin + 1):
    q_[n] = g6[n] - sum(q_[e] * zK[n // e] for e in divisors(n)[:-1])
say("Dirichlet quotient (G_0/6) / zeta_K on n < N, nonzero terms: %s" % [(n, q_[n]) for n in range(1, Nwin + 1) if abs(q_[n]) > 1e-12])
f0 = first_fail(Gx[(0, 0)][0], [6 * a for a in zK]); f06 = first_fail(Gx[(0, 0)][0], [6 * a for a in zK6])
say("row 0 (trivial): G_0(n) = 6 sum_{d|n} chi_-3(d) [zeta_{Q(omega)} = L(eta_0)] exactly for n < %s; "
    "failures: %s" % (f0, [n for n in range(1, NMAX + 1) if int(Gx[(0, 0)][0][n]) != 6 * int(zK[n])][:8]))
say("row 0 vs the 2,3-removed zeta_K (0 at gcd(n,6) > 1): first failure n = %s" % f06)
cross_first = {}
for r in range(3):
    for s in range(3):
        if r == s: continue
        X, Y = Gx[(r, s)]
        nz = [n for n in range(1, NMAX + 1) if int(X[n]) != 0 or int(Y[n]) != 0]
        cross_first[(r, s)] = nz[0] if nz else None
say("cross pairings <P_r, M(n) P_s>, r != s: first nonzero n = %s" % {"%d%d" % k: v for k, v in cross_first.items()})
# small-n table
say("table n: G_0, 6 zK, G_eta, 6 a_eta, cross01 (X,Y)")
for n in list(range(1, 13)) + [Nwin - 1, Nwin, Nwin + 1, 2 * Nwin, 3 * Nwin]:
    say("  n=%d: %d %d %d %d (%d,%d)" % (n, Gx[(0, 0)][0][n], 6 * zK[n], Gx[(1, 1)][0][n], 6 * aeta[n],
                                         Gx[(0, 1)][0][n], Gx[(0, 1)][1][n]))

# ---- independent column check: photon eigenvector, sum_b M(n)_{ab}/u_b = sigma'(n) for a in the cells
uinv = np.array([QQ(1) / u for u in units])
bad = []
for a in sorted(set(xs)):
    col = d["Mcol"][str(a)]
    for n in range(1, NCOL + 1):
        if sum(QQ(col[n][b]) / units[b] for b in range(len(units))) != sigma(n, 1): bad.append((a, n))
    # and the CM block of the columns equals the CM-pair data
    for n in range(NCOL + 1):
        for k, b in enumerate(xs):
            assert int(col[n][b]) == int(M[n, xs.index(a), k])
say("photon check: sum_b M(n)_{ab}/u_b = sigma_1(n) for a in cells, 1 <= n <= %d: %s" % (NCOL, "exact, all" if not bad else bad[:5]))
# Hecke relation from columns: <T(m)P_r, T(n)P_s> = sum_b conj((M(m)P_r)_b) (M(n)P_s)_b / u_b
#   vs sum_{d | (m,n)} d <P_r, M(mn/d^2) P_s>   (m, n coprime to p)
Hc = len(units)
Mc = np.zeros((NCOL + 1, Hc, 3), dtype=complex)
for k, a in enumerate(xs):
    col = np.array(d["Mcol"][str(a)], dtype=float)  # (NCOL+1, H)
    Mc[:, :, k] = col
chi = [np.array([w ** (r * k) for k in range(3)]) for r in range(3)]
uin = np.array([1.0 / u for u in units])
maxdev = 0.0; worst = None
for r in range(3):
    for s in range(3):
        TP_r = Mc @ chi[r]; TP_s = Mc @ chi[s]   # (NCOL+1, H)
        for m in range(1, 31):
            for n in range(1, 31):
                lhs = np.sum(np.conj(TP_r[m]) * TP_s[n] * uin)
                rhs = sum(dd * G[(r, s)][m * n // dd ** 2] for dd in divisors(gcd(m, n)))
                dev = abs(lhs - rhs)
                if dev > maxdev: maxdev, worst = dev, (r, s, m, n)
say("Hecke relation <T(m)P_r, T(n)P_s> = sum_{d|(m,n)} d <P_r, T(mn/d^2) P_s>, all r, s, m, n <= 30: "
    "max |dev| = %.2e (worst %s)" % (maxdev, worst))

# ---- step 2: photon / cusp split
sig = np.array([0.0] + [float(sigma(n // p ** valuation(n, p), 1)) for n in range(1, NMAX + 1)])
dn = np.array([0.0] + [float(number_of_divisors(n)) for n in range(1, NMAX + 1)])
nn = np.arange(NMAX + 1, dtype=float)
massf = float(mass)
cusp = {}; cm = {}; ratio = {}
for r in range(3):
    PP = float(sum(units[a] for a in xs))                        # <P_r, P_r> = sum u_a |chi|^2
    sP = 9.0 if r == 0 else 0.0                                   # |<v, P_r>|^2 = |sum_a P_a|^2, exact
    phot = sig * sP / massf
    cusp[r] = G[(r, r)].real - phot
    cm[r] = PP - sP / massf
    rho = np.abs(cusp[r][1:]) / (dn[1:] * np.sqrt(nn[1:]) * cm[r])
    rho2 = rho.copy(); rho2[0] = 0.0                                # n = 1 is the identity: ratio 1
    k = int(np.argmax(rho2)); ratio[r] = (float(rho2[k]), k + 1)
    say("row %d: <P,P> = %g, photon weight |<v,P>|^2/<v,v> = %.10g, cusp mass = %.12g; "
        "max_{2<=n<=%d} |cusp(n)|/(d(n) sqrt(n) cuspmass) = %.4f at n = %d; violations: %d" % (
            r, PP, sP / massf, cm[r], NMAX, ratio[r][0], ratio[r][1], int(np.sum(rho > 1 + 1e-12))))
    # windowed maxima
    for lim in (Nwin, 4 * Nwin, NMAX):
        say("    max ratio over 2 <= n <= %d: %.4f" % (lim, float(np.max(rho2[:lim]))))
say("cusp(0): photon constant check G_0(0) - 9*mass/mass = %g (theta constant term of the cusp part)" % (
    float(G[(0, 0)][0].real) - 9.0))
# dual candidates: W permutes the cells, fixing x_f and swapping the other two
duals = {}
for f in range(3):
    o = [i for i in range(3) if i != f]
    perm = [0, 0, 0]; perm[f] = f; perm[o[0]] = o[1]; perm[o[1]] = o[0]
    for r in range(3):
        X, Y = pair_exact(r, r, perm)
        duals["D_f%d_r%d" % (f, r)] = X + Y * w
np.savez_compressed("rows_%d.npz" % p, G=np.array([[G[(r, s)] for s in range(3)] for r in range(3)]),
         cusp=np.array([cusp[r] for r in range(3)]), cm=np.array([cm[r] for r in range(3)]),
         aeta=np.array([float(a) for a in aeta]), zK=np.array([float(a) for a in zK]), cls=np.array([float(a) for a in cls]), sig=sig, dn=dn,
         window=Nwin, NMAX=NMAX, p=p, **duals)
say("wrote rows_%d.npz" % p)
