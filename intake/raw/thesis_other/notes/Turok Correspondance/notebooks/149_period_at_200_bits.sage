# Turok notebook 149 (2026-09-07) — copy of thesis receipt `05_brandt_hamiltonian/sage/32_period_at_200_bits.sage`; outputs in _out/ under this notebook's name.
# 149_period_at_200_bits.sage (2026-09-07)
# Receipt 31 gave Omega_eigen = covol(Lambda^+) = 16.3963530269898 for the golden surface A_f at 167,
# and Omega_eigen/sqrt5 matched the BSD ratio L'L'/Reg = 7.3326719902867 of Ch7 7.3.1b Link 3b to the
# precision of the quoted inputs.  This receipt (a) redoes the period at 200 bits, (b) verifies the
# sqrt5 as the different of Q(sqrt5): the integral differential lattice is d^{-1} f, whose change of
# basis from the eigen-differentials (f^sigma1, f^sigma2) has determinant -1/sqrt5, (c) writes Omega to
# _out/32_omega.gp for the PARI companion 32a_bsd_ratio_vs_period.gp.
# Hypotheses registered before the run:
#   H1 Omega at 200 bits agrees with receipt 31's 96-bit value to ~28 digits           predict HOLDS
#   H2 Tr(a_n/sqrt5) and Tr(phi a_n/sqrt5) are integers for all n (integral forms)     predict HOLDS
#   H3 the change of basis determinant from (f^s1, f^s2) to that Z-basis is -1/sqrt5   predict HOLDS
#   H4 Omega/sqrt5 = 7.33267199... = the Link 3b ratio                                 predict HOLDS
# ETA: mfcoefs(~42500) ~ 30 s; 30 generators x 42500 terms x 2 places at 200 bits ~ 3-6 min.
# output: _out/149_period_at_200_bits.txt / .json / .jsonl ; _out/32_omega.gp
import json, os, time

os.makedirs("_out", exist_ok=True)
JL = open("_out/149_period_at_200_bits.jsonl", "a")
lines = []
def P(s=""):
    print(s); lines.append(str(s))
def ck(tag, obj):
    JL.write(json.dumps({"t": time.strftime("%H:%M:%S"), "tag": tag, "data": obj}, default=str) + "\n"); JL.flush()

PREC = 200
RF = RealField(PREC); CF = ComplexField(PREC)
TWOPI = 2 * RF.pi()
out = {}
t_start = time.time()
N = 167

P("HYPOTHESES (registered before the run)")
P("  H1 Omega at 200 bits agrees with receipt 31 to ~28 digits          predict HOLDS")
P("  H2 Tr(a_n/sqrt5), Tr(phi a_n/sqrt5) integral for all n             predict HOLDS")
P("  H3 change of basis determinant to that Z-basis is -1/sqrt5         predict HOLDS")
P("  H4 Omega/sqrt5 equals the Link 3b ratio 7.3326719902867            predict HOLDS")
P("")

def numterms(d, Nn, eps, prec):
    mu_dN = (-TWOPI / d / RF(Nn).sqrt()).exp()
    return ZZ((((1 - mu_dN) * RF(2)**(-prec) / ((abs(RF(eps) - 1) + 2) * RF(3).sqrt())).log()
               / mu_dN.log()).ceil())

def period_of(Mmat, Nn, coeffs, eps, prec=PREC):
    a, b, cN, d = Mmat[0][0], Mmat[0][1], Mmat[1][0], Mmat[1][1]
    c = cN // Nn
    if d == 0:
        return CF(0)
    if d < 0:
        b, c, d = -b, -c, -d
    d = ZZ(d); b = ZZ(b); c = ZZ(c)
    mu_N = (-TWOPI / RF(Nn).sqrt()).exp()
    mu_dN = (-TWOPI / d / RF(Nn).sqrt()).exp()
    zeta = [CF(0, TWOPI * k / d).exp() for k in range(d)]
    T = min(numterms(d, Nn, eps, prec), len(coeffs) - 1)
    tot = CF(0); pw_N = mu_N; pw_dN = mu_dN; e = RF(eps)
    for n in range(1, T + 1):
        an = coeffs[n]
        if an != 0:
            tot += (an / n) * ((e - 1) * pw_N + pw_dN * (zeta[(n * b) % d] - e * zeta[(n * c) % d]))
        pw_N *= mu_N; pw_dN *= mu_dN
    return tot

def lattice_from_vectors(vecs, g, tol=1e-20, maxden=10**5):
    rows = [vector(RF, [z.real() for z in v] + [z.imag() for z in v]) for v in vecs]
    n = 2 * g
    from itertools import combinations
    best, bidx = None, None
    for comb in combinations(range(len(rows)), n):
        dd = abs(matrix(RF, [rows[i] for i in comb]).det())
        if best is None or dd > best:
            best, bidx = dd, comb
    Bm = matrix(RF, [rows[i] for i in bidx]); Binv = Bm.inverse()
    coeff = []
    for r in rows:
        q = []
        for z in r * Binv:
            qq = QQ(z.nearby_rational(max_denominator=maxden))
            if abs(RF(qq) - z) > tol:
                return None, None
            q.append(qq)
        coeff.append(q)
    Cm = matrix(QQ, coeff)
    den = lcm([QQ(z).denominator() for row in coeff for z in row])
    Hn = matrix(ZZ, den * Cm).hermite_form(include_zero_rows=False)
    assert Hn.nrows() == n
    return (matrix(QQ, Hn) / den) * Bm, Cm

# --------------------------------------------------------- coefficients
gens = [g.matrix() for g in Gamma0(N).generators()]
dmax = max(abs(g[1, 1]) for g in gens)
pari.allocatemem(6 * 10**9, silent=True)
mf = pari.mfinit([N, 2], 0)
fg = [F for F in pari.mfeigenbasis(mf) if pari.poldegree(pari.mfparams(F)[3]) == 2][0]
Tneed = numterms(dmax, N, 1, PREC)
P("  #generators %d ; max |d| %d ; terms at %d bits = %d" % (len(gens), dmax, PREC, Tneed))
t0 = time.time(); cp_all = pari.mfcoefs(fg, int(Tneed))
P("  mfcoefs(%d) in %.1f s" % (Tneed, time.time() - t0))
phi = (1 + RF(5).sqrt()) / 2
places = [("sigma1 (a_2 -> -phi)", -1 / phi), ("sigma2 (a_2 -> 1/phi)", phi)]
eps = ZZ(-round(RF(pari.subst(pari.lift(cp_all[N]), 'y', pari(phi)))))
P("  a_167 = %d ; Fricke eps = %+d" % (-eps, eps))
coefs = {}
for nm, yv in places:
    t0 = time.time()
    coefs[nm] = [RF(0)] + [RF(pari.subst(pari.lift(cp_all[n]), 'y', pari(yv))) for n in range(1, int(Tneed) + 1)]
    P("  embedded %d coefficients at %-22s in %.1f s" % (Tneed, nm, time.time() - t0))
ck("coeffs", {"T": int(Tneed), "eps": int(eps)})

# --------------------------------------------------------- (2) the integral differential lattice
P("")
P("(2) THE INTEGRAL DIFFERENTIAL LATTICE IS d^{-1} f, AND ITS BASIS-CHANGE DETERMINANT IS -1/sqrt5")
r5 = RF(5).sqrt()
uv = []
for n in range(1, 201):
    s1 = coefs[places[0][0]][n]; s2 = coefs[places[1][0]][n]
    v = (s2 - s1) / r5                      # Tr(a_n / sqrt5) = phi-coefficient of a_n
    w = (phi * s2 + s1 / phi) / r5          # Tr(phi a_n / sqrt5)
    uv.append((v, w))
maxdev = max(max(abs(v - ZZ(round(v))), abs(w - ZZ(round(w)))) for v, w in uv)
P("  max |Tr(a_n/sqrt5) - nearest integer| and |Tr(phi a_n/sqrt5) - nearest integer|, n <= 200 : %s"
  % maxdev.str(digits=4))
P("  first ten (Tr(a_n/sqrt5), Tr(phi a_n/sqrt5)) : %s" % [(ZZ(round(v)), ZZ(round(w))) for v, w in uv[:10]])
Mb = matrix(RF, [[-1 / r5, 1 / r5], [(1 / phi) / r5, phi / r5]])
P("  change of basis (f^s1, f^s2) -> (g_1, g_2): %s ; det = %s ; -1/sqrt5 = %s"
  % ([[z.str(digits=12) for z in row] for row in Mb.rows()], Mb.det().str(digits=25), (-1 / r5).str(digits=25)))
out["integral_forms"] = {"max_integrality_dev": str(maxdev), "det": Mb.det().str(digits=30),
                         "minus_one_over_sqrt5": (-1 / r5).str(digits=30)}

# --------------------------------------------------------- (3) the periods and Omega
P("")
P("(3) THE PERIODS AT 200 BITS")
per = {nm: [] for nm, _ in places}
t0 = time.time()
for i, g in enumerate(gens):
    for nm, _ in places:
        per[nm].append(period_of([[g[0, 0], g[0, 1]], [g[1, 0], g[1, 1]]], N, coefs[nm], eps))
    if (i + 1) % 5 == 0:
        P("    ... %d/%d generators, %.1f s" % (i + 1, len(gens), time.time() - t0))
        ck("progress", {"done": int(i + 1), "elapsed": float(time.time() - t0)})
P("  done in %.1f s" % (time.time() - t0))
k1, k2 = places[0][0], places[1][0]
vecs = [(per[k1][i], per[k2][i]) for i in range(len(gens))]
Bm, Cm = lattice_from_vectors(vecs, 2, tol=1e-25, maxden=10**5)
assert Bm is not None
vol = abs(Bm.det())
Binv = Bm.inverse()
Cmat = matrix(ZZ, [[ZZ(round(z)) for z in vector(RF, [r[0], r[1], -r[2], -r[3]]) * Binv] for r in Bm.rows()])
Kp = (Cmat - identity_matrix(ZZ, 4)).left_kernel().basis()
Km = (Cmat + identity_matrix(ZZ, 4)).left_kernel().basis()
Lp = matrix(RF, [vector(RF, [QQ(z) for z in b]) * Bm for b in Kp])
covolplus = abs(matrix(RF, [[row[0], row[1]] for row in Lp]).det())
cinf = (matrix(ZZ, [list(b) for b in Km]).row_module(ZZ) /
        (identity_matrix(ZZ, 4) - Cmat).row_module(ZZ)).cardinality()
Omega_eigen = covolplus * cinf
Omega_int = Omega_eigen / r5
P("  covolume of Lambda in R^4        = %s" % vol.str(digits=30))
P("  conjugation matrix C             = %s ; C^2 = I : %s" % (Cmat.list(), Cmat * Cmat == identity_matrix(ZZ, 4)))
P("  rank Lambda^+ / Lambda^-         = %d / %d" % (len(Kp), len(Km)))
P("  covol(Lambda^+) (eigen-basis)    = %s" % covolplus.str(digits=30))
P("  c_infty = |ker(1+C)/im(1-C)|     = %d" % cinf)
P("  Omega_eigen = c_infty covol      = %s" % Omega_eigen.str(digits=30))
P("  Omega = Omega_eigen / sqrt5      = %s   <-- the real period in the integral differential basis"
  % Omega_int.str(digits=30))
P("  receipt 31 at 96 bits gave Omega_eigen = 16.3963530269898280")
P("  Link 3b's ratio L'L'/Reg (kappa=1) = 7.3326719902867 ; difference = %s"
  % (Omega_int - RF("7.3326719902867")).abs().str(digits=6))
open("_out/32_omega.gp", "w").write("omega_eigen = %s;\nomega_int = %s;\n"
                                    % (Omega_eigen.str(digits=45), Omega_int.str(digits=45)))
out["omega"] = {"covol_R4": vol.str(digits=40), "covol_plus": covolplus.str(digits=40),
                "c_infty": int(cinf), "Omega_eigen": Omega_eigen.str(digits=40),
                "Omega_int": Omega_int.str(digits=40),
                "conjugation": [int(z) for z in Cmat.list()],
                "periods_sigma1": [str(z) for z in per[k1]], "periods_sigma2": [str(z) for z in per[k2]]}
ck("omega", out["omega"])
P("")
P("  total elapsed %.1f s" % (time.time() - t_start))
open("_out/149_period_at_200_bits.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/149_period_at_200_bits.json", "w"), indent=1)
JL.close()
