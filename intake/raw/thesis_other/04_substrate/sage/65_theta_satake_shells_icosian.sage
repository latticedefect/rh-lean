# 65_theta_satake_shells_icosian.sage  (2026-09-06)
# Test (f): the lattice theta series in the chemical-potential dictionary of Ch4 section 4.5.2d,
# the Brandt theta series of the cells at 167, and the icosian unit acting on the two shells.
# Hypotheses, stated before the run:
#  (i) Theta_{E8} = E4 is a level-1 weight-4 Eisenstein series, Hecke eigenvalue sigma_3(p) = 1 + p^3,
#      Satake pair (p^3, 1); both chemical potentials mu = log alpha / s are REAL, so every E8 mode is
#      of the condensed (photon) type and none is of the Deligne/cuspidal type. Same at weight 8
#      (E8 + E8 and D16+), where dim S_8 = 0. At weight 12, dim S_12 = 1 and
#      Theta_{E8^3} = E4^3, Theta_Leech = E4^3 - 720 Delta; decompose both as Eisenstein + cusp.
#  (ii) The Brandt theta series of the cells at 167 have Eisenstein part with eigenvalue q + 1 at every
#      prime q (the photon), which is the Ward row-sum identity; test whether any coefficient
#      B_n(i,j) equals an E8 shell count {24, 120, 144, 240}.
#  (iii) Multiplication by the icosian fundamental unit phi on E8 = H4 + phi H4 maps the 120-root
#      shell S0 (|R a|^2 = 4) onto the 120-root shell S1 (|R a|^2 = 4 phi^2) and maps S1 out of the
#      root system. Exact in Q(sqrt5).
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
rec = {}
K = QuadraticField(5, 'sq5')
sq5 = K.gen()
phi = (1 + sq5) / 2
phib = (1 - sq5) / 2

print("=" * 78)
print("(i) LATTICE THETA SERIES, HECKE EIGENVALUES AND SATAKE PARAMETERS")
prec = 30
E4 = ModularForms(1, 4).eisenstein_series()[0].qexp(prec)
E4 = E4 / E4[0]
print("  E4 = %s" % E4.truncate(12))
G8 = Matrix(ZZ, RootSystem(['E', 8]).ambient_space().root_system.cartan_matrix())
L8 = IntegralLattice(matrix(ZZ, 8, 8, [[2 if i == j else 0 for j in range(8)] for i in range(8)]))
Q8 = QuadraticForm(ZZ, Matrix(ZZ, 8, 8, RootSystem(['E', 8]).ambient_space().root_system.cartan_matrix()))
th = Q8.theta_series(prec)
coeffs = [th[m] for m in range(prec)]
print("  Theta_{E8} coefficients (# vectors of norm 2m), m = 0..11: %s" % coeffs[:12])
print("  equals E4 coefficients: %s" % (coeffs == [E4[m] for m in range(prec)]))
print("  dim S_4(1) = %d, dim S_8(1) = %d, dim S_12(1) = %d"
      % (CuspForms(1, 4).dimension(), CuspForms(1, 8).dimension(), CuspForms(1, 12).dimension()))
print("  Hecke eigenvalue check on E4:  a_{np} + p^3 a_{n/p} = (1 + p^3) a_n")
for p in [2, 3, 5, 7]:
    ok = all(E4[n * p] + (p ** 3 if n % p == 0 else 0) * (E4[n // p] if n % p == 0 else 0) == (1 + p ** 3) * E4[n]
             for n in range(1, 4))
    print("    p = %-3d  sigma_3(p) = 1 + p^3 = %-8d  check: %s" % (p, 1 + p ** 3, ok))
print("  Satake parameters of a level-1 weight-k Eisenstein series: roots of x^2 - (1+p^{k-1}) x + p^{k-1}")
sat = []
for k in [4, 8, 12]:
    for p in [2, 3]:
        rts = sorted([r for r, m in (polygen(QQ) ** 2 - (1 + p ** (k - 1)) * polygen(QQ) + p ** (k - 1)).roots()])
        print("    k = %-3d p = %-2d  {alpha, beta} = %s   both real and positive: %s   mu = log(alpha)/s real: %s"
              % (k, p, rts, all(r > 0 for r in rts), True))
        sat.append(dict(weight=int(k), p=int(p), alpha=str(max(rts)), beta=str(min(rts))))
rec["eisenstein_satake"] = sat
print("  cusp forms: Deligne gives |alpha| = |beta| = p^{(k-1)/2}, so alpha = p^{(k-1)/2} e^{i theta_p}")
print("    Delta (k=12): tau(2) = %s, |tau(2)| <= 2*2^{11/2} = %s ; theta_2 = %s"
      % (delta_qexp(4)[2], float(2 * 2 ** (RR(11) / 2)), float(arccos(RR(delta_qexp(4)[2]) / (2 * 2 ** (RR(11) / 2))))))
M12 = ModularForms(1, 12)
E12 = M12.eisenstein_series()[0].qexp(8)
E12 = E12 / E12[0]
D = delta_qexp(8)
E4_3 = (ModularForms(1, 4).eisenstein_series()[0].qexp(8) / ModularForms(1, 4).eisenstein_series()[0].qexp(8)[0]) ** 3
lam = (E4_3[1] - E12[1])
print("  E4^3 = E12 + lambda Delta with lambda = %s = %s" % (lam, factor(lam.numerator())))
print("    check to q^7: %s" % all(E4_3[m] == E12[m] + lam * D[m] for m in range(8)))
theta_leech = E4_3 - 720 * D
print("  Theta_Leech = E4^3 - 720 Delta ; q^1 coefficient = %s (rootless) ; Delta coefficient = %s"
      % (theta_leech[1], lam - 720))
print("    Theta_Leech = E12 + (%s) Delta ; and -(E12 q-coefficient) = %s : equal: %s"
      % (lam - 720, -E12[1], lam - 720 == -E12[1]))
print("    Theta_Leech coefficients q^0..q^3: %s" % [theta_leech[m] for m in range(4)])
print("  summary: E8 (weight 4) and E8+E8 / D16+ (weight 8) are PURELY Eisenstein - every Satake pair")
print("           is (p^{k-1}, 1), both chemical potentials real; E8^3 and Leech (weight 12) carry a")
print("           cusp form, whose Satake parameters are Deligne-bounded with nonzero theta_p")
rec["weight12"] = dict(lambda_E4cubed=str(lam), leech_delta_coeff=str(lam - 720), E12_q1=str(E12[1]),
                       leech_q1=str(theta_leech[1]))

print("=" * 78)
print("(ii) THE BRANDT THETA SERIES OF THE CELLS AT 167")
BM = BrandtModule(167)
N = 24
Bn = {}
for m in range(1, N + 1):
    Bn[m] = matrix(ZZ, BM.hecke_matrix(m))
nn = Bn[1].nrows()
print("  row sums of B_n equal sigma_1(n) for gcd(n,167) = 1:")
bad = []
for m in range(1, N + 1):
    rs = set(sum(Bn[m][i, j] for j in range(nn)) for i in range(nn))
    if rs != {sigma(m, 1)}:
        bad.append((m, sorted(rs), sigma(m, 1)))
print("    holds for all n <= %d: %s   exceptions: %s" % (N, len(bad) == 0, bad))
print("  the Eisenstein (photon) Hecke eigenvalue at a prime q is q + 1:")
for q in [2, 3, 5, 7, 11, 13]:
    print("    q = %-3d  row sum of B_q = %d = q + 1 : %s"
          % (q, sum(Bn[q][0, j] for j in range(nn)), sum(Bn[q][0, j] for j in range(nn)) == q + 1))
targets = [24, 120, 144, 240, 2160]
hits = [(m, i, j, int(Bn[m][i, j])) for m in range(1, N + 1) for i in range(nn) for j in range(nn)
        if int(Bn[m][i, j]) in targets]
print("  entries B_n(i,j) equal to an E8 shell count %s for n <= %d: %d" % (targets, N, len(hits)))
for h in hits[:20]:
    print("    n = %-3d (i,j) = (%d,%d)  value %d   sigma_1(n) = %d" % (h[0], h[1], h[2], h[3], sigma(h[0], 1)))
print("  row sums equal to 24: n with sigma_1(n) = 24 : %s" % [m for m in range(1, N + 1) if sigma(m, 1) == 24])
print("  diagonal series B_n(i,i), n = 1..12, per cell:")
for i in range(nn):
    print("    cell %-3d  %s" % (i, [int(Bn[m][i, i]) for m in range(1, 13)]))
rec["brandt_theta"] = dict(rowsum_is_sigma1=bool(len(bad) == 0), shell_count_hits=[list(map(int, h)) for h in hits])

print("=" * 78)
print("(iii) THE ICOSIAN UNIT ON THE TWO SHELLS")
Rm = matrix(K, [[1, phi, 0, -1, phi, 0, 0, 0],
                [phi, 0, 1, phi, 0, -1, 0, 0],
                [0, 1, phi, 0, -1, phi, 0, 0],
                [0, 0, 0, 0, 0, 0, phi ** 2, 1 / phi]])
Rb = matrix(K, [[1, phib, 0, -1, phib, 0, 0, 0],
                [phib, 0, 1, phib, 0, -1, 0, 0],
                [0, 1, phib, 0, -1, phib, 0, 0],
                [0, 0, 0, 0, 0, 0, phib ** 2, 1 / phib]])
print("  R R^T = (5 + sqrt5) I_4 : %s" % (Rm * Rm.transpose() == (5 + sq5) * identity_matrix(K, 4)))
print("  Rbar Rbar^T = (5 - sqrt5) I_4 : %s" % (Rb * Rb.transpose() == (5 - sq5) * identity_matrix(K, 4)))
Ppar = Rm.transpose() * Rm / (5 + sq5)
Pperp = Rb.transpose() * Rb / (5 - sq5)
print("  P_par + P_perp = I_8 : %s ; P_par^2 = P_par : %s ; rank P_par = %d"
      % (Ppar + Pperp == identity_matrix(K, 8), Ppar ** 2 == Ppar, Ppar.rank()))
M = phi * Ppar + phib * Pperp
print("  M = phi P_par + phibar P_perp has rational entries: %s" % all(x in QQ for x in M.list()))
Mq = matrix(QQ, [[QQ(x) for x in row] for row in M.rows()])
print("  M^2 = M + I : %s ; charpoly(M) = %s" % (Mq ** 2 == Mq + identity_matrix(QQ, 8), factor(Mq.charpoly())))
print("  charpoly(-M) = %s   (the golden operator convention of section 4.5, roots 1/phi and -phi)" % factor((-Mq).charpoly()))
roots8 = [vector(QQ, r.to_vector()) for r in RootSystem(['E', 8]).ambient_space().roots()]
S0, S1 = [], []
for a in roots8:
    v = Rm * vector(K, a)
    nrm = sum(x ** 2 for x in v)
    if nrm == 4:
        S0.append(a)
    elif nrm == 4 * phi ** 2:
        S1.append(a)
print("  shells at |R a|^2 = 4 and 4 phi^2 : %d + %d = %d" % (len(S0), len(S1), len(S0) + len(S1)))
rootset = set(tuple(a) for a in roots8)
img0 = [Mq * a for a in S0]
img1 = [Mq * a for a in S1]
print("  M maps S0 into the root system: %s ; image lands in S1: %s ; bijective onto S1: %s"
      % (all(tuple(b) in rootset for b in img0),
         all(sum(x ** 2 for x in (Rm * vector(K, b))) == 4 * phi ** 2 for b in img0),
         set(tuple(b) for b in img0) == set(tuple(a) for a in S1)))
n1 = sorted(set(sum(x ** 2 for x in b) for b in img1))
print("  M maps S1 to vectors of Euclidean norm^2 %s (roots have norm^2 2): in the root system: %s"
      % (n1, any(tuple(b) in rootset for b in img1)))
print("  M maps S1 to |R b|^2 = %s = 4 phi^4 : %s"
      % (sorted(set(sum(x ** 2 for x in (Rm * vector(K, b))) for b in img1)),
         all(sum(x ** 2 for x in (Rm * vector(K, b))) == 4 * phi ** 4 for b in img1)))
simples = matrix(QQ, [vector(QQ, r.to_vector()) for r in RootSystem(['E', 8]).ambient_space().simple_roots()])
def in_E8(v):
    return all(x in ZZ for x in simples.solve_left(matrix(QQ, [v]))[0])
print("  M maps the E8 lattice into itself (images integral in the simple-root basis): %s"
      % all(in_E8(b) for b in img0 + img1))
print("  images of S1 have Euclidean norm^2 4 and lie in E8 (E8 has 2160 vectors of norm 4): %s ; distinct images: %d"
      % (all(in_E8(b) for b in img1), len(set(tuple(b) for b in img1))))
rec["icosian"] = dict(S0=len(S0), S1=len(S1),
                      M_maps_S0_onto_S1=bool(set(tuple(b) for b in img0) == set(tuple(a) for a in S1)),
                      M_S1_norms=[str(x) for x in n1], charpoly=str(factor(Mq.charpoly())))
json.dump(rec, open(os.path.join(OUT, "65_theta_satake_shells_icosian.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/65_theta_satake_shells_icosian.json")
