"""
145_golden_leech_es24.sage
The golden (Elser-Sloane-style) structure at d8 and d24, per Nebe 2012
(nebe2012: golden lattice = even unimodular Z[theta]-lattice, theta a
symmetric endomorphism with minimal polynomial X^2 + X - 1, built as
sigma + sigma^-1 from a fixed-point-free order-5 automorphism).
  A  E8 CONTROL: sigma = Coxeter^6 (order 5, fpf); theta = sigma +
     sigma^-1; checks: min poly X^2+X-1, Gram-symmetry, spectrum
     {1/phi x4, -phi x4} (the golden pair, 8 = 4+4); Hilbert-theta
     exponent pairs (n0, n1) = (q(v), q(v)+q(theta v)) on shells
     q <= 8: n0-marginal = Theta_E8; L1 = (E8, tr Q) minimal-vector
     count within the norm-2 shell (Nebe table wt 2: s1 = 120,
     contained "+").
  B  LEECH: constructed from the extended binary Golay code (SPLAG
     x all-even/all-odd, mod-4 support a codeword, sum mod 8);
     SELF-CERTIFIED: even, det 1, min 4, kissing 196560. Order-5
     fixed-point-free automorphism searched as random words in
     PARI qfauto generators (charpoly = Phi5^6, trace -6; seed 145,
     capped); if found: theta, spectrum {1/phi x12, -phi x12}
     (24 = 12+12), trQ distribution on the norm-4 shell, s1 = 37800
     at min(trQ) (Nebe table wt 6, contained "+"). If no sigma found
     within the cap: reported honestly, golden checks skipped.
All exact integer/QQbar arithmetic. Data only. Date 2026-07-03.
"""
from sage.all import (WeylGroup, RootSystem, matrix, identity_matrix, ZZ,
                      QQ, pari, codes, GF, vector, set_random_seed, randint)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}


def golden_checks(tag, G, sig, n):
    """theta = sig + sig^-1: min poly, Gram symmetry, golden spectrum."""
    out = {}
    th = sig + sig.inverse()
    out['theta_minpoly'] = str(th.minpoly())
    checks['%s theta minpoly = x^2 + x - 1' % tag] = bool(
        th.minpoly() == th.base_ring()['x']([-1, 1, 1]))
    checks['%s theta Gram-symmetric (G*th = th^T*G)' % tag] = bool(
        G * th == th.transpose() * G)
    cp = th.charpoly()
    x = cp.parent().gen()
    checks['%s golden pair spectrum: charpoly = (x^2+x-1)^%d' % (tag, n // 2)] = bool(
        cp == (x**2 + x - 1)**(n // 2))
    return th, out


# ---------------- A : E8 control ----------------
# root-lattice Weyl group: integral matrices in the simple-root basis;
# Gram in that basis = the Cartan matrix (symmetric for E8)
RL = RootSystem(['E', 8]).root_lattice()
CE8 = matrix(ZZ, RootSystem(['E', 8]).cartan_matrix())
cox = RL.weyl_group().coxeter_element().matrix()
sigE8 = matrix(ZZ, cox**6)
checks['A0 sigma preserves the Gram (sig^T C sig = C)'] = bool(
    sigE8.transpose() * CE8 * sigE8 == CE8)
checks['A1 sigma = Coxeter^6 has order 5'] = bool(
    sigE8**5 == identity_matrix(ZZ, 8) and sigE8 != identity_matrix(ZZ, 8))
checks['A2 sigma fixed-point-free (1 not an eigenvalue)'] = bool(
    (sigE8 - identity_matrix(ZZ, 8)).det() != 0)
# Coxeter matrix acts on the weight/root basis; symmetry is w.r.t. the
# invariant form = Cartan-matrix Gram in the root basis
thE8, outA = golden_checks('A3', CE8, sigE8, 8)
data['E8'] = outA

# Hilbert-theta exponent pairs on shells q <= 8 (q = v^T C v / 2? --
# E8 root-lattice Gram CE8 is the even form itself: q(v) = v*C*v)
from sage.all import QuadraticForm
QF8 = QuadraticForm(ZZ, 2 * CE8)   # QuadraticForm wants twice-Gram even
pairs8 = {}
n0_marg = {}
sv = QF8.short_vector_list_up_to_length(9)  # norms 0..8 by q = v C v
for q0n in range(1, 9):
    for v in sv[q0n]:
        vv = vector(ZZ, v)
        qth = (thE8 * vv) * CE8 * (thE8 * vv)
        key = (q0n, q0n + qth)
        pairs8[key] = pairs8.get(key, 0) + 1
        n0_marg[q0n] = n0_marg.get(q0n, 0) + 1
data['E8']['n0_marginal'] = {str(k): n0_marg[k] for k in sorted(n0_marg)}
checks['A4 n0-marginal = Theta_E8 (240, 2160, 6720 at q = 2,4,6)'] = bool(
    n0_marg.get(2) == 240 and n0_marg.get(4) == 2160 and n0_marg.get(6) == 6720)
# L1 = trace form n1 = q(v) + q(theta v); its minimal vectors within shells
n1_min = min(k[1] for k in pairs8)
s1 = sum(c for k, c in pairs8.items() if k[1] == n1_min)
data['E8']['L1_min_n1'] = int(n1_min)
data['E8']['L1_kissing'] = int(s1)
checks['A5 L1 kissing = 120 (Nebe table wt 2)'] = bool(s1 == 120)
data['E8']['pairs_low'] = {str(k): int(v) for k, v in sorted(pairs8.items())[:12]}
print("A: E8 control done: minpoly ok, s1=%d at n1=%d (%.0fs)"
      % (s1, n1_min, time.time() - T0), flush=True)

# ---------------- B : Leech from the Golay code ----------------
Gol = codes.GolayCode(GF(2), extended=True)
GenG = Gol.generator_matrix()
rows = []
# even sector generators: 4e1 + 4ej ; 2*codeword rows
for j in range(1, 24):
    r = [0] * 24
    r[0], r[j] = 4, 4
    rows.append(r)
for crow in GenG.rows():
    rows.append([2 * int(c) for c in crow])
rows.append([-3] + [1] * 23)
M = matrix(ZZ, rows)
B = M.hermite_form(include_zero_rows=False)
checks['B1 Leech generator rank 24'] = bool(B.nrows() == 24)
GL = B * B.transpose() / 8
GL = matrix(ZZ, GL)
checks['B2 Leech Gram integral even'] = bool(
    all(GL[i, i] % 2 == 0 for i in range(24)))
checks['B3 Leech det = 1'] = bool(GL.det() == 1)
pari.allocatemem(2**31)    # one 2GB stack for the norm-4 shell only
pm = pari(GL).qfminim(4)   # vectors with q(v) <= 4 (the minimal shell)
# pm[0] already counts +/- pairs (the matrix stores one per pair)
kiss = int(pm[0]) if int(pm[1]) == 4 else -1
checks['B4 Leech min 4, kissing 196560'] = bool(
    int(pm[1]) == 4 and kiss == 196560)
print("B: Leech certified: det=%s min=%s kiss=%d (%.0fs)"
      % (GL.det(), pm[1], kiss, time.time() - T0), flush=True)

# order-5 fixed-point-free automorphism: random words in qfauto generators
sig24 = None
data['leech_sigma'] = {'found': False}
if all(checks[k] for k in checks if k.startswith('B')):
    aut = pari(GL).qfauto()
    gens = []
    for g in aut[1]:
        m = matrix(ZZ, 24, 24, g.list())
        if m.transpose() * GL * m != GL:
            m = m.transpose()
        assert m.transpose() * GL * m == GL, "qfauto generator orientation"
        gens.append(m)
    data['leech_sigma']['n_qfauto_gens'] = len(gens)
    set_random_seed(145)
    I24 = identity_matrix(ZZ, 24)
    R = ZZ['x']
    x = R.gen()
    Phi5_6 = ((x**4 + x**3 + x**2 + x + 1)**6)
    cur = gens[0]
    for step in range(4000):
        cur = cur * gens[randint(0, len(gens) - 1)]
        # cheap screens first: trace, then order, then charpoly
        for cand in (cur,):
            t = cand.trace()
            if t != -6:
                continue
            if cand**5 != I24 or cand == I24:
                continue
            if cand.charpoly() == Phi5_6:
                sig24 = cand
                data['leech_sigma'].update(found=True, word_step=step)
                break
        if sig24 is not None:
            break
    # also try powers of mixed products if direct walk failed
    if sig24 is None:
        set_random_seed(1450)
        for step in range(2000):
            w = gens[randint(0, len(gens) - 1)]
            for _ in range(randint(2, 6)):
                w = w * gens[randint(0, len(gens) - 1)]
            o = w.multiplicative_order()
            if o is not None and o % 5 == 0:
                cand = w**(o // 5)
                if cand != I24 and cand.charpoly() == Phi5_6:
                    sig24 = cand
                    data['leech_sigma'].update(found=True,
                                               word_step=2000 + step)
                    break
checks['B5 order-5 fpf automorphism found (charpoly Phi5^6)'] = bool(
    sig24 is not None)
print("B: sigma search: %s (%.0fs)"
      % ("FOUND" if sig24 is not None else "NOT FOUND", time.time() - T0),
      flush=True)

if sig24 is not None:
    th24, outB = golden_checks('B6', GL, sig24, 24)
    data['leech_golden'] = outB
    # norm-4 shell: trQ = q(v) + q(theta v) distribution
    Vc = matrix(ZZ, pm[2]).transpose()    # rows = vectors (up to sign)
    Wm = Vc * th24.transpose()
    QV = (Vc * GL).elementwise_product(Vc)
    QW = (Wm * GL).elementwise_product(Wm)
    n1_list = [QV[i].dot_product(vector([1] * 24))
               + QW[i].dot_product(vector([1] * 24))
               for i in range(Vc.nrows())]
    dist = {}
    for t in n1_list:
        dist[int(t)] = dist.get(int(t), 0) + 2   # +/- pair
    data['leech_golden']['n1_dist_norm4_shell'] = {
        str(k): dist[k] for k in sorted(dist)}
    m1 = min(dist)
    checks['B7 L1 kissing = 37800 at min(trQ) within the norm-4 shell'] = bool(
        dist[m1] == 37800)
    print("B: trQ min=%d count=%d (%.0fs)" % (m1, dist[m1], time.time() - T0),
          flush=True)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "145_golden_leech_es24.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=str)
print("saved -> _out/145_golden_leech_es24.json")
