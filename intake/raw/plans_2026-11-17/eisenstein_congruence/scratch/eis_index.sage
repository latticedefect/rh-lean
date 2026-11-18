# Quick test (H102), not a receipt. Run from the repository root:
#   sage intake/raw/plans_2026-11-17/eisenstein_congruence/scratch/eis_index.sage
#
# On the sealed Brandt data of RH.FillM8 (Definitions/Def_RH_Tower_FillM8.lean, c11 ... c293), at every
# certified level q:
#   A. the index of Z*photon + (cusp lattice) in Z^n, by Smith form, against numerator((q - 1)/12);
#      convention of RH.RicciHorth: the Hecke operator acts on columns by B^T, the photon is the mass
#      vector m (divided by gcd m), the cusp lattice is {sum x = 0};
#      and the thesis's convention (receipt 096): B on columns, photon 1, cusp lattice ker(m^T);
#   B. that the sealed B has the characteristic polynomial of Sage's BrandtModule(q).hecke_matrix(2);
#   C. the integral congruence vector w = n e_0 - v (in the cusp lattice): B^T w - 3 w in n * Z^n,
#      and w not divisible by any prime r | n;
#   D. which Hecke factor carries a_2 = 3 mod r for each prime r | n: the irreducible factors over Q of
#      charpoly(B)/(x - 3), the r-adic valuation of each at x = 3, and the multiplicity of the root 3 mod r;
#   E. by Sage's Hecke decomposition of the Brandt module minus its Eisenstein line (the Galois orbits of newforms), which orbit
#      carries a_l = l + 1 mod r at l = 2, 3, 5, 7 (cross-check, Sage's matrices, not the sealed ones);
#   F. at q = 167, 197, 263 (the thesis's levels inside the certified range): the primes above r in the
#      carrier's Hecke field, and the residue degree of the one with a_2 = 3.
import re, json, os

HERE = 'intake/raw/plans_2026-11-17/eisenstein_congruence/scratch'
SRC = 'Definitions/Def_RH_Tower_FillM8.lean'
txt = open(SRC).read()

pat = re.compile(r'def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[(.*?)\], !\[(.*?)\]⟩', re.S)
data = {}
for mt in pat.finditer(txt):
    q = int(mt.group(1)); n = int(mt.group(2))
    rows = eval(mt.group(3))
    mass = [int(s) for s in mt.group(4).split(',')]
    fr = [int(s) for s in mt.group(5).split(',')]
    B = matrix(ZZ, n, n, lambda i, j: rows[i][j] if j < len(rows[i]) else 0)
    data[q] = (n, B, mass, fr)

levels = sorted(q for q in data if is_prime(q) and 11 <= q <= 293)
assert levels == [q for q in prime_range(11, 294)], levels
print("levels parsed: %d (%d .. %d)" % (len(levels), levels[0], levels[-1]))

def ssCount(q):
    return q // 12 + (0 if q % 12 == 1 else (2 if q % 12 == 11 else 1))

R = PolynomialRing(QQ, 'x'); x = R.gen()
out = []
print("\n q    n  n_p  idxA idxB  g   charpoly=Sage  congr_w  r | n_p : carrier factors (deg, v_r(f(3)), mult of 3 mod r)")
for q in levels:
    n, B, m, fr = data[q]
    # Good, as in RH.FillM8.BrandtCert.Good (the parts used here)
    assert n == ssCount(q) and 2 * sum(m) == q - 1
    assert all(sum(B.row(i)) == 3 for i in range(n))
    assert all(m[i] * B[i, j] == m[j] * B[j, i] for i in range(n) for j in range(n))
    n_p = ((q - 1) / 12).numerator()
    g = gcd(m); v = vector(ZZ, [mi // g for mi in m])
    # A. convention RicciHorth: photon v, cusp = ker(sum)
    assert B.transpose() * v == 3 * v
    Kc = matrix(ZZ, [[1] * n]).right_kernel().basis_matrix()
    GA = matrix(ZZ, [list(v)] + [list(r) for r in Kc.rows()])
    elA = GA.smith_form()[0].diagonal(); idxA = abs(prod(elA))
    # A'. the thesis's convention: photon 1 for B on columns, cusp = ker(m^T)
    one = vector(ZZ, [1] * n)
    assert B * one == 3 * one
    Km = matrix(ZZ, [m]).right_kernel().basis_matrix()
    GB = matrix(ZZ, [[1] * n] + [list(r) for r in Km.rows()])
    elB = GB.smith_form()[0].diagonal(); idxB = abs(prod(elB))
    cyclic = all(e == 1 for e in elA[:-1])
    # B. cross-check against Sage's Brandt matrix
    cp = B.charpoly('x')
    cpS = BrandtModule(q).hecke_matrix(2).charpoly('x')
    same = (cp == cpS)
    # C. the congruence vector
    e0 = vector(ZZ, [1] + [0] * (n - 1))
    w = n_p * e0 - v
    assert sum(w) == 0
    d = B.transpose() * w - 3 * w
    congr = all(di % n_p == 0 for di in d) and all(any(wi % r != 0 for wi in w) for r in prime_divisors(n_p))
    # D. carrier factors of T_2 on the cusp space
    cusp = R(cp / (x - 3))
    fac = factor(cusp)
    carriers = {}
    for r in prime_divisors(n_p):
        Fr = GF(r); Sx = PolynomialRing(Fr, 'y'); y = Sx.gen()
        lst = []
        for f, e in fac:
            val = ZZ(f(3))
            vr = val.valuation(r) if val != 0 else Infinity
            if vr > 0:
                fb = Sx(f.change_ring(Fr))
                mult = 0; h = fb
                while h(3) == 0:
                    h = h // (y - 3); mult += 1
                lst.append((int(f.degree()), int(e), str(vr), mult))
        carriers[int(r)] = dict(vr_n=int(ZZ(n_p).valuation(r)), vr_cusp=str(ZZ(cusp(3)).valuation(r)), factors=lst)
    print("%4d %3d %4d %4d %4d %3d   %-5s          %-5s    %s" % (q, n, n_p, idxA, idxB, g, same, congr,
          "; ".join("%d^%d : %s" % (r, c['vr_n'], c['factors']) for r, c in carriers.items())))
    out.append(dict(q=int(q), n=int(n), n_p=int(n_p), idx_ricci=int(idxA), idx_thesis=int(idxB), gcd_mass=int(g),
                    cyclic=bool(cyclic), charpoly_eq_sage=bool(same), congruence_vector=bool(congr),
                    cusp_factor_degrees=[(int(f.degree()), int(e)) for f, e in fac], carriers=carriers))

assert all(r['idx_ricci'] == r['n_p'] == r['idx_thesis'] for r in out)
assert all(r['cyclic'] and r['charpoly_eq_sage'] and r['congruence_vector'] for r in out)
print("\nA: index = numerator((q-1)/12) at all %d levels, both conventions, quotient cyclic: True" % len(out))

# E. Sage's Hecke decomposition of the cuspidal subspace: which orbit carries a_l = l + 1 mod r, l = 2, 3, 5, 7
print("\nE (Sage's matrices): orbit dims; for each r | n_p the orbits with charpoly(T_l | orbit)(l+1) = 0 mod r at every l in {2,3,5,7}")
for rec in out:
    q = rec['q']; n_p = rec['n_p']
    M = BrandtModule(q)
    # the cusp orbits: every piece but the Eisenstein line (T_2 = 3 there; |a_2| <= 2 sqrt 2 on cusp forms)
    D = [A for A in M.decomposition() if A.hecke_matrix(2).charpoly('x') != x - 3]
    assert sum(A.dimension() for A in D) == M.dimension() - 1
    dims = [int(A.dimension()) for A in D]
    row = []
    for r in prime_divisors(n_p):
        hit = []
        for k, A in enumerate(D):
            ok = []
            for l in [2, 3, 5, 7]:
                if l == q: continue
                c = A.hecke_matrix(l).charpoly('x')
                ok.append(ZZ(c(l + 1)) % r == 0)
            if all(ok): hit.append(dims[k])
        row.append("%d: %s" % (r, hit))
    rec['orbit_dims'] = dims
    rec['orbit_carriers'] = row
    print("%4d dims %-28s %s" % (q, dims, "; ".join(row)))

# F. the carrier prime at the thesis's levels inside the range
print("\nF: primes above r in the carrier's Hecke field (T_2 factor), residue degree of the one with a_2 = 3")
for q in [167, 197, 263]:
    n, B, m, fr = data[q]
    n_p = ((q - 1) / 12).numerator()
    cusp = R(B.charpoly('x') / (x - 3))
    for r in prime_divisors(n_p):
        for f, e in factor(cusp):
            if ZZ(f(3)) % r == 0:
                K = NumberField(f, 'a'); a = K.gen()
                facs = K.ideal(r).factor()
                degs = sorted(int(P.residue_class_degree()) for P, ee in facs)
                car = [(int(P.residue_class_degree()), int(ee)) for P, ee in facs if (a - 3) in P]
                print("  q=%d r=%d factor deg %d: %d = %s ; with a_2 = 3: %s" % (q, r, f.degree(), r, degs, car))

json.dump(out, open(os.path.join(HERE, 'eis_index.json'), 'w'), indent=1, default=int)
print("\n[JSON -> %s]" % os.path.join(HERE, 'eis_index.json'))
