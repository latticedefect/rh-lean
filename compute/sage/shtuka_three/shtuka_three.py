"""shtuka_three: checks of the rank-24 2-neighbour table used in RH.ShtukaThree.

Usage: sage -python compute/sage/shtuka_three/shtuka_three.py NEIGHBLIST LEANFILE [SAMPLES_PER_ROW] [SEED]

NEIGHBLIST: Chenevier-Lannes' list [p, i, j, N(p, L(i), L(j))], p <= 31, from
  http://gaetan.chenevier.perso.math.cnrs.fr/niemeier/neighblist (read as data, never executed).
LEANFILE: Vendor/Whole/Dec14/ShtukaThree/ShtukaThree.lean (its literals nbr24TwoL, nvVecL are parsed and compared).

Part A (exact): the Lean table equals the source's p = 2 entries; row sums; reciprocity with the |Aut| of
Conway-Sloane Table 16.1; the characteristic polynomial against Nebe-Venkov's eigenvalues; the Lean eigenvectors;
the Leech row; the odd-prime tables p = 3..31 (row sums, reciprocity, commutation with T2, diagonal in the T2 basis).
Part B (independent, Monte Carlo): starting from D24+ built from scratch, Kneser 2-neighbours of uniformly random
isotropic lines are constructed and their class identified by (root count, number of irreducible components of the
root system); every class is reached, and for each class SAMPLES_PER_ROW neighbours are drawn and the observed
frequencies compared with the table row.
"""
import sys, json, re, random, time, hashlib
from math import factorial
from sage.all import (matrix, ZZ, QQ, vector, identity_matrix, PolynomialRing, prod, pari, gcd)

t0 = time.time()
nbpath, leanpath = sys.argv[1], sys.argv[2]
NS = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 20261214
random.seed(SEED)

raw = open(nbpath, 'rb').read()
print('source sha256', hashlib.sha256(raw).hexdigest(), 'bytes', len(raw))
rows = [json.loads(l) for l in raw.decode().splitlines() if l.strip()]

def table(p):
    M = [[None] * 24 for _ in range(24)]
    for q, i, j, n in rows:
        if q == p:
            M[i - 1][j - 1] = n
    assert all(x is not None for r in M for x in r)
    return M

# ---- Part A: exact checks ----
print('\n== Part A: exact checks ==')
A2 = table(2)
lean = open(leanpath).read()
def lean_list(name):
    m = re.search(r'def ' + name + r' : List \(List ℤ\) :=\s*(\[\[.*?\]\])\s*\n', lean, re.S) or \
        re.search(r'def ' + name + r' : List \(List ℕ\) :=\s*(\[\[.*?\]\])\s*\n', lean, re.S)
    return json.loads(m.group(1))
L2 = lean_list('nbr24TwoL')
print('Lean nbr24TwoL equals the source p = 2 table:', L2 == A2)

def weyl(c):
    t, n = c
    if t == 'A': return factorial(n + 1)
    if t == 'D': return 2 ** (n - 1) * factorial(n)
    return {'E6': 51840, 'E7': 2903040, 'E8': 696729600}[t]
A = lambda n: ('A', n); D = lambda n: ('D', n); E6 = ('E6', 0); E7 = ('E7', 0); E8 = ('E8', 0)
NIEM = [([D(24)], 1), ([D(16), E8], 1), ([E8] * 3, 6), ([A(24)], 2), ([D(12)] * 2, 2), ([A(17), E7], 2),
        ([D(10), E7, E7], 2), ([A(15), D(9)], 2), ([D(8)] * 3, 6), ([A(12)] * 2, 4), ([A(11), D(7), E6], 2),
        ([E6] * 4, 48), ([A(9), A(9), D(6)], 4), ([D(6)] * 4, 24), ([A(8)] * 3, 12), ([A(7), A(7), D(5), D(5)], 8),
        ([A(6)] * 4, 24), ([A(5)] * 4 + [D(4)], 48), ([D(4)] * 6, 2160), ([A(4)] * 6, 240), ([A(3)] * 8, 2688),
        ([A(2)] * 12, 190080), ([A(1)] * 24, 244823040), ([], 8315553613086720000)]
def nroots(c):
    t, n = c
    if t == 'A': return n * (n + 1)
    if t == 'D': return 2 * n * (n - 1)
    return {'E6': 72, 'E7': 126, 'E8': 240}[t]
AUT = [g * prod([weyl(c) for c in cs]) for cs, g in NIEM]
SIG = [(sum(nroots(c) for c in cs), len(cs)) for cs, g in NIEM]  # (root count, components)
assert len(set(SIG)) == 24
N2 = sum(2 ** j for j in range(23)) + 2 ** 11
print('photonCount 24 2 =', N2)
print('(a) row sums = photonCount 24 2:', all(sum(r) == N2 for r in A2))
print('(b) reciprocity N(L,M)|Aut M| = N(M,L)|Aut L|, 576 pairs:',
      all(A2[i][j] * AUT[j] == A2[j][i] * AUT[i] for i in range(24) for j in range(24)))
NV = [8390655, 4192830, 2098332, 1049832, 533160, 519120, 268560, 244800, 145152, 126000, 99792, 91152, 89640,
      69552, 51552, 45792, 35640, 21600, 17280, 5040, -7920, -16128, -48528, -98280]
B = matrix(ZZ, A2)
R = PolynomialRing(ZZ, 'X'); X = R.gen()
print('(c) charpoly == prod (X - lambda), Nebe-Venkov list:', R(B.charpoly('X')) == prod(X - l for l in NV))
print('    trace', B.trace(), '= sum', sum(NV), '; trace B^2', (B * B).trace(), '= sum sq', sum(l * l for l in NV))
EV = lean_list('nvVecL')
print('    Lean eigenvectors: B e_k = lambda_k e_k for all 24:',
      all(B * vector(ZZ, EV[k]) == NV[k] * vector(ZZ, EV[k]) for k in range(24)))
print('(d) Leech row', [(j + 1, A2[23][j]) for j in range(24) if A2[23][j]], '; A1^24 -> Leech', A2[22][23])
print('    98280 + 8292375 == photonCount:', 98280 + 8292375 == N2)
for p in sorted(set(r[0] for r in rows)):
    if p == 2: continue
    Ap = table(p)
    Np = sum(p ** j for j in range(23)) + p ** 11
    Bp = matrix(ZZ, Ap)
    rs = all(sum(r) == Np for r in Ap)
    bal = all(Ap[i][j] * AUT[j] == Ap[j][i] * AUT[i] for i in range(24) for j in range(24))
    com = (Bp * B == B * Bp)
    diag = all(matrix(QQ, [list(Bp * vector(ZZ, e)), e]).rank() == 1 for e in EV)
    print('  p = %2d: row sums %s, reciprocity %s, commutes with T2 %s, diagonal on the 24 e_k %s' % (p, rs, bal, com, diag))

# ---- Part B: independent Monte Carlo ----
print('\n== Part B: Monte Carlo 2-neighbours from D24+ (seed %d, %d samples per class) ==' % (SEED, NS))

def basis_from_gens(gens):
    """gens: list of rational vectors (in some ambient coordinates); returns a basis matrix (rows)."""
    Mq = matrix(QQ, gens)
    d = Mq.denominator()
    H = (d * Mq).change_ring(ZZ).echelon_form()
    H = H.matrix_from_rows([i for i in range(H.nrows()) if not H.row(i).is_zero()])
    return H / d

def d24plus():
    gens = [vector(QQ, [1 if k == i else (-1 if k == i + 1 else 0) for k in range(24)]) for i in range(23)]
    gens.append(vector(QQ, [0] * 22 + [1, 1]))
    gens.append(vector(QQ, [QQ(1) / 2] * 24))
    Bm = basis_from_gens(gens)
    G = (Bm * Bm.transpose()).change_ring(ZZ)
    return G

def reduce_gram(G):
    U = matrix(ZZ, pari(G).qflllgram())
    return U.transpose() * G * U

def signature(G):
    r = pari(G).qfminim(2, 5000, 0)
    n = int(r[0])
    if n == 0:
        return (0, 0)
    V = matrix(ZZ, r[2]).transpose()   # one of each +- pair, as rows
    P = V * G * V.transpose()
    m = V.nrows()
    par = list(range(m))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    for a in range(m):
        for b in range(a + 1, m):
            if P[a, b] != 0:
                ra, rb = find(a), find(b)
                if ra != rb: par[ra] = rb
    comps = len(set(find(a) for a in range(m)))
    return (n, comps)

def random_neighbour(G):
    n = G.nrows()
    while True:
        x = vector(ZZ, [random.randint(0, 1) for _ in range(n)])
        if x.is_zero(): continue
        q = x * G * x
        if q % 4 == 0: break
    if q % 8 == 4:
        w = G * x
        j = [i for i in range(n) if w[i] % 2 == 1][0]
        x = x + 2 * vector(ZZ, [1 if k == j else 0 for k in range(n)])
    v = x
    assert (v * G * v) % 8 == 0
    w = G * v
    odd = [i for i in range(n) if w[i] % 2 == 1]
    E = identity_matrix(QQ, n)
    gens = [E.row(i) for i in range(n) if i not in odd]
    j0 = odd[0]
    gens += [E.row(i) + E.row(j0) for i in odd if i != j0]
    gens.append(2 * E.row(j0))
    gens.append(vector(QQ, v) / 2)
    T = basis_from_gens(gens)
    Gp = T * G.change_ring(QQ) * T.transpose()
    assert Gp.denominator() == 1
    Gp = Gp.change_ring(ZZ)
    assert Gp.det() == 1 and all(Gp[i, i] % 2 == 0 for i in range(n))
    return reduce_gram(Gp)

IDX = {s: k for k, s in enumerate(SIG)}
G0 = reduce_gram(d24plus())
s0 = signature(G0)
print('D24+ built: det', G0.det(), 'signature', s0, '-> class', IDX[s0] + 1)
reps = {IDX[s0]: G0}
frontier = [IDX[s0]]
counts = {}
total = 0
while frontier:
    k = frontier.pop(0)
    G = reps[k]
    c = [0] * 24
    for _ in range(NS):
        Gn = random_neighbour(G)
        s = signature(Gn)
        if s not in IDX:
            raise SystemExit('unknown root system signature %s' % (s,))
        j = IDX[s]
        c[j] += 1
        total += 1
        if j not in reps:
            reps[j] = Gn
            frontier.append(j)
    counts[k] = c
    print('  class %2d sampled (%d classes found, %.0f s)' % (k + 1, len(reps), time.time() - t0))
# classes not reached by the first pass: sample from the class with the largest table entry into them
# (these extra draws are not counted in the statistics)
extra = 0
for m in range(24):
    while m not in reps:
        src = max((k for k in reps), key=lambda k: A2[k][m])
        Gn = random_neighbour(reps[src]); extra += 1
        s = signature(Gn)
        if IDX[s] not in reps:
            reps[IDX[s]] = Gn
            print('  extra pass: class %d found from class %d' % (IDX[s] + 1, src + 1))
for k in range(24):
    if k not in counts:
        G = reps[k]; c = [0] * 24
        for _ in range(NS):
            s = signature(random_neighbour(G)); c[IDX[s]] += 1; total += 1
        counts[k] = c
        print('  class %2d sampled (%.0f s)' % (k + 1, time.time() - t0))
print('classes reached: %d of 24; counted samples: %d; extra draws: %d' % (len(reps), total, extra))

def name(k):
    from itertools import groupby
    cs = NIEM[k][0]
    if not cs:
        return 'Leech'
    out = [c[0] + (str(c[1]) if c[1] else '') for c in cs]
    return ''.join(g + ('^%d' % n if n > 1 else '') for g, n in [(g, len(list(l))) for g, l in groupby(out)])

print('\nPer row: observed / expected counts (expected = samples * N(L,M) / 8390655), entries with N > 0')
worst = 0.0; contra = 0; rare_obs = 0; rare_exp = 0.0; chi_all = 0.0; dof_all = 0
for k in range(24):
    c = counts[k]
    parts = []; zmax = 0.0; ck = 0
    for j in range(24):
        pexp = A2[k][j] / N2; e = NS * pexp
        if A2[k][j] == 0:
            if c[j] > 0:
                ck += 1; parts.append('%s: %d / 0 (!)' % (name(j), c[j]))
            continue
        parts.append('%s: %d / %.1f' % (name(j), c[j], e))
        if e >= 5:
            sd = (NS * pexp * (1 - pexp)) ** 0.5
            z = (c[j] - e) / sd; zmax = max(zmax, abs(z))
            chi_all += (c[j] - e) ** 2 / e; dof_all += 1
        else:
            rare_obs += c[j]; rare_exp += e
    worst = max(worst, zmax); contra += ck
    print('%2d %-14s max|z| %.2f  ' % (k + 1, name(k), zmax) + '; '.join(parts))
print('\nentries with expected >= 5: %d, worst |z| %.2f, chi2 %.1f' % (dof_all, worst, chi_all))
print('entries with expected < 5 (pooled): observed %d, expected %.1f' % (rare_obs, rare_exp))
print('observed neighbours in a class where the table has 0: %d' % contra)
print('wall time %.1f s' % (time.time() - t0))
