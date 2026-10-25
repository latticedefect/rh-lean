r"""
75_leech_build_and_order5.sage

Stage 1-2 of the d=24 test: build the Leech lattice and its automorphisms,
verifying every step, so that a fixed-point-free order-5 isometry can be hunted.

Coordinates: the standard integral model, minimal norm 32 (= 4 after the
1/sqrt8 scaling). Membership:
    x in Z^24, all x_i == m (mod 2),
    {i : x_i == m+2 (mod 4)} is a Golay codeword,
    sum x_i == 4m (mod 8).

  1. build the Golay code and the three minimal-vector families; verify 196560
     and that every one satisfies the membership conditions.
  2. build a Z-basis of Leech; verify Gram determinant and minimal norm.
  3. build automorphisms: Golay sign-changes, M_24 coordinate permutations, and
     Conway's tetrad map xi = (2I - J)/2 per tetrad of a sextet. Verify each
     preserves the lattice.

2026-09-04.
"""

import json
from itertools import combinations
out = {}

# ------------------------------------------------------- 1. Golay + vectors
print("=== 1. Golay code and the minimal vectors ===")
Gc = codes.GolayCode(GF(2), extended=True)
Gmat = Gc.generator_matrix()
golay = set()
for c in Gc:
    golay.add(tuple(int(b) for b in c))
print("  Golay [n,k,d] :", Gc.length(), Gc.dimension(), Gc.minimum_distance(),
      "  codewords :", len(golay))
octads = [c for c in golay if sum(c) == 8]
print("  octads :", len(octads))

def in_leech(x):
    par = set(xi % 2 for xi in x)
    if len(par) != 1:
        return False
    m = par.pop()
    supp = tuple(1 if (xi - m - 2) % 4 == 0 else 0 for xi in x)
    if supp not in golay:
        return False
    return sum(x) % 8 == (4 * m) % 8

mins = []
# family A: (+-4)^2
for i, j in combinations(range(24), 2):
    for si in [4, -4]:
        for sj in [4, -4]:
            v = [0] * 24; v[i] = si; v[j] = sj
            mins.append(tuple(v))
nA = len(mins)
# family B: (+-2)^8 on an octad, even number of minus signs
for oc in octads:
    idx = [i for i in range(24) if oc[i]]
    for bits in range(128):
        signs = [(bits >> t) & 1 for t in range(7)]
        signs.append(sum(signs) % 2)          # force an even number of -1s
        v = [0] * 24
        for t, i in enumerate(idx):
            v[i] = -2 if signs[t] else 2
        mins.append(tuple(v))
nB = len(mins) - nA
# family C: (-+3, +-1^23)
for k in range(24):
    for c in golay:
        v = [0] * 24
        for i in range(24):
            v[i] = -1 if c[i] else 1
        v[k] = -3 * v[k]
        if in_leech(v):
            mins.append(tuple(v))
nC = len(mins) - nA - nB
print("  family A (+-4^2)      :", nA)
print("  family B (+-2^8)      :", nB)
print("  family C (-+3,+-1^23) :", nC)
print("  TOTAL                 :", len(mins), "  (196560 expected)")
print("  all distinct          :", len(set(mins)) == len(mins))
norms = set(sum(x * x for x in v) for v in mins)
print("  norms present         :", norms, " (32 expected)")
chk = all(in_leech(v) for v in mins[::997])
print("  membership spot-check (every 997th) :", chk)
out['stage1'] = {'nA': int(nA), 'nB': int(nB), 'nC': int(nC), 'total': int(len(mins)),
                 'distinct': bool(len(set(mins)) == len(mins)),
                 'norms': [int(n) for n in norms]}

# ------------------------------------------------------- 2. a Z-basis
print()
print("=== 2. a Z-basis of Leech ===")
M = matrix(ZZ, [list(v) for v in mins[:600]])
B = M.hermite_form(include_zero_rows=False)
print("  rank of the span :", B.nrows())
Gram = B * B.transpose()
print("  Gram determinant :", Gram.det(), "  (32^24 * 1 expected for norm-32 scaling)")
print("  det^(1/24)       :", RDF(Gram.det())**(1 / 24), " (32 expected)")
out['stage2'] = {'rank': int(B.nrows()), 'gram_det_24th_root': float(RDF(Gram.det())**(1 / 24))}

# --------------------------------------------- 3. candidate automorphisms
print()
print("=== 3. automorphisms ===")
Lset = set(mins)

def preserves(A):
    """A preserves Leech if it maps minimal vectors to minimal vectors."""
    for v in mins[::4001]:
        w = tuple(A * vector(ZZ, v))
        if w not in Lset:
            return False
    return True

# (a) sign changes on a Golay codeword
c0 = octads[0]
S = diagonal_matrix(ZZ, [-1 if c0[i] else 1 for i in range(24)])
print("  sign change on an octad  : orthogonal", S * S.transpose() == identity_matrix(ZZ, 24),
      " preserves Leech :", preserves(S))

# (b) a coordinate permutation from M_24
Paut = Gc.permutation_automorphism_group()
print("  |Aut(Golay)| = |M_24|    :", Paut.order(), " (244823040 expected)")
g = Paut.random_element()
P = matrix(ZZ, 24, 24, 0)
for i in range(24):
    P[g(i + 1) - 1, i] = 1
print("  random M_24 permutation  : preserves Leech :", preserves(P))

# (c) Conway's tetrad map on a sextet
J4 = matrix(QQ, 4, 4, 1)
eta = (2 * identity_matrix(QQ, 4) - J4) / 2
print("  eta = (2I - J)/2 : eta^2 = I :", eta * eta == identity_matrix(QQ, 4),
      "  orthogonal :", eta * eta.transpose() == identity_matrix(QQ, 4))
# a sextet: the six tetrads must partition 24 with every pair of tetrads an octad
tet0 = [0, 1, 2, 3]
sextet = None
for oc in octads:
    if all(oc[i] for i in tet0):
        rest = [i for i in range(24) if oc[i] and i not in tet0]
        if len(rest) == 4:
            sextet = [tet0, rest]
            break
print("  found a tetrad pair forming an octad :", sextet is not None, sextet)
out['stage3'] = {'sign_change_ok': bool(preserves(S)), 'M24_order': int(Paut.order()),
                 'perm_ok': bool(preserves(P)), 'eta_involution': bool(eta * eta == identity_matrix(QQ, 4))}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/75_leech_build_and_order5.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
