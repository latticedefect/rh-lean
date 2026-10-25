# =============================================================================
# Receipt 53: what the Ricci-flow surgery preserves, in exact arithmetic
# =============================================================================
#
# DATE 2026-08-29.
#
# CONTEXT.  Ch4 Sec4.6.6 states that the normalised Ricci flow on B_2(167) kills
# four edges -- (0,1), (2,11), (7,8), (9,12) -- and that cutting them (discrete
# Perelman surgery) splits 15 = 12 + 3 into a core C = {1..10,13,14} and a shed
# {0,11,12}.  It further states that the core carries
#     100 %  of the golden (orbit-a) eigenvector weight,
#      80 %  of the Eisenstein (photon) weight,
#     det(core) = 21 = n_c b,  Tr(core) = 1,  Tr(shed) = 3,  zero triangles.
#
# Receipts 51/52 (same day) asked whether the WARD row-sum survives the flow.
# That was the wrong invariant: the flow is designed to destroy edges and the
# surgery disconnects three vertices, so the row-sum on the full graph cannot
# survive by construction.  The quantity Sec4.6.6 reports as exactly preserved
# is the GOLDEN sector, and that is what this receipt tests.
#
# WHAT THIS COMPUTES, all over QQ (no floating point anywhere)
#   1. the golden block as ker(B^2 + B - I) over QQ, with an integer basis;
#   2. its support, and whether the shed vertices carry exactly zero weight;
#   3. the photon (all-ones) weight on the core as an exact rational;
#   4. the surgery invariants det(core), Tr(core), Tr(shed);
#   5. which cut edges are spanned by golden basis vectors.
#
# REGISTERED PREDICTIONS (fixed before the run)
#   P-53a  the golden block over QQ has an integer basis supported inside the
#          core; the shed coordinates {0,11,12} are exactly 0 -- so the "100 %"
#          of Sec4.6.6 is an exact algebraic statement, not a numerical one.
#   P-53b  the photon weight on the core is exactly 12/15 = 4/5 = sigma_1/S,
#          since the photon is the all-ones right eigenvector and 12 of 15
#          vertices survive -- so the "80 %" is exactly the vertex ratio and
#          carries no extra information.
#   P-53c  det(core) = 21, Tr(core) = 1, Tr(shed) = 3, reproducing Sec4.6.6.
#
# A falsifier for P-53a: any nonzero shed coordinate in the golden block, which
# would make the 100 % numerical rather than exact.
# =============================================================================

from sage.all import *
import json, os

OUT_DIR = "_out"
if not os.path.isdir(OUT_DIR):
    os.makedirs(OUT_DIR)

p = 167
M = BrandtModule(p)
B = M.hecke_matrix(2)            # over ZZ
n = B.nrows()
weights = list(M.monodromy_weights())

DEAD_EDGES = [(0, 1), (2, 11), (7, 8), (9, 12)]
SHED = [0, 11, 12]
CORE = [v for v in range(n) if v not in SHED]

print("=" * 78)
print("RECEIPT 53: EXACT SURGERY INVARIANTS ON B_2(167)")
print("=" * 78)
print()
print("core = %s   (|core| = %d)" % (CORE, len(CORE)))
print("shed = %s   (|shed| = %d)" % (SHED, len(SHED)))
print("dead edges (Sec4.6.6) = %s" % (DEAD_EDGES,))
print("monodromy weights = %s" % weights)
print()

res = {'level': int(p), 'core': CORE, 'shed': SHED,
       'dead_edges': [list(e) for e in DEAD_EDGES]}

# -- 1. the golden block, exactly --------------------------------------------
print("-" * 78)
print("1. THE GOLDEN BLOCK  ker(B^2 + B - I)  over QQ")
print("-" * 78)
Bq = Matrix(QQ, B)
Gmat = Bq * Bq + Bq - identity_matrix(QQ, n)
K = Gmat.right_kernel()
print("  dim ker(B^2 + B - I) = %d" % K.dimension())
res['golden_dim'] = int(K.dimension())

basis = K.basis()
print("  rational basis:")
for v in basis:
    print("    %s" % list(v))

# integer basis: clear denominators
int_basis = []
for v in basis:
    den = lcm([QQ(x).denominator() for x in v])
    w = vector(ZZ, [ZZ(x * den) for x in v])
    g = gcd(list(w))
    if g != 0:
        w = vector(ZZ, [x // g for x in w])
    int_basis.append(w)
print("  primitive integer basis:")
for w in int_basis:
    print("    %s   support = %s"
          % (list(w), sorted([i for i in range(n) if w[i] != 0])))
res['golden_int_basis'] = [[int(x) for x in w] for w in int_basis]

# charpoly factor check
cp = Bq.charpoly()
x = cp.parent().gen()
golden_poly = x ** 2 + x - 1
print("  charpoly divisible by x^2 + x - 1 : %s" % (cp % golden_poly == 0))
res['charpoly_has_golden_factor'] = bool(cp % golden_poly == 0)
print()

# -- 2. support vs the shed ---------------------------------------------------
print("-" * 78)
print("2. GOLDEN SUPPORT vs THE SHED  (P-53a)")
print("-" * 78)
supports = [set(i for i in range(n) if w[i] != 0) for w in int_basis]
union_support = sorted(set().union(*supports)) if supports else []
print("  union of golden supports = %s" % union_support)
shed_hits = [i for i in union_support if i in SHED]
print("  shed coordinates carrying nonzero golden weight = %s" % shed_hits)
inside = all(i in CORE for i in union_support)
print("  golden block supported entirely inside the core : %s" % inside)
res['golden_support'] = [int(i) for i in union_support]
res['golden_shed_hits'] = [int(i) for i in shed_hits]
res['golden_inside_core'] = bool(inside)

# exact weight fraction: sum of squares over core / total, per basis vector
print()
print("  exact weight fraction on the core, per basis vector:")
fracs = []
for w in int_basis:
    tot = sum(ZZ(w[i]) ** 2 for i in range(n))
    cor = sum(ZZ(w[i]) ** 2 for i in CORE)
    fr = QQ(cor) / QQ(tot)
    fracs.append(fr)
    print("    %s -> %s  (= %s)" % (list(w), fr, "1" if fr == 1 else "< 1"))
res['golden_core_fractions'] = [str(f) for f in fracs]
print()

# -- 3. the photon, exactly ---------------------------------------------------
print("-" * 78)
print("3. THE PHOTON (all-ones) WEIGHT ON THE CORE  (P-53b)")
print("-" * 78)
ones = vector(QQ, [1] * n)
img = Bq * ones
print("  B . 1 = %s" % list(img))
print("  1 is a right eigenvector with eigenvalue 3 : %s"
      % (img == 3 * ones))
res['photon_is_eigenvector'] = bool(img == 3 * ones)
phot_frac = QQ(len(CORE)) / QQ(n)
print("  exact core weight fraction = |core|/n = %s = %s"
      % (phot_frac, phot_frac))
print("  4/5 (= sigma_1 / S) : %s" % (phot_frac == QQ(4) / QQ(5)))
res['photon_core_fraction'] = str(phot_frac)
print()

# -- 4. surgery invariants ----------------------------------------------------
print("-" * 78)
print("4. SURGERY INVARIANTS  (P-53c)")
print("-" * 78)
B_core = Bq.matrix_from_rows_and_columns(CORE, CORE)
B_shed = Bq.matrix_from_rows_and_columns(SHED, SHED)
print("  det(core) = %s   (Sec4.6.6 says 21 = n_c b)" % B_core.det())
print("  Tr(core)  = %s   (Sec4.6.6 says 1)" % B_core.trace())
print("  Tr(shed)  = %s   (Sec4.6.6 says 3 = n_c)" % B_shed.trace())
print("  Tr(full)  = %s   (sigma_1 = 4)" % Bq.trace())
print("  Tr(core)/Tr(full) = %s   (Bekenstein 1/4)"
      % (QQ(B_core.trace()) / QQ(Bq.trace())))
print("  det(full) = %s" % Bq.det())
res['det_core'] = int(B_core.det())
res['tr_core'] = int(B_core.trace())
res['tr_shed'] = int(B_shed.trace())
res['tr_full'] = int(Bq.trace())
res['det_full'] = int(Bq.det())
print()

# -- 5. cut edges vs golden basis --------------------------------------------
print("-" * 78)
print("5. CUT EDGES AND THE GOLDEN BASIS")
print("-" * 78)
for w in int_basis:
    sup = sorted([i for i in range(n) if w[i] != 0])
    if len(sup) == 2:
        a, b_ = sup
        is_dead = ((a, b_) in DEAD_EDGES) or ((b_, a) in DEAD_EDGES)
        print("  basis vector e_%d - e_%d : is a cut edge = %s"
              % (a, b_, is_dead))
    else:
        print("  basis vector with support %s (not a single edge)" % sup)
print()
for (u, v) in DEAD_EDGES:
    in_gold = any((w[u] != 0 or w[v] != 0) for w in int_basis)
    print("  cut edge (%d,%d): touched by the golden block = %s"
          % (u, v, in_gold))
print()

fn = os.path.join(OUT_DIR, "53_surgery_invariance_exact.json")
with open(fn, 'w') as fh:
    json.dump(res, fh, indent=1, default=str)
print("raw: %s" % fn)
