# prime_ladder (2026-12-14). Tom: "Yes, build them" (the prime ladder: Construction A of the extended QR code, p = 7 mod 8).
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_prime_ladder/RUN.md):
#   QUESTION: for every prime p = 7 (mod 8), p < 200, built as the Lean extQRGen p (row k = indicator of Q + k, Q the
#   nonzero squares, then the parity digit at index p): (a) |Q| = (p-1)/2, -1 not in Q, 2 in Q, |Q n (Q - d)| = (p-3)/4
#   for d != 0; (b) row weights (p+1)/2 = 0 mod 4, G G^T = 0; (c) dim (p+1)/2, self-dual; (d) Construction A with
#   x.y/2: Gram integral, even, det 1; (e) A2, A4 by pair-sum collisions of the columns; minimum distance and weight
#   distribution where cheap (p <= 47); (f) span of the shifts against Sage's QuadraticResidueCode (up to x -> -x) and
#   the extension against ExtendedQuadraticResidueCode; (g) the Lean literals tau7, tau23, rho, sigma and the tree's
#   qrGenF formula; (h) rank 32: QR(31)^ against RM(2,5); (i) control: p != 7 mod 8, p < 60, not self-orthogonal.
#   HYPOTHESIS: (a)-(d) hold for all twelve primes; A2 = 0; A4 = 14 at p = 7, 0 for p >= 23; d = 4, 8, 8, 12 at
#   p = 7, 23, 31, 47; (f) equal up to x -> -x; (g) all hold; (h) same weight distribution, not permutation equivalent;
#   (i) every control fails self-orthogonality.
#   REFUTES (stop): (a)-(d) failing for some p; A4 != 0 at p = 23 or 31; any failure in (g); permutation equivalence in
#   (h). A failure in (f) refutes only the docstring's identification; a self-orthogonal control refutes only the reading
#   that p = 7 mod 8 is needed.
# Run: sage -python compute/sage/prime_ladder/prime_ladder.py > compute/receipts/2026-12-14_prime_ladder/log.txt
import os
import re
import time
from itertools import combinations

from sage.all import GF, ZZ, LinearCode, Mod, PolynomialRing, codes, identity_matrix, matrix, prime_range, prod

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..", "..")
LEAN = open(os.path.join(ROOT, "Vendor", "Whole", "Dec14", "PrimeLadder", "PrimeLadder.lean")).read()
LADDER = open(os.path.join(ROOT, "Vendor", "Whole", "Dec14", "CodeLadder", "CodeLadder.lean")).read()
F = GF(2)
STOP = []
SOFT = []


def check(name, ok, detail="", stop=True):
    print(("PASS " if ok else "FAIL ") + name + ("   " + detail if detail else ""), flush=True)
    if not ok:
        (STOP if stop else SOFT).append(name)


def lean_list(src, name):
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\n?\s*!\[(.*?)\]", src, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(",")]


def lean_matrix(src, name):
    m = re.search(r"def " + re.escape(name) + r"\b[^\n]*:=\s*\n?\s*!!\[(.*?)\]", src, re.S)
    return [[int(x) for x in row.split(",")] for row in m.group(1).split(";")]


def squares(p):
    return set((x * x) % p for x in range(1, p))


def shift_rows(p, S):
    """Row k: the indicator of S + k on the residues 0..p-1 (the Lean `ind p S k`)."""
    return [[1 if ((j - k) % p) in S else 0 for j in range(p)] for k in range(p)]


def ext_rows(p, S):
    """The Lean `extQRGen p`: each shift row followed by its parity digit."""
    return [r + [sum(r) % 2] for r in shift_rows(p, S)]


def pair_sum_counts(cols):
    """A2 = number of equal column pairs; A4 = number of 4-sets with h_a + h_b + h_c + h_d = 0 (columns as ints)."""
    n = len(cols)
    a2 = sum(1 for a, b in combinations(range(n), 2) if cols[a] == cols[b])
    buckets = {}
    for a, b in combinations(range(n), 2):
        buckets.setdefault(cols[a] ^ cols[b], []).append((a, b))
    quads = set()
    for pairs in buckets.values():
        for (a, b), (c, d) in combinations(pairs, 2):
            if len({a, b, c, d}) == 4:
                quads.add(tuple(sorted((a, b, c, d))))
    return a2, len(quads)


def qr_poly_code(p):
    """The QR code by its definition (Sage's docstring for QuadraticResidueCode): the cyclic code of length p with
    generator polynomial prod_{i in Q} (x - alpha^i), alpha a primitive p-th root of unity over GF(2)."""
    m = Mod(2, p).multiplicative_order()
    K = GF(2 ** m, "z")
    alpha = K.gen() ** ((2 ** m - 1) // p)
    x = PolynomialRing(K, "x").gen()
    g = prod(x - alpha ** i for i in squares(p))
    coeffs = [c.polynomial()[0] if c.polynomial().degree() <= 0 else None for c in g.list()]
    assert all(c is not None for c in coeffs), "generator polynomial not over GF(2)"
    gl = [int(c) for c in coeffs]
    k = p - (len(gl) - 1)
    return matrix(F, [[gl[j - i] if 0 <= j - i < len(gl) else 0 for j in range(p)] for i in range(k)])


def constrA_gram(basis_rows, n):
    """Basis of Construction A (HNF of the lifted code basis and 2I) and its Gram matrix B B^T."""
    M = matrix(ZZ, [[int(x) for x in r] for r in basis_rows] + list(2 * identity_matrix(ZZ, n)))
    H = M.echelon_form()
    B = matrix(ZZ, [r for r in H.rows() if not r.is_zero()])
    return B, B * B.transpose()


PRIMES = [p for p in prime_range(200) if p % 8 == 7]
print("primes p = 7 mod 8 below 200:", PRIMES)
SUMMARY = []
CODES = {}
for p in PRIMES:
    t = time.time()
    Q = squares(p)
    N = set(range(1, p)) - Q
    # (a) the squares
    diff = sorted(set(len(Q & set((y - d) % p for y in Q)) for d in range(1, p)))
    check(f"p={p} (a) |Q|=(p-1)/2, -1 not in Q, 2 in Q", len(Q) == (p - 1) // 2 and (p - 1) not in Q and 2 in Q)
    check(f"p={p} (a) |Q n (Q-d)| over d != 0", diff == [(p - 3) // 4], f"values {diff}, (p-3)/4 = {(p - 3) // 4}")
    # (b) rows
    G = matrix(F, ext_rows(p, Q))
    wts = sorted(set(sum(int(x) for x in r) for r in G.rows()))
    check(f"p={p} (b) row weights", wts == [(p + 1) // 2] and (p + 1) // 2 % 4 == 0, f"{wts}")
    check(f"p={p} (b) G G^T = 0", (G * G.transpose()).is_zero())
    # (c) dimension and self-duality
    C = LinearCode(G)
    k = C.dimension()
    check(f"p={p} (c) dim = (p+1)/2", k == (p + 1) // 2, f"dim {k}")
    check(f"p={p} (c) self-dual", C.is_self_dual())
    # the unextended span against the nonsquare span: they fill F_2^p (the Lean sup_eq_top)
    G0q = matrix(F, shift_rows(p, Q))
    G0n = matrix(F, shift_rows(p, N))
    check(f"p={p} (c) <Q+k> + <N+k> = F2^p, dims", G0q.stack(G0n).rank() == p and G0q.rank() == G0n.rank() == k,
          f"ranks {G0q.rank()}, {G0n.rank()}, sum-span {G0q.stack(G0n).rank()}")
    # (d) Construction A
    basis = C.generator_matrix().echelon_form().rows()
    B, BBt = constrA_gram(basis, p + 1)
    integral = all(x % 2 == 0 for x in BBt.list())
    even = all(BBt[i, i] % 4 == 0 for i in range(p + 1))
    det = (BBt / 2).det() if integral else None
    check(f"p={p} (d) Construction A: rank, integral, even, det 1",
          B.nrows() == p + 1 and integral and even and det == 1, f"rank {B.nrows()}, det {det}")
    # (e) low weights
    Hcols = [int("".join(str(int(C.generator_matrix()[i, j])) for i in range(k)), 2) for j in range(p + 1)]
    a2, a4 = pair_sum_counts(Hcols)
    roots = 2 * (p + 1) + 16 * a4
    dmin = None
    dist = None
    if p <= 47:
        dmin = C.minimum_distance()
        wd = C.weight_distribution()
        dist = {i: int(c) for i, c in enumerate(wd) if c}
        check(f"p={p} (e) weight distribution doubly even, A4 agrees", all(i % 4 == 0 for i in dist) and dist.get(4, 0) == a4,
              f"{dist}")
    check(f"p={p} (e) A2 = 0", a2 == 0)
    if p in (23, 31):
        check(f"p={p} (e) A4 = 0 (Lean minimum weight 8)", a4 == 0, f"A4 = {a4}")
    print(f"     p={p}: A4 = {a4}, vectors with x.x = 4: {roots}, d = {dmin if dmin is not None else 'not computed'}")
    # (f) the QR code: by its generator polynomial (always), and Sage's library constructors (where they run)
    span0 = G0q.row_space()
    neg = matrix(F, [[r[(-j) % p] for j in range(p)] for r in G0q.rows()]).row_space()
    Gpoly = qr_poly_code(p)
    which = "equal" if span0 == Gpoly.row_space() else ("equal after x -> -x" if neg == Gpoly.row_space() else "different")
    check(f"p={p} (f) span of shifts vs prod_(i in Q) (x - alpha^i)", which != "different", which, stop=False)
    ext_rs = G.row_space()
    negext = matrix(F, [[r[(-j) % p] for j in range(p)] + [r[p]] for r in G.rows()]).row_space()
    try:
        Qs = codes.QuadraticResidueCode(p, F)
        Es = codes.ExtendedQuadraticResidueCode(p, F)
        sage_rs = Qs.generator_matrix().row_space()
        lib = "equal" if span0 == sage_rs else ("equal after x -> -x" if neg == sage_rs else "different")
        whichx = "equal" if ext_rs == Es.generator_matrix().row_space() else (
            "equal after x -> -x" if negext == Es.generator_matrix().row_space() else "different")
        check(f"p={p} (f) span of shifts vs Sage QuadraticResidueCode", lib != "different", lib, stop=False)
        check(f"p={p} (f) extension vs Sage ExtendedQuadraticResidueCode", whichx != "different", whichx, stop=False)
    except TypeError as err:
        whichx = "Sage library error"
        print(f"NOTE p={p} (f) Sage's codes.QuadraticResidueCode raises TypeError ({err}); compared by polynomial only")
    CODES[p] = (C, G)
    SUMMARY.append((p, k, a2, a4, roots, dmin, dist, which, whichx, round(time.time() - t, 2)))

# (g) the Lean literals
tau7 = lean_list(LEAN, "tau7")
tau23 = lean_list(LEAN, "tau23")
rho = lean_list(LEAN, "rho")
sigma = lean_list(LEAN, "sigma")
ham = matrix(F, lean_matrix(LADDER, "hamGen"))
golay = matrix(F, lean_matrix(LADDER, "golayGen"))
check("(g) tau7, tau23, rho, sigma are permutations",
      sorted(tau7) == list(range(8)) and all(sorted(x) == list(range(24)) for x in (tau23, rho, sigma)))
for name, p, tau, target in (("tau7 -> hamGen", 7, tau7, ham), ("tau23 -> golayGen", 23, tau23, golay)):
    G = CODES[p][1]
    relab = matrix(F, [[r[tau[i]] for i in range(p + 1)] for r in G.rows()])
    check(f"(g) {name}: relabelled code = target code", relab.row_space() == target.row_space())
check("(g) sigma o rho = tau23", [sigma[rho[i]] for i in range(24)] == tau23)


def isSq31(d):
    return any(y * y % 31 == d for y in range(31))


qrGenF = matrix(F, [[1] * 32 if t == 31 else
                    [1 if x < 31 and ((x + 31 - t) % 31 == 0 or not isSq31((x + 31 - t) % 31)) else 0 for x in range(32)]
                    for t in range(32)])
check("(g) tree's qrGenF (Rung32 formula) spans the code of extQRGen 31", qrGenF.row_space() == CODES[31][1].row_space())

# (h) rank 32
RM = codes.BinaryReedMullerCode(2, 5)
wq = [int(c) for c in CODES[31][0].weight_distribution()]
wr = [int(c) for c in RM.weight_distribution()]
check("(h) QR(31)^ and RM(2,5): same weight distribution", wq == wr,
      str({i: c for i, c in enumerate(wq) if c}))
equiv = CODES[31][0].is_permutation_equivalent(LinearCode(RM.generator_matrix()))
check("(h) QR(31)^ and RM(2,5) not permutation equivalent", not equiv, f"is_permutation_equivalent = {equiv}")

# (i) controls
controls = [p for p in prime_range(60) if p % 8 != 7]
for p in controls:
    G = matrix(F, ext_rows(p, squares(p)))
    gram = G * G.transpose()
    bad = [(i, j) for i in range(p) for j in range(p) if gram[i, j] != 0]
    first = bad[0] if bad else None
    check(f"(i) control p={p} (p mod 8 = {p % 8}) not self-orthogonal", bool(bad),
          f"first nonzero entry {first}, {len(bad)} of {p * p}", stop=False)

print()
print("summary: p | dim | A2 | A4 | x.x=4 vectors | d | weight distribution | QR code | extended | seconds")
for row in SUMMARY:
    print(" | ".join(str(x) for x in row))
print()
print("stops:", STOP if STOP else "none")
print("soft failures:", SOFT if SOFT else "none")
print(f"wall time {time.time() - T0:.1f} s")
