# ogg_rings (2026-12-14). Tom: "we might need to use the generalizaiton past the brandt matrix ... we have other more
# gernal methods now", then "the rings".
# Proposal (written before the run; the same text, with the objects, is in compute/receipts/2026-12-14_ogg_rings/RUN.md):
#   QUESTION: for every prime 5 <= p <= 1200, I_i the right ideal classes of Sage's maximal order in B_{p,inf}, R_i the left
#   orders, r = number of i whose trace-zero part represents p under the reduced norm, n, f as in ogg_shtuka: (1) is the
#   number of classes n; (2) is r = f; (3) is r = n exactly at the Monster primes >= 5; (4) for p <= 200, do the rings fall
#   into types (ternary trace-zero form up to equivalence), is "contains sqrt(-p)" constant on types, is the number of
#   types containing sqrt(-p) the number of j in F_p, with each type without it a Frobenius-swapped pair?
#   HYPOTHESIS: yes to (1)-(3) at every prime; (4) yes, the types without sqrt(-p) number (n - f)/2.
#   REFUTES: any prime with r != f, or r = n off the Monster list (a stop for citing the ring reading of Ogg).
#   NODES: (none)
#
# Run: sage compute/sage/ogg_rings/ogg_rings.sage > compute/receipts/2026-12-14_ogg_rings/log.txt 2>&1

import time, subprocess
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out("ogg_rings  sage %s  commit %s" % (version(), COMMIT))
out()

MONSTER = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
PMAX, PTYPES = 1200, 200

def trace_zero_form(R):
    """The reduced norm on the trace-zero elements of the order R, as an integral ternary form Q(v) = nrd(v . gens)."""
    B = R.basis()
    t = matrix(ZZ, [[b.reduced_trace() for b in B]])
    K = t.right_kernel_matrix()
    gens = [sum(c * b for c, b in zip(row, B)) for row in K.rows()]
    M = matrix(ZZ, 3, 3, lambda i, j: (gens[i] * gens[j].conjugate()).reduced_trace())
    return QuadraticForm(ZZ, M)

def ss_counts(p):
    F = supersingular_j_polynomial(p)   # leaves out 0 and 1728
    n, f = F.degree(), len(F.roots())
    e = set(GF(p)(j0) for j0 in [0, 1728] if EllipticCurve_from_j(GF(p)(j0)).is_supersingular())
    return n + len(e), f + len(e)

bad1, bad2, all_at = [], [], []
type_rows, bad4 = [], []
for p in prime_range(5, PMAX + 1):
    I = BrandtModule(p).right_ideals()
    forms = [trace_zero_form(J.left_order()) for J in I]
    has = [Q.representation_number_list(p + 1)[p] > 0 for Q in forms]
    r = sum(has)
    n, f = ss_counts(p)
    if len(I) != n:
        bad1.append((p, len(I), n))
    if r != f:
        bad2.append((p, r, f))
    if r == len(I):
        all_at.append(p)
    if p <= PTYPES:
        types = []   # [representative form, has sqrt(-p), number of classes]
        for Q, h_ in zip(forms, has):
            for T in types:
                if Q.is_globally_equivalent_to(T[0]):
                    if T[1] != h_:
                        bad4.append((p, "sqrt(-p) not constant on a type"))
                    T[2] += 1
                    break
            else:
                types.append([Q, h_, 1])
        with_ = [T for T in types if T[1]]
        without = [T for T in types if not T[1]]
        ok = (len(with_) == f and all(T[2] == 1 for T in with_) and len(without) == (n - f) // 2
              and all(T[2] == 2 for T in without))
        if not ok:
            bad4.append((p, n, f, [(T[1], T[2]) for T in types]))
        type_rows.append((p, n, f, len(types), len(with_), len(without)))
out("primes 5 <= p <= %d: %d" % (PMAX, len(prime_range(5, PMAX + 1))))
out("(1) classes != n: %s" % bad1)
out("(2) r != f: %s" % bad2)
out("(3) primes with every ring containing sqrt(-p): %s" % all_at)
out("    equal to the Monster primes >= 5: %s" % (all_at == [q for q in MONSTER if q >= 5]))
out("(4) p <= %d: types (p, n, f, types, with sqrt(-p), without); failures: %s" % (PTYPES, bad4))
for row in type_rows[:20]:
    out("    %s" % (row,))
out()
out("total wall time %.1fs" % (time.time() - T0))
