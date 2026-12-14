# ogg_shtuka (2026-12-14). Tom: "if we know what the leech lattice is and the monster group is that our rossetta stone",
# then "Ogg to the shtuka".
# Proposal (written before the run; the same text, with the objects, is in compute/receipts/2026-12-14_ogg_shtuka/RUN.md):
#   QUESTION: for every prime p <= 9999, n = number of supersingular j mod p (roots of supersingular_j_polynomial, which
#   leaves out 0 and 1728, with 0 and 1728 added when supersingular),
#   f = number of them in F_p: (1) is n = f exactly at the 15 primes of monsterPrimes; (2) is n = genus X0(p) + 1;
#   (3) for p >= 5 is (n - f)/2 = genus X0(p)+ = (g + 1)/2 - nu/4, nu = h(-4p) (+ h(-p) when p = 3 mod 4) from reduced
#   binary forms; for p <= 600: (4) is the Brandt matrix at the ramified prime an involution with trace f; (5) is
#   dim S2(Gamma0(p))^{w_p = +1} (modular symbols, sign 1) equal to (n - f)/2; for p <= 9999: (6) does every elliptic curve
#   of prime conductor p with root number -1 (Cremona) sit at a prime with n > f, (7) with at most (n - f)/2 isogeny
#   classes; (8) is 2^46 3^20 5^9 7^6 11^2 13^3 17 19 23 29 31 41 47 59 71 the Monster's published order
#   808017424794512875886459904961710757005754368000000000, with prime support monsterPrimes?
#   HYPOTHESIS: yes to all eight.
#   REFUTES: n = f outside the list or n > f inside it (a stop); any mismatch in (2)-(5); any root-number -1 curve at a prime
#   with n = f.
#   NODES: (none)
#
# Run: sage compute/sage/ogg_shtuka/ogg_shtuka.sage > compute/receipts/2026-12-14_ogg_shtuka/log.txt 2>&1

import time, subprocess
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out("ogg_shtuka  sage %s  commit %s" % (version(), COMMIT))
out()

MONSTER = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
PMAX, PSMALL = 9999, 600

def h(D):
    return len(BinaryQF_reduced_representatives(D, primitive_only=True))

rows = {}
bad = {1: [], 2: [], 3: []}
for p in prime_range(2, PMAX + 1):
    F = supersingular_j_polynomial(p)   # leaves out j = 0 and j = 1728 (its documentation)
    assert F.is_squarefree()
    roots = F.roots(multiplicities=False)
    n, f = F.degree(), len(roots)
    extra = set()
    for j0 in [0, 1728]:
        if EllipticCurve_from_j(GF(p)(j0)).is_supersingular():
            extra.add(GF(p)(j0))
    assert not any(F(j0) == 0 for j0 in extra)
    n, f = n + len(extra), f + len(extra)   # 0 and 1728 lie in F_p
    g = Gamma0(p).genus()
    gp = None
    if p >= 5:
        nu = h(-4 * p) + (h(-p) if p % 4 == 3 else 0)
        num = 2 * (g + 1) - nu
        assert num % 4 == 0, (p, g, nu)
        gp = num // 4
    rows[p] = (n, f, g, gp)
    if (n == f) != (p in MONSTER):
        bad[1].append(p)
    if n != g + 1:
        bad[2].append(p)
    if gp is not None and (n - f) != 2 * gp:
        bad[3].append(p)
out("primes p <= %d: %d" % (PMAX, len(rows)))
out("(1) primes with n = f: %s" % [p for p in rows if rows[p][0] == rows[p][1]])
out("    equal to monsterPrimes: %s;  mismatches: %s" % ([p for p in rows if rows[p][0] == rows[p][1]] == MONSTER, bad[1]))
out("(2) n = genus X0(p) + 1 failures: %s" % bad[2])
out("(3) (n - f)/2 = genus X0(p)+ failures (p >= 5): %s" % bad[3])
out("    first rows p: n f g g+ (n-f)/2")
for p in prime_range(2, 200):
    n, f, g, gp = rows[p]
    out("    %4d: %3d %3d %3d %4s %3d%s" % (p, n, f, g, gp, (n - f) // 2, "   Monster" if p in MONSTER else ""))
out("    smallest prime with (n - f)/2 = k, k = 0..6: %s" % [min(p for p in rows if (rows[p][0] - rows[p][1]) // 2 == k) for k in range(7)])
out("[%.1fs]" % (time.time() - T0))
out()

out("(4)-(5) p <= %d: the Brandt matrix at the ramified prime, and the Fricke-even sector" % PSMALL)
bad4, bad5 = [], []
for p in prime_range(2, PSMALL + 1):
    n, f, g, gp = rows[p]
    B = BrandtModule(p).hecke_matrix(p)
    if not (B * B == 1 and B.trace() == f and B.nrows() == n):
        bad4.append((p, B.nrows(), B.trace()))
    S = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
    if S.dimension() == 0:
        dplus = 0
    else:
        W = S.atkin_lehner_operator(p).matrix()
        dplus = (W - 1).right_kernel().dimension()
    if dplus != (n - f) // 2:
        bad5.append((p, dplus, (n - f) // 2))
out("(4) Brandt B(p): involution, size n, trace f; failures: %s" % bad4)
out("(5) dim S2(Gamma0(p))^{w_p=+1} = (n - f)/2; failures: %s" % bad5)
out("[%.1fs]" % (time.time() - T0))
out()

out("(6)-(7) elliptic curves of prime conductor p <= %d (Cremona optimal curves, one per isogeny class)" % PMAX)
C = CremonaDatabase()
neg_at_monster, over, ncurves, nneg = [], [], 0, 0
for p in prime_range(11, PMAX + 1):
    Es = list(cremona_optimal_curves([p]))
    if not Es:
        continue
    neg = [E for E in Es if E.root_number() == -1]
    ncurves += len(Es)
    nneg += len(neg)
    n, f, g, gp = rows[p]
    if neg and n == f:
        neg_at_monster.append(p)
    if len(neg) > (n - f) // 2:
        over.append((p, len(neg), (n - f) // 2))
out("    isogeny classes of prime conductor: %d, with root number -1: %d" % (ncurves, nneg))
out("(6) root-number -1 classes at a prime with n = f: %s" % neg_at_monster)
out("(7) more root-number -1 classes than (n - f)/2: %s" % over)
out("    Monster primes with a curve of conductor p: %s" % [(p, [E.label() for E in cremona_optimal_curves([p])]) for p in MONSTER if list(cremona_optimal_curves([p]))])
out("[%.1fs]" % (time.time() - T0))
out()

out("(8) the Monster's order")
MORDER = 808017424794512875886459904961710757005754368000000000
prod_ = 2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71
out("    product of the factorisation = published order: %s" % (prod_ == MORDER))
out("    factor(published order) = %s" % factor(MORDER))
out("    prime support = monsterPrimes: %s" % ([q for q, _ in factor(MORDER)] == MONSTER))
out()
out("total wall time %.1fs" % (time.time() - T0))
