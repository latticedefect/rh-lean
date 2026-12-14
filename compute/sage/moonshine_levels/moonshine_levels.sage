# moonshine_levels (2026-12-14). Tom: "run the composite level moonshine test yes explore what we have already to connect".
# Proposal (written before the run; the same text, with the literature, is in compute/receipts/2026-12-14_moonshine_levels/RUN.md):
#   QUESTION: (A) for N in {2,3,5,6,7,10,11,13}, primes p not dividing N, p <= 150: is the Brandt matrix at p on
#   BrandtModule(p, N) an involution with trace f, and is (n - f)/2 = genus X0(Np)+p - genus X0(N) (Aricheta Thm 1.1 for
#   X = X0(N))? (B) for N <= 120, genus X0(N)+ (all Atkin-Lehner); for genus-zero N, R_N = {p not dividing N :
#   genus X0(Np)+ = 0}, Np <= 500. (C) from GAP's table of M: F_p = class pa and its algebraic conjugates of order p;
#   P_C = {p not dividing N : some class x of order Np has x^alpha = C, x^beta in F_p} (alpha = 1 mod N, 0 mod p; beta =
#   0 mod N, 1 mod p); is R_N = P_{Na} wherever Na exists, and which other classes of order N match? (D) which N <= 120 have
#   X0(N)+ of genus 0 and no Monster class of order N, and which Monster orders N have X0(N)+ of positive genus? (E) N = 1.
#   HYPOTHESIS: (A) yes; (B)-(C) R_N = P_{Na} wherever X0(N)+ has genus 0 and Na exists; (D) N = 49 and possibly a few
#   others; (E) yes.
#   REFUTES: any failure in (A); any N with R_N != P_{Na}; a prime in R_N with Np > 119.
#   NODES: (none)
#
# Run: sage compute/sage/moonshine_levels/moonshine_levels.sage > compute/receipts/2026-12-14_moonshine_levels/log.txt 2>&1

import time, subprocess

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out("moonshine_levels  sage %s  commit %s" % (version(), COMMIT))
out()

MONSTER_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
NMAX, MMAX = 120, 500

def exact_prime_power_divisors(M):
    return [q ** k for q, k in factor(M)]

_cusp = {}
def cusp(M):
    if M not in _cusp:
        _cusp[M] = ModularSymbols(M, 2, sign=1).cuspidal_subspace()
    return _cusp[M]

def genus_quotient(M, es):
    """genus of X0(M)/<w_e : e in es>: the dimension of the weight-2 cusp forms fixed by every w_e."""
    S = cusp(M)
    d = S.dimension()
    if d == 0 or not es:
        return d
    A = block_matrix([[S.atkin_lehner_operator(e).matrix() - 1] for e in es], subdivide=False)
    return A.right_kernel().dimension()

gplus = {}
for M in range(1, MMAX + 1):
    gplus[M] = genus_quotient(M, exact_prime_power_divisors(M))
out("genus X0(M)+ computed for M <= %d  [%.1fs]" % (MMAX, time.time() - T0))
out()

# (A) the shtuka's flip at composite level
out("(A) BrandtModule(p, N): the flip at the ramified prime against genus X0(Np)+p - genus X0(N)")
badA, rowsA = [], []
for N in [2, 3, 5, 6, 7, 10, 11, 13]:
    gN = Gamma0(N).genus()
    for p in prime_range(2, 151):
        if N % p == 0:
            continue
        H = BrandtModule(p, N).hecke_matrix(p)
        n, f = H.nrows(), H.trace()
        rhs = genus_quotient(N * p, [p]) - gN
        ok = (H * H == 1) and (n - f) % 2 == 0 and (n - f) // 2 == rhs
        if not ok:
            badA.append((N, p, n, f, rhs))
        rowsA.append((N, p, n, f, rhs))
out("    pairs (N, p): %d;  failures: %s" % (len(rowsA), badA))
for N in [2, 6, 10]:
    out("    N = %d: (p, n, f, (n-f)/2, genus X0(Np)+p - genus X0(N)) for p <= 47: %s"
        % (N, [(p, n, f, (n - f) // 2, r) for (NN, p, n, f, r) in rowsA if NN == N and p <= 47]))
out("[%.1fs]" % (time.time() - T0))
out()

# (B) the genus-zero + curves and their rationality primes
genus0 = [N for N in range(1, NMAX + 1) if gplus[N] == 0]
out("(B) N <= %d with genus X0(N)+ = 0 (%d): %s" % (NMAX, len(genus0), genus0))
R = {}
for N in genus0:
    R[N] = [p for p in prime_range(2, MMAX // N + 1) if N % p != 0 and gplus[N * p] == 0]
out("[%.1fs]" % (time.time() - T0))
out()

# (C) the Monster side
t = gap.CharacterTable('"M"')
names = [str(x) for x in gap.ClassNames(t)]
orders = [ZZ(x) for x in t.OrdersClassRepresentatives()]
ncl = len(names)
monster_orders = sorted(set(orders))
_pm = {}
def pm(k):
    k = ZZ(k)
    if k not in _pm:
        _pm[k] = [ZZ(x) - 1 for x in gap.PowerMap(t, k)]
    return _pm[k]
def fricke(p):
    i = names.index("%da" % p)
    return set(pm(k)[i] for k in range(1, p) if gcd(k, p) == 1)
def P_of(c):
    N = orders[c]
    res = []
    for p in prime_range(2, 120):
        if N % p == 0 or N * p > max(monster_orders):
            continue
        Fp = fricke(p) if p in MONSTER_PRIMES else set()
        if not Fp:
            continue
        alpha = crt(1, 0, N, p) % (N * p)
        beta = crt(0, 1, N, p) % (N * p)
        if any(orders[x] == N * p and pm(alpha)[x] == c and pm(beta)[x] in Fp for x in range(ncl)):
            res.append(p)
    return res

out("(C) R_N (genus X0(Np)+ = 0, Np <= %d) against P_C (the centraliser of C contains a Fricke element of order p)" % MMAX)
out("    columns: N, R_N, P_{Na}, R_N = P_{Na}, every class of order N whose P_C = R_N")
mism, beyond = [], []
for N in genus0:
    cls = [c for c in range(ncl) if orders[c] == N]
    Pc = {names[c]: P_of(c) for c in cls}
    Na = "%da" % N
    PNa = Pc.get(Na)
    match = [nm for nm, P in Pc.items() if P == R[N]]
    eq = (PNa == R[N]) if PNa is not None else None
    if eq is False:
        mism.append(N)
    if any(N * p > 119 for p in R[N]):
        beyond.append((N, [p for p in R[N] if N * p > 119]))
    out("    %3d  R=%s  P_%s=%s  %s  matching classes: %s" % (N, R[N], Na, PNa, eq, match))
out("    mismatches R_N != P_{Na}: %s" % mism)
out("    primes in R_N with Np > 119: %s" % beyond)
out("[%.1fs]" % (time.time() - T0))
out()

# (D)
out("(D) N <= %d with genus X0(N)+ = 0 and no Monster class of order N: %s" % (NMAX, [N for N in genus0 if N not in monster_orders]))
out("    Monster element orders N with genus X0(N)+ > 0: %s" % [(N, gplus[N]) for N in monster_orders if N <= MMAX and gplus[N] > 0])
out()

# (E)
out("(E) R_1 = %s;  equal to the Monster primes: %s" % (R[1], R[1] == MONSTER_PRIMES))
cM = ZZ(t.SizesCentralizers()[1])
out("    |M| from GAP = %s, prime support = Monster primes: %s" % (factor(cM), [q for q, _ in factor(cM)] == MONSTER_PRIMES))
out("    P_{1a} = %s" % P_of(names.index("1a")))
out()
out("total wall time %.1fs" % (time.time() - T0))
