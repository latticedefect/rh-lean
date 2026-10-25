# Part B with ell <= 150: Phi_ell over Z once per ell (Sage/PARI), reduced mod each p and evaluated at
# the F_{p^2} CM j's. One output line per ell, as soon as that ell finishes.
#   S(ell) = sum_{x,y} eta(x) conj(eta(y)) #Hom_ell(E_x, E_y) over the CM(D) points, vs 6 a_rho(ell).
import sys
sys.stdout.reconfigure(line_buffering=True)
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial

NCPU = 12
LMAX = 150
w3 = CyclotomicField(3).gen()
PS = [167, 1013, 5003, 20021, 50021]
PS = [q if (is_prime(q) and q % 3 == 2) else next(r for r in range(q, q + 200) if is_prime(r) and r % 3 == 2) for q in PS]
DS = [-108, -243]
cube_of = {-108: 2, -243: 3}

def dirichlet_div_by_zeta(a, N):
    return {n: sum(moebius(d) * a[n // d] for d in divisors(n)) for n in range(1, N + 1)}
def artin_coeffs(c, N):
    zl = NumberField(polygen(QQ)**3 - c, 't').zeta_coefficients(N)
    return dirichlet_div_by_zeta({n: zl[n - 1] for n in range(1, N + 1)}, N)
aLs = {D: artin_coeffs(cube_of[D], LMAX) for D in DS}

def mult_at(f, r):
    m = 0; X = f.parent().gen()
    while f != 0 and f(r) == 0:
        f = f // (X - r); m += 1
    return m

CM = {}
for q in PS:
    Fq = GF(q ** 2, 'b')
    for D in DS:
        xs = []
        for r, m in PolynomialRing(Fq, 'X')(hilbert_class_polynomial(D)).roots(): xs += [r] * m
        CM[(q, D)] = (Fq, xs)

@parallel(ncpus=NCPU)
def per_ell(ell):
    Phi = classical_modular_polynomial(ell)          # over Z, in X, Y
    out = {}
    for q in PS:
        if ell == q: continue
        Phiq = Phi.change_ring(GF(q))
        for D in DS:
            if D == -243 and ell == 3: continue
            Fq, xs = CM[(q, D)]
            if any(r in (Fq(0), Fq(1728)) for r in xs): out[(q, D)] = None; continue
            R = PolynomialRing(Fq, 'Y'); Y = R.gen()
            eta = [w3 ** k for k in range(len(xs))]
            tot = 0
            for a, jx in enumerate(xs):
                f = R(Phiq.change_ring(Fq)(jx, Y))
                for b, jy in enumerate(xs):
                    tot += eta[a] * eta[b].conjugate() * 2 * mult_at(f, jy)
            out[(q, D)] = tot
    return out

print("primes p:", PS, " ell <= %d" % LMAX)
res = {}
for (args, kw), val in per_ell(list(prime_range(2, LMAX))):
    ell = args[0]
    if isinstance(val, str):
        print("ell=%d ERROR %s" % (ell, val[:120])); continue
    cells = []
    for (q, D), S in sorted(val.items()):
        if ell == 2 and D == -108: continue
        tgt = 6 * aLs[D][ell]
        res[(q, D, ell)] = (S, tgt)
        cells.append("%d/%d:%s" % (q, D, "ok" if S == tgt else "DIFF(%s vs %s)" % (S, tgt)))
    print("ell=%-4d " % ell + "  ".join(cells))

print("\n== summary: first prime ell with S(ell) != 6 a_rho(ell)")
for D in DS:
    for q in PS:
        ells = sorted(l for (qq, DD, l) in res if qq == q and DD == D)
        fails = [l for l in ells if res[(q, D, l)][0] != res[(q, D, l)][1]]
        print("   D = %d, p = %6d: first failure ell = %s   (p/|D| = %.1f)" % (
            D, q, fails[0] if fails else ">%d" % LMAX, q / (-D)))
