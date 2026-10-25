# Part B of twisted_cm.sage, unchanged except: Phi_ell(j, Y) comes from PARI polmodular evaluated at
# the finite-field j, and each (p, D, ell) result prints as soon as it finishes.
#   S(ell) = sum_{x,y} eta(x) conj(eta(y)) #Hom_ell(E_x, E_y) over the CM(D) points, vs 6 a_rho(ell).
import sys
sys.stdout.reconfigure(line_buffering=True)
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial

NCPU = 14
LMAX = 600
w3 = CyclotomicField(3).gen()

def mult_at(f, r):
    m = 0
    X = f.parent().gen()
    while f != 0 and f(r) == 0:
        f = f // (X - r); m += 1
    return m

def phi_at(ell, jx, F):
    f = pari.polmodular(ell, 0, jx.__pari__(), 'y')
    return PolynomialRing(F, 'Y')([F(c) for c in f.Vecrev()])

def dirichlet_div_by_zeta(a, N):
    return {n: sum(moebius(d) * a[n // d] for d in divisors(n)) for n in range(1, N + 1)}

def artin_coeffs(cube_of, N):
    zl = NumberField(polygen(QQ)**3 - cube_of, 't').zeta_coefficients(N)
    a = {n: zl[n - 1] for n in range(1, N + 1)}
    return dirichlet_div_by_zeta(a, N)

PS = [167, 1013, 5003, 20021, 50021]
PS = [q if (is_prime(q) and q % 3 == 2) else next(r for r in range(q, q + 200) if is_prime(r) and r % 3 == 2) for q in PS]
aLs = {2: artin_coeffs(2, LMAX), 3: artin_coeffs(3, LMAX)}
cube_of = {-108: 2, -243: 3}

# one check that the PARI evaluation agrees with Sage's Phi_5
F0 = GF(1013 ** 2, 'b')
j0 = PolynomialRing(F0, 'X')(hilbert_class_polynomial(-108)).roots()[0][0]
print("PARI polmodular(5) at j == Sage Phi_5(j, Y):",
      phi_at(5, j0, F0) == classical_modular_polynomial(5, j0).change_variable_name('Y'))
print("primes p:", PS)

@parallel(ncpus=NCPU)
def S_prime(q, D, ell):
    Fq = GF(q ** 2, 'b')
    rts = PolynomialRing(Fq, 'X')(hilbert_class_polynomial(D)).roots()
    xs = []
    for r, m in rts: xs += [r] * m
    eta = [w3 ** k for k in range(len(xs))]
    if any(r in (Fq(0), Fq(1728)) for r in xs):
        return None
    tot = 0
    for a, jx in enumerate(xs):
        f = phi_at(ell, jx, Fq)
        for b, jy in enumerate(xs):
            tot += eta[a] * eta[b].conjugate() * 2 * mult_at(f, jy)
    return tot

jobs = []
for q in PS:
    for D in [-108, -243]:
        for ell in prime_range(5 if D == -108 else 2, LMAX):
            if ell == q or (D == -243 and ell == 3): continue
            jobs.append((q, D, ell))
jobs.sort(key=lambda t: (t[2], t[0], t[1]))   # small ell first, so data arrives early

res = {}
print("p       D      ell   S(ell)   6a(ell)  match")
for (args, kw), val in S_prime(jobs):
    q, D, ell = args
    res[args] = val
    tgt = 6 * aLs[cube_of[D]][ell]
    print("%-6d  %-5d  %-4d  %-7s  %-7s  %s" % (q, D, ell, val, tgt, "ok" if val == tgt else "DIFF"))

print("\n== summary: first prime ell with S(ell) != 6 a_rho(ell)")
for D in [-108, -243]:
    for q in PS:
        done = sorted(ell for (qq, DD, ell) in res if qq == q and DD == D)
        fails = [ell for ell in done if res[(q, D, ell)] != 6 * aLs[cube_of[D]][ell]]
        print("   D = %d, p = %6d: first failure ell = %s   (p/|D| = %.1f, 4p/|D| = %.1f)" % (
            D, q, fails[0] if fails else ">%d" % LMAX, q / (-D), 4 * q / (-D)))
