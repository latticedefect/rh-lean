# Twisted CM vectors on the supersingular module vs OpenAI's L(eta, s), K = Q(sqrt(-3)).
#
# For a discriminant D = -3c^2 with class number h and a ring class character eta of Pic(O_c),
#   P_eta = sum_x eta(x) e_x  over the CM(D) points x (roots of H_D mod p, p inert in K),
#   S(n)  = sum_{x,y} eta(x) conj(eta(y)) #Hom_n(E_x, E_y).
# In characteristic 0, Hom(E_x, E_y) is the binary CM lattice, so for n below a cutoff
#   S(n) = h * w * a_eta(n),  w = #O_c^x = 2,
# where a_eta(n) is the n-th coefficient of L(eta, s) = zeta_L(s)/zeta(s), L = Q(2^(1/3)) for
# c = 6 and L = Q(3^(1/3)) for c = 9.
#   Part A: p = 167, full Brandt module; CM cells for D = -3, -12, -27, -108, -243; S(n) for n <= NMAX.
#   Part B: larger p, prime n = ell via classical modular polynomials; the cutoff vs p.
import sys
sys.stdout.reconfigure(line_buffering=True)
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial

NMAX = 400
NCPU = 14
w3 = CyclotomicField(3).gen()

def ss_js(p, F):
    R = PolynomialRing(F, 'X')
    js = [r for r, _ in R(supersingular_j_polynomial(p)).roots()]
    if p % 3 == 2: js.append(F(0))
    if p % 4 == 3: js.append(F(1728))
    return js

def mult_at(f, r):
    m = 0
    X = f.parent().gen()
    while f != 0 and f(r) == 0:
        f = f // (X - r); m += 1
    return m

def kernel_matrix(ell, js):
    # A[x][y] = number of ell-kernels C in E_x with E_x/C = E_y
    idx = {j: k for k, j in enumerate(js)}
    A = matrix(ZZ, len(js), len(js))
    for x, jx in enumerate(js):
        f = classical_modular_polynomial(ell, jx)
        for r, m in f.roots():
            A[x, idx[r]] += m
    return A

# ---------- L-function coefficients ----------
def dirichlet_div_by_zeta(a, N):
    return {n: sum(moebius(d) * a[n // d] for d in divisors(n)) for n in range(1, N + 1)}

def artin_coeffs(cube_of, N):
    zl = NumberField(polygen(QQ)**3 - cube_of, 't').zeta_coefficients(N)
    a = {n: zl[n - 1] for n in range(1, N + 1)}
    return dirichlet_div_by_zeta(a, N)

def form_reps(D, N):
    forms = BinaryQF_reduced_representatives(D, primitive_only=True)
    out = []
    for Q in forms:
        a, b, c = Q[0], Q[1], Q[2]
        R = [0] * (N + 1)
        B = isqrt(4 * a * N // (-D)) + 2 if D < 0 else 0
        Y = isqrt(4 * a * N // (-D)) + 2
        X = isqrt(4 * c * N // (-D)) + 2
        for x in range(-X, X + 1):
            for y in range(-Y, Y + 1):
                v = a * x * x + b * x * y + c * y * y
                if 1 <= v <= N: R[v] += 1
        out.append((Q, R))
    return out

# ---------- Part A: p = 167 ----------
p = 167
F = GF(p ** 2, 'a')
js = ss_js(p, F)
H = len(js)
print("== Part A, p = %d: %d supersingular j's" % (p, H))

Br = BrandtModule(p)
prods = Br._ideal_products()
pairs = [(i, j) for i in range(len(prods)) for j in range(len(prods[i]))]
@parallel(ncpus=NCPU)
def theta_pair(i, j):
    return list(prods[i][j].theta_series_vector(NMAX + 1))
theta = [[None] * len(prods[i]) for i in range(len(prods))]
for (args, kw), val in theta_pair(pairs):
    theta[args[0]][args[1]] = val
e = [theta[j][j][1] for j in range(H)]
Bv = [[None] * H for _ in range(H)]
for i in range(H):
    Bv[i][i] = [QQ(c) / e[i] for c in theta[i][i]]
    for j in range(i):
        Bv[j][i] = [QQ(c) / e[j] for c in theta[i][j]]
        Bv[i][j] = [QQ(c) / e[i] for c in theta[i][j]]
Bn = {n: matrix(QQ, H, H, lambda i, j: Bv[j][i][n]) for n in range(1, NMAX + 1)}
print("   assembled B(n) == Sage hecke_matrix(n), n <= 12:",
      all(Bn[n] == Br.hecke_matrix(n).change_ring(QQ) for n in range(1, 13)))

# match Brandt classes to j's: sigma[i] = j-index, with A_ell[sigma i, sigma j] = B(ell)[i, j]
ells = [2, 3, 5, 7]
A = {l: kernel_matrix(l, js) for l in ells}
Bl = {l: Bn[l] for l in ells}
units_j = [6 if j == 0 else (4 if j == 1728 else 2) for j in js]
sigma = [None] * H
used = [False] * H
def consistent(i, c):
    if units_j[c] != e[i]: return False
    for l in ells:
        if A[l][c, c] != Bl[l][i, i]: return False
    for k in range(i):
        for l in ells:
            if A[l][c, sigma[k]] != Bl[l][i, k] or A[l][sigma[k], c] != Bl[l][k, i]:
                return False
    return True
def search(i):
    if i == H: return True
    for c in range(H):
        if not used[c] and consistent(i, c):
            sigma[i] = c; used[c] = True
            if search(i + 1): return True
            used[c] = False
    return False
print("   classes matched to j's:", search(0))
cls_of_j = {js[sigma[i]]: i for i in range(H)}

def cm_classes(D):
    hD = hilbert_class_polynomial(D)
    rts = PolynomialRing(F, 'X')(hD).roots()
    return [(r, m, cls_of_j[r]) for r, m in rts]

for D in [-3, -12, -27, -108, -243]:
    cm = cm_classes(D) if D != -3 else [(F(0), 1, cls_of_j[F(0)])]
    print("   D = %5d: CM cells (class, mult) = %s" % (D, [(c, m) for _, m, c in cm]))

M = {n: matrix(QQ, H, H, lambda i, j: Bn[n][i, j] * e[j]) for n in Bn}   # #Hom_n(E_i, E_j)

def window(vals, target, ok):
    for n in range(1, NMAX + 1):
        if ok(n) and vals[n] != target[n]:
            return n
    return None

print("\n   single cells (h = 1): r_O(n) = R_form(n) for n < cutoff")
for D in [-3, -12, -27]:
    x = cls_of_j[F(0)] if D == -3 else cm_classes(D)[0][2]
    (Q, R), = form_reps(D, NMAX)
    vals = {n: M[n][x, x] for n in M}
    cut = window(vals, {n: R[n] for n in range(NMAX + 1)}, lambda n: True)
    print("     D = %4d  form %s  cutoff n = %s   (p/|D| = %.2f)" % (D, Q, cut, p / (-D)))

print("\n   twisted CM vectors (h = 3)")
for D, cube in [(-108, 2), (-243, 3)]:
    cm = cm_classes(D)
    xs = []
    for _, m, c in cm: xs += [c] * m
    eta = [w3 ** k for k in range(len(xs))]
    S = {n: sum(eta[a] * eta[b].conjugate() * M[n][xs[a], xs[b]]
                for a in range(len(xs)) for b in range(len(xs))) for n in M}
    S1 = {n: sum(M[n][xs[a], xs[b]] for a in range(len(xs)) for b in range(len(xs))) for n in M}
    aL = artin_coeffs(cube, NMAX)
    reps = form_reps(D, NMAX)
    R0 = reps[0][1]; R1 = reps[1][1]
    cond = 6 if D == -108 else 3
    ok = lambda n: gcd(n, cond * p) == 1
    print("     D = %d (L = Q(%d^(1/3))): CM classes %s" % (D, cube, xs))
    print("       classical check (R0 - R1)/2 == a_rho(n) for (n,%d)=1, n <= NMAX:" % cond,
          all((R0[n] - R1[n]) / 2 == aL[n] for n in range(1, NMAX + 1) if gcd(n, cond) == 1))
    print("       S(n) == 6 a_rho(n): first failure at n = %s" % window(S, {n: 6 * aL[n] for n in aL}, ok))
    print("       n:     " + " ".join("%4d" % n for n in [1, 5, 7, 11, 13, 19, 25, 31, 37, 43]))
    print("       S(n):  " + " ".join("%4s" % S[n] for n in [1, 5, 7, 11, 13, 19, 25, 31, 37, 43]))
    print("       6a(n): " + " ".join("%4s" % (6 * aL[n]) for n in [1, 5, 7, 11, 13, 19, 25, 31, 37, 43]))

# ---------- Part B: the cutoff vs p, prime n ----------
print("\n== Part B: S(ell) = 6 a_rho(ell) for primes ell, larger p")
PS = [167, 1013, 5003, 20021, 50021]
PS = [q if (is_prime(q) and q % 3 == 2) else next(r for r in range(q, q + 200) if is_prime(r) and r % 3 == 2) for q in PS]
LMAX = 600
aLs = {2: artin_coeffs(2, LMAX), 3: artin_coeffs(3, LMAX)}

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
        f = classical_modular_polynomial(ell, jx)
        for b, jy in enumerate(xs):
            tot += eta[a] * eta[b].conjugate() * 2 * mult_at(f, jy)
    return tot

jobs = []
for q in PS:
    for D in [-108, -243]:
        for ell in prime_range(5 if D == -108 else 2, LMAX):
            if ell == q or (D == -243 and ell == 3): continue
            jobs.append((q, D, ell))
res = {}
for (args, kw), val in S_prime(jobs):
    res[args] = val
for D, cube in [(-108, 2), (-243, 3)]:
    for q in PS:
        fails = [ell for (qq, DD, ell) in sorted(res) if qq == q and DD == D and res[(qq, DD, ell)] != 6 * aLs[cube][ell]]
        print("   D = %d, p = %6d: first prime failure ell = %s   (p/|D| = %.1f, 4p/|D| = %.1f)" % (
            D, q, fails[0] if fails else ">%d" % LMAX, q / (-D), 4 * q / (-D)))
