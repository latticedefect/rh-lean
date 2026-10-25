# The shed omega cell (j = 0) at a prime level p = 2 mod 3, against OpenAI's field Q(sqrt(-3)).
#  1. r_O(n) for the omega cell's order vs r_{Z[omega]}(n) = 6 sum_{d|n} chi_{-3}(d)
#  2. the inverse / Schur complement of the Dirichlet-series matrix  B(s) = sum_n B(n) n^{-s}
#     at the omega cell, vs the coefficients of 1/L(eta, s) for eta = chi o N
import sys
p = int(sys.argv[1]) if len(sys.argv) > 1 else 167
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 400
assert p % 3 == 2

Br = BrandtModule(p)
ideals = Br.right_ideals()
H = len(ideals)

def norm_theta(O, prec):
    b = O.basis()
    G = matrix(ZZ, 4, 4, lambda i, j: (b[i] * b[j].conjugate()).reduced_trace())
    return QuadraticForm(ZZ, G).theta_series(prec)

thetas = [norm_theta(J.left_order(), NMAX + 1) for J in ideals]
units = [th[1] for th in thetas]
print("p = %d, H = %d, unit counts = %s" % (p, H, units))
iw = units.index(6)
print("omega cell = class %d" % iw)

chi3 = lambda n: kronecker(-3, n)
def rZw(n):
    return 6 * sum(chi3(d) for d in divisors(n))

# 1. splitting
mism = [n for n in range(1, NMAX + 1) if thetas[iw][n] != rZw(n)]
print("\n== 1. r_O(n) = r_Z[omega](n) for n < %s" % (mism[0] if mism else ">%d" % NMAX))
print("   first mismatches (n, r_O, r_Z[w]):", [(n, thetas[iw][n], rZw(n)) for n in mism[:6]])
print("   extra elements first appear at norm %s;  p/3 = %.2f" % (mism[0] if mism else None, p / 3))

Bn = {n: Br.hecke_matrix(n).change_ring(QQ) for n in range(1, NMAX + 1)}
diag_check = all(Bn[n][iw, iw] == thetas[iw][n] / 6 for n in range(1, min(NMAX, 120) + 1))
print("   B(n)_ww = r_O(n)/6 for n <= 120:", diag_check)
print("   row sums = sigma_1(n) for n coprime to p:",
      all(sum(Bn[n].row(0)) == sigma(n) for n in range(1, 60) if gcd(n, p) == 1))

def dir_inv_scalar(a):
    inv = {1: 1 / a[1]}
    for n in range(2, NMAX + 1):
        inv[n] = -sum(a[d] * inv[n // d] for d in divisors(n) if d > 1) / a[1]
    return inv

def dir_inv_matrix(M):
    inv = {1: identity_matrix(QQ, H)}
    for n in range(2, NMAX + 1):
        inv[n] = -sum(M[d] * inv[n // d] for d in divisors(n) if d > 1)
    return inv

def mu_L(chi_a, chi_b):
    # coefficients of 1/(L(chi_a, s) L(chi_b, s))
    return {n: sum(moebius(d) * chi_a(d) * moebius(n // d) * chi_b(n // d) for d in divisors(n))
            for n in range(1, NMAX + 1)}

def compare(name, chi):
    tw = {n: chi(n) * Bn[n] for n in Bn}
    inv = dir_inv_matrix(tw)
    c_inv = {n: inv[n][iw, iw] for n in inv}                       # [B(s)^{-1}]_ww
    c_scal = dir_inv_scalar({n: tw[n][iw, iw] for n in tw})        # 1 / B_ww(s)
    schur = dir_inv_scalar(c_inv)                                  # Schur complement 1/[B^{-1}]_ww
    target = mu_L(chi, lambda n: chi(n) * chi3(n))                                 # 1/L(eta, s), eta = chi o N
    first = lambda c: next((n for n in range(1, NMAX + 1) if c[n] != target[n]), None)
    print("\n== 2. eta = %s o N:  1/L(eta,s) = 1/(L(%s,s) L(%s chi_-3,s))" % (name, name, name))
    print("   [B^{-1}]_ww   first n differing from 1/L(eta):", first(c_inv))
    print("   1/B_ww        first n differing from 1/L(eta):", first(c_scal))
    print("   Schur 1/[B^-1]_ww vs B_ww (should agree only if the rest decouples): first n differing:",
          next((n for n in range(1, NMAX + 1) if schur[n] != tw[n][iw, iw]), None))
    print("   n:            " + " ".join("%5d" % n for n in [2, 3, 4, 5, 7, 9, 13, 25, 49]))
    for lab, c in [("1/L(eta)", target), ("[B^-1]_ww", c_inv), ("1/B_ww", c_scal)]:
        print("   %-12s  " % lab + " ".join("%5s" % c[n] for n in [2, 3, 4, 5, 7, 9, 13, 25, 49]))

compare("1", lambda n: 1)
compare("chi_-4", lambda n: kronecker(-4, n))
