#!/usr/bin/env sage
"""
006_ccm_full_qw.sage — Chapter 14

Build the FULL Weil quadratic form QW_lambda^N from CCM 2025
(arXiv:2511.22755) including all three terms:
  - W_{0,2}: the principal value / distributional term (Lemma 4.1)
  - W_p: non-archimedean (sum over primes)
  - W_R: archimedean (digamma, hypergeometric)

Then: find smallest eigenvalue, minimal eigenvector, compute
the Fourier transform xi_hat(z), find its zeros, compare to
zeta zeros.
"""
from sage.all import *

RF = RealField(200)  # 200-bit precision
PI = RF.pi()

# Parameters
lam = RF(4)
L = 2 * log(lam)
N = 7
dim = 2*N + 1

indices = list(range(-N, N+1))

print(f"CCM 2025 full Weil quadratic form")
print(f"lambda = {float(lam)}, L = {float(L):.10f}, N = {N}, dim = {dim}")
print()

# ============================================================================
# W_{0,2} term (CCM Lemma 4.1)
# ============================================================================

W02 = matrix(RF, dim, dim)
for i_idx, ni in enumerate(indices):
    for j_idx, nj in enumerate(indices):
        num = 32 * L * sinh(L/4)**2 * (L**2 - 16 * PI**2 * ni * nj)
        den = (L**2 + 16 * PI**2 * RF(ni)**2) * (L**2 + 16 * PI**2 * RF(nj)**2)
        if abs(den) > 1e-100:
            W02[i_idx, j_idx] = num / den
        else:
            W02[i_idx, j_idx] = RF(0)

print("(A) W_{0,2} matrix trace and first eigenvalues")
tr_02 = sum(W02[i,i] for i in range(dim))
print(f"    trace(W_02) = {float(tr_02):.10f}")

# ============================================================================
# W_p term (non-archimedean, sum over primes)
# W_p(V_n, V_m) = sum_{ell <= lambda^2} Lambda(ell) * ell^{-1/2}
#                 * q(U_n, U_m)(log(ell))
# where q(U_n,U_m)(y) for y in [0,L]:
#   n=m: 2*(L-y)*cos(2*pi*n*y/L)/L
#   n!=m: (sin(2*pi*m*y/L) - sin(2*pi*n*y/L))/(pi*(n-m))
# ============================================================================

def q_nm(ni, nj, y):
    if ni == nj:
        return 2 * (L - y) * cos(2 * PI * ni * y / L) / L
    else:
        return (sin(2*PI*nj*y/L) - sin(2*PI*ni*y/L)) / (PI*(ni-nj))

test_primes = [p for p in [2,3,5,7,11,13] if p <= int(lam**2)]

Wp = matrix(RF, dim, dim)
for i_idx, ni in enumerate(indices):
    for j_idx, nj in enumerate(indices):
        val = RF(0)
        for ell in test_primes:
            log_ell = RF(log(RF(ell)))
            for k in range(1, 30):
                pk = ell**k
                y = k * log_ell
                if y > L:
                    break
                val += log_ell * RF(pk)**(-RF(1)/2) * q_nm(ni, nj, y)
        Wp[i_idx, j_idx] = val

print()
print("(B) W_p (non-archimedean) matrix trace")
tr_p = sum(Wp[i,i] for i in range(dim))
print(f"    trace(W_p) = {float(tr_p):.10f}")
print(f"    primes used: {test_primes}")

# ============================================================================
# W_R term (archimedean)
# CCM Proposition 4.3:
#   m != n: W_R(V_n, V_m) = (alpha_L(m) - alpha_L(n)) / (n - m)
#   m = n:  W_R(V_n, V_n) = 2*gamma_L(n) - 2*beta_L(n)
# where:
#   alpha_L(n) = (1/pi) * integral_0^L sin(2*pi*n*x/L) * rho(x) dx
#   beta_L(n)  = (1/L)  * integral_0^L x*cos(2*pi*n*x/L) * rho(x) dx
#   gamma_L(n) = integral_0^L (cos(2*pi*n*x/L) - exp(-x/2)) * rho(x) dx + c(L) + w(L)
#   rho(x) = exp(x/2) / (exp(x) - exp(-x))
# ============================================================================

def rho(x):
    return exp(x/2) / (exp(x) - exp(-x))

def alpha_L(n):
    f = lambda x: sin(2*PI*n*x/L) * rho(x)
    result = numerical_integral(f, 0.001, float(L) - 0.001)[0]
    return RF(result) / PI

def beta_L(n):
    f = lambda x: x * cos(2*PI*n*x/L) * rho(x)
    result = numerical_integral(f, 0.001, float(L) - 0.001)[0]
    return RF(result) / L

euler_gamma = RF(0.5772156649015328606065120900824024310421)
cL = (euler_gamma + log(4 * PI)) / 2

def wL_func():
    f = lambda x: (1 - exp(-x/2)) * rho(x)
    return RF(numerical_integral(f, 0.001, float(L) - 0.001)[0])

wL = wL_func()

def gamma_L(n):
    f = lambda x: (cos(2*PI*n*x/L) - exp(-x/2)) * rho(x)
    result = RF(numerical_integral(f, 0.001, float(L) - 0.001)[0])
    return result + cL + wL

WR = matrix(RF, dim, dim)
for i_idx, ni in enumerate(indices):
    for j_idx, nj in enumerate(indices):
        if ni != nj:
            WR[i_idx, j_idx] = (alpha_L(nj) - alpha_L(ni)) / (ni - nj)
        else:
            WR[i_idx, j_idx] = 2 * gamma_L(ni) - 2 * beta_L(ni)

print()
print("(C) W_R (archimedean) matrix trace")
tr_R = sum(WR[i,i] for i in range(dim))
print(f"    trace(W_R) = {float(tr_R):.10f}")

# ============================================================================
# Full QW = W_{0,2} + W_p + W_R  (CCM: QW = W02 - Wp - WR, signs from Weil)
# Actually CCM Section 3: QW(f,f) = ... + 2*Re(...) - sum Lambda(n)<f|T(n)f>
# The non-arch and arch terms are SUBTRACTED in the Weil explicit formula
# ============================================================================

QW = W02 - Wp - WR

print()
print("(D) Full QW = W_{0,2} - W_p - W_R")
tr_full = QW.trace()
print(f"    trace(QW) = {float(tr_full):.10f}")

QW_sage = matrix(RDF, [[float(QW[i,j]) for j in range(dim)] for i in range(dim)])
QW_sym = (QW_sage + QW_sage.transpose()) / 2

eigs = sorted(QW_sym.eigenvalues())
print()
print("(E) Eigenvalues of full QW")
for i, e in enumerate(eigs):
    print(f"    {i+1:3d}  {e:+14.8f}")

print(f"\n    mu (smallest) = {eigs[0]:.10f}")

# Find minimal eigenvector
evecs = QW_sym.eigenvectors_right()
evecs_sorted = sorted(evecs, key=lambda x: x[0])
min_eval, min_evecs, _ = evecs_sorted[0]
xi = min_evecs[0]
xi = xi / xi.norm()

print(f"\n(F) Minimal eigenvector components")
for i, idx in enumerate(indices):
    print(f"    xi[{idx:+d}] = {float(xi[i]):+14.10f}")

# ============================================================================
# Compute xi_hat(z) = 2*L^{-1/2} * sin(z*L/2) * sum_j xi_j/(z - 2*pi*j/L)
# Find zeros by scanning the real line
# ============================================================================

def xi_hat(z):
    z = RDF(z)
    Lf = float(L)
    prefactor = 2 / sqrt(RDF(Lf)) * sin(z * Lf / 2)
    partial_sum = sum(float(xi[i]) / (z - 2*RDF.pi()*indices[i]/Lf) for i in range(dim))
    return float(prefactor * partial_sum)

# Scan for zeros
print()
print("(G) Zeros of xi_hat(z) vs Riemann zeta zeros")
print(f"    {'zero#':>5}  {'xi_hat zero':>14}  {'zeta zero':>14}  {'difference':>14}")
print(f"    {'-----':>5}  {'-----------':>14}  {'---------':>14}  {'----------':>14}")

# The first several zeta zeros (hardcoded from tables)
zeta_zeros = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062,
              37.586178, 40.918719, 43.327073, 48.005151, 49.773832]

# Scan for sign changes of xi_hat on the real line
scan_points = [float(t) for t in srange(0.1, 60, 0.05)]
found_zeros = []
for i in range(len(scan_points)-1):
    try:
        v1 = float(xi_hat(scan_points[i]))
        v2 = float(xi_hat(scan_points[i+1]))
        if v1 * v2 < 0:
            # Bisect
            a, b = scan_points[i], scan_points[i+1]
            for _ in range(60):
                mid = (a+b)/2
                vm = float(xi_hat(mid))
                if vm * float(xi_hat(a)) < 0:
                    b = mid
                else:
                    a = mid
            found_zeros.append((a+b)/2)
    except:
        pass

for i, zz in enumerate(zeta_zeros):
    if i < len(found_zeros):
        diff = abs(found_zeros[i] - zz)
        print(f"    {i+1:5d}  {found_zeros[i]:14.8f}  {zz:14.8f}  {diff:14.2e}")
    else:
        print(f"    {i+1:5d}  {'---':>14}  {zz:14.8f}")
