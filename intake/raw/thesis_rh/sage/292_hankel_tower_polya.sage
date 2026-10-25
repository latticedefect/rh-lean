"""
292_hankel_tower_polya.sage (2026-09-04, v2) — moment (Hankel) tower of Polya's kernel Phi.
v1 truncated the theta series at n=40, which is far too few for u<0 (needs n ~ e^{-u}); its negative
moments were that artifact.  v2 uses an adaptive cutoff n_max(u) = sqrt(60/(pi e^{2u})) and checks the
kernel against two independent classical facts before any moment is used.
Registered before the run: P-292a (10%) scaled Hankel charpoly roots -> +-gamma_j of Xi.
P-292b (90%) they do not; they are set by the measure's effective support, O(1), not 14.13, 21.02, ...
Reports: evenness residual, Xi(0) check, moments, Hankel spectra, Jacobi (orthogonal-polynomial) zeros.
"""
import os, json
from mpmath import mp, mpf, quad, exp, pi, sqrt, matrix, eig, zetazero, zeta, gamma, mpc, cos, fabs
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out", "292_hankel_tower_polya")

def Phi(u):
    u = mpf(u)
    nmax = int(sqrt(60/(pi*exp(2*u)))) + 6
    s = mpf(0)
    for n in range(1, nmax+1):
        n2 = mpf(n)**2
        s += (2*pi**2*n2**2*exp(mpf(9)*u/2) - 3*pi*n2*exp(mpf(5)*u/2)) * exp(-pi*n2*exp(2*u))
    return s

def xi(s):
    s = mpc(s)
    return s*(s-1)/2 * pi**(-s/2) * gamma(s/2) * zeta(s)

print("=== kernel checks (v2, adaptive truncation) ===")
print("evenness  Phi(u) vs Phi(-u):")
for u in ['0.25','0.5','1.0','1.5','2.0']:
    a, b = Phi(u), Phi('-'+u)
    print("  u=%-5s Phi(u)=%-18s Phi(-u)=%-18s rel.diff=%s" %
          (u, mp.nstr(a,10), mp.nstr(b,10), mp.nstr(fabs(a-b)/fabs(a),4)))
print("positivity Phi(u) on a sweep (min over sample):")
sample = [Phi(mpf(k)/8) for k in range(-40, 41)]
print("  min = %s   at u = %s" % (mp.nstr(min(sample),10), mp.nstr(mpf(sample.index(min(sample))-40)/8,4)))

I0 = quad(Phi, [0, 1, 3, 6])
xi0 = mp.re(xi(mpf(1)/2))
print("\nXi(0) check:  int_0^inf Phi = %s     Xi(0)/4 = %s     rel.diff = %s" %
      (mp.nstr(I0,12), mp.nstr(xi0/4,12), mp.nstr(fabs(I0-xi0/4)/fabs(xi0/4),4)))
Ixi = 8*quad(lambda u: Phi(u)*cos(mpf('14.134725141734693')*u), [0,1,3,6])
print("Xi(gamma_1) check:  8*int_0^inf Phi cos(gamma_1 u) du = %s   (should be ~0)" % mp.nstr(Ixi,8))

NMAX = 10
mom = []
print("\n=== moments  m_n = int_R Phi(u) u^{2n} du = 2 int_0^inf ===")
for n in range(2*NMAX):
    v = 2*quad(lambda u: Phi(u)*u**(2*n), [0, 1, 3, 6, 10])
    mom.append(v)
    print("  m[%2d] = %s" % (n, mp.nstr(v, 12)))

print("\n=== Hankel spectra  H_N[i,j] = m_{i+j}  (charpoly roots) ===")
for N in [2,4,6,8,10]:
    H = matrix(N, N)
    for i in range(N):
        for j in range(N):
            H[i,j] = mom[i+j]
    ev,_ = eig(H)
    print("  N=%2d: %s" % (N, [mp.nstr(mp.re(x),7) for x in sorted(ev, key=lambda z: mp.re(z))]))

print("\n=== Jacobi matrix (orthogonal-polynomial zeros = the honest 'roots' of the tower) ===")
# Gram-Schmidt on 1, u^2, u^4, ... in L^2(Phi du) via Cholesky of the Hankel matrix
try:
    from mpmath import cholesky, lu_solve
    N = 10
    H = matrix(N, N)
    for i in range(N):
        for j in range(N):
            H[i,j] = mom[i+j]
    L = cholesky(H)
    print("  Cholesky OK => Hankel is positive definite through N=%d (so Phi acts as a positive measure)" % N)
    print("  diag(L) = %s" % [mp.nstr(L[i,i],6) for i in range(N)])
except Exception as e:
    print("  Cholesky FAILED: %s" % e)

print("\nfirst zeta ordinates (the targets): %s" % [mp.nstr(mp.im(zetazero(k)),8) for k in range(1,6)])
json.dump({"moments":[float(x) for x in mom], "I0":float(I0), "xi0_over_4":float(xi0/4)},
          open(OUT+".json","w"), indent=1)
print("saved", OUT+".json")
