# =============================================================================
# 78_rh_edge_small_t_cluster_bound.sage   (Tom: extend the math, take the limit, if it holds good sign)
#   The genuine RH edge: SMALL t (test fn g_t wide-support, g_hat REACHES zeta's zeros at gamma=14.1,21,...)
#   AND the photon-flip PRIMES sum competes with ARCH. Push small t with a LARGE prime cutoff; decompose
#   POLE/ARCH/PRIMES; watch the collective/cluster photon bound W_zeta = POLE+ARCH-PRIMES stay >= 0.
#   This is the regime where W_zeta >= 0 is genuinely informative (the zeros are probed). Take the limit.
# =============================================================================
import mpmath
mpmath.mp.dps = 20
from sage.all import prime_powers, factor, Integer

def vonm(n):
    F=factor(Integer(n)); return float(mpmath.log(F[0][0])) if len(F)==1 else 0.0

def W_parts(t, Np):
    g0=float(t/mpmath.sqrt(2*mpmath.pi)); pole=2.0*float(mpmath.e**(1/(8*t**2)))
    R=80.0; dr=0.01
    rs=[(-R+dr*k) for k in range(int(2*R/dr))]
    arch=float(sum(mpmath.e**(-mpmath.mpf(r)**2/(2*t**2))*mpmath.re(mpmath.digamma(mpmath.mpc(0.25,r/2))) for r in rs)*dr/(2*mpmath.pi))-g0*float(mpmath.log(mpmath.pi))
    primes=0.0
    for n in prime_powers(2,Np):
        L=vonm(n)
        if L: primes+=2.0*L/float(mpmath.sqrt(n))*g0*float(mpmath.e**(-(t**2)*(mpmath.log(n))**2/2))
    return pole,arch,primes,pole+arch-primes

print("="*84)
print(" 78  the RH EDGE: small t (g_hat reaches the zeros), large prime cutoff; cluster bound W_zeta >= 0?")
print("="*84)

# ---- convergence check at small t (needs many primes) ----
print("\n (a) convergence at small t (the prime/flip sum needs a large cutoff at small t):")
print("   t      P=10^4        P=10^5        P=2*10^5     converged?")
print("   " + "-"*60)
for t in [0.15, 0.20, 0.30]:
    Ws=[W_parts(t,P)[3] for P in [10000,100000,200000]]
    print(f"   {t:>4}   {Ws[0]:+11.7f}  {Ws[1]:+11.7f}  {Ws[2]:+11.7f}   {abs(Ws[2]-Ws[1])<1e-5}")

# ---- the RH edge: decompose at small t (P=2*10^5) ----
print("\n (b) RH edge decomposition (P=2*10^5): the photon-flip PRIMES vs the archimedean cavity:")
print("   t       POLE       ARCH        PRIMES(flip)   W=POLE+ARCH-PRIMES   W>=0?")
print("   " + "-"*68)
allpos=True
for t in [0.12, 0.15, 0.18, 0.22, 0.26, 0.30, 0.40]:
    pole,arch,primes,W=W_parts(t,200000)
    if W<-1e-3: allpos=False
    print(f"   {t:>4}    {pole:8.3f}  {arch:+9.4f}   {primes:10.4f}    {W:+12.6f}      {W>=-1e-3}")
print(f"\n   => cluster photon bound W_zeta >= 0 at the RH edge (small t, zeros reached)? {allpos}")

print("\n" + "="*84)
print(" READ: at small t the test function's transform REACHES zeta's zeros (gamma~14,21,...) and the photon-flip")
print(" PRIMES sum is large (the genuine competition with ARCH). If W_zeta >= 0 holds here, the collective/cluster")
print(" photon bound holds AT the RH-relevant edge -- the strongest RH-consistency a finite test gives. As t->0")
print(" more zeros are reached; the bound holding in that limit is the good sign. HONEST: W>=0 for EVERY g (the")
print(" full small-t/all-h limit) IS RH; a finite scan is RH-consistent, not a proof. The cluster bound holds where")
print(" we can take it; the all-g limit is the open RH step.")
print("="*84)
