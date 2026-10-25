# =============================================================================
# 60_photon_eisenstein_scattering_zeta_zeros.sage
#   FORWARD from receipt 59 (q=2 tree edge = critical-line radius = trapping threshold).
#   The photon IS the Eisenstein series (Ch13 sec13.1.8; receipt 31 photon-dissolve). On the (q+1)-regular
#   Bruhat-Tits tree the photon's spherical eigenvalue is lambda(s)=q^s+q^{1-s}; the TEMPERED line (the
#   continuous/photon spectrum) is Re(s)=1/2 <-> |lambda|<=2 sqrt q. The GLOBAL Eisenstein series' constant
#   term carries the SCATTERING coefficient phi(s) = xi(2s-1)/xi(2s) (completed-zeta ratio) -- and ZETA'S
#   ZEROS ARE THE ZEROS/POLES OF phi. So zeta's zeros = the photon/Eisenstein scattering resonances.
#   COMPUTE (no baked verdict): (1) the tree tempered line; (2) the photon eigenvalue q+1 at the special
#   points; (3) phi(s)=xi(2s-1)/xi(2s) and locate its zeros/poles -> verify they ARE zeta's zeros.
#   Then read, in chat, what this says about RH and the q=2 controlling place.
# =============================================================================
import mpmath
mpmath.mp.dps = 30

q = 2
sq = mpmath.sqrt(q)
print("="*84)
print(" 60  photon = Eisenstein series: tempered line, and zeta's zeros = the scattering phi(s)")
print("="*84)

# ---- (1) tree spherical eigenvalue lambda(s)=q^s+q^{1-s}; tempered line Re(s)=1/2 ----
print("\n (1) (q+1)-regular tree spherical eigenvalue lambda(s)=q^s+q^{1-s}; tempered <=> Re(s)=1/2:")
print("   s = 1/2+it -> lambda = 2 sqrt(q) cos(t log q), |lambda|<=2 sqrt(q) = {:.5f}:".format(float(2*sq)))
for t in [0.0, 0.5, 1.0, 2.0]:
    s = mpmath.mpc(0.5, t)
    lam = mpmath.power(q,s)+mpmath.power(q,1-s)
    print(f"     t={t:>4}: lambda(1/2+it) = {complex(lam):.5f}   |lambda|={float(abs(lam)):.5f}  (<= {float(2*sq):.5f})")
# the photon (Eisenstein special point) lambda=q+1 at s=0 and s=1 (zeta's trivial/pole), OFF the tempered line
print(f"   photon: lambda=q+1={q+1} at s=0 and s=1 (the Eisenstein special pts = zeta's trivial/pole), OFF tempered line.")

# ---- (2) the scattering coefficient phi(s) = xi(2s-1)/xi(2s); zeta's zeros are its zeros/poles ----
def xi(s):  # completed Riemann zeta xi(s) = 1/2 s(s-1) pi^{-s/2} Gamma(s/2) zeta(s)
    return mpmath.mpf('0.5')*s*(s-1)*mpmath.power(mpmath.pi,-s/2)*mpmath.gamma(s/2)*mpmath.zeta(s)
def phi(s):
    return xi(2*s-1)/xi(2*s)

print("\n (2) photon/Eisenstein scattering phi(s)=xi(2s-1)/xi(2s): its ZEROS = zeta zeros via xi(2s-1);")
print("     a zeta zero rho gives a phi-zero at s=(1+rho)/2 and a phi-pole at s=rho/2. Check at rho=1/2+14.1347i:")
rho = mpmath.mpc('0.5','14.134725141734693')
s_zero = (1+rho)/2     # Re = (1+1/2)/2 = 3/4 under RH
s_pole = rho/2         # Re = 1/4 under RH
print(f"   rho (zeta zero) = 1/2 + {float(rho.imag):.5f}i")
print(f"     phi((1+rho)/2): s={complex(s_zero):.4f} (Re={float(s_zero.real):.3f}) -> |phi| = {float(abs(phi(s_zero))):.3e}  (ZERO of phi <= xi(2s-1)=xi(rho)=0)")
print(f"     phi(rho/2):     s={complex(s_pole):.4f} (Re={float(s_pole.real):.3f}) -> 1/|phi| = {float(abs(1/phi(s_pole))):.3e}  (POLE of phi <= xi(2s)=xi(rho)=0)")
print(f"   verify xi(rho)=0 directly: |xi(1/2+14.1347i)| = {float(abs(xi(rho))):.3e}")

# ---- (3) the scattering is unitary on the tempered line Re(s)=1/2: |phi(1/2+it)|=1 (functional eqn) ----
print("\n (3) on the tempered/critical line Re(s)=1/2 the scattering is UNITARY |phi|=1 (the photon reflects perfectly):")
for t in [1.0, 5.0, 7.0, 10.0]:
    s = mpmath.mpc('0.5', t)
    print(f"   s=1/2+{t}i: |phi(s)| = {float(abs(phi(s))):.8f}   (=1 <=> functional eqn xi(s)=xi(1-s))")

print("\n" + "="*84)
print(" RAW above: tempered line Re(s)=1/2; photon q+1 at s in {0,1}; phi(s)=xi(2s-1)/xi(2s) has its")
print(" zeros/poles AT zeta's zeros; |phi|=1 on the critical line. Reading the RH meaning in chat.")
print("="*84)
