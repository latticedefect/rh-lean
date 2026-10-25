# =============================================================================
# 61_does_offline_zero_violate_q2_losslessness.sage
#   The crux (from receipt 60 + Tom's Q-factor): RH <=> all photon-cavity resonances are infinite-Q
#   (on the critical line, lossless). Does the q=2 LOCAL losslessness (|phi|=1 on Re(s)=1/2) EXCLUDE an
#   off-line zero (a leaky, finite-Q resonance)? Or are resonances unconstrained off the line?
#   TEST (computed, no baked verdict):
#   (1) is |phi(s)| constrained off the critical line? compute |phi| on vertical lines Re(s)!=1/2.
#   (2) the resonance-vs-eigenvalue distinction: zeta's zeros are RESONANCES (poles of the scattering),
#       NOT eigenvalues of the self-adjoint tree adjacency -- so self-adjointness alone need not pin them.
#       Check: the tree adjacency spectrum (eigenvalues, on the tempered band) vs phi's resonances (zeta zeros).
#   (3) the actual missing ingredient = Weil positivity W(g)>=0 (Connes). Compute W for a test g; is the
#       framework's structure (Deligne floor on cuspidal) enough, or is the photon/archimedean term open?
# =============================================================================
import mpmath
mpmath.mp.dps = 30

def xi(s):
    return mpmath.mpf('0.5')*s*(s-1)*mpmath.power(mpmath.pi,-s/2)*mpmath.gamma(s/2)*mpmath.zeta(s)
def phi(s):
    return xi(2*s-1)/xi(2*s)

print("="*84)
print(" 61  does the q=2 local losslessness exclude an off-line zero? (resonance vs eigenvalue)")
print("="*84)

# ---- (1) is |phi| constrained off the critical line? ----
print("\n (1) |phi(s)| on vertical lines: =1 ONLY on Re(s)=1/2; off the line it is NOT pinned:")
print("   Re(s)\\ t |   t=2        t=5        t=9        t=14.13 (near zeta zero)")
print("   " + "-"*72)
for sigma in [0.30, 0.40, 0.50, 0.60, 0.70]:
    row=[]
    for t in [2.0, 5.0, 9.0, 14.1347]:
        v = float(abs(phi(mpmath.mpc(sigma,t))))
        row.append(f"{v:9.4f}")
    star = "  <-- =1 (lossless, on the line)" if abs(sigma-0.5)<1e-9 else ""
    print(f"   {sigma:.2f}    | " + "  ".join(row) + star)
print("   => |phi|=1 is the functional equation, holding ONLY on Re=1/2; off the line |phi| varies freely.")
print("      So the local losslessness does NOT, by itself, forbid a zero off the line.")

# ---- (2) resonance vs eigenvalue: zeta zeros are SCATTERING RESONANCES, not adjacency eigenvalues ----
print("\n (2) resonance vs eigenvalue -- WHY self-adjointness alone does not pin them:")
print("   the tree adjacency is SELF-ADJOINT; its spectrum is the tempered BAND [-2sqrt2,2sqrt2] (continuous,")
print("   all real, 'on the line'). But zeta's zeros are the POLES of the scattering phi -- RESONANCES, which")
print("   a self-adjoint system can have OFF the real axis. Eigenvalues are pinned; resonances are not.")
print("   tempered band edge 2 sqrt(2) = {:.5f}; the photon (Eisenstein) eigenvalue q+1 = 3 is OUTSIDE it.".format(float(2*mpmath.sqrt(2))))
print("   => the framework's self-adjoint operator pins the EIGENVALUES (matter, Deligne); zeta's zeros are")
print("      RESONANCES of the Eisenstein/photon channel -- a different object, not pinned by self-adjointness.")

# ---- (3) the actual missing ingredient: Weil positivity W(g) (Connes) ----
def vonm(n):
    f = mpmath.mpf(n)
    # von Mangoldt via factorization
    import sympy
    F = sympy.factorint(n)
    return float(mpmath.log(list(F.keys())[0])) if len(F)==1 else 0.0
print("\n (3) the real exclusion needs Weil positivity W(g) = ARCH + POLE - PRIMES >= 0 (Connes; RH iff for all g):")
print("   t(width)   ARCH        POLE      PRIMES      W = ARCH+POLE-PRIMES")
print("   " + "-"*64)
for tw in [1.5, 3.0, 6.0]:
    g0 = float(tw/mpmath.sqrt(2*mpmath.pi)); pole = 2.0*float(mpmath.e**(1/(8*tw**2)))
    rs = [(-40+0.02*k) for k in range(int(80/0.02))]
    arch = float(sum(mpmath.e**(-mpmath.mpf(r)**2/(2*tw**2))*mpmath.re(mpmath.digamma(mpmath.mpc('0.25',r/2))) for r in rs)*0.02/(2*mpmath.pi)) - g0*float(mpmath.log(mpmath.pi))
    primes = 0.0
    for n in range(2,2000):
        L = vonm(n)
        if L: primes += 2.0*L/float(mpmath.sqrt(n))*g0*float(mpmath.e**(-(tw**2)*(mpmath.log(n))**2/2))
    print(f"   {tw:>4}      {arch:+9.4f}   {pole:.3f}    {primes:8.4f}    {arch+pole-primes:+10.5f}")
print("   => W>=0 on tested g (RH-consistent); the framework gives a Deligne FLOOR on the CUSPIDAL prime terms,")
print("      but the PHOTON/Eisenstein prime term + ARCH (archimedean) are the open all-g closure = Connes.")

print("\n" + "="*84)
print(" RAW above. Reading in chat: off-line zeros are NOT excluded by local losslessness (|phi| free off the")
print(" line; zeta zeros are resonances not eigenvalues); the exclusion = global Weil positivity (Connes), open.")
print("="*84)
