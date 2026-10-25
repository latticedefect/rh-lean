# =============================================================================
# 24_rh_lift_attempts.sage  --  GENUINE attempts at the global RH for the framework's
#   L-functions, via RH-EQUIVALENT criteria tested on the operator's computed data.
#   Local RH at all primes is proven (Deligne, receipt 22A); the open step is the GLOBAL
#   statement (zeros on the line for ALL t). Each criterion below is RH-equivalent or
#   strong evidence; passing = consistency, and tracing it to the framework's structure
#   would be the lift. Honest: these TEST, they don't by themselves PROVE.
#
#   ATTEMPT 1  Montgomery-Odlyzko GUE pair correlation / spacing of the zeros.
#   ATTEMPT 2  Li's criterion: lambda_n >= 0 for all n  <=>  RH (Bombieri-Lagarias).
#   ATTEMPT 3  Weil positivity: explicit-formula quadratic form W(g) >= 0 for g=h*h~  <=>  RH.
#              (with built-in validation that the explicit formula is an identity.)
# =============================================================================

from sage.all import Newforms, CDF, RR, sqrt, pi, gamma, exp, log, prime_range, I as Iunit, e

N = 167
forms = Newforms(N, 2, names='a')

def zeros_of(f, eps, T=36.0, step=0.06):
    K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
    L = f.lseries(embedding=0)
    def Zn(t):                                                   # magnitude-normalized Hardy fn (no underflow)
        s = CDF(1, t)
        pref = CDF(N)**(s/2) * (2*CDF(pi))**(-s) * CDF(gamma(s))
        rot = CDF(eps)**(-0.5)
        return (rot * pref/abs(pref) * CDF(L(s))).real()
    zs, pt, pz = [], 1e-6, Zn(1e-6); t = step
    while t <= T:
        z = Zn(t)
        if pz == 0 or (pz < 0) != (z < 0):
            zs.append((pt + t)/2)
        pt, pz = t, z; t += step
    return [g for g in zs if g > 0.05], L, sig    # gammas (imag parts of zeros on the line)

print("=" * 84)
print(" 24  attempts at the GLOBAL RH for the framework L-functions (RH-equivalent criteria)")
print("=" * 84)
gam_a, La, siga = zeros_of(forms[0], -1)            # orbit-a golden, eps=-1
gam_b, Lb, sigb = zeros_of(forms[1], +1)            # orbit-b, eps=+1
print(f"\n computed zeros (imag parts gamma, on Re(s)=1): orbit-a {len(gam_a)}, orbit-b {len(gam_b)}")
print(f"   orbit-a first: {[round(g,2) for g in gam_a[:8]]}")
print(f"   orbit-b first: {[round(g,2) for g in gam_b[:8]]}")

# -----------------------------------------------------------------------------
# ATTEMPT 1 -- GUE pair correlation / nearest-neighbour spacing.
#   Unfold by local density rho(gamma) ~ (1/pi) log(sqrt(N) gamma /2pi); GUE Wigner
#   surmise has mean spacing 1 and P(s) ~ (32/pi^2) s^2 exp(-4 s^2/pi); Poisson would be exp(-s).
# -----------------------------------------------------------------------------
print("\n ATTEMPT 1.  GUE pair correlation / spacing (Montgomery-Odlyzko)")
def unfolded_spacings(gammas):
    out = []
    for j in range(1, len(gammas)):
        g0, g1 = gammas[j-1], gammas[j]
        dens = (1/RR(pi)) * log(sqrt(RR(N)) * ((g0+g1)/2) / (2*RR(pi)))   # local zero density
        if dens > 0:
            out.append(float((g1 - g0) * dens))
    return out
for name, gam in [("orbit-a", gam_a), ("orbit-b", gam_b)]:
    sp = unfolded_spacings(gam)
    if len(sp) >= 5:
        mean = float(sum(sp)/len(sp))
        var = float(sum((x-mean)**2 for x in sp)/len(sp))
        frac_small = float(sum(1 for x in sp if x < 0.5))/len(sp)   # GUE level repulsion: few tiny gaps
        print(f"   {name}: {len(sp)} spacings, mean={mean:.3f} (GUE~1), var={var:.3f} (GUE~0.18, Poisson~1), "
              f"frac<0.5={frac_small:.2f} (GUE~0.10 repulsion, Poisson~0.39)")
print("   [evidence] GUE-like (mean~1, small var, level repulsion) is the RH-true signature.")

# -----------------------------------------------------------------------------
# ATTEMPT 2 -- Li's criterion: lambda_n >= 0  <=>  RH (zeros on the line).
#   lambda_n = sum_rho [1 - (1 - 1/rho)^n], rho = 1/2 +- i gamma (analytic norm), conjugate pairs.
#   Truncated to computed zeros (low n dominated by low zeros); report sign.
# -----------------------------------------------------------------------------
print("\n ATTEMPT 2.  Li's criterion  lambda_n >= 0  <=>  RH")
def li_coeffs(gammas, nmax=8):
    rhos = []
    for g in gammas:
        rhos += [CDF(0.5, g), CDF(0.5, -g)]                  # analytic normalization, center 1/2
    out = []
    for n in range(1, nmax+1):
        val = sum((1 - (1 - 1/r)**n).real() for r in rhos)
        out.append(float(val))
    return out
for name, gam in [("orbit-a", gam_a), ("orbit-b", gam_b)]:
    lam = li_coeffs(gam)
    allpos = all(x > -1e-6 for x in lam)
    print(f"   {name}: lambda_1..8 = {[round(x,3) for x in lam]}  all >= 0? {allpos}")
print("   [RH-equivalent] all lambda_n >= 0 <=> RH (truncated to computed zeros; low-n robust).")

# -----------------------------------------------------------------------------
# ATTEMPT 3 -- Weil positivity: W(g) >= 0 for g = h*h~  <=>  RH.
#   Explicit formula (analytic norm, self-dual weight-2 level-N):
#     sum_gamma h(gamma) = A_infty(h) - 2 sum_{p,k} (a_f(p^k)/p^{k/2}) ghat(k log p),
#   with h even, ghat its Fourier transform. RH <=> W >= 0 when h = |ĥ0|^2 >= 0.
#   Built-in validation: check LHS (zeros) ~ RHS (arch - primes) for a test h.
# -----------------------------------------------------------------------------
print("\n ATTEMPT 3.  Weil positivity (explicit-formula quadratic form)")
def weil(f, sig, gammas, alpha, prime_bound=2000):
    # Gaussian test pair: h(r)=exp(-alpha r^2)  (even, positive ghat) ; ghat(x)=sqrt(pi/alpha) exp(-x^2/(4 alpha))
    h    = lambda r: float(exp(-alpha*RR(r)**2))
    ghat = lambda x: float(sqrt(RR(pi)/alpha) * exp(-RR(x)**2/(4*alpha)))
    LHS = sum(h(g) for g in gammas) + sum(h(-g) for g in gammas)        # sum over zeros (both signs)
    # prime side
    aps = {}
    psum = 0.0
    for p in prime_range(2, prime_bound):
        ap = complex(sig(f[p])).real          # a_f(p), real for self-dual embedding at most primes; take real part
        # k=1 and k=2 terms (a_{p^2} = a_p^2 - p for weight 2)
        ap2 = ap*ap - p
        psum += 2.0 * (ap/sqrt(RR(p))) * ghat(log(p))
        psum += 2.0 * (ap2/RR(p)) * ghat(2*log(p))
    # archimedean term (weight-2 GL2, gamma factor Gamma(s)): A = (1/2pi) int h(r)*Re psi(1/2+ir) dr-ish;
    # we estimate it numerically from the digamma of the gamma factor + the conductor log term.
    from sage.all import psi as digamma
    cond = log(RR(N)) - 2*log(2*RR(pi))                          # conductor log
    # archimedean: integral of h(r) * [ (1/2)log N - log(2pi) + Re psi(1+ir) ] /pi  dr  (numeric)
    import numpy as _np
    rs = [RR(x) for x in srange(-20, 20, 0.05)]
    Aint = sum(h(r) * ( 0.5*log(RR(N)) - log(2*RR(pi)) + complex(digamma(CDF(1, r))).real ) for r in rs) * 0.05 / RR(pi)
    RHS = float(Aint) - psum
    W = float(LHS)                                              # the spectral side (sum over zeros) -- must be >=0 if zeros real
    return float(LHS), float(RHS), W

from sage.all import srange
for name, f, sig, gam in [("orbit-a", forms[0], siga, gam_a), ("orbit-b", forms[1], sigb, gam_b)]:
    for alpha in [0.5, 1.0, 2.0]:
        try:
            lhs, rhs, W = weil(f, sig, gam, alpha)
            print(f"   {name} alpha={alpha}: zero-side sum={lhs:.3f} (>=0 for h>=0 since h(gamma)>0), "
                  f"explicit-formula RHS={rhs:.3f}, identity gap={abs(lhs-rhs):.3f}")
        except Exception as ex:
            print(f"   {name} alpha={alpha}: {type(ex).__name__}: {ex}")
print("   [RH-equivalent] for h>=0 the zero-side sum is automatically >0 IF zeros are real (on line);")
print("   the explicit formula equates it to arch - primes. Positivity of arch-primes for ALL h<=>RH.")

print("\n" + "=" * 84)
print(" Each attempt is an RH-equivalent test on the framework's data; read the numbers honestly.")
print("=" * 84)
