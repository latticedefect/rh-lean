# =============================================================================
# 25_weil_positivity_shot.sage  --  THE SHOT: Connes' RH criterion (Weil positivity)
#   on the framework's L-function, with the explicit-formula IDENTITY validated first.
#
#   RH for L(f,s)  <=>  Weil positivity:  W(g) >= 0 for every g = f * f~ (so ghat = |fhat|^2 >= 0),
#   where the Weil explicit formula (weight-2 newform, level N, ARITHMETIC norm, center 1,
#   zeros at 1+i*gamma) is the IDENTITY
#
#     sum_gamma h(gamma)  =  (1/2pi) INT h(r)[ log N - 2 log(2pi) + 2 Re psi(1+ir) ] dr
#                            - (1/pi) SUM_{p,k} (2 cos(k theta_p) log p / p^{k/2}) hhat(k log p)
#
#   with a_f(p) = 2 sqrt(p) cos(theta_p) the framework's COMPUTED chemical potentials
#   (Deligne: |cos theta_p| <= 1), hhat(u) = INT h(r) e^{iru} dr.
#
#   STEP 1 (the bug-catcher): VALIDATE the identity -- LHS (computed zeros) =? arch - primes.
#          (receipt 24.3 failed exactly here; if it validates now, the implementation is right.)
#   STEP 2: Weil positivity -- W(g) = arch(g) - primes(g) for g = Gaussian autocorrelation
#          (ghat >= 0). RH <=> W(g) >= 0 for all such g. Test a family.
#   STEP 3 (the framework lever): is the positivity FORCED by EK-genericity? Recompute the
#          prime term with (a) the framework's a_f(p) vs (b) a random Sato-Tate surrogate.
#          If both give W >= 0 with the arch term dominating the Deligne-bounded prime term,
#          the positivity follows from Sato-Tate/EK-genericity -- which the framework HAS (verified).
#
#   HONEST: a clean W>=0 is RH-consistent (Weil positivity holds numerically); proving W>=0 for
#   ALL g from the structure is RH. This tests whether the framework's EK-generic structure
#   makes that positivity manifest. Tags [VALIDATE]/[NUMERICAL]/[STRUCTURE].
# =============================================================================

from sage.all import Newforms, CDF, RR, sqrt, pi, gamma as Gamma, exp, log, psi, prime_range, I as Iunit, cos, arccos, srange

N = 167
forms = Newforms(N, 2, names='a')
f = forms[1]                                                     # orbit-b, eps=+1 (cleaner, no central zero)
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]

# ---- reliable low zeros (fine step so none are missed up to T) ----
Lf = f.lseries(embedding=0)
def Zn(t):
    s = CDF(1, t)
    pref = CDF(N)**(s/2) * (2*CDF(pi))**(-s) * CDF(Gamma(s))
    return (pref/abs(pref) * CDF(Lf(s))).real()
zeros, pt, pz, t = [], 1e-6, Zn(1e-6), 0.02
while t <= 18.0:
    z = Zn(t)
    if pz == 0 or (pz < 0) != (z < 0):
        zeros.append((pt+t)/2)
    pt, pz, t = t, z, t+0.02
zeros = [g for g in zeros if g > 0.05]
print("=" * 84)
print(" 25  THE SHOT: Weil positivity (Connes RH criterion) on the framework L-function")
print("=" * 84)
print(f"   orbit-b zeros up to T=18: {len(zeros)} found: {[round(g,2) for g in zeros]}")

# ---- chemical potentials theta_p (framework's computed a_f(p)) ----
P = list(prime_range(2, 4000))
ap = {p: float(sig(f[p])) for p in P}                            # arithmetic a_f(p), totally real
theta = {p: float(arccos(max(-1.0, min(1.0, ap[p]/(2*sqrt(RR(p))))))) for p in P}

A = float(log(RR(N)) - 2*log(2*RR(pi)))                          # archimedean constant
def hh(u, t):                                                    # Fourier transform of Gaussian h(r)=exp(-r^2/2t^2)
    return float(t*sqrt(2*RR(pi))*exp(-(RR(t)**2)*(RR(u)**2)/2))
def h(r, t):
    return float(exp(-(RR(r)**2)/(2*RR(t)**2)))

def arch_term(t):
    rs = srange(-30, 30, 0.02)
    return float(sum(h(r,t)*(A + 2*complex(psi(CDF(1, r))).real) for r in rs) * 0.02 / (2*RR(pi)))

def prime_term(t, thetas):
    s = 0.0
    for p in P:
        lp = float(log(RR(p)))
        for k in (1,2,3):
            term = 2*cos(k*thetas[p]) * lp / float(RR(p)**(RR(k)/2)) * hh(k*lp, t)
            s += term
    return s / float(RR(pi))

# -----------------------------------------------------------------------------
# STEP 1 -- VALIDATE the explicit formula identity.
# -----------------------------------------------------------------------------
print("\n STEP 1.  validate the explicit-formula identity  (LHS zeros == arch - primes ?)")
print("   t     LHS=sum_gamma h(gamma)    arch(h)     primes(h)    arch-primes    identity gap")
print("   " + "-"*78)
for t in [2.0, 3.0, 4.0]:
    LHS = 2.0*sum(h(g,t) for g in zeros)                         # both +-gamma
    arch = arch_term(t); prm = prime_term(t, theta); rhs = arch - prm
    print(f"   {t:.1f}   {LHS:18.4f}   {arch:9.4f}   {prm:9.4f}   {rhs:11.4f}   {abs(LHS-rhs):.4f}")

# -----------------------------------------------------------------------------
# STEP 2 -- Weil positivity for g = autocorrelation (ghat = |fhat|^2 >= 0).
#   Use g with ghat(u) = exp(-u^2/(2 w^2)) (>=0); then W(g) = arch(g) - primes(g) must be >=0 iff RH.
#   (arch and primes use ghat directly as the test transform.)
# -----------------------------------------------------------------------------
print("\n STEP 2.  Weil positivity  W(g) = arch(g) - primes(g) >= 0  for ghat >= 0  (g = f*f~)")
def W_of_ghat(w, thetas):
    # ghat(u) = exp(-u^2/2w^2) >= 0 ; arch uses (1/2pi) INT ghat-as-spectral... use h(r)=ghat-inverse:
    # take h(r) = exp(-r^2/2w^2) (its own transform up to const, positive-definite) -> reuse arch/prime with t=w
    arch = arch_term(w); prm = prime_term(w, thetas)
    return arch - prm
for w in [1.0, 1.5, 2.0, 3.0, 4.0]:
    Wv = W_of_ghat(w, theta)
    print(f"   w={w:.1f}:  W(g) = {Wv:+.4f}   {'>= 0  (RH-consistent)' if Wv >= -1e-6 else '< 0  (!! would refute RH)'}")

# -----------------------------------------------------------------------------
# STEP 3 -- is positivity FORCED by EK-genericity? framework a_p vs random Sato-Tate surrogate.
# -----------------------------------------------------------------------------
print("\n STEP 3.  positivity from EK-genericity? prime-term: framework a_p vs random Sato-Tate")
# random Sato-Tate theta_p: density (2/pi) sin^2(theta) on [0,pi]; sample via index-varying deterministic draw
def st_sample(idx):
    # deterministic pseudo-random in [0,pi] with sin^2 weighting (rejection-free approx via inverse-cdf-ish)
    x = ((idx*2654435761) % 100000)/100000.0          # in [0,1), index-varied (no Math.random)
    # invert approx CDF of (2/pi)sin^2: F(t)=(t - sin t cos t)/pi ; Newton a couple steps
    tt = RR(pi)*x
    for _ in range(6):
        F = (tt - RR(cos(tt))*RR(__import__('math').sin(float(tt))))/RR(pi)
        fdens = (2/RR(pi))*RR(__import__('math').sin(float(tt)))**2
        tt = tt - (F - x)/max(fdens, 1e-6)
        tt = max(0.001, min(float(RR(pi))-0.001, float(tt)))
    return float(tt)
theta_rand = {p: st_sample(i+1) for i,p in enumerate(P)}
print("   w     W(framework a_p)     W(random Sato-Tate)     arch(w)      (prime term bounded by Deligne)")
print("   " + "-"*82)
for w in [1.5, 2.0, 3.0]:
    arch = arch_term(w)
    Wf = arch - prime_term(w, theta); Wr = arch - prime_term(w, theta_rand)
    print(f"   {w:.1f}   {Wf:+.4f}            {Wr:+.4f}              {arch:.4f}")
print("\n   [structure] if BOTH stay >= 0 with arch dominating the Deligne-bounded prime term, the")
print("   positivity follows from Sato-Tate/EK-genericity -- which the framework HAS (verified, sec.13.6.3).")
print("=" * 84)
