# =============================================================================
# 56_explore_lattice_zeta_positivity_forward.sage
#   FORWARD exploration building on receipt 55's POSITIVE result (Tom: "didn't we get a positive
#   result... explore it again properly" — not anchored on issue-08's tags).
#   55 established: zeta is the EXACT universal factor of the framework's quadratic-field Dedekind
#   zetas zeta_K = zeta * L(chi_K), holding on the critical line. Ch13 sec13.1.7 is the canonical home.
#
#   The framework's NATIVE proof tool is POSITIVITY (theta coeffs >= 0; Deligne gives the cuspidal floor).
#   So explore FORWARD, open-minded:
#   (1) the framework lattice zetas zeta_K -- find their actual zeros on the line (numerical), all three fields.
#   (2) the lattice THETA positivity: coeffs >= 0 (the native tool); does it give zeta_K anything bare zeta lacks?
#   (3) the honest forward question: zeta_K = zeta * L(chi_K) -- does zeta_K-RH REDUCE the difficulty,
#       or does containment (zeta_K-RH contains zeta-RH) mean realizing zeta as a factor never reduces it?
#       Compute the actual zero structure and report -- conclusion in chat, open-minded.
# =============================================================================
import mpmath
mpmath.mp.dps = 30
from sage.all import kronecker_character, QuadraticField, BinaryQF_reduced_representatives

print("="*84)
print(" 56  FORWARD: the framework lattice zetas, zeta the universal factor, theta-positivity")
print("="*84)

# Dirichlet L via mpmath, for the framework's quadratic characters
def Lchi(D, s):
    # L(s, chi_D) for the Kronecker character mod |D|
    chi = kronecker_character(D)
    m = chi.modulus()
    return mpmath.lerchphi  # placeholder; use direct Dirichlet sum via functional eqn through mpmath.dirichlet

def L_kron(D, s, terms=None):
    # robust: use mpmath's built-in via the Hurwitz/Dirichlet character L-function
    chi = kronecker_character(D)
    m = int(chi.modulus())
    coeffs = [complex(chi(n)) for n in range(m)]
    # mpmath.lfun not available generally; build via mpmath.zeta Hurwitz: L = sum_a chi(a) m^{-s} zeta(s, a/m)
    return sum(coeffs[a]*mpmath.power(m, -s)*mpmath.zeta(s, mpmath.mpf(a)/m) for a in range(1,m) if coeffs[a]!=0)

fields = [(-167,"CM bridge √−167"), (5,"golden vacuum √5"), (-3,"hexagonal √−3")]

# ---- (1) find zeros of zeta_K = zeta * L(chi_K) on the critical line (sign changes of the real Z-like fn) ----
print("\n (1) zeros of the framework lattice zetas zeta_K(1/2+it) on the critical line (first few t):")
print("     (zeta_K = zeta * L(chi_K); a zero is zeta's OR L(chi_K)'s. Tag each.)")
for D,name in fields:
    Dd = int(QuadraticField(D).discriminant())
    print(f"\n   {name}  (disc {Dd}):")
    # scan t, find sign changes of Re and detect |zeta_K| minima
    found = []
    t = 1.0
    prev = None
    while t < 30 and len(found) < 6:
        s = mpmath.mpc(0.5, t)
        z = mpmath.zeta(s)
        L = L_kron(Dd, s)
        zK = z*L
        val = abs(zK)
        # zero detection: local minimum near 0
        if prev is not None and prev[1] > val and val < 0.05:
            # refine
            found.append((round(t,3), round(float(abs(z)),4), round(float(abs(L)),4)))
        prev = (t, val)
        t += 0.02
    for (tt,za,La) in found:
        tag = "ZETA zero" if za < 0.05 else ("L(chi) zero" if La < 0.05 else "?")
        print(f"     t={tt:>7}:  |zeta|={za:<8} |L(chi)|={La:<8}  -> {tag}")

# ---- (2) lattice theta positivity (the native tool) ----
print("\n (2) lattice theta positivity (the framework's native tool): vector counts >= 0")
for D,name in fields:
    forms = BinaryQF_reduced_representatives(QuadraticField(D).discriminant())
    R=30; N=12; tot=[0]*N
    for f in forms:
        a,b,c=f[0],f[1],f[2]
        for x in range(-R,R+1):
            for y in range(-R,R+1):
                v=a*x*x+b*x*y+c*y*y
                if 0<=v<N: tot[v]+=1
    allpos = all(t>=0 for t in tot)
    print(f"   {name}: theta coeffs n=0..{N-1} = {tot}   all>=0? {allpos}")

# ---- (3) the containment check: does zeta_K-RH reduce zeta-RH? ----
print("\n (3) containment: zeta_K = zeta * L(chi_K). At a ZETA zero, zeta_K vanishes regardless of L.")
rho = mpmath.mpc(0.5, 14.1347251417346937904572519836)  # zeta's first zero (high precision)
print(f"   at zeta's first zero rho = 1/2 + {float(rho.imag):.6f}i:")
print(f"     |zeta(rho)| = {float(abs(mpmath.zeta(rho))):.2e}")
for D,name in fields:
    Dd=int(QuadraticField(D).discriminant())
    zK = mpmath.zeta(rho)*L_kron(Dd,rho)
    print(f"     |zeta_K(rho)| [{name}] = {float(abs(zK)):.2e}  (vanishes because zeta does -> zeta_K-RH ⊇ zeta-RH)")

print("\n" + "="*84)
print(" RAW above (zeros on line, theta positivity, containment). Reading in chat, open-minded.")
print("="*84)
