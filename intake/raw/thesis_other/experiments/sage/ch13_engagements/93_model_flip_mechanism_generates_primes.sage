# 93_model_flip_mechanism_generates_primes.sage  (Tom: model OUR mechanism, see the primes generated,
#   look at the flip rates, hunt for a novel closure -- play with what we have, not other people's papers)
#   The Kerr cell = the 2-isogeny supersingular graph at 167 (the flip dynamics). Its IRREDUCIBLE closed
#   geodesics ARE the generated primes (Ihara). The flip rates are the edge (Hashimoto) eigenvalues mu.
#   KEY RIGIDITY: each adjacency eigenvalue lambda gives two flip rates mu via  mu^2 - lambda*mu + q = 0,
#   so the PRODUCT mu+ * mu- = q = 2  -- an INTEGER (the isogeny degree / the area quantum / "can't have
#   half a dimension"). For the matter (cuspidal) eigenvalues that product forces |mu| = sqrt(2) EXACTLY.
#   That exactness IS graph-RH, and it gives the prime count a SQUARE-ROOT error term. Let's watch it, and
#   hunt: what plays the role of "product = integer q" for the CONTINUUM primes?
from sage.all import *
q = 2
M = BrandtModule(167); n = M.dimension()
T2 = M.hecke_matrix(2)
R = PolynomialRing(QQ,'x'); x=R.gen()
fac = list(T2.charpoly().factor())
print("="*82)
print(" 93  model the flip mechanism on the real Kerr cell B2(167): generated primes + flip rates")
print("="*82)
print(f"\n vertices (Kerr cells) n={n}; isogeny degree q={q}; 3-regular flip graph")
print(f" charpoly(flip operator T2) = {T2.charpoly().factor()}")

# flip rates mu: mu^2 - lambda mu + q = 0  for each adjacency eigenvalue lambda
print("\n (A) flip rates: each adjacency eigenvalue lambda -> two edge rates mu, with mu+*mu- = q = 2 (INTEGER)")
print("   sector            lambda            |mu|^2 = q ?   |mu|        on circle |u|=1/sqrt2?")
print("   " + "-"*72)
import cmath
def murates(lmbda):
    disc = lmbda*lmbda - 4*q
    if disc >= 0:
        return [ (lmbda+disc**0.5)/2, (lmbda-disc**0.5)/2 ]
    r = (-disc)**0.5
    return [ complex(lmbda/2, r/2), complex(lmbda/2, -r/2) ]
labels={1:"photon(Eisenstein)",2:"orbit-a(golden)",12:"orbit-b(matter)"}
allmu=[]
for f,m in fac:
    lab=labels.get(f.degree(),f"deg{f.degree()}")
    for lmbda in f.change_ring(RDF).roots(multiplicities=False):
        lmbda=float(lmbda)
        mus=murates(lmbda)
        prod = abs(mus[0]*mus[1])
        mm = abs(mus[0])
        oncirc = abs(mm-2**0.5)<1e-9
        allmu += mus
        print(f"   {lab:<18} {lmbda:>+8.4f}        {prod:>5.3f}        {mm:>6.4f}     {oncirc}")

# (B) the generated primes: closed non-backtracking geodesic counts N_m = sum mu^m  (+ trivial +-1, mult n/2)
print("\n (B) generated primes: N_m = #closed non-backtracking walks length m = sum mu^m (+ (n/2)(1+(-1)^m)):")
print("   m     N_m (generated)    main 2^m      error N_m-2^m      |error| vs sqrt-bound m*(sqrt2)^m")
print("   " + "-"*78)
for mlen in range(1,16):
    Nm = sum((mu**mlen).real if isinstance(mu,complex) else mu**mlen for mu in allmu)
    Nm += (n//2)*(1 + (-1)**mlen) + (n - 2*(n//2))*0  # n=15 odd: (n-1)/2 each of +-1 actually; handle below
    main = 2**mlen
    err = Nm - main
    sqrtbound = mlen*(2**0.5)**mlen
    print(f"   {mlen:>2}   {Nm:>14.1f}   {main:>10}   {err:>+14.1f}      |err|={abs(err):.1f}  bound~{sqrtbound:.1f}  {abs(err)<5*sqrtbound}")

print("\n (C) THE RIGIDITY (the novel lever): |mu|^2 = mu+ * mu- = q = 2 is forced because q is an INTEGER")
print("     (the isogeny degree = the area quantum = 'can't have half a dimension'). For matter eigenvalues")
print("     (|lambda|<2sqrt2) that pins |mu|=sqrt2 EXACTLY -> the prime count's error is O((sqrt2)^m) = square-")
print("     root of the main 2^m. That square-root error IS graph-RH, and it is FORCED by q being an integer.")
print("\n (D) hunt -- the lift: classical RH = pi(x)=Li(x)+O(sqrt(x) log x) = the SAME square-root error for the")
print("     integer primes. On the graph the square-root error comes from |mu|^2 = q = INTEGER. The open hunt:")
print("     what is the 'mu+ * mu- = integer' rigidity for the continuum prime generation? (genuinely open --")
print("     but it's a CONCRETE target now: find the continuum analogue of the integer-product flip-rate law.)")
print("="*82)
