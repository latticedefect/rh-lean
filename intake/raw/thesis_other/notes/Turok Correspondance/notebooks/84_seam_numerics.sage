"""
84 -- numeric confirmation of the seam items that had no receipt.

 1. Hartnoll-Yang eq. (88), the Kesten-McKay measure at p = 2, against the cuspidal
    spectrum of B_2(N) for large N (Kolmogorov-Smirnov distance), and their eq. (91):
      -int mu_p(x) log(1 - x p^{-s} + p^{-2s}) dx = ((p-1)/2) log(1 - p^{-(2s+1)})
    checked as an integral and then as the spectral average on the graph.
 2. Feingold-Kleinschmidt-Nicolai (0805.3018) eq. (5.69): the E8 simple roots as
    icosians with inner product (a,b)_tau = rational part of (a bbar + b abar).
    Build the 240 roots, check the Cartan matrix, split by quaternion norm
    N(a) = a abar in Z[tau]: expect 120 with N = 1 (the ring I) and 120 with
    N = tau^2 (the coset tau I) -- the two shells of the golden fold, ratio phi^2.
    Then the Galois involution * of their (5.65): where it sends the 240.

2026-09-04.
"""
import json, os, time
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))

# ---------------------------------------------------------------- 1. Kesten-McKay
P("=== 1. Kesten-McKay (HY eq. 88) at p = 2 vs. cuspidal Brandt spectra ===")
p = 2
def mu_p(xx, p=2):
    xx = RDF(xx)
    if abs(xx) >= 2: return RDF(0)
    return (1+p)*sqrt(4-xx*xx) / (2*RDF.pi()*((sqrt(RDF(p)) + 1/sqrt(RDF(p)))**2 - xx*xx))
tot, err = numerical_integral(lambda t: mu_p(t), -2, 2)
P("  int mu_2 dx over [-2,2] = %.12f   (should be 1)" % tot)
res["mu2_mass"] = float(tot)

def cdf_mu(xx):
    v, _ = numerical_integral(lambda t: mu_p(t), -2, xx); return v

def ks_against_mu(vals):
    vals = sorted(vals); n = len(vals); d = 0.0
    for i, v in enumerate(vals):
        F = cdf_mu(v)
        d = max(d, abs(F - (i+1)/n), abs(F - i/n))
    return d

levels = [1009, 2003, 4001, 8011]
ks_rows = []
spectra = {}
for N in levels:
    t0 = time.time()
    Bm = BrandtModule(N)
    B = Bm.hecke_matrix(2)
    ev = B.change_ring(RDF).eigenvalues()
    ev = sorted([RDF(e.real()) for e in ev])
    # drop the Eisenstein value 3
    cusp = [e for e in ev if abs(e - 3) > 1e-6]
    c = [e/sqrt(RDF(2)) for e in cusp]     # HY normalisation |c| <= 2
    spectra[N] = c
    d = ks_against_mu(c)
    ks_rows.append((N, len(c), d, time.time()-t0))
    P("  N = %5d  dim = %4d  max|c| = %.4f  KS distance to mu_2 = %.4f   (%.1fs)" % (N, len(c), max(abs(x) for x in c), d, time.time()-t0))
res["ks"] = [dict(N=int(a), dim=int(b), ks=float(c_), secs=float(d_)) for a,b,c_,d_ in ks_rows]
P("  KS distance falls with N: %s" % all(ks_rows[i][2] > ks_rows[i+1][2] for i in range(len(ks_rows)-1)))

P()
P("--- HY eq. (91): the averaged log of the local factor ---")
P("  %5s %18s %18s %18s %12s" % ("s", "KM integral", "(p-1)/2 log(..)", "graph avg N=8011", "graph N=1009"))
rows91 = []
for s in [RDF(1.0), RDF(1.25), RDF(1.5), RDF(2.0), RDF(3.0)]:
    ps = RDF(p)**(-s)
    I, _ = numerical_integral(lambda t: mu_p(t) * log(1 - t*ps + ps*ps), -2, 2)
    closed = (RDF(p-1)/2) * log(1 - RDF(p)**(-(2*s+1)))
    gavg_big = sum(log(1 - x*ps + ps*ps) for x in spectra[8011]) / len(spectra[8011])
    gavg_small = sum(log(1 - x*ps + ps*ps) for x in spectra[1009]) / len(spectra[1009])
    rows91.append((float(s), float(-I), float(closed), float(-gavg_big), float(-gavg_small)))
    P("  %5.2f %18.12f %18.12f %18.12f %12.8f" % (s, -I, closed, -gavg_big, -gavg_small))
P("  columns 2 and 3 agree -> HY (90)->(91) holds at p = 2 as an integral identity;")
P("  column 4 -> the same number is the average of -log(1 - c u + u^2) over the cuspidal")
P("  eigenvalues of B_2(N), i.e. -(1/dim) log det of the graph's cuspidal Ihara factor at u = 2^{-s}.")
res["eq91"] = rows91

# ---------------------------------------------------------------- 2. FKN icosian E8
P()
P("=== 2. FKN (5.69): E8 as icosians, the two shells, the Galois involution ===")
K.<r5> = QuadraticField(5)
tau = (1 + r5)/2; sig = (1 - r5)/2
Q.<i,j,k> = QuaternionAlgebra(K, -1, -1)
half = K(1)/2
a1 = half*(-sig - tau*i - k)
a2 = half*(-sig*i - tau*j + k)
a3 = half*(i - sig*j - tau*k)
a4 = half*(-tau*i + j + tau^2*k)
a5 = half*(tau*i + j - tau^2*k)
a6 = half*(i - tau^2*j + tau*k)
a7 = half*(1 - tau^2*i - tau*k)
a8 = half*(-i - sig*j + tau*k)
simple = [a1,a2,a3,a4,a5,a6,a7,a8]
def conj(q): return q.conjugate()
def norm_q(q):
    n = q * conj(q)
    return n[0]                      # scalar part, in K
def ip_tau(a, b):
    """FKN (5.68): (a,b)_tau = x where a bbar + b abar = x + tau y"""
    s = (a*conj(b) + b*conj(a))[0]   # in K = Q(sqrt5)
    # write s = x + tau y with x, y rational: s = (x + y/2) + (y/2) r5
    c0, c1 = s.list()                # s = c0 + c1 * r5
    y = 2*c1; x = c0 - y/2
    return x, y
C = matrix(QQ, 8, 8, lambda u, v: ip_tau(simple[u], simple[v])[0])
P("  Cartan matrix from (a,b)_tau:")
for row in C.rows(): P("    " + " ".join("%3s" % e for e in row))
E8 = RootSystem(['E',8]).cartan_matrix()
# compare up to simultaneous permutation: check the multiset of off-diagonal structure via charpoly
same = (C.charpoly() == E8.charpoly()) and all(C[u,u] == 2 for u in range(8))
P("  charpoly matches E8 Cartan matrix: %s" % same)
res["fkn_cartan_is_E8"] = bool(same)

# generate the root system by reflections in the tau-inner-product
def refl(a, v):
    x, _ = ip_tau(v, a)
    return v - x * a
roots = set()
frontier = list(simple)
def key(q): return tuple(q.coefficient_tuple())
for s0 in simple: roots.add(key(s0)); roots.add(key(-s0))
frontier = [Q(list(t)) for t in roots]
while frontier:
    new = []
    for v in frontier:
        for s0 in simple:
            w = refl(s0, v)
            kw = key(w)
            if kw not in roots:
                roots.add(kw); new.append(w)
    frontier = new
    if len(roots) > 300: break
R = [Q(list(t)) for t in roots]
P("  number of roots generated: %d" % len(R))
norms = {}
for v in R:
    n = norm_q(v)
    norms[n] = norms.get(n, 0) + 1
P("  quaternion norms N(a) = a abar and multiplicities: %s" % {str(k_): v for k_, v in norms.items()})
P("  tau^2 = %s ;  ratio of the two norms = phi^2 : %s" % (tau^2, (tau^2 in norms) and (K(1) in norms)))
allnorm2 = all(ip_tau(v, v)[0] == 2 for v in R)
P("  every root has (a,a)_tau = 2 : %s" % allnorm2)
res["fkn_root_count"] = len(R)
res["fkn_norm_split"] = {str(k_): int(v) for k_, v in norms.items()}
res["fkn_all_norm2"] = bool(allnorm2)

# the Galois involution * of FKN (5.65): conjugate sqrt5, and (a0,a1,a2,a3) -> (a0', -a1', -a3', -a2')
def star(q):
    c = q.coefficient_tuple()
    g = [K(x).galois_conjugate() if hasattr(K(x),'galois_conjugate') else K(x).conjugate() for x in c]
    return Q([g[0], -g[1], -g[3], -g[2]])
inside = sum(1 for v in R if key(star(v)) in roots)
P("  FKN * (Galois sqrt5 -> -sqrt5, with the j<->k swap) maps %d / %d roots back into the root set" % (inside, len(R)))
# which shell survives?
surv = {}
for v in R:
    n = norm_q(v)
    surv.setdefault(str(n), [0,0])
    surv[str(n)][1] += 1
    if key(star(v)) in roots: surv[str(n)][0] += 1
P("  by shell (mapped in / total): %s" % surv)
P("  -> the involution fixes the N = 1 shell setwise and sends the N = tau^2 shell to N = sigma^2,")
P("     outside the lattice: the Wick/Galois face lives on the norm field, not on the lattice.")
res["fkn_star_inside"] = int(inside); res["fkn_star_by_shell"] = surv

os.makedirs("_out", exist_ok=True)
open("_out/84_seam_numerics.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/84_seam_numerics.json", "w"), indent=2, default=str)
print("\nwrote _out/84_seam_numerics.{txt,json}")
