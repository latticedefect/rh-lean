# =============================================================================
# Ch 2 §2.10 — experiment 02 (FAST rerun of experiment 01 at many primes)
#
# Same question as 01: does the framework's orbit-a (golden, photon) / orbit-b
# (deg-12, matter) split leave a Sato-Tate fingerprint in the chemical potentials
# a_f(q)?  Experiment 01 (25 primes, Brandt matrices) hinted orbit-a sits BELOW
# Sato-Tate (M2=0.76, M4=1.16) while orbit-b looks generic (M2=1.10, M4=2.24) --
# but 25 primes is small-sample. Here we go to MANY more primes, fast.
#
# WHY THIS IS FAST: experiment 01 recomputed a full Brandt matrix B_q(167) for every
# prime q (theta-series cost grows with q -> slow). By Eichler + Jacquet-Langlands
# (the keystone, Ch 5 §5.5.5) the cuspidal Brandt eigenvalues a_f(q) ARE the classical
# Hecke eigenvalues of the weight-2 newforms of level 167. Sage computes those from
# newform q-expansions in one shot, cheaply, to high precision. So we get the identical
# numbers with a fraction of the work.
#
# Hecke fields of weight-2 trivial-character newforms are totally real, so a degree-d
# Galois orbit gives d real embeddings = d individual "forms"; orbit-a is the degree-2
# Q(sqrt5) orbit, orbit-b the degree-12 orbit. We collect u = sigma(a_f(q))/sqrt(q)
# over all real embeddings sigma and all primes q != 167, and report M2=<u^2>, M4=<u^4>.
#   Sato-Tate (non-CM): M2 -> 1, M4 -> 2.   CM: M4 -> 3.
# =============================================================================

import numpy as np
import json

P = 167
PREC = 4000   # q-expansion precision -> primes up to ~4000 (≈ 550 primes), cheap via qexp

print("="*72)
print(f"Sato-Tate moments of chemical potentials a_f(q), level p = {P} (fast/newforms)")
print(f"q-expansion precision = {PREC}")
print("="*72)

nfs = Newforms(P, 2, names='a')
print(f"# Galois orbits of weight-2 newforms at level {P}: {len(nfs)}")
for f in nfs:
    print(f"   orbit: Hecke field degree = {f.hecke_eigenvalue_field().degree()}")

golden = (-1 + sqrt(5))/2   # 1/phi
primes_list = [q for q in prime_range(2, PREC) if q != P]
sq = {q: float(sqrt(q)) for q in primes_list}

def orbit_label(f):
    """orbit-a iff degree 2 with a_f(2) a root of x^2+x-1 (the golden pair); else orbit-b."""
    d = f.hecke_eigenvalue_field().degree()
    if d == 2:
        # check a_f(2) satisfies x^2 + x - 1 = 0
        a2 = f[2]
        if a2.minpoly() == a2.parent().polynomial_ring()('x^2 + x - 1') or \
           (a2*a2 + a2 - 1 == 0):
            return "orbit-a"
    return "orbit-b"

# collect normalized eigenvalues u = sigma(a_f(q))/sqrt(q) per orbit, over all real embeddings
data = {"orbit-a": [], "orbit-b": []}
per_form = {}   # (orbit, embedding_index) -> list of u, to also see individual forms
a2_report = []

for fi, f in enumerate(nfs):
    lab = orbit_label(f)
    K = f.hecke_eigenvalue_field()
    embs = K.embeddings(RDF) if K.degree() > 1 else [None]
    qexp = f.qexp(PREC)                 # one-shot q-expansion over K
    coeffs = qexp.list()                # coeffs[n] = a_f(n)
    # record a_f(2) per embedding for the cross-check vs Brandt / golden
    a2 = f[2]
    for ei, sigma in enumerate(embs):
        a2v = float(sigma(a2)) if sigma is not None else float(a2)
        a2_report.append((lab, a2v))
        us = []
        for q in primes_list:
            aq = coeffs[q]
            aqv = float(sigma(aq)) if sigma is not None else float(aq)
            us.append(aqv / sq[q])
        data[lab].extend(us)
        per_form[(lab, fi, ei)] = np.array(us)

# ---- q=2 cross-check: orbit-a should be the golden pair {1/phi, -phi} ----
print("\n-- q=2 chemical potentials a_f(2) (cross-check vs Brandt / golden) --")
for lab, a2v in sorted(a2_report, key=lambda t: t[1]):
    tag = ""
    if abs(a2v - float(golden)) < 1e-9: tag = "  = 1/phi"
    if abs(a2v - float(-golden-1)) < 1e-9: tag = "  = -phi"
    print(f"   {lab:8s}  a_f(2) = {a2v:+8.5f}{tag}")

# ---- moments ----
print("\n-- Sato-Tate normalized moments (non-CM: M2~1, M4~2 ; CM: M4~3) --")
results = {}
for lab in ["orbit-a", "orbit-b"]:
    u = np.array(data[lab])
    m2, m4 = float(np.mean(u**2)), float(np.mean(u**4))
    results[lab] = {"n_samples": int(u.size), "M2": m2, "M4": m4}
    print(f"   {lab:8s}: {u.size:5d} samples   M2 = {m2:.4f}   M4 = {m4:.4f}")

print("\n-- individual forms (orbit, form#, embedding#): M2, M4 --")
for key in sorted(per_form):
    u = per_form[key]
    print(f"   {key[0]:8s} f{key[1]} e{key[2]}:  M2 = {np.mean(u**2):.4f}  M4 = {np.mean(u**4):.4f}")

# ---- theta histogram per orbit ----
import math
bins = np.linspace(0, math.pi, 7)
def st_frac(lo, hi):
    f = lambda t: (t/2 - math.sin(2*t)/4)
    return (2/math.pi)*(f(hi)-f(lo))
print("\n-- theta histogram vs Sato-Tate (2/pi) sin^2 --")
print("   bin(deg)     " + "".join(f"{int(np.degrees(bins[k])):>4d}-{int(np.degrees(bins[k+1])):<3d}" for k in range(6)))
print("   ST expected  " + "".join(f"{st_frac(bins[k],bins[k+1]):>8.3f}" for k in range(6)))
for lab in ["orbit-a", "orbit-b"]:
    u = np.array(data[lab])
    x = np.clip(u/2.0, -1, 1)           # u = a/sqrt q ; a/(2 sqrt q) = u/2 = cos theta
    th = np.arccos(x)
    h, _ = np.histogram(th, bins=bins); h = h/h.sum()
    print(f"   {lab:12s}" + "".join(f"{h[k]:>8.3f}" for k in range(6)))

with open("experiments/sage/ch02_background/02_moments.json", "w") as fh:
    json.dump({"level": int(P), "prec": int(PREC), "n_primes": int(len(primes_list)),
               "sectors": results}, fh, indent=2)
print("\nsaved: 02_moments.json")
print("="*72)
