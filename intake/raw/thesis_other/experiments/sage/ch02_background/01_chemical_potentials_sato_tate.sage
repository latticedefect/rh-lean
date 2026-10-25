# =============================================================================
# Ch 2 §2.10 (the condensed-matter vacuum) — experiment 01
#
# WHAT THIS TESTS, AND WHY
# ------------------------
# §2.10 makes a sharp claim (insight, identification-grade): Hartnoll-Yang 2025
# leave the chemical potentials of the conformal primon gas *random* (conjecturally
# Sato-Tate, density sin^2(theta)); the framework instead *computes* them as the
# cuspidal Hecke eigenvalues a_f(q) of the Brandt operator B_2(167) -- via Theorem
# 1.6.K, the Ihara zeta of the level-167 graph IS the HY partition function
# Z_I = prod_f L(f,s), and the local Euler factor at prime q is fixed by a_f(q).
#
# But the framework also SPLITS the 14 cuspidal forms into two sectors (Ch 5 §5.3):
#   - orbit-a : the GOLDEN pair, B_2-eigenvalues {1/phi, -phi}  (roots of x^2+x-1),
#               photon-adjacent / EM sector;
#   - orbit-b : the degree-12 S_12-Galois MATTER sector (roots of the deg-12 factor).
#
# QUESTION: does the framework's physical sector split leave a STATISTICAL fingerprint
# in the chemical potentials? Sato-Tate (non-CM) predicts the normalized eigenvalues
# x = a_f(q)/(2 sqrt(q)) follow the semicircle law (2/pi) sqrt(1-x^2) on [-1,1], with
# normalized moments of a/sqrt(q):  M2 -> 1,  M4 -> 2  (Catalan C_2).
#   - A CM form gives instead M4 -> 3 (and an atom at a=0 on inert primes).
#   - Real multiplication / inner twist (a candidate for the golden orbit-a pair, whose
#     q=2 eigenvalues live in Q(sqrt5)) can shift the Sato-Tate group and the moments.
# So M2,M4 per sector either CONFIRM the forms are generic (supporting HY's randomness
# assumption applied to B_2(167)) or EXPOSE that orbit-a is statistically special --
# which would be a number-theoretic signature of the framework's photon/matter split.
#
# METHOD
# ------
# The Brandt-Hecke operators B_q(167) all COMMUTE (they are Hecke operators on the
# 15-dim Brandt module). B_2 has 15 DISTINCT eigenvalues (1 Eisenstein + 2 orbit-a +
# 12 orbit-b, all distinct since the deg-12 factor is separable with S_12 Galois group),
# so the right-eigenvectors of B_2 are a simultaneous eigenbasis for every B_q. For each
# such eigenvector v_i, B_q v_i = a_i(q) v_i, and we read a_i(q) off componentwise
# (taking the largest-magnitude component for numerical stability, and recording the
# max relative spread across components as a residual check that v_i really is a
# B_q-eigenvector).
#
# Outputs: prints a per-sector moment table + crude theta-histogram; saves a CSV of the
# full a_f(q) table and a JSON receipt of the moments.
# =============================================================================

import numpy as np
import json, csv

P = 167
PRIME_BOUND = 300          # use primes q < PRIME_BOUND (q != 167, ramified)
GOLDEN = (-1 + sqrt(5))/2  # 1/phi ~ 0.618 ; the other orbit-a eigenvalue is -phi ~ -1.618

M = BrandtModule(P)
B2 = matrix(RDF, M.hecke_matrix(2))          # 15x15, real, NON-symmetric
B2_np = np.array(B2, dtype=float)

# Right eigenvectors of B2 (shared by all B_q). eig() returns columns = right eigvecs.
w2, V = np.linalg.eig(B2_np)                  # w2[i] = B2-eigenvalue, V[:,i] = eigenvector
w2 = np.real(w2)                              # spectrum is real here
V  = np.real(V)

# Classify each eigenvector into a sector by its B2 eigenvalue.
def classify(lam):
    if abs(lam - 3.0) < 1e-6:                 # Eisenstein photon, a_E(q) = q+1 (not cuspidal)
        return "eisenstein"
    if abs(lam - float(GOLDEN)) < 1e-4 or abs(lam - float(-GOLDEN - 1)) < 1e-4:
        return "orbit-a"                      # golden pair {1/phi, -phi}
    return "orbit-b"                          # degree-12 matter sector

sector = [classify(l) for l in w2]

# primes q to sample (exclude the ramified prime 167)
primes_list = [q for q in prime_range(2, PRIME_BOUND) if q != P]

# Build the a_f(q) table: rows = the 15 forms (by eigenvector index), cols = primes q.
A = np.zeros((15, len(primes_list)))
max_residual = 0.0
for j, q in enumerate(primes_list):
    Bq = np.array(matrix(RDF, M.hecke_matrix(q)), dtype=float)
    for i in range(15):
        v = V[:, i]
        Bv = Bq @ v
        # componentwise ratio Bv/v on components where |v| is not tiny
        mask = np.abs(v) > 1e-3 * np.max(np.abs(v))
        ratios = Bv[mask] / v[mask]
        a = np.median(ratios)
        A[i, j] = a
        spread = (np.max(ratios) - np.min(ratios)) / (abs(a) + 1e-9)
        if spread > max_residual:
            max_residual = spread

print("="*72)
print(f"Brandt-Hecke chemical-potential statistics at level p = {P}")
print(f"primes sampled: {len(primes_list)} (q in [2,{PRIME_BOUND}), q != {P})")
print(f"max eigenvector-residual (should be ~0): {max_residual:.2e}")
print("="*72)

# Sanity: Eisenstein row should be exactly a_E(q) = q + 1.
for i in range(15):
    if sector[i] == "eisenstein":
        err = max(abs(A[i, j] - (q + 1)) for j, q in enumerate(primes_list))
        print(f"Eisenstein check  max|a_E(q) - (q+1)| = {err:.2e}   (expect ~0)")

# q=2 slice -- the concrete chemical potentials the framework computes (HY leave random)
print("\n-- q=2 chemical-potential slice  a_f(2)  (HY: these are 'random'; here: fixed) --")
order = sorted(range(15), key=lambda i: w2[i])
for i in order:
    print(f"  a_f(2) = {w2[i]:+8.5f}   sector = {sector[i]}")

# ----- Sato-Tate moments per sector -----
# Normalized variable x = a/(2 sqrt q) in [-1,1]; we report moments of u = a/sqrt(q):
#   M2 = <u^2>, M4 = <u^4>.  Sato-Tate(non-CM): M2->1, M4->2.  CM: M2->1, M4->3.
def sector_moments(rows):
    us = []
    for i in rows:
        for j, q in enumerate(primes_list):
            us.append(A[i, j] / sqrt(float(q)))
    us = np.array(us)
    return len(us), np.mean(us**2), np.mean(us**4), us

print("\n-- Sato-Tate normalized moments  (non-CM: M2~1, M4~2 ; CM: M2~1, M4~3) --")
results = {}
for name in ["orbit-a", "orbit-b"]:
    rows = [i for i in range(15) if sector[i] == name]
    n, m2, m4, us = sector_moments(rows)
    results[name] = {"n_forms": len(rows), "n_samples": int(n),
                     "M2": float(m2), "M4": float(m4)}
    print(f"  {name:8s}: {len(rows):2d} forms, {n:4d} samples   M2 = {m2:.3f}   M4 = {m4:.3f}")

# also each orbit-a form individually (they are a Galois-conjugate pair)
print("\n-- orbit-a, per individual form --")
for i in [k for k in range(15) if sector[k]=="orbit-a"]:
    _, m2, m4, _ = sector_moments([i])
    print(f"  form a_f(2)={w2[i]:+.5f}:  M2 = {m2:.3f}  M4 = {m4:.3f}")

# ----- crude theta histogram per sector vs sin^2 -----
print("\n-- theta = arccos(a/(2 sqrt q)) histogram  (Sato-Tate density (2/pi) sin^2 theta) --")
bins = np.linspace(0, np.pi, 7)
import math
# expected fraction per bin under sin^2 measure: integral (2/pi) sin^2 over bin
def st_frac(lo, hi):
    f = lambda t: (t/2 - math.sin(2*t)/4)  # antiderivative of sin^2
    return (2/math.pi) * (f(hi) - f(lo))
print("  bin (deg)      " + "".join(f"{int(np.degrees(bins[k])):>5d}-{int(np.degrees(bins[k+1])):<4d}" for k in range(6)))
print("  Sato-Tate exp  " + "".join(f"{st_frac(bins[k],bins[k+1]):>9.3f}" for k in range(6)))
for name in ["orbit-a", "orbit-b"]:
    rows = [i for i in range(15) if sector[i] == name]
    thetas = []
    for i in rows:
        for j, q in enumerate(primes_list):
            x = np.clip(A[i, j]/(2*sqrt(float(q))), -1, 1)
            thetas.append(math.acos(x))
    h, _ = np.histogram(thetas, bins=bins)
    h = h / h.sum()
    print(f"  {name:13s}" + "".join(f"{h[k]:>9.3f}" for k in range(6)))

# ----- save receipts -----
with open("experiments/sage/ch02_background/01_a_f_q_table.csv", "w") as fh:
    wtr = csv.writer(fh)
    wtr.writerow(["form_index", "sector", "a_f(2)"] + [f"a_f({q})" for q in primes_list])
    for i in range(15):
        wtr.writerow([i, sector[i], f"{w2[i]:.6f}"] + [f"{A[i,j]:.6f}" for j in range(len(primes_list))])

with open("experiments/sage/ch02_background/01_moments.json", "w") as fh:
    json.dump({"level": int(P), "prime_bound": int(PRIME_BOUND), "n_primes": int(len(primes_list)),
               "max_residual": float(max_residual), "sectors": results}, fh, indent=2)

print("\nsaved: 01_a_f_q_table.csv , 01_moments.json")
print("="*72)
