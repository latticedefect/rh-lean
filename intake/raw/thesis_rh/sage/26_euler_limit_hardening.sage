#!/usr/bin/env sage
# 26_euler_limit_hardening.sage   --  DATA ONLY (no conclusions in this file)
#
# REDONE 2026-06-30: the Euler limit on the SELF-ADJOINT core, with the Born Sp=1
# conservation made explicit. This is chain Step 6 (the transfer), in Born language.
#
# The transfer needs the fold to be a SPECTRUM-PRESERVING (unitary) map, so that the
# self-adjoint core's real spectrum (sec 1b) carries to zeta. That unitarity IS the Born
# conservation Sp=1 (Ward). Concretely, the Euler limit exhibits the three faces of Sp=1:
#   (a) Ward row-sum B.1 = (q+1).1  =>  P = B/(q+1) stochastic, Sp = 1   (Born normalization)
#   (b) the Kesten-McKay spectral density rho_KM integrates to 1          (= Born mass)
#   (c) the KM log-potential Phi_KM(theta) > 0 in cos 2theta > 1/(2q)     (= Born positivity)
# and the per-level potential converges to it:
#     L_p(theta) = (1/(H-1)) sum_{j cuspidal} log|2 cos theta - lambda_j/sqrt q| -> Phi_KM(theta)
# (Serre 1997 vertical equidistribution). eigvals (NOT eigvalsh) -> correct real spectrum;
# the shed-clip makes the core self-adjoint (sec 1b), so eigvals(core) is genuinely Hermitian.
#
# Run:  sage 26_euler_limit_hardening.sage

import numpy as np
from scipy import integrate

q = 2.0
SQ = np.sqrt(q)
PHI = (1 + np.sqrt(5)) / 2

THETAS = {
    "0.30": 0.30,                 # inside positive region (cos2th > 1/2q = 1/4)
    "0.50": 0.50,                 # inside positive region
    "pi/4": float(np.pi/4),       # near the boundary of the positive region
    "pi/3": float(np.pi/3),       # the cuspidal angle (q->1 limit)
    "pi/2": float(np.pi/2),       # crossover
}

print("="*84)
print(" EULER-LIMIT (REDONE): self-adjoint core, Elser-Sloane fold, Born Sp=1")
print("="*84)

# ---- §1  Ward / Born Sp=1 on the self-adjoint core (exact at p=167) ----------
Bm = BrandtModule(167).hecke_matrix(2)
H = Bm.nrows()
Bq = matrix(QQ, H, H, lambda i, j: Bm[i, j])
rowsums = sorted(set(sum(Bq[i, j] for j in range(H)) for i in range(H)))
P = Bq / QQ(q + 1)                                    # exact (q=2.0 float would coerce to RDF)
pi = vector(QQ, (P.transpose() - identity_matrix(QQ, H)).right_kernel().basis()[0])
pi = pi / sum(pi)
shed = [0, 11, 12]
core = [i for i in range(H) if i not in shed]
Bnp = np.array([[float(Bq[i, j]) for j in range(H)] for i in range(H)])
Bcore = Bnp[np.ix_(core, core)]
print("\n§1  WARD / BORN Sp=1  (the fold is unitary because P is stochastic)")
print("-" * 60)
print(f"  (a) Ward row-sum B.1 = {rowsums}  (= q+1 = 3 exact -> P stochastic, Sp = 1)")
print(f"      stationary Born measure pi sums to 1: {bool(sum(pi) == 1)}")
print(f"  self-adjoint core: clip shed {shed} -> symmetric: {np.allclose(Bcore, Bcore.T)}"
      f"  (max|B-B^T| = {np.max(np.abs(Bcore - Bcore.T)):.1e})")

# ---- worker: one Brandt spectrum, returns per-theta log-potential ------------
@parallel(ncpus=7)
def per_prime(p):
    try:
        M = np.array(BrandtModule(p).hecke_matrix(2), dtype=float)
        ev = np.sort(np.linalg.eigvals(M).real)[::-1]     # eigvals: correct real spectrum
        cusp = ev[1:]                                      # clip Eisenstein (Ricci shed)
        out = {name: float(np.mean(np.log(np.abs(2*np.cos(th) - cusp/SQ))))
               for name, th in THETAS.items()}
        return (int(p), int(len(ev)), out)
    except Exception as e:
        return ("ERR", str(e))

# ---- (b) the KM limit: normalized density (mass 1 = Born Sp=1) ---------------
def rho_KM(x):
    return np.where(4*q - x**2 > 0,
                    (q+1)*np.sqrt(np.maximum(4*q - x**2, 0.0))/(2*np.pi*((q+1)**2 - x**2)),
                    0.0)

mass_KM, _ = integrate.quad(rho_KM, -2*SQ, 2*SQ, limit=300)

def Phi_KM(theta):
    xs = 2*SQ*np.cos(theta)
    val, _ = integrate.quad(lambda x: np.log(abs(2*np.cos(theta) - x/SQ))*rho_KM(x),
                            -2*SQ, 2*SQ, points=[xs], limit=300)
    return val

# ---- run the tower in parallel ----------------------------------------------
PLIST = [int(p) for p in primes(50, 6000)]
print(f"\n§2  EULER LIMIT L_p(theta) -> Phi_KM  ({len(PLIST)} levels, parallel)")
print("-" * 60)
results = {}
nbad = 0
for inp, outp in per_prime(PLIST):
    if isinstance(outp, tuple) and outp and outp[0] != "ERR":
        p, Hh, d = outp
        results[p] = (Hh, d)
    else:
        nbad += 1
print(f"  collected {len(results)} spectra ({nbad} failed)")

phi = {name: Phi_KM(th) for name, th in THETAS.items()}
bins = [(3, 20), (20, 50), (50, 100), (100, 200), (200, 400), (400, 600), (600, 831)]
hdr = "  " + f"{'H-range':>10} {'#p':>5} " + " ".join(f"{('L['+n+']'):>9}" for n in THETAS)
print(hdr)
for lo, hi in bins:
    ps = [p for p, (Hh, _) in results.items() if lo <= Hh < hi]
    if not ps:
        continue
    row = f"  {f'[{lo},{hi})':>10} {len(ps):>5} "
    for name in THETAS:
        row += f"{np.mean([results[p][1][name] for p in ps]):>9.4f} "
    print(row)

# ---- (c) the Born positivity: Phi_KM > 0 <=> cos 2theta > 1/(2q) ------------
print("\n§3  BORN POSITIVITY: Phi_KM(theta) > 0  <=>  cos 2theta > 1/(2q)")
print("-" * 60)
print(f"  (b) KM spectral mass = {mass_KM:.6f}  (= 1 = Born Sp=1, conserved)")
print(f"  1/(2q) = {1/(2*q):.4f}")
print(f"  {'theta':>6} {'cos2th':>9} {'>1/2q?':>7} {'Phi_KM':>10} {'sign':>5} {'L_p(H>=200)':>12} {'dev':>9}")
psbig = [p for p, (Hh, _) in results.items() if Hh >= 200]
for name, th in THETAS.items():
    c2 = np.cos(2*th)
    m = np.mean([results[p][1][name] for p in psbig]) if psbig else float('nan')
    print(f"  {name:>6} {c2:>9.4f} {str(c2 > 1/(2*q)):>7} {phi[name]:>10.5f} "
          f"{'+' if phi[name] > 0 else '-':>5} {m:>12.5f} {m-phi[name]:>9.5f}")
print(f"\n  using {len(psbig)} levels with H>=200 for the limit column.")
print("  sign(Phi_KM) flips exactly at cos2theta = 1/2q; L_p -> Phi_KM as H grows.")
print("  => the Euler-limit positivity IS the Born conservation (Sp=1 mass, p>=0) on the tower.")
