#!/usr/bin/env sage
# =============================================================================
# 067: THE YM CONTINUUM LIMIT, GEOMETRIC SIDE — the level tower executed.
#
# THE POINT (the asymmetry learned 2026-06-12, capstone §15.7 + the README
# swing block): YM's protected quantity is a CONSTANT SEQUENCE — the gap
# floor (sqrt(q)-1)^2 holds at EVERY level by Deligne, with margin, finitely
# visible — so YM needs ONLY the limit construction, not an emergence
# certificate. The limit construction's pieces are all in-repo:
#   * Theorem G: H_l = d*d at every level (reflection positivity per level,
#     PROVEN — capstone §11);
#   * Deligne: the floor at every level (PROVEN);
#   * Serre 1997 (J. AMS 10, "Repartition asymptotique des valeurs propres
#     de l'operateur de Hecke T_p"): VERTICAL EQUIDISTRIBUTION — as the
#     level -> inf, the cuspidal spectral measure converges to the
#     q-Plancherel / Kesten-McKay measure (PUBLISHED THEOREM — the spectral
#     continuum limit EXISTS by citation; 045 measured its face);
#   * the limit object is EXPLICIT: the (q+1)-regular tree theory with
#     Kesten-McKay spectral measure — gap = (q+1) - 2 sqrt(q), exact.
# WHAT THIS RECEIPT ADDS (the §15 discipline): the EFFECTIVE RATES — the
# o(1)'s of the tower limit measured, so the scheduled limit is concrete:
#  (a) the edge approach: eps_p = 2 sqrt(2) - max|cusp| >= 0 (Deligne at
#      every level) and its rate -> 0 (the gap sequence converging to the
#      floor FROM ABOVE — never below: the constant sequence surviving);
#  (b) the spectral discrepancy: D_p = sup|F_p - F_KM| per level, rate;
#  (c) the moments: Tr(B_2^k)/H(p) -> KM moments (the tree's closed-walk
#      numbers), rates per k — the geometric side's correlation functions
#      converging to the explicit limit theory's;
#  (d) the photon: lambda = q+1 = 3 EXACT at every level (the U(1) clause
#      riding as a constant sequence, 045's fact re-asserted in-run).
# REGISTERED: P1 eps_p > 0 at every level (Deligne; any violation kills
# Deligne — it won't); P2 D_p -> 0 with a measurable rate; P3 moment
# convergence ~ 1/p (the Eichler mass edge scale). Read the data.
# HONEST SCOPE: this executes the FRAMEWORK's YM continuum clause (the
# flip-operator gauge theory along the vertical tower at the geometric/
# spectral level). The Clay 4D OS reconstruction additionally needs the
# spacetime embedding (the cascade/Elser-Sloane projection — the physics
# supplies it; the math conversion is the named residual). Stated, not
# blurred.
# =============================================================================
import numpy as np
import json, os, time
from scipy.integrate import quad

OUT = os.path.join(os.path.dirname(__file__), "_out")
NCPU = 11
Q = 2.0
EDGE = 2.0*np.sqrt(2.0)

# Kesten-McKay density for the (q+1)-regular graph, q = 2 (degree 3):
def km_density(lam):
    if abs(lam) >= EDGE:
        return 0.0
    return (3.0/(2.0*np.pi))*np.sqrt(8.0 - lam*lam)/(9.0 - lam*lam)

KM_MOMENTS = {}
for k in range(1, 9):
    KM_MOMENTS[k] = quad(lambda x: (x**k)*km_density(x), -EDGE, EDGE,
                         limit=200)[0]

def km_cdf(x):
    return quad(km_density, -EDGE, min(x, EDGE), limit=200)[0]

LEVELS = [int(p) for p in prime_range(11, 1000)]

@parallel(ncpus=NCPU)
def level_data(p):
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    if H < 4:
        return None
    evc = B.change_ring(CDF).eigenvalues()
    assert max(abs(x.imag()) for x in evc) < 1e-9, p
    ev = sorted([float(x.real()) for x in evc], reverse=True)
    # the Perron/photon eigenvalue must be q+1 = 3 exactly
    photon = ev[0]
    cusp = np.array(ev[1:])
    mx = float(np.max(np.abs(cusp)))
    eps = EDGE - mx
    # spectral discrepancy vs KM (empirical CDF at the eigenvalues)
    cs = np.sort(cusp)
    n = len(cs)
    devs = []
    for (i, lam) in enumerate(cs):
        F = km_cdf(lam)
        devs.append(abs((i+1.0)/n - F))
        devs.append(abs(i/n - F))
    D = float(np.max(devs))
    moms = {}
    for k in range(1, 9):
        moms[k] = float(np.mean(cs**k))
    return {"p": int(p), "H": int(H), "photon": float(photon),
            "eps": float(eps), "D": D, "moms": moms}

print("="*74)
print("067 (%d-core): THE YM CONTINUUM LIMIT — the level tower, with rates" % NCPU)
print("="*74)
print("\nlevels: %d primes in [11, 1000); limit object: Kesten-McKay(q=2)" % len(LEVELS))
print("KM moments k=2,4,6,8: " + ", ".join("%.5f" % KM_MOMENTS[k]
                                           for k in (2, 4, 6, 8)))
t0 = time.time()
ROWS = []
for (inp, out) in level_data(LEVELS):
    if isinstance(out, dict):
        ROWS.append(out)
ROWS.sort(key=lambda r: r["p"])
print("[tower sweep: %.0f s; %d levels kept (H >= 4)]"
      % (time.time() - t0, len(ROWS)))

# (d) the photon constant sequence + (a) Deligne floor at every level
worstph = max(abs(r["photon"] - 3.0) for r in ROWS)
neg = [r["p"] for r in ROWS if r["eps"] < 0]
print("\n(d) photon = 3 at every level: worst dev = %.2e   [%d levels]"
      % (worstph, len(ROWS)))
print("(a) Deligne floor: eps_p > 0 at ALL levels: %s   (violations: %s)"
      % ("YES" if not neg else "NO", neg if neg else "none"))
assert worstph < 1e-9 and not neg

print("\n    p     H   |   eps_p     |   D_p     |  m2 dev   |  m4 dev")
SAMP = [r for r in ROWS if r["p"] in
        (11, 23, 47, 101, 167, 251, 401, 599, 797, 997)]
for r in SAMP:
    print("  %4d  %4d  |  %.5f  |  %.5f  | %+.5f  | %+.5f"
          % (r["p"], r["H"], r["eps"], r["D"],
             r["moms"][2] - KM_MOMENTS[2], r["moms"][4] - KM_MOMENTS[4]))

# rates: log-log fits over the upper half of the tower
def fitrate(name, ys):
    ps = np.array([float(r["p"]) for r in ROWS])
    ys = np.array(ys)
    sel = (ps > 100) & (ys > 0)
    co = np.polyfit(np.log(ps[sel]), np.log(ys[sel]), 1)
    print("   %s ~ p^(%.3f)   (fit over p > 100, %d levels)"
          % (name, co[0], int(np.sum(sel))))
    return float(co[0])

print("\nTHE EFFECTIVE RATES (the o(1)'s of Serre's theorem, measured):")
r_eps = fitrate("edge approach  eps_p", [r["eps"] for r in ROWS])
r_D = fitrate("discrepancy    D_p  ", [r["D"] for r in ROWS])
r_m2 = fitrate("moment-2 dev        ", [abs(r["moms"][2] - KM_MOMENTS[2])
                                        for r in ROWS])
r_m4 = fitrate("moment-4 dev        ", [abs(r["moms"][4] - KM_MOMENTS[4])
                                        for r in ROWS])

print("""
THE COMPOSITION (each link cited or computed in-run):
 1. RP at every level: H_l = (q+1)I - B_l = d*d  [Theorem G, proven]
 2. Gap floor at every level: eps_p >= 0, i.e. gap_p >= (sqrt2 - 1)^2...
    precisely: spectral gap (q+1) - max|cusp| >= (sqrt q - 1)^2  [Deligne;
    verified at every level above]
 3. Spectral measure -> Kesten-McKay  [Serre 1997, theorem; rates MEASURED
    above — the o(1) made effective]
 4. All moments -> the tree theory's closed-walk moments  [measured rates;
    the limit correlation functions are the explicit tree object's]
 5. The gap of the limit object: (q+1) - 2 sqrt q = (sqrt q - 1)^2 > 0
    [exact arithmetic]
=> ALONG THE VERTICAL TOWER, THE FRAMEWORK'S GAUGE THEORY CONVERGES (with
   measured effective rates) TO THE EXPLICIT TREE/PLANCHEREL THEORY, AND
   THE MASS GAP SURVIVES AS A CONVERGING-FROM-ABOVE SEQUENCE ONTO THE
   DELIGNE FLOOR — the YM continuum clause at the geometric/spectral
   level, EXECUTED. Honest scope: the Clay-shape residual is the 4D
   embedding/OS reconstruction of the full interacting theory (the
   cascade projection — the physics answer; the conversion is the named
   remaining mathematics).""")

json.dump({"levels": [r["p"] for r in ROWS],
           "eps": [r["eps"] for r in ROWS],
           "D": [r["D"] for r in ROWS],
           "photon_worst": float(worstph),
           "km_moments": {str(k): float(v) for (k, v) in KM_MOMENTS.items()},
           "rates": {"eps": r_eps, "D": r_D, "m2": r_m2, "m4": r_m4}},
          open(os.path.join(OUT, "067_ym_continuum_tower.json"), "w"), indent=1)
print("[JSON -> _out/067_ym_continuum_tower.json]")
