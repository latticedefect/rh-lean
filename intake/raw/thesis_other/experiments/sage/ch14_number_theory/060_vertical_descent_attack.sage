#!/usr/bin/env sage
# =============================================================================
# 060: THE VERTICAL DESCENT ATTACK — does the archimedean kernel EMERGE as
# the renormalized limit of the level tower?
#
# THE ATTACK (committed, the framework's unique route): the ground axiom says
# the continuum is the PROJECTION of the discrete substrate — there is no
# independent archimedean venue. Graph-RH is PROVEN at every level. Classical
# RH = the faithful vertical limit of the proven tower (the 045 sieve made
# into the proof). THE ONE LEMMA: the archimedean explicit-formula kernel
#     K_inf(r) = Re psi(1/4 + i r/2) - log pi
# must BE the renormalized limit of the finite-level spectral kernels.
#
# FIRST LIVE TEST (this receipt): each level p contributes its 14(p)-ish
# cuspidal Satake angles theta_j (channel q = 2); the level's "zero set" in
# the spectral variable is t_j = theta_j / log q (the u = q^{-s} dictionary).
# The tower's CUMULATIVE spectral density, suitably weighted and centered,
# should reproduce K_inf(r)'s SHAPE (the smooth Plancherel growth) if the
# descent is faithful. We test the natural weightings:
#     w_p in {1, 1/p, 12/(p-1) (mass), 1/genus}
# against K_inf on a fixed r-window, fitting only an affine (a, b) per
# weighting (centering + scale are renormalization's two constants — the
# SHAPE is the test). REGISTERED READING: a weighting that tracks K_inf's
# shape at the few-percent level = the faithfulness lemma's explicit
# candidate found (the attack proceeds to its derivation); all weightings
# failing shape = honest negative, the descent needs the cascade's own
# renormalization (24->32 data), recorded.
# =============================================================================
import numpy as np
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
print("="*74)
print("060: THE VERTICAL DESCENT ATTACK — arch kernel from the level tower")
print("="*74)

from mpmath import mp, psi as mppsi, mpc
mp.dps = 25
LOGQ = float(np.log(2.0))

# ---------------- the target: the archimedean kernel ------------------------
RGRID = np.linspace(0.5, 30.0, 120)
K_inf = np.array([float(mppsi(0, mpc(0.25, r/2)).real) - float(np.log(np.pi))
                  for r in RGRID])

# ---------------- the tower: Satake angles per level ------------------------
print("\nbuilding the level tower (channel q = 2, levels p = 11..600,")
print("p prime, p = 3 mod 4 — the 045 sieve convention)...")
LEVELS = [p for p in prime_range(11, 600) if p % 4 == 3]
tower = []
for p in LEVELS:
    try:
        M = BrandtModule(p).hecke_matrix(2)
        A = np.array([[float(M[i, j]) for j in range(M.ncols())]
                      for i in range(M.nrows())])
        ev = np.sort(np.linalg.eigvals(A).real)
        iph = int(np.argmin(np.abs(ev - 3)))
        cusp = np.delete(ev, iph)
        cusp = np.clip(cusp/(2*np.sqrt(2)), -1, 1)
        theta = np.arccos(cusp)                 # Satake angles in [0, pi]
        t = theta/LOGQ                          # spectral ordinates
        tower.append((p, t))
    except Exception as e:
        pass
print("   %d levels, %d total angles" % (len(tower),
      sum(len(t) for _, t in tower)))

# ---------------- cumulative densities under candidate weightings ----------
def density(weight_fn, bw=0.9):
    """weighted kernel-density of the tower's spectral ordinates on RGRID
    (Gaussian smoothing, symmetrized t -> -t as the angles are even)."""
    d = np.zeros_like(RGRID)
    wtot = 0.0
    for (p, t) in tower:
        w = weight_fn(p, len(t))
        wtot += w*len(t)*2
        for s in (+1, -1):
            for tj in t:
                d += w*np.exp(-0.5*((RGRID - s*tj)/bw)**2)
    return d/(np.sqrt(2*np.pi)*bw)

WEIGHTS = [("flat w=1",        lambda p, n: 1.0),
           ("w = 1/p",         lambda p, n: 1.0/p),
           ("mass 12/(p-1)",   lambda p, n: 12.0/(p-1)),
           ("w = 1/genus",     lambda p, n: 1.0/n)]

print("\nshape test vs K_inf(r) = Re psi(1/4+ir/2) - log pi  (affine fit per")
print("weighting — centering+scale are the renormalization constants; the")
print("residual SHAPE is the verdict):")
print("   weighting      | scale a    | offset b   | shape rms / range | verdict")
results = {}
best = None
for (name, wfn) in WEIGHTS:
    d = density(wfn)
    A = np.vstack([d, np.ones_like(d)]).T
    sol, _, _, _ = np.linalg.lstsq(A, K_inf, rcond=None)
    fit = A @ sol
    res = K_inf - fit
    shape = float(np.sqrt(np.mean(res**2))/(K_inf.max() - K_inf.min()))
    results[name] = {"a": float(sol[0]), "b": float(sol[1]), "shape": shape}
    verdict = "TRACKS" if shape < 0.05 else ("partial" if shape < 0.15 else "fails")
    print("   %-14s | %+0.4f   | %+0.4f   | %7.4f           | %s"
          % (name, sol[0], sol[1], shape, verdict))
    if best is None or shape < best[1]:
        best = (name, shape, d, fit)

# the best weighting's pointwise comparison
name, shape, d, fit = best
print("\nbest weighting: %s (shape %.4f). Pointwise (r, K_inf, fit):" % (name, shape))
for k in range(0, len(RGRID), 20):
    print("   r = %5.1f :  K_inf = %+0.4f   tower fit = %+0.4f   (dev %+0.4f)"
          % (RGRID[k], K_inf[k], fit[k], fit[k]-K_inf[k]))

print("""
REGISTERED READING: a sub-5%% shape residual = the faithfulness lemma's
explicit weighting FOUND (the vertical descent has its object; next step
is deriving that weighting from the tower's own measure — the Eichler
mass / vertical-Sato-Tate normalization — and then the positivity
descent). 5-15%% = partial tracking (the smooth Plancherel part emerges
but the renormalization needs the cascade's own scheme). >15%% across
all weightings = honest negative for the naive density form; the
descent's object is not the bare angle density (try: the EXPLICIT-
FORMULA per-level terms instead of the spectral density — the next
receipt).""")
json.dump(results, open(os.path.join(OUT, "060_vertical_descent.json"), "w"),
          default=float, indent=1)
print("[JSON -> _out/060_vertical_descent.json]")
