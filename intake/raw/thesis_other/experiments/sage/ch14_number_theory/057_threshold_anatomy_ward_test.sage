#!/usr/bin/env sage
# =============================================================================
# 057: THE THRESHOLD ANATOMY + THE GRAPH WARD TEST — the left-field
# formulation's spine, computed instead of asserted.
#
# REGISTERED BEFORE THE RUN:
# (A) THE DIMENSIONAL CLAIM (the formulation's load-bearing assertion,
#     so far taken from textbook memory): binding thresholds.
#       1D line (q = 1):  V_c = 0  (any attractive defect binds; shallow
#                         binding energy ~ V^2 — recurrent walk)
#       (q+1)-regular tree, q >= 2:  V_c > 0  (transient walk).
#     ch4 SS4.6.3 claims V_c = 1/sqrt(q). CANDIDATES measured against:
#     1/sqrt(q) vs (q-1)/sqrt(q). If ch4's constant is wrong, that is a
#     finding (chapter correction), not a failure.
# (B) THE SAME ON B_2(167): defect H = B + V|v0><v0| — the photon
#     eigenvalue TRAJECTORY under a CHARGED defect (row sums change =>
#     the photon line moves: carrying charge couples you to everything),
#     and the emergence of a localized state off the band.
# (C) THE GRAPH WARD TEST (identity- vs inequality-protection, measured):
#     gauge perturbations = ZERO-ROW-SUM Delta (walk-number conserving).
#     PREDICTION: (B + eps*Delta) keeps the photon eigenvalue EXACTLY 3
#     at every strength (the right-eigenvector 1 survives: a Ward
#     identity, not a gap), while the cuspidal band breaks GENERICALLY
#     (eigenvalues leave the Ramanujan disc, go complex — graph-RH is
#     arithmetic-special, inequality-protected, NOT generic).
# (D) Rails: the fold path lambda(s) = q^s + q^{1-s} endpoints
#     (photon q+1 at s = 0,1; gluon ceiling 2 sqrt q at s = 1/2) and the
#     fold-cost ladder (sqrt q - 1)^2 at q = 2,3,5,7 (matches 050 Part 0).
# =============================================================================
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh
import json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
print("="*74)
print("057: THRESHOLD ANATOMY + GRAPH WARD TEST")
print("="*74)

# ---------------- (A) binding thresholds: line vs trees ----------------------
def tree_adj(q, depth):
    """(q+1)-regular tree truncated at `depth` (root deg q+1, inner deg q+1)."""
    nodes = [()]
    children = {(): [ (i,) for i in range(q+1) ]}
    frontier = children[()]
    nodes += frontier
    for d in range(1, depth):
        new = []
        for v in frontier:
            ch = [v + (i,) for i in range(q)]
            children[v] = ch
            new += ch
        nodes += new
        frontier = new
    idx = {v: k for k, v in enumerate(nodes)}
    N = len(nodes)
    A = lil_matrix((N, N))
    for v, ch in children.items():
        for c in ch:
            A[idx[v], idx[c]] = 1.0
            A[idx[c], idx[v]] = 1.0
    return A.tocsr(), N

def chain_adj(N):
    A = lil_matrix((N, N))
    for i in range(N-1):
        A[i, i+1] = 1.0; A[i+1, i] = 1.0
    return A.tocsr(), N

def root_mass(vec, A, root=0):
    """weight on root + its neighbours (the localization core)."""
    nb = A[root].indices
    w = vec[root]**2 + np.sum(vec[nb]**2)
    return float(w/np.sum(vec**2))

def threshold_scan(buildA, sizes, q, Vs, center=False):
    """for each V: top eigenvalue and root-mass at two sizes; bound state =
    root-mass size-STABLE and E above the band edge 2 sqrt(q)."""
    band = 2*np.sqrt(q)
    rows = []
    for V in Vs:
        ee = []; rm = []
        for s in sizes:
            A, N = buildA(s)
            site = N//2 if center else 0
            A = A.tolil(); A[site, site] = A[site, site] + V; A = A.tocsr()
            val, vec = eigsh(A, k=1, which='LA')
            ee.append(float(val[0])); rm.append(root_mass(vec[:, 0], A, root=site))
        bound = (rm[-1] > 0.05) and (abs(rm[-1]-rm[0]) < 0.3*rm[-1]) \
                and (ee[-1] > band + 1e-4)
        rows.append((V, ee[-1]-band, rm[0], rm[-1], bound))
    return rows, band

print("\n(A) binding thresholds (defect +V on one site; bound = localized")
print("    AND above band; root-mass compared across two sizes):")
CASES = [("1D line (q=1)", 1, lambda s: chain_adj(s), [2001, 4001],
          [0.02, 0.05, 0.1, 0.2, 0.4, 0.7, 1.0]),
         ("tree q=2", 2, lambda s: tree_adj(2, s), [9, 11],
          [0.1, 0.3, 0.5, 0.6, 0.707, 0.8, 1.0, 1.5]),
         ("tree q=3", 3, lambda s: tree_adj(3, s), [7, 9],
          [0.1, 0.3, 0.577, 0.8, 1.0, 1.155, 1.5, 2.0]),
         ("tree q=5", 5, lambda s: tree_adj(5, s), [5, 6],
          [0.2, 0.447, 0.8, 1.2, 1.5, 1.789, 2.2, 2.6])]
VC = {}
for (name, q, build, sizes, Vs) in CASES:
    rows, band = threshold_scan(build, sizes, q, Vs, center=(q == 1))
    first = next((V for (V, dE, r0, r1, b) in rows if b), None)
    last_un = max((V for (V, dE, r0, r1, b) in rows if not b), default=0.0)
    VC[name] = (last_un, first)
    line = "   %-14s band=%.3f  V_c in (%.3f, %s]   " % \
           (name, band, last_un, "%.3f" % first if first else "none<=max")
    line += " ".join("V=%.3f:%s" % (V, "B" if b else ".")
                     for (V, dE, r0, r1, b) in rows)
    print(line)
print("   candidates: ch4's 1/sqrt(q) = %.3f / %.3f / %.3f (q=2/3/5);"
      % (1/np.sqrt(2), 1/np.sqrt(3), 1/np.sqrt(5)))
print("   Green's-function derivation V_c = (q-1)/sqrt(q) = %.3f / %.3f / %.3f"
      % (1/np.sqrt(2), 2/np.sqrt(3), 4/np.sqrt(5)))
print("   (branch self-energy s = 1/sqrt(q) at band edge; G_root =")
print("    sqrt(q)/(q-1); V_c = 1/G. NOTE: at q = 2 and ONLY q = 2 the two")
print("    formulas coincide — (q-1) = 1 iff q = 2. And V_c(q->1) = 0: the")
print("    line/archimedean place has NO threshold.")

# ---------------- (B) the charged defect on B_2(167) -------------------------
print("\n(B) B_2(167) + V|v0><v0| (CHARGED defect — row sums change):")
B167 = BrandtModule(167).hecke_matrix(2)
M = np.array([[float(B167[i, j]) for j in range(15)] for i in range(15)])
band2 = 2*np.sqrt(2)
for V in [0.0, 0.2, 0.5, 1/np.sqrt(2), 1.0, 2.0]:
    H = M.copy(); H[0, 0] += V
    ev = np.linalg.eigvals(H)
    ev_r = np.sort(ev.real)
    top, second = ev_r[-1], ev_r[-2]
    print("   V=%.3f: top = %.5f (photon@3 moved %+0.4f)  2nd = %.5f "
          "(band edge %.4f)" % (V, top, top-3, second, band2))
print("   -> carrying charge moves the photon line: no protection without")
print("      the symmetry. (finite 15-vertex graph: thresholds smeared.)")

# ---------------- (C) THE GRAPH WARD TEST ------------------------------------
print("\n(C) WARD TEST: gauge (zero-row-sum) perturbations, 40 trials x 4")
print("    strengths. Prediction: photon EXACTLY 3 always; Ramanujan band")
print("    breaks generically (inequality is arithmetic, identity is law):")
rng = np.random.default_rng(int(167))
res = {}
for eps in [0.1, 0.5, 1.0, 2.0]:
    worst_ph = 0.0; n_off = 0; max_im = 0.0; n_trial = 40
    for t in range(n_trial):
        R = rng.standard_normal((15, 15))
        D = R - R.mean(axis=1, keepdims=True)      # rows sum to zero
        ev = np.linalg.eigvals(M + eps*D)
        iph = np.argmin(np.abs(ev - 3.0))
        worst_ph = max(worst_ph, abs(ev[iph] - 3.0))
        rest = np.delete(ev, iph)
        n_off += int(np.any(np.abs(rest) > band2 + 1e-9) or
                     np.any(np.abs(rest.imag) > 1e-9))
        max_im = max(max_im, float(np.max(np.abs(rest.imag))))
    res[eps] = (worst_ph, n_off, n_trial, max_im)
    print("   eps=%.1f: photon |dev| worst = %.2e ; band broken in %d/%d "
          "trials (max |Im| = %.3f)" % (eps, worst_ph, n_off, n_trial, max_im))
    assert worst_ph < 1e-9
print("   -> PHOTON: exact at every strength (Ward identity — the conserved")
print("      walk number). BAND: broken generically — Deligne/graph-RH is")
print("      an ARITHMETIC theorem, not a stability property. Identity-")
print("      protection vs inequality-protection, measured.")

# ---------------- (D) rails ---------------------------------------------------
print("\n(D) fold rails:")
for q in [2, 3, 5, 7]:
    lam0 = q**0 + q**1; lamh = 2*np.sqrt(q)
    cost = lam0 - lamh
    print("   q=%d: lambda(0)=lambda(1)=%d (photon), lambda(1/2)=%.4f "
          "(gluon ceiling), fold cost = %.4f = (sqrt q - 1)^2 = %.4f"
          % (q, lam0, lamh, cost, (np.sqrt(q)-1)**2))
    assert abs(cost - (np.sqrt(q)-1)**2) < 1e-12

json.dump({"thresholds": {k: [float(v) if v else None for v in vv]
                          for k, vv in VC.items()},
           "ward": {str(k): [float(v[0]), int(v[1]), int(v[2]), float(v[3])]
                    for k, v in res.items()}},
          open(os.path.join(OUT, "057_threshold_ward.json"), "w"), indent=1)
print("\n[JSON -> _out/057_threshold_ward.json]")
