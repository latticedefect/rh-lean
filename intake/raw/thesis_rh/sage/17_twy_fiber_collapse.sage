"""
17_twy_fiber_collapse.sage
Tosatti-Weinkove-Yang fiber collapse on B_2(167)  (paper §6.2a).

TWY (arXiv:1302.6545, "Collapsing of the Chern-Ricci flow on elliptic surfaces",
Math. Ann. 362 (2015), 1223-1271; ref [24]) prove that the Chern-Ricci flow on an
elliptic surface M -> S over a base of genus >= 2 collapses the elliptic fibers
exponentially fast and converges to a metric pulled back from the base.

Discrete analogue computed here on B_2(167):
  base S            <-> X_0(167), genus = dim S_2(Gamma_0(167))
  fibers (collapse) <-> the core<->shed bridge edges of the pendant/CM surgery
  Chern-Ricci flow  <-> normalised Ollivier-Ricci flow  dw/dt = -kappa * w
The shed {0,11,12} is the pendant / Deuring-CM decomposition; it is an INPUT here
(derived in sage/11_ricci_surgery_pendant.sage and sage/08_cm_classification.sage).

Data only.  Copied into ch16 (2026-06-30) from the experiment scripts
experiments/sage/ch04_substrate/241_twy_exponential_decay.sage and
experiments/sage/ch14_number_theory/245_twy_elliptic_surface_bridge.sage,
cleaned to the data-only standard (editorial prose removed; the inaccurate
"eps ~ lambda_1" phrasing replaced by the measured ratio eps/lambda_1).
"""

from sage.all import *
import numpy as np
import json

p = 167
q = 2
res = {}

print("=" * 70)
print(f" TWY FIBER COLLAPSE ON B_2({p})  (ref [24]; paper §6.2a)")
print("=" * 70)


# -- (0) TWY applicability: genus(X_0(p)) >= 2 --------------------------------
from sage.modular.dims import dimension_cusp_forms
g = int(dimension_cusp_forms(Gamma0(p), 2))
print(f"\n(0) genus(X_0({p})) = dim S_2(Gamma_0({p})) = {g}   (>= 2 so TWY applies: {g >= 2})")
res['genus'] = g


# -- load Brandt matrix; shed = pendant/CM decomposition (input) --------------
B = BrandtModule(p).hecke_matrix(2)
n = B.nrows()
shed_vertices = {0, 11, 12}
core_vertices = set(range(n)) - shed_vertices


# -- (1) spectral gap --------------------------------------------------------
P = Matrix(RDF, B) / float(q + 1)
L = identity_matrix(RDF, n) - P
eigs_L = sorted(float(e.real()) for e in L.eigenvalues())
lambda1 = eigs_L[1] if abs(eigs_L[0]) < 1e-9 else eigs_L[0]
print(f"\n(1) spectral gap lambda_1 (I - B/(q+1)) = {lambda1:.6f}")
res['lambda1'] = lambda1


# -- (2) exact Ollivier-Ricci curvature (PPL LP over QQ) ---------------------
G = Graph(n)
for i in range(n):
    for j in range(i + 1, n):
        if B[i, j] > 0:
            G.add_edge(i, j)
edges = G.edges(labels=False)
dist = {s: G.shortest_path_lengths(s) for s in range(n)}
BQ = matrix(QQ, n, n, lambda i, j: B[i, j])

def kappa(u, v):
    du = sum(BQ[u, k] for k in range(n))
    dv = sum(BQ[v, k] for k in range(n))
    mu = [QQ(BQ[u, k]) / du for k in range(n)]
    mv = [QQ(BQ[v, k]) / dv for k in range(n)]
    lp = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    f = lp.new_variable(nonnegative=True)
    lp.set_objective(sum(dist[i].get(j, 2 * n) * f[i, j] for i in range(n) for j in range(n)))
    for i in range(n):
        lp.add_constraint(sum(f[i, j] for j in range(n)) == mu[i])
    for j in range(n):
        lp.add_constraint(sum(f[i, j] for i in range(n)) == mv[j])
    duv = dist[u].get(v, 2 * n)
    return QQ(1) - QQ(lp.solve()) / QQ(duv) if duv > 0 else QQ(0)

curv = {e: kappa(*e) for e in edges}

def classify(u, v):
    a = u in core_vertices
    b = v in core_vertices
    return "core-core" if a and b else ("shed-shed" if not a and not b else "core-shed")

core_shed = [e for e in edges if classify(*e) == "core-shed"]
print(f"\n(2) core<->shed bridges (the elliptic fibers): {core_shed}")
print(f"    bridge curvatures: {[str(curv[e]) for e in core_shed]}")
res['bridges'] = [list(e) for e in core_shed]


# -- (3) normalised Ollivier-Ricci flow; track bridge weights ----------------
weights = {e: 1.0 for e in edges}
tot0 = sum(weights.values())
dt = 0.05
nsteps = 400
ts, bridge_w, cc_w = [], [], []
for step in range(nsteps + 1):
    ts.append(step * dt)
    bridge_w.append(sum(weights[e] for e in core_shed))
    cc_w.append(sum(weights[e] for e in edges if classify(*e) == "core-core"))
    if step < nsteps:
        for e in edges:
            weights[e] *= (1 - dt * float(curv[e]))
        s = sum(weights.values())
        if s > 0:
            sc = tot0 / s
            for e in edges:
                weights[e] *= sc


# -- (4) exponential fit  w_bridge(t) ~ C exp(-eps t)  (past the transient) ---
fit0 = 40
ta = np.array(ts[fit0:])
wa = np.array(bridge_w[fit0:])
msk = wa > 1e-12
cf = np.polyfit(ta[msk], np.log(wa[msk]), 1)
eps = float(-cf[0])
resid = np.log(wa[msk]) - (cf[0] * ta[msk] + cf[1])
r2 = float(1 - np.sum(resid ** 2) / np.sum((np.log(wa[msk]) - np.mean(np.log(wa[msk]))) ** 2))
print(f"\n(4) bridge-weight exponential decay  w ~ C exp(-eps t)")
print(f"    eps = {eps:.6f}   R^2 = {r2:.6f}")
print(f"    lambda_1 = {lambda1:.6f}   eps/lambda_1 = {eps / lambda1:.3f}")
res['eps'] = eps
res['r2'] = r2
res['eps_over_lambda1'] = eps / lambda1


# -- (5) weight-evolution table ----------------------------------------------
print(f"\n(5) edge-weight evolution")
print(f"    {'t':>6s} {'bridge':>12s} {'core-core':>12s}")
for i in range(0, len(ts), 40):
    print(f"    {ts[i]:6.1f} {bridge_w[i]:12.6f} {cc_w[i]:12.6f}")


# -- (6) torsion and determinant (directed asymmetry; core/full bundle) ------
asym = max(abs(int(B[i, j] - B[j, i])) for i in range(n) for j in range(n))
det_full = int(matrix(ZZ, n, n, lambda i, j: B[i, j]).determinant())
core_list = sorted(core_vertices)
det_core = int(matrix(ZZ, [[B[i, j] for j in core_list] for i in core_list]).determinant())
print(f"\n(6) torsion ||B - B^T||_inf = {asym}   det(B) = {det_full}   det(core) = {det_core}")
res['torsion_inf'] = asym
res['det_full'] = det_full
res['det_core'] = det_core

with open("_out/17_twy_fiber_collapse.json", "w") as fh:
    json.dump(res, fh, indent=2, default=str)
print("\n  saved _out/17_twy_fiber_collapse.json")
