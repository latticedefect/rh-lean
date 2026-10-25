# 106_dead_edge_decay_rates_vs_wall_forms.sage  (2026-09-05)
# The one testable shape from the DHN read: if the flow time t were the BKL radial variable, the corner edges would
# sharpen like DHN's walls, e^{-2 rho w_A(gamma)}.  Here: (a) the Ricci flow of receipt 96 / 236j (same function, same
# parameters), logging the raw weights w(e) of the four dead edges every 10 steps; per-edge log-linear decay rates fitted
# on the clean exponential window; their ratios.  (b) Hartnoll-Yang eq. 3 beta(tau) at the three corner cells' CM points
# tau = i, rho, (1 + i sqrt7)/2 (and at the D = -8 point (i sqrt2)), and DHN's D = 4 wall forms there:
# symmetry walls beta_2 - beta_1, beta_3 - beta_2 and the curvature wall 2 beta_1.  Data only; no fit is claimed.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
res = {}
from scipy.optimize import linprog
import numpy as np
Bm = BrandtModule(167); B = Bm.hecke_matrix(2)
def ollivier_curvature(W_mat, i, j, dist_cache):
    nn = W_mat.nrows(); d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0: return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn)); deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W_mat[i,k])/float(deg_i) for k in range(nn)]; mu_j = [float(W_mat[j,k])/float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): pr.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): pr.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        pr.solve(); return 1.0 - pr.get_objective_value()/d_ij
    except Exception: return 0.0
nn = 15
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = list(G.edges(labels=False))
dist_cache = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
W = Matrix(RDF, B)
kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list}
dead = [(0,1), (2,11), (7,8), (9,12)]
def canon(e): return e if e in kappas else (e[1], e[0])
traj = {e: [] for e in dead}; steps = []
for step in range(0, 1501):
    if step % 10 == 0:
        steps.append(step)
        for e in dead: traj[e].append(float(W[e[0], e[1]]))
    if step == 1500: break
    total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
    for (ii,jj), kap in kappas.items():
        factor = max(1e-10, 1.0 - 0.05*kap); W[ii,jj] *= factor; W[jj,ii] *= factor
    total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
    if total_after > 1e-15:
        s_ = total_before/total_after
        for ii in range(nn):
            for jj in range(nn): W[ii,jj] *= s_
    if (step+1) % 50 == 0:
        kappas = {(i,j): ollivier_curvature(W, i, j, dist_cache) for (i,j) in edges_list if W[i,j] > 1e-15}
print("(a) dead-edge weights along the flow (every 150 steps):")
print("  step  " + "  ".join("%14s" % str(e) for e in dead))
for k, st in enumerate(steps):
    if st % 150 == 0: print("  %5d " % st + "  ".join("%14.4e" % traj[e][k] for e in dead))
rates = {}
for e in dead:
    xs = [st for st, w in zip(steps, traj[e]) if 1e-12 < w < 1e-3]
    ys = [log(w) for st, w in zip(steps, traj[e]) if 1e-12 < w < 1e-3]
    if len(xs) >= 5:
        A = np.vstack([np.array(xs, dtype=float), np.ones(len(xs))]).T
        slope, icpt = np.linalg.lstsq(A, np.array(ys, dtype=float), rcond=None)[0]
        resid = np.array(ys) - (slope*np.array(xs, dtype=float) + icpt)
        rates[e] = (-slope, len(xs), float(np.sqrt((resid**2).mean())))
        print("  edge %s : decay rate per step = %.6f  (window %d points, rms log-resid %.2e)" % (e, -slope, len(xs), rates[e][2]))
    else:
        rates[e] = None; print("  edge %s : no clean exponential window (weights: first %.3e, last %.3e)" % (e, traj[e][0], traj[e][-1]))
valid = {e: r[0] for e, r in rates.items() if r}
if valid:
    r0 = valid[min(valid, key=valid.get)]
    print("  rate ratios (to the slowest):", {str(e): round(r/r0, 4) for e, r in valid.items()})
res["rates"] = {str(e): (r[0] if r else None) for e, r in rates.items()}; res["traj_every150"] = {str(e): [traj[e][k] for k, st in enumerate(steps) if st % 150 == 0] for e in dead}
# (b) HY eq. 3 and DHN wall forms at the corner cells
print("\n(b) Hartnoll-Yang eq. 3 (e^tau = 1) and DHN D=4 wall forms at the CM points of the corner cells:")
pts = {"cell 0  (i, D=-4)": (0, 1.0), "cell 11 (rho, D=-3)": (0.5, sqrt(3.0)/2), "cell 12 (D=-7)": (0.5, sqrt(7.0)/2), "cell 14 (D=-8)": (0.0, sqrt(2.0))}
for lab, (x, y) in pts.items():
    b1 = x/(sqrt(2.0)*y); b2 = (1-x)/(sqrt(2.0)*y); b3 = (x*(x-1)+y*y)/(sqrt(2.0)*y)
    print("  %-20s beta = (%.5f, %.5f, %.5f)  walls: b2-b1 = %.5f  b3-b2 = %.5f  2 b1 = %.5f" % (lab, b1, b2, b3, b2-b1, b3-b2, 2*b1))
    res[lab] = {"beta": [b1, b2, b3], "w_sym1": b2-b1, "w_sym2": b3-b2, "w_curv": 2*b1}
print("  (the corner cells sit ON walls: at i the curvature wall and one symmetry wall vanish, at rho both symmetry walls vanish)")
with open(os.path.join(OUT, "106_dead_edge_decay_rates_vs_wall_forms.json"), "w") as fh: json.dump(res, fh, indent=1, default=float)
