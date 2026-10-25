# 122c_exact_map_fixed_point_and_contraction.sage  (2026-09-05)
# The normalised Ollivier-Ricci flow on B_2(167) with curvature recomputed EVERY step (the exact one-step map Phi on the
# weight simplex), from the Brandt weights, until the relative change per step < 1e-9 or 3000 steps.  Then:
#   Lemma A test: is the curvature constant on the live edges at the fixed point?
#   Banach/contraction test: Jacobian of Phi at the fixed point in log-weight coordinates of the live edges (finite
#   differences, normalisation projected out), spectral radius rho.  rho < 1 <=> local contraction (linear stability).
# Rows saved incrementally.  Data only.
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
import numpy as np
log = RowLog(os.path.join(OUT, "122c_exact_map_fixed_point_and_contraction.jsonl"), echo=False)
B = BrandtModule(167).hecke_matrix(2); nn = B.nrows()
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = sorted(G.edges(labels=False)); ne = len(edges_list)
dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
def kappa(W, i, j):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W[i,k])/float(deg_i) for k in range(nn)]; mu_j = [float(W[j,k])/float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve(); return 1.0 - pr.get_objective_value()/dist[(i,j)]
dt = 0.05
def step(W):
    kap = {e: kappa(W, *e) for e in edges_list if W[e[0],e[1]] > 1e-15}
    W = copy(W)
    tb = sum(W[i,j] for (i,j) in edges_list)
    for (i,j), k in kap.items():
        fct = max(1e-10, 1.0 - dt*k); W[i,j] *= fct; W[j,i] *= fct
    ta = sum(W[i,j] for (i,j) in edges_list); s = tb/ta
    for i in range(nn):
        for j in range(nn): W[i,j] *= s
    return W, kap
W = Matrix(RDF, B); t0 = time.time()
for n in range(1, 3001):
    Wn, kap = step(W)
    mw = max(Wn[i,j] for (i,j) in edges_list)
    live = [e for e in edges_list if Wn[e[0],e[1]] > 1e-6*mw]
    rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in live)
    W = Wn
    if n % 100 == 0 or rel < 1e-9:
        kl = [kap[e] for e in live]
        log.add([n], dict(step=n, n_live=len(live), rel_change=rel, k_min=min(kl), k_max=max(kl), secs=round(time.time()-t0,1),
                          live=[["%d-%d" % e, round(kap[e],6), float(W[e[0],e[1]]/mw)] for e in live]))
        print("step %4d live %2d rel-change %.2e kappa[min,max] = [%.5f, %.5f]  (%.0fs)" % (n, len(live), rel, min(kl), max(kl), time.time()-t0), flush=True)
    if rel < 1e-9: break
mw = max(W[i,j] for (i,j) in edges_list); live = [e for e in edges_list if W[e[0],e[1]] > 1e-6*mw]
print("\nfixed point: live edges", len(live), "; components:", sorted([sorted(c) for c in Graph([list(range(nn)), [list(e) for e in live]]).connected_components()], key=len, reverse=True))
print("edge, kappa, w/max at the fixed point:")
for e in live: print("  %-8s %9.6f  %.6f" % (e, kap[e], W[e[0],e[1]]/mw))
kl = [kap[e] for e in live]; print("Lemma A: curvature spread on live edges = %.3e (min %.6f max %.6f)" % (max(kl)-min(kl), min(kl), max(kl)))
# Jacobian in log coordinates of live-edge weights (dead edges frozen at their tiny values), normalisation projected out
m = len(live); x0 = np.array([np.log(W[e[0],e[1]]) for e in live]); h = 1e-4
def Phi(x):
    Wx = copy(W)
    for e, xe in zip(live, x): Wx[e[0],e[1]] = float(np.exp(xe)); Wx[e[1],e[0]] = float(np.exp(xe))
    Wy, _ = step(Wx)
    y = np.array([np.log(Wy[e[0],e[1]]) for e in live]); return y - y.mean()
y0 = Phi(x0); J = np.zeros((m, m))
for c in range(m):
    xp = x0.copy(); xp[c] += h; xm = x0.copy(); xm[c] -= h
    J[:, c] = (Phi(xp) - Phi(xm))/(2*h)
P = np.eye(m) - np.ones((m, m))/m; Jp = P @ J @ P
ev = np.linalg.eigvals(Jp); ev_sorted = sorted(ev, key=lambda z: -abs(z))
print("\nJacobian of the one-step map at the fixed point (log-weights, mean projected out): m =", m)
print("  eigenvalues by modulus:", [complex(round(z.real,5), round(z.imag,5)) for z in ev_sorted[:8]])
rho = max(abs(z) for z in ev_sorted[1:]) if m > 1 else 0.0   # the projected-out mean direction gives one trivial 0
print("  spectral radius on the simplex directions: %.6f  -> %s" % (rho, "local contraction (rho < 1)" if rho < 1 else "NOT a contraction"))
res = dict(n_live=m, kappa_min=min(kl), kappa_max=max(kl), spread=max(kl)-min(kl), rho=rho, eig=[[float(z.real), float(z.imag)] for z in ev_sorted],
           fixed=[["%d-%d" % e, kap[e], float(W[e[0],e[1]]/mw)] for e in live])
json.dump(res, open(os.path.join(OUT, "122c_exact_map_fixed_point_and_contraction.json"), "w"), indent=1, default=str)
log.finish()
