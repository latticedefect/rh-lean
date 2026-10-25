# 122e_recompute_interval_at_197.sage  (2026-09-05)
# Which curvature-recompute interval reproduces the exact map's surgery at 197?  Intervals 1 (exact), 2, 5, 10, 25, 50.
# Exact answer (122d): core {0..15}, shed {16}, kappa* = -0.314247.  The 50-step run (94/121b) gave shed {0,16}.  Data only.
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "122e_recompute_interval_at_197.jsonl"), echo=False)
p = 197; B = BrandtModule(p).hecke_matrix(2); nn = B.nrows(); G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges = sorted(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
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
@parallel(ncpus=6)
def run(interval):
    t0 = time.time(); W = Matrix(RDF, B); kap = {e: kappa(W, *e) for e in edges}
    for n in range(1, 4001):
        if n % interval == 0 or n == 1: kap = {e: kappa(W, *e) for e in edges if W[e[0],e[1]] > 1e-15}
        tb = sum(W[i,j] for (i,j) in edges)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); W[i,j] *= fct; W[j,i] *= fct
        ta = sum(W[i,j] for (i,j) in edges); s = tb/ta
        for i in range(nn):
            for j in range(nn): W[i,j] *= s
    mw = max(W[i,j] for (i,j) in edges); live = [e for e in edges if W[e[0],e[1]] > 1e-6*mw]
    comps = sorted([sorted(c) for c in Graph([list(range(nn)), [list(e) for e in live]]).connected_components()], key=len, reverse=True)
    kap = {e: kappa(W, *e) for e in live}; kl = [kap[e] for e in live]
    return dict(interval=int(interval), comps=comps, core=len(comps[0]), shed=[v for c in comps[1:] for v in c], kappa_min=min(kl), kappa_max=max(kl), secs=round(time.time()-t0, 1))
for args, row in run([1, 2, 5, 10, 25, 50]):
    if not isinstance(row, dict): print("failed", args, row); continue
    log.add([row["interval"]], row)
    print("interval %2d : core %2d shed %-10s kappa* [%.6f, %.6f]  (%.0fs)" % (row["interval"], row["core"], row["shed"], row["kappa_min"], row["kappa_max"], row["secs"]))
log.finish(os.path.join(OUT, "122e_recompute_interval_at_197.json"))
