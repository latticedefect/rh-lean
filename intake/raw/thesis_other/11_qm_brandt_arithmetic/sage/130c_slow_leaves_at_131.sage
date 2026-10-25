# 130c_slow_leaves_at_131.sage  (2026-09-05)
# Theorem P's prediction at p = 131 (and 71): kbar_w stays negative (receipt 130b: 131 ends at -0.0086 with the flow still moving), so
# every loop-free leaf must be shed eventually, at a rate ~ |kbar_w|.  Exact map to 200000 steps at 131 (leaves {0,6,11}) and 71
# (leaves {0,6}), recording every 2000 steps: kbar_w, the three/two bridge shares of the max weight, min/max curvature on live edges.
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "130c_slow_leaves_at_131.jsonl"), echo=False)
def setup(p):
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows(); G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    edges = sorted(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
    return B, nn, G, edges, dist
def kappa_glpk(W, i, j, dist, nn):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    if deg_i < 1e-300 or deg_j < 1e-300: return 0.0
    mu_i = [float(W[i,k])/float(deg_i) for k in range(nn)]; mu_j = [float(W[j,k])/float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve(); return 1.0 - pr.get_objective_value()/dist[(i,j)]
dt = 0.05
@parallel(ncpus=2)
def run(p):
    p = int(p); B, nn, G, edges, dist = setup(Integer(p))
    nbrs = {v: sorted(set(k for k in range(nn) if k != v and (B[v,k] > 0 or B[k,v] > 0))) for v in range(nn)}
    leaves = [v for v in range(nn) if len(nbrs[v]) == 1]; bridges = [(min(v, nbrs[v][0]), max(v, nbrs[v][0])) for v in leaves]
    W = Matrix(RDF, B); t0 = time.time(); out = []
    for n in range(1, 200001):
        kap = {e: kappa_glpk(W, *e, dist, nn) for e in edges if W[e[0],e[1]] > 1e-300}
        T = sum(W[i,j] for (i,j) in edges); kbar = sum(W[i,j]*kap[(i,j)] for (i,j) in kap)/T
        Wn = copy(W)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
        Tn = sum(Wn[i,j] for (i,j) in edges); s = T/Tn
        for i in range(nn):
            for j in range(nn): Wn[i,j] *= s
        W = Wn
        if n % 2000 == 0:
            mw = max(W[i,j] for (i,j) in edges); live = [e for e in edges if W[e[0],e[1]] > 1e-6*mw]; kl = [kap[e] for e in live if e in kap]
            row = dict(p=p, step=n, kbar=float(kbar), bridges={"%d-%d" % b: float(W[b[0],b[1]]/mw) for b in bridges}, kmin=float(min(kl)), kmax=float(max(kl)), n_live=len(live), secs=round(time.time()-t0, 1))
            out.append(row)
            if all(W[a,b] < 1e-6*mw for (a,b) in bridges): row["all_bridges_dead"] = True; break
    return dict(p=p, leaves=leaves, rows=out)
for args, res in run([131, 71]):
    if not isinstance(res, dict): print("failed", args, str(res)[:200]); continue
    log.add([res["p"]], res)
    print("p = %d leaves %s" % (res["p"], res["leaves"]))
    for r in res["rows"][::5] + res["rows"][-1:]:
        print("  step %6d kbar %+.5f bridges %s  kappa[live] [%+.4f, %+.4f] live %d (%.0fs)" % (r["step"], r["kbar"], {k: "%.2e" % v for k, v in r["bridges"].items()}, r["kmin"], r["kmax"], r["n_live"], r["secs"]))
    print("  all bridges dead:", res["rows"][-1].get("all_bridges_dead", False))
log.finish(os.path.join(OUT, "130c_slow_leaves_at_131.json"))
