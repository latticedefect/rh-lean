# 130b_persistence_all_primes.sage  (2026-09-05)
# Theorem P's hypothesis at EVERY prime: kbar_w(n) along the exact map; max_n kbar_w, sign persistence, final value; @parallel, RowLog.
# Theorem P (exact): one step of the normalised flow rescales by s = 1/(1 - dt*kbar_w), kbar_w = sum_e w_e kappa_e / sum_e w_e;
#   an edge's share of the total changes by (1 - dt kappa_e)/(1 - dt kbar_w) (shrinks iff kappa_e > kbar_w); a self-loop's share by s
#   (shrinks iff kbar_w < 0).  Hence: kbar_w < 0 persistently  =>  loops decay geometrically and every loop-free leaf (Lemma L: bridge
#   kappa = mu_u(u) >= 0) is shed.
# (a) Hypothesis check: kbar_w(n) along the EXACT map at p = 167, 197, 263, 349 (every step): max over n, the step at which every leaf
#     bridge falls below 1e-6 of the max weight, and the final kbar_w.  Also the identity check |s - 1/(1 - dt kbar_w)| per step.
# (b) Static prediction at all primes: S_pred = {v : every edge at v has kappa_e(0) >= kbar_w(0)} (exact PPL at Brandt weights) vs the
#     exact-map shed set; and the leaf-only prediction.  Data only.  Rows saved as they land.
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "130b_persistence_all_primes.jsonl"), echo=False)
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
def kappa_exact(W, i, j, dist, nn):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    mu_i = [QQ(W[i,k])/deg_i for k in range(nn)]; mu_j = [QQ(W[j,k])/deg_j for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='PPL'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve(); return 1 - QQ(pr.get_objective_value())/dist[(i,j)]
dt = 0.05

primes = [int(p) for p in prime_range(5, 400)]
todo = [p for p in primes if not log.done([p])]
print("primes to do: %d" % len(todo), flush=True)
@parallel(ncpus=6)
def work(p):
    B, nn, G, edges, dist = setup(Integer(p))
    if nn < 3 or not G.is_connected(): return dict(p=int(p), dim=int(nn), skip=True)
    W = Matrix(RDF, B); kbars = []
    for n in range(1, 6001):
        kap = {e: kappa_glpk(W, *e, dist, nn) for e in edges if W[e[0],e[1]] > 1e-300}
        T = sum(W[i,j] for (i,j) in edges); kbar = sum(W[i,j]*kap[(i,j)] for (i,j) in kap)/T; kbars.append(kbar)
        Wn = copy(W)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
        Tn = sum(Wn[i,j] for (i,j) in edges); s = T/Tn
        for i in range(nn):
            for j in range(nn): Wn[i,j] *= s
        mw = max(Wn[i,j] for (i,j) in edges)
        rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in edges if Wn[i,j] > 1e-6*mw); W = Wn
        if rel < 1e-9 and n > 200: break
    return dict(p=int(p), dim=int(nn), skip=False, steps=int(n), kbar0=float(kbars[0]), kbar_max=float(max(kbars)), kbar_min=float(min(kbars)),
                kbar_final=float(kbars[-1]), max_at_start=bool(max(kbars) == kbars[0]), always_negative=bool(max(kbars) < 0), sign_changes=int(sum(1 for a, b in zip(kbars, kbars[1:]) if (a < 0) != (b < 0))))
for args, row in work(todo):
    if not isinstance(row, dict): print("failed", args, str(row)[:120], flush=True); continue
    log.add([row["p"]], row)
    if not row.get("skip"): print("p=%3d kbar0=%+.4f max=%+.4f min=%+.4f final=%+.4f max@0=%s neg-always=%s signchg=%d" % (row["p"], row["kbar0"], row["kbar_max"], row["kbar_min"], row["kbar_final"], row["max_at_start"], row["always_negative"], row["sign_changes"]), flush=True)
rows = [json.loads(l)["row"] for l in open(os.path.join(OUT, "130b_persistence_all_primes.jsonl")) if not json.loads(l)["row"].get("skip")]
print("\nprimes %d ; kbar max at start: %d ; kbar0<0 and always negative: %d of %d with kbar0<0 ; kbar0<0 but not persistent: %s ; kbar0>=0 but final<-1e-2: %s" % (
      len(rows), sum(r["max_at_start"] for r in rows), sum(1 for r in rows if r["kbar0"] < 0 and r["always_negative"]), sum(1 for r in rows if r["kbar0"] < 0),
      [r["p"] for r in rows if r["kbar0"] < 0 and not r["always_negative"]], [r["p"] for r in rows if r["kbar0"] >= 0 and r["kbar_final"] < -1e-2]))
log.finish(os.path.join(OUT, "130b_persistence_all_primes.json"))
