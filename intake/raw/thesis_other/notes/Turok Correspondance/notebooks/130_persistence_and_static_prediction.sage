# 130_persistence_and_static_prediction.sage  (2026-09-05)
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
log = RowLog(os.path.join(OUT, "130_persistence_and_static_prediction.jsonl"), echo=False)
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
# (a) persistence along the exact map at the four levels
print("(a) kbar_w along the exact map")
for p in (167, 197, 263, 349):
    p = int(p)
    if log.done(["traj", p]): r = log.rows[json.dumps(["traj", p])]; print("   p=%d (cached): %s" % (p, {k: r[k] for k in ("kbar_max", "kbar_final", "n_leaves_gone", "identity_err")})); continue
    B, nn, G, edges, dist = setup(Integer(p)); nbrs = {v: sorted(set(k for k in range(nn) if k != v and (B[v,k] > 0 or B[k,v] > 0))) for v in range(nn)}
    leaves = [v for v in range(nn) if len(nbrs[v]) == 1]; bridges = [(min(v, nbrs[v][0]), max(v, nbrs[v][0])) for v in leaves]
    W = Matrix(RDF, B); kbars = []; ident_err = 0.0; n_gone = None; t0 = time.time()
    for n in range(1, 6001):
        kap = {e: kappa_glpk(W, *e, dist, nn) for e in edges if W[e[0],e[1]] > 1e-300}
        T = sum(W[i,j] for (i,j) in edges); kbar = sum(W[i,j]*kap[(i,j)] for (i,j) in kap)/T; kbars.append(kbar)
        Wn = copy(W)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
        Tn = sum(Wn[i,j] for (i,j) in edges); s = T/Tn; ident_err = max(ident_err, abs(s - 1.0/(1.0 - dt*kbar)))
        for i in range(nn):
            for j in range(nn): Wn[i,j] *= s
        mw = max(Wn[i,j] for (i,j) in edges)
        if n_gone is None and bridges and all(Wn[a,b] < 1e-6*mw for (a,b) in bridges): n_gone = n
        rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in edges if Wn[i,j] > 1e-6*mw); W = Wn
        if rel < 1e-9 and n > 200: break
    row = dict(p=int(p), steps=int(n), kbar0=float(kbars[0]), kbar_max=float(max(kbars)), kbar_min=float(min(kbars)), kbar_final=float(kbars[-1]),
               n_leaves_gone=n_gone, leaves=[int(v) for v in leaves], identity_err=float(ident_err), secs=round(time.time()-t0, 1))
    log.add(["traj", p], row)
    print("   p=%d: kbar_w(0) = %+.4f, max over trajectory = %+.4f, final = %+.4f ; all %d leaf bridges < 1e-6 by step %s ; |s - 1/(1-dt kbar)| max %.1e ; %d steps (%.0fs)" %
          (p, row["kbar0"], row["kbar_max"], row["kbar_final"], len(leaves), n_gone, ident_err, n, row["secs"]), flush=True)
# (b) static prediction at all primes
print("\n(b) static prediction from initial exact curvatures vs exact shed sets")
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
tot = 0; eq = 0; sub = 0; sup = 0; eqL = 0
for p in sorted(fx):
    if fx[p]["dim"] < 3 or fx[p]["kappa_min"] is None: continue
    if log.done(["static", p]): r = log.rows[json.dumps(["static", p])]
    else:
        B, nn, G, edges, dist = setup(Integer(p))
        if not G.is_connected(): continue
        Wq = Matrix(QQ, B); ks = {e: kappa_exact(Wq, e[0], e[1], dist, nn) for e in edges}
        wsum = sum(Wq[i,j] for (i,j) in edges); kbar = sum(Wq[i,j]*ks[(i,j)] for (i,j) in edges)/wsum
        inc = {v: [e for e in edges if v in e] for v in range(nn)}
        S_pred = sorted(v for v in range(nn) if inc[v] and all(ks[e] >= kbar for e in inc[v]))
        r = dict(p=int(p), kbar0=str(kbar), S_pred=S_pred, S=sorted(int(v) for v in fx[p]["shed"]))
        log.add(["static", p], r)
    S, P = set(r["S"]), set(r["S_pred"]); tot += 1; eq += (S == P); sub += (S <= P); sup += (P <= S)
    if S != P: print("   p=%3d kbar0=%-8s shed=%-16s predicted=%-16s %s" % (p, str(r["kbar0"])[:8], sorted(S), sorted(P), "S⊂P" if S <= P else ("S⊃P" if P <= S else "neither")))
print("   primes %d : shed = static prediction at %d ; shed ⊆ pred %d ; pred ⊆ shed %d" % (tot, eq, sub, sup))
log.finish(os.path.join(OUT, "130_persistence_and_static_prediction.json"))
