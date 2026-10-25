# 123b_exact_surgery_unconverged_long.sage  (2026-09-05)
# The primes receipt 123 left unconverged at 5000 steps, rerun to 30000 steps (exact map); decomposition compared to 123.
# Receipt 94 redone with the curvature-recompute interval validated at 197 by receipt 122e (INTERVAL below; 1 = the exact map):
# the normalised Ollivier-Ricci surgery of B_2(p) at every prime 5 <= p < 400, to convergence (relative change < 1e-9 or
# MAX_STEPS).  Per prime: core, shed, kappa* range on the live edges, steps, seconds; the CM identification of the shed cells
# yield core/H(p) (receipt 118 redone); the CM identification of shed cells is receipt 94's fingerprint step, to be rerun on these shed sets.  @parallel, RowLog (resume-safe).
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
INTERVAL = int(os.environ.get("INTERVAL", "1")); MAX_STEPS = 30000; dt = 0.05
log = RowLog(os.path.join(OUT, "123b_exact_surgery_unconverged_long.jsonl"), echo=False)
primes = [31, 71, 131, 157, 193, 281, 293, 313, 317, 331, 347, 359, 367, 379, 389]
todo = [p for p in primes if not log.done([int(p)])]
est = sum((BrandtModule(p).dimension()*1.6)*3500*0.004/6 for p in todo)
print("interval %d ; %d primes to do ; crude ETA ~ %.0f min on 6 cpus" % (INTERVAL, len(todo), est/60), flush=True)
@parallel(ncpus=6)
def work(p):
    t0 = time.time(); Bm = BrandtModule(p); B = Bm.hecke_matrix(2); nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    edges = sorted(G.edges(labels=False))
    if not edges or not G.is_connected():
        return dict(p=int(p), dim=int(nn), core=int(nn), shed=[], kappa_min=None, kappa_max=None, steps=0, secs=0.0, converged=True, yield_num=1.0, yield_frac='1')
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
    W = Matrix(RDF, B); kap = {e: kappa(W, *e) for e in edges}; converged = False
    for n in range(1, MAX_STEPS+1):
        if n % INTERVAL == 0: kap = {e: kappa(W, *e) for e in edges if W[e[0],e[1]] > 1e-15}
        Wn = copy(W); tb = sum(Wn[i,j] for (i,j) in edges)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
        ta = sum(Wn[i,j] for (i,j) in edges); s = tb/ta
        for i in range(nn):
            for j in range(nn): Wn[i,j] *= s
        if n % 25 == 0:
            mw = max(Wn[i,j] for (i,j) in edges); live = [e for e in edges if Wn[e[0],e[1]] > 1e-6*mw]
            rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in live)
            if rel < 1e-9: W = Wn; converged = True; break
        W = Wn
    mw = max(W[i,j] for (i,j) in edges); live = [e for e in edges if W[e[0],e[1]] > 1e-6*mw]
    comps = sorted([sorted(c) for c in Graph([list(range(nn)), [list(e) for e in live]]).connected_components()], key=len, reverse=True)
    core = comps[0]; shed = sorted(v for c in comps[1:] for v in c)
    kap = {e: kappa(W, *e) for e in live}; kl = [kap[e] for e in live]
    return dict(p=int(p), dim=int(nn), core=int(len(core)), shed=[int(v) for v in shed], kappa_min=float(min(kl)), kappa_max=float(max(kl)),
                steps=int(n), secs=round(time.time()-t0, 1), converged=converged, yield_num=float(len(core))/nn, yield_frac=str(QQ(len(core))/nn))
for args, row in work(todo):
    if not isinstance(row, dict): print("worker failed:", args, str(row)[:200], flush=True); continue
    log.add([row["p"]], row)
    print("p=%3d H=%2d core=%2d shed=%-14s yield=%-6s kappa*=[%.5f,%.5f] steps=%4d conv=%s (%.0fs)" % (row["p"], row["dim"], row["core"], row["shed"], row.get("yield_frac", "1"), row["kappa_min"] or 0, row["kappa_max"] or 0, row["steps"], row["converged"], row["secs"]), flush=True)
rows = [json.loads(l)["row"] for l in open(os.path.join(OUT, "123b_exact_surgery_unconverged_long.jsonl"))]
by = {r["p"]: r for r in rows}
old = {json.loads(l)["row"]["p"]: json.loads(l)["row"] for l in open(os.path.join(OUT, "123_exact_surgery_all_primes.jsonl"))}
diff = [p for p in sorted(by) if sorted(by[p]["shed"]) != sorted(old[p]["shed"])]
print("\nprimes where the 30000-step decomposition differs from the 5000-step one:", diff, "; still unconverged:", [p for p in sorted(by) if not by[p]["converged"]])
hits = [p for p in sorted(by) if QQ(by[p]["core"])/by[p]["dim"] == QQ(4)/5]; core12 = [p for p in sorted(by) if by[p]["core"] == 12]
print("yield = 4/5 at:", hits, "; core = 12 at:", core12)
for lv in (167, 197, 263, 349):
    if lv in by: print("  level %d: H=%d core=%d shed=%s yield=%s kappa*=%.6f" % (lv, by[lv]["dim"], by[lv]["core"], by[lv]["shed"], by[lv]["yield_frac"], by[lv]["kappa_min"]))
log.finish(os.path.join(OUT, "123b_exact_surgery_unconverged_long.json"))
