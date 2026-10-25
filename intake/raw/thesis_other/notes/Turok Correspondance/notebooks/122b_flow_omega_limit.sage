# 122b_flow_omega_limit.sage  (2026-09-05)
# The same normalised Ollivier-Ricci flow as receipts 94/121/122 on B_2(167), run to 6000 steps from the Brandt weights,
# recording every 250 steps: live edges (w > 1e-6 max), curvature min/max/weighted-mean on live edges, relative weights.
# Question: does the core reach a constant-curvature (Lemma A) fixed point, and do further edges die?  Data only.
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "122b_flow_omega_limit.jsonl"))
B = BrandtModule(167).hecke_matrix(2); nn = B.nrows()
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = sorted(G.edges(labels=False))
dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
def kappa(W, i, j):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W[i,k])/float(deg_i) for k in range(nn)]; mu_j = [float(W[j,k])/float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): pr.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): pr.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    pr.solve(); return 1.0 - pr.get_objective_value()/dist[(i,j)]
dt = 0.05; W = Matrix(RDF, B)
kap = {e: kappa(W, *e) for e in edges_list}
print("%5s %4s | %8s %8s %8s | %s" % ("step", "live", "k_min", "k_max", "k_wmean", "newly dead"))
prev_live = set(edges_list)
for step in range(1, 6001):
    tb = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-300)
    for (i,j), k in kap.items():
        fct = max(1e-10, 1.0 - dt*k); W[i,j] *= fct; W[j,i] *= fct
    ta = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-300)
    if ta > 1e-300:
        s = tb/ta
        for i in range(nn):
            for j in range(nn): W[i,j] *= s
    if step % 50 == 0:
        kap = {e: kappa(W, *e) for e in edges_list if W[e[0],e[1]] > 1e-15}
    if step % 250 == 0:
        mw = max(W[i,j] for (i,j) in edges_list); live = [e for e in edges_list if W[e[0],e[1]] > 1e-6*mw]
        kl = [kap[e] for e in live]; wl = [W[e[0],e[1]] for e in live]
        wmean = sum(k*w for k, w in zip(kl, wl))/sum(wl)
        dead_now = sorted(prev_live - set(live)); prev_live = set(live)
        row = dict(step=step, n_live=len(live), k_min=min(kl), k_max=max(kl), k_wmean=wmean,
                   live=[["%d-%d" % e, round(kap[e], 4), float(W[e[0],e[1]]/mw)] for e in live], newly_dead=[list(e) for e in dead_now])
        log.add([step], row)
        print("%5d %4d | %8.4f %8.4f %8.4f | %s" % (step, len(live), min(kl), max(kl), wmean, dead_now))
mw = max(W[i,j] for (i,j) in edges_list)
print("\nfinal live edges (step 6000): edge, kappa, w/max")
for e in edges_list:
    if W[e[0],e[1]] > 1e-6*mw: print("  %-8s %8.4f  %.3e" % (e, kap.get(e, float('nan')), W[e[0],e[1]]/mw))
G_cut = Graph(nn)
for e in edges_list:
    if W[e[0],e[1]] > 1e-6*mw: G_cut.add_edge(*e)
print("components at 6000:", sorted([sorted(c) for c in G_cut.connected_components()], key=len, reverse=True))
log.finish(os.path.join(OUT, "122b_flow_omega_limit.json"))
