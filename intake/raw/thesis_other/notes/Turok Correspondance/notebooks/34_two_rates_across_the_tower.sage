# 34_two_rates_across_the_tower.sage  (2026-09-04, rebuilt: v1 used an end-time threshold that missed the two
# zero-curvature bridges at 167 and gave a 14-core; v2 below reproduces 236i/241 at 167 by construction)
# The Ricci-vs-heat race of Ch4 §4.6.7 (confinement number eps/lambda_1 = 5.4 at p = 167) at every framework prime
# and twelve controls.  Step 1 (surgery, notebook 18's method = receipt 236i): normalised Ollivier-Ricci flow with
# kappa recomputed every 50 steps, dt = 0.05, 1500 steps, dead = weight < 1e-6 max; core = largest alive component,
# shed = the rest; bridges = edges between core and shed.  Step 2 (rate, receipt 241's method): fixed-kappa
# normalised flow dw = w(1 - dt*kappa), dt = 0.001, T = 20, eps = log-linear decay rate of the total core<->shed
# weight fitted from t = 2.  lambda_1 = second eigenvalue of L = I - B/3; Ramanujan floor 1 - 2 sqrt2 / 3.
# Numbers only.
from sage.all import *
import numpy as np

def setup(p):
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows(); G = Graph(n)
    for i in range(n):
        for j in range(i+1, n):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i,j)
    if not G.is_connected(): return None
    edges = list(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(n) for j in range(n)}
    return B, n, edges, dist

def kappa_lp(Wm, i, j, dist, n):
    di = sum(Wm[i,k] for k in range(n)); dj = sum(Wm[j,k] for k in range(n))
    if di < 1e-15 or dj < 1e-15: return 0.0
    mu_i = [float(Wm[i,k])/float(di) for k in range(n)]; mu_j = [float(Wm[j,k])/float(dj) for k in range(n)]
    lp = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = lp.new_variable(real=True, nonnegative=True)
    lp.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(n) for b in range(n)))
    for a in range(n): lp.add_constraint(sum(f[a,b] for b in range(n)) == mu_i[a])
    for b in range(n): lp.add_constraint(sum(f[a,b] for a in range(n)) == mu_j[b])
    try:
        lp.solve(); return 1.0 - lp.get_objective_value()/dist[(i,j)]
    except Exception:
        return 0.0

def surgery(B, n, edges, dist, dt=0.05, max_steps=1500, every=50):
    W = Matrix(RDF, B); K = {e: kappa_lp(W, e[0], e[1], dist, n) for e in edges}
    for s in range(1, max_steps+1):
        tb = sum(W[i,j] for (i,j) in edges if W[i,j] > 1e-30)
        for (i,j), k in K.items():
            f = max(1e-10, 1.0 - dt*k); W[i,j] *= f; W[j,i] *= f
        ta = sum(W[i,j] for (i,j) in edges if W[i,j] > 1e-30)
        if ta > 1e-15:
            sc = tb/ta
            for i in range(n):
                for j in range(n): W[i,j] *= sc
        if s % every == 0:
            K = {e: kappa_lp(W, e[0], e[1], dist, n) for e in edges if W[e[0],e[1]] > 1e-15}
    wmax = max(W[i,j] for (i,j) in edges); alive = [e for e in edges if W[e[0],e[1]] >= wmax*1e-6]
    Ga = Graph(n); Ga.add_edges(alive); comps = sorted(Ga.connected_components(), key=lambda c: -len(c))
    core = set(comps[0]); shed = [v for c in comps[1:] for v in c]
    return core, shed

def rate(B, n, edges, dist, core, dt=0.001, T=20.0):
    K = {e: kappa_lp(Matrix(RDF, B), e[0], e[1], dist, n) for e in edges}
    bridges = [e for e in edges if (e[0] in core) != (e[1] in core)]
    if not bridges: return None, None, [], K
    steps = int(round(T/dt)); w = {e: 1.0 for e in edges}; tot0 = float(len(edges)); ts = []; ws = []
    for s in range(steps+1):
        ts.append(s*dt); ws.append(sum(w[e] for e in bridges))
        if s < steps:
            nw = {e: w[e]*(1.0 - dt*K[e]) for e in edges}; sc = tot0/sum(nw.values()); w = {e: v*sc for e, v in nw.items()}
    ts = np.array(ts); ws = np.array(ws); m = (ts >= 2.0) & (ws > 1e-10)
    co = np.polyfit(ts[m], np.log(ws[m]), 1); res = np.log(ws[m]) - (co[0]*ts[m] + co[1])
    r2 = 1 - np.sum(res**2)/np.sum((np.log(ws[m]) - np.mean(np.log(ws[m])))**2)
    return -co[0], r2, bridges, K

print("Ramanujan floor for lambda_1 on a 3-regular Ramanujan graph: 1 - 2sqrt2/3 = %.4f" % (1 - 2*sqrt(2.0)/3))
print("%5s %4s %4s %5s %5s %8s %8s %7s %8s %8s  %s" % ("p", "dim", "E", "core", "shed", "bridges", "eps", "R2", "lambda1", "eps/l1", "role; kappa on bridges"))
rows = []
for p, role in [(23,'seed'),(67,'space'),(107,'e-depth'),(167,'VACUUM'),(197,'electron'),(263,'muon'),(349,'tau'),
                (37,'ctrl'),(43,'ctrl'),(53,'ctrl'),(61,'ctrl'),(73,'ctrl'),(83,'ctrl'),(97,'ctrl'),(109,'ctrl'),(127,'ctrl'),(139,'ctrl'),(157,'ctrl'),(181,'ctrl')]:
    st = setup(p)
    if st is None: print("%5d disconnected" % p); continue
    B, n, edges, dist = st
    core, shed = surgery(B, n, edges, dist)
    L = identity_matrix(RDF, n) - Matrix(RDF, B)/3.0; lam1 = sorted([float(x.real()) for x in L.eigenvalues()])[1]
    eps, r2, bridges, K = rate(B, n, edges, dist, core)
    e = "%8.4f" % eps if eps is not None else "    none"; q = "%7.4f" % r2 if r2 is not None else "   none"
    rat = "%8.3f" % (eps/lam1) if eps is not None else "    none"
    print("%5d %4d %4d %5d %5d %8d %s %s %8.4f %s  %s; %s" % (p, n, len(edges), len(core), len(shed), len(bridges), e, q, lam1, rat, role, [round(K[b],3) for b in bridges]))
    kmin = min(K.values()); kb = min([K[b] for b in bridges]) if bridges else None
    rows.append((p, eps, lam1, len(shed), kmin, kb, len([e for e in edges if abs(K[e]-kmin) < 1e-9])))
print("expected at 167 (236i/241): core 12, shed 3, bridges 3, eps 0.653, lambda_1 0.120, ratio 5.4")
print("expected core/shed across the cascade (236j): 23:2/1 67:6/0 107:10/0 167:12/3 197:15/2 263:21/2 349:27/2")
rs = [(p, e/l) for p, e, l, s, km, kb, nm in rows if e is not None]
print("ratios where a shed exists:", [(p, round(x,3)) for p, x in rs], "; min %.3f max %.3f" % (min(x for _, x in rs), max(x for _, x in rs)))
print()
print("=== asymptotics of the fixed-kappa normalised flow: w_b(t)/Z(t) ~ exp(-(kappa_b + |kappa_min|) t) ===")
print("%5s %9s %8s %5s %11s %8s %11s %11s" % ("p", "kappa_min", "#at min", "k_b", "eps_inf", "eps_fit", "eps_inf/l1", "eps_fit/l1"))
for p, eps, lam1, s, kmin, kb, nmin in rows:
    if eps is None: continue
    einf = kb - kmin
    print("%5d %9.4f %8d %5.2f %11.4f %8.4f %11.3f %11.3f" % (p, kmin, nmin, kb, einf, eps, einf/lam1, eps/lam1))
fl = 1 - 2*sqrt(2.0)/3
print("limit along the tower if kappa_min = -2/3 (cubic-graph bound, attained), kappa_b = 0, lambda_1 -> Ramanujan floor %.4f (Alon-Boppana from above):" % fl)
print("   eps_inf/lambda_1 -> (2/3)/(1 - 2sqrt2/3) = 2/(3 - 2sqrt2) = 6 + 4sqrt2 = %.4f" % (6 + 4*sqrt(2.0)))
print("END 34")
