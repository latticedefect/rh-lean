# 122d_make_sure.sage  (2026-09-05)
# Independent checks on receipts 122/122c: (i) spectral radius recomputed correctly (max over ALL projected eigenvalues) and
# with finite-difference steps h = 1e-3, 1e-4, 1e-5; (ii) the EXACT map (curvature every step) from four different starts at 167
# -> do they reach the same fixed point (weights and kappa*)?; (iii) the exact map at 197 from the baseline and from the
# receipt-121b exception start (self-loops moved, seed 1); (iv) W_1 for edge (7,8) at Brandt weights by scipy linprog vs PPL.
import json, os, sys, time, random
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); sys.path.insert(0, HERE)
from _rows import RowLog
log = RowLog(os.path.join(OUT, "122d_make_sure.jsonl"), echo=False)
def setup(p):
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows(); G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    edges = sorted(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
    return B, nn, edges, dist
def make_kappa(nn, dist):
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
    return kappa
dt = 0.05
def run_exact(B, nn, edges, kappa, W0, max_steps=4000, tol=1e-9):
    W = Matrix(RDF, W0)
    for n in range(1, max_steps+1):
        kap = {e: kappa(W, *e) for e in edges if W[e[0],e[1]] > 1e-15}
        Wn = copy(W); tb = sum(Wn[i,j] for (i,j) in edges)
        for (i,j), k in kap.items():
            fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
        ta = sum(Wn[i,j] for (i,j) in edges); s = tb/ta
        for i in range(nn):
            for j in range(nn): Wn[i,j] *= s
        mw = max(Wn[i,j] for (i,j) in edges); live = [e for e in edges if Wn[e[0],e[1]] > 1e-6*mw]
        rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in live); W = Wn
        if rel < tol: break
    kap = {e: kappa(W, *e) for e in edges if W[e[0],e[1]] > 1e-15}
    mw = max(W[i,j] for (i,j) in edges); live = [e for e in edges if W[e[0],e[1]] > 1e-6*mw]
    comps = sorted([sorted(c) for c in Graph([list(range(nn)), [list(e) for e in live]]).connected_components()], key=len, reverse=True)
    return W, kap, live, comps, n
# ---- (i) spectral radius, correctly, three step sizes ----
B, nn, edges, dist = setup(167); kappa = make_kappa(nn, dist)
W, kap, live, comps, nsteps = run_exact(B, nn, edges, kappa, B)
kl = [kap[e] for e in live]; print("(i) baseline exact map: steps %d, live %d, comps %s, kappa* in [%.6f, %.6f]" % (nsteps, len(live), comps, min(kl), max(kl)))
m = len(live); x0 = np.array([np.log(W[e[0],e[1]]) for e in live])
def Phi(x):
    Wx = copy(W)
    for e, xe in zip(live, x): Wx[e[0],e[1]] = float(np.exp(xe)); Wx[e[1],e[0]] = float(np.exp(xe))
    kp = {e: kappa(Wx, *e) for e in edges if Wx[e[0],e[1]] > 1e-15}
    Wy = copy(Wx); tb = sum(Wy[i,j] for (i,j) in edges)
    for (i,j), k in kp.items():
        fct = max(1e-10, 1.0 - dt*k); Wy[i,j] *= fct; Wy[j,i] *= fct
    ta = sum(Wy[i,j] for (i,j) in edges); s = tb/ta
    y = np.array([np.log(Wy[e[0],e[1]]*s) for e in live]); return y - y.mean()
res_i = {}
for h in (1e-3, 1e-4, 1e-5):
    J = np.zeros((m, m))
    for c in range(m):
        xp = x0.copy(); xp[c] += h; xm = x0.copy(); xm[c] -= h; J[:, c] = (Phi(xp) - Phi(xm))/(2*h)
    P = np.eye(m) - np.ones((m, m))/m; ev = np.linalg.eigvals(P @ J @ P)
    mods = sorted([abs(z) for z in ev], reverse=True); rho = mods[0]
    print("   h = %.0e : spectral radius (max over all projected eigenvalues) = %.6f ; top moduli %s ; max |Im| = %.1e" % (h, rho, [round(x, 5) for x in mods[:5]], max(abs(z.imag) for z in ev)))
    res_i[str(h)] = {"rho": float(rho), "top": [float(x) for x in mods[:6]]}
log.add(["i"], res_i)
# ---- (ii) exact map from four starts at 167 ----
def starts_167(B, nn, edges):
    rng = random.Random(int(7)); S = {}
    Wu = copy(Matrix(RDF, B))
    for i in range(nn):
        for j in range(nn):
            if i != j and (B[i,j] > 0 or B[j,i] > 0): Wu[i,j] = 1.0
    S["uniform"] = Wu
    Wz = copy(Matrix(RDF, B))
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                u = rng.uniform(-1, 1); Wz[i,j] = float(B[i,j])*(1+0.6*u); Wz[j,i] = float(B[j,i])*(1+0.6*u)
    S["noise60"] = Wz
    Wm = copy(Matrix(RDF, B)); perm = list(range(nn)); rng.shuffle(perm)
    for i in range(nn): Wm[i,i] = 0.0
    for i in range(nn): Wm[perm[i], perm[i]] = float(B[i,i])
    S["selfloops_moved"] = Wm
    Wn0 = copy(Matrix(RDF, B))
    for i in range(nn): Wn0[i,i] = 0.0
    S["no_selfloops"] = Wn0
    return S
base_w = {e: W[e[0],e[1]]/max(W[a,b] for (a,b) in edges) for e in live}
print("(ii) exact map from other starts at 167 (compare to baseline fixed point):")
res_ii = {}
for name, W0 in starts_167(B, nn, edges).items():
    W2, kap2, live2, comps2, n2 = run_exact(B, nn, edges, kappa, W0)
    mw2 = max(W2[a,b] for (a,b) in edges)
    same_live = set(live2) == set(live)
    dev = max(abs(W2[e[0],e[1]]/mw2 - base_w[e]) for e in live) if same_live else float('nan')
    k2 = [kap2[e] for e in live2]
    print("   %-16s steps %4d comps %s  same live set %s  max |Δw/max| vs baseline %.2e  kappa* [%.6f, %.6f]" % (name, n2, comps2, same_live, dev, min(k2), max(k2)))
    res_ii[name] = {"steps": n2, "comps": comps2, "same_live": same_live, "max_dev": float(dev), "kappa_min": min(k2), "kappa_max": max(k2)}
log.add(["ii"], res_ii)
# ---- (iii) 197: baseline vs the 121b exception start, exact map ----
B7, nn7, edges7, dist7 = setup(197); kappa7 = make_kappa(nn7, dist7)
rng = random.Random(int(1)); Wm7 = copy(Matrix(RDF, B7)); perm = list(range(nn7)); rng.shuffle(perm)
for i in range(nn7): Wm7[i,i] = 0.0
for i in range(nn7): Wm7[perm[i], perm[i]] = float(B7[i,i])
res_iii = {}
for name, W0 in (("baseline", B7), ("selfloops_moved_s1", Wm7)):
    W3, kap3, live3, comps3, n3 = run_exact(B7, nn7, edges7, kappa7, W0, max_steps=4000)
    k3 = [kap3[e] for e in live3]
    print("(iii) p = 197 %-20s steps %4d  comps %s  kappa* [%.6f, %.6f]" % (name, n3, comps3, min(k3), max(k3)))
    res_iii[name] = {"steps": n3, "comps": comps3, "kappa_min": min(k3), "kappa_max": max(k3)}
log.add(["iii"], res_iii)
# ---- (iv) independent LP for W_1 of edge (7,8) at Brandt weights ----
Wq = Matrix(QQ, B); i, j = 7, 8
deg_i = sum(Wq[i,k] for k in range(nn)); deg_j = sum(Wq[j,k] for k in range(nn))
mu_i = np.array([float(Wq[i,k]/deg_i) for k in range(nn)]); mu_j = np.array([float(Wq[j,k]/deg_j) for k in range(nn)])
c = np.array([dist[(a,b)] for a in range(nn) for b in range(nn)], dtype=float)
A_eq = np.zeros((2*nn, nn*nn)); b_eq = np.concatenate([mu_i, mu_j])
for a in range(nn):
    for b in range(nn): A_eq[a, a*nn+b] = 1; A_eq[nn+b, a*nn+b] = 1
r = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
print("(iv) edge (7,8) at Brandt weights: scipy/HiGHS W_1 = %.10f -> kappa = %.10f ; PPL exact kappa = 1/3 = %.10f" % (r.fun, 1 - r.fun, 1/3.))
log.add(["iv"], {"W1_scipy": float(r.fun), "kappa_scipy": float(1 - r.fun)})
log.finish(os.path.join(OUT, "122d_make_sure.json"))
