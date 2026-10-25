# 37_photon_conserved_along_the_tower.sage  (2026-09-04)
# The photon as the one level-invariant spectral atom (Ch14 draft_photon_conservation_argument.md §2.1, §2.3;
# receipts experiments/sage/ch14_number_theory/067_ym_continuum_tower.sage and ch04_substrate/239_ym_rh_gap_pf_check.sage).
# (a) Along the level tower: the photon eigenvalue q+1 = 3 exact at every level; the Deligne margin
# eps_p = 2 sqrt2 - max|cusp| >= 0; the cuspidal empirical spectral measure vs Kesten-McKay (degree 3,
# density (3/2pi) sqrt(8 - x^2)/(9 - x^2)), sup-discrepancy D_p and moment deviations, with log-log rates over p > 100
# (067's method on a sampled tower; 067 used every prime in [11, 1000)).  (b) Through the Ricci-flow surgery at the
# seven framework primes: the core's Perron eigenvector is strictly positive (Perron-Frobenius on a connected
# nonnegative core), Perron eigenvalue < 3.  Surgery by notebook 34's method (= 236i).  Numbers only.
from sage.all import *
import numpy as np
from scipy.integrate import quad
EDGE = 2*np.sqrt(2.0)
km = lambda x: 0.0 if abs(x) >= EDGE else (3/(2*np.pi))*np.sqrt(8 - x*x)/(9 - x*x)
km_cdf = lambda x: quad(km, -EDGE, min(x, EDGE), limit=200)[0]
KM = {k: quad(lambda x: x**k*km(x), -EDGE, EDGE, limit=200)[0] for k in (2, 4)}
print("Kesten-McKay(q=2) moments m2 = %.5f, m4 = %.5f" % (KM[2], KM[4]))
levels = [11, 23, 47, 67, 101, 107, 149, 167, 197, 251, 263, 307, 349, 401, 449, 499, 599, 683, 797, 887, 997]
rows = []
print("%5s %4s %10s %9s %9s %9s %9s" % ("p", "H", "photon-3", "eps_p", "D_p", "m2 dev", "m4 dev"))
for p in levels:
    B = BrandtModule(p).hecke_matrix(2); H = B.nrows()
    ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
    ph = ev[0]; cusp = np.array(sorted(ev[1:])); n = len(cusp)
    eps = EDGE - float(np.max(np.abs(cusp)))
    devs = []
    for i, lam in enumerate(cusp):
        F = km_cdf(lam); devs += [abs((i+1)/n - F), abs(i/n - F)]
    D = max(devs); m2 = float(np.mean(cusp**2)) - KM[2]; m4 = float(np.mean(cusp**4)) - KM[4]
    rows.append((p, H, ph - 3, eps, D, m2, m4))
    print("%5d %4d %10.2e %9.5f %9.5f %+9.5f %+9.5f" % (p, H, ph - 3, eps, D, m2, m4))
print("photon = 3 at every level: worst |dev| = %.2e ; eps_p >= 0 at all levels: %s" % (max(abs(r[2]) for r in rows), all(r[3] >= 0 for r in rows)))
def rate(name, ys):
    ps = np.array([float(r[0]) for r in rows]); ys = np.array(ys); sel = (ps > 100) & (ys > 0)
    co = np.polyfit(np.log(ps[sel]), np.log(ys[sel]), 1); print("  %s ~ p^(%.3f)  (fit over p > 100, %d levels; 067: -0.90, -0.66, -1.8)" % (name, co[0], int(sel.sum())))
rate("edge approach eps_p", [r[3] for r in rows]); rate("discrepancy D_p    ", [r[4] for r in rows]); rate("|m2 dev|           ", [abs(r[5]) for r in rows])
print()
print("=== (b) Perron-Frobenius on the surgery core at the seven framework primes ===")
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
    except Exception: return 0.0
def core_of(p, dt=0.05, max_steps=1500, every=50):
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows(); G = Graph(n)
    for i in range(n):
        for j in range(i+1, n):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i,j)
    edges = list(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(n) for j in range(n)}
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
        if s % every == 0: K = {e: kappa_lp(W, e[0], e[1], dist, n) for e in edges if W[e[0],e[1]] > 1e-15}
    wmax = max(W[i,j] for (i,j) in edges); alive = [e for e in edges if W[e[0],e[1]] >= wmax*1e-6]
    Ga = Graph(n); Ga.add_edges(alive); comps = sorted(Ga.connected_components(), key=lambda c: -len(c))
    return B, sorted(comps[0])
print("%5s %5s %9s %12s %8s" % ("p", "core", "Perron", "min entry", "all>0"))
for p in [23, 67, 107, 167, 197, 263, 349]:
    B, core = core_of(p); Bc = matrix(RDF, [[B[i,j] for j in core] for i in core])
    ev, V = np.linalg.eig(np.array(Bc)); k = int(np.argmax(ev.real)); v = np.real(V[:, k]); v = v/np.sign(v[np.argmax(np.abs(v))])
    print("%5d %5d %9.4f %12.4e %8s" % (p, len(core), ev.real[k], v.min(), all(v > 0)))
print("END 37")
