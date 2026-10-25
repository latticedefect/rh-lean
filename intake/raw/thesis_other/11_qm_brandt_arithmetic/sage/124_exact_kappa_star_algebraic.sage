# 124_exact_kappa_star_algebraic.sage  (2026-09-05)
# The exact fixed point of the normalised Ollivier-Ricci flow on B_2(167) and its constant curvature kappa* as an algebraic number.
#   1. exact map (curvature every step) to relative change < 1e-13; self-loops decay to 0 at the fixed point (s < 1), dead edges to 0.
#   2. at the fixed point, for each live edge the optimal Kantorovich potentials (u, v) are computed exactly (PPL, dual LP);
#      the transportation LP is totally unimodular, so u, v are integers and locally constant: W_1 = <u, mu_i> + <v, mu_j>.
#   3. the fixed-point system  1 - <u_e, mu_i> - <v_e, mu_j> = kappa  (all live e), mu = w/deg, one weight fixed to 1,
#      solved by Newton in 60-digit arithmetic (mpmath); potentials re-verified optimal at the refined point (PPL).
#   4. algdep (PARI) on kappa* and on the weight ratios.  Data only.
import json, os, sys, time
import numpy as np
import mpmath
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
B = BrandtModule(167).hecke_matrix(2); nn = B.nrows(); G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges = sorted(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
def kappa_glpk(W, i, j):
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
dt = 0.05; W = Matrix(RDF, B); t0 = time.time()
for n in range(1, 20001):
    kap = {e: kappa_glpk(W, *e) for e in edges if W[e[0],e[1]] > 1e-300}
    Wn = copy(W); tb = sum(Wn[i,j] for (i,j) in edges)
    for (i,j), k in kap.items():
        fct = max(1e-10, 1.0 - dt*k); Wn[i,j] *= fct; Wn[j,i] *= fct
    ta = sum(Wn[i,j] for (i,j) in edges); s = tb/ta
    for i in range(nn):
        for j in range(nn): Wn[i,j] *= s
    mw = max(Wn[i,j] for (i,j) in edges); live = [e for e in edges if Wn[e[0],e[1]] > 1e-6*mw]
    rel = max(abs(Wn[i,j]-W[i,j])/mw for (i,j) in live); W = Wn
    if rel < 1e-13: break
kl = [kap[e] for e in live]
print("1. exact map: %d steps, rel-change %.1e, live %d, kappa in [%.10f, %.10f], max self-loop/max = %.1e, max dead/max = %.1e  (%.0fs)" %
      (n, rel, len(live), min(kl), max(kl), max(W[i,i] for i in range(nn))/mw, max([W[e[0],e[1]] for e in edges if e not in live] + [0])/mw, time.time()-t0))
# 2. exact potentials at the fixed point on the core (dead edges and self-loops set to 0)
core = sorted(set(v for e in live for v in e)); idx = {v: k for k, v in enumerate(core)}
w0 = {e: W[e[0],e[1]]/mw for e in live}
def mu_of(wdict, v):
    nb = [e for e in live if v in e]; deg = sum(wdict[e] for e in nb)
    return {(e[0] if e[1] == v else e[1]): wdict[e]/deg for e in nb}
def potentials(wdict, e):
    i, j = e; mi = mu_of(wdict, i); mj = mu_of(wdict, j)
    A = sorted(mi); Bs = sorted(mj)
    pr = MixedIntegerLinearProgram(maximization=True, solver='PPL'); u = pr.new_variable(real=True); v = pr.new_variable(real=True)
    pr.set_objective(sum(QQ(mi[a])*u[a] for a in A) + sum(QQ(mj[b])*v[b] for b in Bs))
    for a in A:
        for b in Bs: pr.add_constraint(u[a] + v[b] <= dist[(a,b)])
    pr.add_constraint(u[A[0]] == 0)
    pr.solve(); U = {a: QQ(pr.get_values(u[a])) for a in A}; V = {b: QQ(pr.get_values(v[b])) for b in Bs}
    return U, V, QQ(pr.get_objective_value())
pots = {}
for e in live:
    U, V, W1 = potentials(w0, e); pots[e] = (U, V)
    assert all(x.denominator() == 1 for x in list(U.values()) + list(V.values())), "non-integer potential"
print("2. potentials at the fixed point: all integers ; check 1 - W1 vs kappa:", [round(float(1 - potentials(w0, e)[2]) - kap[e], 9) for e in live[:5]])
# 3. Newton in 60 digits with the potentials fixed
mpmath.mp.dps = 60
ref = live[0]; free = [e for e in live if e != ref]
def F(*x):
    x = list(x); wd = {ref: mpmath.mpf(1)}
    for e, xe in zip(free, x[:-1]): wd[e] = mpmath.exp(xe)
    k = x[-1]; res = []
    for e in live:
        i, j = e; U, V = pots[e]
        nbi = [f for f in live if i in f]; degi = sum(wd[f] for f in nbi)
        nbj = [f for f in live if j in f]; degj = sum(wd[f] for f in nbj)
        W1 = sum(mpmath.mpf(int(U[(f[0] if f[1] == i else f[1])]))*wd[f]/degi for f in nbi) + sum(mpmath.mpf(int(V[(f[0] if f[1] == j else f[1])]))*wd[f]/degj for f in nbj)
        res.append(1 - W1 - k)
    return res
x0 = [mpmath.log(mpmath.mpf(float(w0[e]/w0[ref]))) for e in free] + [mpmath.mpf(float(sum(kl)/len(kl)))]
sol = mpmath.findroot(F, x0, tol=mpmath.mpf(10)**(-55), maxsteps=100)
sol = [sol[int(k)] for k in range(int(len(x0)))]
kstar = sol[-1]; wref = {ref: mpmath.mpf(1)}
for e, xe in zip(free, sol[:-1]): wref[e] = mpmath.exp(xe)
resid = max(abs(r) for r in F(*list(sol)))
print("3. Newton: residual %.1e ; kappa* = %s" % (float(resid), mpmath.nstr(kstar, 45)))
# re-verify potentials optimal at the refined point (recompute W1 exactly with PPL at rationalised refined weights)
wq = {e: RealField(200)(mpmath.nstr(wref[e], 45)).exact_rational() for e in live}
ok = True
for e in live:
    U, V, W1 = potentials(wq, e)
    if abs(float(1 - W1) - float(kstar)) > 1e-30: ok = False
print("   potentials re-verified optimal at the refined point (PPL, 40-digit rationals):", ok)
# 4. algdep
pari.set_real_precision(60)
kp = pari(mpmath.nstr(kstar, 58))
print("4. algdep(kappa*, d) for d = 1..8:")
best = None
for d in range(1, 9):
    P = kp.algdep(d); val = abs(P.subst('x', kp)); coeffs = P.Vec()
    print("   d=%d  %s   |P(kappa*)| = %s  max|coeff| = %s" % (d, P, val, max(abs(c) for c in coeffs)))
print("   weight ratios (w/w_ref) 45 digits:")
for e in live: print("     %-8s %s" % (e, mpmath.nstr(wref[e], 40)))
json.dump(dict(steps=int(n), kappa_star=mpmath.nstr(kstar, 50), residual=float(resid), potentials_ok=ok,
               weights={"%d-%d" % e: mpmath.nstr(wref[e], 50) for e in live}, potentials={"%d-%d" % e: [{str(a): int(x) for a, x in pots[e][0].items()}, {str(b): int(x) for b, x in pots[e][1].items()}] for e in live}),
          open(os.path.join(OUT, "124_exact_kappa_star_algebraic.json"), "w"), indent=1)
