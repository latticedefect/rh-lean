# 32_ir_uv_two_rates_ricci_vs_heat.sage  (2026-09-04)
# IR/UV on B_2(167): the Ricci-flow IR fixed point (core) against the heat-kernel (Boltzmann) clock, and the two
# saddle equations that Ch4 §4.6.7 compares.  Stands on thesis receipts
#   experiments/sage/ch04_substrate/241_twy_exponential_decay.sage  (kappa by W1 optimal transport on random-walk
#     measures B[u,.]/3; Euler flow dw = w(1 - dt*kappa), total weight renormalised; epsilon fitted on log of the
#     core<->shed weight from t = 2; lambda_1 = second eigenvalue of L = I - B/3)
#   experiments/sage/ch04_substrate/238b_core_effective_action.sage  (core resolvent equation Tr[(zI - B_core)^-1] = 1)
#   notebooks/26_alpha_three_layers_inputs_printed.sage  (Banach map beta -> 137 + Tr[B(beta I - B)^-1])
#   11_qm_brandt_arithmetic/sage/08_ollivier_ricci_four_forces.sage  (mean kappa and sign counts at q = 2 and q = 7)
#   12_cosmology_gravity: 144 = sigma_1 * 36 (eq. cavity-bekenstein-btv); 11_qm §11.6.8f kinematic-square table
# Core/shed sets {1..10,13,14} / {0,11,12} from 236i (notebook 18 re-derives them).  Numbers only.
from sage.all import *
import numpy as np

B = BrandtModule(167).hecke_matrix(2); n = B.nrows()
core = [1,2,3,4,5,6,7,8,9,10,13,14]; shed = [0,11,12]
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i,j)
edges = list(G.edges(labels=False))
dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(n) for j in range(n)}

def kappa_lp(Wm, i, j, deg):
    nn = Wm.nrows()
    mu_i = [float(Wm[i,k])/deg for k in range(nn)]; mu_j = [float(Wm[j,k])/deg for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    p.solve(); return 1.0 - p.get_objective_value()/dist[(i,j)]

print("=== (a) Ollivier-Ricci curvature at q = 2 (EM) and q = 7 (gravity) on B_q(167) ===")
kap2 = {e: kappa_lp(Matrix(RDF, B), e[0], e[1], 3.0) for e in edges}
vals = list(kap2.values())
print("q=2: edges", len(edges), "mean kappa %.4f" % (sum(vals)/len(vals)),
      "(+,0,-) =", (sum(1 for v in vals if v > 1e-9), sum(1 for v in vals if abs(v) <= 1e-9), sum(1 for v in vals if v < -1e-9)),
      "; expected -0.175 (4,6,9)")
B7 = BrandtModule(167).hecke_matrix(7); G7 = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B7[i,j] > 0 or B7[j,i] > 0: G7.add_edge(i,j)
edges7 = list(G7.edges(labels=False)); dist7 = {(i,j): (G7.distance(i,j) if i != j else 0) for i in range(n) for j in range(n)}
def kappa_lp7(i, j):
    mu_i = [float(B7[i,k])/8.0 for k in range(n)]; mu_j = [float(B7[j,k])/8.0 for k in range(n)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK'); f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b]*dist7[(a,b)] for a in range(n) for b in range(n)))
    for a in range(n): p.add_constraint(sum(f[a,b] for b in range(n)) == mu_i[a])
    for b in range(n): p.add_constraint(sum(f[a,b] for a in range(n)) == mu_j[b])
    p.solve(); return 1.0 - p.get_objective_value()/dist7[(i,j)]
vals7 = [kappa_lp7(*e) for e in edges7]
print("q=7: edges", len(edges7), "row sum", sum(B7[0,k] for k in range(n)), "mean kappa %.4f" % (sum(vals7)/len(vals7)),
      "(+,0,-) =", (sum(1 for v in vals7 if v > 1e-9), sum(1 for v in vals7 if abs(v) <= 1e-9), sum(1 for v in vals7 if v < -1e-9)),
      "; expected +0.167 (26,8,5)")

print()
print("=== (b) Two clocks on one graph: Ricci bridge decay (rate eps) vs heat-kernel spectral gap (lambda_1) ===")
P = Matrix(RDF, B)/3.0; L = identity_matrix(RDF, n) - P
lam = sorted([float(e.real()) for e in L.eigenvalues()]); lambda1 = lam[1]
bridge = [e for e in edges if (e[0] in core) != (e[1] in core)]
print("bridge edges", bridge, "kappa on them", [round(kap2[e],4) for e in bridge])
def run_flow(dt, T):
    w = {e: 1.0 for e in edges}; tot0 = float(len(edges)); ts = []; ws = []
    steps = int(round(T/dt))
    for s in range(steps+1):
        t = s*dt; ts.append(t); ws.append(sum(w[e] for e in bridge))
        if s < steps:
            nw = {e: w[e]*(1.0 - dt*kap2[e]) for e in edges}; sc = tot0/sum(nw.values())
            w = {e: v*sc for e, v in nw.items()}
    return np.array(ts), np.array(ws)
for dt in [0.05, 0.001]:
    ts, ws = run_flow(dt, 20.0); m = (ts >= 2.0) & (ws > 1e-10)
    co = np.polyfit(ts[m], np.log(ws[m]), 1); eps = -co[0]
    res = np.log(ws[m]) - (co[0]*ts[m] + co[1]); r2 = 1 - np.sum(res**2)/np.sum((np.log(ws[m]) - np.mean(np.log(ws[m])))**2)
    print("dt = %g : eps = %.6f  R^2 = %.6f  lambda_1 = %.6f  eps/lambda_1 = %.4f" % (dt, eps, r2, lambda1, eps/lambda1))
print("expected (§4.6.7, receipt 241 at dt = 0.001): eps = 0.653, lambda_1 = 0.120, ratio 5.4")
for name, frac in [("15/23", QQ(15)/23), ("30/47 = h(E8)/L_8", QQ(30)/47)]:
    print("candidate %s = %.6f : eps/candidate - 1 = %+.4f%%" % (name, float(frac), 100*(eps/float(frac) - 1)))
print("L_8 * eps = %.4f  (h(E8) = 30)" % (47*eps))
print("e-folding times: Ricci bridge 1/eps = %.3f ; heat mixing 1/lambda_1 = %.3f" % (1/eps, 1/lambda1))

print()
print("=== (c) Boltzmann entropy of the heat kernel against the bridge weight, same t grid (v0 = 0) ===")
evals, V = np.linalg.eig(np.array(L, dtype=float)); Vinv = np.linalg.inv(V)
def heat(v0, t):
    return np.real(V @ (np.exp(-t*evals)*Vinv[:, v0]))
ts, ws = run_flow(0.001, 20.0)
print("   t   bridge weight   -N(t) = -sum u log u   log(15) = %.4f" % np.log(15))
for t in [0.5, 1, 2, 5, 10, 20]:
    u = heat(0, t); u = u[u > 1e-300]; N = float(np.sum(u*np.log(u)))
    print("%5.1f   %.6e     %.6f" % (t, ws[int(round(t/0.001))], -N))

print()
print("=== (d) The two saddle equations Ch4 §4.6.7 compares, each solved on BOTH graphs ===")
x = polygen(QQ, 'x'); Pc = B.charpoly(x); Pd = Pc.derivative()
Bc = matrix(ZZ, [[B[i,j] for j in core] for i in core]); Pcc = Bc.charpoly(x); Pcd = Pcc.derivative()
def solve_tr1(Pp, Ppd, lo, hi):          # Tr[(zI - A)^-1] = P'(z)/P(z) = 1, bisection on (lo, hi) above the spectrum
    f = lambda z: float(Ppd(z)/Pp(z)) - 1
    for _ in range(80):
        mid = (lo+hi)/2
        if f(mid) > 0: lo = mid
        else: hi = mid
    return (lo+hi)/2
z_core = solve_tr1(Pcc, Pcd, 4.0, 200.0); z_full = solve_tr1(Pc, Pd, 4.0, 200.0)
print("E1: Tr[(zI - A)^-1] = 1 ->  core (12 vertices): z* = %.6f   full (15 vertices): z* = %.6f   ratio full/core = %.4f" % (z_core, z_full, z_full/z_core))
print("    large-z expansion z ~ n + tr(A)/n + ...: core 12 + 1/12 = %.4f ; full 15 + 4/15 = %.4f" % (12 + 1/12, 15 + 4/15))
resf = lambda b: b*Pd(b)/Pc(b) - n           # Tr[B (bI - B)^-1] on the full graph (notebook 26)
resc = lambda b: b*Pcd(b)/Pcc(b) - 12        # same functional on the core
beta = RealField(200)(137)
for _ in range(30): beta = 137 + RealField(200)(resf(QQ(beta.exact_rational())))
print("E2: Banach map beta -> 137 + Tr[B(beta I - B)^-1] on the full graph: fixed point %.10f  (137 = N_B6 - b is the backbone input)" % float(beta))
print("    the same correction functional on the core at 137: Tr[B_core(137 I - B_core)^-1] = %.6f ; at z_core: %.6f" % (float(resc(QQ(137))), float(resc(QQ(z_core).n(50).exact_rational()) if False else resc(QQ(round(z_core*10**6))/10**6))))
print("    §4.6.7 quotes 137/12.31 = %.4f ~ beta_0 = 11 ; the like-for-like E1 ratio above is %.4f" % (137/12.31, z_full/z_core))

print()
print("=== (e) The integers: 144 = sigma_1 x 36 ; the kinematic-square (double-copy) table of the walk counts ===")
I = identity_matrix(QQ, n); pk = [I, B]
for k in range(2, 7): pk.append(B*pk[-1] - 2*pk[-2])
NB = [pk[k].trace() for k in range(1, 7)]
print("N_Bk =", NB, "; N_B2 = sigma_1*S =", 4*5, "; N_B3 = n_c*Z_B =", 3*6, "; N_B6 = Z_A^2 =", 12**2)
print("kinematic squares: S^2 =", 25, "; Z_B^2 =", 36, "= n_c*Z_A =", 3*12, "; 144 = sigma_1 * 36:", 4*36 == 144)
print("BTV ray (1:4:0:3): n'_0/n_1 = 3 = n_c, n_{1/2}/n_1 = 4 = sigma_1 = tr B:", B.trace() == 4)
print("END 32")
