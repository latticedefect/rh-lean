"""
172_matter_density_from_gas_occupations_vs_ollivier_curvature.sage — 2026-09-07.
Registered before the run. Ch11 §11.6.8d: the per-vertex probe G(v) vs T(v) with T(v) = sum_cusp (3 - lam) psi(v)^2 is
degenerate (T = 3 - S_vv). Here the density is the gas: T_u(v) = [uS(I - uS)^{-1}]_vv = sum_a n_a(u) psi_a(v)^2 with
n_a = u lam_a/(1 - u lam_a) the occupation of mode a (receipt 04_substrate/sage/67), S = D^{-1/2} B D^{1/2} symmetric,
evaluated at u = alpha = 1/137.036, u_mu = phi^{-n*_mu}, u_tau = phi^{-n*_tau}, and u = 0.30 (near the photon pole 1/3).
Curvature: Ollivier kappa(u,v) = 1 - W_1(mu_u, mu_v) with mu_u(w) = B[u,w]/3 (script 07's convention), W_1 by LP on the
BFS graph distance; R(v) = sum_{w != v} B[v,w] kappa(v,w) (multiplicity-weighted) and R_1(v) unweighted; G(v) = R(v) - <R>/2.
Test registered: Pearson r between T_u(v) and R(v) over the 15 cells, against the degenerate density 3 - S_vv. Threshold
for 'a signal': |r| > 0.5 at the lepton u's. No sign predicted.
Outputs: _out/172_*.txt / .json
"""
import json, os
import numpy as np
from scipy.optimize import linprog
os.makedirs('_out', exist_ok=True)
out = open('_out/172_matter_density_from_gas_occupations_vs_ollivier_curvature.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
BM = BrandtModule(167); B = BM.hecke_matrix(2).change_ring(ZZ); n = B.nrows()
w = [QQ(x) for x in BM.monodromy_weights()]           # proportional to 1/|Aut|
# symmetrised S = D^{-1/2} B D^{1/2}; check symmetry with the module's weights
Dh = diagonal_matrix(RDF, [float(x)**0.5 for x in w]); Dhi = diagonal_matrix(RDF, [float(x)**-0.5 for x in w])
Sm = Dhi * B.change_ring(RDF) * Dh
sym_err = max(abs(Sm[i,j] - Sm[j,i]) for i in range(n) for j in range(n))
P('symmetrisation error with monodromy weights:', sym_err)
Sm = (Sm + Sm.transpose())/2
ev, V = np.linalg.eigh(np.array(Sm.numpy()))
P('eigenvalues:', ', '.join('%.4f' % e for e in ev))
# BFS distances on the support of B (loops ignored)
adj = [[j for j in range(n) if j != i and B[i,j] > 0] for i in range(n)]
dist = [[10**6]*n for _ in range(n)]
for s in range(n):
    dist[s][s] = 0; frontier = [s]
    while frontier:
        nxt = []
        for x in frontier:
            for y in adj[x]:
                if dist[s][y] > dist[s][x] + 1: dist[s][y] = dist[s][x] + 1; nxt.append(y)
        frontier = nxt
def W1(mu, nu):
    N = n*n; c = np.array([float(dist[i][j]) for i in range(n) for j in range(n)])
    A = np.zeros((2*n, N)); b = np.zeros(2*n)
    for i in range(n):
        for j in range(n):
            A[i, i*n+j] = 1; A[n+j, i*n+j] = 1
        b[i] = mu[i]; b[n+i] = nu[i]
    r = linprog(c, A_eq=A, b_eq=b, bounds=[(0,None)]*N, method='highs'); assert r.success; return r.fun
mu = [np.array([float(B[i,j])/3 for j in range(n)]) for i in range(n)]
kappa = {}
for i in range(n):
    for j in adj[i]:
        if j > i: kappa[(i,j)] = kappa[(j,i)] = 1 - W1(mu[i], mu[j])
R = np.array([sum(float(B[v,wv])*kappa[(v,wv)] for wv in adj[v]) for v in range(n)])
R1 = np.array([sum(kappa[(v,wv)] for wv in adj[v]) for v in range(n)])
G = R - R.mean()/2
P('per-vertex R(v) (multiplicity-weighted):', ', '.join('%.3f' % x for x in R))
P('per-vertex R_1(v) (unweighted):        ', ', '.join('%.3f' % x for x in R1))
Svv = np.array([float(B[v,v]) for v in range(n)])
def density(u):
    M = np.eye(n) - u*np.array(Sm.numpy()); Tm = u*np.array(Sm.numpy()) @ np.linalg.inv(M)
    return np.diag(Tm)
phi = (1+5**0.5)/2
us = {'alpha 1/137.036': 1/137.035999084, 'muon phi^-n*': phi**(-11.07952565046654), 'tau phi^-n*': phi**(-16.94470160162334), 'u = 0.30 (near the pole 1/3)': 0.30, 'u = 0.10': 0.10}
def pear(a, b): return float(np.corrcoef(a, b)[0,1])
P('\ndegenerate density 3 - S_vv:', ', '.join('%.0f' % x for x in 3 - Svv), '  r(T, R) = %.3f  r(T, R_1) = %.3f' % (pear(3-Svv, R), pear(3-Svv, R1)))
J['R'] = [float(x) for x in R]; J['R1'] = [float(x) for x in R1]; J['rows'] = {}
for label, u in us.items():
    Tu = density(u); occ_total = Tu.sum()
    P('u = %-30s total occupation %.6f  r(T,R) = %+.3f  r(T,R_1) = %+.3f  r(T,G) = %+.3f  r(T, 3-S_vv) = %+.3f  r(T, deg) = %+.3f' % (label, occ_total, pear(Tu, R), pear(Tu, R1), pear(Tu, G), pear(Tu, 3-Svv), pear(Tu, np.array([len(a) for a in adj]))))
    P('    T(v):', ', '.join('%.5f' % x for x in Tu))
    J['rows'][label] = {'u': float(u), 'T': [float(x) for x in Tu], 'r_T_R': pear(Tu, R), 'r_T_R1': pear(Tu, R1), 'r_T_G': pear(Tu, G), 'r_T_Svv': pear(Tu, 3-Svv)}
# Control: the same with the cuspidal-only density (photon removed)
P('\ncontrol: cuspidal-only density (photon mode projected out) at u_mu:')
idx = [k for k in range(n) if abs(ev[k] - 3) > 1e-9]
u = us['muon phi^-n*']
Tc = np.array([sum(u*ev[k]/(1-u*ev[k]) * V[v,k]**2 for k in idx) for v in range(n)])
P('    r(T_cusp, R) = %+.3f  r(T_cusp, R_1) = %+.3f  r(T_cusp, 3-S_vv) = %+.3f' % (pear(Tc, R), pear(Tc, R1), pear(Tc, 3-Svv)))
J['control_cusp_mu'] = {'r_T_R': pear(Tc, R), 'r_T_R1': pear(Tc, R1)}
json.dump(J, open('_out/172_matter_density_from_gas_occupations_vs_ollivier_curvature.json', 'w'), indent=1); out.close()
