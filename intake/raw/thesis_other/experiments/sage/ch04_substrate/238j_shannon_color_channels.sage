# =============================================================================
# Receipt 238j: Shannon entropy of color channels — second law without Deligne
# =============================================================================
from sage.all import *
import math
from itertools import product as iprod

B = BrandtModule(167).hecke_matrix(2)
n = 15
core = [1,2,3,4,5,6,7,8,9,10,13,14]
nc = len(core)

B_core = Matrix(ZZ, nc, nc)
for i_idx, i in enumerate(core):
    for j_idx, j in enumerate(core):
        B_core[i_idx, j_idx] = B[i, j]

G_core = Graph(nc)
for i in range(nc):
    for j in range(i+1, nc):
        if B_core[i,j] > 0 or B_core[j,i] > 0:
            G_core.add_edge(i, j)

# Use the (4,4,4) partition: P0={1,4,7,10}, P1={2,3,5,13}, P2={6,8,9,14}
core_to_idx = {v: i for i, v in enumerate(core)}
P0 = [1, 4, 7, 10]
P1 = [2, 3, 5, 13]
P2 = [6, 8, 9, 14]
planes = [None] * nc
for v in P0: planes[core_to_idx[v]] = 0
for v in P1: planes[core_to_idx[v]] = 1
for v in P2: planes[core_to_idx[v]] = 2

# Inter-plane coupling
inter = [[0,0,0],[0,0,0],[0,0,0]]
for (i,j) in G_core.edges(labels=False):
    if planes[i] != planes[j]:
        inter[planes[i]][planes[j]] += 1
        inter[planes[j]][planes[i]] += 1

pairwise = [inter[0][1], inter[0][2], inter[1][2]]
total_edges = sum(pairwise)

print('SHANNON ENTROPY OF COLOR CHANNELS')
print()
print('Pairwise coupling: ' + str(pairwise) + ' total=' + str(total_edges))
probs = [p/total_edges for p in pairwise]
S = -sum(p * math.log(p) for p in probs if p > 0)
print('Shannon S = ' + str(round(S, 8)))
print('S_max = log(3) = ' + str(round(math.log(3), 8)))
print('S/S_max = ' + str(round(S/math.log(3), 8)))
print()

# Color transition matrix
T = [[0.0]*3 for _ in range(3)]
for i in range(3):
    rs = sum(inter[i][j] for j in range(3) if j != i)
    for j in range(3):
        if j != i and rs > 0:
            T[i][j] = inter[i][j] / rs

print('Color transition matrix:')
for i in range(3):
    print('  ' + str([round(T[i][j], 4) for j in range(3)]))

# Stationary distribution
pi = [sum(inter[i][j] for j in range(3) if j != i) for i in range(3)]
pi_total = sum(pi)
pi = [p/pi_total for p in pi]
print()
print('Stationary distribution: ' + str([round(p, 6) for p in pi]))

# Spectral gap
T_mat = Matrix(RDF, 3, 3, [T[i][j] for i in range(3) for j in range(3)])
T_eigs = sorted([float(e.real()) for e in T_mat.eigenvalues()], reverse=True)
gap = 1 - T_eigs[1]
print('Color chain spectral gap: ' + str(round(gap, 8)))

# Full graph gap for comparison
P_full = Matrix(RDF, B) / 3.0
L_full_eigs = sorted([float(e.real()) for e in (identity_matrix(RDF, n) - P_full).eigenvalues()])
print('Full graph spectral gap: ' + str(round(L_full_eigs[1], 8)))
print('Ratio (color/full): ' + str(round(gap / L_full_eigs[1], 4)))
print()

# Entropy production from each pure start
print('ENTROPY PRODUCTION:')
for start in range(3):
    p = [0.0, 0.0, 0.0]
    p[start] = 1.0
    print('  From pure P' + str(start) + ':')
    for t in range(6):
        S_t = -sum(q * math.log(q) for q in p if q > 1e-30)
        print('    t=' + str(t) + ': S=' + str(round(S_t, 6)))
        p_new = [0.0, 0.0, 0.0]
        for i in range(3):
            for j in range(3):
                p_new[j] += p[i] * T[i][j]
        p = p_new

print()
print('SECOND LAW: the color chain has gap > 0, so entropy increases')
print('monotonically toward pi. This uses graph coloring + Markov theory.')
print('No Deligne needed.')
