# =============================================================================
# Receipt 238i: Quarks as orbit-b on Miller planes — (4,4,4) coloring
# =============================================================================
from sage.all import *
from itertools import product as iprod

B = BrandtModule(167).hecke_matrix(2)
n = 15
phi = (1 + sqrt(RDF(5))) / 2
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

print('QUARKS AND MILLER PLANES ON THE 12-CORE')
print()
print('Chromatic number: ' + str(G_core.chromatic_number()))
print()

# Find all (4,4,4) colorings
count_444 = 0
example_444 = None
for coloring in iprod(range(3), repeat=nc):
    valid = True
    for (i, j) in G_core.edges(labels=False):
        if coloring[i] == coloring[j]:
            valid = False
            break
    if not valid:
        continue
    s = sorted([sum(1 for x in coloring if x == c) for c in range(3)])
    if s == [4, 4, 4]:
        count_444 += 1
        if example_444 is None:
            example_444 = coloring

print('(4,4,4) colorings: ' + str(count_444) + ' total, ' + str(count_444 // 6) + ' up to perm')
print()

if example_444:
    for c in range(3):
        verts = sorted([core[i] for i in range(nc) if example_444[i] == c])
        print('  Plane ' + str(c) + ': ' + str(verts))

    planes = [None] * nc
    for i in range(nc):
        planes[i] = example_444[i]

    inter = [[0,0,0],[0,0,0],[0,0,0]]
    for (i,j) in G_core.edges(labels=False):
        if planes[i] != planes[j]:
            inter[planes[i]][planes[j]] += 1
            inter[planes[j]][planes[i]] += 1

    pairwise = [inter[0][1], inter[0][2], inter[1][2]]
    print()
    print('Inter-plane edges: P0-P1=' + str(pairwise[0]) +
          ' P0-P2=' + str(pairwise[1]) + ' P1-P2=' + str(pairwise[2]) +
          ' total=' + str(sum(pairwise)))
    print()

    # Orbit-b localization on planes
    print('ORBIT-b WEIGHT PER PLANE:')
    eig_data = Matrix(RDF, B).eigenvectors_right()
    for (ev, vecs, mult) in sorted(eig_data, key=lambda x: x[0].real()):
        e = float(ev.real())
        if abs(e - 3) < 0.01: continue
        if abs(abs(e) - float(phi)) < 0.02 or abs(abs(e) - float(1/phi)) < 0.02: continue
        v = vecs[0]
        total = sum(float(v[i])**2 for i in range(n))
        w = [0, 0, 0]
        for i in range(nc):
            w[example_444[i]] += float(v[core[i]])**2 / total
        print('  lambda=' + str(round(e, 4)).rjust(8) +
              ': P0=' + str(round(w[0], 3)) + ' P1=' + str(round(w[1], 3)) +
              ' P2=' + str(round(w[2], 3)))
