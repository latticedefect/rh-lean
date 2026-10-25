# =============================================================================
# Receipt 240b: Ricci flow surgery on ALL four condensates T_q(167)
# Do all four forces produce the same IR geometry?
# =============================================================================
from sage.all import *

def ollivier_k(W, i, j, dist):
    nn = W.nrows()
    di = sum(W[i,k] for k in range(nn))
    dj = sum(W[j,k] for k in range(nn))
    if di < 1e-15 or dj < 1e-15: return 0.0
    mi = [float(W[i,k])/float(di) for k in range(nn)]
    mj = [float(W[j,k])/float(dj) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mi[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mj[b])
    p.solve()
    return 1.0 - p.get_objective_value() / dist[(i,j)]

def run_surgery(B_mat, dt=0.05, max_steps=800):
    nn = B_mat.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B_mat[i,j] > 0 or B_mat[j,i] > 0:
                G.add_edge(i,j)
    if not G.is_connected():
        return None
    edges = list(G.edges(labels=False))
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i,j) if i != j else 0
    W = Matrix(RDF, B_mat)
    kappas = {}
    for (i,j) in edges:
        kappas[(i,j)] = ollivier_k(W, i, j, dist)
    for step in range(1, max_steps+1):
        tb = sum(W[i,j] for (i,j) in edges if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            W[ii,jj] *= max(1e-10, 1.0 - dt*kap)
            W[jj,ii] *= max(1e-10, 1.0 - dt*kap)
        ta = sum(W[i,j] for (i,j) in edges if W[i,j] > 1e-30)
        if ta > 1e-15:
            s = tb/ta
            for ii in range(nn):
                for jj in range(nn):
                    W[ii,jj] *= s
        if step % 50 == 0:
            nk = {}
            for (i,j) in edges:
                if W[i,j] > 1e-15:
                    nk[(i,j)] = ollivier_k(W, i, j, dist)
            kappas = nk
    mx = max(W[i,j] for (i,j) in edges)
    G2 = Graph(nn)
    for (i,j) in edges:
        if W[i,j] >= mx*1e-6:
            G2.add_edge(i,j)
    comps = sorted(G2.connected_components(), key=lambda c: -len(c))
    core = sorted(comps[0])
    shed = sorted([v for c in comps[1:] for v in c])
    # Core submatrix
    nc = len(core)
    B_core = Matrix(ZZ, nc, nc)
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B_mat[i, j]
    return {
        'core': core, 'shed': shed,
        'core_size': nc, 'shed_size': len(shed),
        'core_det': int(B_core.det()),
        'core_trace': int(B_core.trace()),
    }

print('=' * 70)
print('FOUR CONDENSATES UNDER RICCI FLOW SURGERY AT p=167')
print('Do all four forces produce the same IR geometry?')
print('=' * 70)
print()

for q in [2, 3, 5, 7]:
    Bq = BrandtModule(167).hecke_matrix(q)
    nn = Bq.nrows()
    reg = max(set([sum(int(Bq[i,j]) for j in range(nn)) for i in range(nn)]))

    print('q=' + str(q) + ' (' + ['','','EM','strong','','weak','','gravity'][q] +
          '): ' + str(reg) + '-regular on ' + str(nn) + ' vertices')

    r = run_surgery(Bq)
    if r is None:
        print('  FAILED')
        continue

    print('  Surgery: ' + str(nn) + ' -> ' + str(r['core_size']) + ' + ' + str(r['shed_size']))
    print('  Core vertices: ' + str(r['core']))
    print('  Shed vertices: ' + str(r['shed']))
    print('  Core det: ' + str(r['core_det']))
    print('  Core trace: ' + str(r['core_trace']))
    print()

# Compare cores
print('=' * 70)
print('DO THE CORES MATCH?')
print('=' * 70)
print()

cores = {}
for q in [2, 3, 5, 7]:
    Bq = BrandtModule(167).hecke_matrix(q)
    r = run_surgery(Bq)
    if r:
        cores[q] = set(r['core'])

for q1 in [2, 3, 5, 7]:
    for q2 in [2, 3, 5, 7]:
        if q1 < q2 and q1 in cores and q2 in cores:
            overlap = cores[q1] & cores[q2]
            union = cores[q1] | cores[q2]
            jaccard = len(overlap) / len(union) if union else 0
            print('  T_' + str(q1) + ' ∩ T_' + str(q2) + ': ' +
                  str(len(overlap)) + '/' + str(len(cores[q1])) + ' and ' +
                  str(len(overlap)) + '/' + str(len(cores[q2])) +
                  '  (Jaccard=' + str(round(jaccard, 3)) + ')')
            if overlap != cores[q1] and overlap != cores[q2]:
                only1 = cores[q1] - cores[q2]
                only2 = cores[q2] - cores[q1]
                print('    Only T_' + str(q1) + ': ' + str(sorted(only1)))
                print('    Only T_' + str(q2) + ': ' + str(sorted(only2)))

print()
common_core = cores.get(2, set())
for q in [3, 5, 7]:
    if q in cores:
        common_core = common_core & cores[q]
print('Common core (all four forces): ' + str(sorted(common_core)) +
      ' (size ' + str(len(common_core)) + ')')
