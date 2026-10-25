# =============================================================================
# Receipt 240c: Gap ratio under surgery — does it give the color factor?
# =============================================================================
#
# Ch15 §15.2.1: Δ(T₃)/Δ(T₂) = 0.635/0.361 ≈ √3 = √n_c (1.7% off).
# The Ricci flow adds: the gap INCREASES under surgery.
# Question: does the gap-increase ratio at T₃ vs T₂ give √n_c?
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

def get_gaps(B_mat, q):
    """Get full and post-surgery spectral gaps for T_q."""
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

    # Full spectral gap
    P = Matrix(RDF, B_mat) / float(q+1)
    L = identity_matrix(RDF, nn) - P
    full_eigs = sorted([float(e.real()) for e in L.eigenvalues()])
    gap_full = full_eigs[1]

    # Run surgery
    W = Matrix(RDF, B_mat)
    kappas = {}
    for (i,j) in edges:
        kappas[(i,j)] = ollivier_k(W, i, j, dist)
    for step in range(1, 801):
        tb = sum(W[i,j] for (i,j) in edges if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            W[ii,jj] *= max(1e-10, 1.0 - 0.05*kap)
            W[jj,ii] *= max(1e-10, 1.0 - 0.05*kap)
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
    nc = len(core)

    # Core spectral gap
    B_core = Matrix(ZZ, nc, nc)
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B_mat[i, j]
    core_degs = [sum(int(B_core[i,j]) for j in range(nc)) for i in range(nc)]
    P_core = Matrix(RDF, nc, nc)
    for i in range(nc):
        if core_degs[i] > 0:
            for j in range(nc):
                P_core[i,j] = float(B_core[i,j]) / float(core_degs[i])
    L_core = identity_matrix(RDF, nc) - P_core
    core_eigs = sorted([float(e.real()) for e in L_core.eigenvalues()])
    gap_core = core_eigs[1]

    return {
        'q': q, 'core_size': nc, 'shed': nn - nc,
        'gap_full': gap_full, 'gap_core': gap_core,
        'gap_ratio': gap_core / gap_full if gap_full > 0 else 0,
        'deligne_gap': float((sqrt(RDF(q)) - 1)**2),
    }

print('GAP RATIOS UNDER SURGERY: THE COLOR FACTOR')
print()

results = {}
for q in [2, 3, 5, 7]:
    Bq = BrandtModule(167).hecke_matrix(q)
    print('  Computing q=' + str(q) + '...', end='', flush=True)
    r = get_gaps(Bq, q)
    results[q] = r
    print(' done (core ' + str(r['core_size']) + ', gap ' +
          str(round(r['gap_full'], 5)) + ' -> ' + str(round(r['gap_core'], 5)) +
          ', ratio ' + str(round(r['gap_ratio'], 4)) + ')')

print()
print('SUMMARY:')
print()
print('  q  force     core  Δ(q)     gap_full  gap_core  increase')
print('  ' + '-' * 60)
for q in [2, 3, 5, 7]:
    r = results[q]
    force = ['','','EM','strong','','weak','','gravity'][q]
    print('  ' + str(q) + '  ' + force.ljust(10) + str(r['core_size']).rjust(3) +
          '  ' + str(round(r['deligne_gap'], 4)).rjust(6) +
          '  ' + str(round(r['gap_full'], 5)).rjust(8) +
          '  ' + str(round(r['gap_core'], 5)).rjust(8) +
          '  ' + str(round(r['gap_ratio'], 4)).rjust(7) + 'x')

# Gap ratios between forces
print()
print('INTER-FORCE GAP RATIOS:')
print()
for label, num, den in [
    ('Δ_strong/Δ_EM (Deligne)', results[3]['deligne_gap'], results[2]['deligne_gap']),
    ('gap_full(3)/gap_full(2)', results[3]['gap_full'], results[2]['gap_full']),
    ('gap_core(3)/gap_core(2)', results[3]['gap_core'], results[2]['gap_core']),
    ('increase(3)/increase(2)', results[3]['gap_ratio'], results[2]['gap_ratio']),
]:
    ratio = num/den if den > 0 else 0
    print('  ' + label + ' = ' + str(round(ratio, 6)))

print()
print('  √n_c = √3 = ' + str(round(float(sqrt(RDF(3))), 6)))
print()

# The increase ratios
print('GAP INCREASE RATIOS:')
for q in [2, 3, 5, 7]:
    r = results[q]
    print('  q=' + str(q) + ': gap increases ' + str(round(r['gap_ratio'], 4)) +
          'x under surgery')
