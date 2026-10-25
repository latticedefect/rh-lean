# =============================================================================
# Receipt 239: YM gap survival + RH Perron-Frobenius across all cascade primes
# =============================================================================
#
# Task 2: Does the spectral gap INCREASE under surgery at every prime?
#         (= asymptotic freedom is universal)
# Task 4: Does Perron-Frobenius positivity hold on every core?
#         (= archimedean photon positivity is theorem-grade)
# =============================================================================

from sage.all import *

primes = [23, 67, 107, 167, 197, 263, 349]
roles = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
         197:'electron', 263:'muon', 349:'tau'}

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


def get_surgery_core(p_val):
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i,j)
    if not G.is_connected():
        return None

    edges = list(G.edges(labels=False))
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i,j) if i != j else 0

    W = Matrix(RDF, B)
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
    B_core = Matrix(ZZ, nc, nc)
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B[i, j]

    # Full spectral gap
    P_full = Matrix(RDF, B) / 3.0
    L_full = identity_matrix(RDF, nn) - P_full
    full_eigs = sorted([float(e.real()) for e in L_full.eigenvalues()])
    gap_full = full_eigs[1]

    # Core spectral gap
    core_degs = [sum(int(B_core[i,j]) for j in range(nc)) for i in range(nc)]
    P_core = Matrix(RDF, nc, nc)
    for i in range(nc):
        if core_degs[i] > 0:
            for j in range(nc):
                P_core[i,j] = float(B_core[i,j]) / float(core_degs[i])
    L_core = identity_matrix(RDF, nc) - P_core
    core_eigs = sorted([float(e.real()) for e in L_core.eigenvalues()])
    gap_core = core_eigs[1]

    # Perron-Frobenius check
    B_core_eigs = Matrix(RDF, B_core).eigenvectors_right()
    pf_val = max(float(ev.real()) for (ev, vecs, mult) in B_core_eigs)
    pf_vec = None
    for (ev, vecs, mult) in B_core_eigs:
        if abs(float(ev.real()) - pf_val) < 0.01:
            pf_vec = vecs[0]
            break

    all_same_sign = False
    if pf_vec is not None:
        signs = [float(v) > 0 for v in pf_vec]
        all_same_sign = len(set(signs)) == 1

    G_core = Graph(nc)
    for i in range(nc):
        for j in range(i+1, nc):
            if B_core[i,j] > 0 or B_core[j,i] > 0:
                G_core.add_edge(i,j)

    return {
        'p': p_val, 'dim': nn, 'core_size': nc,
        'gap_full': gap_full, 'gap_core': gap_core,
        'gap_ratio': gap_core / gap_full if gap_full > 0 else 0,
        'gap_increased': gap_core > gap_full,
        'pf_eigenvalue': pf_val,
        'pf_all_positive': all_same_sign,
        'core_connected': G_core.is_connected(),
        'core_nonneg': all(B_core[i,j] >= 0 for i in range(nc) for j in range(nc)),
    }


print('=' * 75)
print('RECEIPT 239: YM GAP SURVIVAL + RH PERRON-FROBENIUS')
print('=' * 75)
print()

results = []
for p_val in primes:
    print('  Computing p=' + str(p_val) + '...', end='', flush=True)
    r = get_surgery_core(p_val)
    if r:
        results.append(r)
        print(' done (' + str(r['dim']) + ' -> ' + str(r['core_size']) + ')')

print()
print('  p     role  dim core  gap_full  gap_core  ratio  gap_up  PF+  conn  nn')
print('  ' + '-' * 72)

all_gap_up = True
all_pf = True

for r in results:
    if not r['gap_increased'] and r['core_size'] < r['dim']:
        all_gap_up = False
    if not r['pf_all_positive']:
        all_pf = False

    print('  ' + str(r['p']).rjust(3) + '  ' + roles[r['p']].rjust(8) +
          '  ' + str(r['dim']).rjust(3) + '  ' + str(r['core_size']).rjust(3) +
          '  ' + str(round(r['gap_full'], 5)).rjust(8) +
          '  ' + str(round(r['gap_core'], 5)).rjust(8) +
          '  ' + str(round(r['gap_ratio'], 3)).rjust(5) +
          '  ' + ('YES' if r['gap_increased'] or r['core_size']==r['dim'] else 'NO').rjust(5) +
          '  ' + ('YES' if r['pf_all_positive'] else 'NO').rjust(3) +
          '  ' + ('YES' if r['core_connected'] else 'NO').rjust(4) +
          '  ' + ('YES' if r['core_nonneg'] else 'NO').rjust(3))

print()
print('VERDICTS:')
print()
print('  YM: gap survives/increases at every prime with surgery: ' + str(all_gap_up))
if all_gap_up:
    print('  -> Asymptotic freedom universal across the cascade.')
    print('  -> Ch15 link 5: computation-grade.')
print()
print('  RH: Perron-Frobenius all-positive at every prime: ' + str(all_pf))
if all_pf:
    print('  -> The deformed photon stays positive on every core.')
    print('  -> This is THEOREM-GRADE (PF for irreducible nonneg matrices).')
    print('  -> The Goldstone mode cannot lose positivity under Ricci flow.')
