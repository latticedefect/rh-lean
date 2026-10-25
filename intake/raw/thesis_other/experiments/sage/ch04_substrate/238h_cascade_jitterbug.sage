# =============================================================================
# Receipt 238h: Does the core compress further? The two-phase flow.
# Run iterated surgery on every cascade + particle prime.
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

def run_surgery(B_mat):
    nn = B_mat.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B_mat[i,j] > 0 or B_mat[j,i] > 0:
                G.add_edge(i,j)
    if not G.is_connected():
        return None, None, 'disconnected'
    edges = list(G.edges(labels=False))
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i,j) if i != j else 0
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
    shed = sorted([v for c in comps[1:] for v in c])
    k_vals = list(kappas.values()) if kappas else [0]
    breathing = max(k_vals) > 0.01 and min(k_vals) < -0.01
    status = 'breathing' if len(shed) == 0 and breathing else ('compressed' if len(shed) > 0 else 'static')
    return core, shed, status

primes = [23, 67, 107, 167, 197, 263, 349]
roles = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
         197:'electron', 263:'muon', 349:'tau'}

print('THE CASCADE COMPRESSION — TWO-PHASE FLOW')
print()
for p_val in primes:
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    print('p=' + str(p_val) + ' (' + roles[p_val] + ', dim ' + str(nn) + '):')
    current = Matrix(ZZ, B)
    level = 0
    sizes = [nn]
    while True:
        level += 1
        cn = current.nrows()
        if cn <= 2:
            print('  Level ' + str(level) + ': dim ' + str(cn) + ' too small')
            break
        core, shed, status = run_surgery(current)
        if core is None:
            print('  Level ' + str(level) + ': failed')
            break
        sizes.append(len(core))
        print('  Level ' + str(level) + ': ' + str(cn) + ' -> ' + str(len(core)) +
              ' + ' + str(cn - len(core)) + '  [' + status + ']')
        if cn - len(core) == 0:
            print('  STABLE — breathing (= EM jitterbug)')
            break
        B_sub = Matrix(ZZ, len(core), len(core))
        for i_idx, i in enumerate(core):
            for j_idx, j in enumerate(core):
                B_sub[i_idx, j_idx] = current[i, j]
        current = B_sub
    print('  Chain: ' + ' -> '.join(str(s) for s in sizes))
    print()
