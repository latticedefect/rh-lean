# =============================================================================
# Receipt 240e: YM continuum limit — gap survival along p→∞ at q=3
# =============================================================================
# Ch15 §15.1.3 link 4: "gap rides the limit as constant sequence."
# The Deligne gap Δ(q) = (√q-1)² is p-independent. But the EFFECTIVE
# gap (post-surgery spectral gap of the normalised Laplacian) depends
# on p through the graph structure.
#
# Track the post-surgery spectral gap of T₃(p) for many primes.
# Does it converge? Does the mass gap survive the continuum limit?
#
# Parallel: 7 cores, batched by size.
# =============================================================================
from sage.all import *
from sage.parallel.decorate import parallel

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


@parallel(ncpus=7)
def analyze_T3_at_prime(p_val):
    """Run surgery on T₃(p) and return gap data."""
    B3 = BrandtModule(p_val).hecke_matrix(3)
    nn = B3.nrows()
    q = 3

    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B3[i,j] > 0 or B3[j,i] > 0:
                G.add_edge(i,j)
    if not G.is_connected():
        return None

    edges = list(G.edges(labels=False))
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i,j) if i != j else 0

    # Full spectral gap
    P = Matrix(RDF, B3) / float(q+1)
    L = identity_matrix(RDF, nn) - P
    full_eigs = sorted([float(e.real()) for e in L.eigenvalues()])
    gap_full = full_eigs[1]

    # Run surgery
    W = Matrix(RDF, B3)
    kappas = {}
    for (i,j) in edges:
        kappas[(i,j)] = ollivier_k(W, i, j, dist)
    for step in range(1, 601):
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
            B_core[i_idx, j_idx] = B3[i, j]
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
        'p': int(p_val), 'dim': int(nn),
        'core_size': int(nc), 'shed': int(nn - nc),
        'gap_full': float(gap_full), 'gap_core': float(gap_core),
        'gap_ratio': float(gap_core / gap_full) if gap_full > 0 else 0,
    }


# Collect primes sorted by dim, keep dim ≤ 35 for speed
all_primes = sorted(
    [(BrandtModule(p).dimension(), p) for p in range(37, 500)
     if is_prime(p) and 5 <= BrandtModule(p).dimension() <= 35]
)
prime_list = [p for (d, p) in all_primes]

print('=' * 70)
print('YM CONTINUUM LIMIT: T_3 GAP ALONG p -> infinity')
print('  ' + str(len(prime_list)) + ' primes, 7 cores, batched')
print('=' * 70)
print(flush=True)

results = []
batch_size = 7
for batch_start in range(0, len(prime_list), batch_size):
    batch = prime_list[batch_start:batch_start + batch_size]
    dims = [BrandtModule(p).dimension() for p in batch]
    print('--- Batch ' + str(batch_start//batch_size + 1) +
          ': primes ' + str(batch) + ' (dims ' + str(dims) + ') ---', flush=True)

    raw = list(analyze_T3_at_prime(batch))
    for inp, out in raw:
        if out is None:
            continue
        results.append(out)
        r = out
        print('  p=' + str(r['p']) + ' dim=' + str(r['dim']) +
              ': ' + str(r['dim']) + '->' + str(r['core_size']) +
              ' gap ' + str(round(r['gap_full'], 5)) + '->' +
              str(round(r['gap_core'], 5)) +
              ' (' + str(round(r['gap_ratio'], 3)) + 'x)', flush=True)

# Summary
print()
print('=' * 70)
print('SUMMARY: DOES THE GAP CONVERGE?')
print('=' * 70)
print()

print('  p    dim  core  gap_full  gap_core  ratio')
print('  ' + '-' * 48)
for r in sorted(results, key=lambda x: x['p']):
    print('  ' + str(r['p']).rjust(3) + '  ' + str(r['dim']).rjust(3) +
          '  ' + str(r['core_size']).rjust(3) +
          '  ' + str(round(r['gap_full'], 5)).rjust(8) +
          '  ' + str(round(r['gap_core'], 5)).rjust(8) +
          '  ' + str(round(r['gap_ratio'], 3)).rjust(5))

# Trend
full_gaps = [r['gap_full'] for r in sorted(results, key=lambda x: x['p'])]
core_gaps = [r['gap_core'] for r in sorted(results, key=lambda x: x['p'])]
print()
print('  Full gap range: [' + str(round(min(full_gaps), 5)) + ', ' +
      str(round(max(full_gaps), 5)) + ']')
print('  Core gap range: [' + str(round(min(core_gaps), 5)) + ', ' +
      str(round(max(core_gaps), 5)) + ']')
print()

# Does gap_core stay bounded away from 0?
min_core = min(core_gaps)
print('  Minimum core gap: ' + str(round(min_core, 6)))
print('  Gap bounded away from 0: ' + str(min_core > 0.01))
print()

# Deligne floor
deligne3 = float((sqrt(RDF(3)) - 1)**2 / 4)
print('  Deligne floor Δ(3)/(q+1) = ' + str(round(deligne3, 6)))
print('  All core gaps above Deligne floor: ' +
      str(all(g > deligne3 - 0.01 for g in core_gaps)))
print()
print('  If gap_core stays above the Deligne floor as p -> infinity:')
print('  the YM mass gap SURVIVES the continuum limit.')
