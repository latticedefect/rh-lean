# =============================================================================
# Receipt 237: Does discrete Ricci flow detect arithmetic?
# Batched parallel — 7 primes at a time, sorted small→large, print per batch.
# =============================================================================

from sage.all import *
from sage.parallel.decorate import parallel
from collections import Counter
import sys

def ollivier_curvature(W_mat, i, j, dist_cache):
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0:
        return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn))
    deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        p.solve()
        return 1.0 - p.get_objective_value() / d_ij
    except Exception:
        return 0.0


@parallel(ncpus=7)
def analyze_prime(p_val):
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None

    edges_list = list(G.edges(labels=False))
    dist_cache = {}
    for i in range(nn):
        for j in range(nn):
            dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

    W = Matrix(RDF, B)
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature(W, i, j, dist_cache)

    for step in range(1, 1501):
        total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            W[ii,jj] *= max(1e-10, 1.0 - 0.05 * kap)
            W[jj,ii] *= max(1e-10, 1.0 - 0.05 * kap)
        total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(nn):
                for jj in range(nn):
                    W[ii,jj] *= s
        if step % 50 == 0:
            new_kappas = {}
            for (i,j) in edges_list:
                if W[i,j] > 1e-15:
                    new_kappas[(i,j)] = ollivier_curvature(W, i, j, dist_cache)
            kappas = new_kappas

    max_w = max(W[i,j] for (i,j) in edges_list)
    threshold = max_w * 1e-6
    G_cut = Graph(nn)
    for (i,j) in edges_list:
        if W[i,j] >= threshold:
            G_cut.add_edge(i, j)
    components = sorted(G_cut.connected_components(), key=lambda c: -len(c))
    core = sorted(components[0])
    shed = sorted([v for c in components[1:] for v in c])

    vertex_data = []
    for v in range(nn):
        sdeg = sum(1 for j in range(nn) if j != v and (B[v,j] > 0 or B[j,v] > 0))
        diag = int(B[v,v])
        max_mo = max((int(B[v,j]) for j in range(nn) if j != v), default=0)
        max_mi = max((int(B[j,v]) for j in range(nn) if j != v), default=0)
        is_pendant = sdeg <= 1
        has_sl = diag > 0
        has_me = max_mo > 1 or max_mi > 1
        if has_sl and is_pendant: vtype = 'sl-pendant'
        elif has_sl: vtype = 'sl-hub'
        elif has_me and is_pendant: vtype = 'me-pendant'
        elif is_pendant: vtype = 'pendant'
        elif has_me: vtype = 'me-hub'
        else: vtype = 'generic'
        vertex_data.append((v, vtype, v in shed))

    return {
        'p': int(p_val), 'dim': int(nn),
        'n_shed': len(shed), 'vertex_data': vertex_data,
    }


# ── Collect primes sorted by dim ─────────────────────────────────────────────
all_primes = sorted(
    [(BrandtModule(p).dimension(), p) for p in range(37, 600)
     if is_prime(p) and 5 <= BrandtModule(p).dimension() <= 45]
)
prime_list = [p for (d, p) in all_primes]

print("=" * 70)
print(f"RECEIPT 237: {len(prime_list)} primes, batches of 7, sorted by dim")
print("=" * 70, flush=True)

# ── Run in batches of 7 ─────────────────────────────────────────────────────
type_shed = Counter()
type_total = Counter()
all_results = []

batch_size = 7
for batch_start in range(0, len(prime_list), batch_size):
    batch = prime_list[batch_start:batch_start + batch_size]
    dims = [BrandtModule(p).dimension() for p in batch]
    print(f"\n--- Batch {batch_start//batch_size + 1}: primes {batch} (dims {dims}) ---",
          flush=True)

    raw = list(analyze_prime(batch))

    for inp, out in raw:
        if out is None:
            continue
        all_results.append(out)
        p = out['p']
        shed_types = [vt for (v, vt, s) in out['vertex_data'] if s]
        for (v, vt, s) in out['vertex_data']:
            type_total[vt] += 1
            if s:
                type_shed[vt] += 1

        if out['n_shed'] > 0:
            print(f"  p={p:3d} dim={out['dim']:2d}: shed {out['n_shed']} → {shed_types}",
                  flush=True)
        else:
            print(f"  p={p:3d} dim={out['dim']:2d}: no surgery", flush=True)

# ── Aggregate ────────────────────────────────────────────────────────────────
print()
print("=" * 70)
print("AGGREGATE")
print("=" * 70)
total_shed = sum(type_shed.values())
total_verts = sum(type_total.values())
print(f"Vertices: {total_verts}, shed: {total_shed}")
print()
print(f"  {'type':>15} {'shed':>5} {'total':>5} {'rate':>8}")
print(f"  {'-'*38}")
for vtype in sorted(type_total.keys()):
    s = type_shed[vtype]
    t = type_total[vtype]
    r = s / t if t > 0 else 0
    bar = '█' * int(r * 30)
    print(f"  {vtype:>15} {s:5d} {t:5d} {r:8.1%}  {bar}")

# ── Verdict ──────────────────────────────────────────────────────────────────
print()
print("=" * 70)
print("VERDICT")
print("=" * 70)
pendant_s = sum(type_shed.get(t, 0) for t in ['sl-pendant','me-pendant','pendant'])
pendant_t = sum(type_total.get(t, 0) for t in ['sl-pendant','me-pendant','pendant'])
other_s = sum(type_shed.get(t, 0) for t in ['sl-hub','me-hub','generic'])
other_t = sum(type_total.get(t, 0) for t in ['sl-hub','me-hub','generic'])

print(f"  Pendant shed rate: {pendant_s}/{pendant_t} = {pendant_s/max(pendant_t,1):.1%}")
print(f"  Non-pendant shed rate: {other_s}/{other_t} = {other_s/max(other_t,1):.1%}")

for t in ['sl-pendant','me-pendant','pendant']:
    s = type_shed.get(t, 0)
    tot = type_total.get(t, 0)
    print(f"    {t:>15}: {s}/{tot} = {s/max(tot,1):.1%}")

no_surgery = sum(1 for r in all_results if r['n_shed'] == 0)
print(f"\n  No surgery: {no_surgery}/{len(all_results)} primes")

sl_r = type_shed.get('sl-pendant',0) / max(type_total.get('sl-pendant',1),1)
me_r = type_shed.get('me-pendant',0) / max(type_total.get('me-pendant',1),1)
si_r = type_shed.get('pendant',0) / max(type_total.get('pendant',1),1)

print()
if other_s > 0 and other_s / max(other_t,1) > 0.05:
    print("  → BEYOND TOPOLOGY: non-pendants get shed too.")
elif abs(sl_r - me_r) > 0.15 or abs(sl_r - si_r) > 0.15:
    print(f"  → ARITHMETIC DETECTED: pendant types differ (SL:{sl_r:.0%} ME:{me_r:.0%} S:{si_r:.0%})")
elif pendant_s / max(pendant_t,1) > 0.5:
    print("  → TOPOLOGY ONLY: all pendants shed equally.")
else:
    print("  → INCONCLUSIVE.")
