# =============================================================================
# Receipt 51: the Ward row-sum along the discrete Ricci flow on B_q(167)
# =============================================================================
#
# DATE 2026-08-29.
#
# WHAT THIS COMPUTES
# ------------------
# The Ward identity on the Brandt matrix is the row-sum eigenvalue relation
#     B_q(p) . 1 = (q+1) . 1
# i.e. the all-ones vector 1 = (1,...,1) is an eigenvector with eigenvalue q+1.
#
# The discrete Ricci flow (receipt 236e) evolves the edge weights by
#     dw(e)/dt = -kappa(e) . w(e),
# renormalised at each step to constant total weight.  The per-edge factor
# (1 - dt.kappa_ij) depends on the edge, so the row sums need not remain equal.
#
# This script measures, along the flow:
#   (1) the row sums of W(t): min, max, spread, mean;
#   (2) the residual  ||W(t).1 - lambda(t).1|| / ||W(t).1||  with lambda(t) the
#       mean row sum -- the deviation of 1 from being an eigenvector;
#   (3) the exact Rayleigh quotient  1^T W 1 / 1^T 1;
#   (4) the closest true eigenvalue of W(t) to lambda(t), and the overlap of 1
#       with the corresponding eigenvector;
#   (5) the curvature statistics driving the flow.
#
# Raw per-step data is written to _out/51_ward_rowsum_under_ricci_flow.json
# incrementally.  No pass/fail is asserted here; the numbers are reported.
#
# REGISTERED PREDICTIONS (fixed before the run)
#   P-51a  the row sums split at the first step (spread > 0) because the flow
#          factor is edge-dependent.
#   P-51b  the residual in (2) stays small and tracks the curvature spread,
#          i.e. 1 remains an approximate eigenvector rather than being
#          destroyed.
#   P-51c  as the flow approaches its fixed point the curvature spread falls
#          and the residual falls with it.
#
# Falsifiers: residual growing without bound, or the overlap in (4) collapsing,
# would mean the flow destroys the photon direction rather than preserving it.
# =============================================================================

from sage.all import *
import json, os

q = 2
p = 167
B = BrandtModule(p).hecke_matrix(q)
n = B.nrows()

OUT_DIR = "_out"
OUT_JSON = os.path.join(OUT_DIR, "51_ward_rowsum_under_ricci_flow.json")
if not os.path.isdir(OUT_DIR):
    os.makedirs(OUT_DIR)

print("=" * 78)
print("RECEIPT 51: WARD ROW-SUM ALONG THE RICCI FLOW, B_%d(%d)" % (q, p))
print("=" * 78)
print()

# -- 0.  the Ward identity at t = 0 -------------------------------------------
row_sums_0 = [sum(B[i, j] for j in range(n)) for i in range(n)]
print("t = 0 row sums: %s" % row_sums_0)
print("all equal to q+1 = %d : %s" % (q + 1, all(r == q + 1 for r in row_sums_0)))
print()

# -- 1.  graph, distances, edge list ------------------------------------------
G = Graph(n)
for i in range(n):
    for j in range(i + 1, n):
        if B[i, j] > 0 or B[j, i] > 0:
            G.add_edge(i, j)

dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i, j)] = G.distance(i, j) if i != j else 0

edges_list = [(i, j) for i in range(n) for j in range(i + 1, n)
              if B[i, j] > 0 or B[j, i] > 0]

print("graph: %d vertices, %d edges, diameter %d"
      % (n, G.num_edges(), G.diameter()))
print()


def ollivier_curvature(W_mat, i, j):
    """Ollivier kappa(i,j) by exact optimal transport (GLPK)."""
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i, j), 1)
    if d_ij == 0:
        return 0.0
    deg_i = sum(W_mat[i, k] for k in range(nn))
    deg_j = sum(W_mat[j, k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0
    mu_i = [float(W_mat[i, k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j, k]) / float(deg_j) for k in range(nn)]

    lp = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = lp.new_variable(real=True, nonnegative=True)
    lp.set_objective(sum(f[a, b] * dist_cache[(a, b)]
                         for a in range(nn) for b in range(nn)))
    for a in range(nn):
        lp.add_constraint(sum(f[a, b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        lp.add_constraint(sum(f[a, b] for a in range(nn)) == mu_j[b])
    try:
        lp.solve()
        return 1.0 - lp.get_objective_value() / d_ij
    except Exception:
        return 0.0


def ward_metrics(W_mat):
    """Row-sum spread, eigenvector residual, Rayleigh quotient, spectral match."""
    nn = W_mat.nrows()
    rs = [float(sum(W_mat[i, j] for j in range(nn))) for i in range(nn)]
    lam = sum(rs) / nn
    spread = max(rs) - min(rs)
    # residual of 1 as an eigenvector: || W.1 - lam.1 || / || W.1 ||
    num = sqrt(sum((r - lam) ** 2 for r in rs))
    den = sqrt(sum(r ** 2 for r in rs))
    resid = float(num / den) if den > 1e-15 else 0.0
    # Rayleigh quotient of the all-ones direction
    rayleigh = sum(rs) / nn
    # nearest true eigenvalue and the overlap of 1 with its eigenvector
    ev = W_mat.eigenvectors_right()
    ones = vector(RDF, [1.0] * nn)
    ones = ones / ones.norm()
    best = None
    for (val, vecs, mult) in ev:
        lv = float(val.real()) if hasattr(val, 'real') else float(val)
        for vv in vecs:
            v = vector(RDF, [float(x.real()) if hasattr(x, 'real') else float(x)
                             for x in vv])
            if v.norm() < 1e-15:
                continue
            v = v / v.norm()
            ov = abs(float(ones.dot_product(v)))
            if best is None or abs(lv - lam) < abs(best[0] - lam):
                best = (lv, ov)
    near_eig, near_overlap = best if best else (float('nan'), float('nan'))
    return {
        'row_sums': [float(x) for x in rs], 'lambda_mean': float(lam),
        'spread': float(spread), 'resid': float(resid),
        'rayleigh': float(rayleigh),
        'nearest_eig': float(near_eig),
        'overlap_with_ones': float(near_overlap),
    }


def curvature_stats(kaps):
    kv = list(kaps.values())
    return {'kmin': float(min(kv)), 'kmax': float(max(kv)),
            'kmean': float(sum(kv) / len(kv)),
            'kspread': float(max(kv) - min(kv))}


# -- 2.  run the flow ---------------------------------------------------------
dt = 0.1
n_steps = 60
recompute_every = 10

W_mat = Matrix(RDF, B)
kappas = {}
for (i, j) in edges_list:
    kappas[(i, j)] = ollivier_curvature(W_mat, i, j)

log = []


def record(t, W_m, kaps):
    rec = {'t': float(t)}
    rec.update(ward_metrics(W_m))
    rec.update(curvature_stats(kaps))
    log.append(rec)
    with open(OUT_JSON, 'w') as fh:
        json.dump({'level': int(p), 'hecke_q': int(q), 'n': int(n),
                   'dt': float(dt), 'n_steps': int(n_steps),
                   'row_sums_t0': [int(r) for r in row_sums_0],
                   'steps': log}, fh, indent=1, default=float)
    return rec


hdr = ("  %5s %10s %10s %10s %10s %10s %9s %9s"
       % ('t', 'lam_mean', 'spread', 'resid', 'near_eig', 'overlap',
          'kmean', 'kspread'))
print(hdr)
print("  " + "-" * (len(hdr) - 2))

r0 = record(0.0, W_mat, kappas)
print("  %5.1f %10.6f %10.3e %10.3e %10.6f %10.6f %9.4f %9.4f"
      % (r0['t'], r0['lambda_mean'], r0['spread'], r0['resid'],
         r0['nearest_eig'], r0['overlap_with_ones'],
         r0['kmean'], r0['kspread']))

for step in range(1, n_steps + 1):
    total_before = sum(W_mat[i, j] for (i, j) in edges_list
                       if W_mat[i, j] > 1e-15)
    for (ii, jj), kap in kappas.items():
        factor = max(0.01, 1.0 - dt * kap)
        W_mat[ii, jj] *= factor
        W_mat[jj, ii] *= factor
    total_after = sum(W_mat[i, j] for (i, j) in edges_list
                      if W_mat[i, j] > 1e-15)
    if total_after > 1e-15:
        s = total_before / total_after
        for ii in range(n):
            for jj in range(n):
                W_mat[ii, jj] *= s

    # cheap Ward metrics every step
    wm = ward_metrics(W_mat)

    if step % recompute_every == 0:
        new_k = {}
        for (i, j) in edges_list:
            if W_mat[i, j] > 1e-15:
                new_k[(i, j)] = ollivier_curvature(W_mat, i, j)
        kappas = new_k
        rec = record(step * dt, W_mat, kappas)
        print("  %5.1f %10.6f %10.3e %10.3e %10.6f %10.6f %9.4f %9.4f"
              % (rec['t'], rec['lambda_mean'], rec['spread'], rec['resid'],
                 rec['nearest_eig'], rec['overlap_with_ones'],
                 rec['kmean'], rec['kspread']))
    elif step == 1:
        # the first step is the one P-51a is about
        rec = record(step * dt, W_mat, kappas)
        print("  %5.1f %10.6f %10.3e %10.3e %10.6f %10.6f %9.4f %9.4f   <- step 1"
              % (rec['t'], rec['lambda_mean'], rec['spread'], rec['resid'],
                 rec['nearest_eig'], rec['overlap_with_ones'],
                 rec['kmean'], rec['kspread']))

# -- 3.  summary numbers ------------------------------------------------------
print()
print("=" * 78)
print("TRAJECTORY")
print("=" * 78)
print()
print("  spread(t)   : %s" % ['%.3e' % r['spread'] for r in log])
print("  resid(t)    : %s" % ['%.3e' % r['resid'] for r in log])
print("  kspread(t)  : %s" % ['%.4f' % r['kspread'] for r in log])
print("  overlap(t)  : %s" % ['%.6f' % r['overlap_with_ones'] for r in log])
print("  lam_mean(t) : %s" % ['%.6f' % r['lambda_mean'] for r in log])
print()

resid_vals = [r['resid'] for r in log]
kspr_vals = [r['kspread'] for r in log]
print("  resid: first %.6e  last %.6e" % (resid_vals[0], resid_vals[-1]))
print("  kspread: first %.6f  last %.6f" % (kspr_vals[0], kspr_vals[-1]))
if len(resid_vals) > 2 and max(resid_vals[1:]) > 0:
    ratios = [resid_vals[i] / kspr_vals[i]
              for i in range(1, len(log)) if kspr_vals[i] > 1e-12]
    if ratios:
        print("  resid/kspread over the flow: %s"
              % ['%.4f' % x for x in ratios])
print()
print("  raw data: %s" % OUT_JSON)
