# =============================================================================
# Receipt 52: the full Pi_7 structure along the discrete Ricci flow on B_q(167)
# =============================================================================
#
# DATE 2026-08-29.  Supersedes receipt 51 (same day), which had three defects,
# recorded here rather than in place:
#   (i)  it measured only the Ward row-sum, not the structure that row-sum is
#        part of;
#   (ii) it recomputed the Ollivier curvature only every 10 steps, so the flow
#        was integrated on curvature stale over Delta t = 1.0;
#   (iii) it stopped at t = 6 with the curvature spread still falling, so the
#        fixed point its own P-51c referred to was never reached.
# Its caveat -- that the symmetric edge update breaks Eichler -- was WRONG:
# scaling W[i,j] and W[j,i] by the same factor preserves W.D = D.W^T exactly,
# as does the global rescale.  Verified below at every step.
#
# WHAT THIS COMPUTES
# ------------------
# D = diag(monodromy_weights) = diag(2,1,...,1,3,1,1,1) at p=167 (w=2 at the
# j=1728 class, w=3 at the j=0 class).  The framework's flat-space structure on
# B_q(p) is the package
#     Ward       B.1 = (q+1).1                       (the photon / [111] mode)
#     Eichler    B.D = D.B^T                         (self-adjointness metric)
#     reality    spec(B) real                        (follows from Eichler)
#     Krein      S = D^{-1/2} B D^{1/2}, inertia (8+,7-)
#     decoupling [U(t), J] = 0,  J = sign(S)         (ghost superselection)
#
# The discrete Ricci flow is dw(e)/dt = -kappa(e).w(e), renormalised to constant
# total weight.  This script tracks EVERY member of that package along the flow,
# with curvature recomputed at EVERY step, run until the curvature spread stops
# changing (or a step cap), for both q = 2 and q = 3.
#
# REGISTERED PREDICTIONS (fixed before the run)
#   P-52a  Eichler defect stays 0 to machine precision at every step (algebraic:
#          the update is a symmetric rescale).
#   P-52b  spectral reality and the Krein inertia (8+,7-) are preserved for as
#          long as the graph support is unchanged, since both follow from
#          Eichler plus non-degeneracy.
#   P-52c  Ward is NOT preserved: the row sums split, since the per-edge factor
#          is edge-dependent and the renormalisation is global.
#   P-52d  at the fixed point (kappa uniform) the row sums re-equalise and Ward
#          is restored, since a uniform factor cannot split them.
#
# P-52d is the one that decides the question this receipt was written for: is
# there a flow fixed point at which the Ward identity is restored -- i.e. does
# the framework carry an instance of a gravitational flow protecting a
# flat-space structure.  Raw per-step data to _out/, one JSON per q.
# =============================================================================

from sage.all import *
import json, os

OUT_DIR = "_out"
if not os.path.isdir(OUT_DIR):
    os.makedirs(OUT_DIR)

p = 167
M = BrandtModule(p)
weights = list(M.monodromy_weights())
n = len(weights)
D = diagonal_matrix(RDF, [float(w) for w in weights])
Dm12 = diagonal_matrix(RDF, [1.0 / sqrt(float(w)) for w in weights])
Dp12 = diagonal_matrix(RDF, [sqrt(float(w)) for w in weights])

print("=" * 78)
print("RECEIPT 52: Pi_7 STRUCTURE ALONG THE RICCI FLOW, level %d" % p)
print("=" * 78)
print()
print("monodromy weights D = %s" % weights)
print()


def build_graph(B):
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i + 1, nn):
            if B[i, j] > 0 or B[j, i] > 0:
                G.add_edge(i, j)
    return G


def ollivier_curvature(W_mat, i, j, dist_cache):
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


def pi7_metrics(W_mat):
    """Every member of the flat-space package, measured."""
    nn = W_mat.nrows()
    out = {}

    # Ward
    rs = [float(sum(W_mat[i, j] for j in range(nn))) for i in range(nn)]
    lam = sum(rs) / nn
    out['row_sums'] = [float(x) for x in rs]
    out['lambda_mean'] = float(lam)
    out['ward_spread'] = float(max(rs) - min(rs))
    den = float(sqrt(sum(r ** 2 for r in rs)))
    out['ward_resid'] = float(sqrt(sum((r - lam) ** 2 for r in rs)) / den) \
        if den > 1e-15 else 0.0

    # Eichler defect  || W D - D W^T ||
    out['eichler_defect'] = float((W_mat * D - D * W_mat.transpose()).norm())

    # symmetrised operator and its spectrum
    S = Dm12 * W_mat * Dp12
    out['sym_defect'] = float((S - S.transpose()).norm())
    ev = S.eigenvalues()
    ims = [abs(float(e.imag())) if hasattr(e, 'imag') else 0.0 for e in ev]
    res = sorted([float(e.real()) if hasattr(e, 'real') else float(e)
                  for e in ev])
    out['max_abs_imag'] = float(max(ims)) if ims else 0.0
    out['n_pos'] = int(sum(1 for x in res if x > 1e-9))
    out['n_neg'] = int(sum(1 for x in res if x < -1e-9))
    out['n_zero'] = int(sum(1 for x in res if abs(x) <= 1e-9))
    out['krein_index'] = int(out['n_pos'] - out['n_neg'])
    out['spec_min'] = float(res[0])
    out['spec_max'] = float(res[-1])

    # ghost decoupling: || [ exp(-i S t), sign(S) ] ||  at t = 1
    try:
        Sc = Matrix(CDF, S)
        evals, P = Sc.eigenmatrix_right()
        Pinv = P.inverse()
        sgn = P * diagonal_matrix(CDF,
              [1.0 if float(evals[k, k].real()) > 0 else -1.0
               for k in range(nn)]) * Pinv
        U = P * diagonal_matrix(CDF,
              [exp(CDF(0, -1) * evals[k, k]) for k in range(nn)]) * Pinv
        out['comm_UJ'] = float((U * sgn - sgn * U).norm())
        out['J_sq_defect'] = float((sgn * sgn
                                    - identity_matrix(CDF, nn)).norm())
    except Exception as e:
        out['comm_UJ'] = float('nan')
        out['J_sq_defect'] = float('nan')
    return out


def run_flow(q, dt=0.05, max_steps=400, tol=1e-9):
    B = M.hecke_matrix(q)
    nn = B.nrows()
    G = build_graph(B)
    dist_cache = {}
    for i in range(nn):
        for j in range(nn):
            dist_cache[(i, j)] = G.distance(i, j) if i != j else 0
    edges_list = [(i, j) for i in range(nn) for j in range(i + 1, nn)
                  if B[i, j] > 0 or B[j, i] > 0]

    rs0 = [int(sum(B[i, j] for j in range(nn))) for i in range(nn)]
    print("q = %d : %d vertices, %d edges, diameter %d"
          % (q, nn, G.num_edges(), G.diameter()))
    print("  t=0 row sums %s  (all = q+1 = %d : %s)"
          % (rs0, q + 1, all(r == q + 1 for r in rs0)))

    W_mat = Matrix(RDF, B)
    log = []
    prev_kspread = None

    hdr = ("  %6s %9s %10s %10s %10s %8s %8s %9s %9s"
           % ('t', 'lam', 'ward_sprd', 'ward_res', 'eichler',
              'maxIm', '(n+,n-)', 'kspread', '[U,J]'))
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))

    for step in range(0, max_steps + 1):
        kappas = {}
        for (i, j) in edges_list:
            if W_mat[i, j] > 1e-15 or W_mat[j, i] > 1e-15:
                kappas[(i, j)] = ollivier_curvature(W_mat, i, j, dist_cache)
        kv = list(kappas.values())
        kspread = float(max(kv) - min(kv)) if kv else 0.0
        kmean = float(sum(kv) / len(kv)) if kv else 0.0

        m = pi7_metrics(W_mat)
        m['t'] = float(step * dt)
        m['kspread'] = kspread
        m['kmean'] = kmean
        m['kmin'] = float(min(kv)) if kv else 0.0
        m['kmax'] = float(max(kv)) if kv else 0.0
        log.append(m)

        if step % 20 == 0 or step == max_steps:
            print("  %6.2f %9.6f %10.3e %10.3e %10.2e %8.1e  (%2d,%2d) %9.5f %9.2e"
                  % (m['t'], m['lambda_mean'], m['ward_spread'],
                     m['ward_resid'], m['eichler_defect'], m['max_abs_imag'],
                     m['n_pos'], m['n_neg'], kspread, m['comm_UJ']))

        if prev_kspread is not None and abs(kspread - prev_kspread) < tol:
            print("  -- curvature spread converged at t = %.2f --" % m['t'])
            break
        prev_kspread = kspread

        if step == max_steps:
            break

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
            for ii in range(nn):
                for jj in range(nn):
                    W_mat[ii, jj] *= s

    fn = os.path.join(OUT_DIR,
                      "52_pi7_structure_under_ricci_flow_q%d.json" % q)
    with open(fn, 'w') as fh:
        json.dump({'level': int(p), 'hecke_q': int(q), 'n': int(nn),
                   'dt': float(dt), 'weights': [int(w) for w in weights],
                   'row_sums_t0': rs0, 'steps': log},
                  fh, indent=1, default=float)
    print("  raw: %s" % fn)
    print()
    return log


for q in [2, 3]:
    lg = run_flow(q)
    print("  SUMMARY q=%d" % q)
    print("    eichler_defect  max over flow : %.3e"
          % max(r['eichler_defect'] for r in lg))
    print("    max_abs_imag    max over flow : %.3e"
          % max(r['max_abs_imag'] for r in lg))
    print("    [U,J]           max over flow : %.3e"
          % max(r['comm_UJ'] for r in lg))
    sigs = sorted(set((r['n_pos'], r['n_neg']) for r in lg))
    print("    signatures seen               : %s" % sigs)
    print("    ward_spread  first %.3e  last %.3e"
          % (lg[0]['ward_spread'], lg[-1]['ward_spread']))
    print("    kspread      first %.5f  last %.5f"
          % (lg[0]['kspread'], lg[-1]['kspread']))
    print()
