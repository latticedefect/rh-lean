"""Closed-geodesic length spectrum of the triangle group Delta(2,3,n)^+ in PSL2(R).

usage: sage -python triangle.py N [T=200] [DELTA=1.5] [OUTDIR]

Method (see compute/receipts/2026-11-03_horn_geodesics/proposal.md):
  * Coxeter group W(2,3,n) in its geometric representation on R^{2,1}, matrices in the basis of simple roots.
    M_{w s_t} = M_w S_t ; l(w s_t) > l(w)  iff  column t of M_w has positive coordinate sum.
  * shortlex-normal-form tree: child w s_t accepted iff t is the least right descent of w s_t.
  * ball of radius R = l_max + |E| + delta around m = midpoint of the side E (order-2 vertex v12 to order-3 vertex v13).
  * S' = even-length elements, hyperbolic, trace <= T, axis meets E.
  * classes = connected components of S' under conjugation by {a^k, a^k x, x a^k, x a^k x}.
"""
import sys, os, json, time
import numpy as np
from scipy.spatial import cKDTree
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def setup(n):
    """Hyperboloid model R^{2,1}, coordinates (x1, x2, x0), form B = diag(1,1,-1), orthonormal frame centred at m = (0,0,1),
    the midpoint of the side E (along the x1 axis).  Simple roots alpha_0 = (0,1,0), alpha_1, alpha_2 with B(alpha_i,alpha_j) = -cos(pi/m_ij),
    m01 = 2, m02 = 3, m12 = n.  Chamber {B(x,alpha_i) >= 0}."""
    J = np.diag([1.0, 1.0, -1.0])
    ch = (2.0 / np.sqrt(3.0)) * np.cos(np.pi / n)          # cosh |E|
    e = np.arccosh(ch)
    c, s_ = np.cosh(e / 2), np.sinh(e / 2)
    r3 = np.sqrt(3.0) / 2.0
    al = [np.array([0.0, 1.0, 0.0]),
          np.array([c, 0.0, -s_]),
          np.array([-r3 * c, -0.5, -r3 * s_])]
    G = np.array([[al[i] @ J @ al[j] for j in range(3)] for i in range(3)])
    want = np.array([[1, 0, -0.5], [0, 1, -np.cos(np.pi / n)], [-0.5, -np.cos(np.pi / n), 1]])
    assert np.allclose(G, want, atol=1e-12), (G, want)
    S = [np.eye(3) - 2.0 * np.outer(a_, a_ @ J) for a_ in al]
    v12 = np.array([-s_, 0.0, c])
    v13 = np.array([s_, 0.0, c])
    m = np.array([0.0, 0.0, 1.0])
    # third vertex: B(v,alpha_1) = B(v,alpha_2) = 0, B(v,alpha_0) > 0
    v23 = np.cross((J @ al[1]), (J @ al[2]))   # orthogonal (Euclidean) to J al1, J al2  <=> B-orthogonal to al1, al2
    if v23 @ J @ al[0] < 0:
        v23 = -v23
    v23 = v23 / np.sqrt(-(v23 @ J @ v23))
    assert v23[2] > 0
    for v in (v12, v13):
        assert abs(v @ J @ v + 1) < 1e-12
        for k in range(3):
            assert v @ J @ al[k] > -1e-12
    # interior point for the sign test of roots
    p = m + 0.01 * al[0]
    for k in range(3):
        assert p @ J @ al[k] > 0
    return dict(J=J, G=G, S=S, al=al, v12=v12, v13=v13, v23=v23, m=m, p=p, lenE=float(e))


def tree(n, Rp, env, maxlen=None):
    """Shortlex-normal-form tree of W(2,3,n), matrices in the orthonormal frame.  w(alpha_t) > 0  iff  B(w alpha_t, p) > 0.
    Pruned at cosh d(m, w m) = M[2,2] <= cosh Rp (when maxlen is None)."""
    J, S, al, p = env['J'], env['S'], env['al'], env['p']
    Jp = J @ p
    coshRp = np.cosh(Rp) if maxlen is None else None
    ALT = np.array(al)            # (3,3) rows alpha_t
    M = np.eye(3)[None, :, :].copy()
    level = 0
    while M.shape[0] > 0:
        yield level, M
        if maxlen is not None and level >= maxlen:
            return
        # sign of B(M alpha_t, p) for t = 0,1,2 : (M alpha_t) . (J p)
        roots = np.einsum('nij,tj->nti', M, ALT)          # (N,3,3): root t of each element
        sg_parent = roots @ Jp                             # (N,3)
        new = []
        for t in range(3):
            ok = sg_parent[:, t] > 0
            if not ok.any():
                continue
            C = M[ok] @ S[t]
            rootsC = np.einsum('nij,sj->nsi', C, ALT)
            sgC = rootsC @ Jp                              # (n,3)
            keep = np.ones(C.shape[0], dtype=bool)
            for j in range(t):
                keep &= sgC[:, j] >= 0                     # child root j positive  <=>  j is not a right descent
            C = C[keep]
            if coshRp is not None:
                C = C[C[:, 2, 2] <= coshRp]
            if C.shape[0]:
                new.append(C)
        if not new:
            return
        M = np.concatenate(new, axis=0)
        level += 1


def axis_normal(M, G):
    """unit spacelike fixed vector of each M (shape (N,3,3)); returns (N,3)"""
    A = M - np.eye(3)[None]
    r0, r1, r2 = A[:, 0, :], A[:, 1, :], A[:, 2, :]
    c01 = np.cross(r0, r1); c02 = np.cross(r0, r2); c12 = np.cross(r1, r2)
    n01 = (c01 ** 2).sum(1); n02 = (c02 ** 2).sum(1); n12 = (c12 ** 2).sum(1)
    best = np.where((n01 >= n02) & (n01 >= n12), 0, np.where(n02 >= n12, 1, 2))
    nv = np.where((best == 0)[:, None], c01, np.where((best == 1)[:, None], c02, c12))
    nn = np.einsum('ni,ij,nj->n', nv, G, nv)
    return nv, nn


def axis_meets_E(M, G, v12, v13, tol=1e-9):
    nv, nn = axis_normal(M, G)
    ok = nn > 1e-12
    nb = nv / np.sqrt(np.where(ok, nn, 1.0))[:, None]
    u = nb @ (G @ v12)
    w = nb @ (G @ v13)
    meets = ok & ((u * w <= 0) | (np.abs(u) < tol) | (np.abs(w) < tol))
    return meets, ok


def run(n, T=200.0, delta=1.5, outdir=None, verbose=True):
    t0 = time.time()
    env = setup(n)
    J, S, v12, v13, v23, m, lenE = env['J'], env['S'], env['v12'], env['v13'], env['v23'], env['m'], env['lenE']
    G = J
    lmax = 2 * np.arccosh(T / 2)
    Rp = lmax + lenE + delta
    x = S[0] @ S[1]
    a = S[1] @ S[2]
    # check relations (orthonormal frame: entries of a^k reach ~ n^2/10 for large n, so allow relative error)
    I3 = np.eye(3)
    Ak = [I3]
    for k in range(1, n + 1):
        Ak.append(Ak[-1] @ a)
    relerr = max(abs(Ak[n] - I3).max() / max(1.0, abs(Ak[n // 2]).max()), abs(x @ x - I3).max(), abs(np.linalg.matrix_power(x @ a, 3) - I3).max())
    assert relerr < 1e-9, relerr
    assert np.allclose(x @ v12, v12) and np.allclose(a @ v23, v23, rtol=1e-8, atol=1e-8 * abs(v23).max())
    Ak = Ak[:n]
    cand = []
    for k in range(n):
        cand += [Ak[k], Ak[k] @ x, x @ Ak[k], x @ Ak[k] @ x]
    uniq = {}
    for s_ in cand:
        key = tuple(np.round(s_ * 1e4).astype(np.int64).ravel())
        uniq.setdefault(key, s_)
    Nset = np.array([s_ for s_ in uniq.values() if abs(s_ - I3).max() > 1e-8])
    Ninv = np.array([J @ s_.T @ J for s_ in Nset])   # inverse in O(2,1): J M^T J

    Sprime = []
    counts = []
    total = 0
    maxlev = 0
    for level, M in tree(n, Rp, env):
        total += M.shape[0]
        maxlev = level
        counts.append(M.shape[0])
        if level % 2 == 0:
            tr3 = np.trace(M, axis1=1, axis2=2)
            t2sq = tr3 + 1.0
            sel = (tr3 > 3 + 1e-9) & (t2sq <= T * T + 1e-6)
            if sel.any():
                Ms = M[sel]
                meets, ok = axis_meets_E(Ms, G, v12, v13)
                Sprime.append(Ms[meets & ok])
    S_arr = np.concatenate(Sprime, axis=0) if Sprime else np.zeros((0, 3, 3))
    K = S_arr.shape[0]
    if verbose:
        print(f"n={n} tree elements {total} levels {maxlev} |S'|={K} ({time.time()-t0:.1f}s)", flush=True)

    # tree for lookups
    flat = S_arr.reshape(K, 9)
    tree_kd = cKDTree(flat)
    scale = np.abs(flat).max(axis=1)
    rad = 5e-5 * np.maximum(1.0, scale)  # per-point radius (query side)
    dd, _ = tree_kd.query(flat, k=2)
    min_sep_rel = float((dd[:, 1] / np.maximum(1.0, scale)).min()) if K > 1 else float('nan')
    max_match_rel = 0.0
    # union-find by conjugation
    rows, cols = [], []
    failed = 0
    ambiguous = 0
    trs = np.trace(S_arr, axis1=1, axis2=2)
    CH = 4000
    for i0 in range(0, K, CH):
        g = S_arr[i0:i0 + CH]
        for si in range(Nset.shape[0]):
            C = Ninv[si] @ g @ Nset[si]
            meets, ok = axis_meets_E(C, G, v12, v13)
            idx = np.nonzero(meets & ok)[0]
            if idx.size == 0:
                continue
            Cf = C[idx].reshape(idx.size, 9)
            dist, j = tree_kd.query(Cf, k=2)
            r = rad[i0 + idx]
            found = dist[:, 0] <= r
            if found.any():
                max_match_rel = max(max_match_rel, float((dist[found, 0] / np.maximum(1.0, scale[i0 + idx][found])).max()))
            amb = (dist[:, 1] <= r)
            failed += int((~found).sum())
            ambiguous += int((found & amb).sum())
            rows.append((i0 + idx)[found])
            cols.append(j[found, 0])
    if rows:
        rows = np.concatenate(rows); cols = np.concatenate(cols)
    else:
        rows = np.zeros(0, int); cols = np.zeros(0, int)
    graph = coo_matrix((np.ones(rows.size), (rows, cols)), shape=(K, K))
    ncomp, lab = connected_components(graph, directed=False)
    # primitivity
    nonprim = np.zeros(K, dtype=bool)
    P = S_arr.copy()
    for k in range(2, 60):
        P = P @ S_arr
        trk = np.trace(P, axis1=1, axis2=2)
        sel = (trk + 1.0) <= T * T + 1e-6
        if not sel.any():
            break
        idx = np.nonzero(sel)[0]
        Pf = P[idx].reshape(idx.size, 9)
        dist, j = tree_kd.query(Pf, k=1)
        r = 5e-5 * np.maximum(1.0, np.abs(Pf).max(axis=1))
        found = dist <= r
        nonprim[j[found]] = True
        # elements whose k-th power is hyperbolic with tr beyond tolerance stop; others continue
    # class-level data
    comp_size = np.bincount(lab, minlength=ncomp)
    comp_t2 = np.zeros(ncomp)
    comp_nonprim = np.zeros(ncomp, dtype=bool)
    t2 = np.sqrt(trs + 1.0)
    np.maximum.at(comp_t2, lab, t2)
    mn = np.full(ncomp, np.inf); np.minimum.at(mn, lab, t2)
    np.logical_or.at(comp_nonprim, lab, nonprim)
    allnp = np.ones(ncomp, dtype=bool); np.logical_and.at(allnp, lab, nonprim)
    consistent_trace = np.allclose(mn, comp_t2, rtol=1e-8)
    consistent_prim = bool((comp_nonprim == allnp).all())
    res = dict(n=n, T=T, delta=delta, R=float(Rp), lenE=float(lenE), tree_elements=int(total), levels=int(maxlev),
               Sprime=int(K), classes_all=int(ncomp), classes_prim=int((~comp_nonprim).sum()),
               failed_lookups=int(failed), ambiguous_lookups=int(ambiguous), min_sep_rel=min_sep_rel, max_match_rel=max_match_rel, trace_consistent=bool(consistent_trace),
               prim_consistent=consistent_prim, orbit_sum=int(comp_size.sum()), seconds=time.time() - t0,
               nbr=int(Nset.shape[0]))
    if verbose:
        print(json.dumps(res), flush=True)
    if outdir:
        os.makedirs(outdir, exist_ok=True)
        order = np.argsort(comp_t2)
        with open(os.path.join(outdir, f"classes_n{n}.csv"), "w") as f:
            f.write("t2,ell,orbit,primitive\n")
            for c in order:
                tt = comp_t2[c]
                f.write(f"{tt:.12f},{2*np.arccosh(tt/2):.12f},{comp_size[c]},{0 if comp_nonprim[c] else 1}\n")
        with open(os.path.join(outdir, f"summary_n{n}.json"), "w") as f:
            json.dump(res, f)
        np.save(os.path.join(outdir, f"counts_by_level_n{n}.npy"), np.array(counts))
    return res


if __name__ == "__main__":
    n = int(sys.argv[1])
    T = float(sys.argv[2]) if len(sys.argv) > 2 else 200.0
    delta = float(sys.argv[3]) if len(sys.argv) > 3 else 1.5
    outdir = sys.argv[4] if len(sys.argv) > 4 else None
    run(n, T, delta, outdir)
