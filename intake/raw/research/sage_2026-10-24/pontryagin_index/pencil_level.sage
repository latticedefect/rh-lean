# pencil_level.sage -- items E and F (Brandt side). Usage: sage pencil_level.sage p NCPU [exact]
# E: inertia of the pencil metric on the Brandt module at level p, q in {2, 3}.
#    Sage convention (checked below): B(n) = hecke_matrix(n) = M(n) diag(u)^-1, M(n)_{ab} = theta coefficient of
#    I_a * conj(I_b) (symmetric), u_b = |O_b^x| in {2, 4, 6}; B(n) is self-adjoint for <x, y> = x^* diag(u)^-1 y
#    (Eichler mass: <1, 1> = sum 1/u = (p-1)/24); the photon is the all-ones vector, B(n) 1 = sigma'(n) 1.
#    Pencil metric (WilsonPencil: M_lambda = [[1, -lambda/2], [-lambda/2, q]], det = (4q - lambda^2)/4) on the module:
#      scalar form   Pen_q(x, y) = <x, (4q - B(q)^2) y>                  sign on an eigenvector = sign(4q - lambda^2)
#      doubled form  M_{B(q)} on module (+) module, blocks [[1, -B/2], [-B/2, q]]  (inertia per eigenline as M_lambda)
#    Numeric: eigenvalues of the symmetrized operator diag(u)^-1/2 B diag(u)^1/2 (float64, eigvalsh) with the margin
#    min |lambda^2 - 4q|. Exact (if 'exact'): G(y) := (-1)^H chi(x) chi(-x) at x^2 = y has roots lambda_i^2 with
#    multiplicity; count its roots in [0, 4q] by Sturm on the squarefree parts, and G(4q) != 0.
# F: the vectors B(n) P for 1 <= n < N (N = p // 108) and P in {photon 1, P0~, Peta~}, P_r~ = diag(u) P_r,
#    P_r = sum_k omega^{rk} e_{x_k} on the CM cells x_0 < x_1 < x_2 of D = -108 (from ../brandt_rows/data_<p>.json),
#    so that B(n) P_r~ = M(n) P_r and <P_r~, B(n) P_r~> = P_r^* M(n) P_r = G_r(n) of ../brandt_rows (checked).
#    Saves the Gram matrices over the Hecke orbit, n, m = 1..N-1:
#      E[m, n]    = <B(m) P, B(n) P>,   Pen_q[m, n] = <B(m) P, (4q - B(q)^2) B(n) P>,  q = 2, 3.
#    -> pencil_level_<p>.npz, pencil_level_<p>.json
import sys, json, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
EXACT = len(sys.argv) > 3 and sys.argv[3] == 'exact'
if EXACT:
    pari.allocatemem(2^31, 2^35, silent=True)        # PARI stack: 2 GB initial, 32 GB max (the p = 20021 Sturm count)
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
out = {'p': int(p)}
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
out['H'] = int(H)
T = {q: Br.hecke_matrix(q) for q in (2, 3)}
log("H = %d; Hecke matrices T_2, T_3 computed" % H)
mw = Br.monodromy_weights()
u = [2 * ZZ(x) for x in mw]                       # |O_b^x| (checked against theta at p = 167 and on the CM cells)
mass = sum(QQ(1) / x for x in u)
out['mass_check'] = bool(mass == QQ(p - 1) / 24)
log("u = 2 * monodromy weights; sum 1/u = %s, (p-1)/24 = %s: %s; unit counts present %s" %
    (mass, QQ(p - 1) / 24, mass == QQ(p - 1) / 24, sorted(set(u))))
uinv = np.array([1.0 / float(x) for x in u]); usq = np.sqrt(np.array([float(x) for x in u]))

# ---------------- E: inertia
out['E'] = {}
for q in (2, 3):
    Tq = T[q]
    # self-adjointness: Tq diag(u) symmetric
    Mq = Tq * diagonal_matrix(QQ, u)
    sym = (Mq == Mq.transpose())
    rows1 = all(sum(Tq.row(i)) == q + 1 for i in range(H))
    Tf = np.array(Tq.numpy(dtype=float))
    # B = M diag(u)^-1, so diag(u)^-1/2 B diag(u)^1/2 = diag(u)^-1/2 M diag(u)^-1/2 (symmetric, same spectrum as B)
    S = (np.array(Mq.numpy(dtype=float)) / usq[None, :]) / usq[:, None]
    ev = np.linalg.eigvalsh(0.5 * (S + S.T))
    f = 4 * q - ev ** 2
    npos, nneg = int(np.sum(f > 0)), int(np.sum(f < 0))
    margin = float(np.min(np.abs(f)))
    ip = int(np.argmax(np.abs(ev)))
    res = {'M_q = T_q diag(u) symmetric': bool(sym), 'T_q 1 = (q+1) 1': bool(rows1),
           'eig_max': float(ev[-1]), 'eig_min': float(ev[0]), 'photon_eig (largest |lambda|)': float(ev[ip]),
           'second_largest_|lambda|': float(np.sort(np.abs(ev))[-2]), 'ramanujan_bound 2 sqrt q': float(2 * sqrt(q)),
           'inertia_scalar (n+, n0, n-) numeric': [npos, H - npos - nneg, nneg], 'margin min|4q - lambda^2|': margin,
           'inertia_doubled_2x2 (n+, n0, n-)': [2 * npos + (H - npos - nneg), H - npos - nneg, nneg]}
    if EXACT:
        te = time.time()
        chi = Tq.charpoly()
        R = chi.parent(); x = R.gen()
        prod = chi * chi(-x) * (-1) ** H
        cf = prod.list()
        assert all(cf[i] == 0 for i in range(1, len(cf), 2))
        G = R([cf[i] for i in range(0, len(cf), 2)])        # G(y) = prod (y - lambda_i^2)
        cnt = 0
        for (g, m) in G.squarefree_decomposition():
            cnt += m * g.number_of_roots_in_interval(0, 4 * q)
        G4 = G(4 * q)
        res['exact: #{lambda^2 <= 4q} (Sturm on G)'] = int(cnt)
        res['exact: G(4q) != 0 (no lambda^2 = 4q)'] = bool(G4 != 0)
        res['exact: inertia_scalar'] = [int(cnt), 0 if G4 != 0 else None, int(H - cnt)]
        res['exact_seconds'] = float(time.time() - te)
    out['E']['q=%d' % q] = res
    log("E q=%d:" % q, res)

# ---------------- F: the Hecke orbits of the photon and the CM row vectors
import os
dpath = "../brandt_rows/data_%d.json" % p
if os.path.exists(dpath):
    d = json.load(open(dpath))
    xs = d['CM']; Nw = d['window']
    assert d['H'] == H and len(set(xs)) == 3
    assert all(int(d['units'][b]) == int(u[b]) for b in range(H)), "unit counts differ from data json"
    log("F: CM cells %s (units %s), window N = %d" % (xs, [u[a] for a in xs], Nw))
    @parallel(ncpus=NCPU)
    def theta_col(a, b, prec):
        return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
    cols = {}
    jobs = [(a, b, Nw) for a in xs for b in range(H)]
    for (args, kw), val in theta_col(jobs):
        cols[(args[0], args[1])] = val
    log("F: %d theta columns to n = %d" % (len(jobs), Nw))
    Mc = np.zeros((Nw, H, 3))                  # Mc[n, b, k] = M(n)_{b, x_k}
    for k, a in enumerate(xs):
        for b in range(H):
            Mc[:, b, k] = cols[(a, b)][:Nw]
    # checks: M(1) column = u on the diagonal; Sage T_q columns at the cells = M(q)_{b,x_k} / u_{x_k}
    chk_T = max(float(np.max(np.abs(np.array([float(T[q][b, a]) for b in range(H)]) - Mc[q, :, k] / u[a])))
                for q in (2, 3) for k, a in enumerate(xs))
    chk_1 = float(max(abs(Mc[1, a, k] - u[a]) for k, a in enumerate(xs)))
    log("F checks: max|T_q[b, x_k] - M(q)_{b,x_k}/u_{x_k}| = %g (q = 2, 3); M(1) diag at cells - u: %g" % (chk_T, chk_1))
    w3 = complex(-0.5, float(sqrt(3)) / 2)
    Gref = np.load("../brandt_rows/rows_%d.npz" % p)['G']
    sigp = [0] + [sigma(n) for n in range(1, Nw)]
    Tf = {q: np.array(T[q].numpy(dtype=float)) for q in (2, 3)}
    saved = {}
    out['F'] = {'N': int(Nw), 'CM': [int(a) for a in xs], 'checks': {'T_q vs theta columns': chk_T, 'M(1) at cells': chk_1}}
    for name in ('photon', 'P0', 'Peta'):
        V = np.zeros((H, Nw - 1), dtype=complex)
        if name == 'photon':
            for n in range(1, Nw):
                V[:, n - 1] = float(sigp[n])          # B(n) 1 = sigma(n) 1 for p not dividing n (n < N < p)
            # check the photon claim with T_2, T_3 directly
            out['F']['photon: T_q 1 = (q+1) 1'] = bool(all(sum(T[q].row(i)) == q + 1 for q in (2, 3) for i in range(H)))
        else:
            r = 0 if name == 'P0' else 1
            chi = np.array([w3 ** (r * k) for k in range(3)])
            for n in range(1, Nw):
                V[:, n - 1] = Mc[n] @ chi              # B(n) P_r~ = M(n) P_r
            # check <P_r~, B(n) P_r~> = G_r(n):  P_r~ = diag(u) P_r, <x,y> = x^* diag(u)^-1 y  ->  P_r^* (M(n) P_r)
            Pr = np.zeros(H, dtype=complex)
            for k, a in enumerate(xs): Pr[a] = chi[k]
            g = np.array([np.vdot(Pr, V[:, n - 1]) for n in range(1, Nw)])
            out['F']['%s: max|<P,B(n)P> - G_r(n)| n<N' % name] = float(np.max(np.abs(g - Gref[r, r, 1:Nw])))
        DV = V * uinv[:, None]
        E = V.conj().T @ DV
        res = {'E': E}
        for q in (2, 3):
            TV = Tf[q] @ V
            Pen = 4 * q * E - TV.conj().T @ (TV * uinv[:, None])
            res['Pen%d' % q] = Pen
        for k, v in res.items():
            out['F']['%s %s max|imag|' % (name, k)] = float(np.max(np.abs(v.imag)))
            saved['%s_%s' % (name, k)] = v.real
        # inertia of the orbit Gram matrices themselves (span of B(n)P, n < N)
        for k in ('E', 'Pen2', 'Pen3'):
            evk = np.linalg.eigvalsh(0.5 * (res[k].real + res[k].real.T))
            tol = 1e-9 * float(np.max(np.abs(evk)))
            out['F']['%s %s orbit-Gram inertia (n+,n0,n-) tol 1e-9 rel' % (name, k)] = [int(np.sum(evk > tol)), int(np.sum(np.abs(evk) <= tol)), int(np.sum(evk < -tol))]
        log("F %s done" % name)
    saved['sigma'] = np.array(sigp, dtype=float)
    np.savez("pencil_level_%d.npz" % p, **saved)
    log("F:", {k: v for k, v in out['F'].items()})
json.dump(out, open("pencil_level_%d.json" % p, "w"), indent=1, default=str)
log("wrote pencil_level_%d.json" % p)
