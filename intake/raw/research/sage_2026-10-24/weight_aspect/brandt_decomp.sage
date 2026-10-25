# brandt_decomp.sage -- item (2) of K3: the eta row in the Hecke eigenbasis of the Brandt module at level p (2026-10-24).
# Usage: sage brandt_decomp.sage p NCPU [full]
#   full: compute Sage's Brandt matrices T_q for every prime q < N (independent Hecke eigenvalues; feasible at p = 5003).
#   otherwise: T_2, T_3, T_5 from Sage; a_f(q) for q >= 7 from the theta columns, a_f(q) = <f, B(q) P~> / <f, P~>.
# Conventions (as ../pontryagin_index/pencil_level.sage, checked there): B(n) = hecke_matrix(n) = M(n) U^-1, U = diag(u_b),
#   u_b = |O_b^x| = 2 x monodromy weight, M(n)_ab = theta coefficient of I_a conj(I_b) (symmetric). B(n) is self-adjoint for
#   <x, y> = x^* U^-1 y. Symmetrised S_q = U^-1/2 M_q U^-1/2, orthonormal eigenvectors z_f, eigenforms f = U^1/2 z_f, <f,f> = 1.
#   eta row: P = sum_k omega^k e_{x_k} on the sorted D = -108 CM cells x_0 < x_1 < x_2 (../brandt_rows/data_<p>.json),
#   P~ = U P, so that S(n) := <P~, B(n) P~> = P^* M(n) P = G_eta(n) = 6 a_eta(n) on the window (../brandt_rows).
#   c_f = <f, P~> = z_f^* U^1/2 P;   w_f = |c_f|^2;   sum_f w_f = <P~, P~> = P^* U P = sum_k u_{x_k} = 6.
#   d_f(n) = <f, B(n) P~> = z_f^* U^-1/2 V_n, V_n = M(n) P (theta columns at the CM cells), so a_f(n) = d_f(n)/c_f.
# Output: brandt_decomp_<p>.npz (w_f, a_f(q) for primes q < N, eigen-residuals), brandt_decomp_<p>.json (checks)
import sys, json, time, os, math
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
FULL = len(sys.argv) > 3 and sys.argv[3] == 'full'
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
d = json.load(open(os.path.join(HERE, '..', 'brandt_rows', 'data_%d.json' % p)))
xs = d['CM']; N = int(d['window'])
del d
rows = np.load(os.path.join(HERE, '..', 'brandt_rows', 'rows_%d.npz' % p))
Gexact = np.real(rows['G'][1, 1, :N]).astype(float)        # S(n) = G_eta(n), exact integers, n < N
aeta = rows['aeta'][:N]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
log("H = %d, N = %d, CM cells %s, units at cells %s, mass ok %s" % (H, N, xs, [u[a] for a in xs], sum(QQ(1) / x for x in u) == QQ(p - 1) / 24))
uf = np.array([float(x) for x in u]); us = np.sqrt(uf)
primes = [int(q) for q in prime_range(2, N)]
qmat = primes if FULL else [2, 3, 5]
if FULL:
    _ = Br.hecke_matrix(max(primes))          # builds the theta-series cache to the largest prime once
Sq = {}
for q in qmat:
    Tq = Br.hecke_matrix(q)
    Mq = np.array((Tq * diagonal_matrix(QQ, u)).numpy(dtype=float))
    assert np.max(np.abs(Mq - Mq.T)) == 0
    Sq[q] = Mq / us[None, :] / us[:, None]
log("Brandt matrices for q in %s" % (qmat if len(qmat) < 8 else '%d primes up to %d' % (len(qmat), max(qmat))))
# theta columns M(n)_{b, x_k}, n < N, all b
@parallel(ncpus=NCPU)
def theta_col(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec)]
cols = {}
for (args, kw), val in theta_col([(a, b, N) for a in xs for b in range(H)]):
    cols[(args[0], args[1])] = val
log("theta columns: %d series to n = %d" % (len(cols), N - 1))
w3 = np.exp(2j * np.pi / 3)
P = np.zeros(H, dtype=complex)
for kk, a in enumerate(xs):
    P[a] = w3 ** kk
V = np.zeros((N, H), dtype=complex)      # V[n] = M(n) P
for kk, a in enumerate(xs):
    for b in range(H):
        V[:, b] += np.array(cols[(a, b)][:N], dtype=float) * w3 ** kk
# checks of the column data against Sage's matrices and against G_eta
chk = {}
for q in qmat:
    Mq_cols = Sq[q][:, xs] * us[:, None] * us[xs][None, :]
    Mq_th = np.array([[cols[(a, b)][q] for a in xs] for b in range(H)], dtype=float)
    chk['max |M_q(b, x_k) Sage - theta|, q=%d' % q] = float(np.max(np.abs(Mq_cols - Mq_th)))
S_th = np.array([np.vdot(P, V[nn]) for nn in range(N)])
chk['max |P^* M(n) P - G_eta(n)|, n < N'] = float(np.max(np.abs(S_th - Gexact)))
chk['S(1) = <P~,P~> = P^* U P'] = float(np.real(np.vdot(P, uf * P)))
chk['G_eta(n) == 6 a_eta(n), n < N'] = bool(np.all(Gexact[1:] == 6 * aeta[1:]))
log("checks: %s" % chk)
# simultaneous eigenbasis: diagonalise a generic combination, read eigenvalues by Rayleigh quotients
coeffs = {2: 1.0, 3: 0.318309886, 5: 0.123456789}
A = sum(coeffs[q] * Sq[q] for q in (2, 3, 5))
ev, Z = np.linalg.eigh(0.5 * (A + A.T))
gaps = np.diff(ev)
photon = U1 = 1.0 / us
photon = photon / np.linalg.norm(photon)
ov = np.abs(Z.T @ photon)
ip = int(np.argmax(ov))
log("photon eigenvector index %d (overlap %.15f); min gap of combined spectrum %.3e" % (ip, ov[ip], gaps.min()))
cusp = [i for i in range(H) if i != ip]
Zc = Z[:, cusp]
aq_mat = {}
resid = {}
for q in qmat:
    lam = np.einsum('bi,bc,ci->i', Zc, Sq[q], Zc)
    R = Sq[q] @ Zc - Zc * lam[None, :]
    resid[q] = float(np.max(np.linalg.norm(R, axis=0)))
    aq_mat[q] = lam
log("eigen-residuals max ||S_q z - a z||: %s" % {q: '%.1e' % r for q, r in resid.items()})
c = Zc.T @ (us * P)                       # c_f = z^T U^1/2 P   (z real)
wf = np.abs(c) ** 2
dfn = (Zc.T @ (V / us[None, :]).T)        # (H-1, N): d_f(n) = z^T U^-1/2 V_n
chk['sum_f w_f (cusp)'] = float(wf.sum())
chk['photon weight |<1,P~>|^2/<1,1>'] = float(np.abs(np.sum(P)) ** 2 / np.sum(1.0 / uf))
chk['completeness max_n |sum_f conj(c_f) d_f(n) - S(n)|'] = float(np.max(np.abs(np.conj(c) @ dfn - Gexact)))
# a_f(q) from the columns, for every prime q < N; compare with the matrices where available
aq_col = np.zeros((len(cusp), len(primes)))
im_col = np.zeros(len(primes))
big = wf > 1e-12 * wf.max()
for j, q in enumerate(primes):
    r = np.zeros(len(cusp), dtype=complex)
    r[big] = dfn[big, q] / c[big]
    aq_col[:, j] = np.real(r)
    im_col[j] = float(np.max(np.abs(np.imag(r[big]))))
    if q in aq_mat:
        chk['max |a_f(%d) columns - matrix| over w_f > 1e-12 max w' % q] = float(np.max(np.abs(aq_col[big, j] - aq_mat[q][big])))
aq = np.array([aq_mat[q] if q in aq_mat else aq_col[:, j] for j, q in enumerate(primes)]).T
chk['max imag part of column a_f(q)'] = float(im_col.max())
ram = np.max(np.abs(aq[big]) / (2 * np.sqrt(np.array(primes)))[None, :])
chk['max |a_f(q)|/(2 sqrt q) over forms with w_f > 1e-12 max w (Ramanujan <= 1)'] = float(ram)
chk['#forms with w_f > 1e-12 max w'] = int(big.sum())
chk['#forms with w_f > 1e-6 x 6'] = int(np.sum(wf > 6e-6))
chk['largest w_f / 6'] = float(wf.max() / 6)
chk['participation ratio (sum w)^2 / sum w^2'] = float(wf.sum() ** 2 / np.sum(wf ** 2))
# Lambda_row: linear formula from S vs sum_f w_f (alpha^m + beta^m) log q from the eigenvalues (normalised, |alpha| = 1)
lam_tab = []
maxdev = 0.0
for j, q in enumerate(primes):
    lam_n = aq[:, j] / math.sqrt(q)
    m = 1
    while q ** m < N:
        Sm = Gexact[q ** m]; Sm2 = Gexact[q ** (m - 2)] if m >= 2 else 0.0
        lin = (Sm - q * Sm2) / q ** (m / 2.0) * math.log(q)
        # alpha^m + beta^m for alpha + beta = lam, alpha beta = 1: Chebyshev 2 T_m(lam/2)
        x = np.clip(lam_n / 2, -1, 1)
        ab = np.where(np.abs(lam_n / 2) <= 1, 2 * np.cos(m * np.arccos(x)), 2 * np.cosh(m * np.arccosh(np.abs(lam_n / 2))) * np.sign(lam_n) ** m)
        nonlin = float(np.sum(wf[big] * ab[big]) * math.log(q))
        lam_eta = (aeta[q ** m] - (kronecker_symbol(-3, q) if q > 3 else 0) * (aeta[q ** (m - 2)] if m >= 2 else 0)) * math.log(q)
        maxdev = max(maxdev, abs(lin - nonlin))
        lam_tab.append({'q': q, 'm': m, 'n': q ** m, 'Lambda_row(n) linear from S': lin,
                        'sum_f w_f (alpha^m+beta^m) log q': nonlin, 'diff': lin - nonlin,
                        'Lambda_row/6': lin / 6, 'Lambda_eta(n)': float(lam_eta)})
        m += 1
chk['max |Lambda_row linear - sum_f w_f Lambda_f| over prime powers < N'] = maxdev
log("Lambda_row check: max |linear - spectral| = %.3e over %d prime powers" % (maxdev, len(lam_tab)))
for kk, v in chk.items():
    log("  %-80s %s" % (kk, v))
np.savez_compressed(os.path.join(HERE, 'brandt_decomp_%d.npz' % p), w=wf, aq=aq,
                    primes=np.array(primes), photon_index=ip, N=N, H=H)
json.dump({'p': p, 'H': int(H), 'N': N, 'CM': xs, 'full_matrices': FULL, 'matrix_primes': qmat, 'checks': chk,
           'eigen_residuals': {str(q): r for q, r in resid.items()}, 'lambda_table': lam_tab,
           'w_f top 10 (/6)': sorted((wf / 6).tolist(), reverse=True)[:10], 'seconds': time.time() - t0},
          open(os.path.join(HERE, 'brandt_decomp_%d.json' % p), 'w'), indent=1, default=float)
log("wrote brandt_decomp_%d.{npz,json}" % p)
