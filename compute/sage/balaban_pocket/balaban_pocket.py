"""balaban_pocket (registered: compute/receipts/2026-10-30_balaban_pocket/proposal.md).
Window-form spectrum per level (small field = bulk margin, large field = near-null pocket) and the pocket's flow under
the dilation blocking g(w) -> 2^{-1/2} g(w/2) (exact on the normalised basis: basis j at support a -> basis j at 2a).
Usage: sage -python balaban_pocket.py <out.json>"""
import sys, json, math
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh, subspace_angles
OUT = sys.argv[1]; T = 300.0
xt, wt = np.polynomial.legendre.leggauss(60)
tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
K = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
def build(a, J):
    xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * a; wts_w = ww / 2 * a; u = w / a
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
    Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]
    Gram = 2 * (Phi * wts_w) @ Phi.T
    Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
    X = math.exp(2 * a); prime = np.zeros_like(tau)
    for n in range(2, int(math.floor(X)) + 1):
        if n < X:
            L = vm(n)
            if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n))
    M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    W = (Ghat * (wts_t * (K - 2 * prime))) @ Ghat.T / math.pi + 2 * np.outer(M0, M0)
    return W, Gram
res = {'levels': [], 'pairs': []}
A = [0.5476366937, 0.75, 1.0, 1.0952733874, 1.25, 1.5, 1.75, 2.0]
spec = {}
for a in A:
    J = int(40 + 30 * a); W, G = build(a, J); ev, V = eigh(W, G)
    spec[a] = (J, ev, V)
    above = ev[ev > 1e-2]
    res['levels'].append({'a': a, 'x': math.exp(2 * a), 'J': J, 'n_1e-6': int((ev < 1e-6).sum()), 'n_1e-4': int((ev < 1e-4).sum()),
                          'n_1e-2': int((ev < 1e-2).sum()), 'margin': float(above.min()) if len(above) else None,
                          'lmin': float(ev[0]), 'lmax': float(ev[-1]), 'low_eigs': [float(e) for e in ev[:12]]})
    print('x=%.2f J=%d n(1e-6)=%d n(1e-4)=%d n(1e-2)=%d margin=%.3e lmin=%.2e lmax=%.1f' % (math.exp(2 * a), J, *[res['levels'][-1][k] for k in ('n_1e-6', 'n_1e-4', 'n_1e-2')], res['levels'][-1]['margin'], ev[0], ev[-1]), flush=True)
for a, b in [(0.5476366937, 1.0952733874), (0.75, 1.5), (1.0, 2.0)]:
    Ja, eva, Va = spec[a]; Jb, evb, Vb = spec[b]
    Pa = Va[:, eva < 1e-4]; Pb = Vb[:, evb < 1e-4]
    Pa_emb = np.vstack([Pa, np.zeros((Jb - Ja, Pa.shape[1]))])     # dilation = identity on normalised coefficients
    ang = subspace_angles(Pa_emb, Pb) if Pa.shape[1] and Pb.shape[1] else []
    res['pairs'].append({'x': math.exp(2 * a), 'x2': math.exp(2 * b), 'dim_P_x': int(Pa.shape[1]), 'dim_P_x2': int(Pb.shape[1]),
                         'angles_rad': [float(t) for t in ang]})
    print('pair %.2f -> %.2f: dim %d -> %d, max angle %.3f rad' % (math.exp(2 * a), math.exp(2 * b), Pa.shape[1], Pb.shape[1], max(ang) if len(ang) else float('nan')), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
