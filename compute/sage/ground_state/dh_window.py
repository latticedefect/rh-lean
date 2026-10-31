"""dh_window (registered: compute/receipts/2026-10-30_dh_window/proposal.md).
Ground-state eigenvalue of the window form for Davenport-Heilbronn (DH), L(s, chi_-4) (L4) and zeta (Z).
Usage: sage -python dh_window.py <func DH|L4|Z> <a> <J> <out.json>"""
import sys, json, math, time
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
FUNC, A, J, OUT = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
T = 300.0
t0 = time.time()
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
def b(n):
    if FUNC == 'DH': return [0.0, 1.0, KAPPA, -KAPPA, -1.0][n % 5]
    if FUNC == 'L4': return [0.0, 1.0, 0.0, -1.0][n % 4]
    return 1.0
X = math.exp(2 * A); NMAX = int(math.floor(X)) if X != math.floor(X) else int(X) - 1
Lam = np.zeros(NMAX + 1)
divs = [[] for _ in range(NMAX + 1)]
for d in range(1, NMAX + 1):
    for m in range(2 * d, NMAX + 1, d): divs[m].append(d)
for n in range(2, NMAX + 1):
    Lam[n] = b(n) * math.log(n) - sum(Lam[d] * b(n // d) for d in divs[n])
# quadrature
xw, ww = np.polynomial.legendre.leggauss(2400)
w = (xw + 1) / 2 * A; wts_w = ww / 2 * A                       # nodes on [0, a]
xt, wt = np.polynomial.legendre.leggauss(60)
tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
u = w / A
# repair (before the registered run, after the timing probe: Gram cond 9e15 with P_{2j}): Jacobi P^{(8,8)}_{2j} are orthogonal
# for the weight (1-u^2)^8, so phi_j = (1-u^2)^4 P^{(8,8)}_{2j}(u) span the same space with a diagonal Gram
Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])     # J x Nw
Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]                                       # unit L2 norm
Gram = 2 * (Phi * wts_w) @ Phi.T                                                        # even: ∫_{-a}^{a} = 2∫_0^a
Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))                                      # J x Nt
if FUNC == 'Z':
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
else:
    q = 5.0 if FUNC == 'DH' else 4.0
    k = math.log(q / math.pi) + psi(0.75 + 0.5j * tau).real
ns = np.arange(2, NMAX + 1)
prime = np.zeros_like(tau)
nz = ns[np.abs(Lam[2:]) > 0]
for n in nz: prime += Lam[n] / math.sqrt(n) * np.cos(tau * math.log(n))
m = k - 2 * prime
W = (Ghat * (wts_t * m)) @ Ghat.T / math.pi
if FUNC == 'Z':
    M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    W = W + 2 * np.outer(M0, M0)
ev, V = eigh(W, Gram)
res = {'func': FUNC, 'a': A, 'J': J, 'T': T, 'NMAX': NMAX, 'lambda': ev[:4].tolist(), 'gram_cond': float(np.linalg.cond(Gram)),
       'secs': round(time.time() - t0, 1)}
# ground state's real Fourier zeros on [0, 120] (sign changes on the tau grid restricted there)
gh = V[:, 0] @ Ghat
sel = tau <= 120
ts, gs = tau[sel], gh[sel]
zs = [float(ts[i] - gs[i] * (ts[i + 1] - ts[i]) / (gs[i + 1] - gs[i])) for i in range(len(ts) - 1) if gs[i] * gs[i + 1] < 0]
res['ground_zeros_0_120'] = zs
json.dump(res, open(OUT, 'w'), indent=1)
print(FUNC, A, J, 'lambda_min', ev[0], 'secs', res['secs'], flush=True)
