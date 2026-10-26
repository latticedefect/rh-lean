"""targeted.py -- DH on the targeted span {cos((oc + 2 pi j/L) u) * taper, j = -3..3}, closed form, float64.
taper 'cos2' = cos^2(pi u/L) (fixed shape), 'none' = untapered.  Q = Arch - Comb (thesis normalization), no pole for DH / chi_-4;
for zeta W = Q + Pole.  Also the explicit-formula split Q = G_line + S_off for DH (S_off from its two known off-line pairs).
Usage: sage -python targeted.py OC TAPER LMIN LMAX STEP OUT
"""
import sys, json, math, time
import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma
import mpmath as mp
sys.path.insert(0, '.')
import core

OC = float(sys.argv[1]); TAPER = sys.argv[2]
LMIN, LMAX, STEP = float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]); OUT = sys.argv[6]
NGL = 1600
NMAX = 1096
mp.mp.dps = 30
LAM = {'DH': core.lam_DH(NMAX), 'chi4': core.lam_chi4(NMAX), 'zeta': core.lam_zeta(NMAX)}
V = {F: {n: float(l) / math.sqrt(n) for n, l in d.items()} for F, d in LAM.items()}
OFF = [(0.8085171824566374, 85.6993484853776), (0.6508300806097371, 114.16334273075698)]

def basis(L):
    if TAPER == 'cos2':
        ms = list(range(-4, 5))
        nu = np.array([OC + 2 * math.pi * m / L for m in ms])
        C = np.zeros((7, 9))
        for i, j in enumerate(range(-3, 4)):
            C[i, j + 4] += 0.5; C[i, j + 5] += 0.25; C[i, j + 3] += 0.25
    else:
        nu = np.array([OC + 2 * math.pi * j / L for j in range(-3, 4)])
        C = np.eye(7)
    return nu, C

def Amats(L, nu, C, t):
    """A(t) for array t: shape (len(t), 7, 7)."""
    t = np.atleast_1d(t)
    a = nu[:, None, None]; b = nu[None, :, None]; tt = t[None, None, :]
    def F(c, phi):
        out = np.empty(np.broadcast(c, phi).shape)
        cz = np.abs(c) < 1e-12
        cb = np.broadcast_to(c, out.shape); pb = np.broadcast_to(phi, out.shape); tb = np.broadcast_to(tt, out.shape)
        with np.errstate(divide='ignore', invalid='ignore'):
            v = (np.sin(cb * (L / 2 - tb) + pb) - np.sin(-cb * L / 2 + pb)) / cb
        v = np.where(cz, (L - tb) * np.cos(pb), v)
        return v
    I = 0.5 * (F(a + b + 0 * tt, b * tt) + F(a - b + 0 * tt, -b * tt))      # (R, R, T)
    A = np.einsum('ir,rst,ks->tik', C, I, C)
    return 0.5 * (A + np.transpose(A, (0, 2, 1)))

def ghat(L, nu, C, tau):
    tau = complex(tau)
    h = np.array([np.sinc(((n - tau) * L / 2) / math.pi) * L / 2 + np.sinc(((n + tau) * L / 2) / math.pi) * L / 2 for n in nu]) if False else None
    vals = []
    for n in nu:
        d = n - tau; s = n + tau
        t1 = np.sin(d * L / 2) / d; t2 = np.sin(s * L / 2) / s
        vals.append(t1 + t2)
    return C @ np.array(vals)

def arch_spec(F):
    if F == 'zeta':
        z0, step, c = 0.5, 2, digamma(0.25) - math.log(math.pi)
    elif F == 'DH':
        z0, step, c = 1.5, 2, digamma(0.75) + math.log(5 / math.pi)
    elif F == 'chi4':
        z0, step, c = 1.5, 2, digamma(0.75) + math.log(4 / math.pi)
    return z0, step, c

x, w = np.polynomial.legendre.leggauss(NGL)

def forms(L):
    nu, C = basis(L)
    tt = 0.5 * L * (x + 1); wt = 0.5 * L * w
    At = Amats(L, nu, C, tt); A0 = Amats(L, nu, C, np.array([0.0]))[0]
    ns = np.arange(2, int(math.exp(L)) + 1); ns = ns[np.log(ns) < L]
    An = Amats(L, nu, C, np.log(ns)) if len(ns) else np.zeros((0, 7, 7))
    out = {}
    for F in ('DH', 'chi4', 'zeta'):
        z0, step, c = arch_spec(F)
        K = np.exp(-z0 * tt) / -np.expm1(-step * tt)
        integral = np.tensordot(wt * K, A0[None] - At, axes=1)
        tail = sum(math.exp(-(z0 + step * k) * L) / (z0 + step * k) for k in range(400))
        arch = A0 * c + 2 * (integral + A0 * tail)
        vv = np.array([V[F].get(int(n), 0.0) for n in ns])
        comb = 2 * np.tensordot(vv, An, axes=1) if len(ns) else 0 * A0
        Q = arch - comb
        if F == 'zeta':
            M0 = []
            for n in nu:
                al = n; b = 0.5
                M0.append(2 * (b * math.sinh(b * L / 2) * math.cos(al * L / 2) + al * math.cosh(b * L / 2) * math.sin(al * L / 2)) / (al ** 2 + b ** 2))
            M0 = C @ np.array(M0)
            Q = Q + 2 * np.outer(M0, M0)
        out[F] = Q
    # S_off for DH
    S = np.zeros((7, 7))
    for (b, g) in OFF:
        gh = ghat(L, nu, C, g - 1j * (b - 0.5))
        S += 4 * np.real(np.outer(gh, gh))
    out['DH_Soff'] = S
    out['DH_line'] = out['DH'] - S
    return out, A0, ns

def eig(Q, Nm):
    return eigh(0.5 * (Q + Q.T), Nm, eigvals_only=True)

if __name__ == '__main__':
    n = int(round((LMAX - LMIN) / STEP))
    T0 = time.time()
    with open(OUT, 'w') as fo:
        for i in range(n + 1):
            L = LMIN + i * STEP
            f, Nm, ns = forms(L)
            rec = {'L': L}
            for k, Q in f.items():
                rec[k] = eig(Q, Nm).tolist()
            fo.write(json.dumps(rec) + '\n')
    print('oc %.3f taper %s: %d points %.1fs' % (OC, TAPER, n + 1, time.time() - T0))
