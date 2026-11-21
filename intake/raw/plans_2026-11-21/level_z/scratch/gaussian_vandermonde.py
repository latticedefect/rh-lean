# Quick test (not a receipt): the Gaussian-integer Vandermonde Z_k = prod_{z<w} N(w - z)^(k_z k_w) as an auxiliary for the
# Dedekind zeta of Q(i) = zeta * L(chi_{-4}). For every ideal q: D_q := sum_{z<w, w = z mod q} k_z k_w
# = m (X/Nq - 1) + (1/2) sum_c (K_c - K/Nq)^2 with m = S2/2, X = K^2/S2, so the count m * Sz_K(X) <= log Z holds for any
# weights, where Sz_K(X) = sum_{n<=X} Lambda(n)(1 + chi(n))(X/n - 1) (sum over ideals of norm n of Lambda_K is
# Lambda(n)(1 + chi(n))). The door gives Gz_K(X) := Sz_K(X) - main_K(X) <= E/m := log Z/m - main_K(X),
# main_K(X) = X log X - (1 + gamma + L'/L(1,chi)) X; Gz_K = Gz + gChi(chi_{-4}).
import numpy as np, mpmath as mp
GAMMA = float(mp.euler)
chi = [0, 1, 0, -1]
ell = float(mp.dirichlet(1, chi, 1) / mp.dirichlet(1, chi))      # L'/L(1, chi_{-4})

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]

def SzK(X, P):
    tot = 0.0
    for p in P:
        if p > X: break
        lp = np.log(p); q = p
        while q <= X:
            tot += lp * (1 + chi[q % 4]) * (X / q - 1); q *= p
    return tot

def run(R, phi, K0, P):
    xs = np.arange(-R, R + 1)
    gx, gy = np.meshgrid(xs, xs, indexing='ij')
    r = np.sqrt(gx ** 2 + gy ** 2) / R
    k = np.rint(K0 * np.where(r < 1, phi(np.minimum(r, 1)), 0.0)).astype(np.int64)
    sel = k > 0
    X0, Y0, kk = gx[sel].astype(float), gy[sel].astype(float), k[sel].astype(float)
    K, S2 = kk.sum(), (kk * kk).sum()
    m, X = S2 / 2, K * K / S2
    logZ = 0.0
    n = len(kk)
    for i in range(0, n, 400):
        dx = X0[i:i + 400, None] - X0[None, :]; dy = Y0[i:i + 400, None] - Y0[None, :]
        N2 = dx * dx + dy * dy
        w = kk[i:i + 400, None] * kk[None, :]
        with np.errstate(divide='ignore'):
            L = np.where(N2 > 0, np.log(N2), 0.0)
        logZ += (w * L).sum()
    logZ /= 2                                              # pairs z < w
    mainK = X * np.log(X) - (1 + GAMMA + ell) * X
    E = logZ / m - mainK
    GzK = SzK(X, P) - mainK
    return n, X, E, GzK

print(f"L'/L(1,chi_-4) = {ell:.6f};  target -(1+gamma+ell) = {-(1 + GAMMA + ell):.6f}")
P = primes_upto(20000)
phis = {'disc (flat)': lambda t: np.ones_like(t), 'bump (1-r^2)^2': lambda t: (1 - t * t) ** 2,
        'gaussian s=1/3': lambda t: np.exp(-t * t * 4.5), 'bump (1-r^2)': lambda t: 1 - t * t}
print(f"{'weights':>18} {'R':>4} {'points':>7} {'X':>9} {'E/m':>10} {'(E/m)/X':>9} {'Gz_K(X)':>9}")
for name, phi in phis.items():
    for R in [10, 20, 30, 40]:
        n, X, E, g = run(R, phi, 1000, P)
        print(f"{name:>18} {R:>4} {n:>7} {X:>9.1f} {E:>10.3f} {E / X:>9.5f} {g:>9.3f}", flush=True)
