"""fp_win.py -- float64 window tools (same basis as fp_window_mp.py): basis values, A_kl(t) by FFT correlation on a fine grid,
cubic-spline evaluation at arbitrary lags, and the recipe weight vectors."""
import math
import numpy as np
from scipy.interpolate import CubicSpline

NB = 16
J = 2 ** 15


def Sfun(x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    m1 = x >= 1; out[m1] = 1.0
    mid = (x > 0) & (x < 1)
    xm = x[mid]
    a = np.exp(-1 / xm); b = np.exp(-1 / (1 - xm))
    out[mid] = a / (a + b)
    return out


class Window:
    def __init__(self, N):
        self.N = N
        L = math.log(N); self.L = L; self.L2 = L / 2
        self.delta = min(L / 4, 0.25)
        self.om = 2 * math.pi / L
        self.h = L / J
        self.w = -self.L2 + self.h * np.arange(J + 1)
        beta = Sfun((self.L2 - np.abs(self.w)) / self.delta)
        self.Gc = np.array([np.cos(self.om * k * self.w) * beta for k in range(NB)])          # 16 even
        self.Gs = np.array([np.sin(self.om * k * self.w) * beta for k in range(1, NB)])       # 15 odd
        self._grid = {}
        for par, G in (('even', self.Gc), ('odd', self.Gs)):
            n = G.shape[0]; M = 2 * (J + 1)
            F = np.fft.rfft(G, n=M, axis=1)
            # A_kl(m h) = h sum_j G_k[j] G_l[j+m],  m = 0..J
            A = np.empty((J + 1, n, n))
            for k in range(n):
                c = np.fft.irfft(np.conj(F[k])[None, :] * F, n=M, axis=1)[:, :J + 1]   # (l, m)
                A[:, k, :] = (c * self.h).T
            A = (A + A.transpose(0, 2, 1)) / 2
            self._grid[par] = A
        self._spl = {}

    def A(self, par, t):
        """A_kl(t) for t >= 0 (array of lags) -> (len(t), n, n); 0 for t >= L."""
        t = np.atleast_1d(np.asarray(t, float))
        if par not in self._spl:
            self._spl[par] = CubicSpline(self.h * np.arange(J + 1), self._grid[par], axis=0)
        out = self._spl[par](np.clip(t, 0, self.L))
        out[t >= self.L] = 0
        return out

    def Adiag(self, par, t):
        t = np.atleast_1d(np.asarray(t, float))
        key = par + '_d'
        if key not in self._spl:
            self._spl[key] = CubicSpline(self.h * np.arange(J + 1), np.einsum('mii->mi', self._grid[par]), axis=0)
        out = self._spl[key](np.clip(t, 0, self.L))
        out[t >= self.L] = 0
        return out

    def g(self, par, x):
        """basis values at points x -> (n, len(x))."""
        x = np.atleast_1d(np.asarray(x, float))
        beta = Sfun((self.L2 - np.abs(x)) / self.delta)
        if par == 'even': return np.array([np.cos(self.om * k * x) * beta for k in range(NB)])
        return np.array([np.sin(self.om * k * x) * beta for k in range(1, NB)])


def recipe_weights(win, K, N0):
    """Weight vectors over n = 0..K (columns), names in `cols`.
    lit:  A_ii(log n) n^-1/2 (2<=n<N); dualN0: A_ii(log(m/N0))(m/N0)^-1/2 (N0<=m, log(m/N0)<L); dualN: same with N.
    lin:  g_i(log n) n^-1/2 (2<=n, log n < L/2); duals with g_i(log(m/N0)) etc. (log < L/2)."""
    N = win.N
    n = np.arange(K + 1, dtype=float)
    cols, Wt = [], []
    for par in ('even', 'odd'):
        nb = 16 if par == 'even' else 15
        # lit
        for tag, lo, base in (('dir', 2, 1.0), ('dualN0', N0, float(N0)), ('dualN', N, float(N))):
            mask = (n >= lo) & (n <= K)
            if tag == 'dir': mask &= (n < N)
            x = np.zeros(K + 1); x[mask] = np.log(n[mask] / base)
            mask &= x < win.L
            Ad = np.zeros((K + 1, nb))
            if mask.any():
                Ad[mask] = win.Adiag(par, x[mask]) * (n[mask] / base)[:, None] ** -0.5
            for i in range(nb):
                cols.append(('lit', par, tag, i)); Wt.append(Ad[:, i])
        # lin
        for tag, lo, base in (('dir', 2, 1.0), ('dualN0', N0, float(N0)), ('dualN', N, float(N))):
            mask = (n >= lo)
            x = np.zeros(K + 1); x[mask] = np.log(n[mask] / base)
            mask &= x < win.L2
            Gd = np.zeros((K + 1, nb))
            if mask.any():
                Gd[mask] = (win.g(par, x[mask]) * (n[mask] / base) ** -0.5).T
            for i in range(nb):
                cols.append(('lin', par, tag, i)); Wt.append(Gd[:, i])
    return cols, np.array(Wt).T          # (K+1, ncol)
