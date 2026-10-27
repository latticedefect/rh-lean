# fl_core.py -- zeros of a generalized Dirichlet series F(w) = sum_j a_j exp(-w lam_j) (lam_0 = 0, a_0 = 1, lam ascending)
# in a rectangle, by the argument principle on a grid of cells (adaptive boundary sampling) + recursive bisection + Newton.
# Sampling rule (heuristic, not rigorous): consecutive boundary samples must satisfy |darg F| <= 0.5 and h |F'/F| <= 0.5 at
# both ends; failing intervals are bisected until they pass.
import math, numpy as np

ARG_TOL = 0.5
class DSeries:
    def __init__(self, lam, a, name=""):
        o = np.argsort(lam); self.lam = np.asarray(lam, float)[o]; self.a = np.asarray(a, float)[o]; self.name = name
        assert abs(self.lam[0]) < 1e-15 and abs(self.a[0] - 1) < 1e-15
        self.cache = {}
    def nterms(self, x, eps):
        """number of leading terms so that the dropped sum_j |a_j| e^{-x lam_j} <= eps"""
        key = (round(x, 9), eps)
        if key not in self.cache:
            wgt = np.abs(self.a) * np.exp(-x * self.lam)
            tail = np.cumsum(wgt[::-1])[::-1]          # tail[j] = sum_{i>=j}
            ok = np.nonzero(tail > eps)[0]
            self.cache[key] = int(ok[-1]) + 1 if len(ok) else 1
        return self.cache[key]
    def dropped(self, x, n):
        return float(np.sum(np.abs(self.a[n:]) * np.exp(-x * self.lam[n:])))
    def lam_eff(self, x, frac=1e-3):
        wgt = np.abs(self.a) * np.exp(-x * self.lam); tot = wgt.sum(); tail = np.cumsum(wgt[::-1])[::-1]
        j = np.nonzero(tail > frac * tot)[0][-1]
        return max(float(self.lam[j]), 1e-3)
    def ev(self, w, xmin=None, eps=1e-15):
        """F, F' at points w (1-d complex array), terms truncated at x = xmin (default min Re w)."""
        w = np.atleast_1d(np.asarray(w, complex))
        if xmin is None: xmin = float(np.min(w.real))
        n = self.nterms(xmin, eps); lam = self.lam[:n]; a = self.a[:n]
        F = np.empty(w.shape, complex); Fd = np.empty(w.shape, complex)
        A2 = np.stack([a, -a * lam], axis=1).astype(complex)
        CH = max(1, int(4e6 // max(n, 1)))
        for k in range(0, len(w), CH):
            E = np.exp(-np.outer(w[k:k + CH], lam)); R = E @ A2
            F[k:k + CH] = R[:, 0]; Fd[k:k + CH] = R[:, 1]
        return F, Fd
    def ev_abs(self, w, eps=1e-15):
        w = complex(w); n = self.nterms(w.real, eps)
        return float(np.sum(np.abs(self.a[:n]) * np.exp(-w.real * self.lam[:n])))
    def line_uniform(self, z0, dz, m, eps=1e-15, B=48):
        """F, F' at z0 + j dz, j = 0..m (straight line, uniform). Block trick: exp row per block + fixed step matrix."""
        zs = z0 + dz * np.arange(m + 1)
        xmin = float(min(zs[0].real, zs[-1].real))
        n = self.nterms(xmin, eps); lam = self.lam[:n]; a = self.a[:n]
        B = min(B, m + 1); St = np.exp(-np.outer(dz * np.arange(B), lam))          # B x n (B capped at the sample count)
        F = np.empty(m + 1, complex); Fd = np.empty(m + 1, complex)
        for b0 in range(0, m + 1, B):
            bb = min(B, m + 1 - b0)
            e0 = np.exp(-zs[b0] * lam)
            V = np.stack([a * e0, -a * lam * e0], axis=1)
            R = St[:bb] @ V
            F[b0:b0 + bb] = R[:, 0]; Fd[b0:b0 + bb] = R[:, 1]
        return zs, F, Fd

def _ok(za, zb, Fa, Fb, Fda, Fdb):
    h = abs(zb - za)
    with np.errstate(divide='ignore', invalid='ignore'):
        d = np.abs(np.angle(Fb / Fa))
        ra = h * np.abs(Fda / Fa); rb = h * np.abs(Fdb / Fb)
    return (d <= ARG_TOL) & (ra <= ARG_TOL) & (rb <= ARG_TOL)

class EdgeFail(Exception): pass

def refine_arg(ds, za, zb, Fa, Fb, Fda, Fdb, xmin, depth=0, stats=None):
    """arg change from za to zb, bisecting until the sampling rule holds."""
    if _ok(np.array([za]), np.array([zb]), np.array([Fa]), np.array([Fb]), np.array([Fda]), np.array([Fdb]))[0]:
        return float(np.angle(Fb / Fa))
    if depth > 60 or abs(zb - za) < 1e-11: raise EdgeFail("edge through a zero near %s" % za)
    zm = (za + zb) / 2; Fm, Fdm = ds.ev([zm], xmin=xmin); Fm = Fm[0]; Fdm = Fdm[0]
    if stats is not None: stats['refine'] += 1
    if abs(Fm) < 1e-13: raise EdgeFail("|F| tiny on an edge at %s" % zm)
    return refine_arg(ds, za, zm, Fa, Fm, Fda, Fdm, xmin, depth + 1, stats) + refine_arg(ds, zm, zb, Fm, Fb, Fdm, Fdb, xmin, depth + 1, stats)

def seg_args(ds, zs, F, Fd, xmin, stats):
    """arg changes of each consecutive interval of a sampled line, refined where needed."""
    ok = _ok(zs[:-1], zs[1:], F[:-1], F[1:], Fd[:-1], Fd[1:])
    d = np.angle(F[1:] / F[:-1])
    for i in np.nonzero(~ok)[0]:
        d[i] = refine_arg(ds, zs[i], zs[i + 1], F[i], F[i + 1], Fd[i], Fd[i + 1], xmin, 0, stats)
    if np.min(np.abs(F)) < 1e-13: raise EdgeFail("|F| tiny on a grid line")
    return d

def step_for(ds, x, cap):
    return min(cap, 0.25 / ds.lam_eff(x))

def grid_windings(ds, X, Y, hcap=0.5, eps=1e-15, log=print):
    """X, Y: grid line coordinates (ascending). Returns winding[i,j] of cell [X_i,X_i+1] x [Y_j,Y_j+1], stats."""
    I = len(X) - 1; J = len(Y) - 1; stats = dict(refine=0, samples=0)
    # vertical lines: arg change on each [Y_j, Y_j+1] going up, at x = X_i
    V = np.zeros((I + 1, J))
    for i, x in enumerate(X):
        h = step_for(ds, x, hcap)
        for j in range(J):
            pass
        # uniform sampling of whole line with per-cell integer subdivision
        mj = [max(2, int(math.ceil((Y[j + 1] - Y[j]) / h))) for j in range(J)]
        # sample each cell edge separately but in one uniform sweep when cells are equal
        if len(set(np.round(np.diff(Y), 9))) == 1 and len(set(mj)) == 1:
            m = mj[0]; dz = 1j * (Y[1] - Y[0]) / m
            zs, F, Fd = ds.line_uniform(complex(x, Y[0]), dz, m * J, eps)
            d = seg_args(ds, zs, F, Fd, x, stats); stats['samples'] += len(zs)
            V[i] = d.reshape(J, m).sum(axis=1)
        else:
            for j in range(J):
                zs, F, Fd = ds.line_uniform(complex(x, Y[j]), 1j * (Y[j + 1] - Y[j]) / mj[j], mj[j], eps)
                V[i, j] = seg_args(ds, zs, F, Fd, x, stats).sum(); stats['samples'] += len(zs)
    # horizontal lines: arg change on each [X_i, X_i+1] going right, at y = Y_j
    Hh = np.zeros((I, J + 1))
    for i in range(I):
        h = step_for(ds, X[i], hcap); m = max(2, int(math.ceil((X[i + 1] - X[i]) / h)))
        for j, y in enumerate(Y):
            zs, F, Fd = ds.line_uniform(complex(X[i], y), (X[i + 1] - X[i]) / m, m, eps)
            Hh[i, j] = seg_args(ds, zs, F, Fd, X[i], stats).sum(); stats['samples'] += len(zs)
    W = (Hh[:, :-1] + V[1:, :] - Hh[:, 1:] - V[:-1, :]) / (2 * math.pi)
    Wr = np.rint(W)
    stats['max_frac'] = float(np.max(np.abs(W - Wr))) if W.size else 0.0
    return Wr.astype(int), stats

def box_winding(ds, x0, x1, y0, y1, eps=1e-15, stats=None):
    tot = 0.0
    for za, zb in ((complex(x0, y0), complex(x1, y0)), (complex(x1, y0), complex(x1, y1)),
                   (complex(x1, y1), complex(x0, y1)), (complex(x0, y1), complex(x0, y0))):
        xm = min(za.real, zb.real); h = step_for(ds, xm, 0.5)
        m = max(4, int(math.ceil(abs(zb - za) / h)))
        zs, F, Fd = ds.line_uniform(za, (zb - za) / m, m, eps)
        tot += seg_args(ds, zs, F, Fd, xm, stats if stats is not None else dict(refine=0)).sum()
    w = tot / (2 * math.pi)
    if abs(w - round(w)) > 0.05: raise EdgeFail("non-integer winding %.3f" % w)
    return int(round(w))

def newton(ds, w, eps=1e-17, maxit=60, maxstep=None):
    for it in range(maxit):
        F, Fd = ds.ev([w], xmin=w.real - 0.5, eps=eps); st = F[0] / Fd[0]
        if maxstep and abs(st) > maxstep: st *= maxstep / abs(st)
        w = w - st
        if abs(st) < 1e-14 * max(1, abs(w)): break
    F, Fd = ds.ev([w], xmin=w.real - 0.5, eps=eps)
    return w, abs(F[0]), abs(Fd[0]), it

SPLIT = 0.5137
def locate(ds, x0, x1, y0, y1, k, out, depth=0, eps=1e-15, stats=None, scale=1.0):
    """find the k zeros in the box (k = winding)."""
    if k == 0: return
    dx = x1 - x0; dy = y1 - y0
    if k == 1 and max(dx, dy) <= 2.0 * scale:
        w, r, fd, it = newton(ds, complex((x0 + x1) / 2, (y0 + y1) / 2), maxstep=0.5 * min(dx, dy) + 1e-3)
        mx = 1e-9 + 1e-6 * max(dx, dy)
        if x0 - mx <= w.real <= x1 + mx and y0 - mx <= w.imag <= y1 + mx and r < 1e-10:
            out.append(dict(w_re=w.real, w_im=w.imag, resid=r, absF=ds.ev_abs(w), dF=fd, box=[x0, x1, y0, y1]))
            return
    if depth > 80 or max(dx, dy) < 1e-9:
        out.append(dict(w_re=(x0 + x1) / 2, w_im=(y0 + y1) / 2, resid=float('nan'), mult=k, box=[x0, x1, y0, y1])); return
    if dx * 10 >= dy:   # split in x (cells are 1 x 10 in the grid's units)
        xm = x0 + SPLIT * dx
        ka = box_winding(ds, x0, xm, y0, y1, eps, stats); locate(ds, x0, xm, y0, y1, ka, out, depth + 1, eps, stats, scale)
        if k - ka: locate(ds, xm, x1, y0, y1, k - ka, out, depth + 1, eps, stats, scale)
    else:
        ym = y0 + SPLIT * dy
        ka = box_winding(ds, x0, x1, y0, ym, eps, stats); locate(ds, x0, x1, y0, ym, ka, out, depth + 1, eps, stats, scale)
        if k - ka: locate(ds, x0, x1, ym, y1, k - ka, out, depth + 1, eps, stats, scale)

def find_zeros(ds, X, Y, eps=1e-15, hcap=0.5, scale=1.0, log=print):
    W, st = grid_windings(ds, X, Y, hcap=hcap, eps=eps, log=log)
    out = []; lst = dict(refine=0)
    for i, j in zip(*np.nonzero(W)):
        if W[i, j] < 0: raise RuntimeError("negative winding: pole? %s" % ((i, j),))
        locate(ds, X[i], X[i + 1], Y[j], Y[j + 1], int(W[i, j]), out, 0, eps, lst, scale)
    st['locate_refine'] = lst['refine']; st['total_winding'] = int(W.sum())
    out.sort(key=lambda z: z['w_im'])
    return out, st
