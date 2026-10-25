"""
gram_dual.py -- the Gram candidate with the dual orbit at the shifted frequency log(m/N0).  Cached data only.

Inputs (read-only):
  ../pontryagin_index/pencil_level_<p>.npz : orbit Grams over n, m = 1..N-1 (E, Pen2, Pen3) for photon, P0~, Peta~.
  ../brandt_rows/rows_<p>.npz              : G[r, s](k) = <P_r~, B(k) P_s~> = P_r^* M(k) P_s, k <= NMAX (7560, 34275);
                                             D_f<f>_r1 (the dual coefficients of ../level_explicit), sig (sigma').
  ../brandt_rows/data_<p>.json             : M(k) on the CM block (for the W check, k = p), units, CM cells.
  window machinery: ../pontryagin_index/pontryagin_windows.py, ../joint_weil/joint_weil.py (imported, not copied).
No Brandt module is built, no zeros are computed.

Hecke algebra (B(k) self-adjoint for <x,y> = x^* diag(u)^-1 y, p not dividing m, n, q):
  <B(m) P_a~, B(n) P_b~>       = sum_{d | (m,n)} d G[a,b](mn/d^2)
  Pen_q(x, y) = <x, (4q - B(q)^2) y> = 3q <x, y> - <x, B(q^2) y>        (B(q)^2 = B(q^2) + q)
  <P_a~, B(q^2) B(m) P_b~>     = sum_{d | (q^2, m)} d G[a,b](q^2 m/d^2)
  W := B(p).  Measured: M(p) on the CM block = 2 * permutation (fixing x_0 at 5003, x_2 at 20021), |G[1,2](p)| = <P,P> = 6,
  so W P_eta~ = phase * P_etabar~ exactly (Cauchy-Schwarz equality), phase = G[2,1](p)/6; W P0~ = P0~, W 1 = 1.
  Then <P_eta~, B(m) W P_eta~> = phase * G[1,2](m) = D(m) of level_explicit (checked).

Candidates (one vector per basis function g_i; A_ii = autocorrelation of g_i, support |t| < L = log N):
  lit:  v_i = sum_{2<=n<N} A_ii(log n) n^-1/2 B(n) P + sigma * sum_{m in dual range} A_ii(f(m)) e^{-f(m)/2} B(m) Y,
        f(m) = log(m/N0) (main), log(m/N) (variant), log m (wrong-frequency control); Y = W P (main) or Pbar (variant).
        Gram_ij = Re <v_i, v_j> (Eichler) or Re Pen_q(v_i, v_j).
  bil:  Bil_ij = sum_n A_ij(log n) n^-1/2 c(n) + sigma * sum_m A_ij(f(m)) e^{-f(m)/2} c'(m),
        c(n) = X(P, B(n) P), c'(m) = X(P, B(m) Y), X = Eichler or Pen_q   (the polarized version, as pencil_compare.py).
Dual weight: e^{-f(m)/2} = (m/N0)^{-1/2} (the brief); variant 'brief-w32': (m/N0)^{-3/2} (the explicit formula's e^{-lambda(2-c)} at c = 1/2).
Dual ranges: 'brief' = N0 <= m <= N0 e^{R}, R = (log N)/2 (the brief's range); 'full' = all m with f(m) < L (A's support),
cut at the largest m the cache supports.  Cache limits (k = argument of G must be <= NMAX):
  bil: Eichler m <= NMAX, Pen_q m <= NMAX/q^2;  lit: cross block (N-1) m <= NMAX and dual block m m' <= NMAX
  (Eichler); Pen_q lit with a dual part needs q^2 (N-1) N0 <= NMAX: never satisfied.
Comparison (pencil_compare.compare): L2-orthonormal coordinates, best scalar c, d = ||Q~ - c X~|| / ||Q~||.
  sigma = +1, -1, best (1-D minimisation of d over real sigma); 'free' = least squares on the separate pieces
  (bil: two scalars a X_dir + b X_dual; lit: three, a G_DD + b (G_DY + G_YD) + c G_YY).
Usage: python3 gram_dual.py  -> gram_dual.json
"""
import os, sys, json, math, time, importlib.util
import numpy as np
from scipy.linalg import eigh, cholesky, solve_triangular
from scipy.optimize import minimize_scalar

HERE = os.path.dirname(os.path.abspath(__file__))
PI = os.path.join(HERE, '..', 'pontryagin_index')
BR = os.path.join(HERE, '..', 'brandt_rows')
def _imp(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _imp('joint_weil', os.path.join(HERE, '..', 'joint_weil', 'joint_weil.py'))
pw = _imp('pw', os.path.join(PI, 'pontryagin_windows.py'))
pc = _imp('pc', os.path.join(PI, 'pencil_compare.py'))
T0 = time.time()
def say(*a): print('[%7.1fs]' % (time.time() - T0), *a, flush=True)
LEVELS = (5003, 20021)
FIXCELL = {5003: 0, 20021: 2}
W3 = np.exp(2j * np.pi / 3)


def divisors_common(a, b):
    g = math.gcd(a, b)
    return [d for d in range(1, g + 1) if g % d == 0]


class Level:
    def __init__(self, p):
        self.p = p
        Z = np.load(os.path.join(BR, 'rows_%d.npz' % p))
        self.G = Z['G']; self.NMAX = int(Z['NMAX']); self.N = int(Z['window']); self.N0 = self.N + 1
        self.sig = Z['sig']; self.D = Z['D_f%d_r1' % FIXCELL[p]]
        # sigma'(m) = sigma(m / p^v) beyond NMAX for the photon (B(m) 1 = sigma'(m) 1); equal to Z['sig'] on m <= NMAX
        top = (self.N + 1) * self.N + 10
        sg = np.zeros(top + 1)
        for dd in range(1, top + 1): sg[dd::dd] += dd
        for m in range(p, top + 1, p):
            mm = m
            while mm % p == 0: mm //= p
            sg[m] = sg[mm]
        kk = min(top, self.NMAX) + 1
        assert np.max(np.abs(sg[1:kk] - self.sig[1:kk])) == 0
        self.sig = sg if top > self.NMAX else self.sig
        d = json.load(open(os.path.join(BR, 'data_%d.json' % p)))
        self.units = d['units']; self.CM = d['CM']; self.mass = (p - 1) / 24.0
        self.Mp = np.array(d['M'][p])
        self.npz = np.load(os.path.join(PI, 'pencil_level_%d.npz' % p))
        self.PP = float(sum(self.units[a] for a in self.CM))
        self.phase = complex(self.G[2, 1][p]) / self.PP              # W P_eta~ = phase P_etabar~
        self.phase0 = complex(self.G[0, 0][p]) / self.PP             # W P0~ = phase0 P0~

    def checks(self):
        out = {'NMAX': self.NMAX, 'N': self.N, 'N0': self.N0,
               'M(p) on CM block (= 2 * permutation)': self.Mp.tolist(),
               '|G[1,2](p)| / <P,P>  (1 => W P_eta = phase P_etabar exactly)': abs(self.G[1, 2][self.p]) / self.PP,
               'phase = G[2,1](p)/<P,P>': [self.phase.real, self.phase.imag],
               'phase0 = G[0,0](p)/<P,P> (W P0 = phase0 P0)': [self.phase0.real, self.phase0.imag],
               'max|D(m) - phase G[1,2](m)|': float(np.max(np.abs(self.D - self.phase * self.G[1, 2]))),
               'first m with D(m) != 0': int(np.nonzero(np.abs(self.D) > 1e-9)[0][0]),
               'max|G[1,2](m)|, m <= N': float(np.max(np.abs(self.G[1, 2][:self.N + 1])))}
        # Hecke-from-G vs the cached orbit Grams of pencil_level (n, m < N)
        for name, (a, b) in (('Peta', (1, 1)), ('P0', (0, 0))):
            E = self.npz['%s_E' % name]
            Eh = np.array([[self.E_ab(a, b, m, n).real for n in range(1, self.N)] for m in range(1, self.N)])
            out['max|E_hecke - E_cached| %s' % name] = float(np.max(np.abs(E - Eh)))
            for q in (2, 3):
                Pen = self.npz['%s_Pen%d' % (name, q)]
                ok = [(m, n) for m in range(1, self.N) for n in range(1, self.N) if q * q * m * n <= self.NMAX]
                dev = max(abs(Pen[m - 1, n - 1] - self.Pen_ab(a, b, m, n, q).real) for (m, n) in ok)
                out['max|Pen%d_hecke - Pen%d_cached| %s over %d entries with q^2 mn <= NMAX' % (q, q, name, len(ok))] = float(dev)
        return out

    def E_ab(self, a, b, m, n):
        k = 0j
        for d in divisors_common(m, n):
            j = m * n // (d * d)
            if j > self.NMAX: raise IndexError(j)
            k += d * self.G[a, b][j]
        return k

    def Bq2_ab(self, a, b, m, n, q):        # <B(m)P_a, B(q^2) B(n) P_b> = sum_e e <B(m)P_a, B(q^2 n/e^2) P_b>
        s = 0j
        for e in divisors_common(q * q, n):
            s += e * self.E_ab(a, b, m, q * q * n // (e * e))
        return s

    def Pen_ab(self, a, b, m, n, q):
        return 3 * q * self.E_ab(a, b, m, n) - self.Bq2_ab(a, b, m, n, q)


def best_sigma(f):
    """minimise f(sigma) over real sigma: coarse grid then bounded refinement."""
    grid = np.concatenate([-np.logspace(3, -3, 61), [0.0], np.logspace(-3, 3, 61)])
    vals = [f(s) for s in grid]
    k = int(np.argmin(vals))
    lo, hi = grid[max(k - 1, 0)], grid[min(k + 1, len(grid) - 1)]
    r = minimize_scalar(f, bounds=(min(lo, hi), max(lo, hi)), method='bounded', options={'xatol': 1e-10})
    return (float(r.x), float(r.fun)) if r.fun <= vals[k] else (float(grid[k]), float(vals[k]))


def lsq_pieces(T, pieces, R):
    Tt = pc.ortho(T, R).ravel()
    Xs = np.array([pc.ortho(X, R).ravel() for X in pieces]).T
    coef, *_ = np.linalg.lstsq(Xs, Tt, rcond=None)
    return [float(c) for c in coef], float(np.linalg.norm(Tt - Xs @ coef) / np.linalg.norm(Tt))


def mirror_cos(X, Nm, M0):
    ev, V = eigh(0.5 * (X + X.T), Nm)
    v = V[:, 0]
    Ni = np.linalg.solve(Nm, M0)
    return float(ev[0]), float(abs(v @ M0) / math.sqrt((v @ Nm @ v) * (M0 @ Ni)))


def run(lev, kind, rng):
    p, N, N0, L = lev.p, lev.N, lev.N0, math.log(lev.N)
    win = pw.make_window(L, kind, 'lo'); Nm = win.Nm; R = cholesky(Nm); M = win.M
    Nlam, ns, lam, _ = jw.load_lambda(p); assert Nlam == N
    rowlam = {'Z0': np.concatenate([[0, 0], lam['0']]), 'eta': np.concatenate([[0, 0], lam['1']])}
    C = pw.combs(win, rowlam, {k: N - 1 for k in rowlam})
    K108 = win.arch108()
    targets = {'Q_eta': K108 - C['eta'], 'Arch108': K108, '-Comb_eta': -C['eta'],
               'Q_Z0': K108 - C['Z0'], '-Comb_Z0': -C['Z0'], '-Pole': -win.pole}
    Acache = {}
    def A(t):
        if t >= L or t < 0: return np.zeros((M, M))
        key = round(t, 14)
        if key not in Acache: Acache[key] = win.A(t)
        return Acache[key]
    mbrief = int(math.floor(N0 * math.exp(L / 2)))
    out = {'p': p, 'N': N, 'N0': N0, 'L': L, 'M': M, 'kind': kind, 'm_brief_max': mbrief}
    # direct parts
    dn = list(range(2, N))
    Ad = np.array([A(math.log(n)) for n in dn])                 # (N-2, M, M)
    sq = np.sqrt(np.array(dn, float))
    wd = np.array([Ad[:, i, i] for i in range(M)]) / sq[None, :]  # (M, N-2) lit weights
    say('p=%d %s: window ready, direct weights' % (p, kind))

    rows = {}
    def record(key, X_parts, tlist, kindfit):
        """X_parts: bil -> (Xd, Xf); lit -> (GDD, GX, GFF). Store distances for sigma = +1, -1, best, free."""
        res = {}
        if kindfit == 'bil':
            Xd, Xf = X_parts
            Xs = lambda s: Xd + s * Xf
        else:
            GDD, GX, GFF = X_parts
            Xs = lambda s: GDD + s * GX + s * s * GFF
        res['norm ratio |dual part| / |direct part| (L2 coords)'] = float(
            np.linalg.norm(pc.ortho(X_parts[-1], R)) / max(np.linalg.norm(pc.ortho(X_parts[0], R)), 1e-300))
        for s in (1.0, -1.0):
            X = Xs(s)
            ins, ev = pc.inert(X, Nm)
            e1, cm = mirror_cos(X, Nm, win.M0)
            r = {'inertia': ins, 'eig_min': float(ev[0]), 'eig_max': float(ev[-1]), 'mirror cos of lowest eigvec': cm}
            for tn in tlist: r['d ' + tn] = pc.compare(targets[tn], X, R)['d']
            res['sigma=%+d' % s] = r
        for tn in tlist:
            sb, db = best_sigma(lambda s: pc.compare(targets[tn], Xs(s), R)['d'])
            X = Xs(sb); ins, ev = pc.inert(X, Nm)
            coef, dfree = lsq_pieces(targets[tn], list(X_parts), R)
            cfit = pc.compare(targets[tn], X, R)['c']
            insf, _ = pc.inert(cfit * X, Nm) if cfit else (None, None)
            e1f, cmf = mirror_cos(cfit * X, Nm, win.M0) if cfit else (None, None)
            res['best ' + tn] = {'sigma': sb, 'd': db, 'inertia': ins, 'free coef': coef, 'd free': dfree,
                                 'scalar c': cfit, 'inertia of c X': insf, 'mirror cos of lowest eigvec of c X': cmf,
                                 'sigma* |X_dual|/|X_dir|': abs(sb) * float(np.linalg.norm(pc.ortho(X_parts[-1], R)) / max(np.linalg.norm(pc.ortho(X_parts[0], R)), 1e-300))}
        rows[key] = res

    def Xmetric_c(P, metric, kind_c, m):
        """c(m) = X(P, B(m) P) (kind_c = 'dir') or X(P, B(m) Y) for Y = W P ('W') / Pbar ('bar')."""
        if P == 'photon':
            k = 1.0 if metric == 'E' else (4 * int(metric[-1]) - (int(metric[-1]) + 1) ** 2)
            return lev.mass * lev.sig[m] * k
        a = 1 if P == 'Peta' else 0
        b = a if (kind_c == 'dir' or P == 'P0') else 2
        ph = 1.0
        if kind_c == 'W': ph = lev.phase if P == 'Peta' else lev.phase0
        if metric == 'E': v = lev.E_ab(a, b, 1, m)
        else: v = lev.Pen_ab(a, b, 1, m, int(metric[-1]))
        return ph * v

    freq = {'N0': lambda m: math.log(m / N0), 'N': lambda m: math.log(m / N), 'wrong': lambda m: math.log(m)}
    start = {'N0': N0, 'N': N, 'wrong': N0}

    # ---------------- bil
    for P in ('Peta', 'P0', 'photon'):
        tl = ['Q_eta', 'Arch108', '-Comb_eta'] if P == 'Peta' else ['Q_Z0', 'Arch108', '-Comb_Z0', '-Pole', 'Q_eta']
        for metric in ('E', 'Pen2', 'Pen3'):
            cd = np.array([Xmetric_c(P, metric, 'dir', n) for n in dn])
            imag_d = float(np.max(np.abs(np.imag(cd))))
            Xd = np.tensordot(np.real(cd) / sq, Ad, axes=1)
            variants = [('W', 'N0', 'brief'), ('W', 'N0', 'full'), ('W', 'N', 'brief'), ('W', 'wrong', 'brief'), ('W', 'N0', 'brief-randphase'), ('W', 'N0', 'brief-w32')]
            if P == 'Peta': variants.insert(1, ('bar', 'N0', 'brief'))
            qq = 1 if metric == 'E' else int(metric[-1]) ** 2
            for (Y, fr, rg) in variants:
                f = freq[fr]; m0 = start[fr]
                if rg.startswith('brief'): m1 = mbrief
                else: m1 = int(math.ceil(N0 * math.exp(L))) if fr == 'N0' else mbrief
                cap = lev.NMAX // qq if P != 'photon' else 10 ** 9
                m1c = min(m1, cap)
                ms = [m for m in range(m0, m1c + 1) if f(m) < L]
                cf = np.array([Xmetric_c(P, metric, Y, m) for m in ms]) if ms else np.zeros(0)
                if rg.endswith('randphase'):
                    cf = cf * np.exp(2j * np.pi * rng.random(len(cf)))
                imag_f = float(np.max(np.abs(np.imag(cf)))) if len(cf) else 0.0
                ex = 1.5 if rg.endswith('w32') else 0.5
                wts = np.array([math.exp(-ex * f(m)) for m in ms])
                Xf = np.tensordot(np.real(cf) * wts, np.array([A(f(m)) for m in ms]), axes=1) if ms else np.zeros((M, M))
                key = 'bil %s %s Y=%s f=log(m/%s) range=%s' % (P, metric, Y, {'N0': 'N0', 'N': 'N', 'wrong': '1'}[fr], rg)
                record(key, (Xd, Xf), tl, 'bil')
                rows[key]['dual m range used'] = [ms[0], ms[-1]] if ms else None
                rows[key]['dual range wanted'] = [m0, m1]
                rows[key]['cut by cache'] = bool(m1c < m1 and any(f(m) < L for m in range(m1c + 1, m1 + 1)))
                rows[key]['max freq reached / L'] = (f(ms[-1]) / L) if ms else None
                rows[key]['max|imag c| dir, dual (real part used)'] = [imag_d, imag_f]
        say('p=%d %s: bil %s done' % (p, kind, P))

    # ---------------- lit (Gram of v_i)
    for P in ('Peta', 'P0', 'photon'):
        tl = ['Q_eta', 'Arch108', '-Comb_eta'] if P == 'Peta' else ['Q_Z0', 'Arch108', '-Comb_Z0', '-Pole', 'Q_eta']
        for metric in ('E', 'Pen2', 'Pen3'):
            Edir = lev.npz['%s_%s' % (P, metric)][1:, 1:]          # n, m = 2..N-1, cached
            GDD = wd @ Edir @ wd.T
            variants = [('W', 'N0', 'brief'), ('W', 'N0', 'full'), ('W', 'N', 'brief'), ('W', 'wrong', 'brief'), ('W', 'N0', 'brief-randphase'), ('W', 'N0', 'brief-w32')]
            if P == 'Peta': variants.insert(1, ('bar', 'N0', 'brief'))
            for (Y, fr, rg) in variants:
                f = freq[fr]; m0 = start[fr]
                m1 = mbrief if rg.startswith('brief') else int(math.ceil(N0 * math.exp(L)))
                ms_all = [m for m in range(m0, m1 + 1) if f(m) < L]
                key = 'lit %s %s Y=%s f=log(m/%s) range=%s' % (P, metric, Y, {'N0': 'N0', 'N': 'N', 'wrong': '1'}[fr], rg)
                if P == 'photon':
                    ms = ms_all
                else:
                    if metric != 'E' and ms_all:
                        rows[key] = {'not computable': 'Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = %d > NMAX = %d'
                                     % ((int(metric[-1]) ** 2) * (N - 1) * ms_all[0], lev.NMAX)}
                        continue
                    mcap = min(lev.NMAX // (N - 1), int(math.isqrt(lev.NMAX)))
                    ms = [m for m in ms_all if m <= mcap]
                    if ms_all and not ms:
                        rows[key] = {'not computable': 'dual block needs G(m m\') with m, m\' >= %d: %d > NMAX = %d'
                                     % (ms_all[0], ms_all[0] ** 2, lev.NMAX)}
                        continue
                ex = 1.5 if rg.endswith('w32') else 0.5
                wf = np.array([[A(f(m))[i, i] * math.exp(-ex * f(m)) for m in ms] for i in range(M)]) if ms else np.zeros((M, 0))
                ph = np.ones(len(ms), complex)
                if rg.endswith('randphase'): ph = np.exp(2j * np.pi * rng.random(len(ms)))
                if P == 'photon':
                    k = 1.0 if metric == 'E' else (4 * int(metric[-1]) - (int(metric[-1]) + 1) ** 2)
                    sd = lev.sig[2:N]; sf = lev.sig[np.array(ms, int)] * ph if ms else np.zeros(0)
                    s_d = wd @ sd; s_f = wf @ sf if ms else np.zeros(M, complex)
                    GX = lev.mass * k * (np.outer(s_d, np.real(s_f)) + np.outer(np.real(s_f), s_d))
                    GFF = lev.mass * k * np.real(np.outer(np.conj(s_f), s_f))
                else:
                    a = 1 if P == 'Peta' else 0
                    b = a if (Y == 'W' and P == 'P0') or P == 'P0' else 2
                    yph = (lev.phase if P == 'Peta' else lev.phase0) if Y == 'W' else 1.0
                    Ecross = np.array([[yph * lev.E_ab(a, b, n, m) for m in ms] for n in dn]) * ph[None, :]   # <B(n)P, B(m)Y>
                    Eff = np.array([[np.conj(ph[i]) * ph[j] * lev.E_ab(b, b, ms[i], ms[j]) for j in range(len(ms))] for i in range(len(ms))]) if ms else np.zeros((0, 0))
                    Cx = wd @ Ecross @ wf.T
                    GX = np.real(Cx + Cx.conj().T)
                    GFF = np.real(wf @ Eff @ wf.T)
                record(key, (GDD, GX, GFF), tl, 'lit')
                rows[key]['dual m range used'] = [ms[0], ms[-1]] if ms else None
                rows[key]['dual range wanted'] = [m0, m1]
                rows[key]['max freq reached / L'] = (f(ms[-1]) / L) if ms else None
        say('p=%d %s: lit %s done' % (p, kind, P))
    out['rows'] = rows
    out['A evaluations'] = len(Acache)
    return out


if __name__ == '__main__':
    rng = np.random.default_rng(20261024)
    res = {'conventions': __doc__}
    for p in LEVELS:
        lev = Level(p)
        ck = lev.checks(); res['checks_%d' % p] = ck
        say('checks p=%d:' % p, json.dumps(ck, default=str))
        for kind in ('thesis', 'cosine'):
            r = run(lev, kind, rng)
            res['%s_%d' % (kind, p)] = r
            json.dump(res, open(os.path.join(HERE, 'gram_dual.json'), 'w'), indent=1, default=float)
    res['runtime_s'] = time.time() - T0
    json.dump(res, open(os.path.join(HERE, 'gram_dual.json'), 'w'), indent=1, default=float)
    say('saved gram_dual.json')
