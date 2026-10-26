"""sweep.py -- the L-sweep of the full spectrum of Q = Arch - Comb on span T or 0, at mpmath precision.
Usage: sage -python sweep.py SPAN DPS LMIN LMAX STEP EVERY NPROC OUT [funcs]
  every: use only every k-th grid point (for precision checks).  Writes one JSON line per L.
Functions: zeta (Q, W = Q + Pole, Q on M0-perp, mirror overlaps), eta, DH, arch-alone (zeta, eta), shuffled combs (zeta, eta; seeds 1..NSEED).
"""
import sys, os, json, time, random
import multiprocessing as mpc
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core, forms

SPAN = sys.argv[1]; DPS = int(sys.argv[2])
LMIN, LMAX, STEP = float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
EVERY = int(sys.argv[6]); NPROC = int(sys.argv[7]); OUT = sys.argv[8]
FUNCS = sys.argv[9].split(',') if len(sys.argv) > 9 else ['zeta', 'eta', 'DH', 'arch', 'shuf']
NSEED = 10
NMAX = 1096
GLN = int(os.environ.get('GLN', '240'))

def shuffle_perm(seed):
    rng = random.Random(seed)
    perm = {}
    j = 1
    while 2 ** j <= NMAX:
        blk = list(range(2 ** j, min(2 ** (j + 1), NMAX + 1)))
        img = blk[:]; rng.shuffle(img)
        for a, b in zip(blk, img): perm[a] = b
        j += 1
    return perm

def init():
    global BD, V, PERMS
    mp.mp.dps = DPS
    BD = forms.Builder(SPAN, GLN)
    lam = {'zeta': core.lam_zeta(NMAX), 'eta': core.lam_eta(NMAX), 'DH': core.lam_DH(NMAX)}
    V = {k: forms.vdict(v) for k, v in lam.items()}
    PERMS = {s: shuffle_perm(1000 + s) for s in range(1, NSEED + 1)}
    for s, p in PERMS.items():
        V['zeta_shuf%d' % s] = {p[n]: v for n, v in V['zeta'].items()}
        V['eta_shuf%d' % s] = {p[n]: v for n, v in V['eta'].items()}

def fl(x): return float(x)

def one(Lf):
    t0 = time.time()
    L = mp.mpf(Lf)
    tab = BD.trig_table(L, NMAX)
    out = {'L': Lf, 'ncomb': len(tab)}
    K = {}
    for F in ('zeta', 'eta', 'DH'):
        K[F], A0 = BD.arch(L, F)
    Lc, Li = core.chol_inv(A0)
    M0 = BD.M0(L)
    E = {}
    def eigs(name, Q, vectors=False):
        ev, vec, X = core.geig(Q, Li, vectors)
        E[name] = [fl(x) for x in ev]
        return ev, vec, X
    if 'zeta' in FUNCS:
        Cz = BD.comb(L, tab, V['zeta'])
        Qz = forms.msub(K['zeta'], Cz)
        ev, vec, X = eigs('zeta', Qz, vectors=True)
        Wz = forms.madd(Qz, forms.pole(M0))
        eigs('W_zeta', Wz)
        u = Li * mp.matrix(M0)                       # Cholesky coords of M0 functional
        E['zeta_perpM0'] = [fl(x) for x in core.compress_eigs(X, [u[i] for i in range(len(M0))])]
        Rp = 2 * sum(u[i] ** 2 for i in range(len(M0)))          # 2 M0^T Nm^-1 M0
        y = vec[0]                                   # lowest eigenvector, Cholesky coords, unit
        ov = abs(sum(y[i] * u[i] for i in range(len(M0))))        # <g, m> / ||g||
        nm_m = mp.sqrt(L / 2 + mp.sinh(L / 2))       # ||cosh(u/2) 1_window||
        out['zeta_extra'] = {'R_pole': fl(Rp), 'cos_s': fl(ov / mp.sqrt(Rp / 2)), 'cos_w': fl(ov / nm_m),
                             'lam1': fl(ev[0]), 'Phi': fl(-ev[0] / Rp), 'lam1_plus_Rpole': fl(ev[0] + Rp),
                             'lam1_str': mp.nstr(ev[0], 30), 'lam2_str': mp.nstr(ev[1], 30)}
    if 'eta' in FUNCS:
        Qe = forms.msub(K['eta'], BD.comb(L, tab, V['eta']))
        ev, _, _ = eigs('eta', Qe)
        out['eta_lam1_str'] = mp.nstr(ev[0], 30)
    if 'DH' in FUNCS:
        ev, _, _ = eigs('DH', forms.msub(K['DH'], BD.comb(L, tab, V['DH'])))
        out['DH_lam1_str'] = mp.nstr(ev[0], 30)
    if 'arch' in FUNCS:
        eigs('arch_zeta', K['zeta']); eigs('arch_eta', K['eta'])
    if 'shuf' in FUNCS:
        for s in range(1, NSEED + 1):
            eigs('zeta_shuf%d' % s, forms.msub(K['zeta'], BD.comb(L, tab, V['zeta_shuf%d' % s])))
            eigs('eta_shuf%d' % s, forms.msub(K['eta'], BD.comb(L, tab, V['eta_shuf%d' % s])))
    out['eig'] = E
    out['sec'] = time.time() - t0
    return out

if __name__ == '__main__':
    n = int(round((LMAX - LMIN) / STEP))
    grid = [round(LMIN + i * STEP, 6) for i in range(0, n + 1, EVERY)]
    T0 = time.time()
    done = set()
    if os.path.exists(OUT):
        for line in open(OUT):
            try: done.add(json.loads(line)['L'])
            except Exception: pass
    grid = [x for x in grid if x not in done]
    print('span %s dps %d: %d L values to do (%d done), %d procs' % (SPAN, DPS, len(grid), len(done), NPROC), flush=True)
    # interleave so that progress covers the range
    with mpc.get_context('fork').Pool(NPROC, initializer=init) as pool, open(OUT, 'a') as fo:
        k = 0
        for r in pool.imap_unordered(one, grid, chunksize=1):
            fo.write(json.dumps(r) + '\n'); fo.flush(); k += 1
            if k % 50 == 0 or k == len(grid):
                print('[%7.1fs] %d/%d  last L=%.3f %.1fs/pt' % (time.time() - T0, k, len(grid), r['L'], r['sec']), flush=True)
    print('done %.1fs' % (time.time() - T0))
