"""
zeros.py -- zeros of a completed L-type function Lambda(s) = Lambda(1-s) (real on the real axis) up to height H:
  line: sign changes of Z(t) = Lambda(1/2 + it) on a 0.02 grid, refined by bisection;
  box : argument principle (adaptive phase tracking, max phase step 0.7) on [1-sg, sg] x [ta, tb] for strips;
  off-line: strips with N_box > N_line are searched in the right half (quadrisection + findroot).
Usage: sage -python zeros.py NAME H NPROC     NAME in DH, B3, B0.5, ZK, L2, CHI4
"""
import sys, json, time, math, cmath
import multiprocessing as mpc
import mpmath as mp
from common import *

mp.mp.dps = 25
CFG = {  # name: (Lambda, sigma0 (box right edge), t1, strip height)
    'DH':   (lambda: Lam_DH, 1.45, 0.3, 5.0),
    'B3':   (lambda: Lam_Bc(3), 2.7, 0.5, 5.0),
    'B0.5': (lambda: Lam_Bc(0.5), 1.8, 0.5, 5.0),
    'ZK':   (lambda: Lam_Bc(1), 1.2, 0.5, 5.0),
    'L2':   (lambda: Lam_Bc(-1), 1.2, 0.5, 5.0),
}
NAME = sys.argv[1]; H = float(sys.argv[2]); NPROC = int(sys.argv[3]) if len(sys.argv) > 3 else 3
LAM = CFG[NAME][0]()
SG, T1, STRIP = CFG[NAME][1:]


def seg_phase(cache, a, b, maxstep=0.7, base=0.25):
    """phase change of Lambda along the straight segment a->b (complex numbers), adaptive."""
    def val(z):
        key = (round(z.real, 12), round(z.imag, 12))
        if key not in cache: cache[key] = complex(LAM(mp.mpc(z.real, z.imag)) / mp.mpf(1))
        return cache[key]
    # NB: Lambda can be ~1e-40 at height 100; complex() of mpc handles exponent range >= 1e-308 (ok: >= e^{-pi*100/4}=1e-34)
    n0 = max(1, int(math.ceil(abs(b - a) / base)))
    pts = [a + (b - a) * k / n0 for k in range(n0 + 1)]
    total = 0.0
    stack = [(pts[k], pts[k + 1], 0) for k in range(n0)][::-1]
    while stack:
        p, q, depth = stack.pop()
        d = cmath.phase(val(q) / val(p))
        if abs(d) > maxstep and depth < 22 and abs(q - p) > 1e-7:
            m = (p + q) / 2
            stack.append((m, q, depth + 1)); stack.append((p, m, depth + 1))
        else:
            total += d
    return total


def count_box(x0, x1, t0, t1, cache=None):
    cache = {} if cache is None else cache
    v = [complex(x0, t0), complex(x1, t0), complex(x1, t1), complex(x0, t1), complex(x0, t0)]
    tot = sum(seg_phase(cache, v[k], v[k + 1]) for k in range(4))
    return tot / (2 * math.pi)


def Zline(t):
    v = LAM(mp.mpc(0.5, t))
    return v.real, abs(v.imag)


def line_chunk(args):
    t0, t1, step = args
    n = int(round((t1 - t0) / step))
    out = []
    for k in range(n + 1):
        t = t0 + k * step
        z, im = Zline(mp.mpf(t))
        out.append((t, float(mp.sign(z)), float(im / (abs(z) + mp.mpf(10) ** -300))))
    return out


def strip_count(args):
    ta, tb = args
    return (ta, tb, count_box(1 - SG, SG, ta, tb))


def half_count(args):
    x0, x1, ta, tb = args
    return count_box(x0, x1, ta, tb)


def find_offline(ta, tb, x0, x1):
    """zeros in right half box (x0, x1) x (ta, tb): recursive quadrisection, then findroot from the centre."""
    res = []
    def rec(xa, xb, ya, yb, depth):
        n = count_box(xa, xb, ya, yb)
        ni = int(round(n))
        if abs(n - ni) > 0.15:
            # unreliable: split anyway
            ni = 1 if depth < 14 else 0
        if ni == 0: return
        if (xb - xa) < 0.02 and (yb - ya) < 0.02 or depth > 14:
            z0 = mp.mpc((xa + xb) / 2, (ya + yb) / 2)
            try:
                z = mp.findroot(LAM, z0, tol=1e-18, maxsteps=60)
                res.append((z, ni))
            except Exception as e:
                res.append((z0, -ni))
            return
        xm, ym = (xa + xb) / 2, (ya + yb) / 2
        for (a, b) in ((xa, xm), (xm, xb)):
            for (c, d) in ((ya, ym), (ym, yb)):
                rec(a, b, c, d, depth + 1)
    rec(x0, x1, ta, tb, 0)
    return res


def offline_worker(ab):
    return find_offline(ab[0], ab[1], 0.5 + 0.004, SG + 0.02)


if __name__ == '__main__':
    t_start = time.time()
    out = {'name': NAME, 'sigma_box': [1 - SG, SG], 'T1': T1, 'H': H}
    pool = mpc.get_context('fork').Pool(NPROC)
    # ---- line scan
    step = 0.02
    nchunk = NPROC * 8
    edges = [T1 + (H - T1) * k / nchunk for k in range(nchunk + 1)]
    # make each chunk contain an integer number of steps
    chunks = []
    t = T1
    pts_all = []
    for res in pool.map(line_chunk, [(edges[k], edges[k + 1], (edges[k + 1] - edges[k]) / max(1, int(round((edges[k + 1] - edges[k]) / step)))) for k in range(nchunk)]):
        pts_all.extend(res[:-1] if res is not None else [])
    last = line_chunk((H, H, step))
    pts_all.extend(last)
    pts_all.sort()
    maximag = max(p[2] for p in pts_all)
    sc = [(pts_all[k][0], pts_all[k + 1][0]) for k in range(len(pts_all) - 1) if pts_all[k][1] != pts_all[k + 1][1]]
    print('[%.0fs] line scan: %d points, %d sign changes, max |Im|/|Re| on the line = %.1e' % (time.time() - t_start, len(pts_all), len(sc), maximag), flush=True)
    zl = []
    for (a, b) in sc:
        f = lambda t: LAM(mp.mpc(0.5, t)).real
        try:
            r = mp.findroot(f, (a, b), solver='anderson', tol=1e-20, maxsteps=100)
        except Exception:
            lo, hi = mp.mpf(a), mp.mpf(b)
            flo = f(lo)
            for _ in range(60):
                mid = (lo + hi) / 2; fm = f(mid)
                if (fm > 0) == (flo > 0): lo, flo = mid, fm
                else: hi = mid
            r = (lo + hi) / 2
        zl.append(float(r))
    out['line_zeros'] = zl
    # ---- strips
    edges = [T1 + k * STRIP for k in range(int(math.ceil((H - T1) / STRIP)))] + [H]
    edges = sorted(set([e for e in edges if e <= H] + [H]))
    strips = list(zip(edges[:-1], edges[1:]))
    cnt = pool.map(strip_count, strips)
    rows = []
    for (ta, tb, nb) in cnt:
        nl = sum(1 for z in zl if ta < z <= tb)
        rows.append({'t0': ta, 't1': tb, 'N_box': nb, 'N_line': nl})
        print('  strip [%.1f, %.1f]: N_box = %.3f  N_line = %d  diff = %.3f' % (ta, tb, nb, nl, nb - nl), flush=True)
    out['strips'] = rows
    Nb = sum(r['N_box'] for r in rows); Nl = len(zl)
    print('TOTAL t in [%.1f, %.1f]: N_box = %.3f, N_line = %d' % (T1, H, Nb, Nl), flush=True)
    out['N_box_total'] = Nb; out['N_line_total'] = Nl
    # ---- off-line zeros: strips with excess; search right half-box
    off = []
    todo = [(r['t0'], r['t1']) for r in rows if abs(r['N_box'] - r['N_line']) > 0.4]
    sub = []
    for (ta, tb) in todo:
        k = 5
        for j in range(k):
            sub.append((ta + (tb - ta) * j / k, ta + (tb - ta) * (j + 1) / k))
    found = pool.map(offline_worker, sub)
    for res in found:
        for z, ni in res:
            off.append((float(z.real), float(z.imag), ni))
    # dedupe
    ded = []
    for z in sorted(off, key=lambda x: x[1]):
        if not any(abs(z[1] - y[1]) < 1e-6 and abs(z[0] - y[0]) < 1e-6 for y in ded):
            ded.append(z)
    out['offline_right_halfplane'] = ded
    print('right-half-plane zeros (beta > 0.504) found by quadrisection+findroot: %d' % len(ded), flush=True)
    for z in ded: print('   beta = %.10f  gamma = %.8f  (box multiplicity %d)' % z, flush=True)
    out['elapsed_s'] = time.time() - t_start
    json.dump(out, open('zeros_%s.json' % NAME, 'w'), indent=1)
    print('done %.0fs' % out['elapsed_s'])
