# fe_run.py -- flow_entropy: the matrices. Q^(X) (pcore.LevelForms.QX, unchanged engine) on an X grid, the half-row check at
# every grid point, Q^(X +- h) for central differences, and the shuffled-sign dual-row control (proposal.md, 2026-10-29).
# Usage (from the repository root): sage -python compute/sage/flow_entropy/fe_run.py <p> <out.npz> [workers]
# Levels and grids are the registered ones (proposal.md); the cached rows are read in place (l5core.BR), never copied.
import os, sys, math, time, json
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "../positive_chase"), os.path.join(HERE, "../link5")]
import numpy as np
from multiprocessing import Pool
import pcore
from pcore import LevelForms, load_rows, series_from_row

SEED = 20261029
A = {'L2': math.log(46) / 2, 'L4': math.log(46) / 4}

def plan(p):
    if p == 5003:
        Xs = [2.5 + 0.125 * k for k in range(45)]; sup = ['L2', 'L4']; hs = [0.02, 0.05]; shuf = True
    elif p == 20021:
        Xs = [2.5 + 0.25 * k for k in range(23)]; sup = ['L2', 'L4']; hs = [0.05]; shuf = False
    elif p == 50021:
        Xs = [2.5, 3.5, 5.0, 8.0]; sup = ['L2']; hs = [0.05]; shuf = False   # shrunk at run time from 7 X (time cap)
    else:
        raise SystemExit("level not registered")
    return Xs, sup, hs, shuf

_cache = {}
def lf_for(p, tag):
    if (p, tag) not in _cache:
        S, D = load_rows(p, ext=False)
        lf = LevelForms(p, A[tag], S, D)
        Dh = D.copy(); Dh[len(D) // 2:] = 0; lf.half = series_from_row(Dh)[1:]
        rng = np.random.default_rng(SEED); eps = rng.choice([-1.0, 1.0], size=len(D)); eps[:lf.N1 + 1] = 1.0
        lf.shuf = series_from_row(D * eps)[1:]
        _cache[(p, tag)] = lf
    return _cache[(p, tag)]

def job(t):
    p, tag, var, X = t
    lf = lf_for(p, tag)
    if var == 'real': Q, info = lf.QX(X)
    elif var == 'half': Q, info = lf.QX(X, *lf.half)
    elif var == 'shuf': Q, info = lf.QX(X, *lf.shuf)
    return t, Q, dict(floor=info['floor'], nterms=info['nterms'], dropped=info['dropped'], min_den=info['min_den'])

if __name__ == '__main__':
    p = int(sys.argv[1]); out = sys.argv[2]; nw = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    assert not os.path.exists(out), "refusing to overwrite " + out
    Xs, sup, hs, shuf = plan(p)
    tasks = []
    for tag in sup:
        for X in Xs:
            tasks.append((p, tag, 'real', X)); tasks.append((p, tag, 'half', X))
            for h in hs:
                tasks += [(p, tag, 'real', round(X + h, 6)), (p, tag, 'real', round(X - h, 6))]
            if shuf and tag == 'L2':
                tasks += [(p, tag, 'shuf', X), (p, tag, 'shuf', round(X + 0.05, 6)), (p, tag, 'shuf', round(X - 0.05, 6))]
    tasks = sorted(set(tasks))
    t0 = time.time(); print("p=%d: %d I_X evaluations, %d workers" % (p, len(tasks), nw), flush=True)
    res = {}; meta = {}
    with Pool(nw) as pool:
        for i, (t, Q, info) in enumerate(pool.imap_unordered(job, tasks)):
            k = "%s|%s|%.6f" % (t[1], t[2], t[3]); res[k] = Q; meta[k] = info
            if i % 20 == 0: print("  %d/%d  %.0fs" % (i, len(tasks), time.time() - t0), flush=True)
    for tag in sup:
        lf = lf_for(p, tag); res[tag + "|Qeta"] = lf.Qeta; res[tag + "|A0"] = lf.A0
        meta[tag] = dict(a=A[tag], N1=lf.N1, NMAX=len(lf.lr) + lf.N1)
    np.savez(out, **res)
    json.dump(dict(p=p, Xs=Xs, sup=sup, hs=hs, shuf=shuf, seed=SEED, meta=meta, sec=time.time() - t0), open(out[:-4] + "_meta.json", "w"), indent=0)
    print("done %.0fs -> %s" % (time.time() - t0, out), flush=True)
