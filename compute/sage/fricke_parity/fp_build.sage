# fp_build.sage -- Brandt columns for exp_fricke_parity.  Usage: sage fp_build.sage p K NCPU [cm1 cm2 cm3]
# Column b of M(n) (Sage convention, quatalg/brandt.py _brandt_series_vectors): theta series of L_i * conj(L_b), all classes i,
# n = 0..K; B(n) = M(n) diag(u)^-1.  Columns only for the CM cells (D = -108) and a control set R = {a (W-fixed), b, Wb}.
# Saved: small-n columns (n <= N), the recipe projections theta_b @ Wt (fp_win.recipe_weights), the CM/R block rows to 4K+1,
# T_2, T_3, W on the column set.  Checks: recomputed columns vs cached B_q (exp_hecke_generator), rows vs brandt_rows.
import sys, os, json, time
import numpy as np
HERE = os.getcwd()
sys.path.insert(0, HERE)
import fp_win
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); K = int(sys.argv[2]); NCPU = int(sys.argv[3])
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
HG = os.path.join(HERE, '..', 'exp_hecke_generator', 'level_%d.npz' % p)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
log("H =", H)
chk = {}
if os.path.exists(HG):
    lev = np.load(HG)
    CM = [int(x) for x in lev['CM']]; Wperm = [int(x) for x in lev['Wperm']]
    assert [float(x) for x in u] == list(lev['u'])
    B2 = lev['B2']; B3 = lev['B3']; Bq = {int(q): lev['B%d' % q] for q in lev['primes']}
else:
    CM = [int(x) for x in sys.argv[4:7]]; Wperm = None
    B2 = np.array(Br.hecke_matrix(2).numpy(dtype=float)); B3 = np.array(Br.hecke_matrix(3).numpy(dtype=float)); Bq = {2: B2, 3: B3}
log("CM cells", CM, "W known globally:", Wperm is not None)
N = p // 108; N0 = N + 1
win = fp_win.Window(N)
cols, Wt = fp_win.recipe_weights(win, K, N0)
log("weights", Wt.shape)
rng = np.random.default_rng(int(20261026))
def thv(a, b, prec):
    return np.array(Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec), dtype=float)
def W_of(b):
    if Wperm is not None: return Wperm[b]
    th = thv(b, b, p + 1)   # W fixes b iff the left order of L_b has the norm-p element
    if th[p] != 0: return b
    return None
# control set: a W-fixed non-CM class a, a non-CM class b with Wb != b
cand = [i for i in rng.permutation(H) if i not in CM]
a_fix = None; b_pair = None
for i in cand:
    i = int(i); wi = W_of(i)
    if wi == i and a_fix is None: a_fix = i
    if wi != i and b_pair is None: b_pair = i
    if a_fix is not None and b_pair is not None: break
log("control classes: a (W-fixed) =", a_fix, " b =", b_pair)
if Wperm is not None:
    Wb = Wperm[b_pair]
else:
    @parallel(ncpus=NCPU)
    def mpw(i): return float(thv(i, b_pair, p + 1)[p])
    nz = [args[0] for (args, kw), v in mpw(list(range(H))) if v != 0]
    assert len(nz) == 1, nz
    Wb = int(nz[0])
log("W(b) =", Wb)
colset = sorted(set(CM + [a_fix, b_pair, Wb]))
Nk = N
@parallel(ncpus=NCPU)
def colwork(i):
    out = {}
    for b in colset:
        th = thv(i, b, K + 1)
        out[b] = (th[:Nk + 1].copy(), th @ Wt, (th[p] if p <= K else -1.0))
    return out
SM = {b: np.zeros((H, Nk + 1)) for b in colset}; Y = {b: np.zeros((H, Wt.shape[1])) for b in colset}; Mp = {b: np.zeros(H) for b in colset}
for (args, kw), res in colwork(list(range(H))):
    i = args[0]
    for b in colset:
        SM[b][i], Y[b][i], Mp[b][i] = res[b]
log("columns done")
# W on the column set (from M(p) at 20021, from Wperm otherwise)
Wmap = {}
for b in colset:
    if Wperm is not None: Wmap[b] = Wperm[b]
    else:
        nz = np.nonzero(Mp[b])[0]; assert len(nz) == 1, (b, nz); Wmap[b] = int(nz[0])
log("W on column set:", Wmap)
chk['W on CM'] = {int(b): int(Wmap[b]) for b in CM}
chk['control'] = {'a_fixed': int(a_fix), 'b': int(b_pair), 'Wb': int(Wmap[b_pair])}
assert Wmap[b_pair] in colset, "Wb not in column set"
# check vs cached B_q
dev = float(0)
for q, B in Bq.items():
    if q > Nk: continue
    for b in colset:
        dev = max(dev, float(np.max(np.abs(SM[b][:, q] - B[:, b] * float(u[b])))))
chk['max |M(q)_{.,b} recomputed - cached B_q diag(u)|'] = dev
log("column check vs cached B_q:", dev)
# rows on the column set to 4K+1
K4 = 4 * K + 1
rows = {}
for a in colset:
    for b in colset:
        if (b, a) in rows: rows[(a, b)] = rows[(b, a)]; continue
        rows[(a, b)] = thv(a, b, K4)
log("rows to", K4, "done")
out = dict(p=p, H=H, N=N, N0=N0, K=K, u=np.array([float(x) for x in u]), CM=np.array(CM), colset=np.array(colset),
           Wmap=np.array([[b, Wmap[b]] for b in colset]), B2=B2, B3=B3, cols=np.array([list(map(str, c)) for c in cols]))
if Wperm is not None: out['Wperm'] = np.array(Wperm)
for b in colset:
    out['SM_%d' % b] = SM[b]; out['Y_%d' % b] = Y[b]
for (a, b), v in rows.items(): out['R_%d_%d' % (a, b)] = v
np.savez(os.path.join(HERE, 'fpb_%d.npz' % p), **out)
chk["seconds"] = float(time.time() - t0)
json.dump(chk, open(os.path.join(HERE, 'fpb_%d.json' % p), 'w'), indent=1)
log("saved", chk)
