"""winfit.py p NSTART -- follow-up to hg_run B(iii): a deeper search for the window-Hecke generator A = sum_{n<N} c_n T(n) on Z
(masses = Gross weights), against fake (Sato-Tate, Hecke-multiplicative) eigenvalues with the same search effort; plus the
trivial-identity check of Part F with matched zero count. Writes winfit_<p>.json."""
import sys, json, math, time
import numpy as np
from hg_common import *
p = int(sys.argv[1]); NST = int(sys.argv[2]) if len(sys.argv) > 2 else 40
T0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - T0), *a, flush=True)
lev = dict(np.load(os.path.join(HERE, "level_%d.npz" % p)))
H = len(lev['u']); N = p // 108
L = math.log(N) if N > 1 else math.log(41)
nwin = list(range(1, N)) if N > 2 else list(range(1, 41))
S, Sq = build_S(lev, max(nwin + [40]))
F, lamq, off, dmin = eigenbasis(Sq)
lam = lam_all(lamq, max(nwin + [40]), H)
e = row_vector(lev, 1); e /= np.linalg.norm(e)
w = np.abs(F.T @ e) ** 2; Zi = np.where(w > 1e-14)[0]; J = len(Zi); wZ = w[Zi]
zj = json.load(open(os.path.join(HERE, "zeros.json"))); g = np.array([float(x) for x in zj['eta']])
t, Wt = lag_grid(L)
Kz = zero_sum_kernel(g, t); K = Kz / Kz[0]
tgt_a = np.concatenate([g, -g]); tgt_p = np.concatenate([np.exp(-EPS ** 2 * g ** 2)] * 2)
def search(Lm, masses, nst, seed):
    rr = np.random.default_rng(seed)
    a_t = quantile_positions(masses, tgt_a, tgt_p)
    c_ls = np.linalg.lstsq(Lm, a_t, rcond=None)[0]
    sc = np.std(c_ls) + 1e-3
    best = (9, None); hist = []
    starts = [c_ls, np.zeros(Lm.shape[1])]
    for s in range(nst):
        kind = s % 3
        if kind == 0: starts.append(c_ls + rr.normal(scale=0.5 * sc, size=Lm.shape[1]))
        elif kind == 1: starts.append(rr.normal(scale=2 * sc, size=Lm.shape[1]))
        else:
            perm = rr.permutation(len(masses)); a0 = np.empty(len(masses)); a0[perm] = quantile_positions(masses[perm], tgt_a, tgt_p)
            starts.append(np.linalg.lstsq(Lm, a0, rcond=None)[0])
    for c0 in starts:
        c, d = fit_hecke_span(Lm, masses, t, K, Wt, c0)
        hist.append(d)
        if d < best[0]: best = (d, c)
    for h in range(nst // 2):                       # basin hopping on the incumbent
        c0 = best[1] + rr.normal(scale=0.3 * sc, size=Lm.shape[1])
        c, d = fit_hecke_span(Lm, masses, t, K, Wt, c0)
        hist.append(d)
        if d < best[0]: best = (d, c)
    return best, sorted(hist)[:5]
def fake_L(seed):
    rr = np.random.default_rng(seed); lq = {}
    for q in lamq:
        th = []
        while len(th) < J:
            x = rr.uniform(0, math.pi, 4 * J); y = rr.uniform(0, 1, 4 * J); th += list(x[y < np.sin(x) ** 2])
        lq[q] = 2 * math.sqrt(q) * np.cos(np.array(th[:J]))
    la = lam_all(lq, max(nwin), J)
    return np.array([la[n] for n in nwin]).T
out = dict(p=p, N=N, J=J, nwin=len(nwin), nstart=NST)
Lt = np.array([lam[n][Zi] for n in nwin]).T
(bt, ct), ht = search(Lt, wZ, NST, 1)
out['true'] = dict(d=bt, best5=ht, c=ct.tolist())
log("true Hecke eigenvalues: d_win = %.4f (best five %s)" % (bt, [round(x, 4) for x in ht]))
out['fake'] = []
for s in range(3):
    (bf, cf), hf = search(fake_L(500 + s), wZ, NST, 2 + s)
    out['fake'].append(dict(d=bf, best5=hf))
    log("fake eigenvalues seed %d: d_win = %.4f (best five %s)" % (s, bf, [round(x, 4) for x in hf]))
# true eigenvalues, Gross masses replaced by random Porter-Thomas masses (does the e_eta weighting matter?)
z = np.random.default_rng(600).normal(size=(J, 2)); pm = (z ** 2).sum(1); pm /= pm.sum()
(br, cr), hr = search(Lt, pm, NST, 9)
out['true eigenvalues, random masses'] = dict(d=br, best5=hr)
log("true eigenvalues, random masses: d_win = %.4f" % br)
# the best window-Hecke generator: its coefficient vs K on the window, and its first coefficients c_n
a_best = Lt @ ct
out['best generator: alpha range'] = [float(a_best.min()), float(a_best.max())]
out['best generator: c_n (n = 1..10)'] = ct[:10].tolist()
# Part F trivial identity with matched count: A_fit on V_N has eigenvalues +-gamma_k, k <= nz (hg_<p>.json)
try:
    R = json.load(open(os.path.join(HERE, "hg_%d.json" % p)))
    kb = [k for k in R['B'] if k.startswith('V_N')][0]
    al = np.array(R['B'][kb]['alpha_fit']); pf = np.array(R['B'][kb]['p_fit'])
    al = al[pf > 1e-8 * pf.max()]
    nz = len(al) // 2
    ys = np.linspace(0, 0.5, 101); u = 1j * ys
    Ff = np.sum(np.log(np.abs(1 - np.outer(u, al))), axis=1)
    Fh = np.sum(np.log(np.abs(1 - np.outer(u ** 2, g[:nz] ** 2))), axis=1)
    out['F: det(1-uA_fit) vs Hadamard with the same %d zeros' % nz] = float(np.linalg.norm(Ff - Fh) / np.linalg.norm(Fh))
    log("F trivial identity, matched count (%d zeros): rel diff %.2e" % (nz, out['F: det(1-uA_fit) vs Hadamard with the same %d zeros' % nz]))
except Exception as ex:
    out['F matched'] = 'n/a (%s)' % ex
out['seconds'] = time.time() - T0
json.dump(out, open(os.path.join(HERE, "winfit_%d.json" % p), "w"), indent=1)
log("wrote winfit_%d.json" % p)
