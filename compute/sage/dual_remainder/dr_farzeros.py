# dr_farzeros.py -- zeros of P_D(w) (= zeros of Lambda_S at s = 2 - w) with Re w in [X0, X1], 0 < Im w <= TMAX,
# by phase winding on a grid of cells (dx = dy = H) + Newton on the full Dirichlet series (n <= NMAX).
# Extends level_explicit/le_dual.py (Im <= 120) in height. Usage: sage -python dr_farzeros.py p X0 X1 TMAX [H] [NTERM_X]
import sys, json, math, time
import numpy as np
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
p = int(sys.argv[1]); X0 = float(sys.argv[2]); X1 = float(sys.argv[3]); TMAX = float(sys.argv[4])
H = float(sys.argv[5]) if len(sys.argv) > 5 else 0.1
Y0 = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-4
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
Z = np.load("/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz" % p)
D = Z["D_f%d_r1" % FIXCELL[p]].real.copy(); D[0] = 0; N0 = int(np.nonzero(D)[0][0]); NMAX = len(D) - 1
nz = np.nonzero(D)[0]
lr_all = np.log(nz / N0); c_all = D[nz] / D[N0]
# terms used for the grid: drop n whose weight at Re w = X0 is below 1e-12 in total (tail bound printed)
w0 = np.abs(c_all) * np.exp(-X0 * lr_all)
order = np.argsort(lr_all); cum = np.cumsum(w0[order][::-1])[::-1]
keep = order[cum > 1e-12] if np.any(cum > 1e-12) else order
nkeep = int(np.max(np.nonzero(cum > 1e-12)[0])) + 1
sel = order[:nkeep]
lr = lr_all[sel]; c = c_all[sel]
tail = float(np.sum(w0[order[nkeep:]]))
log("p=%d N0=%d: %d terms for the grid (tail at Re w = %g: %.1e; NMAX = %d); box [%g, %g] x (0, %g], H = %g" % (p, N0, len(sel), X0, tail, NMAX, X0, X1, TMAX, H))
def F(w, lr=lr, c=c):
    w = np.atleast_1d(np.asarray(w, complex)); o = np.zeros(w.shape, complex)
    for k in range(0, len(w), 2000): o[k:k + 2000] = np.exp(-np.outer(w[k:k + 2000], lr)) @ c
    return o
def Fd(w):
    E = np.exp(-np.outer(np.atleast_1d(w), lr_all)); return E @ c_all, -(E @ (c_all * lr_all))
xs = np.arange(X0, X1 + 1e-9, H); ys = np.arange(Y0, TMAX + H, H)
zeros = []; maxstep = 0.0
prev = F(xs[0] + 1j * ys)
colmax = []
for i in range(1, len(xs)):
    cur = F(xs[i] + 1j * ys)
    dS0 = np.angle(cur / prev)                 # x-steps at each y
    dTp = np.angle(prev[1:] / prev[:-1]); dTc = np.angle(cur[1:] / cur[:-1])
    W = np.rint((dS0[:-1] + dTc - dS0[1:] - dTp) / (2 * math.pi))
    maxstep = max(maxstep, float(np.max(np.abs(dS0))), float(np.max(np.abs(dTc))))
    for j in np.nonzero(W)[0]:
        w = complex(xs[i - 1] + H / 2, ys[j] + H / 2)
        for it in range(100):
            f0, f1 = Fd([w]); st = f0[0] / f1[0]
            if abs(st) > H: st *= H / abs(st)
            w -= st
            if abs(st) < 1e-13: break
        zeros.append(dict(w_re=w.real, w_im=w.imag, s_re=2 - w.real, s_im=w.imag, wind=int(W[j]), resid=float(abs(Fd([w])[0][0]))))
    prev = cur
    if i % 20 == 0: log("x = %.2f: %d zeros so far, max phase step %.2f" % (xs[i], len(zeros), maxstep))
# dedupe (Newton from neighbouring cells)
uniq = []
for z in sorted(zeros, key=lambda z: z['w_im']):
    if all(abs(complex(z['w_re'], z['w_im']) - complex(u['w_re'], u['w_im'])) > 1e-8 for u in uniq): uniq.append(z)
log("zeros found: %d (cells with winding: %d), max phase step on the grid %.3f (must be < pi)" % (len(uniq), len(zeros), maxstep))
for z in uniq:
    log("  w = %.8f %+.6fi  <->  s = %.8f %+.6fi  |P_D/D(N0) N0^-w| resid %.1e" % (z['w_re'], z['w_im'], z['s_re'], -z['w_im'], z['resid']))
json.dump(dict(p=p, box=[X0, X1, Y0, TMAX], H=H, nterms=len(sel), tail=tail, maxstep=maxstep, zeros=uniq),
          open("farzeros_%d_%g_%g_%g%s.json" % (p, X0, X1, TMAX, "" if Y0 < 1 else "_from%g" % Y0), "w"), indent=1)
log("done")
