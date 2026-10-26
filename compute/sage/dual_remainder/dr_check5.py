# dr_check5.py -- independent check of comb_D^rem (ii) without the uncertified band: shift the contour of
#   comb_D^rem = (1/2 pi i) int_{Re w = b'} H(2-w) G(w) dw,  G = -P_D'/P_D - log N0 = sum_n lam_n r_n e^{-lam_n w}/(1 + R(w)),
# from b' (right of all zeros) to Re w = X (default 5, the left edge of the region where the Dirichlet series is exact):
#   comb_D^rem = I_X - sum_{zeros of P_D with Re w > X} H(2 - w_rho),   I_X = (1/2 pi) int H(2 - X - i tau) G(X + i tau) d tau.
# float64 (I_X has no cancellation: |H| <= e^{(X-1.5)L} ...), cosine functions k < KMAX.
# Usage: sage -python dr_check5.py forms_<p>_<MF>.json farzeros.json [X] [TAUMAX] [DTAU] [KMAX]
import sys, json, math, time
import numpy as np
T0 = time.time()
F = json.load(open(sys.argv[1])); FZ = json.load(open(sys.argv[2]))
X = float(sys.argv[3]) if len(sys.argv) > 3 else 5.0
TM = float(sys.argv[4]) if len(sys.argv) > 4 else 2500.0
DT = float(sys.argv[5]) if len(sys.argv) > 5 else 0.01
KMAX = int(sys.argv[6]) if len(sys.argv) > 6 else 4
p = F['p']; N = F['N']; N0 = F['N0']; L = math.log(N); L2 = L / 2; DELTA = min(L / 4, 0.25)
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
Z = np.load("/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz" % p)
D = Z["D_f%d_r1" % FIXCELL[p]].real.copy(); D[0] = 0
nz = np.nonzero(D)[0]; nz = nz[nz > N0]
lr = np.log(nz / N0); r = D[nz] / D[N0]
w0 = np.abs(r) * np.exp(-X * lr); keep = w0 > 1e-22 * w0.max(); lr, r = lr[keep], r[keep]
print("p=%d X=%g: %d dual terms; truncation tail of the series at Re w = X: n > NMAX=%d not available (sum |r| (n/N0)^-X over the last 10%% of kept terms %.1e)"
      % (p, X, len(lr), len(D) - 1, float(np.sum(w0[keep][-len(lr)//10:]))))
# basis on the coarse grid
MC = 2 ** 13; wc = np.linspace(-L2, L2, MC + 1); dx = wc[1] - wc[0]
def Sx(x):
    out = np.zeros_like(x); inn = (x > 0) & (x < 1)
    a = np.exp(-1 / x[inn]); b = np.exp(-1 / (1 - x[inn])); out[inn] = a / (a + b); out[x >= 1] = 1; return out
beta = Sx((L2 - np.abs(wc)) / DELTA)
TC = 0.9 * math.pi / L
GALL = [np.cos(2 * math.pi * k * wc / L) * beta for k in range(16)] + [np.cosh(wc / 2) * beta, np.cos(TC * wc) * beta, wc * np.sinh(wc / 2) * beta] + [np.exp(-wc ** 2 / (2 * sg ** 2)) * beta for sg in (L / 4, L / 8, L / 16)]
KMAX = 22 if KMAX >= 16 else KMAX
G = np.array(GALL[:KMAX])
def ghat(z):   # z array -> (KMAX, len(z))
    out = np.zeros((KMAX, len(z)), complex)
    for i in range(0, len(z), 400):
        E = np.exp(1j * np.outer(wc, z[i:i + 400])) * dx
        out[:, i:i + 400] = G @ E
    return out
tau = np.arange(0, TM + DT / 2, DT)
w = X + 1j * tau
num = np.zeros(len(w), complex); den = np.ones(len(w), complex)
for i in range(0, len(w), 2000):
    E = np.exp(-np.outer(w[i:i + 2000], lr))
    num[i:i + 2000] = E @ (lr * r); den[i:i + 2000] = 1 + E @ r
Gw = num / den
gh = ghat(-tau + 1j * (X - 1.5))
print("min |1 + R| on the line: %.3e at tau = %.2f" % (np.min(np.abs(den)), tau[np.argmin(np.abs(den))]))
# I_X = (1/2pi) int_{-inf}^{inf} H G dtau = (1/pi) Re int_0^inf (since H(2 - conj w) G(conj w) = conj(...))
wt = np.full(len(tau), DT); wt[0] = DT / 2; wt[-1] = DT / 2
IX = np.zeros((KMAX, KMAX))
for k in range(KMAX):
    for l in range(k, KMAX):
        IX[k, l] = IX[l, k] = (np.sum(wt * gh[k] * gh[l] * Gw)).real / math.pi
tailcheck = np.max(np.abs(gh[:, -1])) ** 2
# far zeros with Re w > X
zs = [z for z in FZ['zeros'] if z['w_re'] > X]
gz = ghat(np.array([-1j * (complex(z['s_re'], z['w_im']) - 0.5) for z in zs]))
ZS = np.zeros((KMAX, KMAX))
for k in range(KMAX):
    for l in range(k, KMAX):
        ZS[k, l] = ZS[l, k] = np.sum(2 * (gz[k] * gz[l]).real)
def ent(k, l):
    key = '%d,%d' % (min(k, l), max(k, l))
    return float(F['mats'][key]['combD_%d' % F['mlevels'][-1]]) if key in F['mats'] else float('nan')
comb_ii = np.array([[ent(k, l) for l in range(KMAX)] for k in range(KMAX)])
json.dump(dict(p=p, X=X, TAUMAX=TM, DTAU=DT, zeros_src=sys.argv[2], nzeros=len(zs), IX=IX.tolist(), ZS=ZS.tolist()), open('check5_%d.json' % p, 'w'))
print("zeros with Re w > %g used: %d; |ghat|^2 at tau = TAUMAX: %.1e" % (X, len(zs), tailcheck))
np.set_printoptions(linewidth=200, precision=6)
print("I_X (first 4x4):\n", IX[:4, :4]); print("zero sum (4x4):\n", ZS[:4, :4])
print("I_X - zero sum (4x4):\n", (IX - ZS)[:4, :4])
print("comb_D^rem (ii) (4x4):\n", comb_ii[:4, :4])
d = IX - ZS - comb_ii; print("relative difference max over computed entries: %.3e (cosine block), %.3e (thesis block)" % (np.nanmax(np.abs(d[:16,:16])) / np.nanmax(np.abs(comb_ii[:16,:16])), np.nanmax(np.abs(d[16:,16:])) / np.nanmax(np.abs(comb_ii[16:,16:])) if KMAX > 16 else float("nan")))
print("runtime %.1fs" % (time.time() - T0))
