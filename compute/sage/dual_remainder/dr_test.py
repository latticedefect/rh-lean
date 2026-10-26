# dr_test.py -- validation of the (ii) pipeline and of the zero side on a synthetic dual with known zeros:
# P(w) = N0^-w (1 + a (N0+1/N0)^-w), lam1 = log((N0+1)/N0), zeros w_m = (log a + i pi (2m+1))/lam1 (Re w = 8.66 for
# a = 1.2 at N0 = 47, heights 149, 447, ...: the regime of the real far zeros). Checks, on cos_k beta, k = 0..3:
#  (a) binned CIC + arb log series + grid correlation  vs  exact comb = sum_k (-1)^{k+1} k lam1 a^k e^{-1.5 k lam1} A(k lam1)
#  (b) exact comb = left expansion sum_k (-lam1)(-1)^k a^-k e^{+1.5 k lam1} A(k lam1) - sum_zeros H(2 - w_m)  (contour shift)
import sys, time
from sage.all import RealField, ComplexField, ComplexBallField, PolynomialRing, ZZ, vector
T0 = time.time()
def log(*a): print("[%6.1fs]" % (time.time() - T0), *a, flush=True)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 46; a_ = sys.argv[2] if len(sys.argv) > 2 else '1.2'
MF2 = int(sys.argv[3]) if len(sys.argv) > 3 else 17
PREC = 256; RF = RealField(PREC); CF = ComplexField(PREC); CB = ComplexBallField(PREC)
N0 = N + 1; a = RF(a_); lam1 = (RF(N0 + 1) / N0).log()
L = RF(N).log(); L2 = L / 2; DELTA = min(L / 4, RF(1) / 4); OM = 2 * RF.pi() / L; NBT = 4
def Sx(x):
    if x <= 0: return RF(0)
    if x >= 1: return RF(1)
    u = (-1 / x).exp(); v = (-1 / (1 - x)).exp(); return u / (u + v)
def g(w):
    b = Sx((L2 - abs(w)) / DELTA)
    if b == 0: return [RF(0)] * NBT
    c1 = (OM * w).cos(); cs = [RF(1), c1]
    for k in range(2, NBT): cs.append(2 * c1 * cs[-1] - cs[-2])
    return [c * b for c in cs]
pairs = [(k, l) for k in range(NBT) for l in range(k, NBT)]
# exact A at arbitrary t, coarse grid 2^12
MC = 2 ** 12; dc = L / MC; wc = [-L2 + i * dc for i in range(MC + 1)]; Gc = [g(w) for w in wc]
def A_at(t):
    acc = {kl: RF(0) for kl in pairs}
    for i in range(MC + 1):
        if wc[i] + t >= L2: break
        gs = g(wc[i] + t); gi = Gc[i]
        for (k, l) in pairs: acc[(k, l)] += gi[k] * gs[l]
    return {kl: dc * v for kl, v in acc.items()}
K = int((L / lam1).floor())
right = {kl: RF(0) for kl in pairs}; left = {kl: RF(0) for kl in pairs}
for k in range(1, K + 1):
    t = k * lam1; A = A_at(t)
    cr = (-1) ** (k + 1) * lam1 * a ** k * (-RF(1.5) * t).exp()
    cl = lam1 * (-1) ** k * a ** (-k) * (RF(1.5) * t).exp()
    for kl in pairs: right[kl] += cr * A[kl]; left[kl] += cl * A[kl]
A00 = A_at(RF(0))
for kl in pairs: left[kl] += lam1 * A00[kl]      # k = 0 term of the left expansion: the constant lam1
log("exact right/left sums done (K = %d terms)" % K)
# zeros
def ghat(gam):
    e = (CF(0, 1) * gam * wc[0]).exp(); st = (CF(0, 1) * gam * dc).exp(); acc = [CF(0)] * NBT
    for i in range(MC + 1):
        for k in range(NBT): acc[k] += Gc[i][k] * e
        e *= st
    return [dc * x for x in acc]
zs = {kl: RF(0) for kl in pairs}; partial = []
for m in range(0, 10):   # heights < 3000 (coarse-grid aliasing at 2 pi/dc ~ 6700)
    w = CF(a.log(), RF.pi() * (2 * m + 1)) / lam1
    gam = CF(0, 1) * (w - RF(1.5))       # = -i(rho - 1/2), rho = 2 - w
    v = ghat(gam)
    for (k, l) in pairs: zs[(k, l)] += 2 * (v[k] * v[l]).real()
    partial.append((float(w.imag()), float(zs[(0, 0)])))
log("zero sum: partial sums of the (0,0) entry by height: " + " ".join("%.0f:%.4e" % x for x in partial))
# binned pipeline
MF = 2 ** MF2; dl = L / MF
r = [RF(0)] * MF; r[0] = RF(1); x = lam1 / dl; j = int(x.floor()); th = x - j
r[j] += a * (1 - th); r[j + 1] += a * th
P = PolynomialRing(CB, 'z'); ell = P([CB(v) for v in r])._log_series(MF)
c = [RF(jj) * dl * ell[jj].real().mid() * (-RF(1.5) * jj * dl).exp() for jj in range(MF)]
Gf = [g(-L2 + i * dl) for i in range(MF + 1)]
Rz = PolynomialRing(ZZ, 'z'); B = 300; SC = RF(2) ** B
G0 = Rz([(Gf[i][0] * SC).round() for i in range(MF + 1)]); G0r = Rz([(Gf[MF - i][0] * SC).round() for i in range(MF + 1)])
co = (G0 * G0r).list(); co = co + [0] * (2 * MF + 1 - len(co))
Aint = co[MF::-1]
binned = {(0, 0): sum(c[jj] * dl * RF(Aint[jj]) / SC ** 2 for jj in range(1, MF))}
log("binned 2^%d vs exact right, entry (0,0): %s vs %s, diff %.3e" % (MF2, binned[(0,0)], right[(0,0)], float(binned[(0,0)] - right[(0,0)])))
for kl in pairs:
    lhs = right[kl]; rhs = left[kl] - zs[kl]
    print("  entry %s: exact comb %.12e | left expansion %.6e - zero sum %.6e = %.12e | diff %.2e (zero-sum size %.2e)"
          % (kl, float(lhs), float(left[kl]), float(zs[kl]), float(rhs), float(lhs - rhs), float(abs(zs[kl]))))
