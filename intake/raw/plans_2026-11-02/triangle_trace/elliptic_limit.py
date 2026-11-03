# (2,3,n) ladder in the Selberg trace formula (Tom: "which groups", "yeap"). Prediction registered before running (chat):
# the order-n elliptic term E_n(h) = sum_{k=1}^{n-1} 1/(2n sin(pi k/n)) Int h(r) cosh((pi - 2 pi k/n) r)/cosh(pi r) dr
# tends, after a log n renormalisation, to the LOCAL part of the cusp term (psi(1+ir), h(0), g(0)), and needs no
# zeta'/zeta(1+2ir) (the scattering phi'/phi of PSL2(Z)); i.e. zeta enters the n = infinity rung only spectrally.
# Test: fit E_n = A log n + B + C/n + D/n^2 per test function h, then regress B(h) on the four functionals
#   L1 = Int h(r) Re psi(1+ir) dr,  L2 = h(0),  L3 = g(0) = (1/2pi) Int h,  L4 = Int h(r) Re zeta'/zeta(1+2ir) dr
# with and without L4; report residuals and the L4 coefficient.
import math, cmath, sys
sys.path.insert(0, '../magic_weil')
from magic_core import digamma_c, zeta_em

R = 14.0; NR = 2800; dr = 2*R/NR
rs = [-R + (i + 0.5)*dr for i in range(NR)]
def integ(f): return sum(f(r) for r in rs)*dr

def E(h, n):
    tot = 0.0
    hv = [h(r) for r in rs]
    for k in range(1, n):
        th = math.pi*k/n
        w = 1.0/(2*n*math.sin(th))
        a = math.pi - 2*th
        tot += w*sum(hv[i]*math.cosh(a*r)/math.cosh(math.pi*r) for i, r in enumerate(rs))*dr
    return tot

psi_re = {r: digamma_c(1 + 1j*r).real for r in rs}
def zlog(r):   # Re zeta'/zeta(1 + 2 i r), central difference on zeta_em
    s = 1 + 2j*r; e = 1e-5
    if abs(r) < 1e-3: return float('nan')
    return ((zeta_em(s + e) - zeta_em(s - e))/(2*e)/zeta_em(s)).real
zl = {}
for r in rs:
    zl[r] = zlog(r)
# zeta'/zeta(1+2ir) has the pole at r = 0 (s = 1): Re part ~ 0 there by symmetry? use only test functions vanishing at 0 for L4
fams = []
for T in (0.8, 1.0, 1.3, 1.7, 2.2, 3.0):
    for p in (2, 4):
        fams.append((f'r^{p} exp(-(r/{T})^2)', (lambda T, p: (lambda r: r**p*math.exp(-(r/T)**2)))(T, p)))
NS = (40, 80, 160, 320, 640)
rows = []
out = []
def say(s): print(s); out.append(s)
for name, h in fams:
    Es = [E(h, n) for n in NS]
    # least squares E = A log n + B + C/n + D/n^2
    X = [[math.log(n), 1.0, 1.0/n, 1.0/n**2] for n in NS]
    # normal equations
    import itertools
    M = [[sum(X[i][a]*X[i][b] for i in range(len(NS))) for b in range(4)] for a in range(4)]
    v = [sum(X[i][a]*Es[i] for i in range(len(NS))) for a in range(4)]
    # gaussian elimination
    A_ = [row[:] + [vv] for row, vv in zip(M, v)]
    for c in range(4):
        piv = max(range(c, 4), key=lambda r_: abs(A_[r_][c])); A_[c], A_[piv] = A_[piv], A_[c]
        for r_ in range(4):
            if r_ != c:
                f = A_[r_][c]/A_[c][c]
                A_[r_] = [x - f*y for x, y in zip(A_[r_], A_[c])]
    coef = [A_[i][4]/A_[i][i] for i in range(4)]
    L = [integ(lambda r: h(r)*psi_re[r]), h(0.0), integ(h)/(2*math.pi),
         sum(h(r)*zl[r] for r in rs if zl[r] == zl[r])*dr]
    rows.append((name, coef, L))
    say(f'{name:24s} A = {coef[0]:+.6f} (g(0)={L[2]:.6f}, ratio {coef[0]/L[2]:+.5f})  B = {coef[1]:+.6f}')

def lsq(cols, y):
    k = len(cols[0])
    M = [[sum(c[a]*c[b] for c in cols) for b in range(k)] for a in range(k)]
    v = [sum(c[a]*yy for c, yy in zip(cols, y)) for a in range(k)]
    A_ = [row[:] + [vv] for row, vv in zip(M, v)]
    for c in range(k):
        piv = max(range(c, k), key=lambda r_: abs(A_[r_][c])); A_[c], A_[piv] = A_[piv], A_[c]
        for r_ in range(k):
            if r_ != c:
                f = A_[r_][c]/A_[c][c]; A_[r_] = [x - f*y_ for x, y_ in zip(A_[r_], A_[c])]
    co = [A_[i][k]/A_[i][i] for i in range(k)]
    res = [yy - sum(a*b for a, b in zip(co, c)) for c, yy in zip(cols, y)]
    return co, math.sqrt(sum(x*x for x in res)/sum(yy*yy for yy in y))
y = [c[1] for _, c, _ in rows]
co3, r3 = lsq([[L[0], L[2]] for _, _, L in rows], y)        # h(0) = 0 for these families
co4, r4 = lsq([[L[0], L[2], L[3]] for _, _, L in rows], y)
say(f'B fit on (psi, g(0)):          coef {[f"{c:+.6f}" for c in co3]}  relative residual {r3:.2e}   (theory guess: -1/2pi = {-1/(2*math.pi):+.6f} on psi)')
say(f'B fit on (psi, g(0), zeta\'/zeta): coef {[f"{c:+.6f}" for c in co4]}  relative residual {r4:.2e}')
open('elliptic_limit_out.txt', 'w').write('\n'.join(out) + '\n')
