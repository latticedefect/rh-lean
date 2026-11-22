# Quick test (scratch, not a receipt): the blinking pixel and the flow.
# Tom 2026-11-22: "if we crush this down to a pixel that is blinking.. just keep applying ricci flow on it", "the clocks
# should go away and crush down". The pixel is deep RH's one open term for zeta, B(x) = (psi(x) - x)/(sqrt(x) log x)
# (RH.DeepEquiv: the sharp Euler product converges iff B -> 0). Its blinking is A(x) = (psi(x) - x)/sqrt(x), the zeros'
# clocks -sum x^{i gamma}/rho. The flow: the heat (Ricci) flow in l = log x for time tau, a Gaussian of variance 2 tau, which
# multiplies the clock of frequency gamma by e^{-tau gamma^2}. Reported per decade of x: max |A| and max |B| for flow times
# tau = 0 (no flow), 0.001, 0.01, 0.1, 0.5 (nan where the Gaussian, cut at 3 sigma, meets the ends), and the slope of max|A| against log log log x.
import math
import numpy as np
XMAX = 10 ** 8
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
pp, w = [primes.astype(np.float64)], [np.log(primes)]
k = 2
while True:
    m = primes.astype(np.float64) ** k <= XMAX
    if not m.any(): break
    pp.append(primes[m].astype(np.float64) ** k); w.append(np.log(primes[m])); k += 1
pp = np.concatenate(pp); w = np.concatenate(w); o = np.argsort(pp); pp = pp[o]; cw = np.cumsum(w[o])
N = 40000
ell = np.linspace(math.log(1e3), math.log(XMAX), N)
x = np.exp(ell)
idx = np.searchsorted(pp, x, side='right')
psi = np.where(idx > 0, cw[np.maximum(idx - 1, 0)], 0.0)
A = (psi - x) / np.sqrt(x)
dl = ell[1] - ell[0]
def flow(f, tau):
    if tau == 0: return f
    r = int(3 * math.sqrt(2 * tau) / dl) + 1
    kk = np.exp(-(np.arange(-r, r + 1) * dl) ** 2 / (4 * tau)); kk /= kk.sum()
    g = np.convolve(f, kk, mode='full')[r:r + len(f)]
    g[:r] = np.nan; g[-r:] = np.nan
    return g
taus = [0, 1e-3, 1e-2, 1e-1, 0.5]
print("decade      max|A| (no flow)   max|B| for flow time tau = " + ", ".join(str(t) for t in taus))
for d in range(3, 8):
    msk = (x >= 10 ** d) & (x < 10 ** (d + 1))
    row = []
    for tau in taus:
        B = flow(A, tau) / ell
        row.append(np.nanmax(np.abs(B[msk])))
    print(f"1e{d}-1e{d+1}:   {np.max(np.abs(A[msk])):8.3f}           " + ", ".join(f"{v:.4f}" for v in row))
mA = [np.max(np.abs(A[(x >= 10 ** d) & (x < 10 ** (d + 1))])) for d in range(3, 8)]
lll = [math.log(math.log(math.log(10 ** (d + 0.5)))) for d in range(3, 8)]
print("max|A| per decade:", [round(v, 3) for v in mA], " log log log x:", [round(v, 3) for v in lll])
print("the clocks' amplitude max|A| against log x:", [round(v / math.log(10 ** (d + 0.5)), 4) for v, d in zip(mA, range(3, 8))])
