"""Quick test (not a receipt): the far pairing Q(S) of one pole-free piece on prime data, and its second differences.

Tom, 2026-11-19: "Measure on primes". The input of RH.SecondDiffDoor.rh_iff_secondDiff is a one-sided bound on
Q(S + h) + Q(S - h) - 2Q(S) beyond some distance. Under RH (abs_pairAt_le_of_rh, pairAt_secondDiff_le):
  |Q(S)| <= Q(0) for S > a,   and   Q(S + 2L) + Q(S - 2L) - 2Q(S) <= D = 2(Q(0) - Q(2L)),  L = log 2.
Piece: phi(w) = exp(1 - (a/2)^2 / (w (a - w))) on [0, a], a = 1/8 (symmetric, nonnegative); p = phi'' - phi/4 (pole-free);
A(r) = int p(w) p(w + r) dw (even, supported in [-a, a]).
For S > a (the sealed kernel formula, weilSB_of_disjoint_kernel; the pole part int A(y - S) e^{y/2} dy vanishes):
  Q(S) = - int A(y - S) e^{-5y/2} / (1 - e^{-2y}) dy  -  sum_n Lambda(n) n^{-1/2} A(log n - S).
Q(0) = weilS p = (1/pi) int_0^oo |p^(tau)|^2 k(tau) dtau, k(tau) = Re psi(1/4 + i tau/2) - log pi (no prime power
has log n <= a).
Run (repo root): sage -python intake/raw/plans_2026-11-19/heat_step/scratch/secondDiff_primes.py
"""
import numpy as np
from scipy.special import psi
from scipy.interpolate import CubicSpline

a = 1 / 8
NMAX = 3 * 10 ** 7
L = np.log(2.0)

# the piece and its pole-free part
M = 2 ** 14
w = np.linspace(0, a, M + 1)
h = w[1] - w[0]
phi = np.zeros_like(w)
inner = (w > 0) & (w < a)
phi[inner] = np.exp(1 - (a / 2) ** 2 / (w[inner] * (a - w[inner])))
d2 = np.zeros_like(w)
d2[1:-1] = (phi[2:] - 2 * phi[1:-1] + phi[:-2]) / h ** 2
p = d2 - phi / 4
pole_plus = np.trapezoid(p * np.exp(w / 2), w)
pole_minus = np.trapezoid(p * np.exp(-w / 2), w)

# autocorrelation A on [-a, a]
Afull = np.correlate(p, p, mode='full') * h          # lags -M..M
r = np.arange(-M, M + 1) * h
Aspl = CubicSpline(r, Afull)
def A(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = np.abs(x) < a
    out[m] = Aspl(x[m])
    return out
pole_check = np.trapezoid(Afull * np.exp(r / 2), r)

# Q(0) from the archimedean integral
tau = np.linspace(0, 4000, 400001)
# p^(tau) = (-tau^2 - 1/4) phi^(tau); phi^ by direct quadrature in blocks
def ft(f, t):
    out = np.empty(len(t), dtype=complex)
    for i in range(0, len(t), 2000):
        tt = t[i:i + 2000][:, None]
        out[i:i + 2000] = np.trapezoid(f[None, :] * np.exp(1j * tt * w[None, :]), w, axis=1)
    return out
phihat = ft(phi, tau)
phat2 = (tau ** 2 + 0.25) ** 2 * np.abs(phihat) ** 2
k = psi(0.25 + 0.5j * tau).real - np.log(np.pi)
Q0 = np.trapezoid(phat2 * k, tau) / np.pi

# prime powers up to NMAX
sieve = np.ones(NMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(NMAX ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
del sieve
ns, lam = [], []
for q in primes[primes <= int(NMAX ** 0.5) + 1]:
    pk = q * q
    while pk <= NMAX:
        ns.append(pk); lam.append(np.log(q)); pk *= q
ns = np.concatenate([primes, np.array(ns, dtype=np.int64)])
lam = np.concatenate([np.log(primes), np.array(lam)])
order = np.argsort(ns); ns = ns[order]; lam = lam[order]
logn = np.log(ns.astype(float)); wt = lam / np.sqrt(ns.astype(float))

ygrid = np.linspace(1e-6, 30, 300001)
triv = np.exp(-2.5 * ygrid) / (1 - np.exp(-2 * ygrid))
def Q(S):
    lo, hi = np.searchsorted(logn, [S - a, S + a])
    prime_part = np.sum(wt[lo:hi] * A(logn[lo:hi] - S))
    m = np.abs(ygrid - S) < a
    triv_part = np.trapezoid(A(ygrid[m] - S) * triv[m], ygrid[m]) if m.sum() > 1 else 0.0
    return -triv_part - prime_part

Smax = np.log(NMAX) - a - 2 * np.log(3) - 0.01
print(f"piece: a = {a}, pole moments of p: {pole_plus:.2e}, {pole_minus:.2e}; int A e^(r/2) = {pole_check:.2e}")
print(f"Q(0) = weilS p = {Q0:.6f};  prime powers up to {NMAX:.0e}; S up to {Smax:.2f}")
Q2L = Q(2 * L)
D = 2 * (Q0 - Q2L)
print(f"Q(2 log 2) = {Q2L:.6f} (the prime power 4 sits at its centre);  D = 2(Q(0) - Q(2 log 2)) = {D:.6f}")
Sg = np.arange(a + 0.02, Smax, 0.01)
Qs = np.array([Q(S) for S in Sg])
print("max |Q(S)| / Q(0) over bands of S (RH: <= 1):")
for lo_, hi_ in [(0.15, 2), (2, 5), (5, 8), (8, 11), (11, 14), (14, Smax)]:
    m = (Sg >= lo_) & (Sg < hi_)
    print(f"  S in [{lo_:5.2f}, {hi_:5.2f}): max |Q|/Q(0) = {np.max(np.abs(Qs[m])) / Q0:.4f}, mean Q = {np.mean(Qs[m]):+.5f}")
for hname, hh in [("2 log 2", 2 * L), ("2 log 3", 2 * np.log(3)), ("1", 1.0), ("0.5", 0.5), ("0.1", 0.1)]:
    S2 = Sg[(Sg - hh > a + 0.01) & (Sg + hh < Smax + 2 * np.log(3))]
    dd = np.array([Q(S + hh) + Q(S - hh) - 2 * Q(S) for S in S2])
    ref = D if hname == "2 log 2" else 4 * Q0
    refname = "D" if hname == "2 log 2" else "4Q(0)"
    i = int(np.argmax(dd))
    bands = []
    for lo_, hi_ in [(0, 6), (6, 11), (11, 30)]:
        m = (S2 >= lo_) & (S2 < hi_)
        if m.any(): bands.append(f"[{lo_},{hi_}): {np.max(dd[m]) / ref:+.3f}")
    print(f"h = {hname:7s}: max second difference = {dd[i]:+.5f} at S = {S2[i]:.2f}, / {refname} = {dd[i] / ref:+.4f};"
          f" min = {np.min(dd):+.5f}; by band (max / {refname}): " + ", ".join(bands))
