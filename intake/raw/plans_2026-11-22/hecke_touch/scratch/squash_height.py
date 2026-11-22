# Quick test (scratch, not a receipt): what happens to deep RH's quantity if the zeros' heights are squashed.
# Tom 2026-11-22: "so what happends to deep RH if we just squash the height". For zeta, E(x) = (psi(x) - x)/sqrt(x) is, by
# the explicit formula, -2 Re sum_{gamma > 0} x^{i gamma}/rho plus O(x^{-1/2}) terms; deep RH (zeta's form) asks E(x)/log x -> 0.
# Squash = keep only the zeros with height <= H. Part A: how much of E(x) the zeros below H carry, for H = log x,
# e^{sqrt(log x)}, 50, 150, 540 (the first 300 zeros): RMS over 4000 log-spaced x in [1e4, 1e7] of E, of S_H, and of E - S_H.
# Part B: rescaling every height by lambda: S^lambda(x) = -2 Re sum x^{i lambda gamma}/(1/2 + i lambda gamma), against
# (1/lambda) S(x^lambda); and lambda -> 0, where every clock stops and the sum is (1/lambda) sum 1/rho-ish.
import math, json, os, numpy as np, mpmath
HERE = os.path.dirname(os.path.abspath(__file__))
YMAX = 10 ** 7
sieve = np.ones(YMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(YMAX ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
lam = np.zeros(YMAX + 1)
for p in np.nonzero(sieve)[0]:
    lp = math.log(p); q = p
    while q <= YMAX:
        lam[q] = lp; q *= p
psi = np.cumsum(lam)
zf = os.path.join(HERE, 'zeta_zeros300.json')
if os.path.exists(zf):
    gam = np.array(json.load(open(zf)))
else:
    gam = np.array([float(mpmath.zetazero(k).imag) for k in range(1, 301)])
    json.dump(gam.tolist(), open(zf, 'w'))
rho = 0.5 + 1j * gam
xs = np.exp(np.linspace(math.log(1e4), math.log(1e7), 4000))
E = np.array([(psi[int(x)] - x) / math.sqrt(x) for x in xs])
def S(x, H, scale=1.0):
    m = gam <= H
    r = 0.5 + 1j * scale * gam[m]
    return -2 * np.real(np.sum(np.exp(1j * scale * gam[m] * math.log(x)) / r))
print("Part A: RMS over x in [1e4, 1e7] (E = (psi(x) - x)/sqrt x; deep RH scale is log x, 9.2 .. 16.1)")
print(f"  RMS E = {np.sqrt(np.mean(E**2)):.4f}")
for name, Hf in [("H = log x", lambda x: math.log(x)), ("H = e^sqrt(log x)", lambda x: math.exp(math.sqrt(math.log(x)))),
                 ("H = 50", lambda x: 50.0), ("H = 150", lambda x: 150.0), ("H = 540 (300 zeros)", lambda x: 541.0)]:
    SH = np.array([S(x, Hf(x)) for x in xs])
    nz = np.mean([np.sum(gam <= Hf(x)) for x in xs])
    print(f"  {name:22s}: zeros kept {nz:6.1f}, RMS S_H {np.sqrt(np.mean(SH**2)):.4f}, RMS (E - S_H) {np.sqrt(np.mean((E - SH)**2)):.4f}")
print("\nPart B: rescale every height by lambda (all 300 zeros)")
for l in [2.0, 0.5, 0.1, 0.01]:
    a = np.array([S(x, 541.0, l) for x in xs[::40]])
    b = np.array([S(x ** l, 541.0) / l for x in xs[::40]])
    print(f"  lambda = {l:5}: RMS S^lambda {np.sqrt(np.mean(a**2)):9.4f}, RMS (S^lambda - S(x^lambda)/lambda) {np.sqrt(np.mean((a-b)**2)):8.4f}")
s0 = -2 * np.real(np.sum(1 / rho))
print(f"  every clock stopped (lambda -> 0): S^lambda -> -2 Re sum 1/(1/2 + i lambda gamma), for 300 zeros:"
      + ", ".join(f" lambda={l}: {-2*np.real(np.sum(1/(0.5+1j*l*gam))):.1f}" for l in [1e-2, 1e-3, 1e-4, 0]))
