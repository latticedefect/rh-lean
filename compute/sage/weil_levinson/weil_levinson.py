"""weil_levinson (sage -python).  Usage: sage -python weil_levinson.py <out_dir>
Weil's form on lag-delta translates of a cubic B-spline is Toeplitz; Levinson gives positivity (E_k > 0) and the entropy rate log E_k."""
import sys, json, math
import numpy as np
from scipy.special import psi
from math import comb, factorial

OUT = sys.argv[1]
LMAX = math.log(55.0)
FLOOR = 1e-12


def Bspl(q, x):
    x = np.asarray(x, float); s = np.zeros_like(x)
    for j in range(q + 1):
        s += (-1) ** j * comb(q, j) * np.maximum(x + q / 2 - j, 0.0) ** (q - 1)
    return np.where(np.abs(x) < q / 2, s / factorial(q - 1), 0.0)  # outside the support the sum cancels catastrophically


def vm_table(nmax):
    L = np.zeros(nmax + 1)
    for p in range(2, nmax + 1):
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            q = p
            while q <= nmax:
                L[q] = math.log(p); q *= p
    return L


def arch_col(delta, M):
    xt, wt = np.polynomial.legendre.leggauss(24)
    edges = np.arange(0.0, 4000.0, 0.5)
    tau = (edges[:, None] + (xt[None, :] + 1) / 4).ravel(); w = np.tile(wt / 4, len(edges))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    s = np.sinc(delta * tau / (2 * math.pi))  # numpy sinc(x) = sin(pi x)/(pi x)
    base = w * delta ** 2 * s ** 8 * k / math.pi
    return np.array([np.sum(base * np.cos(m * delta * tau)) for m in range(M)])


def toeplitz_col(delta, M, weight):
    m = np.arange(M)
    c = delta * (math.sinh(delta / 4) / (delta / 4)) ** 4
    col = arch_col(delta, M) + 2 * c ** 2 * np.cosh(m * delta / 2)
    nmax = int(math.exp((M + 4) * delta)) + 2
    Lam = vm_table(nmax)
    for n in range(2, nmax + 1):
        if Lam[n] == 0 or weight(n) == 0: continue
        a = weight(n) * Lam[n] / math.sqrt(n) * delta
        ln = math.log(n) / delta
        col -= a * (Bspl(8, m - ln) + Bspl(8, m + ln))
    return col


def levinson(t):
    N = len(t); E = [t[0]]; g = []; a = np.zeros(0)
    for k in range(1, N):
        acc = t[k] + (a @ t[k - 1:0:-1] if k > 1 else 0.0)
        gk = -acc / E[-1]
        a = np.concatenate([a + gk * a[::-1], [gk]])
        g.append(gk); E.append(E[-1] * (1 - gk * gk))
        if E[-1] <= 0: break
    return np.array(E), np.array(g)


def is_pow_of(n, ps):
    for p in ps:
        while n % p == 0: n //= p
    return n == 1


fams = {"Z": lambda n: 1.0, "C1": lambda n: 1.01, "C2": lambda n: 1.0 if is_pow_of(n, (2, 3)) else 0.0, "C3": lambda n: 0.99}
res = {}
for delta in (0.05, 0.1):
    M = int(LMAX / delta) - 3
    xk = np.exp((np.arange(M) + 4) * delta)
    res[delta] = {"x": xk.tolist()}
    for f, wfun in fams.items():
        t = toeplitz_col(delta, M, wfun)
        E, g = levinson(t)
        e = np.log(np.abs(E) / t[0]) * np.sign(E)
        lmin = [float(np.linalg.eigvalsh(np.array([[t[abs(i - j)] for j in range(N)] for i in range(N)]))[0]) for N in range(1, M + 1)]
        kstar = int(np.argmax(E <= 0)) if np.any(E <= 0) else None
        res[delta][f] = dict(t=t.tolist(), E=E.tolist(), g=g.tolist(), e=e.tolist(), lmin=lmin, kstar=kstar,
                             xstar=float(xk[kstar]) if kstar is not None else None, T0=float(t[0]))
        print(f"delta={delta} {f}: T0={t[0]:.6e} first E<=0 at k={kstar} x={res[delta][f]['xstar']}; "
              f"last E/T0={E[-1]/t[0]:.3e} at x={xk[len(E)-1]:.3f}; min lmin/T0={min(lmin)/t[0]:.3e}", flush=True)

# V1: zero sum check for Z
from sage.all import lcalc
zs = np.array([float(z) for z in lcalc.zeros(10000)])
for delta in (0.05, 0.1):
    t = np.array(res[delta]["Z"]["t"]); M = len(t)
    ph = delta * np.sinc(delta * zs / (2 * math.pi)) ** 4
    tz = np.array([2 * np.sum(ph ** 2 * np.cos(m * delta * zs)) for m in range(M)])
    res[delta]["V1"] = float(np.max(np.abs(t - tz)) / t[0])
    print(f"V1 delta={delta}: max|T - zero sum|/T0 = {res[delta]['V1']:.3e}", flush=True)

# canary and positivity
for delta in (0.05, 0.1):
    R = res[delta]; x = np.array(R["x"]); eZ = np.array(R["Z"]["e"])
    EZ = np.array(R["Z"]["E"]) / R["Z"]["T0"]
    above = np.where(EZ > FLOOR)[0]
    kP = int(above[-1]) if len(above) and np.all(EZ[:above[-1] + 1] > FLOOR) else int(np.argmax(EZ <= FLOOR)) - 1
    R["xP"] = float(x[kP]); print(f"P delta={delta}: zeta E_k > 1e-12 T0 up to x = {x[kP]:.3f} (k={kP}); E/T0 there {EZ[kP]:.3e}", flush=True)
    for c in ("C1", "C2"):
        ks = R[c]["kstar"]
        if ks is None:
            print(f"  {c}: no crossing up to x = {x[len(R[c]['E'])-1]:.3f}"); continue
        ec = np.array(R[c]["e"]); n = min(len(ec), len(eZ))
        diff = ec[:n] - eZ[:n]
        kc = next((k for k in range(ks) if diff[k] <= -2), None)
        R[c]["kcanary"] = kc
        kcs = "none" if kc is None else f"{kc} (x={x[kc]:.3f}, lead {ks - kc} lags, zeta E/T0 there {EZ[kc]:.3e})"
        print(f"  {c}: crossing k*={ks} (x={x[ks]:.3f}); canary k_c = {kcs}", flush=True)
    print("  e_k (zeta) at x = 2, 3, 5, 7.39, 10, 20, 55:", [round(float(eZ[min(int(np.argmin(np.abs(x - xx))), len(eZ) - 1)]), 2) for xx in (2, 3, 5, 7.389, 10, 20, 55)])

json.dump({str(d): v for d, v in res.items()}, open(f"{OUT}/levinson.json", "w"))
