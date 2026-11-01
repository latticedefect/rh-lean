# parity_gap: even vs odd ground state of zeta's Weil form on windows [-a,a], a = log(x)/2 (Connes's "simple even ground state").
# W(g) = pole + (1/pi) int_0^inf |ghat(t)|^2 m(t) dt,  m(t) = Re psi(1/4 + i t/2) - log pi - 2 sum_{n<=x} Lambda(n)/sqrt(n) cos(t log n)
# pole: even g -> 2 M^2, M = int g cosh(w/2);  odd g -> -2 S^2, S = int g sinh(w/2).   L^2 Gram G; generalized eigenproblem.
# basis: phi_n(w) = (1-(w/a)^2)^2 P_n(w/a); even sector n = 0,2,..; odd n = 1,3,..
import sys, json, numpy as np
from numpy.polynomial import legendre as L
from scipy.special import digamma
from scipy.linalg import eigh
def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0
xq, wq = L.leggauss(400)
def sector(x0, J, parity, Smax=600.0, NS=120001):
    a = np.log(x0) / 2
    ns = [2 * i + parity for i in range(J)]
    w = a * xq; ww = a * wq
    Phi = np.array([(1 - xq ** 2) ** 2 * L.legval(xq, [0] * n + [1]) for n in ns])   # J x Q
    G = (Phi * ww) @ Phi.T
    if parity == 0: mom = Phi @ (ww * np.cosh(w / 2)); pole = 2 * np.outer(mom, mom)
    else: mom = Phi @ (ww * np.sinh(w / 2)); pole = -2 * np.outer(mom, mom)
    s = np.linspace(0, Smax, NS); t = s / a
    trig = np.cos(np.outer(t, w)) if parity == 0 else np.sin(np.outer(t, w))      # NS x Q
    gh = (trig * ww) @ Phi.T                                                        # NS x J  (ghat_n(t))
    m = np.real(digamma(0.25 + 0.5j * t)) - np.log(np.pi)
    for n in range(2, int(np.floor(x0 + 1e-12)) + 1):
        lam = mangoldt(n)
        if lam: m = m - 2 * lam / np.sqrt(n) * np.cos(t * np.log(n))
    h = s[1] - s[0]; wt = np.full(NS, h); wt[0] = wt[-1] = h / 2               # trapezoid in s; dt = ds / a
    A = pole + (gh * (wt * m)[:, None]).T @ gh / (np.pi * a)
    A = (A + A.T) / 2
    ev = eigh(A, G, eigvals_only=True)
    return ev
out = []
for x0 in [1.05, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 1.99, 2.01, 2.2, 2.5, 2.8, 2.99, 3.01, 3.5, 4.5, 6.0]:
    row = {'x': x0}
    for J in (10, 14):
        e = sector(x0, J, 0); o = sector(x0, J, 1)
        row[f'J{J}'] = {'even': [float(v) for v in e[:3]], 'odd': [float(v) for v in o[:3]]}
    e14, o14 = row['J14']['even'], row['J14']['odd']
    row['ground_in_even'] = e14[0] < o14[0]; row['simple'] = e14[0] < min(e14[1], o14[0]); row['gap_odd_minus_even'] = o14[0] - e14[0]
    out.append(row)
    print(f"x={x0:5.2f}  even {e14[0]:+.3e} {e14[1]:+.3e} | odd {o14[0]:+.3e} {o14[1]:+.3e} | gap {o14[0]-e14[0]:+.3e} | J10 even {row['J10']['even'][0]:+.3e} odd {row['J10']['odd'][0]:+.3e}", flush=True)
json.dump(out, open(sys.argv[1], 'w'), indent=1)
