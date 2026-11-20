"""secondDiff_primes (registered: compute/receipts/2026-11-19_secondDiff_primes/proposal.md).
The far pairing Q(S) = weilSB p (shift S p) of one pole-free piece on prime data and its second differences, against the bounds
RH gives (RH.SecondDiffDoor.abs_pairAt_le_of_rh, RH.BoundGivesHeat.pairAt_secondDiff_le).
Piece phi(w) = exp(1 - (a/2)^2/(w(a - w))) on [0, a]; p = phi'' - phi/4; A(r) = int p(w) p(w + r) dw.
For S > a: Q(S) = - int A(y - S) e^{-5y/2}/(1 - e^{-2y}) dy - sum_{n <= N} Lambda(n) n^{-1/2} A(log n - S).
Q(0) = (1/pi) int_0^oo |p^(tau)|^2 k(tau) dtau, k(tau) = Re psi(1/4 + i tau/2) - log pi.
Deterministic (no randomness). Usage (repository root, `sage -python`):
  secondDiff_primes.py run <a_num> <a_den> <N> <out.json> [plant_delta,plant_gamma,plant_amp]
"""
import sys, json, time
import numpy as np
from scipy.special import psi
from scipy.interpolate import CubicSpline

STEPS = [("2 log 2", 2 * np.log(2.0)), ("2 log 3", 2 * np.log(3.0)), ("1", 1.0), ("0.5", 0.5), ("0.1", 0.1)]
QBANDS = [(0.15, 2), (2, 5), (5, 8), (8, 11), (11, 14), (14, 99)]
DBANDS = [(0, 6), (6, 11), (11, 99)]


def piece(a, M=2 ** 14):
    w = np.linspace(0, a, M + 1); h = w[1] - w[0]
    phi = np.zeros_like(w); m = (w > 0) & (w < a)
    phi[m] = np.exp(1 - (a / 2) ** 2 / (w[m] * (a - w[m])))
    d2 = np.zeros_like(w); d2[1:-1] = (phi[2:] - 2 * phi[1:-1] + phi[:-2]) / h ** 2
    p = d2 - phi / 4
    A = np.correlate(p, p, mode='full') * h
    r = np.arange(-M, M + 1) * h
    return w, phi, p, r, A


def q_zero(a, w, phi):
    tau = np.linspace(0, 500 / a, 400001)
    out = np.empty(len(tau), dtype=complex)
    for i in range(0, len(tau), 2000):
        tt = tau[i:i + 2000][:, None]
        out[i:i + 2000] = np.trapezoid(phi[None, :] * np.exp(1j * tt * w[None, :]), w, axis=1)
    phat2 = (tau ** 2 + 0.25) ** 2 * np.abs(out) ** 2
    k = psi(0.25 + 0.5j * tau).real - np.log(np.pi)
    return float(np.trapezoid(phat2 * k, tau) / np.pi)


def prime_powers(N):
    sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]: sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0]; del sieve
    ns, lam = [primes], [np.log(primes.astype(float))]
    for q in primes[primes <= int(N ** 0.5) + 1]:
        pk, extra = q * q, []
        while pk <= N:
            extra.append(pk); pk *= q
        if extra:
            ns.append(np.array(extra, dtype=np.int64)); lam.append(np.full(len(extra), np.log(float(q))))
    ns = np.concatenate(ns); lam = np.concatenate(lam)
    o = np.argsort(ns)
    return ns[o], lam[o]


def main():
    a = int(sys.argv[2]) / int(sys.argv[3]); N = int(sys.argv[4]); out = sys.argv[5]
    plant = [float(x) for x in sys.argv[6].split(',')] if len(sys.argv) > 6 else None
    t0 = time.time()
    w, phi, p, r, Afull = piece(a)
    Aspl = CubicSpline(r, Afull)

    def A(x):
        x = np.asarray(x, dtype=float); y = np.zeros_like(x); m = np.abs(x) < a; y[m] = Aspl(x[m]); return y
    res = dict(a=a, N=N, pole_plus=float(np.trapezoid(p * np.exp(w / 2), w)),
               pole_minus=float(np.trapezoid(p * np.exp(-w / 2), w)), A_pole=float(np.trapezoid(Afull * np.exp(r / 2), r)))
    Q0 = q_zero(a, w, phi); res['Q0'] = Q0
    ns, lam = prime_powers(N)
    logn = np.log(ns.astype(float)); wt = lam / np.sqrt(ns.astype(float))
    res['prime_powers'] = int(len(ns))
    yg = np.linspace(1e-6, 30, 300001); triv = np.exp(-2.5 * yg) / (1 - np.exp(-2 * yg))

    def Qraw(S):
        lo, hi = np.searchsorted(logn, [S - a, S + a])
        pr = np.sum(wt[lo:hi] * A(logn[lo:hi] - S))
        m = np.abs(yg - S) < a
        tr = np.trapezoid(A(yg[m] - S) * triv[m], yg[m]) if m.sum() > 1 else 0.0
        return -tr - pr
    Smax = np.log(N) - a - 2 * np.log(3) - 0.01
    Sg = np.arange(a + 0.02, Smax, 0.01)
    res['S_range'] = [float(Sg[0]), float(Sg[-1])]

    def measure(Q, label):
        d = {}
        Q2L = Q(2 * np.log(2.0)); D = 2 * (Q0 - Q2L); d['Q2L'] = Q2L; d['D'] = D
        Qs = np.array([Q(S) for S in Sg])
        d['absQ_over_Q0'] = {f"[{lo},{hi})": float(np.max(np.abs(Qs[(Sg >= lo) & (Sg < hi)])) / Q0)
                             for lo, hi in QBANDS if ((Sg >= lo) & (Sg < hi)).any()}
        d['steps'] = {}
        for name, hh in STEPS:
            S2 = Sg[(Sg - hh > a + 0.01) & (Sg + hh < Smax + 2 * np.log(3))]
            dd = np.array([Q(S + hh) + Q(S - hh) - 2 * Q(S) for S in S2])
            ref = D if name == "2 log 2" else 4 * Q0
            i = int(np.argmax(dd))
            d['steps'][name] = dict(ref=("D" if name == "2 log 2" else "4Q0"), max=float(dd[i]), argmax_S=float(S2[i]),
                                    max_over_ref=float(dd[i] / ref), min=float(np.min(dd)),
                                    bands={f"[{lo},{hi})": float(np.max(dd[(S2 >= lo) & (S2 < hi)]) / ref)
                                           for lo, hi in DBANDS if ((S2 >= lo) & (S2 < hi)).any()})
        print(f"[{label}] Q(2 log 2) = {Q2L:.6f}, D = {D:.6f}", flush=True)
        print(f"[{label}] max |Q|/Q(0) by band: " + ", ".join(f"{k} {v:.4f}" for k, v in d['absQ_over_Q0'].items()), flush=True)
        for name, s in d['steps'].items():
            print(f"[{label}] h = {name:7s}: max/{s['ref']} = {s['max_over_ref']:+.4f} at S = {s['argmax_S']:.2f}; bands "
                  + ", ".join(f"{k} {v:+.4f}" for k, v in s['bands'].items()), flush=True)
        return d
    print(f"a = {a}, N = {N:.0e}, prime powers {len(ns)}, S in [{Sg[0]:.2f}, {Sg[-1]:.2f}]; pole moments "
          f"{res['pole_plus']:.2e}, {res['pole_minus']:.2e}; int A e^(r/2) = {res['A_pole']:.2e}; Q(0) = {Q0:.6f}", flush=True)
    res['measured'] = measure(Qraw, 'zeta')
    if plant:
        dl, gm, amp = plant
        res['control'] = dict(delta=dl, gamma=gm, amp_over_Q0=amp)
        res['control']['measured'] = measure(lambda S: Qraw(S) + amp * Q0 * np.exp(dl * S) * np.cos(gm * S), 'planted')
    res['seconds'] = time.time() - t0
    json.dump(res, open(out, 'w'), indent=1)
    print(f"wall {res['seconds']:.1f} s", flush=True)


if __name__ == '__main__':
    main()
