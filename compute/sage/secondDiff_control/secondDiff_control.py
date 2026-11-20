"""secondDiff_control (registered: compute/receipts/2026-11-19_secondDiff_control/proposal.md).
Planted off-line-shaped terms 0.05 Q(0) e^{dS} cos(gS) in zeta's far pairing Q (piece a = 1/8, prime powers up to N), and the
growth statistic G of the second difference along h = 2 log 2: band max on [11, .) over band max on [., 6), each over D.
Imports compute/sage/secondDiff_primes/secondDiff_primes.py unchanged (piece, q_zero, prime_powers). Deterministic.
Usage (repository root, `sage -python`): secondDiff_control.py <a_num> <a_den> <N> <out.json>
"""
import sys, os, json, time, importlib.util
import numpy as np
from scipy.interpolate import CubicSpline

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('sdp', os.path.join(HERE, '..', 'secondDiff_primes', 'secondDiff_primes.py'))
sdp = importlib.util.module_from_spec(spec); spec.loader.exec_module(sdp)

GAMMAS = [20.0, 30.0]
DELTAS = [0.0, 0.05, 0.10, 0.15, 0.20, 0.30]
AMP = 0.05


def main():
    a = int(sys.argv[1]) / int(sys.argv[2]); N = int(sys.argv[3]); out = sys.argv[4]
    t0 = time.time()
    w, phi, p, r, Afull = sdp.piece(a)
    Aspl = CubicSpline(r, Afull)

    def A(x):
        x = np.asarray(x, dtype=float); y = np.zeros_like(x); m = np.abs(x) < a; y[m] = Aspl(x[m]); return y
    Q0 = sdp.q_zero(a, w, phi)
    ns, lam = sdp.prime_powers(N)
    logn = np.log(ns.astype(float)); wt = lam / np.sqrt(ns.astype(float))
    yg = np.linspace(1e-6, 30, 300001); triv = np.exp(-2.5 * yg) / (1 - np.exp(-2 * yg))

    def Qraw(S):
        lo, hi = np.searchsorted(logn, [S - a, S + a])
        pr = np.sum(wt[lo:hi] * A(logn[lo:hi] - S))
        m = np.abs(yg - S) < a
        tr = np.trapezoid(A(yg[m] - S) * triv[m], yg[m]) if m.sum() > 1 else 0.0
        return -tr - pr
    h = 2 * np.log(2.0)
    Smax = np.log(N) - a - 2 * np.log(3) - 0.01
    Sg = np.arange(a + 0.02, Smax, 0.01)
    S2 = Sg[(Sg - h > a + 0.01) & (Sg + h < Smax + 2 * np.log(3))]
    Qc = np.array([Qraw(S) for S in S2]); Qp = np.array([Qraw(S + h) for S in S2]); Qm = np.array([Qraw(S - h) for S in S2])
    Q2L = Qraw(h)
    lo_m = S2 < 6; hi_m = S2 >= 11
    res = dict(a=a, N=N, Q0=Q0, Q2L_zeta=Q2L, amp_over_Q0=AMP, S2_range=[float(S2[0]), float(S2[-1])], configs=[])
    dz = (Qp + Qm - 2 * Qc) / (2 * (Q0 - Q2L))
    res['zeta_only'] = dict(D=2 * (Q0 - Q2L), band_lo=float(np.max(dz[lo_m])), band_hi=float(np.max(dz[hi_m])),
                            G=float(np.max(dz[hi_m]) / np.max(dz[lo_m])))
    print(f"a = {a}, N = {N:.0e}, Q(0) = {Q0:.6f}, S2 in [{S2[0]:.2f}, {S2[-1]:.2f}]", flush=True)
    print(f"zeta only: band max [.,6) {res['zeta_only']['band_lo']:.4f}, [11,.) {res['zeta_only']['band_hi']:.4f}, "
          f"G = {res['zeta_only']['G']:.4f}", flush=True)
    for g in GAMMAS:
        for d in DELTAS:
            P = lambda S: AMP * Q0 * np.exp(d * S) * np.cos(g * S)
            D = 2 * (Q0 - (Q2L + P(h)))
            dd = (Qp + P(S2 + h) + Qm + P(S2 - h) - 2 * (Qc + P(S2))) / D
            dP = P(S2 + h) + P(S2 - h) - 2 * P(S2)
            c = dict(gamma=g, delta=d, D=D, band_lo=float(np.max(dd[lo_m])), band_hi=float(np.max(dd[hi_m])),
                     G=float(np.max(dd[hi_m]) / np.max(dd[lo_m])), G_P=float(np.max(dP[hi_m]) / np.max(dP[lo_m])))
            res['configs'].append(c)
            print(f"gamma {g:4.0f} delta {d:4.2f}: band max [.,6) {c['band_lo']:.4f}, [11,.) {c['band_hi']:.4f}, "
                  f"G = {c['G']:.4f} (planted alone G_P = {c['G_P']:.3f})", flush=True)
    res['seconds'] = time.time() - t0
    json.dump(res, open(out, 'w'), indent=1)
    print(f"wall {res['seconds']:.1f} s", flush=True)


if __name__ == '__main__':
    main()
