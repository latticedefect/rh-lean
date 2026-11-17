"""Quick test, not a receipt. Zero-count deficit heuristic for the hard window:
crossover t* where the envelope of Xi(t) (max |Xi| over a window of width 2 around t) equals the edge term 2 Phi(L)/t
(Xi_L(t) - Xi(t) ~ -2*2 Phi(L) sin(Lt)/t with the normalisation Xi = 2 int Phi cos); predicted off-circle count
2*(L t*/pi - N_Xi(t*)), N_Xi from mpmath.nzeros. Compared with compute/receipts/2026-11-12_sampled_polya (large-N off counts)."""
import mpmath as mp
mp.mp.dps = 30
sys_import = None
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import sampled_polya as SP
def Xi(t):
    s = mp.mpf(1)/2 + 1j*mp.mpf(t)
    return abs(s*(s-1)/2*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s))
def env(t):
    return max(Xi(t + d) for d in [x/10 for x in range(-10, 11)])
meas = {0.75: 4, 1.0: 12, 1.25: 20, 1.5: 36, 1.75: 60, 2.0: 98}
for L in [0.75, 1.0, 1.25, 1.5, 1.75, 2.0]:
    mp.mp.dps = 60
    edge = 4 * SP.Phi(mp, L)
    mp.mp.dps = 30
    lo, hi = 2.0, 2000.0
    for _ in range(40):
        mid = (lo + hi) / 2
        if env(mid) > edge / mid: lo = mid
        else: hi = mid
    ts = lo
    n = mp.nzeros(ts)
    print(f"L={L} t*={ts:.1f} L t*/pi={L*ts/mp.pi:.1f} N_Xi={n} predicted_off={2*(L*ts/mp.pi - n):.1f} measured_off(N large)={meas[L]}  2pi e^(2L+1)={2*mp.pi*mp.e**(2*L+1):.0f}", flush=True)
