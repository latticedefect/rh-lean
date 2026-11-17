"""Quick test, not a receipt: precision check of tapered.py (same counts at a much higher dps)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__)); sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import mpmath as mp, sampled_polya as SP, tapered as TP
for name, L, N in [("tukey0.5", 1.0, 128), ("bump", 1.0, 128), ("hard", 1.0, 128)]:
    for dps in (95, 300):
        mp.mp.dps = dps
        sig = 2 * mp.mpf(L) / N
        c = [SP.Phi(mp, sig * j) * TP.taper(mp, name, mp.mpf(j) / (N // 2)) for j in range(N // 2 + 1)]
        print(name, L, N, dps, 2 * SP.sign_count(mp, c, 160 * N)[0], flush=True)
