"""Planted-only predictions for the secondDiff control rerun (no primes): for P(S) = e^{dS} cos(gS), the statistic
G_P = max_{S in [11, Send)} D2 P(S) / max_{S in [Smin, 6)} D2 P(S), D2 the second difference along h = 2 log 2, on the grid the
generator uses (a = 1/8, N = 1e8: S from a + 0.02 step 0.01, S - h > a + 0.01, S <= Smax = log N - a - 2 log 3 - 0.01)."""
import numpy as np
a = 1 / 8; N = 1e8; h = 2 * np.log(2.0)
Smax = np.log(N) - a - 2 * np.log(3) - 0.01
Sg = np.arange(a + 0.02, Smax, 0.01)
S2 = Sg[(Sg - h > a + 0.01) & (Sg + h < Smax + 2 * np.log(3))]
print(f"grid S2 in [{S2[0]:.2f}, {S2[-1]:.2f}]")
for g in (20.0, 30.0):
    for d in (0.0, 0.05, 0.1, 0.15, 0.2, 0.3):
        P = lambda S: np.exp(d * S) * np.cos(g * S)
        dd = P(S2 + h) + P(S2 - h) - 2 * P(S2)
        lo = np.max(dd[S2 < 6]); hi = np.max(dd[S2 >= 11])
        print(f"gamma {g:4.0f} delta {d:4.2f}: planted-only band max [.,6) {lo:.4f}, [11,.) {hi:.4f}, G_P = {hi / lo:.3f}")
