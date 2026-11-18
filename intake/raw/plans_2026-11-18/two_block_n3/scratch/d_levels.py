"""d_levels (quick test; Tom: "golay at leech", "different levels of D that it will compress"): the level form around the
spin-axis levels x = (D - 1)/2 of D = 8, 16, 24, 32 (Hamming/E8 at 7/2, BW16 at 15/2, Golay/Leech at 23/2, 31/2): is there
anything at those levels (a kink, a jump, a change in the count of small states, in the photon cancellation)?
zeta: level_scan.level_real (exact cache, mp) to x = 8; Q(i): kform.matrices (floats) to x = 16.
Per x: the lowest photon-free eigenvalues, the number below 5e-3 (zeta) / 0.05 (Q(i)), and e + 2 = inf{weilForm : M0 = 1}.
Usage: sage -python d_levels.py <cache.json> <J> <dps>"""
import sys
import numpy as np
import mpmath as mp
import level_scan as ls      # level_real
import kform
cache, J, dps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
mp.mp.dps = dps
data = ls.wb._load(cache, mp, J); nodes = ls.wb.gl_nodes(mp, 300)
print("## zeta, photon-free spectrum around x = 3.5 and 7.5")
for x0 in (3.5, 7.5):
    for dx in (-0.2, -0.1, -0.05, 0.0, 0.05, 0.1, 0.2):
        x = mp.mpf(x0) + mp.mpf(dx)
        ev, ms = ls.level_real(mp, data, nodes, x, J)
        small = sum(1 for e in ev if e < mp.mpf("5e-3"))
        print(f"x={mp.nstr(x, 5)}: small {small}; lowest " + ", ".join(mp.nstr(e, 5) for e in ev[:4])
              + (f"; ratio mu0(x)/mu0 prev {mp.nstr(ev[0] / prev, 5)}" if dx != -0.2 else ""), flush=True)
        prev = ev[0]
print("## Q(i), photon-free min, small states (< 0.05), e + 2, around x = 3.5, 7.5, 11.5, 15.5")
for x0 in (3.5, 7.5, 11.5, 15.5):
    prev = None
    for dx in (-0.2, -0.1, -0.05, 0.0, 0.05, 0.1, 0.2):
        x = x0 + dx
        a, A, c, _ = kform.matrices(x, J)
        n = len(c); Z, _ = np.linalg.qr(np.column_stack([c, np.eye(n)])); Z = Z[:, 1:n]
        ev = np.linalg.eigvalsh(Z.T @ A @ Z)
        s = c @ np.linalg.solve(A, c)
        print(f"x={x:.2f}: small {int(np.sum(ev < 0.05))}; lowest {ev[0]:.5e}, {ev[1]:.5e}, {ev[2]:.5e}; e+2 {1/s + 2:.5e}"
              + (f"; mu0 ratio {ev[0]/prev:.4f}" if prev else ""), flush=True)
        prev = ev[0]
