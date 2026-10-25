"""
archkernel_node_check.sage (2026-09-27)
archKernel(tau) - archKernel(45) = Re psi(1/4 + i tau/2) - Re psi(1/4 + 45i/2) (mpmath, 50 digits) against
ArchKernelNode.archKernel_sub_decomp's head (n < 500) + Hurwitz series (1 <= r < 6) with exact zeta(j, 500.25);
reports the deviation and the remainder bound 2 (45/2)^12 zeta(13, 500.25).
"""
import mpmath as mp
mp.mp.dps = 50
C = mp.mpf(45) / 2
N, K = 500, 6
def ak(t): return mp.re(mp.digamma(mp.mpf(1)/4 + 1j * t / 2))
Z = {j: mp.zeta(j, N + mp.mpf(1)/4) for j in range(3, 2*K + 2, 2)}
bound = 2 * C ** (2*K) * Z[2*K + 1]
for t in [mp.mpf(0), mp.mpf('0.37'), mp.mpf(7), mp.mpf('22.5'), mp.mpf('44.9')]:
    c = t / 2
    head = sum((n + mp.mpf(1)/4) / ((n + mp.mpf(1)/4)**2 + C**2) - (n + mp.mpf(1)/4) / ((n + mp.mpf(1)/4)**2 + c**2) for n in range(N))
    tail = sum((-1)**r * (C**(2*r) - c**(2*r)) * Z[2*r + 1] for r in range(1, K))
    exact = ak(t) - ak(45)
    print(f"tau={mp.nstr(t, 6)} exact={mp.nstr(exact, 25)} dev={mp.nstr(abs(exact - head - tail), 5)} bound={mp.nstr(bound, 5)}")
