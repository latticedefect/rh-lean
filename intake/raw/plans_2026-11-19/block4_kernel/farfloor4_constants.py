"""Constants for KernelBlock4/FarFloor.lean (x = 4, T = 130), exact in Sage QQ, mirroring the Lean proof's last step:
mu = farFloor 4 130 = archKernel 130 - 2 combMass 4,  archKernel 130 = archKernel 0 + sum_n termK n 130,
archKernel 0 = -gamma - pi/2 - 3 log 2 - log pi (sealed archKernel_zero_closed); head n < N exact, tail by tail_enclosure (u = 65^2).
The generic bounds are the level-3 FarFloor's (gamma_le, pi_lt, log_two_mem, log_pi_le, log_three_le, inv_sqrt_*_le).
Run: sage -python intake/raw/plans_2026-11-19/block4_kernel/farfloor4_constants.py [N]
"""
import sys, time
from sage.all import QQ, RealField, floor, ceil
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
t0 = time.time()
u = QQ(65) ** 2
head = sum(1 / (QQ(n) + QQ(1) / 4) - (QQ(n) + QQ(1) / 4) / ((QQ(n) + QQ(1) / 4) ** 2 + u) for n in range(N))
s0 = QQ(N) - QQ(19) / 4
Q1 = 1 / ((4 + s0) * (5 + s0)); Q2 = 1 / ((3 + s0) * (4 + s0) * (5 + s0) * (6 + s0))
Q3 = 1 / ((2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0))
Q4 = 1 / ((1 + s0) * (2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0) * (8 + s0))
tailLo = u * (Q1 / 2 - Q2 / 4) - u ** 2 * (Q2 / 4) + u ** 3 * (Q3 / 6 - 14 * (Q4 / 8)) - u ** 4 * (Q4 / 8)
D = 10 ** 25
h_lo = QQ(floor(head * D)) / D; t_lo = QQ(floor(tailLo * D)) / D
gam_hi = QQ(57721566490154045251) / 10 ** 20; pi_hi = QQ(314159265358979323847) / 10 ** 20
l2_hi = QQ(69314718055994530943) / 10 ** 20; l3_hi = QQ(109861228866810969141) / 10 ** 20
lpi_hi = QQ(109861228866810969141) / 10 ** 20 + QQ(1152939929532262069) / (25 * 10 ** 18)
is2_hi = QQ(70710678118654752441) / 10 ** 20; is3_hi = QQ(14433756729740644113) / (25 * 10 ** 18)
twoS_hi = 2 * (l2_hi * is2_hi + l3_hi * is3_hi + l2_hi / 2)
twoS_dec = QQ(ceil(twoS_hi * D)) / D
mu_bound = -gam_hi - pi_hi / 2 - 3 * l2_hi - lpi_hi + h_lo + t_lo - twoS_dec
R = RealField(120)
print(f"N = {N}: head = {R(head)} (denominator bits {head.denominator().nbits()}), tailLo = {R(tailLo)}; {time.time() - t0:.1f} s")
print("h_lo =", h_lo, "\nt_lo =", t_lo, "\ntwoS_hi (decimal, up) =", twoS_dec)
print("mu lower bound from the Lean route =", R(mu_bound))
from sage.all import ComplexBallField, RealBallField
RB = RealBallField(200); CB = ComplexBallField(200)
mu_true = CB(QQ(1) / 4, 65).psi().real() - RB.pi().log() - 2 * (RB(2).log() / RB(2).sqrt() + RB(3).log() / RB(3).sqrt() + RB(2).log() / 2)
print("mu (arb) =", mu_true.mid().n(60), "  route slack mu - bound =", (mu_true - RB(mu_bound)).mid().n(20))
for cand in (QQ(876813933136) / 10 ** 13, QQ(876813933137) / 10 ** 13):
    print("candidate mu_lo", cand, "<= bound:", cand <= mu_bound)
