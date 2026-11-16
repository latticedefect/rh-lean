# Rational data for Diag.lean (exact Fractions): lower bounds delta_k <= d_k = c_L + W_k/2 + p_k - (log 2/sqrt 2) cos(pi k log 2/L)
# at L = log 3, k = 1..16, from d_k = k(omega)/2 + sigma sum_m 9^-m/sqrt3 a_m/(a_m^2+omega^2) + (4/sqrt3) sigma/(1+4 omega^2)
# - S cos(theta_k) (diag_exact, poleCos_eq). Usage: /usr/bin/python3 gen_diag.py [--check] [--lean]
import sys, os
from fractions import Fraction as F
from math import floor, factorial
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("gk", os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_kvalues.py"))
PI_LO = F(314159265358979323846, 10**20); PI_HI = F(314159265358979323847, 10**20)
LOG2_LO = F(34657359027997265407, 5 * 10**19); LOG2_HI = F(69314718055994530943, 10**20)
LOG3_HI = F(109861228866810969141, 10**20)
K32 = 12
LOG32_LO = sum(2 * F(1, 2 * j + 1) * F(1, 5) ** (2 * j + 1) for j in range(K32))   # sum_le_log_one_add_inv (a = 2)
LOG3_LO = LOG2_LO + LOG32_LO
S3_LO, S3_HI = F(57735026918962576450, 10**20), F(14433756729740644113, 25 * 10**18)   # 1/sqrt3
S2_LO, S2_HI = F(70710678118654752440, 10**20), F(70710678118654752441, 10**20)         # 1/sqrt2
assert S3_LO ** 2 * 3 <= 1 <= S3_HI ** 2 * 3 and S2_LO ** 2 * 2 <= 1 <= S2_HI ** 2 * 2
SLO, SHI = LOG2_LO * S2_LO, LOG2_HI * S2_HI
RLO, RHI = LOG2_LO / LOG3_HI, LOG2_HI / LOG3_LO
MS = 8; MC = 30
def a(m): return 2 * F(m) + F(1, 2)
def cosT(M, x): return sum((-1) ** m * x ** (2 * m) / factorial(2 * m) for m in range(M))
KAP = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kvalues_lean.txt")):
    pass
import subprocess
out = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen_kvalues.py")], capture_output=True, text=True).stdout
for l in out.split("\n"):
    if l.startswith("-- k="):
        p = l.split(); k = int(p[1][2:-1]); h = F(p[5]); r = F(p[7]); KAP[k] = (h, r)
    if l.startswith("-- k0lo"):
        K0LO = F(l.split()[3])
def rdown(x, d=10**15): return F(floor(x * d), d)
rows = []
for k in range(1, 17):
    s = 1 if k % 2 == 0 else -1
    WLO, WHI = (PI_LO * k / LOG3_HI) ** 2, (PI_HI * k / LOG3_LO) ** 2
    kap = K0LO + KAP[k][0] + KAP[k][1]
    if s == 1:
        ser = sum(S3_LO * F(1, 9) ** m * a(m) / (a(m) ** 2 + WHI) for m in range(MS))
        pole = 4 * S3_LO / (1 + 4 * WHI)
    else:
        ser = -(sum(S3_HI * F(1, 9) ** m * a(m) / (a(m) ** 2 + WLO) for m in range(MS)) + S3_HI * F(1, 9) ** MS * F(9, 8) / a(MS))
        pole = -4 * S3_HI / (1 + 4 * WLO)
    j = round(float(k * RLO) / 2)
    clo, chi = k * RLO - 2 * j, k * RHI - 2 * j
    assert clo * chi > 0 and abs(clo) <= 1 and abs(chi) <= 1
    cstar = rdown(min(abs(clo), abs(chi)), 10**18)
    x = PI_LO * cstar
    chiB = cosT(MC, x) + 2 * x ** (2 * MC) / factorial(2 * MC)
    prime = -SHI * chiB if chiB >= 0 else -SLO * chiB
    delta = rdown(kap / 2 + ser + pole + prime)
    rows.append(dict(k=k, s=s, j=j, cstar=cstar, sign=(1 if clo > 0 else -1), delta=delta))
print(f"-- LOG3_LO = {float(LOG3_LO)}")
for r in rows: print(f"-- k={r['k']}: j {r['j']} c* {float(r['cstar']):.6f} sign {r['sign']} delta {float(r['delta']):.12f}")
if "--check" in sys.argv:
    import mpmath as mp
    mp.mp.dps = 40
    L = mp.log(3)
    for r in rows:
        k = r['k']; om = mp.pi * k / L
        kk = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * om / 2)) - mp.log(mp.pi)
        ser = (-1) ** k * mp.nsum(lambda m: mp.exp(-(2 * m + mp.mpf(1) / 2) * L) * (2 * m + mp.mpf(1) / 2) / ((2 * m + mp.mpf(1) / 2) ** 2 + om ** 2), [0, mp.inf])
        d = kk / 2 + ser + 4 * mp.sinh(L / 2) * (-1) ** k / (1 + 4 * om ** 2) - mp.log(2) / mp.sqrt(2) * mp.cos(mp.pi * k * mp.log(2) / L)
        print(f"k={k}: d_k {mp.nstr(d, 12)}  d_k - delta_k {mp.nstr(d - mp.mpf(r['delta'].numerator) / r['delta'].denominator, 3)}")
