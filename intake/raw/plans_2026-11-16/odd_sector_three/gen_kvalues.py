# Rational data for KValues.lean (exact Fractions, standard library only): for the modes k = 1..16 at L = log 3,
# t_k <= pi k / log 3 (from pi > PI_LO, log 3 <= LOG3_HI), the head sum_{n<N} termK n t_k rounded down, the sealed
# tail_enclosure's tailLo rounded down, and kappa_k = k(0)_lo + head + tail <= k(pi k / log 3).
# Usage: /usr/bin/python3 gen_kvalues.py   (prints the Lean tables; --check compares with mpmath if available)
import sys
from fractions import Fraction as F
from math import floor
PI_LO = F(314159265358979323846, 10**20)      # Real.pi_gt_d20
PI_HI = F(314159265358979323847, 10**20)      # Lvl3FarFloor.pi_lt
LOG3_HI = F(109861228866810969141, 10**20)    # Lvl3FarFloor.log_three_le
LOG2_HI = F(69314718055994530943, 10**20)     # Lvl3FarFloor.log_two_mem.2
GAMMA_HI = F(57721566490154045251, 10**20)    # Lvl3FarFloor.gamma_le
LOGPI_HI = F(109861228866810969141, 10**20) + F(1152939929532262069, 25 * 10**18)   # Lvl3FarFloor.log_pi_le
N = 200
D = 10**18
def rdown(x, d=D): return F(floor(x * d), d)
def termQ(n, t): A = F(n) + F(1, 4); return 1 / A - A / (A * A + (t / 2) ** 2)
def Q1(s): return 1 / ((4 + s) * (5 + s))
def Q2(s): return 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))
def Q3(s): return 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))
def Q4(s): return 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))
def tailLo(s0, u, v):
    return ((u - v) * (Q1(s0) / 2 - Q2(s0) / 4) - (u ** 2 - v ** 2) * (Q2(s0) / 4)
            + (u ** 3 - v ** 3) * (Q3(s0) / 6 - 14 * (Q4(s0) / 8)) - u ** 4 * (Q4(s0) / 8))
k0lo = -GAMMA_HI - PI_HI / 2 - 3 * LOG2_HI - LOGPI_HI
rows = []
for k in range(1, 17):
    t = F(floor(k * PI_LO / LOG3_HI * 10**9), 10**9)
    h = rdown(sum(termQ(n, t) for n in range(N)))
    r = rdown(tailLo(F(N) - F(19, 4), (t / 2) ** 2, F(0)))
    rows.append((k, t, h, r, k0lo + h + r))
def q(x): return f"{x.numerator}/{x.denominator}"
print(f"-- k0lo = {q(k0lo)} = {float(k0lo)}")
for k, t, h, r, kap in rows:
    print(f"-- k={k}: t {q(t)} head {q(h)} tail {q(r)} kappa {float(kap):.15f}")
if "--check" in sys.argv:
    import mpmath as mp
    mp.mp.dps = 40
    for k, t, h, r, kap in rows:
        om = mp.pi * k / mp.log(3)
        true = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * om / 2)) - mp.log(mp.pi)
        print(f"k={k}: k(omega) - kappa = {mp.nstr(true - mp.mpf(kap.numerator) / kap.denominator, 4)}")
if "--lean" in sys.argv:
    def tab(name, idx, typ="ℚ"):
        body = " ".join(f"| {k} => {q(row[idx])}" for row in rows for k in [row[0]])
        return f"def {name} : ℕ → {typ}\n  {body} | _ => 0"
    out = [tab("tTab", 1), tab("hTab", 2), tab("rTab", 3)]
    open(__import__("os").path.join(__import__("os").path.dirname(__file__), "kvalues_lean.txt"), "w").write("\n\n".join(out) + "\n")
    print("\n\n".join(out))
