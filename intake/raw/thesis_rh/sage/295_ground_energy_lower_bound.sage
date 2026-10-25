"""
295_ground_energy_lower_bound.sage (2026-09-04) — the gap left by the proved lower bounds
RHClose.GroundEnergySequence.neg_kappa_le_groundEnergy  :  -kappa(x)          <= groundEnergy(x)
RHClose.LevyFloor.groundEnergy_ge_levyFloor             :  4/sqrt(x)-kappa(x) <= groundEnergy(x)
with kappa(x) = 2*combMass(x) - archKernel(0), combMass(x) = sum_{n<=x} Lambda(n)/sqrt(n),
archKernel(0) = psi(1/4) - log(pi).  RH needs 0 <= groundEnergy(x) at every x.
Reports the two bounds and the residual deficit each leaves.
"""
import os, json
from mpmath import mp, mpf, psi, pi, log, sqrt
mp.dps = 25
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out", "295_ground_energy_lower_bound")

k0 = psi(0, mpf(1)/4) - log(pi)
print("archKernel(0) = psi(1/4) - log(pi) = %s" % mp.nstr(k0, 12))
print("  (Lean has archKernel_0_gt_neg_seven: -7 < archKernel 0 -- consistent: %s)" % (k0 > -7))

def combMass(x):
    s = mpf(0)
    for n in range(2, int(x)+1):
        L = 0
        m, p = n, None
        for q in prime_range(2, n+1):
            if n % q == 0:
                t = n
                while t % q == 0: t //= q
                if t == 1: L = float(log(q))
                break
        if L: s += mpf(L)/sqrt(mpf(n))
    return s

print()
print("%8s %12s %12s %12s %12s %12s" % ("x", "combMass", "kappa(x)", "-kappa", "4/sqrt(x)", "levy bound"))
rows = []
for x in [2, 3, 5, 10, 50, 100, 1000, 10000]:
    S = combMass(x)
    kap = 2*S - k0
    b1 = -kap
    b2 = 4/sqrt(mpf(x)) - kap
    rows.append({"x": int(x), "combMass": float(S), "kappa": float(kap),
                 "bound_neg_kappa": float(b1), "bound_levy": float(b2),
                 "levy_gain": float(4/sqrt(mpf(x)))})
    print("%8d %12.5f %12.5f %12.5f %12.5f %12.5f" % (x, S, kap, b1, 4/sqrt(mpf(x)), b2))

print()
print("RH needs 0 <= groundEnergy(x).  Deficit still to close (= -bound), and the Levy gain's share:")
for r in rows:
    share = 100.0*r["levy_gain"]/r["kappa"]
    print("  x=%6d  deficit %10.4f   Levy floor closes %6.3f%% of it" % (r["x"], -r["bound_levy"], share))
print()
print("kappa grows like 4*sqrt(x) (Chebyshev: sum Lambda(n)/sqrt(n) ~ 2 sqrt(x)); the floor falls")
print("like 4/sqrt(x).  Ratio of what is needed to what is supplied ~ x.")
json.dump({"archKernel0": float(k0), "rows": rows}, open(OUT+".json","w"), indent=1)
print("saved", OUT+".json")
