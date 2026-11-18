"""Controls for residual_map.py (quick test). Run from the repository root with `sage -python`.
C1: the even-sector matrices G, Ar, Pr_m and the pole vector equal compute/sage/widen_budget/widen_budget.py's own
    `level()` (read end to end; imported, not modified) on the same exact data, at levels 3, 5, 10, J = 20, 40 digits.
C2: the even photon-free minimum at levels 3, 4 (J = 40, mpmath) against the record's lambda(3) = 9.5e-4, lambda(4) = 9.9e-8
    (dag/STATE.md section 3, receipts 2026-11-15_photon_lock and 2026-11-01_widen_budget).
C3: the odd full form (weilS on odd windows) at levels 2 and 3 against the sealed lower bounds 15267/312500 and 1/200000
    (RH.OddSectorTwo.oddSector_two_ge, RH.OddThree.oddSector_three_ge; theirs are lower bounds on every odd window,
    ours is the bottom on the class, so ours must be >= theirs).
C4: each windowed square d_n^dag d_n = D_n + Pr_n is positive semidefinite (Cauchy-Schwarz), checked in mpmath.
"""
import sys, os, importlib.util
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import residual_map as rm
spec = importlib.util.spec_from_file_location("wb", "compute/sage/widen_budget/widen_budget.py")
wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)

mp.mp.dps = 40
EV, OD = os.path.join(HERE, "cache40_even.json"), os.path.join(HERE, "cache40_odd.json")
nodes = rm.gl_nodes(mp, 300)

print("C1 (mine vs widen_budget.level, even sector, J = 20):")
J = 20
_, de = rm.load(mp, EV, J)
wbd = wb._load(EV, mp, J)            # same file: widen_budget reads pairs[i,j][0], [1] (f0 and q)
for x in (3, 5, 10):
    L = rm.level(mp, 0, de, nodes, mp.mpf(x), J)
    W = wb.level(mp, wbd, nodes, x, J, mp.mpf(1))
    dif = max(abs(L["G"][i, j] - W["G"][i, j]) for i in range(J) for j in range(J))
    dif = max(dif, max(abs(L["Ar"][i, j] - W["Ar"][i, j]) for i in range(J) for j in range(J)))
    for m in W["Pr"]:
        dif = max(dif, max(abs(L["Pr"][m][i, j] - W["Pr"][m][i, j]) for i in range(J) for j in range(J)))
    dif = max(dif, max(abs(L["p"][i] - W["c"][i]) for i in range(J)))
    print(f"  x={x}: prime powers {sorted(W['Pr'])} == {L['ms']}; max |difference| = {mp.nstr(dif, 3)}")

print("C2 (even photon-free minimum, J = 40, mpmath):")
J = 40
_, de = rm.load(mp, EV, J)
for x, rec in ((3, "9.5e-4"), (4, "9.9e-8")):
    L = rm.level(mp, 0, de, nodes, mp.mpf(x), J)
    A0 = L["Ar"].copy()
    for M in L["Pr"].values(): A0 += M
    e = wb.cmin(mp, A0, L["G"], L["p"])
    print(f"  x={x}: lambda = {mp.nstr(e[0], 6)}  (record {rec})")

print("C3 (odd full form bottom, J = 40, mpmath):")
_, do = rm.load(mp, OD, J)
for x, bound in ((2, Fraction(15267, 312500)), (3, Fraction(1, 200000))):
    L = rm.level(mp, 1, do, nodes, mp.mpf(x), J)
    A = L["Ar"].copy()
    for M in L["Pr"].values(): A += M
    A += -2 * (L["p"] * L["p"].T)
    Lc = mp.cholesky(L["G"]); Li = mp.inverse(Lc); B = Li * A * Li.T; B = (B + B.T) / 2
    e = sorted(mp.eigsy(B, eigvals_only=True))
    print(f"  x={x}: bottom = {mp.nstr(e[0], 6)} >= sealed bound {float(bound):.6g}: {e[0] >= mp.mpf(bound.numerator) / bound.denominator}")

print("C4 (each square PSD, both sectors, J = 40, levels 10 and 36):")
for par, d in ((0, de), (1, do)):
    for x in (10, 36):
        L = rm.level(mp, par, d, nodes, mp.mpf(x), J)
        Lc = mp.cholesky(L["G"]); Li = mp.inverse(Lc)
        worst = mp.inf
        for m in L["ms"]:
            S = L["D"][m] + L["Pr"][m]; B = Li * S * Li.T; B = (B + B.T) / 2
            worst = min(worst, min(mp.eigsy(B, eigvals_only=True)))
        print(f"  parity {par} x={x}: min over n < x of bottom(d_n^dag d_n) = {mp.nstr(worst, 3)}")
