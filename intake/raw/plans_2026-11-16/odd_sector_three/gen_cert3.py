# Certificate data for Cert3.lean (exact Fractions): the low modes k = 1..8 of the odd sector at level 3.
# delta-bar = (delta_9 + delta_10)/2, m_k = delta_par(k) - delta_k, G(t) = I/2 + t B (B = gB), C ~ G(1/pi)^-1 (rational),
# P(t) = lam (2C - C G(t) C) - diag(m) PSD at t0 = 1/PI_HI11, t1 = 1/PI_LO11 by exact LDL^T. c = 2(delta-bar - lam).
import os, sys, subprocess
from fractions import Fraction as F
from math import floor
HERE = os.path.dirname(os.path.abspath(__file__))
import mpmath as mp
mp.mp.dps = 60
# the proved delta_k (DiagModes): read them from the generator
out = subprocess.run([sys.executable, os.path.join(HERE, "gen_diag_lean.py")], capture_output=True, text=True).stdout
src = open(os.path.join(HERE, "DiagModes.lean"), encoding="utf-8").read()
import re
DEL = {int(m.group(1)): F(int(m.group(2)), int(m.group(3))) for m in re.finditer(r"theorem diag_ge_(\d+) : \((-?\d+) / (\d+) : ℝ\)", src)}
n = 8
do, de = DEL[9], DEL[10]
assert all(DEL[k] >= do for k in (11, 13, 15)) and all(DEL[k] >= de for k in (12, 14, 16))
dbar = (do + de) / 2
def rd(x, d): return F(floor(x * d), d)
m = [rd((do if k % 2 else de) - DEL[k], 10**12) for k in range(1, n + 1)]     # m_k rounded DOWN? (see below)
# m_k enters as -m_k a_k^2 in the bound; rounding m_k UP keeps it valid: use ceil
m = [-rd(-((do if k % 2 else de) - DEL[k]), 10**10) for k in range(1, n + 1)]
def gB(a, b):
    if (a + b) % 2 == 0: return F(0)
    return F(2 * b, b * b - a * a) if a % 2 == 1 else F(2 * a, a * a - b * b)
B = [[gB(a, b) for b in range(1, n + 1)] for a in range(1, n + 1)]
PI_LO11, PI_HI11 = F(314159265358, 10**11), F(314159265359, 10**11)
t0, t1 = 1 / PI_HI11, 1 / PI_LO11
Gm = mp.matrix(n, n)
for i in range(n):
    for j in range(n):
        Gm[i, j] = (mp.mpf(1) / 2 if i == j else 0) + mp.mpf(B[i][j].numerator) / B[i][j].denominator / mp.pi
Ginv = Gm ** -1
# lam_max of G^1/2 M G^1/2 = max eig of M G (generalised): eig of Ginv^-1... use symmetric: sqrt
E, Q = mp.eigsy(Gm)
Gh = Q * mp.diag([mp.sqrt(e) for e in E]) * Q.T
Mm = mp.diag([mp.mpf(x.numerator) / x.denominator for x in m])
lmax = max(mp.eigsy(Gh * Mm * Gh)[0])
print("delta_o", float(do), "delta_e", float(de), "dbar", float(dbar), "lam_max", mp.nstr(lmax, 12), "margin", mp.nstr(mp.mpf(dbar.numerator) / dbar.denominator - lmax, 6))
lam = F(int(mp.ceil((lmax + mp.mpf("5e-7")) * 10**9)), 10**9)
C = [[F(int(mp.nint(Ginv[i, j] * 10**4)), 10**4) for j in range(n)] for i in range(n)]
for i in range(n):
    for j in range(i):
        C[i][j] = C[j][i]
def matmul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
Q0 = [[2 * C[i][j] - sum(C[i][k] * C[k][j] for k in range(n)) / 2 for j in range(n)] for i in range(n)]
CBC = matmul(matmul(C, B), C)
def P(t): return [[lam * (Q0[i][j] - t * CBC[i][j]) - (m[i] if i == j else 0) for j in range(n)] for i in range(n)]
def ldl(A):
    A = [row[:] for row in A]; Lm = [[F(0)] * n for _ in range(n)]; D = [F(0)] * n
    for i in range(n):
        D[i] = A[i][i]
        if D[i] <= 0: return None, D
        for j in range(i + 1, n): Lm[i][j] = A[i][j] / D[i]
        for j in range(i + 1, n):
            for k in range(i + 1, n): A[j][k] -= Lm[i][j] * Lm[i][k] * D[i]
    return Lm, D
L0, D0 = ldl(P(t0)); L1, D1 = ldl(P(t1))
print("lam", float(lam), "c = 2(dbar - lam) =", float(2 * (dbar - lam)), "LDL t0 ok", L0 is not None, "t1 ok", L1 is not None)
if L0: print("min pivot t0", float(min(D0)), "t1", float(min(D1)), "max digits", max(len(str(x.numerator)) + len(str(x.denominator)) for x in D0 + D1))
import json
json.dump({"dbar": str(dbar), "do": str(do), "de": str(de), "m": [str(x) for x in m], "lam": str(lam),
           "C": [[str(x) for x in r] for r in C]}, open(os.path.join(HERE, "cert3_data.json"), "w"), indent=0)

# ---- Lean text
def q(x): return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
b = [f"b{i+1}" for i in range(n)]
def quad(Mx):
    terms = []
    for i in range(n):
        for j in range(i, n):
            c = Mx[i][j] if i == j else Mx[i][j] + Mx[j][i]
            if c != 0: terms.append(f"{q(c)} * {b[i]} * {b[j]}")
    return " + ".join(terms)
Q0full = [[lam * Q0[i][j] - (m[i] if i == j else 0) for j in range(n)] for i in range(n)]
Q1full = [[lam * CBC[i][j] for j in range(n)] for i in range(n)]
args = " ".join(b)
L = []
L.append(f"/-- `λ(2C − ½C²) − diag(m)` as a quadratic form. -/\ndef certQ0 ({args} : ℝ) : ℝ :=\n  " + quad(Q0full))
L.append(f"/-- `λ·CBC` as a quadratic form. -/\ndef certQ1 ({args} : ℝ) : ℝ :=\n  " + quad(Q1full))
for name, tt, Lm, Dv in (("t0", t0, L0, D0), ("t1", t1, L1, D1)):
    terms = []
    for i in range(n):
        lin = b[i] + "".join(f" + {q(Lm[i][j])} * {b[j]}" for j in range(i + 1, n) if Lm[i][j] != 0)
        terms.append(f"{q(Dv[i])} * ({lin}) ^ 2")
    L.append(f"lemma cert3_ldl_{name} ({args} : ℝ) :\n    certQ0 {args} - {q(tt)} * certQ1 {args} =\n      " + " +\n      ".join(terms) + f" := by\n  unfold certQ0 certQ1; ring")
L.append("/-- `C`, `m`, `λ` -/\ndef C3 : ℕ → ℕ → ℝ\n" + "\n".join(f"  | {i}, {j} => {q(C[i][j])}" for i in range(n) for j in range(n)) + "\n  | _, _ => 0")
L.append("def m3 : ℕ → ℝ\n" + "\n".join(f"  | {i} => {q(m[i])}" for i in range(n)) + "\n  | _ => 0")
L.append(f"def lam3 : ℝ := {q(lam)}")
L.append(f"def dbar3 : ℝ := {q(dbar)}")
open(os.path.join(HERE, "cert3_lean.txt"), "w", encoding="utf-8").write("\n\n".join(L) + "\n")
print("t0", t0, "t1", t1, "digits", max(len(str(x.numerator)) + len(str(x.denominator)) for x in D0 + D1))
