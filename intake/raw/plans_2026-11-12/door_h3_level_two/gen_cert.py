# Generates the rational data of the level-2 odd-sector certificate in Certificate.lean (exact Fraction arithmetic):
# c0, the Cin table (cinLowQ at k*3.141592, M = 40), the tables omTab/pTab, delta_t, m_k = delta_t - delta_k, lam' = 1947/2500,
# and the exact LDL^T of F - tG at t = 1/3.141593 and t = 1/3.141592 (printed as Lean text to cert_lean.txt).
# Usage: /usr/bin/python3 gen_cert.py   (standard library only; numpy is not needed)
import os
HERE = os.path.dirname(os.path.abspath(__file__))
# Generates the rational data of the level-2 odd-sector certificate (exact Fractions) and the LDL blocks as Lean text.
from fractions import Fraction as F
from math import factorial, floor, ceil
L0, L1 = F(6931471803, 10**10), F(6931471808, 10**10)
P0, P1 = F(3141592, 10**6), F(3141593, 10**6)
S2lo, S2hi = F(141421356, 10**8), F(141421357, 10**8)
M = 40
def cinLowQ(M, z):
    s = F(0)
    for m in range(M-1):
        s += (-1)**m * z**(2*m+2) / ((2*m+2)*factorial(2*m+2))
    return s - 2*z**(2*M)/(2*M*factorial(2*M))
def rdown(x, d): return F(floor(x*d), d)
def rup(x, d): return F(ceil(x*d), d)
c0 = rdown((F(-5381,1000) + 2*(1/S2hi)*(2 + F(1,10) + F(1,72) + F(1,416)))/2, 10**6)
base = L0/2 - L1**2/48 - L1**3/48
def Rlo(k): return base - (F(1,12) + L1/8)*L1**2/(P0**2*k*k) if k % 2 == 1 else base
cin = {k: rdown(cinLowQ(M, k*P0), 10**6) for k in range(1, 8)}
om = {k: rdown(cin[k] + Rlo(k), 10**6) for k in range(1, 7)}
omt = rdown(cin[7] + base - (F(1,12) + L1/8)*L1**2/(P0**2*49), 10**6)
def plo(k): return -S2hi*L1**2/(4*P0**2*k*k) if k % 2 == 1 else S2lo/(1 + 4*P1**2*k*k/L0**2)
pk = {k: rdown(plo(k), 10**7) for k in range(1, 7)}
pt = rdown(-S2hi*L1**2/(4*P0**2*49), 10**7)
dl = {k: c0 + om[k]/2 + pk[k] for k in range(1, 7)}
dt = c0 + omt/2 + pt
m = {k: dt - dl[k] for k in range(1, 7)}
lam = F(1947, 2500)
def gB(j, k):
    if (j + k) % 2 == 0: return F(0)
    if j % 2 == 1: return F(2*k, k*k - j*j)
    return F(2*j, j*j - k*k)
def ldl(t):
    n = 6
    A = [[(lam/m[j+1] - F(1,2) if j == k else 0) - t*gB(j+1,k+1) for k in range(n)] for j in range(n)]
    Lm = [[F(0)]*n for _ in range(n)]; D = [F(0)]*n
    for i in range(n):
        D[i] = A[i][i]; assert D[i] > 0
        for j in range(i+1, n): Lm[i][j] = A[i][j]/D[i]
        for j in range(i+1, n):
            for k in range(i+1, n): A[j][k] -= Lm[i][j]*Lm[i][k]*D[i]
    return Lm, D
def q(x): return f"({x.numerator}/{x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
out = []
out.append(f"-- c0 = {c0}, omt = {omt}, pt = {pt}, dt = {dt}, lam' = {lam}, c2 = 2(dt - lam') = {2*(dt-lam)} = {float(2*(dt-lam))}")
for k in range(1, 8): out.append(f"-- cin {k}: {cin[k]}")
for k in range(1, 7): out.append(f"-- k={k}: om {om[k]} pk {pk[k]} delta {dl[k]} m {m[k]}")
for name, t in (("t0", 1/P1), ("t1", 1/P0)):
    Lm, D = ldl(t)
    terms = []
    for i in range(6):
        lin = f"b{i+1}" + "".join(f" + {q(Lm[i][j])} * b{j+1}" for j in range(i+1, 6))
        terms.append(f"{q(D[i])} * ({lin}) ^ 2")
    out.append(f"-- LDL at {name}")
    out.append(" +\n      ".join(terms))
open(os.path.join(HERE, "cert_data.txt"), "w").write("\n".join(out))
print("\n".join(out[:16]))
print("c2", float(2*(dt-lam)))

# Lean snippet for the quadratic-form certificate
def Fexpr():
    return " + ".join(f"{q(lam/m[k] - F(1,2))} * b{k} ^ 2" for k in range(1, 7))
def Gexpr():
    terms = []
    for j in range(1, 7):
        for k in range(j+1, 7):
            g = gB(j, k)
            if g != 0: terms.append(f"2 * {q(g)} * b{j} * b{k}")
    return " + ".join(terms)
lines = []
lines.append("/-- `F(b) = Σ_k (λ'/m_k − ½) b_k²`, the diagonal part of the certificate form. -/")
lines.append("def certF (b1 b2 b3 b4 b5 b6 : ℝ) : ℝ :=\n  " + Fexpr())
lines.append("")
lines.append("/-- `G(b) = Σ_{j,k} B_jk b_j b_k`, the part of the Gram matrix carried by `1/π`. -/")
lines.append("def certG (b1 b2 b3 b4 b5 b6 : ℝ) : ℝ :=\n  " + Gexpr())
lines.append("")
for name, t in (("t0", 1/P1), ("t1", 1/P0)):
    Lm, D = ldl(t)
    terms = []
    for i in range(6):
        lin = f"b{i+1}" + "".join(f" + {q(Lm[i][j])} * b{j+1}" for j in range(i+1, 6) if Lm[i][j] != 0)
        terms.append(f"{q(D[i])} * ({lin}) ^ 2")
    lines.append(f"/-- The exact `LDLᵀ` of `F − t G` at `t = {t}`: a sum of squares with positive weights. -/")
    lines.append(f"lemma cert_ldl_{name} (b1 b2 b3 b4 b5 b6 : ℝ) :\n    certF b1 b2 b3 b4 b5 b6 - {q(t)} * certG b1 b2 b3 b4 b5 b6 =\n      " + " +\n      ".join(terms) + " := by\n  unfold certF certG; ring")
    lines.append("")
open(os.path.join(HERE, "cert_lean.txt"), "w").write("\n".join(lines))
print("\n".join(lines)[:3000])
