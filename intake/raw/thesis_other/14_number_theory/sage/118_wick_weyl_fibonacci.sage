"""
118_wick_weyl_fibonacci.sage
The Wick rotation on the Weyl curvature and the Fibonacci interference.

phi = e^{i*pi/5} + e^{-i*pi/5} = 2*cos(pi/5)
psi = e^{i*4*pi/5} + e^{-i*4*pi/5} = 2*cos(4*pi/5) = -2*cos(pi/5) = -phi

Wick rotation: phi -> psi (Galois conjugation sqrt(5) -> -sqrt(5))

Fibonacci: F_n = (phi^n - psi^n) / sqrt(5)
         = the interference between original and Wick-rotated golden phases

The Weyl curvature W(q) = q^2 - 3q + 1 = T^2 + T - 1 at T = q-2
is the orbit-a polynomial = the golden recursion on the Hecke ladder.

Test:
1. The Fibonacci interference pattern at each shell
2. The Wick rotation psi = -1/phi on the Weyl curvature
3. The 691-lock as Fibonacci at n = H(167) = 15
4. The phase accumulation through the cascade

OUTPUT: data only.
"""

from sage.all import *
import numpy as np
import mpmath
mpmath.mp.dps = 25

phi = (1 + np.sqrt(5)) / 2
psi = (1 - np.sqrt(5)) / 2  # = -1/phi
sqrt5 = np.sqrt(5)

print("=" * 72)
print(" WICK ROTATION ON THE WEYL: phi -> psi, FIBONACCI INTERFERENCE")
print("=" * 72)

# §1: phi and psi as phases
print("\n§1 phi AND psi AS PHASE ANGLES")
print("-" * 60)

print(f"  phi = 2*cos(pi/5) = {phi:.10f}")
print(f"  psi = 2*cos(4*pi/5) = {psi:.10f}")
print(f"  phi + psi = {phi + psi:.10f} (= 1)")
print(f"  phi * psi = {phi * psi:.10f} (= -1)")
print(f"  phi - psi = {phi - psi:.10f} (= sqrt(5) = {sqrt5:.10f})")
print()
print(f"  phi = e^(i*pi/5) + e^(-i*pi/5)")
print(f"  psi = e^(i*4*pi/5) + e^(-i*4*pi/5) = -(e^(i*pi/5) + e^(-i*pi/5)) = -phi")
print(f"  Wait: psi = (1-sqrt(5))/2 = {psi:.6f}, -phi = {-phi:.6f}")
print(f"  psi != -phi. psi = -1/phi = {-1/phi:.6f}")
print(f"  2*cos(4*pi/5) = {2*np.cos(4*np.pi/5):.6f}")
print(f"  Correct: psi = -1/phi = 2*cos(4*pi/5)? {abs(psi - 2*np.cos(4*np.pi/5)) < 1e-10}")
print(f"  No: 2*cos(4*pi/5) = {2*np.cos(4*np.pi/5):.6f} but psi = {psi:.6f}")
print(f"  Actually 2*cos(4*pi/5) = -phi = {-phi:.6f}")
print(f"  And psi = -1/phi = {-1/phi:.6f}")
print(f"  These are DIFFERENT: -phi = {-phi:.6f}, -1/phi = {-1/phi:.6f}")
print()
print(f"  The Galois conjugation sqrt(5) -> -sqrt(5):")
print(f"    phi = (1+sqrt(5))/2 -> (1-sqrt(5))/2 = psi = -1/phi")
print(f"  The Wick rotation on the Weyl IS the Galois conjugation.")

# §2: Fibonacci as the interference
print("\n\n§2 FIBONACCI = INTERFERENCE BETWEEN phi AND psi")
print("-" * 60)

print(f"  F_n = (phi^n - psi^n) / sqrt(5)")
print(f"  L_n = phi^n + psi^n (Lucas numbers)")
print()
print(f"  {'n':>4s} {'phi^n':>12s} {'psi^n':>12s} {'F_n':>8s} {'L_n':>8s} {'F_n (Binet)':>12s}")
print("  " + "-" * 60)

for n in range(1, 21):
    phin = phi**n
    psin = psi**n
    Fn = int(round((phin - psin) / sqrt5))
    Ln = int(round(phin + psin))
    Fn_binet = (phin - psin) / sqrt5
    print(f"  {n:>4d} {phin:>12.4f} {psin:>12.4f} {Fn:>8d} {Ln:>8d} {Fn_binet:>12.4f}")

# §3: The Weyl curvature through Fibonacci/Lucas
print("\n\n§3 THE WEYL CURVATURE W(q) = q^2 - 3q + 1 THROUGH FIBONACCI")
print("-" * 60)

# W(q) = q^2 - 3q + 1 = T^2 + T - 1 at T = q - 2
# The orbit-a polynomial T^2 + T - 1 evaluated at integer T:
# T = 0: -1, T = 1: 1, T = 2: 5, T = 3: 11, T = 4: 19, T = 5: 29

# These are NOT Fibonacci or Lucas directly. But:
# T^2 + T - 1 at T = F_n gives...
# Or: the orbit-a polynomial generates a recursion a_{n+1} = a_n + a_{n-1} - 1?

# Actually, the VALUES {-1, 1, 5, 11, 19, 29, 41, 55, 71, 89, ...} at T = 0,1,2,...
# Differences: 2, 4, 6, 8, 10, 12, 14, 16, 18
# Second differences: 2, 2, 2, 2, 2, 2, 2, 2
# So W(q) is a QUADRATIC with constant second difference 2.

# But at the FIBONACCI indices T = F_n:
print(f"  W(q) at T = q-2 for consecutive integers:")
print(f"  {'T':>4s} {'W = T^2+T-1':>12s} {'framework':>12s}")
print("  " + "-" * 32)
for T in range(0, 10):
    W = T*T + T - 1
    fw = {0: "-1 (unit)", 1: "1 (unit)", 2: "5 (S)", 3: "11 (beta_0)",
          4: "19 (H(43))", 5: "29 (m_8, H(349))", 6: "41 (sig4^2+S^2)",
          7: "55 (Fib 10)", 8: "71", 9: "89 (F_11)"}.get(T, "")
    print(f"  {T:>4d} {W:>12d} {fw:>12s}")

# §4: The key: Fibonacci numbers IN the Weyl sequence
print("\n\n§4 FIBONACCI NUMBERS IN THE WEYL SEQUENCE")
print("-" * 60)

# W(T) = T^2 + T - 1. When is W(T) a Fibonacci number?
fibs = set()
a, b = 1, 1
for _ in range(30):
    fibs.add(a)
    a, b = b, a + b

print(f"  T values where W(T) = T^2 + T - 1 is Fibonacci:")
for T in range(0, 50):
    W = T*T + T - 1
    if W in fibs and W > 0:
        # Which Fibonacci number?
        a, b, idx = 1, 1, 1
        while a < W:
            a, b, idx = b, a+b, idx+1
        print(f"    T = {T}: W = {W} = F_{idx}")

# §5: The 691-lock through the Weyl-Ricci at H = 15
print("\n\n§5 THE 691-LOCK THROUGH THE WEYL-RICCI ROTATION")
print("-" * 60)

# 15 shells, each contributing pi/3 = 60 deg of phase
# Total: 15 * pi/3 = 5*pi = pi mod 2*pi

# The Fibonacci connection:
# F_15 = 610
# L_15 = 1364
# phi^15 = F_15 * sqrt(5)/2 + L_15/2 ... no
# phi^15 = (F_15 * sqrt(5) + L_15) / 2 ...

phi15 = phi**15
F15 = int(round((phi**15 - psi**15) / sqrt5))
L15 = int(round(phi**15 + psi**15))

print(f"  phi^15 = {phi15:.4f}")
print(f"  F_15 = {F15}")
print(f"  L_15 = {L15}")
print(f"  F_15 mod 691 = {F15 % 691}")
print(f"  L_15 mod 691 = {L15 % 691}")
print(f"  F_15 * 691 = {F15 * 691}")
print(f"  65520 / 691 = {65520 / 691:.4f}")
print(f"  65520 = {65520} = 2^4 * 3^2 * 5 * 7 * 13 = {2**4 * 3**2 * 5 * 7 * 13}")
print()

# The Bernoulli connection
# B_12 = -691/2730
# 65520 = 24 * 2730 = 24 * B_12_denom
print(f"  B_12 denominator: 2730")
print(f"  65520 / 2730 = {65520 / 2730} = 24 = dim Leech")
print(f"  65520 = 24 * 2730 = dim(Leech) * B_12_denom")
print(f"  691/65520 = 691 / (24 * 2730) = B_12_num / (24 * B_12_denom)")
print(f"  = -B_12 / 24 = {-(-691/2730) / 24:.10f}")
print(f"  691/65520 = {691/65520:.10f}")
print(f"  Match: {abs(691/65520 - 691/(24*2730)) < 1e-15}")

# §6: The phase e^{i*n*pi/5} at each shell
print("\n\n§6 THE PHASE e^(i*n*pi/5) AT EACH OF THE 15 SHELLS")
print("-" * 60)

print(f"  {'shell':>6s} {'n*pi/5 (deg)':>14s} {'cos':>10s} {'sin':>10s} {'|e^in|':>8s}")
print("  " + "-" * 52)

total_cos = 0
total_sin = 0
for n in range(1, 16):
    angle = n * np.pi / 5
    c = np.cos(angle)
    s = np.sin(angle)
    total_cos += c
    total_sin += s
    print(f"  {n:>6d} {np.degrees(angle):>14.1f} {c:>10.6f} {s:>10.6f} {1.0:>8.4f}")

print(f"\n  Sum of cos: {total_cos:.6f}")
print(f"  Sum of sin: {total_sin:.6f}")
print(f"  Sum vector angle: {np.degrees(np.arctan2(total_sin, total_cos)):.2f} deg")
print(f"  Sum vector magnitude: {np.sqrt(total_cos**2 + total_sin**2):.6f}")

# The same but for hexagonal phases (n * pi/3)
print(f"\n  Hexagonal phases e^(i*n*pi/3) for n = 1..15:")
total_cos_hex = 0
total_sin_hex = 0
for n in range(1, 16):
    angle = n * np.pi / 3
    total_cos_hex += np.cos(angle)
    total_sin_hex += np.sin(angle)

print(f"  Sum of cos (hex): {total_cos_hex:.6f}")
print(f"  Sum of sin (hex): {total_sin_hex:.6f}")
print(f"  Hex sum angle: {np.degrees(np.arctan2(total_sin_hex, total_cos_hex)):.2f} deg")

# §7: The frustration as Fibonacci mod structure
print("\n\n§7 FIBONACCI mod 691 AND THE IRREGULARITY")
print("-" * 60)

# 691 is the first irregular prime. F_n mod 691:
a, b = 1, 1
print(f"  First n where F_n = 0 mod 691:")
for n in range(1, 1500):
    if a % 691 == 0:
        print(f"    n = {n}: F_{n} mod 691 = 0")
        if n > 100:
            break
    a, b = b, (a + b) % 691

# Pisano period for 691
a, b = 1, 1
for n in range(1, 2000):
    a, b = b, (a + b) % 691
    if a == 1 and b == 1:
        print(f"\n  Pisano period pi(691) = {n}")
        print(f"  {n} / 691 = {float(n)/691:.4f}")
        print(f"  {n} / 15 = {float(n)/15:.4f}")
        print(f"  {n} / 30 = {float(n)/30:.4f}")
        break
