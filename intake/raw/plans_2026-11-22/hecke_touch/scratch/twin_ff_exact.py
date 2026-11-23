# Quick test: the exact twin-prime counts over F_q[t] in degrees 2 and 3, and what their error terms are.
# Degree 2 (by hand): x^2 + bx + c is irreducible iff its discriminant d is a nonsquare; f + 1 has discriminant d - 4, so
#   N2(q, 2) = q #{d : chi(d) = chi(d - 4) = -1} = q (q - 2 + chi_{-4}(q)) / 4      (Jacobsthal: sum chi(d(d - 4)) = -1).
# Degree 3: a cubic is irreducible iff it has no root; shifting x removes x^2 (q != 3), so
#   N2(q, 3) = q sum_p #{s : s and s - 1 not in V_p},  V_p = {x^3 + p x}.
# The error term is compared with a_q(E) = q + 1 - #E(F_q) for the curves y^2 = x^3 + k (CM by Z[omega], j = 0).
from fractions import Fraction

def primes(a, b):
    return [n for n in range(a, b) if n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))]

def legendre(a, q):
    a %= q
    return 0 if a == 0 else (1 if pow(a, (q - 1) // 2, q) == 1 else -1)

def n2_deg2(q):
    return q * sum(1 for d in range(q) if legendre(d, q) == -1 and legendre(d - 4, q) == -1)

def n2_deg3(q):
    cubes = [x * x * x % q for x in range(q)]
    tot = 0
    for p in range(q):
        V = bytearray(q)
        for x in range(q):
            V[(cubes[x] + p * x) % q] = 1
        tot += sum(1 for s in range(q) if not V[s] and not V[(s - 1) % q])
    return q * tot

def a_q(k, q):                          # y^2 = x^3 + k
    return -sum(legendre(x * x * x + k, q) for x in range(q))

Q = primes(5, 400)
bad2 = [q for q in Q if n2_deg2(q) != q * (q - 2 + legendre(-1, q)) // 4]
print("degree 2: N2 = q(q - 2 + chi_-4(q))/4 fails at", bad2 or "no prime 5 <= q < 400")

N3 = {q: n2_deg3(q) for q in Q}
# Fit M(q) = (A q^4 + B q^3 + C q^2 + D q)/E on q = 2 mod 3 (no cube roots of unity, supersingular j = 0), then test the rest.
two = [q for q in Q if q % 3 == 2]
import itertools
def solve(rows):                       # Gaussian elimination over Q
    n = len(rows); M = [list(map(Fraction, r)) for r in rows]
    for i in range(n):
        piv = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[piv] = M[piv], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return [M[i][-1] for i in range(n)]
coef = solve([[q ** 4, q ** 3, q ** 2, q, N3[q]] for q in two[:4]])
M = lambda q: sum(c * q ** e for c, e in zip(coef, (4, 3, 2, 1)))
print("degree 3 main term fitted on q = 5, 11, 17, 23: N2 =", " + ".join(f"({c}) q^{e}" for c, e in zip(coef, (4, 3, 2, 1))))
print("  q = 2 mod 3 exact for all q < 400:", all(N3[q] == M(q) for q in two))
print("  q = 1 mod 3: residual R(q) = N2 - M(q), and R/q against a_q of y^2 = x^3 + k")
ks = [1, -1, 2, -2, 16, -432, 3, -3]
rows = []
for q in [q for q in Q if q % 3 == 1][:14]:
    R = N3[q] - M(q)
    rows.append((q, R, [a_q(k, q) for k in ks]))
    print(f"  q={q:3d}  R={str(R):>8}  R/q={str(R / q):>7}  " + "  ".join(f"a({k})={a_q(k, q):4d}" for k in ks))
for i, k in enumerate(ks):
    rat = {r[1] / r[0] / r[2][i] for r in rows if r[2][i] != 0}
    print(f"  R/(q a_q) for y^2 = x^3 + {k}: {sorted(rat)[:6]}{' ... (one value: proportional)' if len(rat) == 1 else ''}")

# The closed form read off the table: with a_q = a_q(y^2 = x^3 + 16) (conductor 27, the Fermat cubic, CM by Z[omega]) and
# c(q) = a_q^2 - 2q = alpha^2 + conj(alpha)^2 for q = 1 mod 3 (split), c(q) = 0 for q = 2 mod 3 (inert, supersingular):
#   N2(q, 3) = q (q^2 - q - 2 + c(q)) / 9.
def c_q(q):
    return a_q(16, q) ** 2 - 2 * q if q % 3 == 1 else 0
bad3 = [q for q in Q if 9 * N3[q] != q * (q * q - q - 2 + c_q(q))]
print("degree 3: N2 = q(q^2 - q - 2 + c(q))/9 fails at", bad3 or "no prime 5 <= q < 400")
print("  |c(q)| <= 2q (Weil) at every q:", all(abs(c_q(q)) <= 2 * q for q in Q))
