# Quick test: von Koch's lcm criterion over a function field. Run: sage ff_von_koch.sage
# For a curve C over F_q, L_n = lcm of all effective divisors of degree <= n = sum over places v of floor(n/deg v) v, so
# deg L_n = sum_{m<=n} N_m with N_m = #C(F_{q^m}) = q^m + 1 - sum_i alpha_i^m (Frobenius eigenvalues, Fr*Ver = q in pairs).
# (a) F_q[t] (the affine line, genus 0, finite places): deg lcm(all monic polys of degree <= n) = q + ... + q^n exactly.
# (b) a genus-2 curve: the error deg L_n - sum_{m<=n}(q^m + 1) is -sum_{m<=n} sum_i alpha_i^m, each rung m the exponent
#     pair a^m + b^m (ab = q); Weil |a| = sqrt q bounds it by 2g sum q^{m/2} = O(sqrt(q^n)).

# (a) exact identity, by the irreducible count and by brute force for small cases
def pi_q(q, d):
    return sum(moebius(e) * q^(d // e) for e in divisors(d)) // d
for q in [2, 3, 4, 5, 7]:
    ok = all(sum(d * pi_q(q, d) * (n // d) for d in range(1, n + 1)) == sum(q^m for m in range(1, n + 1))
             for n in range(1, 31))
    print(f"(a) q = {q}: deg lcm(monic polys of degree <= n) == q + ... + q^n for n <= 30: {ok}")
for q, nmax in [(2, 7), (3, 4)]:
    R = PolynomialRing(GF(q), 't')
    for n in range(1, nmax + 1):
        polys = [p for d in range(1, n + 1) for p in R.polynomials(of_degree=d) if p.is_monic()]
        L = lcm(polys)
        assert L.degree() == sum(q^m for m in range(1, n + 1))
    print(f"(a) brute force q = {q}, n <= {nmax}: lcm degree == q + ... + q^n")

# (b) genus 2 over F_3: y^2 = x^5 + 2x + 1 (squarefree)
q = 3
P.<x> = GF(q)[]
f = x^5 + 2*x + 1
assert f.is_squarefree()
C = HyperellipticCurve(f)
g = C.genus()
N = C.count_points(14)                       # N_m = #C(F_{q^m}), m = 1..14 (projective, one point at infinity)
Lpoly = C.frobenius_polynomial()             # prod (T - alpha_i)
alphas = Lpoly.change_ring(QQbar).roots(multiplicities=False)
print(f"(b) curve y^2 = {f} over F_{q}, genus {g}; |alpha_i| / sqrt q =", [round(float(abs(a) / sqrt(q)), 12) for a in alphas])
pairs = []
for a in alphas:
    if all(abs(a - b) > 1e-9 for b in pairs) and all(abs(a * b - q) > 1e-9 for b in pairs):
        pairs.append(a)
print("    Frobenius pairs (a, q/a):", len(pairs), " a*b = q for each:", all(abs(a * (q / a) - q) < 1e-9 for a in pairs))
for n in [2, 4, 6, 8, 10, 12, 14]:
    degL = sum(N[:n])
    err = degL - sum(q^m + 1 for m in range(1, n + 1))
    ladder = -sum(sum(a^m + (q / a)^m for a in pairs) for m in range(1, n + 1))
    weil = 2 * g * sum(q^(m / 2) for m in range(1, n + 1))
    print(f"    n = {n:2d}: deg L_n = {degL}, error = {err}, minus the ladder sum over rungs = {float(ladder.real()):.6f},"
          f" |error| / sqrt(q^n) = {float(abs(err) / sqrt(q^n)):.4f}, Weil bound / sqrt(q^n) = {float(weil / sqrt(q^n)):.4f}")
