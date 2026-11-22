# Quick test (scratch, not a receipt): Hecke frequencies at level 11 against the touch. The Brandt module of level 11 has
# two eigenvalues at each Hecke prime l != 11: the photon l + 1 and the cusp value a_l of 11a (y^2 + y = x^3 - x^2 - 10x - 20),
# a_l = -sum_x (4 f(x) + 1 | l) for odd l. Checks: photon = 2 sqrt(l) cosh(touch), touch = log(l)/2; cusp |a_l| <= 2 sqrt(l);
# the gap (l + 1) - |a_l| >= (sqrt(l) - 1)^2 = 2 sqrt(l)(cosh(touch) - 1) (HeckeTouch.cusp_gap_to_touch, touch_gap_pos).
import math
def leg(a, l):
    a %= l
    if a == 0: return 0
    return 1 if pow(a, (l - 1) // 2, l) == 1 else -1
def a11(l):
    return -sum(leg(4 * (x**3 - x*x - 10*x - 20) + 1, l) for x in range(l))
P = [l for l in range(3, 5000) if all(l % d for d in range(2, int(l**0.5) + 1)) and l != 11]
worst_ratio, worst_l, max_frac, max_l, max_photon_err = 1e9, 0, 0, 0, 0
for l in P:
    a = a11(l); s = math.sqrt(l); tau = math.log(l) / 2
    max_photon_err = max(max_photon_err, abs((l + 1) - 2 * s * math.cosh(tau)) / (l + 1))
    assert abs(a) <= 2 * s
    gap = (l + 1) - abs(a); need = 2 * s * (math.cosh(tau) - 1)
    r = gap / need
    if r < worst_ratio: worst_ratio, worst_l = r, l
    f = abs(a) / (2 * s)
    if f > max_frac: max_frac, max_l = f, l
print(f"{len(P)} primes 3..4999 (not 11): photon = 2 sqrt(l) cosh(touch) to relative {max_photon_err:.1e}")
print(f"cusp |a_l| <= 2 sqrt(l) at every prime; closest cusp to the circle |a_l|/(2 sqrt l) = {max_frac:.4f} at l = {max_l}")
print(f"gap to the touch / (sqrt(l) - 1)^2: least {worst_ratio:.4f} at l = {worst_l} (theorem: >= 1)")
for l in [3, 5, 7, 13, 101, 997, 4999 if 4999 in P else P[-1]]:
    a = a11(l); s = math.sqrt(l)
    print(f"  l = {l}: a_l = {a}, photon {l+1}, touch {math.log(l)/2:.4f}, cusp angle {math.acos(a/(2*s)):.4f} (real), gap {l+1-abs(a)} >= {(s-1)**2:.2f}")
