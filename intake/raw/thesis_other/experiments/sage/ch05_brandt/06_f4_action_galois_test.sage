# =============================================================================
# 06_f4_action_galois_test.sage
#   HONEST BOUNDARY on the "F4 matter" claim. The session goal asked whether the
#   matter sector is literally ONE F4 STRUCTURE on the prime tower. The forced
#   INVARIANT VALUES check out (receipt 05): det/3 = {-9,52} = {-h^v, dim} of F4,
#   chord = 48 = |Phi(F4)|, dim 26 = F4 min rep at both Dirac primes. But "F4
#   invariant *values* appear" is far weaker than "an F4 GROUP ACTS." This receipt
#   tests the strong claim and REFUTES it for the Hecke/Brandt spectrum.
#
# THE TEST (rigorous, via Chebotarev / Frobenius cycle types):
#   If the degree-26 weight-4 newform orbit were F4's minimal rep carrying a real
#   F4 action, the Galois group of its Hecke eigenvalue field would sit inside the
#   automorphisms preserving that F4 structure -- a subquotient of W(F4), of order
#   |W(F4)| = 1152 = 2^7 * 3^2, a {2,3}-GROUP (no element of order 5,7,11,13,23).
#   Then factoring the field's defining polynomial mod a prime l gives the
#   Frobenius cycle type; a degree-d irreducible factor = a d-cycle => d | (order
#   of a Galois element). So a {2,3}-group can NEVER produce an irreducible factor
#   of degree divisible by a prime >= 5. Observing such a factor RIGOROUSLY
#   refutes the F4 (W(F4)) Galois structure.
#
# CONTROLS validate the test: x^4-2 (Gal = D_4, order 8, a 2-group) must read
# {2,3}-smooth; x^5-x-1 (Gal = S_5, generic) must show a forbidden degree-5.
#
# RESULT: both Dirac-prime deg-26 orbits (167 AND 263) show factor degrees filling
# the FULL range [1..26] -- including 23, 25, 26 -- so their Galois group is the
# full S_26 (generic). The degree-23 Frobenius cycle alone forces 23 | |Gal|,
# impossible in W(F4). So the deg-26 orbit is a GENERIC degree-26 Galois orbit
# whose dimension merely COINCIDES with dim F4(26); there is NO F4 action on it.
#
# CONCLUSION (the honest boundary): the framework's F4 is real at TWO levels --
#   (1) forced invariant VALUES {9,26,48,52} from arithmetic (receipt 05), and
#   (2) the classical E8 -> F4 x G2 ROOT decomposition (Ch 8) --
# but NOT as an F4 representation acting on the Brandt/Hecke spectrum. The
# orbit-b -> "F4(26)" bridge lands on a 26-dim Hecke orbit of the right DIMENSION
# that is Galois-generic, not an F4 rep. Every "F4 matter" statement in Ch 7/8/13
# should read "F4 invariant-values + root-level F4, NOT a Hecke-spectrum F4 rep."
# Tier: [computation], rigorous refutation. view:f4-matter-is-invariant-level-not-hecke-rep
#
# (Physical reading, consistent with this: matter is a COLOR-IMBALANCE DEFECT
# (Ch 4 sec:4.6.3), and a defect's spectrum SHOULD be rough/generic, not a clean
# Lie-rep -- the smoothness lives in the photon/Eisenstein mode and the E8 roots,
# matter is the non-smooth defect that breaks it. The defect-trapping bound
# V > 1/sqrt(q)=1/sqrt(2) (Ramanujan/Deligne) is the theorem-grade matter mechanism.)
# =============================================================================
from sage.all import Newforms, GF, PolynomialRing, ZZ, prime_range

def smooth23(n):
    for q in (2,3):
        while n % q == 0: n //= q
    return n == 1

def scan(poly, label, npr=80):
    disc = ZZ(poly.discriminant()); seen = set(); forb = []; c = 0
    for l in prime_range(5, 4000):
        if c >= npr: break
        if disc % l == 0: continue
        c += 1
        Rl = PolynomialRing(GF(l), 'x')(poly)
        if Rl.degree() < poly.degree(): continue
        ds = [f.degree() for f, _ in Rl.factor()]; seen.update(ds)
        if not all(smooth23(d) for d in ds): forb.append((l, [d for d in ds if not smooth23(d)]))
    smooth = (len(forb) == 0)
    print(f"  {label:40s}: degrees={sorted(seen)}")
    print(f"  {'':40s}  W(F4)-consistent ({{2,3}}-smooth)? {smooth}"
          + ("" if smooth else f"  forbidden e.g. {forb[:3]}"))
    return smooth

x = PolynomialRing(ZZ, 'x').gen()
print("=" * 74)
print("  CONTROLS (validate the test):")
print("=" * 74)
assert scan(x**4 - 2, "x^4-2 (Gal=D_4, 2-group)") == True, "positive control must be smooth"
assert scan(x**5 - x - 1, "x^5-x-1 (Gal=S_5, generic)") == False, "negative control must be non-smooth"

print("\n" + "=" * 74)
print("  THE deg-26 weight-4 orbits at the Dirac primes (the F4(26) candidates):")
print("=" * 74)
for p in (167, 263):
    for nf in Newforms(p, 4, names='a'):
        K = nf.hecke_eigenvalue_field()
        if K.degree() == 26:
            smooth = scan(ZZ['x'](K.polynomial()), f"deg-26 wt-4 orbit @{p}")
            assert smooth == False, "deg-26 orbit found NOT generic -- re-examine!"
            break
print("=" * 74)
print("  REFUTED: both deg-26 Hecke orbits are Galois-generic (S_26), NOT W(F4).")
print("  F4 is real as forced invariant-VALUES + E8 root decomposition, NOT as a")
print("  representation acting on the Brandt/Hecke spectrum. Honest boundary recorded.")
print("=" * 74)
