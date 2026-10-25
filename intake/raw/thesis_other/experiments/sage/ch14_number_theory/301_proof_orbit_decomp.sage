"""
301_proof_orbit_decomp.sage

CLEAN test of the orbit-a × orbit-b Hecke decomposition of B(167).

The framework's claim (proof.md, memory [capstone-genuine-test-passes]):

  charpoly(T_2 on B(167)) = (T - 3) . pi_a(T) . Q_b(T)

where
  T - 3   : photon eigenform, eigenvalue q+1 = 3
  pi_a(T) : orbit-a, a quadratic in the golden ratio (the "golden orbit")
  Q_b(T)  : orbit-b, degree-12 polynomial (the cuspidal "matter" sector)

Tests:
  T1. Quadratic factor: (T**2 +/- T - 1) divides Q(T) cleanly.
      Identifies whether orbit-a is {phi, -1/phi}  (poly T**2 - T - 1)
                              or {1/phi, -phi}    (poly T**2 + T - 1).
  T2. Q_b(T) has degree 12.
  T3. Q_b(T) is irreducible over Z (orbit-b is one Galois orbit).
  T4. Newforms(167, 2) returns 2 Galois orbits.
  T5. Hecke field degrees = {2, 12}.
  T6. Degree-2 form's Hecke field is Q(sqrt(5)).
  T7. Degree-2 form's a_2 has the same minpoly as our orbit-a factor.
  T8. Degree-12 form's a_2 has minpoly = our Q_b(T).
  T9. Ramanujan: all complex embeddings of a_2(orbit-b) have |.| <= 2 sqrt(2).

Self-contained.  No load(...) of prior scripts.
"""

import time

print("=" * 72)
print("CLEAN ORBIT-A x ORBIT-B DECOMPOSITION TEST")
print("=" * 72)

t_start = time.time()

tests = []

def record(name, condition, detail=""):
    status = "PASS" if condition else "FAIL"
    line = f"  [{status}] {name}"
    if detail:
        line += f"  -- {detail}"
    print(line)
    tests.append((name, bool(condition)))

# --- Build B(167), extract Q(T) ----------------------------------------

print()
print("Building B(167) and extracting charpoly(T_2) / (T - 3)...")
B = BrandtModule(167)
d = B.dimension()
T_2 = B.hecke_matrix(2)
cp = T_2.charpoly()
T_var = cp.parent().gen()
Q, rem = cp.quo_rem(T_var - 3)
assert rem == 0, "charpoly does not have (T - 3) factor; something is wrong"
print(f"  dim = {d},  deg Q = {Q.degree()}")
print(f"  Q(T) = {Q}")

# --- T1. Identify orbit-a factor ---------------------------------------

print()
print("T1.  Orbit-a is a golden quadratic factor of Q(T)")
poly_minus = T_var**2 - T_var - 1   # roots phi, -1/phi
poly_plus  = T_var**2 + T_var - 1   # roots 1/phi, -phi
_, rem_minus = Q.quo_rem(poly_minus)
_, rem_plus  = Q.quo_rem(poly_plus)
print(f"      remainder Q mod (T**2 - T - 1) = {rem_minus}")
print(f"      remainder Q mod (T**2 + T - 1) = {rem_plus}")

orbit_a_poly = None
if rem_minus == 0:
    orbit_a_poly = poly_minus
    a_label = "T**2 - T - 1  (roots phi, -1/phi)"
elif rem_plus == 0:
    orbit_a_poly = poly_plus
    a_label = "T**2 + T - 1  (roots 1/phi, -phi)"

record("a golden quadratic divides Q(T)", orbit_a_poly is not None,
       a_label if orbit_a_poly is not None else "neither (T**2 +/- T - 1) divides")

# --- T2. Q_b has degree 12 ---------------------------------------------

print()
print("T2.  Q_b(T) = Q(T) / orbit-a quadratic")
Q_b = Q.quo_rem(orbit_a_poly)[0] if orbit_a_poly is not None else None
if Q_b is not None:
    print(f"      Q_b(T) = {Q_b}")
    record("deg Q_b = 12", Q_b.degree() == 12, f"got {Q_b.degree()}")
else:
    record("deg Q_b = 12", False, "orbit-a not found")

# --- T3. Q_b irreducibility -------------------------------------------

print()
print("T3.  Q_b(T) irreducibility over Z")
if Q_b is not None:
    Q_b_ZZ = ZZ['T'](Q_b)
    is_irr = Q_b_ZZ.is_irreducible()
    record("Q_b(T) irreducible over Z", is_irr)
    if is_irr:
        # factor structure mod small primes for color
        for p in [2, 3, 5, 7, 11]:
            try:
                F = Q_b_ZZ.change_ring(GF(p))
                F_fac = F.factor()
                degrees = sorted([f.degree() for f, _ in F_fac])
                print(f"      Q_b mod {p}: degrees {degrees}")
            except Exception as e:
                print(f"      (mod {p} factor failed: {e})")
else:
    record("Q_b(T) irreducible over Z", False, "Q_b not computed")

# --- T4. Newforms Galois orbits ---------------------------------------

print()
print("T4.  Newforms(167, 2) Galois orbits")
print("      (computing newforms... may take a moment)")
t1 = time.time()
N_forms = Newforms(167, 2, names='a')
print(f"      computed in {time.time() - t1:.2f}s")
n_orbits = len(N_forms)
record("Newforms(167, 2) has 2 Galois orbits", n_orbits == 2,
       f"got {n_orbits}")

# --- T5. Hecke field degrees ------------------------------------------

print()
print("T5.  Hecke field degrees = {2, 12}")
degrees = []
form_by_degree = {}
for f in N_forms:
    K = f.hecke_eigenvalue_field()
    degrees.append(K.degree())
    form_by_degree[K.degree()] = f
degrees_sorted = sorted(degrees)
record("degrees match {2, 12}", degrees_sorted == [2, 12],
       f"got {degrees}")

# --- T6. Degree-2 field is Q(sqrt(5)) ---------------------------------

print()
print("T6.  Degree-2 Hecke field is Q(sqrt(5))")
form_a = form_by_degree.get(2)
form_b = form_by_degree.get(12)
if form_a is not None:
    K_a = form_a.hecke_eigenvalue_field()
    disc_a = K_a.discriminant()
    print(f"      degree-2 field discriminant = {disc_a}")
    record("degree-2 Hecke field has discriminant 5", disc_a == 5)
else:
    record("degree-2 Hecke field has discriminant 5", False, "no degree-2 form")

# --- T7. Degree-2 a_2 minpoly = orbit-a quadratic ---------------------

print()
print("T7.  Degree-2 form's a_2 minpoly matches orbit-a quadratic")
if form_a is not None and orbit_a_poly is not None:
    a_2_a = form_a[2]
    a_2_minpoly = a_2_a.minpoly()
    # convert to the same polynomial ring
    R = orbit_a_poly.parent()
    a_2_mp_in_R = R(a_2_minpoly.list())
    print(f"      a_2(orbit-a) = {a_2_a}")
    print(f"      minpoly = {a_2_minpoly}")
    print(f"      orbit-a quadratic = {orbit_a_poly}")
    record("a_2(orbit-a) minpoly equals orbit-a quadratic from charpoly",
           a_2_mp_in_R == orbit_a_poly)
else:
    record("a_2(orbit-a) minpoly equals orbit-a quadratic from charpoly", False)

# --- T8. Degree-12 a_2 minpoly = Q_b -----------------------------------

print()
print("T8.  Degree-12 form's a_2 minpoly equals Q_b(T)")
if form_b is not None and Q_b is not None:
    a_2_b = form_b[2]
    a_2_b_minpoly = a_2_b.minpoly()
    R = Q_b.parent()
    a_2_b_mp_in_R = R(a_2_b_minpoly.list())
    print(f"      a_2(orbit-b) = {a_2_b}")
    # Allow Q_b and a_2(orbit-b) min poly to match up to a unit / sign
    # (minpoly is monic, Q_b is monic by construction)
    matches = (a_2_b_mp_in_R == Q_b)
    record("a_2(orbit-b) minpoly equals Q_b(T)", matches,
           "(both should be monic degree-12 polynomials)")
else:
    record("a_2(orbit-b) minpoly equals Q_b(T)", False)

# --- T9. Ramanujan bound on orbit-b a_2 --------------------------------

print()
print("T9.  Ramanujan: orbit-b a_2 embeddings satisfy |a_2| <= 2 sqrt(2)")
if form_b is not None:
    a_2_b = form_b[2]
    embeddings = a_2_b.complex_embeddings()
    abs_vals = [abs(complex(e)) for e in embeddings]
    max_abs = max(abs_vals)
    bound = 2.0 * float(2) ** 0.5
    print(f"      embeddings: {[f'{v:.4f}' for v in sorted(abs_vals)]}")
    record(f"max |a_2(orbit-b) embedding| <= 2 sqrt(2) = {bound:.4f}",
           max_abs <= bound + 1e-9,
           f"max = {max_abs:.4f}")
else:
    record("Ramanujan bound on orbit-b a_2", False, "no degree-12 form")

# --- Summary -----------------------------------------------------------

print()
print("=" * 72)
n_pass = sum(1 for _, ok in tests if ok)
n_fail = sum(1 for _, ok in tests if not ok)
print(f"SUMMARY:  {n_pass} PASS,  {n_fail} FAIL,  {len(tests)} total")
print(f"elapsed:  {time.time() - t_start:.2f}s")
print("=" * 72)

if n_fail:
    print()
    print("FAILED:")
    for name, ok in tests:
        if not ok:
            print(f"  - {name}")
