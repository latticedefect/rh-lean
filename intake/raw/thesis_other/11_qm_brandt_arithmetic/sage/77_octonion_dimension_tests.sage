r"""
77_octonion_dimension_tests.sage

Testing whether the octonionic readings at level 167 are structure or coincidence.

  1. dim S_4(Gamma_0(167)) = 41 splits into Galois orbits 15 + 26.
     26 = dim J_3(O)_0 (traceless Albert algebra), 15 = H(167) = dim Brandt module.
     Is the split into exactly TWO orbits generic? Is the smaller orbit always H(p)?
     Scan prime levels and report.
  2. genus X_0(167) = 14 = dim G_2 = tr T_7. How often does genus 14 occur, and how
     often does tr T_7 equal the genus?
  3. base rates: over the scanned primes, how many have a weight-4 orbit of
     dimension exactly 26, and how many have dim S_4 = H(p) + 26?

2026-09-04.
"""

import json
out = {}
print("=== weight-4 cusp spaces at prime level, Galois orbit degrees ===")
print("%6s %8s %10s %8s %-28s %s" % ("p", "H(p)", "dim S_4", "genus", "orbit degrees", "S_4 = H + 26 ?"))
rows = []
for p in [23, 67, 89, 101, 107, 127, 139, 151, 163, 167, 173, 181, 191, 197, 199, 211, 223, 263, 349]:
    try:
        H = BrandtModule(p).dimension()
        S4 = CuspForms(Gamma0(p), 4).dimension()
        g = Gamma0(p).genus()
        degs = sorted(f.hecke_eigenvalue_field().degree() for f in Newforms(Gamma0(p), 4, names='b'))
        hit = (H + 26 == S4) and (26 in degs)
        print("%6d %8d %10d %8d %-28s %s" % (p, H, S4, g, degs, "YES" if hit else ""))
        rows.append({'p': int(p), 'H': int(H), 'dimS4': int(S4), 'genus': int(g),
                     'orbit_degrees': [int(d) for d in degs],
                     'two_orbits': bool(len(degs) == 2),
                     'has_26': bool(26 in degs),
                     'S4_eq_H_plus_26': bool(hit)})
    except Exception as ex:
        print("%6d  (skipped: %s)" % (p, type(ex).__name__))
out['scan'] = rows

n = len(rows)
print()
print("=== base rates over %d prime levels ===" % n)
print("  exactly two Galois orbits at weight 4 :", sum(r['two_orbits'] for r in rows), "/", n)
print("  some orbit of degree exactly 26       :", sum(r['has_26'] for r in rows), "/", n)
print("  dim S_4 = H(p) + 26                   :", sum(r['S4_eq_H_plus_26'] for r in rows), "/", n)
print("  smaller orbit equals H(p)             :",
      sum(1 for r in rows if r['orbit_degrees'] and min(r['orbit_degrees']) == r['H']), "/", n)

print()
print("=== genus 14 = dim G_2, and tr T_7 ===")
print("%6s %8s %10s %10s" % ("p", "genus", "tr T_7", "equal"))
g14 = []
for r in rows:
    p = r['p']
    t7 = BrandtModule(p).hecke_matrix(7).trace()
    eq = (t7 == r['genus'])
    if r['genus'] == 14 or eq:
        print("%6d %8d %10d %10s" % (p, r['genus'], t7, eq))
    g14.append({'p': int(p), 'genus': int(r['genus']), 'tr_T7': int(t7), 'equal': bool(eq)})
print("  primes scanned with genus 14 :", [r['p'] for r in rows if r['genus'] == 14])
print("  primes with tr T_7 == genus  :", [d['p'] for d in g14 if d['equal']], "/", n)
out['genus'] = g14

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/77_octonion_dimension_tests.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
