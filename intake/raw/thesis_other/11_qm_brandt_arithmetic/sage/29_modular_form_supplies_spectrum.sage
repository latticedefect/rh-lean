"""
29_modular_form_supplies_spectrum.sage
DEMONSTRATE (not assert) that the modular form supplies the spectrum & geometry.

Geometry: genus(X_0(167)) computed independently == cuspidal dimension == # holomorphic
          differentials == 14.
Spectrum: the CLASSICAL weight-2 cusp forms S_2(Gamma_0(167)) (Sage modular symbols, the
          GL_2 side) have Hecke T_q characteristic polynomials. Compare them to the cuspidal
          charpoly of the SAVED Brandt B_q(167) (the quaternionic side, from _out/raw_hecke).
          Equality at every q IS Jacquet-Langlands, verified on the actual numbers --
          i.e. the modular form's Hecke data IS the Brandt spectrum.
2026-06-29.
"""
import json, os

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
R = PolynomialRing(QQ, 'x'); x = R.gen()

# --- GEOMETRY: genus = cuspidal dim = # differentials ---
g = Gamma0(167).genus()
Mcusp = ModularSymbols(167, 2, sign=1).cuspidal_subspace()
dim_cusp = Mcusp.dimension()
print("=" * 78)
print("GEOMETRY: genus(X_0(167)) = %d ; dim S_2(Gamma_0(167)) (cusp forms = differentials) = %d ; equal: %s"
      % (g, dim_cusp, g == dim_cusp))
print("  (these 14 cusp forms ARE the holomorphic 1-forms on the modular curve = the geometry)")
print()

# --- SPECTRUM: classical Hecke charpoly == Brandt cuspidal charpoly (Jacquet-Langlands) ---
print("=" * 78)
print("SPECTRUM: classical modular Hecke charpoly  vs  saved Brandt cuspidal charpoly")
print("=" * 78)
print("  %3s | %-9s | %-9s | %s" % ("q", "classical", "Brandt", "EQUAL? (Jacquet-Langlands)"))
print("  " + "-" * 64)

allmatch = True
for q in [2, 3, 5, 7, 11, 13, 17, 19]:
    cp_classical = Mcusp.hecke_polynomial(q)          # degree-14, the GL_2 side
    c = json.load(open(os.path.join(RAW, "p167_q%d.json" % q)))
    cp_full = R(c['charpoly_coeffs'])                  # full deg-15 Brandt charpoly (low->high)
    cp_cusp, rem = cp_full.quo_rem(x - (q + 1))        # remove the Eisenstein eigenvalue q+1
    eis_ok = (rem == 0)                                # confirms q+1 is exactly an eigenvalue (Ward)
    match = (cp_classical == cp_cusp)
    allmatch = allmatch and match
    print("  %3d | deg %-5d | deg %-5d | %s   (Eisenstein q+1 exact: %s)"
          % (q, cp_classical.degree(), cp_cusp.degree(), "YES" if match else "** NO **", eis_ok))
    if not match:
        print("      classical:", cp_classical.factor())
        print("      Brandt   :", cp_cusp.factor())

print()
print("ALL q MATCH (modular form Hecke data == Brandt spectrum):", allmatch)
print()
# show the golden factor living in BOTH at q=2
cp_classical2 = Mcusp.hecke_polynomial(2)
golden = x**2 + x - 1
qd, rd = cp_classical2.quo_rem(golden)
print("At q=2: T^2+T-1 (orbit-a / golden pair) divides the CLASSICAL Hecke charpoly: %s" % (rd == 0))
print("  -> the golden arrow mode is a property of the modular form itself, not just the graph.")
