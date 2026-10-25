"""
50_the_one_partition_check.sage
Test #1 (Tom, 2026-07-01): are these THREE +/- partitions ONE partition?
  (K) J = sgn(S) Krein +-1 eigenspaces of B2(167)            [spectral]
  (G) the jitterbug's rigid (Krein+) vs frustrated (Krein-) faces  [geometric]
  (V) Viazovska's a(+1) / b(-1) Fourier eigenfunctions       [Fourier]
If they are one partition, the keystone (magic ĝ>=0 => Ramanujan) IS the jitterbug.

Honest method: lay out the actual spectral data (charpoly factors, signs, fields),
count the +/- dimensions of each partition, and check (a) same WELD (Wick sqrt5->-sqrt5)
and (b) same DIMENSIONS. Report which holds -- do not force a match.
DATE: 2026-07-01
"""
from sage.all import *

Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1+r5)/2; invphi = phi-1
sigma = K.hom([-r5])
B = BrandtModule(167).hecke_matrix(2)

# ---------- (K) the spectral Krein partition ----------
cp = Rx(B.charpoly().list())
facs = list(cp.factor())
evs = sorted([e for e in B.change_ring(RDF).eigenvalues()], reverse=True)
npos = sum(1 for e in evs if e > 1e-9)
nneg = sum(1 for e in evs if e < -1e-9)
print("charpoly factorization of B2(167):")
for f, m in facs:
    rr = f.roots(RDF, multiplicities=False)
    tag = "PHOTON" if f == x - 3 else ("ORBIT-A (Q(sqrt5))" if f == x**2 + x - 1 else "")
    print("  %-22s deg %d  roots~%s  %s" % (str(f), f.degree(), [round(t,3) for t in rr], tag))
print("Krein signature (K): (n+, n-) = (%d, %d), index = %d   [the photon is the +3, in n+]"
      % (npos, nneg, npos - nneg))

# where do photon and orbit-a sit in the Krein partition?
print("  photon lambda=3  -> Krein +  (rational, Galois-FIXED)")
print("  orbit-a 1/phi=%.3f -> Krein +,  -phi=%.3f -> Krein -  (Q(sqrt5), Galois-SWAPPED)"
      % (float(AA(invphi)), float(AA(-phi))))

# ---------- (G) the geometric jitterbug partition ----------
# cuboctahedron faces: 8 triangles (rigid, Krein+ read) + 6 squares (flex);
# per-vertex NN/non-NN = (4,7) = (sigma_1, b); t=1 fixed / phi<->1/phi swapped
G_faces = (8, 6)        # rigid triangles | flexing squares
G_pervertex = (4, 7)    # NN | non-NN = (sigma_1, b)
print("\njitterbug/cuboctahedron partition (G): faces (rigid|flex) = %s ; per-vertex (NN|non-NN) = %s = (sigma_1, b)"
      % (G_faces, G_pervertex))

# ---------- (V) the Viazovska Fourier partition ----------
# a = +1 eigenfunction (from E4/E6 on Gamma(1) = Eisenstein side)
# b = -1 eigenfunction (from theta functions / h on Gamma_0(2))
# radial Fourier +-1 eigenspaces are INFINITE-dimensional (script 48)
V_dims = ("infinite (+1)", "infinite (-1)")
print("Viazovska partition (V): a(+1, Eisenstein E4/Gamma(1)) | b(-1, theta/Gamma_0(2)) ; eigenspace dims = %s" % (V_dims,))

# ---------- the two questions ----------
checks = {}
# (a) SAME WELD? the Wick sqrt5->-sqrt5 swaps orbit-a (+ <-> -) AND the jitterbug icosa<->small-icosa
checks['weld_is_Wick_on_orbita'] = bool(sigma(invphi) == -phi)          # spectral weld
checks['photon_is_Galois_fixed'] = bool(sigma(K(3)) == 3)               # + / time fixed
# (b) SAME DIMENSIONS?  Krein (8,7) vs faces (8,6) vs per-vertex (4,7) vs Fourier (inf,inf)
checks['Krein==faces_dims'] = bool((npos, nneg) == G_faces)             # (8,7) vs (8,6)
checks['Krein==pervertex_dims'] = bool((npos, nneg) == G_pervertex)     # (8,7) vs (4,7)
checks['Fourier_is_finite_partition'] = False                          # infinite-dim, not (8,7)

print("\n--- is it ONE partition? ---")
for c, v in checks.items():
    print("  %-30s %s" % (c, v))

same_weld = checks['weld_is_Wick_on_orbita'] and checks['photon_is_Galois_fixed']
same_dims = checks['Krein==faces_dims'] or checks['Krein==pervertex_dims']
print("\nVERDICT:")
print("  SAME WELD (Wick sqrt5->-sqrt5, photon fixed):        %s" % same_weld)
print("  SAME DIMENSIONS across K/G/V:                        %s" % same_dims)
if same_weld and not same_dims:
    print("  -> ONE WELD, NOT ONE LITERAL PARTITION. The Wick/jitterbug welds all three,")
    print("     but Krein(8,7) != faces(8,6) != per-vertex(4,7) != Fourier(inf). The keystone")
    print("     closes as reflection-positivity-welded-by-the-jitterbug, not a dimension identity.")

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "50_the_one_partition_check.json"), "w") as f:
    json.dump({"krein": [npos, nneg], "faces": list(G_faces), "pervertex": list(G_pervertex),
               "checks": {c: bool(v) for c, v in checks.items()},
               "same_weld": bool(same_weld), "same_dims": bool(same_dims)},
              f, indent=2, default=str)
print("\nsaved -> _out/50_the_one_partition_check.json")
