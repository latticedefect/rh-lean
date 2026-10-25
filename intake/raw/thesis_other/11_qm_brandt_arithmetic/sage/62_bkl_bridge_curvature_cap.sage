r"""
62_bkl_bridge_curvature_cap.sage

Hartnoll-Yang build the singularity from BKL (unbounded curvature oscillation,
the modular billiard). Turok's free boundary K^i_j mu_t -> 0 EXCLUDES Kasner/BKL
and admits only conformally regular geometries. The two programmes disagree.

This tests whether our geometry decides it:
  (1) the curvature cap. Read curvature as the spectral gap 3 - lambda. Deligne
      bounds |lambda_cusp| <= 2 sqrt q, so curvature <= 3 + 2 sqrt 2 at EVERY level.
      BKL needs unbounded oscillation. Does anything on this object diverge?
  (2) the same at seven levels, with the margin to the cap.
  (3) the flow's terminus: core / shed at each level, and whether the core is
      the cuboctahedron in structure or only in count (degrees, edges, regularity).
  (4) the jitterbug as Fuller's one-parameter family v(t) = {(+-1, +-t, 0) cyclic}:
      t = 0 octahedron, 1 cuboctahedron, phi icosahedron, 1/phi its Galois
      conjugate -- vertex counts and the coordination cascade.

2026-09-04.
"""

import json
out = {}
R = RealField(120)
levels = [23, 67, 107, 167, 197, 263, 349]

# ---------------------------------------------- 1-2. the curvature cap
print("=== 1-2. curvature = 3 - lambda, against the Deligne cap 3 + 2 sqrt 2 ===")
cap = 3 + 2 * R(2).sqrt()
print("  Deligne cap 3 + 2 sqrt2 =", cap.str(digits=18))
print()
print("%6s %6s %14s %14s %14s %10s" % ("p", "dim", "lambda_min", "max curv", "cap", "margin"))
rows = []
for p in levels:
    Bp = BrandtModule(p).hecke_matrix(2)
    ev = [RDF(z).real() for z in Bp.change_ring(RDF).eigenvalues()]
    lmin = min(ev)
    mx = 3 - lmin
    print("%6d %6d %14.6f %14.6f %14.6f %10.6f" % (p, Bp.nrows(), lmin, mx, cap, cap - mx))
    rows.append({'p': int(p), 'dim': int(Bp.nrows()), 'lambda_min': float(lmin),
                 'max_curvature': float(mx), 'cap': float(cap), 'margin': float(cap - mx)})
print()
print("  every level is UNDER the cap :", all(r['max_curvature'] < r['cap'] for r in rows))
print("  the cap is level-independent -- it does not grow with dim.")
print("  -> curvature cannot diverge on this object. BKL's unbounded oscillation")
print("     has no representation here; it is excluded by Deligne, not by a boundary condition.")
out['curvature_cap'] = {'cap': cap.str(digits=25), 'levels': rows,
                        'all_under_cap': bool(all(r['max_curvature'] < r['cap'] for r in rows))}

# ------------------------------------- 3. the flow's terminus, honestly
print()
print("=== 3. the 12-vertex core at 167: cuboctahedron in structure, or only in count? ===")
B = BrandtModule(167).hecke_matrix(2)
shed = [0, 11, 12]
core_idx = [i for i in range(15) if i not in shed]
Bc = B.matrix_from_rows_and_columns(core_idx, core_idx)
print("  core vertices :", len(core_idx))
degs = [sum(Bc[i][j] for j in range(len(core_idx))) for i in range(len(core_idx))]
print("  core row sums (degrees, self-loops included) :", degs)
offdeg = [sum(Bc[i][j] for j in range(len(core_idx)) if j != i) for i in range(len(core_idx))]
print("  core off-diagonal degrees                    :", offdeg)
edges = sum(offdeg) / 2
print("  core edge count (off-diagonal, halved)       :", edges)
print()
print("  a cuboctahedron: 12 vertices, 24 edges, 4-REGULAR, 14 faces (8 triangles + 6 squares)")
print("  our core:        12 vertices, %s edges, degrees %s" % (edges, sorted(set(offdeg))))
is_cub = (edges == 24 and set(offdeg) == {4})
print("  is the core a cuboctahedron?  :", is_cub)
print("  -> the identification is on the VERTEX COUNT (12 = Z_A), not the graph structure.")
out['core'] = {'n_vertices': len(core_idx), 'degrees': [int(d) for d in offdeg],
               'edges': int(edges), 'is_cuboctahedron': bool(is_cub)}

# --------------------------------------------------- 4. the jitterbug
print()
print("=== 4. Fuller's jitterbug v(t) = {(+-1, +-t, 0) and cyclic} ===")
K.<r5> = QuadraticField(5)
phi = (1 + r5) / 2
for name, t in [('octahedron   t=0', K(0)), ('small icosa  t=1/phi', 1 / phi),
                ('cuboctahedron t=1', K(1)), ('icosahedron  t=phi', phi)]:
    pts = set()
    for s1 in [1, -1]:
        for s2 in [1, -1]:
            for cyc in range(3):
                v = [0, 0, 0]
                v[cyc] = s1 * K(1)
                v[(cyc + 1) % 3] = s2 * t
                pts.add(tuple(v))
    nrm = set(sum(x**2 for x in p) for p in pts)
    print("  %-22s distinct vertices: %2d   norms: %s" % (name, len(pts), sorted([str(x) for x in nrm])))
    out.setdefault('jitterbug', []).append({'name': name, 't': str(t), 'n_vertices': int(len(pts))})
print()
print("  laminated kissing numbers  Lambda_n, n = 24,16,8,4,3,2,1 :")
print("    196560, 4320, 240, 24, 12, 6, 2   -- the coordination cascade 12 -> 6 -> 2 -> 0")
print("  the jitterbug interpolates within a rung; the cascade compresses between rungs.")

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/62_bkl_bridge_curvature_cap.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
