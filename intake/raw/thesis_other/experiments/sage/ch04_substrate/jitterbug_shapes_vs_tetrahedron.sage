# =============================================================================
# jitterbug_shapes_vs_tetrahedron.sage
#   Resolves a geometry conflict in Chapter 4: the thesis treats "the tetrahedron"
#   both as a stage of the Fuller jitterbug (sec 4.3.3: "contract -> octahedron and
#   onward to the tetrahedron") AND as the matter unit (sec 4.2/12.2: "a quark is
#   one tetrahedron"). This computation shows those are TWO DIFFERENT OBJECTS.
#
# Fuller jitterbug v(t) = {(+-1, +-t, 0) and cyclic permutations}: a one-parameter
# family. Computed shapes:
#     t=0      : 6 vertices  -> OCTAHEDRON   (NN=4, edge^2=2)
#     t=1/phi  : 12 vertices -> ICOSAHEDRON  (NN=5)
#     t=1      : 12 vertices -> CUBOCTAHEDRON(NN=4, edge^2=2)  [flat spacetime]
#     t=phi    : 12 vertices -> ICOSAHEDRON  (NN=5)
# The family ALWAYS has 12 vertices (6 at t=0). A regular tetrahedron has 4 vertices,
# so it is NEVER a v(t) configuration. The jitterbug collapse is octahedron -> 2D ->
# 1D -> point (sec 4.3.2, BKL), NOT "-> tetrahedron".
#
# The TETRAHEDRAL MATTER UNIT (sec 4.2) is a separate object: three E8 roots with
# pairwise inner product +1 (norm 2) together with the origin form a regular
# tetrahedron (edge^2 = 2). That is the matter brick (quark=1, pion=2, proton=3 of
# them, sec 12.2) -- it gets TRAPPED inside the compressed spacetime cell; it is not
# a stage of the spacetime jitterbug.
#
# CONCLUSION (the fix): keep two geometries distinct --
#   (A) the jitterbug v(t) 12-vertex SPACETIME shape family (cuboctahedron/icosahedron/
#       octahedron; compression along [111]); and
#   (B) the 4-vertex TETRAHEDRAL MATTER UNIT (E8 A2-plaquette).
# "the cell jitterbugs" and "a quark is one tetrahedron" are different statements;
# compression traps the matter tetrahedron, it does not become it.
# Tier: [computation] for the shape/vertex facts. view:jitterbug-shapes-vs-matter-tetrahedron
# =============================================================================
from sage.all import AA, sqrt, vector

phi = (1 + sqrt(5)) / 2

def vt(t):
    pts = set()
    for (a, b, c) in [(1, t, 0), (-1, t, 0), (1, -t, 0), (-1, -t, 0)]:
        for perm in [(a, b, c), (c, a, b), (b, c, a)]:
            pts.add(tuple(AA(x) for x in perm))
    return [vector(AA, p) for p in pts]

def report(t, name):
    P = vt(t); n = len(P)
    d2 = sorted(set(round(float((P[i]-P[j]).norm()**2), 6)
                    for i in range(n) for j in range(i+1, n)))
    mn = d2[0]
    nn = sum(1 for j in range(1, n) if round(float((P[0]-P[j]).norm()**2), 6) == mn)
    print(f"  t={name:6s}: {n:2d} vertices, NN/vertex={nn}, edge^2={mn}")
    return n

print("=== Fuller jitterbug v(t) spacetime-shape family ===")
for t, nm in [(AA(0), "0"), (AA(1/phi), "1/phi"), (AA(1), "1"), (AA(phi), "phi")]:
    report(t, nm)

print("\n=== the family has 12 vertices (6 at t=0): a 4-vertex tetrahedron is NOT in it ===")
assert {len(vt(AA(t))) for t in [1/phi, 1, phi]} == {12} and len(vt(AA(0))) == 6

print("\n=== the SEPARATE tetrahedral MATTER unit: 3 E8 roots (pairwise +1) + origin ===")
r1 = vector(AA, [1,1,0,0,0,0,0,0]); r2 = vector(AA, [1,0,1,0,0,0,0,0]); r3 = vector(AA, [0,1,1,0,0,0,0,0])
assert r1*r2 == 1 and r1*r3 == 1 and r2*r3 == 1 and r1*r1 == 2
tet = [vector(AA, [0]*8), r1, r2, r3]
e2 = sorted(set(round(float((tet[i]-tet[j]).norm()**2), 6) for i in range(4) for j in range(i+1, 4)))
print(f"  matter tetrahedron: 4 vertices, edge^2 set = {e2}  -> regular (single value)")
assert e2 == [2.0]
print("\n  CONFIRMED: jitterbug shapes (12-vertex spacetime) and the tetrahedral matter")
print("  unit (4-vertex E8 plaquette) are DISTINCT. Keep them distinct in the thesis.")
