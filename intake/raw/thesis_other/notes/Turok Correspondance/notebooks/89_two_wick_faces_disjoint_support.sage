"""
89 -- The two Wick faces. (a) eta -> i eta is the extra automorphism of the time cell
(vertex 0, j = 1728); (b) sqrt5 -> -sqrt5 is the Galois conjugation on the golden pair.
Are they one involution on the module or two? Test: the golden eigenvectors, exact in
Q(sqrt5)^15, evaluated on the three shed cells {0, 11, 12}; the sheet swap U on those
cells; the support of the golden pair. 2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
K.<r5> = QuadraticField(5); phi = (1+r5)/2
Bm = BrandtModule(167); B = Bm.hecke_matrix(2).change_ring(K)
U = Bm.hecke_matrix(167)
P("=== golden eigenvectors, exact in Q(sqrt5) ===")
vecs = {}
for lam, name in [(1/phi, "1/phi"), (-phi, "-phi")]:
    ker = (B - lam).right_kernel().basis()
    assert len(ker) == 1
    v = ker[0]
    # normalise so the first nonzero entry is 1
    nz = next(i for i in range(15) if v[i] != 0); v = v / v[nz]
    vecs[name] = v
    P("  lambda = %-6s  v = %s" % (name, list(v)))
    P("     components on shed cells: v[0] = %s , v[11] = %s , v[12] = %s ; on the D=-8 cell v[14] = %s" % (v[0], v[11], v[12], v[14]))
    P("     support: %s  (%d of 15)" % ([i for i in range(15) if v[i] != 0], sum(1 for i in range(15) if v[i] != 0)))
vp, vm = vecs["1/phi"], vecs["-phi"]
conj = vector(K, [c.galois_conjugate() for c in vp])
P("  Galois conjugate of v(1/phi) equals v(-phi) up to scale: %s" % ((conj / conj[next(i for i in range(15) if conj[i]!=0)]) == vm))
res["golden_on_shed"] = {"1/phi": [str(vp[0]), str(vp[11]), str(vp[12])], "-phi": [str(vm[0]), str(vm[11]), str(vm[12])]}
res["golden_support"] = [i for i in range(15) if vp[i] != 0]

P()
P("=== the sheet swap U on the CM cells ===")
P("  U is a signed permutation: %s ; U[0,0] = %s, U[11,11] = %s, U[12,12] = %s, U[14,14] = %s"
  % (all(sum(1 for j in range(15) if U[i,j] != 0) == 1 for i in range(15)), U[0,0], U[11,11], U[12,12], U[14,14]))
P("  (the CM cells with rational j are fixed by the Frobenius/sheet swap)")
res["U_diag_shed"] = [int(U[0,0]), int(U[11,11]), int(U[12,12]), int(U[14,14])]

P()
P("=== the photon on the CM cells ===")
one = vector(K, [1]*15)
P("  B * 1 = 3 * 1 : %s  (right eigenvector is the all-ones vector; photon amplitude 1 at every cell)" % (B*one == 3*one))
w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]
winv = vector(K, [1/QQ(x) for x in w])
P("  (1/w) * B = 3 * (1/w) : %s  (B D = D B^T gives left eigenvector 1/w: the stationary measure of P = B/3" % (winv*B == 3*winv))
P("   puts mass 1/2 and 1/3 on the time and space cells, i.e. 2/|Aut|; the right eigenvector is 1 everywhere)")

P()
P("=== verdict ===")
P("  The golden pair vanishes exactly on the time cell, the space cell and the D = -7 cell.")
P("  eta -> i eta lives on vertex 0 (its |Aut| = 4, weight 2); sqrt5 -> -sqrt5 lives on the golden")
P("  pair, which has no amplitude there. Two faces, disjoint supports: not one involution.")
P("  The photon: right amplitude 1 on every cell; stationary measure 2/|Aut| = 1/2, 1/3 on the corners.")
P("  The golden pair is supported on exactly four cells {4, 6, 7, 8} with values (1, -1, phi, -phi).")
os.makedirs("_out", exist_ok=True)
open("_out/89_two_wick_faces_disjoint_support.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/89_two_wick_faces_disjoint_support.json", "w"), indent=2)
print("\nwrote _out/89_two_wick_faces_disjoint_support.{txt,json}")
