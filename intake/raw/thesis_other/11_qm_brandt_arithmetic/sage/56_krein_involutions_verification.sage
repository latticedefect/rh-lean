r"""
56_krein_involutions_verification.sage

Independent check of the two involutions on B = B_2(167) and of the energy form.
  (1) Eichler weights w_i solved from B D = D B^T; S = D^(-1/2) B D^(1/2) symmetric.
  (2) Krein inertia of [x,y] = <x, S y>: (n+, n-, n0).
  (3) Atkin-Lehner W = hecke_matrix(167): charpoly, eigenspace dimensions, [W,B] = 0.
  (4) The cross-table of Krein sign against W eigenvalue -- do the two Z_2's coincide?
  (5) Per-orbit Krein split: Eisenstein, orbit-a (golden), orbit-b (wild).
  (6) The Hamiltonian H = 3I - B: spectrum, definiteness, traces.
  (7) Krein inertia of B_q for q = 2,3,5,7,11,13,17 including degeneracy.

2026-09-04.
"""

import json
out = {}
R = RealField(200)

M = BrandtModule(167)
B = M.hecke_matrix(2)
n = B.nrows()

# ------------------------------------------------- 1. weights and symmetrisation
rows = []
for i in range(n):
    for j in range(i + 1, n):
        v = [0] * n
        v[j] += B[i][j]
        v[i] -= B[j][i]
        rows.append(v)
K = matrix(QQ, rows).right_kernel()
w = vector(QQ, K.basis()[0])
w = w / min(w)
print("=== 1. Eichler weights (B D = D B^T), normalised to min = 1 ===")
print("w        :", list(w))
print("kernel dim (should be 1):", K.dimension())
print("implied |Aut| = 6/w * (w_min scale):", [QQ(6) / (x * (6 / max(w))) for x in w][:3], "...")
D = diagonal_matrix(QQ, list(w))
print("B*D == D*B^T :", B * D == D * B.transpose())
Dh = diagonal_matrix(RDF, [sqrt(RDF(x)) for x in w])
Dhi = diagonal_matrix(RDF, [1 / sqrt(RDF(x)) for x in w])
S = Dhi * B.change_ring(RDF) * Dh
asym = max(abs(S[i][j] - S[j][i]) for i in range(n) for j in range(n))
print("max |S - S^T| :", asym)
out['weights'] = [str(x) for x in w]
out['S_symmetry_defect'] = float(asym)

# ---------------------------------------------------------- 2. Krein inertia
ev = sorted(B.change_ring(RDF).eigenvalues(), key=lambda z: RDF(z).real())
ev = [RDF(z).real() for z in ev]
npos = sum(1 for x in ev if x > 1e-9)
nneg = sum(1 for x in ev if x < -1e-9)
nzero = n - npos - nneg
print()
print("=== 2. Krein inertia of [x,y] = <x, S y> ===")
print("eigenvalues of B :", [round(x, 6) for x in ev])
print("(n+, n-, n0)     :", (npos, nneg, nzero))
print("NOTE: S ~ B (similar), so the Krein inertia IS the sign count of spec(B).")
out['krein_inertia_167'] = [int(npos), int(nneg), int(nzero)]

# -------------------------------------------------------- 3. Atkin-Lehner W
W = M.hecke_matrix(167)
print()
print("=== 3. Atkin-Lehner W = hecke_matrix(167) ===")
print("W^2 == I      :", W * W == identity_matrix(ZZ, n))
print("[W, B] == 0   :", W * B == B * W)
cw = W.charpoly()
print("charpoly W    :", cw.factor())
rank_p = ((identity_matrix(QQ, n) + W.change_ring(QQ)) / 2).rank()
rank_m = ((identity_matrix(QQ, n) - W.change_ring(QQ)) / 2).rank()
print("dim(W=+1), dim(W=-1) :", rank_p, rank_m)
print("tr W          :", W.trace())
out['W'] = {'W2_is_I': bool(W * W == identity_matrix(ZZ, n)),
            'commutes_with_B': bool(W * B == B * W),
            'charpoly': str(cw.factor()), 'dim_plus': int(rank_p),
            'dim_minus': int(rank_m), 'trace': int(W.trace())}

# --------------------------------------- 4. cross-table Krein sign vs W sign
Bq = B.change_ring(QQbar)
Wq = W.change_ring(QQbar)
cross = {(1, 1): 0, (1, -1): 0, (-1, 1): 0, (-1, -1): 0}
detail = []
for lam, vecs, mult in Bq.eigenvectors_right():
    for v in vecs:
        wv = Wq * v
        sgn_w = 1 if wv == v else (-1 if wv == -v else 0)
        sgn_k = 1 if lam.real() > 0 else -1
        cross[(sgn_k, sgn_w)] += 1
        detail.append({'lambda': str(RDF(lam.real())), 'krein': int(sgn_k), 'W': int(sgn_w)})
print()
print("=== 4. cross-table: Krein sign (rows) vs W eigenvalue (cols) ===")
print("            W=+1   W=-1")
print("  Krein+  :  %3d    %3d" % (cross[(1, 1)], cross[(1, -1)]))
print("  Krein-  :  %3d    %3d" % (cross[(-1, 1)], cross[(-1, -1)]))
same = (cross[(1, -1)] == 0 and cross[(-1, 1)] == 0)
print("do the two Z_2's coincide (would need off-diagonal zeros)? :", same)
out['cross_table'] = {'Kp_Wp': int(cross[(1, 1)]), 'Kp_Wm': int(cross[(1, -1)]),
                      'Km_Wp': int(cross[(-1, 1)]), 'Km_Wm': int(cross[(-1, -1)]),
                      'involutions_coincide': bool(same)}
print("W=-1 eigenvalues :", sorted([d['lambda'][:9] for d in detail if d['W'] == -1]))

# ------------------------------------------------------- 5. per-orbit split
cp = B.charpoly()
T = cp.parent().gen()
gold = T**2 + T - 1
orb_b = cp // ((T - 3) * gold)
print()
print("=== 5. per-orbit Krein split ===")
for nm, poly in [('Eisenstein', T - 3), ('orbit-a (golden)', gold), ('orbit-b (wild)', orb_b)]:
    rts = [RDF(r.real()) for r in poly.roots(ring=QQbar, multiplicities=False)]
    p = sum(1 for x in rts if x > 0); m = sum(1 for x in rts if x < 0)
    print("  %-18s deg %2d   Krein (+,-) = (%d, %d)" % (nm, poly.degree(), p, m))
    out.setdefault('orbit_split', {})[nm] = [int(p), int(m)]

# ------------------------------------------------- 6. the Hamiltonian H = 3I - B
H = 3 * identity_matrix(RDF, n) - B.change_ring(RDF)
hev = sorted([RDF(z).real() for z in H.eigenvalues()])
print()
print("=== 6. H = 3I - B ===")
print("spectrum min, max :", round(hev[0], 12), round(hev[-1], 6))
print("negative eigenvalues :", sum(1 for x in hev if x < -1e-9))
print("H positive semidefinite :", all(x > -1e-9 for x in hev))
print("tr H  :", round(sum(hev), 6), "   tr H^2 :", round(sum(x**2 for x in hev), 6))
print("Deligne cap 3 + 2*sqrt2 :", RDF(3 + 2 * sqrt(2)))
out['H'] = {'min': float(hev[0]), 'max': float(hev[-1]),
            'n_negative': int(sum(1 for x in hev if x < -1e-9)),
            'psd': bool(all(x > -1e-9 for x in hev)),
            'trace': float(sum(hev)), 'trace_sq': float(sum(x**2 for x in hev)),
            'deligne_cap': float(RDF(3 + 2 * sqrt(2)))}

# ------------------------------------------------- 7. Krein inertia per q
print()
print("=== 7. Krein inertia of B_q ===")
print("%4s %6s %6s %6s %8s" % ("q", "n+", "n-", "n0", "index"))
qs = []
for q in [2, 3, 5, 7, 11, 13, 17]:
    Bq2 = M.hecke_matrix(q).change_ring(RDF)
    e = [RDF(z).real() for z in Bq2.eigenvalues()]
    p = sum(1 for x in e if x > 1e-9); m = sum(1 for x in e if x < -1e-9); z = n - p - m
    print("%4d %6d %6d %6d %8d" % (q, p, m, z, p - m))
    qs.append({'q': int(q), 'n_plus': int(p), 'n_minus': int(m), 'n_zero': int(z), 'index': int(p - m)})
out['inertia_per_q'] = qs
print("index list :", [r['index'] for r in qs[:6]], "at q =", [r['q'] for r in qs[:6]])

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/56_krein_involutions_verification.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
