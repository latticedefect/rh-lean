"""
55_clifford_signature_vs_q.sage
===============================
Finding-A test. Ch10 says the Lorentzian (1,3) signature lives in the Clifford
block structure of the four chiral vertices {0,1,2,11} of B_q (block dets
det(Block1)=-q, det(Block2)=-n_c -> metric diag(q,n_c,n_c,n_c) -> (+,-,-,-)),
NOT in the eigenvalue index of T_q (which varies with q, Exp 1).

Question: is the block-determinant signature q-STABLE (the real, q-independent
spacetime signature) while the eigenvalue index varies?

For each prime q: Pauli decomposition + determinant of the two 2x2 chiral blocks
B_q|{0,1} and B_q|{2,11}; the implied metric signature; the eigenvalue signature
of the full 4x4 chiral restriction. Plus a q=2 reproduction of c*c-d*d=Z_B=6.

Date: 2026-06-30
"""
import json, os
OUT = "/Users/tbids/Projects/New Physics/thesis_final/04_substrate/sage/_out"
os.makedirs(OUT, exist_ok=True)

p = 167
M = BrandtModule(p)
B2 = matrix(ZZ, M.hecke_matrix(2))

# --- confirm Sage ordering matches the thesis (chiral asymmetries) ---
chiral = [0, 1, 2, 11]
print("ordering check: B2[0,1]=%d (thesis 2), B2[1,0]=%d (1), B2[11,2]=%d (3), B2[2,11]=%d (1)"
      % (B2[0,1], B2[1,0], B2[11,2], B2[2,11]))
print("self-loops (diagonal):", [int(B2[i,i]) for i in range(15)])

# --- q=2 recipe validation: c*c - d*d under Minkowski eta = Z_B = 6 ---
eta = [1, -1, -1, -1]
cmu = [3, -1, I, 1]          # (n_c,-1,i,1), the /sigma_1 cancels in the ratio c*c-d*d times 16
dmu = [1, 9, -I, 3]          # (1, h^v_F4=9, -i, n_c)
cc = sum(eta[m]*cmu[m]**2 for m in range(4))      # = 8   (before /16)
dd = sum(eta[m]*dmu[m]**2 for m in range(4))      # = -88
ccdd = (cc - dd)/ (4**2)
print("c*c - d*d (Minkowski) =", ccdd, " (Z_B = 6 ?)")

def pauli(B):  # 2x2 -> (a_I, a_x, a_isy, a_z), and det
    a, b, c, d = B[0,0], B[0,1], B[1,0], B[1,1]
    return (QQ(a+d)/2, QQ(b+c)/2, QQ(b-c)/2, QQ(a-d)/2), ZZ(a*d - b*c)

def sig4(B4):  # eigenvalue signature of a 4x4 (real eigenvalues expected)
    ec = B4.change_ring(CDF).eigenvalues()
    er = sorted(e.real() for e in ec)
    tol = 1e-7
    npos = sum(1 for e in er if e > tol); nneg = sum(1 for e in er if e < -tol)
    return npos, nneg, 4 - npos - nneg

txt = os.path.join(OUT, "55_clifford_signature_vs_q.txt")
fh = open(txt, "w")
def emit(s):
    print(s); fh.write(s + "\n"); fh.flush()

emit("")
emit("# Clifford block structure on chiral vertices {0,1,2,11} vs Hecke frequency q")
emit("# q   det(B|0,1)  det(B|2,11)   Block1 Pauli (I,x,isy,z)        Block2 Pauli           4x4-chiral sig")

rows = []
for q in prime_range(2, 20):
    Bq = matrix(ZZ, M.hecke_matrix(q))
    B1 = Bq[chiral[:2], chiral[:2]]      # rows/cols {0,1}
    B2b = Bq[chiral[2:], chiral[2:]]     # rows/cols {2,11}
    (p1, d1) = pauli(B1)
    (p2, d2) = pauli(B2b)
    B4 = Bq[chiral, chiral]
    s = sig4(B4)
    emit("%3d   %+8d    %+8d     %-28s %-22s (%d,%d,%d)"
         % (q, d1, d2, str(tuple(p1)), str(tuple(p2)), s[0], s[1], s[2]))
    rows.append(dict(q=int(q), det_block1=int(d1), det_block2=int(d2),
                     block1_pauli=[str(x) for x in p1], block2_pauli=[str(x) for x in p2],
                     chiral4_sig=[int(s[0]), int(s[1]), int(s[2])]))

fh.write("\n# det(Block1)=-q and det(Block2)=-n_c at q=2 give metric diag(q,n_c,n_c,n_c)->(1,3).\n")
fh.write("# Is the (det_block1, det_block2) signature pattern q-stable, or does it vary?\n")
fh.close()
with open(os.path.join(OUT, "55_clifford_signature_vs_q.json"), "w") as jf:
    json.dump(dict(c_dot_c_minus_d_dot_d=str(ccdd), rows=rows), jf, indent=2)
print("saved:", txt)
