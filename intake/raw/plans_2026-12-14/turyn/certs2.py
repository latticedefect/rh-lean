from sage.all import *
import itertools
rootB = matrix(ZZ, [[-1,0,0,-1,0,-1,1,0],[0,2,0,0,0,0,0,0],[2,0,0,0,0,0,0,0],[-1,-1,-1,1,0,0,0,0],[0,0,2,0,0,0,0,0],[0,0,-1,-1,-1,1,0,0],[0,0,0,0,2,0,0,0],[0,0,0,0,-1,-1,-1,1]])
E8 = (rootB*rootB.T/2).change_ring(ZZ)
rBi = rootB.inverse()
def had(d):
    M = zero_matrix(ZZ,8,8)
    for x in range(8):
        y = x ^ d
        if x < y:
            M[x,x] = 1; M[x,y] = 1; M[y,x] = 1; M[y,y] = -1
    return M
H = had(1)
KA = (rootB * H.T * rBi).change_ring(ZZ)
KA2 = (2*KA.inverse()).change_ring(ZZ)
assert KA2*KA == 2*identity_matrix(8)
S = []
for i in range(8):
    e = zero_matrix(ZZ,8,1); e[i,0]=1
    S.append(identity_matrix(ZZ,8) - (E8*e)*e.T)
W = S[0]*S[1]*S[3]*S[5]
KB = KA*W
assert KA*E8*KA.T == 2*E8 and KB*E8*KB.T == 2*E8
# projection certificate over F2
F = GF(2)
A2 = matrix(F,KA); B2 = matrix(F,KB)
bA = A2.row_space().basis_matrix(); bB = B2.row_space().basis_matrix()
P = block_matrix(F,[[bA],[bB]],subdivide=False)
D = diagonal_matrix(F,[1,1,1,1,0,0,0,0])
Mb = P.inverse()*D*P
assert A2*Mb == A2 and B2*Mb == 0
Mc = Mb.change_ring(ZZ)
RA = (KA*Mc - KA)/2; RB = (KB*Mc)/2
assert all(t in ZZ for t in RA.list()+RB.list())
RA = RA.change_ring(ZZ); RB = RB.change_ring(ZZ)
Z = zero_matrix(ZZ,8,8)
A = KA*rootB; Bm = KB*rootB
def glueRows(X,Y,Zm): return block_matrix(ZZ,[[X,Y,Zm]],subdivide=False)
MP = glueRows(A, Z, A); MQ = glueRows(Z, A, A); MR = glueRows(Z, Z, 2*rootB); MS = glueRows(Bm, Bm, Bm)
Mall = block_matrix(ZZ, [[MP],[MQ],[MR],[MS]], subdivide=False)
Bh = Mall.row_module(ZZ).basis_matrix()
BL = Bh.LLL()
G = (BL*BL.T/4)
assert all(t in ZZ for t in G.list()); G = G.change_ring(ZZ)
Ginv = G.inverse(); assert all(t in ZZ for t in Ginv.list()); Ginv = Ginv.change_ring(ZZ)
print("det G", G.det(), "max|BL|", max(abs(t) for t in BL.list()), "max|G|", max(abs(t) for t in G.list()), "max|Ginv|", max(abs(t) for t in Ginv.list()))
U = matrix(ZZ,24,24,lambda i,j: G[i,j] if i<j else (G[i,i]//2 if i==j else 0))
assert U+U.T == G
# X: BL = Xall * Mall ; Y: Mall = Yall * BL
Xall = Mall.solve_left(BL)  # may be rational? Mall has 32 rows rank 24 -> solution exists integral? use integer solve
# integer solution: use HNF transform
from sage.matrix.constructor import matrix as mat
# solve over ZZ via smith / using row module coordinates
Mod = Mall.row_module(ZZ)
# express BL rows in terms of Mall rows: use echelon with transformation
Hm, Tm = Mall.echelon_form(transformation=True)  # Hm = Tm*Mall, Hm rows: first 24 basis
Hb = Hm[:24]; Tb = Tm[:24]
assert Hb.row_module(ZZ) == Mod
C = (BL * Hb.inverse()) if Hb.is_square() else None
# BL = C*Hb with C integral since both bases of same module
C = BL.solve_left(Hb)  # Hb = C' * BL ; we want BL = K*Hb
K = Hb.solve_left(BL)
assert all(t in ZZ for t in K.list())
K = K.change_ring(ZZ)
Xall = K*Tb
assert Xall*Mall == BL
Yall = BL.solve_left(Mall)
assert all(t in ZZ for t in Yall.list()); Yall = Yall.change_ring(ZZ)
assert Yall*BL == Mall
XP, XQ, XR, XS = Xall[:, 0:8], Xall[:, 8:16], Xall[:, 16:24], Xall[:, 24:32]
YP, YQ, YR, YS = Yall[0:8], Yall[8:16], Yall[16:24], Yall[24:32]
print("max|X|", max(abs(t) for t in Xall.list()), "max|Y|", max(abs(t) for t in Yall.list()))
def lean(M, name, ty):
    rows = [", ".join("%d" % t for t in r) for r in M.rows()]
    s = "def %s : %s :=\n  !![" % (name, ty) + (";\n     ".join(rows)) + "]\n"
    return s
out = []
m8 = "Matrix (Fin 8) (Fin 8) ℤ"
out.append(lean(H, "had", m8)); out.append(lean(KA, "KA", m8)); out.append(lean(KA2, "KA2", m8)); out.append(lean(KB, "KB", m8))
out.append(lean(Mc, "certM", m8)); out.append(lean(RA, "certRA", m8)); out.append(lean(RB, "certRB", m8))
out.append(lean(BL, "leechB", "Matrix (Fin 24) (Fin 24) ℤ")); out.append(lean(G, "leechG", "Matrix (Fin 24) (Fin 24) ℤ"))
out.append(lean(Ginv, "leechGinv", "Matrix (Fin 24) (Fin 24) ℤ")); out.append(lean(U, "leechU", "Matrix (Fin 24) (Fin 24) ℤ"))
for nm, M in [("XP",XP),("XQ",XQ),("XR",XR),("XS",XS)]: out.append(lean(M, nm, "Matrix (Fin 24) (Fin 8) ℤ"))
for nm, M in [("YP",YP),("YQ",YQ),("YR",YR),("YS",YS)]: out.append(lean(M, nm, "Matrix (Fin 8) (Fin 24) ℤ"))
open("/private/tmp/claude-501/s/824713970963/scratchpad/turyn/leech_certs.lean","w").write("\n".join(out))
print("W"); print(W)
# literal Turyn (no 2E fudge) index
Lit = block_matrix(ZZ, [[MP],[MQ],[MS]], subdivide=False)
print("literal Turyn det(dot/4):", (Lit*Lit.T/4).det(), " index in Lambda:", abs(Lit.det()/BL.det()))
import random
random.seed(1)
best=None
for trial in range(20000):
    idx = sorted(random.sample(range(32),24))
    Msub = Mall.matrix_from_rows(idx)
    d = Msub.det()
    if abs(d) == abs(BL.det()):
        best = idx; break
print("subset basis:", best)
