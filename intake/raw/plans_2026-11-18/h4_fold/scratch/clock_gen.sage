# Helper for H4FoldClock.lean (data, then a check): the E8 folding clock. F : Z^8 (Bourbaki simple-root coordinates)
# -> Z^8 (E8Block.Ico coordinates a0..a3, b0..b3 of the doubled icosian) is the fold of H4Fold.lean
# (toSRE, foldZ, half); Ico.up (multiplication by phi) pulled back by F is the clock; it should be an integer matrix.
srm2 = matrix(QQ,[[2,-2,0,0,0,0,0,0],[0,2,-2,0,0,0,0,0],[0,0,2,-2,0,0,0,0],[0,0,0,2,-2,0,0,0],[-1]*8,[0,0,0,0,0,2,2,0],
        [0,0,0,0,2,-2,0,0],[0,0,0,0,0,2,-2,0]])
nodeMap = [4,7,5,6,3,2,1,0]
T = matrix(QQ, 8, 8, lambda k, i: srm2[nodeMap[i], k])          # toSRE as a matrix: w = T v
# foldZ then half: pairs (d0,s0),(d1,s2),(d3,s1),(d2,s3) halved; Ico (a0,a1,a2,a3,b0,b1,b2,b3) = (d0,d1,d3,d2,s0,s2,s1,s3)/2
def row_d(k): r = [0]*8; r[k] = 1; r[k+4] = -1; return r
def row_s(k): r = [0]*8; r[k] = 1; r[k+4] = 1; return r
Fz = matrix(QQ, [row_d(0), row_d(1), row_d(3), row_d(2), row_s(0), row_s(2), row_s(1), row_s(3)]) / 2
F = Fz * T
UP = matrix(QQ, 8, 8)
for k in range(4):
    UP[k, k+4] = 1                 # a' = b
    UP[k+4, k] = 1; UP[k+4, k+4] = 1   # b' = a + b
C = F.inverse() * UP * F
Ci = F.inverse() * UP.inverse() * F
print("clock integral:", all(x in ZZ for x in C.list()), " inverse integral:", all(x in ZZ for x in Ci.list()))
print("C^2 = C + 1:", C^2 == C + 1, " C Ci = 1:", C*Ci == 1, " det C:", C.det())
E8 = matrix(ZZ,[[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],
     [0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
print("C self-adjoint for E8 form (C^T E8 = E8 C):", C.transpose()*E8 == E8*C)
print("charpoly C:", C.charpoly().factor())
print("C =", [list(map(int, r)) for r in C.rows()])
print("Ci =", [list(map(int, r)) for r in Ci.rows()])
print("F*2 =", [list(map(int, r)) for r in (2*F).rows()])
