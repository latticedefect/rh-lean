F = GF(2)
rows = []
for i in range(7):
    r = [0]*16
    for j in range(2*i, 2*i+4): r[j] = 1
    rows.append(r)
rows.append([j % 2 for j in range(16)])
G = matrix(F, rows)
C = LinearCode(G)
print("dim", C.dimension(), "wd", C.weight_distribution())
print("selforth", (G*G.transpose()).is_zero())
# right inverse: find R with G*R = I: choose pivot columns
piv = G.pivots(); print("pivots", piv)
Gp = G.matrix_from_columns(piv)
Rp = Gp.inverse()
R = matrix(F, 16, 8)
for a, c in enumerate(piv):
    R[c] = Rp[a]
assert G*R == identity_matrix(F, 8)
print(R)
masks = [sum(int(G[i,j])<<j for j in range(16)) for i in range(8)]
print("masks", masks)
# equivalence check with H2
H = matrix(F, [[1,1,1,1,1,1,1,1],[0,1,0,1,0,1,0,1],[0,0,1,1,0,0,1,1],[0,0,0,0,1,1,1,1]])
H2 = LinearCode(block_diagonal_matrix([H,H]))
print("zeta d16", C.zeta_polynomial())
