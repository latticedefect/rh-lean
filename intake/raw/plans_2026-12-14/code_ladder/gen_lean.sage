F = GF(2)
G = codes.GolayCode(F, extended=True)
Gm = G.systematic_generator_matrix()
A = Gm.matrix_from_columns(range(12,24)).change_ring(ZZ)
n=24; k=12
B = block_matrix(ZZ, [[identity_matrix(12), A],[zero_matrix(12,12), 2*identity_matrix(12)]])
BB = B*B.transpose()
assert all(x % 2 == 0 for x in BB.list())
Gr = BB/2
Gr = Gr.change_ring(ZZ)
print("det", Gr.det())
Gi = Gr.inverse()
assert all(x in ZZ for x in Gi.list())
Gi = Gi.change_ring(ZZ)
U = matrix(ZZ, 24, 24, lambda i,j: Gr[i,j] if i<j else (Gr[i,i]//2 if i==j else 0))
assert U + U.transpose() == Gr
assert all(Gr[i,i] % 2 == 0 for i in range(24))
W = block_matrix(ZZ, [[identity_matrix(12)],[zero_matrix(12,12)]])
assert (B.change_ring(F)) == W.change_ring(F)*Gm
assert B.transpose()*Gi*B == 2*identity_matrix(24)
def lit(M):
    rows = [", ".join(str(x) for x in M.row(i)) for i in range(M.nrows())]
    return "!![" + ";\n    ".join(rows) + "]"
open("golay_gen.txt","w").write(lit(Gm.change_ring(ZZ)))
open("golay_B.txt","w").write(lit(B))
open("golay_G.txt","w").write(lit(Gr))
open("golay_Ginv.txt","w").write(lit(Gi))
open("golay_U.txt","w").write(lit(U))
masks = [sum(int(Gm[i,j])<<j for j in range(24)) for i in range(12)]
print("masks", masks)
# hamming
Hm = matrix(F, [[1,1,1,1,1,1,1,1],[0,1,0,1,0,1,0,1],[0,0,1,1,0,0,1,1],[0,0,0,0,1,1,1,1]])
hm = [sum(int(Hm[i,j])<<j for j in range(8)) for i in range(4)]
print("ham masks", hm)
E8 = CartanMatrix(['E',8])
print(E8)
