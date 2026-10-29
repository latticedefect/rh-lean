B = BrandtModule(167)
T2 = B.hecke_matrix(2).change_ring(ZZ)
W = B.hecke_matrix(167).change_ring(ZZ)
e = B.monodromy_weights()
G6 = diagonal_matrix(ZZ, [6//x for x in e])
K = (T2^2 + T2 - 1).right_kernel_matrix()   # rows span golden kernel
Wm = (W + 1).right_kernel_matrix()            # W = -1 eigenspace
print("golden kernel == W=-1 eigenspace:", K.row_space() == Wm.row_space())
v1, v2 = K.rows()
M = G6*W
print("2x2 block", matrix(ZZ, [[v*M*u for u in (v1,v2)] for v in (v1,v2)]))
def lean(Mx):
    return "!![" + "; ".join(", ".join(str(a) for a in r) for r in Mx.rows()) + "]"
open("data.lean","w").write(
 "def T2 : Matrix (Fin 15) (Fin 15) ℤ := " + lean(T2) + "\n" +
 "def W : Matrix (Fin 15) (Fin 15) ℤ := " + lean(W) + "\n" +
 "def G6 : Matrix (Fin 15) (Fin 15) ℤ := " + lean(G6) + "\n" +
 "def v1 : Fin 15 → ℤ := ![" + ", ".join(map(str,v1)) + "]\n" +
 "def v2 : Fin 15 → ℤ := ![" + ", ".join(map(str,v2)) + "]\n")
print("T2 golden eig check:", (T2*v1, T2*v2))
