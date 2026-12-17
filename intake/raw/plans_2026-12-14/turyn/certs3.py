from sage.all import *
exec(open("/private/tmp/claude-501/s/824713970963/scratchpad/turyn/certs2.py").read().split("# projection certificate")[0])
F = GF(2)
A2 = matrix(F,KA); B2 = matrix(F,KB)
bA = A2.row_space().basis_matrix(); bB = B2.row_space().basis_matrix()
P = block_matrix(F,[[bA],[bB]],subdivide=False)
D = diagonal_matrix(F,[1,1,1,1,0,0,0,0])
Mb = P.inverse()*D*P
Mc = Mb.change_ring(ZZ)
RA = ((KA*Mc - KA)/2).change_ring(ZZ); RB = ((KB*Mc)/2).change_ring(ZZ)
assert KA*Mc == KA + 2*RA and KB*Mc == 2*RB
Z = zero_matrix(ZZ,8,8)
A = KA*rootB; Bm = KB*rootB
Lit = block_matrix(ZZ, [[A, Z, A],[Z, A, A],[Bm, Bm, Bm]], subdivide=False)
G = (Lit*Lit.T/4).change_ring(ZZ)
Ginv = G.inverse().change_ring(ZZ)
print("det", G.det(), "max|G|", max(abs(t) for t in G.list()), "max|Ginv|", max(abs(t) for t in Ginv.list()))
U = matrix(ZZ,24,24,lambda i,j: G[i,j] if i<j else (G[i,i]//2 if i==j else 0))
assert U+U.T == G and all(G[i,i]%2==0 for i in range(24))
def lean(M, name, ty, doc):
    rows = [", ".join("%d" % t for t in r) for r in M.rows()]
    return "/-- %s -/\ndef %s : %s :=\n  !![" % (doc, name, ty) + (";\n     ".join(rows)) + "]\n"
m8 = "Matrix (Fin 8) (Fin 8) ℤ"; m24 = "Matrix (Fin 24) (Fin 24) ℤ"
out = [lean(H,"had",m8,"The Hadamard doubling on the bit-0 pairs `{2k, 2k + 1}`: `(y, y') ↦ (y + y', y − y')`."),
       lean(KA,"KA",m8,"`had` in the coordinates of `rootB`: `had (phi c) = phi (c KA)` (`had_phi`)."),
       lean(KB,"KB",m8,"The twisted doubling in the coordinates of `rootB`: `KB = KA s₀ s₁ s₃ s₅` (`KB_eq`)."),
       lean(Mc,"certM",m8,"Certificate for `A ∩ B = 2E8` (Sage): mod 2, `certM` fixes the rows of `KA` and kills those of `KB`."),
       lean(RA,"certRA",m8,"`KA certM = KA + 2 certRA`."),
       lean(RB,"certRB",m8,"`KB certM = 2 certRB`."),
       lean(G,"leechG",m24,"The Gram form of the Turyn basis: a quarter of its dot products."),
       lean(Ginv,"leechGinv",m24,"The inverse of `leechG`, which is integral."),
       lean(U,"leechU",m24,"The upper half of `leechG`: `leechG = leechU + leechUᵀ`.")]
open("/private/tmp/claude-501/s/824713970963/scratchpad/turyn/leech_certs.lean","w").write("\n".join(out))
