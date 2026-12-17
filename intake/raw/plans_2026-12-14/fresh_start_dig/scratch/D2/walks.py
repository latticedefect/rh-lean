from sage.all import *
B167 = matrix(ZZ, [
[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
[0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],
[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
[0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],
[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
[0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],
[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],
[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]])
w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]
print("Tree B167 (B^k)_00:", [ (B167**k)[0,0] for k in range(10)])
# Sage's own Brandt matrices
def brandt(p):
    M = BrandtModule(p)
    return M.hecke_matrix(2), M
for p in [167,197,263,349]:
    B, M = brandt(p)
    seq = [(B**k)[0,0] for k in range(10)]
    # B(2^j)_00 directly
    b2j = [M.hecke_matrix(2**j)[0,0] if j>0 else 1 for j in range(10)]
    print(p, "h=",B.nrows(), "(B^k)_00:", seq, " B(2^j)_00:", b2j, "mass (p-1)/12 =", QQ(p-1)/12)
# CG universal sequence: chi1^k = sum m(k,j) chi_j ; (B^k)_00 = sum_j m(k,j) 2^{(k-j)/2} * B(2^j)_00 with B(2^j)_00 =1
def cg(k):
    # multiplicities of spin j/2 in (spin 1/2)^{⊗k}
    m = {0:1}
    for _ in range(k):
        n = {}
        for j,c in m.items():
            n[j+1] = n.get(j+1,0)+c
            if j>0: n[j-1] = n.get(j-1,0)+c
        m = n
    return m
print("CG-universal:", [ sum(c*2**((k-j)//2) for j,c in cg(k).items()) for k in range(10)])
# Eisenstein part at vertex 0, tree matrix
pi0 = QQ(1)/w[0] / sum(QQ(1)/x for x in w)
print("sum 1/w =", sum(QQ(1)/x for x in w), " pi_0 =", pi0, " note's 1/H =", QQ(1)/15)
for k in range(0,13):
    v = (B167**k)[0,0]; eis = 3**k*pi0
    print(k, v, float(eis), " |rem| =", float(abs(v-eis)), " bound (1-pi0)(2sqrt2)^k =", float((1-pi0)*(2*sqrt(2.))**k))
