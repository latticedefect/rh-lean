from sage.all import *
def info(p):
    M = BrandtModule(p)
    B = M.hecke_matrix(2)
    n = B.nrows()
    # Hecke traces T_{2^k}
    Ts = [identity_matrix(QQ,n), B]
    for k in range(2,7):
        Ts.append(B*Ts[-1] - 2*Ts[-2])
    trT = [t.trace() for t in Ts]
    eis = [2**(k+1)-1 for k in range(7)]
    cusp = [trT[k]-eis[k] for k in range(7)]
    # non-backtracking closed walk counts A_k: A_0=I, A_1=B, A_2=B^2-3I, A_{k+1}=B A_k - 2 A_{k-1}
    A = [identity_matrix(QQ,n), B, B*B-3*identity_matrix(QQ,n)]
    for k in range(3,7):
        A.append(B*A[-1]-2*A[-2])
    nb = [a.trace() for a in A]
    return B, trT, eis, cusp, nb
B, trT, eis, cusp, nb = info(167)
print("Tr T_{2^k}, k=0..6:", trT)
print("Eisenstein sigma(2^k):", eis)
print("cusp part:", cusp)
print("NB closed walk traces A_k:", nb)
# check T_{2^6} = A6 + A4 + A2 + A0
print("Tr A6+A4+A2+A0 =", nb[6]+nb[4]+nb[2]+nb[0])
# asymmetric entries and weights
asym = [(i,j,B[i,j],B[j,i]) for i in range(15) for j in range(15) if i<j and B[i,j]!=B[j,i]]
print("asymmetric pairs:", asym)
print("diag:", [B[i,i] for i in range(15)])
# eigenvalues
cp = B.charpoly(); print(cp.factor())
ev = sorted([abs(r) for r,m in B.change_ring(RDF).eigenvalues() for _ in [0]] if False else [abs(x) for x in B.change_ring(RDF).eigenvalues()])
print("max |cusp ev| 167:", sorted(ev)[-2], " 2sqrt2=", 2*sqrt(2.0))
# no-digit fixed point
Bf = B.change_ring(RDF)
evs = Bf.eigenvalues()
def F(b): return 137 + sum(l/(b-l) for l in evs).real()
b=137.0
for _ in range(50): b=F(b)
print("no-digit fixed point 167:", b)
# 8D MP
phi=(1+sqrt(5))/2
print("1/sqrt5, tanh(log phi), (phi^2-1)/(phi^2+1):", N(1/sqrt(5)), N(tanh(log(phi))), N((phi**2-1)/(phi**2+1)))
