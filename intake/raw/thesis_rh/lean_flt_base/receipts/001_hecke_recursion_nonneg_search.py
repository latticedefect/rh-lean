"""001 (2026-09-23): search for nonnegative integer matrices A (n x n) with row sums l+1 and a positive
reversing weight (w_i A_ij = w_j A_ji) for which the Hecke recursion
T_0 = I, T_1 = A, T_{k+1} = A T_k - l T_{k-1} produces a negative entry for some k <= K."""
import itertools, json, sys
from fractions import Fraction
def reversible(A):
    n=len(A); w=[None]*n; w[0]=Fraction(1)
    changed=True
    while changed:
        changed=False
        for i in range(n):
            for j in range(n):
                if w[i] is not None and A[i][j]>0:
                    if A[j][i]==0: return False
                    wj=w[i]*A[i][j]/A[j][i]
                    if w[j] is None: w[j]=wj; changed=True
                    elif w[j]!=wj: return False
    return all(x is not None for x in w)
def mul(A,B):
    n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def first_negative(A,l,K):
    n=len(A); I=[[int(i==j) for j in range(n)] for i in range(n)]
    Tm, T = I, A
    for k in range(2,K+1):
        AT=mul(A,T); Tn=[[AT[i][j]-l*Tm[i][j] for j in range(n)] for i in range(n)]
        if min(min(r) for r in Tn)<0: return k, Tn
        Tm, T = T, Tn
    return None
out=open("_out/001_hecke_recursion_nonneg_search.jsonl","w")
found=0; checked=0
for n in (2,3):
    for l in (2,3,5):
        s=l+1
        rows=[r for r in itertools.product(range(s+1),repeat=n) if sum(r)==s]
        for A in itertools.product(rows,repeat=n):
            A=[list(r) for r in A]
            if not reversible(A): continue
            checked+=1
            r=first_negative(A,l,8)
            if r:
                found+=1
                rec={"n":n,"l":l,"A":A,"k":r[0],"T_k":r[1]}
                out.write(json.dumps(rec)+"\n"); out.flush()
print("checked",checked,"counterexamples",found)
