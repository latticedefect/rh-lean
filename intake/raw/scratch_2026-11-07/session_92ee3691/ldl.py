from fractions import Fraction as F
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def diag(v): return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def ldl(M):
    n=len(M); A=[r[:] for r in M]; L=[[F(int(i==j)) for j in range(n)] for i in range(n)]; d=[F(0)]*n
    for k in range(n):
        d[k]=A[k][k]
        if d[k]==0:
            assert all(A[i][k]==0 for i in range(k,n)), "zero pivot nonzero col"; continue
        for i in range(k+1,n):
            L[i][k]=A[i][k]/d[k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]-=L[i][k]*d[k]*L[j][k]
    return L,d
for name,B,D in [("23",[[1,2,0],[1,1,1],[0,3,0]],[F(1,2),1,F(1,3)]),
                 ("67",[[1,2,0,0,0,0],[1,0,1,1,0,0],[0,1,0,1,0,1],[0,1,1,0,1,0],[0,0,0,1,0,2],[0,0,1,0,2,0]],[F(1,2),1,1,1,1,1])]:
    B=[[F(x) for x in r] for r in B]; D=[F(x) for x in D]; n=len(D)
    DB=mm(diag(D),B); M=[[3*diag(D)[i][j]-DB[i][j] for j in range(n)] for i in range(n)]
    assert all(M[i][j]==M[j][i] for i in range(n) for j in range(n))
    L,d=ldl(M)
    print(name,"M=",[[str(x) for x in r] for r in M])
    print(" d=",[str(x) for x in d])
    # l_k(x) = sum_{i>=k} L[i][k] x_i
    for k in range(n):
        if d[k]!=0: print("  l%d ="%k, " + ".join(f"({L[i][k]})*x{i}" for i in range(k,n) if L[i][k]!=0))
