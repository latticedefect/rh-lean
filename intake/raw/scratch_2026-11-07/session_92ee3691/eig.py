from fractions import Fraction as Fr
class Q:
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): o=o if isinstance(o,Q) else Q(o); return Q(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return Q(-s.a,-s.b)
    def __sub__(s,o): return s+(-(o if isinstance(o,Q) else Q(o)))
    def __rsub__(s,o): return Q(o)-s
    def __mul__(s,o): o=o if isinstance(o,Q) else Q(o); return Q(s.a*o.a+5*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def inv(s): d=s.a*s.a-5*s.b*s.b; return Q(s.a/d,-s.b/d)
    def __truediv__(s,o): o=o if isinstance(o,Q) else Q(o); return s*o.inv()
    def iszero(s): return s.a==0 and s.b==0
    def __repr__(s): return f"({s.a}+{s.b}√5)" if s.b else f"{s.a}"
    def val(s): return float(s.a)+float(s.b)*5**.5
def nullvec(M):
    n=len(M); A=[[Q(x) if not isinstance(x,Q) else x for x in r] for r in M]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,n) if not A[i][c].iszero()),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; pv=A[r][c]; A[r]=[x/pv for x in A[r]]
        for i in range(n):
            if i!=r and not A[i][c].iszero():
                f=A[i][c]; A[i]=[A[i][k]-f*A[r][k] for k in range(n)]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; assert len(free)==1, free
    fc=free[0]; v=[Q(0)]*n; v[fc]=Q(1)
    for i,c in enumerate(piv): v[c]=-A[i][fc]
    return v
def run(B,m,lams):
    n=len(m); out={}
    for name,l in lams.items():
        M=[[Q(B[i][j])-(l if i==j else 0) for j in range(n)] for i in range(n)]
        y=nullvec(M); x=[Q(m[i])*y[i] for i in range(n)]   # x = diag(m) y : eigvec of B^T
        # form B(x,x) = (Σx)^2 - x·(3-B)diag(1/m)x
        S=sum(x,Q(0)); w=[x[j]/m[j] for j in range(n)]
        Lx=[3*w[i]-sum((B[i][j]*w[j] for j in range(n)),Q(0)) for i in range(n)]
        q=S*S-sum((x[i]*Lx[i] for i in range(n)),Q(0))
        out[name]=(x,q)
    return out
phi=(Q(1,1))/2  # φ=(1+√5)/2
lams={'phiinv':phi-1,'mphi':-phi}
r23=run([[0,0,3],[0,1,2],[1,1,1]],[2,3,6],lams)
B67=[[1,2,0,0,0,0],[1,0,1,0,0,1],[0,1,0,1,0,1],[0,0,1,0,2,0],[0,0,0,2,0,1],[0,1,1,0,1,0]]
r67=run(B67,[3,6,6,6,6,6],lams)
fr67=[0,1,5,4,3,2]
for k in lams:
    x,q=r23[k]; x2,q2=r67[k]
    print(k,'23: x=',x,' B(x,x)=',q, q.val())
    print(k,'67: x=',x2,' B(x,x)=',q2, q2.val(), ' Fricke-even:', all((x2[fr67[i]]-x2[i]).iszero() for i in range(6)))
    r=q/q2; print('   ratio',r,r.val())
