import math, sys
def gauss_legendre(n):
    xs=[];ws=[]
    for i in range(1,n+1):
        x=math.cos(math.pi*(i-0.25)/(n+0.5))
        for _ in range(100):
            p0=1.0;p1=x
            for k in range(2,n+1):
                p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
            dp=n*(x*p1-p0)/(x*x-1)
            dx=p1/dp; x-=dx
            if abs(dx)<1e-15: break
        p0=1.0;p1=x
        for k in range(2,n+1):
            p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
        dp=n*(x*p1-p0)/(x*x-1)
        xs.append(x);ws.append(2/((1-x*x)*dp*dp))
    return xs,ws
GX,GW=gauss_legendre(64)
def leg_all(s,m):
    P=[1.0,s]
    for k in range(2,m+1): P.append(((2*k-1)*s*P[-1]-(k-1)*P[-2])/k)
    return P
def gfun(J,a,w):
    s=w/a
    if abs(s)>=1: return [0.0]*J
    P=leg_all(s,2*J)
    f=(1-s*s)**2
    return [f*P[2*j] for j in range(J)]
EG=0.5772156649015329
def mat_zero(J): return [[0.0]*J for _ in range(J)]
def autocorr(J,a,u):
    # A_jk(u)=int g_j(w) g_k(w+u) dw, symmetrized (even windows => A_jk(u)=A_kj(u))
    lo=-a; hi=a-u
    A=mat_zero(J)
    if hi<=lo: return A
    h=(hi-lo)/2; c=(hi+lo)/2
    for x,wt in zip(GX,GW):
        w=c+h*x
        g1=gfun(J,a,w); g2=gfun(J,a,w+u)
        for j in range(J):
            for k in range(J):
                A[j][k]+=h*wt*g1[j]*g2[k]
    return [[0.5*(A[j][k]+A[k][j]) for k in range(J)] for j in range(J)]
def vonM(n):
    # Lambda(n)
    if n<2: return 0.0
    p=None
    for q in range(2,int(n**0.5)+2):
        if n%q==0: p=q;break
    if p is None: return math.log(n)
    m=n
    while m%p==0: m//=p
    return math.log(p) if m==1 else 0.0
def forms(x,J):
    a=0.5*math.log(x); L=2*a
    A0=autocorr(J,a,0.0)
    # M0
    h=a; M=[0.0]*J
    for xx,wt in zip(GX,GW):
        w=h*xx; g=gfun(J,a,w)
        for j in range(J): M[j]+=h*wt*g[j]*math.cosh(w/2)
    k0=-EG-math.pi/2-3*math.log(2)-math.log(math.pi)
    # tail int_L^inf nu
    tail=0.0
    for k in range(400):
        e=2*k+0.5
        tail+=2*math.exp(-e*L)/e
    arch=[[k0*A0[j][k]+tail*A0[j][k] for k in range(J)] for j in range(J)]
    F=mat_zero(J)
    h2=L/2
    for xx,wt in zip(GX,GW):
        u=h2*(xx+1)
        Au=autocorr(J,a,u)
        nu=2*math.exp(-u/2)/(-math.expm1(-2*u))
        sech=1/math.cosh(u/2)
        for j in range(J):
            for k in range(J):
                arch[j][k]+=h2*wt*nu*(A0[j][k]-Au[j][k])
                F[j][k]+=h2*wt*0.5*sech*Au[j][k]
    prime=mat_zero(J)
    n=2
    while n<=x:
        lam=vonM(n)
        if lam>0:
            Au=autocorr(J,a,math.log(n))
            for j in range(J):
                for k in range(J):
                    prime[j][k]+=lam/math.sqrt(n)*Au[j][k]
        n+=1
    W=[[2*M[j]*M[k]+arch[j][k]-2*prime[j][k] for k in range(J)] for j in range(J)]
    A0m=[[W[j][k]-2*M[j]*M[k] for k in range(J)] for j in range(J)]
    return A0,M,W,A0m,F
def chol(G):
    n=len(G);L=[[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            s=G[i][j]-sum(L[i][k]*L[j][k] for k in range(j))
            if i==j: L[i][j]=math.sqrt(s)
            else: L[i][j]=s/L[j][j]
    return L
def solve_lower(L,b):
    n=len(L);y=[0.0]*n
    for i in range(n): y[i]=(b[i]-sum(L[i][k]*y[k] for k in range(i)))/L[i][i]
    return y
def jacobi(Mx):
    n=len(Mx);A=[r[:] for r in Mx]
    for sweep in range(100):
        off=sum(A[i][j]**2 for i in range(n) for j in range(n) if i!=j)
        if off<1e-30: break
        for p in range(n-1):
            for q in range(p+1,n):
                if abs(A[p][q])<1e-300: continue
                th=(A[q][q]-A[p][p])/(2*A[p][q])
                t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1))
                c=1/math.sqrt(t*t+1);s=t*c
                for k in range(n):
                    akp=A[k][p];akq=A[k][q]
                    A[k][p]=c*akp-s*akq;A[k][q]=s*akp+c*akq
                for k in range(n):
                    apk=A[p][k];aqk=A[q][k]
                    A[p][k]=c*apk-s*aqk;A[q][k]=s*apk+c*aqk
    return sorted(A[i][i] for i in range(n))
def gen_eigs(B,G):
    n=len(G);L=chol(G)
    # C = L^-1 B L^-T
    cols=[solve_lower(L,[B[i][j] for i in range(n)]) for j in range(n)]  # L^-1 B columns
    T=[[cols[j][i] for j in range(n)] for i in range(n)]  # L^-1 B
    C=[solve_lower(L,[T[i][j] for j in range(n)]) for i in range(n)]  # rows: (L^-1 T^T)... 
    # C[i] = L^-1 (row i of T)^T = (T L^-T) row i  -> matrix T L^-T
    C=[[C[i][j] for j in range(n)] for i in range(n)]
    C=[[0.5*(C[i][j]+C[j][i]) for j in range(n)] for i in range(n)]
    return jacobi(C)
def inv_quad(A,c):
    n=len(A);M=[A[i][:]+[c[i]] for i in range(n)]
    for i in range(n):
        p=max(range(i,n),key=lambda r:abs(M[r][i]));M[i],M[p]=M[p],M[i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            M[r]=[M[r][k]-f*M[i][k] for k in range(n+1)]
    xsol=[0.0]*n
    for i in reversed(range(n)):
        xsol[i]=(M[i][n]-sum(M[i][k]*xsol[k] for k in range(i+1,n)))/M[i][i]
    return sum(c[i]*xsol[i] for i in range(n))
for x in [float(v) for v in sys.argv[1].split(',')]:
    for J in [int(v) for v in sys.argv[2].split(',')]:
        A0,M,W,A0m,F=forms(x,J)
        R=inv_quad(A0m,M)
        eW=gen_eigs(W,A0)
        WC=[[W[j][k]+F[j][k] for k in range(J)] for j in range(J)]
        eWC=gen_eigs(WC,A0)
        eF=gen_eigs(F,A0)
        try:
            rr=gen_eigs(F,WC)[-1]
        except Exception as ex:
            rr=float('nan')
        print(f"x={x} J={J} 1+2R+={1+2*R:.4e} lmin(W)={eW[0]:.3e} lmin(WC)={eWC[0]:.3e} Fmax={eF[-1]:.3e} r=maxF/WC={rr:.5f} eigsW={[f'{v:.2e}' for v in eW[:3]]}")
