# COMPUTATION receipts for NOTES.md (run: /usr/bin/python3 check_theta.py).  No third-party packages.
# (1) the Z-span L of the 120 unit icosians in pair coordinates Z^8 (value (a+b*phi)/2 per coordinate):
#     index in Z^8, contains 2Z^8, mod-2 image = a [8,4,4] code;
# (2) theta of L w.r.t. E8 norm^2 = (sum a_i^2+b_i^2)/2:  coefficients of q^n  (n = E8norm^2/2)  vs 240*sigma_3(n);
# (3) representation numbers r(nu) = #{x in L : Nrd(x) = nu} vs 120*sigma_K(nu) for the totally positive nu with
#     trace-form value n;   (4) the arithmetic identity 240*sigma_3(n) = 120*sum_nu sigma_K(nu) for n <= 40 (Hecke/Siegel).
from itertools import product
from math import isqrt
import sys
sys.path.insert(0,'.')
exec(open('gen_words.py').read().split("# choose generators")[0])   # units, mulRaw, etc. (same list as Lean)
vecs=[tuple(c for z in u for c in z) for u in units]   # 8 ints
# HNF-free index computation: Smith-like via integer row reduction over Z (gcd elimination)
def hnf(rows):
    rows=[list(r) for r in rows]; n=8; basis=[]
    for col in range(n):
        piv=[r for r in rows if r[col]!=0]
        rest=[r for r in rows if r[col]==0]
        while len(piv)>1:
            piv.sort(key=lambda r:abs(r[col]))
            p=piv[0]; new=[p]
            for r in piv[1:]:
                q=r[col]//p[col]; r2=[x-q*y for x,y in zip(r,p)]
                (new if r2[col]!=0 else rest).append(r2)
            piv=new
        if piv: basis.append(piv[0])
        rows=rest
    return basis
B=hnf(vecs)
det=1
for i,b in enumerate(B): det*=abs(b[i])
print("rank",len(B),"index in Z^8 =",det)
# membership via basis (triangular)
def in_L(v):
    v=list(v)
    for i,b in enumerate(B):
        if v[i]%b[i]!=0: return False
        q=v[i]//b[i]; v=[x-q*y for x,y in zip(v,b)]
    return all(x==0 for x in v)
assert all(in_L(tuple(2 if i==j else 0 for i in range(8))) for j in range(8)), "2Z^8 not inside L"
code=sorted({tuple(x%2 for x in v) for v in vecs}); print("mod-2 image size",len(code),"(a [8,4] code has 16)")
# enumerate L vectors with sum of squares = S (S = 4n): v in Z^8, in_L
def sigma(k,n): return sum(d**k for d in range(1,n+1) if n%d==0)
def vectors_of_norm(S):
    out=[]
    m=isqrt(S)
    def rec(i,rem,cur):
        if i==8:
            if rem==0 and in_L(cur): out.append(tuple(cur))
            return
        for x in range(-m,m+1):
            if x*x<=rem: rec(i+1,rem-x*x,cur+[x])
    rec(0,S,[])
    return out
# Nrd of pair-vector: A+B*phi with (A,B)=sum cm(x_i,x_i), N = (A+B phi)/4
def nrd(v):
    A=B_=0
    for i in range(4):
        x=(v[2*i],v[2*i+1]); c=cm(x,x); A+=c[0]; B_+=c[1]
    assert A%4==0 and B_%4==0
    return (A//4,B_//4)
# sigma_K(nu), nu=a+b*phi in Z[phi] (class number one)
def mulphi(z,w): return cm(z,w)
def conj(z): return (z[0]+z[1],-z[1])
def norm(z): return z[0]*z[0]+z[0]*z[1]-z[1]*z[1]
def divides(pi,z):
    c=cm(z,conj(pi)); N=norm(pi)
    return c[0]%N==0 and c[1]%N==0
def divide(pi,z):
    c=cm(z,conj(pi)); N=norm(pi); return (c[0]//N,c[1]//N)
def factor_int(m):
    f={}; d=2
    while d*d<=m:
        while m%d==0: f[d]=f.get(d,0)+1; m//=d
        d+=1
    if m>1: f[m]=f.get(m,0)+1
    return f
def prime_elems(p):
    # elements pi=x+y*phi with |N(pi)|=p
    r=[]
    R=int(3*p**.5)+4
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            if abs(norm((x,y)))==p: r.append((x,y))
    return r
_pe={}
def sigmaK(nu):
    N=abs(norm(nu)); res=1
    for p,e in factor_int(N).items():
        if p%5 in (2,3):         # inert: p | nu in Z[phi]; norm exponent e = 2v
            v=0; z=nu
            while z[0]%p==0 and z[1]%p==0: z=(z[0]//p,z[1]//p); v+=1
            assert 2*v==e
            res*=sum(p**(2*j) for j in range(v+1))
        elif p==5:
            res*=sum(5**j for j in range(e+1))
        else:                    # split p=pi*pi'
            if p not in _pe:
                els=prime_elems(p); pi=els[0]
                # pick two non-associate primes: pi and its conjugate (not associate to pi unless ramified)
                _pe[p]=(pi,conj(pi))
            pi,pj=_pe[p]
            v1=0; z=nu
            while divides(pi,z): z=divide(pi,z); v1+=1
            v2=0; z=nu
            while divides(pj,z): z=divide(pj,z); v2+=1
            assert v1+v2==e,(p,e,v1,v2,nu)
            res*=sum(p**j for j in range(v1+1))*sum(p**j for j in range(v2+1))
    return res
for n in (1,2,3):
    V=vectors_of_norm(4*n)
    print("n=%d: #L vectors with E8 norm^2 = %d : %d ; 240*sigma_3(n) = %d"%(n,2*n,len(V),240*sigma(3,n)))
    by={}
    for v in V: by.setdefault(nrd(v),0); by[nrd(v)]+=1
    for nu,cnt in sorted(by.items()):
        print("   nu=%s  r(nu)=%d  120*sigma_K(nu)=%d"%(nu,cnt,120*sigmaK(nu)))
# (4) arithmetic identity for the Hilbert Eisenstein diagonal restriction
ok=True
phi=(1+5**.5)/2; psi=(1-5**.5)/2
for n in range(1,41):
    tot=0
    for b in range(-n,2*n+1):
        if n+b*phi>0 and n+b*psi>0:
            tot+=120*sigmaK((n,b))
    if tot!=240*sigma(3,n): ok=False; print("FAIL at",n,tot,240*sigma(3,n))
print("identity  sum_nu 120*sigma_K(nu) = 240*sigma_3(n)  for n=1..40:",ok)
