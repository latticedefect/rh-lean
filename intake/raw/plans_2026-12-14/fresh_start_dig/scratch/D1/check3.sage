from sage.all import *
import itertools
# E8 roots, standard coordinates
roots=[]
for i in range(8):
    for j in range(i+1,8):
        for si in [1,-1]:
            for sj in [1,-1]:
                v=[0]*8; v[i]=si; v[j]=sj; roots.append(vector(QQ,v))
for signs in itertools.product([1,-1],repeat=8):
    if prod(signs)==1:
        roots.append(vector(QQ,[QQ(s)/2 for s in signs]))
print("roots:",len(roots))
# M4 per root
a=roots[0]
print("sum_b (a.b)^4 for one root:", sum((a*b)**4 for b in roots))
x=polygen(QQ); K=NumberField(x**2-x-1,"t",embedding=1.618); t=K.gen()
from collections import Counter
# projection [I | phi I]
c=Counter()
for r in roots:
    p=[r[i]+t*r[i+4] for i in range(4)]
    c[sum(z*z for z in p)]+=1
print("[I|phi I] norms:", sorted(c.items(), key=lambda kv: RR(kv[0].n())))
# Moxness fold first 4 rows
def fold(tv):
    s=tv-1
    return matrix(K,[[tv,0,0,0,s**2,0,0,0],[0,s,1,0,0,-s,1,0],[0,1,0,s,0,1,0,-s],[0,0,s,1,0,0,-s,1]])
M=fold(t)
c2=Counter()
for r in roots:
    p=M*r.change_ring(K)
    c2[p*p]+=1
print("Moxness 4-row norms:", sorted(c2.items(), key=lambda kv: RR(kv[0].n())))
# Tr p6 of Brandt T2 at nearby primes
def heckepow_mat(Tm,q,k):
    n=Tm.nrows(); I=identity_matrix(n)
    if k==0: return I
    a,b=I,Tm
    for _ in range(k-1):
        a,b=b,Tm*b-q*a
    return b
for p in [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]:
    Tm=BrandtModule(p).hecke_matrix(2)
    print(p, "Tr p6 =", heckepow_mat(Tm,2,6).trace(), " Tr p4 =", heckepow_mat(Tm,2,4).trace(), " dim", Tm.nrows())
# FCC (A3) shells
L = [vector([a,b,c]) for a in range(-8,9) for b in range(-8,9) for c in range(-8,9) if (a+b+c)%2==0]
cn=Counter(v*v for v in L if v!=0)
cum=0; out=[]
for n in sorted(cn)[:20]:
    cum+=cn[n]; out.append((n,cn[n],cum))
print("FCC shells (norm,count,cumulative):", out)
