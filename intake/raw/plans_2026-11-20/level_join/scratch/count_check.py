# quick test: ssCount p - (p-1)/12 = (1-chi4(p))/4 + (1-chi3(p))/3 at every prime p (ssCount as frozen in Def_RH_Tower_FillM8)
from fractions import Fraction as F
def ssCount(q): return q//12 + (0 if q%12==1 else 2 if q%12==11 else 1)
def chi4(n): return {0:0,1:1,2:0,3:-1}[n%4]
def chi3(n): return {0:0,1:1,2:-1}[n%3]
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
N=200000; bad=[]; cnt=0
for p in range(2,N):
    if isprime(p):
        cnt+=1
        if F(ssCount(p))-F(p-1,12) != F(1-chi4(p),4)+F(1-chi3(p),3): bad.append(p)
print("primes checked:",cnt,"up to",N,"failures:",bad[:10])
print("p=2:",F(ssCount(2))-F(1,12),"p=3:",F(ssCount(3))-F(2,12),"p=11:",F(ssCount(11))-F(10,12))
comp=[q for q in range(1,200) if not isprime(q) and F(ssCount(q))-F(q-1,12)==F(1-chi4(q),4)+F(1-chi3(q),3)]
print("composites < 200 where it also holds:",comp)
