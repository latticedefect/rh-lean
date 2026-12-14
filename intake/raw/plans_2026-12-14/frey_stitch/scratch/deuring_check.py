"""Quick test: for Frey triples A + B = C and odd primes l not dividing 2ABC, compare
(1) l | deuring((l-1)/2, A, B) = sum_i C(m,i)^2 (-A)^(m-i) B^i   (RH.FreyStitch.freyAB_hasse_eq_zero_iff)
(2) a_l(E) = 0 for E: y^2 = x(x-A)(x+B) mod l (point count; supersingular iff a_l = 0 for l >= 5).
Prints agreement counts and the supersingular primes per triple."""
from math import comb, gcd
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=[False]*len(s[i*i::i])
    return [i for i in range(n+1) if s[i]]
def leg(a,l):
    a%=l
    if a==0: return 0
    return 1 if pow(a,(l-1)//2,l)==1 else -1
def a_l(A,B,l):
    return -sum(leg(x*(x-A)*(x+B),l) for x in range(l))
def deuring(m,A,B):
    return sum(comb(m,i)**2*(-A)**(m-i)*B**i for i in range(m+1))
triples=[(1,8),(1,2),(3,125),(1,48),(5,27),(1,63),(2,3),(1,80)]
tot=agree=0
for A,B in triples:
    C=A+B; assert gcd(A,B)==1
    ss=[]
    for l in primes(300):
        if l<5 or (2*A*B*C)%l==0: continue
        d=deuring((l-1)//2,A,B)%l==0
        s=a_l(A,B,l)==0
        tot+=1; agree+=(d==s)
        if s: ss.append(l)
    print(f"{A}+{B}={C}: supersingular primes <300: {ss}")
print(f"agreement {agree}/{tot}")
