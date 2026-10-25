from fractions import Fraction as Fr
forms=[(1,0,27),(4,2,7),(4,-2,7)]
NMAX=2**10*3**3
import math
cnt={}
targets=set()
for a in range(11):
    for b in range(5):
        n=2**a*3**b
        if n<=NMAX: targets.add(n)
for (A,B,C) in forms:
    R=int(math.isqrt(4*NMAX))+3
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            v=A*x*x+B*x*y+C*y*y
            if v in targets: cnt[v]=cnt.get(v,0)+1
b=lambda n: Fr(cnt.get(n,0),2)
print("b(2^a):",[str(b(2**a)) for a in range(11)])
print("b(3^a):",[str(b(3**a)) for a in range(5)])
print("b(2^a 3^c) multiplicative check:",all(b(2**a*3**c)==b(2**a)*b(3**c) for a in range(6) for c in range(3)))
