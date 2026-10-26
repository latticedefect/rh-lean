import time, mpmath as mp
from common import *
mp.mp.dps=25
t=time.time()
for k in range(20): Lam_DH(mp.mpc(1.2,60+k))
print('DH eval ms', (time.time()-t)/20*1000)
t=time.time()
for k in range(20): Lam_Bc(3)(mp.mpc(1.2,60+k))
print('B eval ms', (time.time()-t)/20*1000)
c=3
def Z(Q,s,B=400):
    return sum(mp.mpf(Q(m,n))**(-s) for m in range(-B,B+1) for n in range(-B,B+1) if (m,n)!=(0,0))
Q1=lambda m,n:m*m+5*n*n; Q2=lambda m,n:2*m*m+2*m*n+3*n*n
s=3
print((Z(Q1,s,60)+c*Z(Q2,s,60))/2, F_B(s,c))
print([float(coef_B(n,3)) for n in range(1,13)])
print('sigma0 DH', sigma0(coef_DH,nmax=100000), 'B3', sigma0(lambda n: coef_B(n,3),nmax=5000), 'B1/2', sigma0(lambda n: coef_B(n,0.5),nmax=5000))
