# Floating-point sanity check for NOTES.md (not a compute/ receipt). Run: /usr/bin/python3 phi_numerics.py
# Phi in rh-lean normalisation: Phi(u) = sum_n pi n^2 e^{5u/2} (2y - 3) e^{-y}, y = pi n^2 e^{2u}.
# Prints t, Phi, Phi', q = -Phi'/(t Phi), t Phi Phi'' - t Phi'^2 - Phi Phi' ; then b(0..5) and the Turan ratios.
import math
pi=math.pi
def term(n,u):
    y=pi*n*n*math.exp(2*u)
    return pi*n*n*math.exp(2.5*u)*(2*y-3)*math.exp(-y)
def Phi(u): return sum(term(n,u) for n in range(1,40))
def d(f,u,h=1e-5): return (f(u+h)-f(u-h))/(2*h)
def dd(f,u,h=1e-4): return (f(u+h)-2*f(u)+f(u-h))/(h*h)
# q(t) = -Phi'(t)/(t Phi(t))
for t in [0.001,0.01,0.05,0.1,0.2,0.3,0.5,0.8,1.0,1.5,2.0,2.5]:
    P=Phi(t);P1=d(Phi,t);P2=dd(Phi,t)
    print(t, P, P1, -P1/(t*P), t*P*P2-t*P1*P1-P*P1)
# moments
def b(m,N=200000,U=4.0):
    h=U/N; s=0
    for i in range(1,N):
        u=i*h; s+=u**(2*m)*Phi(u)
    return s*h
bs=[b(m,40000) for m in range(6)]
print(bs)
for m in range(1,5):
    print(m, bs[m]**2/(bs[m-1]*bs[m+1]), (2*m-1)/(2*m+1))
