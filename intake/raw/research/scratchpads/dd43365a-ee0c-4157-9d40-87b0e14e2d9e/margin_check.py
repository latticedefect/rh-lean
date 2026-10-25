from fractions import Fraction as F
import random, itertools

def srcexp(a,d,R,q):
    return (F(17,48)*(F(1,2)-F(17,50)) + a + F(17,50) - 1 - a*F(5747,12000) - d*F(17,50) + d*R
            + d*(a-F(1,2)) + F(1,6)*(F(17,50)-F(1,2)+q))

def brc(delta,y):
    P=(7+18*y+8*y*y)/F(9)
    den=(37+34*y)/F(18)
    J=(F(5,6)-delta)*den+delta*P
    cutoff=1+delta*P/(2*J)
    return F(1,6)+(F(5,6)-delta)*cutoff

Ts={'descA':F(1501,24000),'descB':F(-2999,48000),'half':F(-3,16),'openai':F(8999,48000)}

# floor leaf: q<=1/100, zeta>=0, d<=13/16+zeta. worst: q=1/100, d=13/16+zeta, check zeta=0
def floor_gap(T,q=F(1,100),zeta=F(0),Delta=F(0)):
    d=F(13,16)+zeta
    lhs=srcexp(F(51,100),d,F(1),q)-(T+Delta)
    rhs=F(-1137,200000)-Delta+2*zeta
    return lhs-rhs   # >0 means statement violated

for k,T in Ts.items():
    print('floor',k,'gap(lhs-rhs)=',float(floor_gap(T)), floor_gap(T))

# high leaf worst case: q=delta/2, R=1-delta (loss=0), d=13/16, zeta=0, Delta cancels
def high_gap(T,delta):
    a=(1+delta)/2
    R=1-delta
    lhs=srcexp(a,F(13,16),R,delta/2)-T
    rhs=F(-331,16000)-F(499,8000)*delta
    return lhs-rhs

def bal_gap(T,delta,x):
    a=(1+delta)/2
    R=brc(delta,F(1,2)-x)
    lhs=srcexp(a,F(13,16),R,delta*x)-T
    rhs=F(-1,40000)
    return lhs-rhs

import numpy as np
print()
for k,T in Ts.items():
    best=None
    for i in range(0,201):
        delta=F(i,200)*F(5,6)   # [0,5/6]
        g=high_gap(T,delta)
        if best is None or g>best[0]: best=(g,delta)
    print('high',k,'max gap over delta in [0,5/6]:',float(best[0]),'at delta',float(best[1]))
for k,T in Ts.items():
    best=None
    for i in range(0,101):
        delta=F(i,100)*F(5,6)
        for j in range(0,51):
            x=F(j,100)
            # need hslo: R+delta/2-17/50>=0, hshi <=2
            R=brc(delta,F(1,2)-x)
            s=R+delta/2-F(17,50)
            if s<0 or s>2: continue
            g=bal_gap(T,delta,x)
            if best is None or g>best[0]: best=(g,delta,x)
    print('balanced',k,'max gap:',float(best[0]),'at delta,x',float(best[1]),float(best[2]))
