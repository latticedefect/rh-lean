import sys, math, numpy as np
sys.argv=['x','/tmp']
from sage.all import lcalc
zs=np.array([float(z) for z in lcalc.zeros(10000)])
for delta in (0.1,0.05):
    M=12
    ph=delta*np.sinc(delta*zs/(2*math.pi))**4
    tz=np.array([2*np.sum(ph**2*np.cos(m*delta*zs)) for m in range(M)])
    print(delta,'zero sum /tz0', np.round(tz/tz[0],5), 'tz0', tz[0])
