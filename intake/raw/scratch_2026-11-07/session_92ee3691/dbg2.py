import sys, math, numpy as np
sys.path.insert(0, sys.argv[1])
from wl_lib import *
from sage.all import lcalc
zs=np.array([float(z) for z in lcalc.zeros(10000)])
for delta in (0.1,0.05):
    M = int(LMAX/delta)-3
    t = toeplitz_col(delta, M, lambda n: 1.0)
    ph=delta*np.sinc(delta*zs/(2*math.pi))**4
    tz=np.array([2*np.sum(ph**2*np.cos(m*delta*zs)) for m in range(M)])
    d=(t-tz)/t[0]
    i=np.argmax(np.abs(d))
    print(delta, 'worst m', i, 'x=%.3f'%math.exp((i+4)*delta), 'diff', d[i])
    print('  diffs m<20', np.round(d[:20],5))
    ar = arch_col(delta, M); m=np.arange(M); c = delta*(math.sinh(delta/4)/(delta/4))**4
    print('  arch[:4]', ar[:4], 'pole[:4]', (2*c**2*np.cosh(m*delta/2))[:4])
