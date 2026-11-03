import sys, time, numpy as np
sys.path.insert(0,'.')
from tri_solver import *
for n in (7,12,256):
    for V in 'ABC':
        T=Triangle(n,V); print(n,V,'dcheck',T.dcheck,'dPQ',T.dPQ,'rhomax',T.rhomax,'m',T.m)
s=Solver(7,'A')
t=time.time()
lams=0.25+np.linspace(0.5,3,30)**2
o=s.sigma(lams,3.0)
print(time.time()-t)
print(np.round(o['N'],4)); print(np.round(o['D'],4))
