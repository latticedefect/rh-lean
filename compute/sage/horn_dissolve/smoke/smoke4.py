import sys, time, numpy as np
sys.path.insert(0,'.')
from tri_solver import *
n=int(sys.argv[1]); r=float(sys.argv[2])
s=Solver(n,'A')
print(s.params(r), s.T.rhomax)
for L in (30,250):
    t=time.time()
    o=s.sigma(0.25+np.linspace(r-0.5,r,L)**2, r)
    print(L,'time',time.time()-t, 'minN',o['N'].min(),'minD',o['D'].min())
