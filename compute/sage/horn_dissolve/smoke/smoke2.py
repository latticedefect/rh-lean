import sys, time, numpy as np
sys.path.insert(0,'.')
from tri_solver import *
n=int(sys.argv[1]); V=sys.argv[2]; R=float(sys.argv[3])
s=Solver(n,V)
t=time.time()
res=scan(s,R,verbose=False)
print('time',time.time()-t)
for sec in res:
    print(sec,[(a,round(b,8),'%.0e'%c) for a,b,c,d in res[sec] if c<1e-4])
    print(' rejected',[(round(b,4),'%.0e'%c) for a,b,c,d in res[sec] if c>=1e-4])
