import sys, time, numpy as np
sys.path.insert(0,'.')
from tri_solver import *
n=int(sys.argv[1]); r0=[float(x) for x in sys.argv[2].split(',')]
for V,kmin,mf in (('A',5,2.5),('A',7,2.5),('A',10,2.5),('A',10,5),('B',7,2.5)):
    s=Solver(n,V,kmin=kmin,mb_fac=mf)
    t=time.time()
    out=[]
    for r in r0:
        rr,sg=refine(s,r,0.01,4.0,'N')
        out.append('%.10f/%.1e'%(rr,sg))
    print(V,kmin,mf,s.params(4.0),out,'t=%.1f'%(time.time()-t))
