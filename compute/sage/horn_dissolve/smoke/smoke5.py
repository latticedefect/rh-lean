import sys, time, numpy as np
sys.path.insert(0,'.')
from hejhal import *
for Y,M0 in ((0.8,16),(0.6,20)):
    H=Hejhal(Y,M0)
    t=time.time()
    print(Y,M0)
    for r in (9.0,9.5,9.5336,9.53369526,9.5338,10.0,12.173,12.2):
        print(r, '%.2e %.2e'%(H.sigma(r,'even'), H.sigma(r,'odd')))
    print(time.time()-t)
