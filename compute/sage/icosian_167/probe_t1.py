# pre-run probe (timing and the choice of the invariant bound T); not part of the registered pipeline
import sys, json, time, os
W = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
sys.path.insert(0, W + '/compute/sage/icosian_167')
from ic_core import *
d = json.load(open(W + '/compute/receipts/2026-10-30_icosian_167/data/build.json'))
MO = matrix(QQ, [[QQ(x) for x in r] for r in d['O_basis_rows']])
O = Ideal(MO, 1)
t=time.time(); P2 = PrimeData(O, 2, 2, True); print('idem', time.time()-t)
t=time.time(); N = neighbours(O, P2); print('nbrs', time.time()-t, len(N))
for J in N:
    G = J.gram(); assert all(x in ZZ for x in G.list()); print('det', G.det())
for T in [10,15,20,25,30]:
    t=time.time(); invs=[invariant(J,T) for J in N]; dt=time.time()-t
    print(T, dt, [sum(c for _,c in iv) for iv in invs])
t=time.time(); print([equivalent(N[0],J) for J in N], time.time()-t)
t=time.time(); print([left_order_units(J) for J in N], time.time()-t)
