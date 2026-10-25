# 07_hopping_onset_across_the_tower.sage  (2026-09-03)
# Quantifies "self-loop-dominated below 167, hopping at 167" on the Brandt
# graphs B_2(p) for the cascade {23, 67, 107, 167} and the particle levels
# {197, 263, 349}.  Per level: dim H(p); tr B_2(p) (walk weight on self-loops);
# self-loop fraction tr/(3 H(p)) and hopping fraction 1 - tr/(3 H(p)); number
# of vertices carrying a self-loop; the |Aut| census {2, 4, 6} from the mass
# weights (B_ij w_j = B_ji w_i, as in notebooks 03/06); number of undirected
# edges of the loopless graph; largest off-diagonal entry; the number of
# Numbers only.  (A closed-walk column was removed: its convention differed from
# the thesis receipts' N_{B_k}; see 11_qm_brandt_arithmetic/sage/41 for those.)
from sage.all import *

def aut_weights(T):
    n = T.nrows(); w = [None]*n; w[0] = QQ(1); changed = True
    while changed:
        changed = False
        for i in range(n):
            if w[i] is None: continue
            for j in range(n):
                if w[j] is None and T[i, j] != 0 and T[j, i] != 0:
                    w[j] = w[i] * T[j, i] / T[i, j]; changed = True
    m = min(x for x in w if x is not None)
    return [2 * x / m for x in w]          # |Aut| : generic 2, j=1728 -> 4, j=0 -> 6

levels = [23, 67, 107, 167, 197, 263, 349]
print("p | H(p) | tr B2 | self-loop frac tr/(3H) | hopping frac | #vertices with loop | |Aut| census {2,4,6} | #edges (loopless, undirected) | max offdiag")
for p in levels:
    B = BrandtModule(p); T = B.hecke_matrix(2); n = T.nrows()
    tr = T.trace(); loops = sum(1 for i in range(n) if T[i, i] != 0)
    auts = aut_weights(T); census = {a: auts.count(a) for a in sorted(set(auts))}
    off = [(i, j) for i in range(n) for j in range(i+1, n) if T[i, j] != 0]
    maxoff = max(T[i, j] for i in range(n) for j in range(n) if i != j)
    print("%4d | %3d | %2d | %6.3f | %6.3f | %2d | %s | %3d | %d" % (
        p, n, tr, float(tr)/(3*n), 1 - float(tr)/(3*n), loops, census, len(off), maxoff))
