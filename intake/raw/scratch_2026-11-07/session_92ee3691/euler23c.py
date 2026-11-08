from fractions import Fraction as F
import itertools, math
N = 100
# reduced Grams (times 2, integral) from the LLL run
G2 = {
 "1728": [[2,0,1,0],[0,2,0,1],[1,0,12,0],[0,1,0,12]],
 "0":    [[2,1,-1,1],[1,2,-1,0],[-1,-1,16,-8],[1,0,-8,16]],
 "19":   [[2,0,0,1],[0,4,-1,0],[0,-1,6,0],[1,0,0,12]],
}
def theta(G, R):
    r = [0]*(N+1)
    rng = range(-R, R+1)
    for a in rng:
        for b in rng:
            for c in rng:
                for d in rng:
                    v = (a, b, c, d)
                    q2 = sum(v[i]*G[i][j]*v[j] for i in range(4) for j in range(4))
                    if q2 <= 2*N: r[q2//2] += 1
    return r
th = {}
for k, G in G2.items():
    t1 = theta(G, 13); t2 = theta(G, 15)
    print(k, "box-stable:", t1 == t2)
    th[k] = t2
units = {"1728": 4, "0": 6, "19": 2}
import pickle
pickle.dump(th, open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/th23.pkl', 'wb'))
for k in th: print(k, th[k][:30])
