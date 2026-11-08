import pickle, math, itertools
from fractions import Fraction as F
N = 100
def cnt(Q, R1, R2):
    r = [0]*(N+1)
    for x in range(-R1, R1+1):
        for y in range(-R2, R2+1):
            q = Q(x, y)
            if q <= N: r[q] += 1
    return r
rP = cnt(lambda x, y: x*x + x*y + 6*y*y, 12, 4); assert rP == cnt(lambda x, y: x*x + x*y + 6*y*y, 20, 8)
rC = cnt(lambda x, y: 2*x*x - x*y + 3*y*y, 8, 5); assert rC == cnt(lambda x, y: 2*x*x - x*y + 3*y*y, 16, 10)
def conv(a, b): return [sum(a[k]*b[n-k] for k in range(n+1)) for n in range(N+1)]
PP, PC, CC = conv(rP, rP), conv(rP, rC), conv(rC, rC)
th = pickle.load(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/th23.pkl', 'rb'))
print("theta(O1728) = theta_P^2:", th["1728"] == PP, " theta(O19) = theta_P theta_C:", th["19"] == PC)
print("3 theta_CC = theta_1728 + 4 theta_19 - 2 theta_0:", all(3*CC[n] == th["1728"][n] + 4*th["19"][n] - 2*th["0"][n] for n in range(N+1)))
x4 = [PP[n] - CC[n] for n in range(N+1)]
y4 = [PP[n] - 2*PC[n] + CC[n] for n in range(N+1)]
assert all(v % 4 == 0 for v in x4 + y4)
x = [v//4 for v in x4]; y = [v//4 for v in y4]
# compare with order formula 6 a_n = (r0 + r1728 - 2 r19) + (-r0 + 2 r1728 - r19) lam
r0, r1, r9 = th["0"], th["1728"], th["19"]
ok = all(6*x[n] == r0[n] + r1[n] - 2*r9[n] and 6*y[n] == -r0[n] + 2*r1[n] - r9[n] for n in range(N+1))
print("4f = (thP^2 - thC^2) + lam (thP - thC)^2 agrees with the order formula:", ok)
print("rP =", rP)
print("rC =", rC)
print("golden =", list(zip(x, y)))
