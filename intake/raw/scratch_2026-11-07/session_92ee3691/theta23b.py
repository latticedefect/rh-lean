from fractions import Fraction as F
import itertools, math
p = 23; N = 80
Q1728 = lambda x, y, z: 4*(x*x + x*y + 6*y*y) + 23*z*z
Q19 = lambda x, y, z: 4*(2*x*x - x*y + 3*y*y) + 23*z*z
Q0 = lambda b, c, d: 3*b*b + 4*b*d + 92*c*c + 92*c*d + 32*d*d
def counts(Q, R):
    r = [0]*(N+1)
    for co in itertools.product(range(-R, R+1), repeat=3):
        q = Q(*co)
        if 0 <= q <= N: r[q] += 1
    return r
for Q in (Q1728, Q19, Q0):
    assert counts(Q, 14) == counts(Q, 20)
r1728, r19, r0 = counts(Q1728, 14), counts(Q19, 14), counts(Q0, 14)
# check O19 original coordinates give same counts as reduced form
Qo = lambda c, d, b: 144*c*c + 460*c*d + 368*d*d + 23*b*b
assert counts(Qo, 30) == r19, "O19 coordinates mismatch"
def hurwitz(D):
    if D == 0: return F(-1, 12)
    if D % 4 not in (0, 3): return F(0)
    h = F(0)
    for a in range(1, D + 1):
        if 3*a*a > D: break
        for b in range(-a+1, a+1):
            if (b*b + D) % (4*a): continue
            c = (b*b + D)//(4*a)
            if c < a: continue
            if b < 0 and a == c: continue
            w = F(1)
            if a == b == c: w = F(1, 3)
            elif a == c and b == 0: w = F(1, 2)
            h += w
    return h
print("D  r0 r1728 r19 | photon=r0/6+r1728/4+r19/2 | H(D) | H(D/p^2)? | golden alpha beta")
for D in range(0, N+1):
    ph = F(r0[D], 6) + F(r1728[D], 4) + F(r19[D], 2)
    if ph == 0 and hurwitz(D) == 0: continue
    print(D, r0[D], r1728[D], r19[D], "|", ph, "|", hurwitz(D), "|", "golden", r0[D] - 2*r1728[D] + r19[D], r0[D] - r1728[D])
# eta identity: theta_(1,1,6) - theta_(2,1,3) = 2 eta(z) eta(23z)
M = 60
def bcount(Q, R=20):
    r = [0]*(M+1)
    for x, y in itertools.product(range(-R, R+1), repeat=2):
        q = Q(x, y)
        if q <= M: r[q] += 1
    return r
t1 = bcount(lambda x, y: x*x + x*y + 6*y*y); t2 = bcount(lambda x, y: 2*x*x - x*y + 3*y*y)
# eta(z)eta(23z) = q prod (1-q^n)(1-q^{23n})
poly = [0]*(M+1); poly[1] = 1
for n in range(1, M+1):
    for step in (n, 23*n):
        if step > M: continue
        new = poly[:]
        for e in range(M+1-step):
            new[e+step] -= poly[e]
        poly = new
diff = [a - b for a, b in zip(t1, t2)]
print("theta116 - theta213:", diff[:30])
print("2 eta eta23       :", [2*c for c in poly[:30]])
print("eta identity holds to", M, ":", diff == [2*c for c in poly])
