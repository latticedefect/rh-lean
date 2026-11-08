import itertools, math
M = 80
def eta_p(p):
    poly = [0]*(M+1); poly[(1+p)//24] = 1
    for n in range(1, M+1):
        for step in (n, p*n):
            if step > M: continue
            new = poly[:]
            for e in range(M+1-step): new[e+step] -= poly[e]
            poly = new
    return poly
def theta(a, b, c, R=30):
    r = [0]*(M+1)
    for x, y in itertools.product(range(-R, R+1), repeat=2):
        q = a*x*x + b*x*y + c*y*y
        if q <= M: r[q] += 1
    return r
s5 = math.sqrt(5)
p = 47
e = eta_p(p)
t1, t2, t3 = theta(1,1,12), theta(2,1,6), theta(3,1,4)
print("eta(z)eta(47z):", e[:30])
print("theta(1,1,12):", t1[:30]); print("theta(2,1,6): ", t2[:30]); print("theta(3,1,4): ", t3[:30])
# try e = (t1 + u t2 + v t3)/2 with u, v in {2cos(2pi k/5)} = {phi-1, -phi}
best = None
for u in (s5/2 - 0.5, -s5/2 - 0.5):
    for v in (s5/2 - 0.5, -s5/2 - 0.5):
        err = max(abs(e[n] - (t1[n] + u*t2[n] + v*t3[n])/2) for n in range(M+1))
        print(f"u={u:.4f} v={v:.4f} max error {err:.3g}")
# also the difference of the two golden conjugate combos / sqrt5
for (u, v) in ((s5/2-0.5, -s5/2-0.5),):
    g1 = [(t1[n] + u*t2[n] + v*t3[n])/2 for n in range(M+1)]
    g2 = [(t1[n] + v*t2[n] + u*t3[n])/2 for n in range(M+1)]
    d = [(a - b)/s5 for a, b in zip(g1, g2)]
    print("(g1 - g2)/sqrt5:", [round(x, 6) for x in d[:30]])
