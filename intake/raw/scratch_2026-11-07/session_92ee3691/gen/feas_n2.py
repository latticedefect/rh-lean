# feasibility of the cumulative bathtub for the n = 2 rung: W(τ) = (τ²+¼)² K2(τ), windows of half-width a ≥ log 3 / 2
import sys, math
sys.path.insert(0, sys.argv[1])
from g2 import lam_float, minM, termKq, F
from mpmath import mpf
a = F(5494, 10000); delta = F(1, 4); J = int(sys.argv[2]); Nt = 400
c2 = math.sqrt(2) * math.log(2); L2 = math.log(2)
def kap(j):
    tau = j * delta
    return float(F(-539, 100) + sum(termKq(n, tau) for n in range(Nt)))
def cosmax(lo, hi):
    # max of cos(τ log 2) on [lo, hi]
    xs = [lo * L2, hi * L2]
    k0 = math.ceil(lo * L2 / (2 * math.pi)); k1 = math.floor(hi * L2 / (2 * math.pi))
    return 1.0 if k1 >= k0 else max(math.cos(x) for x in xs)
phi = []
for j in range(J + 1):
    lo, hi = float(j * delta), float((j + 1) * delta)
    kl = kap(j) - c2 * (cosmax(lo, hi) if j < J else 1.0)   # lower bound of K2 on the band (k increasing)
    w = (hi ** 2 + 0.25) ** 2 * kl if kl < 0 else (lo ** 2 + 0.25) ** 2 * kl
    phi.append(w)
ths = [None]
for j in range(1, J + 1):
    T = j * delta; M = minM(a, T, F(1, 10 ** 4)); lm = float(lam_float(a, T, M))
    aT = float(a * T); r = 2 * aT ** (2 * M) / math.factorial(2 * M)
    ths.append(min(1.0, (lm + 6 * aT * r) / math.pi))
s = phi[J] + sum(min(0.0, phi[i] - phi[i + 1]) * ths[i + 1] for i in range(J))
neg = [(round(float(j*delta),2), round(phi[j],3), round(ths[j],4) if j else None) for j in range(0, 20)]
print("phi_J =", phi[J], " bathtub sum s =", s)
print("first nodes (T, phi_j, theta_j):", neg)
