# Suzuki's screw function Psi(t) in the repo normalisation (Psi = 1/2 W_{e^t}(box_{t/2})); sanity check of constants.
import math
G = 0.915965594177219015054603514932  # Catalan
EG = 0.577215664901532860606512090082 # Euler gamma
k0 = (-EG - math.pi/2 - 3*math.log(2)) - math.log(math.pi)   # Re psi(1/4) - log pi
C = math.pi**2 + 8*G
def lerch(z, K=200000):
    s = 0.0; zk = 1.0
    for k in range(K):
        s += zk/((k+0.25)**2); zk *= z
        if zk < 1e-30: break
    return s
N = 1_300_000
lam = [0.0]*(N+1)
sieve = bytearray([1])*(N+1); sieve[0]=sieve[1]=0
for p in range(2, N+1):
    if sieve[p]:
        for m in range(p*p, N+1, p): sieve[m]=0
        q = p
        while q <= N: lam[q] = math.log(p); q *= p
pp = [(n, lam[n]/math.sqrt(n), math.log(n)) for n in range(2, N+1) if lam[n] > 0]
def Psi(t):
    x = math.exp(t)
    prime = sum(c*(t - L) for (n,c,L) in pp if n <= x)
    return 4*(math.exp(t/2)+math.exp(-t/2)-2) - prime + t/2*k0 + 0.25*(C - math.exp(-t/2)*lerch(math.exp(-2*t)))
print("C =", C, " lerch(1) check:", lerch(1.0, 2_000_000))
mn, mx = 1e9, -1e9
for i in range(1, 1401):
    t = i*0.01
    v = Psi(t)
    mn, mx = min(mn, v), max(mx, v)
    if i % 100 == 0: print(f"t={t:5.2f}  Psi={v:.6f}")
print("min", mn, "max", mx, " (RH predicts 0 <= Psi <= 2*sum 1/gamma^2 ~ 0.0462)")
