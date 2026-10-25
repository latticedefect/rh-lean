"""
panel_budget.sage (2026-09-27)
Remainder part of PanelQuadrature.panel_error summed over [0,45], worst entry (i,l)=(0,0), for Gauss-Legendre
nodes (mpmath, 40 digits): B_{D+1} from Leibniz over |g^{(k)}| <= sqrt(2a)*sqrt(2a^{2k+1}/(2k+1)) and
|(m-mu)^{(k)}| <= k!(4^{k+1}+2)/2^k + sqrt2*log2*(log2)^k (k>=1), |m-mu| <= 8 on [0,45]. D = 2n-1.
"""
import mpmath as mp
mp.mp.dps = 40
a = mp.log(mp.mpf('2.99')) / 2
L2 = mp.log(2)
def gk(k): return mp.sqrt(2*a) * mp.sqrt(2*a**(2*k+1)/(2*k+1))
def Gk(k): return sum(mp.binomial(k, j) * gk(j) * gk(k-j) for j in range(k+1))
def Mk(k): return mp.mpf(8) if k == 0 else mp.factorial(k)*(mp.mpf(4)**(k+1)+2)/mp.mpf(2)**k + mp.sqrt(2)*L2*L2**k
def legP(n, x):
    p0, p1 = mp.mpf(1), x
    for m in range(1, n):
        p0, p1 = p1, ((2*m+1)*x*p1 - m*p0)/(m+1)
    dp = n*(x*p1 - p0)/(x*x - 1)
    return p1, dp
def gauss(n):
    xs, ws = [], []
    for j in range(n):
        x = mp.cos(mp.pi*(j+mp.mpf(3)/4)/(n+mp.mpf(1)/2))
        for _ in range(100):
            p, dp = legP(n, x)
            dx = p/dp
            x -= dx
            if abs(dx) < mp.mpf(10)**-38: break
        p, dp = legP(n, x)
        xs.append(x); ws.append(2/((1-x*x)*dp*dp))
    return xs, ws
def Fk(k): return sum(mp.binomial(k, j) * Gk(j) * Mk(k-j) for j in range(k+1))
for r in [mp.mpf(1)/4, mp.mpf(3)/16, mp.mpf(1)/8]:
    panels = int(45 / (2*r))
    for n in range(10, 31, 2):
        D = 2*n - 1
        xs, ws = gauss(n)
        S = sum(abs(w)*abs(x)**(D+1) for x, w in zip(xs, ws))
        rem = Fk(D+1) * r**(D+2) / mp.factorial(D+1) * (mp.mpf(2)/(D+2) + S)
        print(f"r={mp.nstr(r,4)} panels={panels} n={n} nodes={panels*n} total_remainder={mp.nstr(panels*rem/mp.pi, 4)}")
