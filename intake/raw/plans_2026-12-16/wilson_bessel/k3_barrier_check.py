# Inductive barrier for the step form r_n < h_n along the Bessel curve.
# At a touching point r_n = h_n(eta): Delta' = alpha + beta/x, and the induction r_{n-1} <= h_{n-1}
# with r_n = 1/r_{n-1} - 2n/x gives x <= X_n := 2n/(1/h_{n-1} - h_n).
from mpmath import mp, mpf, sinh, cosh, tanh, diff, nstr
mp.dps = 40
def h(n, e): return (mpf(n+1)/n)*sinh(n*e)/sinh((n+1)*e)
worst = {}
bad = []
for n in range(2, 41):
    for i in range(-60, 41):
        e = mpf(10)**(mpf(i)/20)          # eta from 1e-3 to 1e2
        hn = h(n, e); hn1 = h(n-1, e) if n > 1 else 1/cosh(e)
        dh = diff(lambda t: h(n, t), e)
        alpha = -dh*sinh(e) - (1 - hn**2)
        beta = (2*n+1)*hn + 3*dh/tanh(e)
        gap = 1/hn1 - hn
        if gap <= 0: bad.append((n, nstr(e,4), 'gap<=0')); continue
        X = 2*n/gap
        val = alpha + beta/X
        key = n
        rel = val / (abs(alpha) + abs(beta)/X)
        if beta <= 0: bad.append((n, nstr(e,4), 'beta<=0', nstr(alpha,4), nstr(beta,4)))
        if val <= 0: bad.append((n, nstr(e,4), 'val<=0', nstr(val,4)))
        if key not in worst or rel < worst[key][0]: worst[key] = (rel, nstr(e,4))
print("problems:", len(bad)); print(bad[:12])
for n in (2,3,4,5,10,20,40): print(n, "min relative margin", nstr(worst[n][0],5), "at eta", worst[n][1])
