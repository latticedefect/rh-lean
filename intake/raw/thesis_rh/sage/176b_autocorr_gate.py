"""176b: two-representation gate for 176's mechanism. The claim's analytic leg:
for the sharp carrier g(w) = e^{-w/2} on [-L/2, L/2], the autocorrelation
A(t) = integral g(w)g(w+t) dw equals 2*sinh((L-t)/2) for 0 <= t <= L.
Independent check: mpmath quadrature vs the closed form. Numbers only."""
from mpmath import mp, mpf, quad, exp, sinh
mp.dps = 30
def A_quad(L, t):
    # supports overlap on [-L/2, L/2-t]
    return quad(lambda w: exp(-w/2)*exp(-(w+t)/2), [-L/mpf(2), L/mpf(2)-t])
print("L      t      quad                closed=2sinh((L-t)/2)   rel dev")
for (L, t) in [(4, 1), (8, 3), (12, 5), (12, 11.5), (14, 0.7)]:
    q = A_quad(mpf(L), mpf(t)); c = 2*sinh((mpf(L)-t)/2)
    print(f"{L:<6} {t:<6} {mp.nstr(q,12):<19} {mp.nstr(c,12):<22} {mp.nstr(abs(q-c)/abs(c),3)}")
