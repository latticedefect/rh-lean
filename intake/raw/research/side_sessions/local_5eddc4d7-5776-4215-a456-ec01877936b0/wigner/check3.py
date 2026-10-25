exec(open('check.py').read().split('print("Λ check')[0])
mp.mp.dps = 18
def moment(x, y, J0=mp.mpf(4096)):
    s = 1 + 2j*x
    f = lambda p: C(mp.exp(p), s)*(mp.exp(y*p) + mp.exp(-y*p))
    P = mp.log(J0)
    head = mp.quad(f, mp.linspace(0, P, 13))
    A1, A0 = Lam(s), Lam(s-1)
    tail = 0
    for coef, base in [(A1, -mp.mpf(1)/2 - 1j*x), (A0, -mp.mpf(1)/2 + 1j*x)]:
        for sg in (1, -1):
            beta = base + sg*y
            tail += -b0*coef*(-J0**beta/beta)
    return head + tail
for (x, y) in [(2, 0.2), (2, 0.0), (7.0687/2, 0.0), (14.134725/2, 0.0), (14.134725/2, 0.3), (5, 0.37)]:
    x = mp.mpf(x); y = mp.mpf(y)
    lhs = moment(x, y)
    rhs = Lam(mp.mpf(1)/2 - y + 1j*x)*Lam(mp.mpf(1)/2 + y + 1j*x)
    print("x=%s y=%s  ∫C_j j^{y-1}dj = %s   Λ(½-y+ix)Λ(½+y+ix) = %s" % (mp.nstr(x,8), mp.nstr(y,3), mp.nstr(lhs,10), mp.nstr(rhs,10)))
