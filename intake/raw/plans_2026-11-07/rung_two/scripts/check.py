from mpmath import mp, mpf, psi, log, pi, exp, sinh, cos, quad, inf, mpc, sqrt
mp.dps = 30
def k(tau):  # archKernel: Re psi(1/4 + i tau/2) - log pi
    return psi(0, mpc(0.25, tau/2)).real - log(pi)
H = lambda t: exp(t/2)/(2*sinh(t))          # sum_j e^{-(2j+1/2) t}: the throat's even modes
k0 = k(0)
print("k(0) =", k0, " psi(1/4)-log pi =", psi(0, mpf(1)/4) - log(pi))
# decomposition: k(tau) = k(0) + int_R (1 - cos tau t) H(|t|) dt
for tau in [0.5, 2, 5, 14.1347, 40]:
    rhs = k0 + 2*quad(lambda t: (1 - cos(tau*t))*H(t), [0, 1, 10, inf])
    print("tau=%-8s k=%s  decomposition=%s  diff=%.2e" % (tau, mp.nstr(k(tau), 15), mp.nstr(rhs, 15), float(k(tau)-rhs)))
# periodic (image-lattice) extension at level 3: L = log 3, prime 2 only
L = log(3)
tailH = quad(lambda t: H(t), [L, 10, inf])
print("int_L^inf H =", tailH)
kap = []
for m in range(0, 61):
    tm = pi*m/L
    km = k(tm) + 2*quad(lambda t: cos(tm*t)*H(t), [L, L+1, 10, inf]) - sqrt(2)*log(2)*cos(tm*log(2))
    kap.append(km)
neg = [(m, mp.nstr(v, 8)) for m, v in enumerate(kap) if v < 0]
print("kappa_m, m=0..12:", [mp.nstr(v, 6) for v in kap[:13]])
print("negative kappa_m:", neg)
print("min over m>=1:", min(kap[1:]))
