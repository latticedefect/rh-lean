from mpmath import mp, mpf, digamma, mpc, log, pi, findroot, quad, cos, cosh, exp
mp.dps = 25

def k(t):
    return (digamma(mpf(1)/4 + mpc(0,1)*t/2)).real - log(pi)

print("k(0) =", k(mpf('1e-30')))
for t in [1,2,3,4,5,6,6.28,7,8]:
    print("k(%s) = %s" % (t, k(mpf(t))))

tau0 = findroot(k, mpf(6.3))
print("tau0 =", tau0)
C = -quad(k, [mpf('1e-20'), tau0])
print("C = -int_0^tau0 k =", C, "   2*pi =", 2*pi)
print("margin factor 2 - C/pi =", 2 - C/pi)
